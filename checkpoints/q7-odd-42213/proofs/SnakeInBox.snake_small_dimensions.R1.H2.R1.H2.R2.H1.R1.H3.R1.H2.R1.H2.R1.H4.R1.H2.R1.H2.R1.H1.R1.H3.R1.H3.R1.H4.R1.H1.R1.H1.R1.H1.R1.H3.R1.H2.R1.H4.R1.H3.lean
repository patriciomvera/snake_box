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
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10603487262) (lf 155653) (lf 155653)) (lf 10920940892388331929608) (lf 8486466157489704943750) (lf 2056403)) (node (node (lf 110512261243017) (lf 123157382692916) (lf 110512261243017) (lf 110512261243017)) (lf 35737416605737) (lf 53331750412305) (lf 3318163)) (node (node (lf 14429642899) (lf 15301697636) (lf 14429642899) (lf 14429642899)) (lf 136902151184553) (lf 15101255887) (lf 3547567)) (node (lf 88521357631633) (lf 12819226783) (lf 66528037642341) (lf 3391869))) (node (node (node (lf 1122437) (lf 138549069316126) (lf 1122437) (lf 1122437)) (lf 10994736881380318609442) (lf 1044949476249731208) (lf 140754200363192)) (node (node (lf 97316511015053) (lf 15772155968) (lf 97316511015053) (lf 97316511015053)) (lf 106114751733905) (lf 1761491) (lf 3424537)) (node (node (lf 828750302635278472) (lf 16643981424) (lf 828750302635278472) (lf 828750302635278472)) (lf 35738222026781) (lf 1585320401323032608) (lf 3260747)) (node (lf 123708011454617) (lf 106115557171361) (lf 136904835899593) (lf 13087408144))) (node (node (node (lf 11208351879) (lf 15301640227) (lf 11208351879) (lf 11208351879)) (lf 7315365933) (lf 6241787981) (lf 1153060609606910172)) (node (node (lf 12147990675) (lf 1925315) (lf 12147990675) (lf 12147990675)) (lf 169328817643556) (lf 6241869851) (lf 3309863)) (node (lf 14832345229) (lf 139101174472891) (lf 13134568226422339960868) (lf 3473761)) (node (lf 55528088969221) (lf 1728707) (lf 1941613) (lf 98966247473176))) (node (node (node (lf 79791760605864921497911300) (lf 13087604776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243495) (lf 5436465223) (lf 17249050817)) (node (node (lf 47830433718291) (lf 123159664394326) (lf 47830433718291) (lf 47830433718291)) (lf 104465551376534) (lf 14832853149) (lf 3375413)) (node (lf 18144022437905) (lf 1564735) (lf 1071984270166999238) (lf 3408241)) (node (lf 1368103) (lf 47834058006599) (lf 1135037413930401964) (lf 10940022812)))) (node (node (node (node (lf 1335429) (lf 105563719991326) (lf 1335429) (lf 1335429)) (lf 101716705222823) (lf 12101532530700077023300) (lf 1728691)) (node (node (lf 86321394720901) (lf 15772057652) (lf 86321394720901) (lf 86321394720901)) (lf 35737416572945) (lf 62127843385361) (lf 3482023)) (node (node (lf 14429642887) (lf 138553766936676) (lf 14429642887) (lf 14429642887)) (lf 1531963) (lf 15101190303) (lf 3293509)) (node (lf 106113677910169) (lf 1581121) (lf 66527500738601) (lf 3506557))) (node (node (node (lf 1351813) (lf 12080930868) (lf 1351813) (lf 1351813)) (lf 1925293) (lf 12175328519692063703106) (lf 2056411)) (node (node (lf 7674638256168252850316) (lf 13422362691) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 864788446912512144) (lf 14430134419) (lf 3277083)) (node (lf 10404369013426366930962) (lf 35738221977629) (lf 17248821457) (lf 3211601)) (node (lf 1335331) (lf 141300197630113) (lf 1117020816129425608) (lf 125353990062096))) (node (node (node (lf 13356032135) (lf 1925155) (lf 13356032135) (lf 13356032135)) (lf 11879686285) (lf 14027432133) (lf 1153060608667254972)) (node (node (lf 12147990681) (lf 16644595832) (lf 12147990681) (lf 12147990681)) (lf 12819308723) (lf 1794203) (lf 3457321)) (node (lf 10551816850933027127318) (lf 106115557138605) (lf 1062977070778040516) (lf 3391845)) (node (lf 88255274378863047984037892) (lf 55530236715013) (lf 68727060930637) (lf 109961363914776))) (node (node (node (lf 92919001325703) (lf 125355600674856) (lf 92919001325703) (lf 92919001325703)) (lf 12819243183) (lf 14027448519) (lf 141304224751841)) (node (node (lf 47830836371475) (lf 15772336214) (lf 47830836371475) (lf 47830836371475)) (lf 16711622837) (lf 15101304989) (lf 3506485)) (node (lf 53328528793617) (lf 1432179320012783646) (lf 1071983720075411622) (lf 3506545)) (node (lf 127005338443943) (lf 118211393167559) (lf 13503516619794991923246) (lf 10469531676)))) (node (node (node (node (lf 1597575) (lf 117658348077086) (lf 1597575) (lf 1597575)) (lf 128104984289417) (lf 12101532530700077006856) (lf 843863)) (node (node (lf 918828892453707908) (lf 12885450816) (lf 918828892453707908) (lf 918828892453707908)) (lf 91882494582086001678942224) (lf 123709085573321) (lf 3293449)) (node (node (lf 1261025489527685128) (lf 136354877866086) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12819341499) (lf 1794207) (lf 3342663)) (node (lf 88521223381137) (lf 1441187619047702576) (lf 62129453998121) (lf 85771570872336))) (node (node (node (lf 1543577607) (lf 1335363) (lf 1543577607) (lf 1543577607)) (lf 1532067) (lf 1925325) (lf 208915598770268)) (node (node (lf 1237139) (lf 15033172035) (lf 1237139) (lf 1237139)) (lf 1532083) (lf 14765670596) (lf 3359007)) (node (lf 981886983952621714) (lf 68723839311901) (lf 15504023779) (lf 3178845)) (node (lf 1368227) (lf 9445602264933595480224) (lf 1117020815994978472) (lf 9664593936))) (node (node (node (lf 40133852209159) (lf 1335408) (lf 40133852209159) (lf 40133852209159)) (lf 15906218149) (lf 14832738501) (lf 17248936127)) (node (node (lf 1482905) (lf 123158724870216) (lf 1482905) (lf 1482905)) (lf 12416508055) (lf 68725718605853) (lf 3195179)) (node (lf 10805829783) (lf 139101174472877) (lf 1062977070777794724) (lf 3539301)) (node (lf 125906229469349) (lf 125907840344261) (lf 110016824881924623630434348) (lf 126454038577176))) (node (node (node (lf 92918464454789) (lf 11275206696) (lf 92918464454789) (lf 92918464454789)) (lf 16040452263) (lf 16040714439) (lf 1157563659344150720)) (node (node (lf 118207768879251) (lf 125359358771296) (lf 118207768879251) (lf 118207768879251)) (lf 12416524441) (lf 16980353229) (lf 3277119)) (node (lf 53328528777241) (lf 12953575599) (lf 57731273498697) (lf 3424633)) (node (lf 15503581351) (lf 118210990497927) (lf 1076488969238724782) (lf 123155772080156)))) (node (node (node (node (lf 1089541) (lf 10604077086) (lf 1089541) (lf 1089541)) (lf 8560118005452542083208) (lf 936859236700815496) (lf 17181909224)) (node (node (lf 96217938927759) (lf 123158187999296) (lf 96217938927759) (lf 96217938927759)) (lf 106114751783057) (lf 114912724066449) (lf 3277079)) (node (node (lf 1261025489527685128) (lf 16643981419) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16845856923) (lf 1008926177661403294) (lf 3490121)) (node (lf 123705863938193) (lf 1441187618913386528) (lf 128108608659625) (lf 92368640737296))) (node (node (node (lf 9597689991) (lf 14362001443) (lf 9597689991) (lf 9597689991)) (lf 3288703013) (lf 1925339) (lf 1711436585126035516)) (node (node (lf 12013723795) (lf 15435874371) (lf 12013723795) (lf 12013723795)) (lf 169328817643556) (lf 14430134471) (lf 3162407)) (node (lf 10478164998020239958028) (lf 68723570745373) (lf 59930162274341) (lf 3318163)) (node (lf 29140078370853) (lf 565315) (lf 1941739) (lf 86871619387416))) (node (node (node (lf 22541666230281) (lf 16912769148) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 14832738445) (lf 1958079)) (node (node (lf 1482885) (lf 15772221512) (lf 1482885) (lf 1482885)) (lf 104465954128038) (lf 12839366271999406604316) (lf 3326251)) (node (lf 1318945) (lf 139100905971869) (lf 131407277777095) (lf 3342701)) (node (lf 6641602578041397330052) (lf 15369609413) (lf 130307497500845) (lf 136349643374616))) (node (node (node (lf 110512261111941) (lf 12080144436) (lf 110512261111941) (lf 110512261111941)) (lf 35737416622121) (lf 1712209) (lf 3227907)) (node (node (lf 10268893319) (lf 15033303136) (lf 10268893319) (lf 10268893319)) (lf 106115288703129) (lf 9298167940976811278492) (lf 3440961)) (node (lf 35736342700049) (lf 12953575599) (lf 62129454243881) (lf 3539321)) (node (lf 26940786647049) (lf 127008023044231) (lf 13577312605488510992432) (lf 15771861020))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10940039198) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331913224) (lf 1646665) (lf 2056371)) (node (node (lf 1155085) (lf 125356405981236) (lf 1155085) (lf 1155085)) (lf 62125695672361) (lf 62128917192781) (lf 3326211)) (node (node (lf 10671546503) (lf 15772450916) (lf 10671546503) (lf 10671546503)) (lf 136902151184537) (lf 1843415) (lf 3178821)) (node (lf 106113677910173) (lf 1564847) (lf 62129454227529) (lf 3416479))) (node (node (node (lf 11074084997) (lf 11274616867) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 630851) (lf 2072827)) (node (node (lf 6493974569610265067656) (lf 12885819456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 864788446912544936) (lf 1794259) (lf 3473689)) (node (node (lf 17044376608787) (lf 16912449648) (lf 17044376608787) (lf 17044376608787)) (lf 68723839311931) (lf 193520556703776) (lf 3293515)) (node (lf 123708011454609) (lf 106115557105825) (lf 136904835899561) (lf 109960827043856))) (node (node (node (lf 13355835527) (lf 15302156388) (lf 13355835527) (lf 13355835527)) (lf 90673421238059478307602444) (lf 5436448781) (lf 1153060609606910140)) (node (node (lf 1286291) (lf 917571) (lf 1286291) (lf 1286291)) (lf 12685090997) (lf 190221686366234) (lf 3326247)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 130307766132933) (lf 3490145)) (node (lf 55528894341157) (lf 1859779) (lf 68727060930661) (lf 105563317338136))) (node (node (node (lf 84122371432583) (lf 109962437656616) (lf 84122371432583) (lf 84122371432583)) (lf 7449468967) (lf 7449747535) (lf 17249018081)) (node (node (lf 17044108140551) (lf 125358687682646) (lf 17044108140551) (lf 17044108140551)) (lf 12953526453) (lf 139103053766813) (lf 3391797)) (node (lf 35736342749209) (lf 35738356244511) (lf 1071984270166999206) (lf 3441009)) (node (lf 56628003282983) (lf 56630151028807) (lf 1957999) (lf 92369446043676)))) (node (node (node (node (lf 1597573) (lf 10603749406) (lf 1597573) (lf 1597573)) (lf 128104984289447) (lf 99135754491495030974873608) (lf 137454121795762)) (node (node (lf 112709673787525) (lf 12080513076) (lf 112709673787525) (lf 112709673787525)) (lf 62126769446953) (lf 62128917192721) (lf 3514795)) (node (node (lf 7895918115861830975622) (lf 15435915366) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4228358203) (lf 1843359) (lf 3342661)) (node (lf 123705863954585) (lf 35738356260913) (lf 57731139051561) (lf 3539325))) (node (node (node (lf 1613957) (lf 12885426211) (lf 1613957) (lf 1613957)) (lf 1433763) (lf 1695949) (lf 2056379)) (node (node (lf 7674638256168252850312) (lf 13423370312) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 864788446778294416) (lf 1810643) (lf 3391773)) (node (lf 102815008792731) (lf 68723839311925) (lf 15101206689) (lf 3293521)) (node (lf 303139) (lf 7121298999747529801888) (lf 1117020816129425576) (lf 126453501706256))) (node (node (node (lf 7305658333200028598407) (lf 1335403) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 14832771277) (lf 17249034479)) (node (node (lf 1286297) (lf 16912449603) (lf 1286297) (lf 1286297)) (lf 12416606375) (lf 1810525) (lf 3506473)) (node (lf 10551816850933027127310) (lf 106115557138589) (lf 1062977070778040484) (lf 3424613)) (node (lf 99517413531813) (lf 11953832472922519257092) (lf 68727060930605) (lf 117657945423896))) (node (node (node (lf 110511187370119) (lf 126455112319016) (lf 110511187370119) (lf 110511187370119)) (lf 11879702671) (lf 1712335) (lf 141304224751809)) (node (node (lf 10256777031044682629126) (lf 14362214486) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12953526441) (lf 139103322218701) (lf 3522869)) (node (lf 53330676293663) (lf 12953575611) (lf 1908841) (lf 3539313)) (node (lf 11342766215) (lf 127007486189767) (lf 16040911055) (lf 13087506460)))) (node (node (node (node (lf 1335443) (lf 123155906297886) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 128106595147913) (lf 2039929)) (node (node (lf 17043571204103) (lf 13087801408) (lf 17043571204103) (lf 17043571204103)) (lf 91882494649641645491191824) (lf 114912858284177) (lf 3178765)) (node (node (lf 1261025489527685128) (lf 138553901154406) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12685107379) (lf 1761487) (lf 3408201)) (node (lf 106113677893785) (lf 1441187619047702560) (lf 66527500509225) (lf 86871082516496))) (node (node (node (lf 2617319431) (lf 1597603) (lf 2617319431) (lf 2617319431)) (lf 1925307) (lf 1695939) (lf 208915598770236)) (node (node (lf 1466515) (lf 15033983072) (lf 1466515) (lf 1466515)) (lf 1466515) (lf 1761367) (lf 3522847)) (node (lf 1286173) (lf 33538661785629) (lf 8634112179769926238370) (lf 3277149)) (node (lf 1466531) (lf 9445602264933327044768) (lf 1925227) (lf 136349106503696))) (node (node (node (lf 40133315338245) (lf 16643981347) (lf 40133315338245) (lf 40133315338245)) (lf 15906349229) (lf 15906480325) (lf 2105535)) (node (node (lf 12147990661) (lf 125357748158536) (lf 12147990661) (lf 12147990661)) (lf 12819259559) (lf 68725987057741) (lf 3244331)) (node (lf 12819095703) (lf 139101174472861) (lf 1892455) (lf 3178861)) (node (lf 125905424130181) (lf 15369576645) (lf 110016824868412175078228012) (lf 10201423896))) (node (node (node (lf 110510650499205) (lf 136350717116456) (lf 110510650499205) (lf 110510650499205)) (lf 16040583343) (lf 13893165199) (lf 3162371)) (node (node (lf 87421443301511) (lf 126458870415456) (lf 87421443301511) (lf 87421443301511)) (lf 16711622825) (lf 14832738461) (lf 3350935)) (node (lf 35736342732817) (lf 12953575583) (lf 57731273498665) (lf 3449251)) (node (lf 15503515783) (lf 127007083520135) (lf 62129722695729) (lf 125354795368476)))) (node (node (node (node (lf 2483101701) (lf 15771877406) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 140754200363192)) (node (node (lf 113810124972175) (lf 125357211287616) (lf 113810124972175) (lf 113810124972175)) (lf 106114751766697) (lf 123709085556881) (lf 3293463)) (node (node (lf 153933775577096) (lf 16644923512) (lf 153933775577096) (lf 153933775577096)) (lf 9224227824150620029082) (lf 1843297) (lf 3539273)) (node (lf 123708011454621) (lf 106115691421873) (lf 136904835915977) (lf 98965710602256))) (node (node (node (lf 10134560903) (lf 14362632278) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 1053962173398220994) (lf 141304224768221)) (node (node (lf 10537345171) (lf 15436636262) (lf 10537345171) (lf 10537345171)) (lf 20670021685) (lf 14430036119) (lf 3211559)) (node (lf 10805813389) (lf 95509714816837451367415836) (lf 1603340847951945796) (lf 3375457)) (node (lf 55528357437477) (lf 581699) (lf 1958123) (lf 10200834072))) (node (node (node (lf 40133852274697) (lf 98967321215016) (lf 40133852274697) (lf 40133852274697)) (lf 4228259887) (lf 15906480269) (lf 140754267521214)) (node (node (lf 810733705035399300) (lf 13422690376) (lf 810733705035399300) (lf 810733705035399300)) (lf 104465954128022) (lf 12839492372788972978204) (lf 3522861)) (node (lf 18144022470681) (lf 139100905906333) (lf 131407277777063) (lf 3162479)) (node (lf 8412490009117514285188) (lf 15369543813) (lf 139104127393965) (lf 138548666662936))) (node (node (node (lf 92919001391241) (lf 13087703092) (lf 92919001391241) (lf 92919001391241)) (lf 62125695688745) (lf 53331750412361) (lf 3252619)) (node (node (lf 118207768879239) (lf 136354475212896) (lf 118207768879239) (lf 118207768879239)) (lf 136902151184565) (lf 15101288663) (lf 3473729)) (node (lf 53328528744465) (lf 12953575583) (lf 66527500755017) (lf 3187075)) (node (lf 57727112224777) (lf 8486466157489772093634) (lf 13577312605488510795824) (lf 10469900316))))) (node (node (node (node (node (lf 1106053) (lf 92369580261406) (lf 1106053) (lf 1106053)) (lf 101716168335525) (lf 44535120453701) (lf 1859795)) (node (node (lf 42333143932933) (lf 126455917625396) (lf 42333143932933) (lf 42333143932933)) (lf 35737416605713) (lf 62128917192777) (lf 3350935)) (node (node (lf 118208171532423) (lf 15301738596) (lf 118208171532423) (lf 118208171532423)) (lf 136901614182553) (lf 15101255839) (lf 3195205)) (node (lf 123705863954589) (lf 1564831) (lf 62129454227497) (lf 3441021))) (node (node (node (lf 1155205) (lf 11275624488) (lf 1155205) (lf 1155205)) (lf 1417379) (lf 745551) (lf 16980599003)) (node (node (lf 7674566190327676371080) (lf 136352327729216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 797232803100295312) (lf 1728659) (lf 3490073)) (node (node (lf 32437673631771) (lf 138555109113976) (lf 32437673631771) (lf 32437673631771)) (lf 68723570860085) (lf 1585320401323032608) (lf 3342667)) (node (lf 8264866511433774596240) (lf 141300197728433) (lf 128108474212521) (lf 117657408552976))) (node (node (node (lf 11208417415) (lf 15435874339) (lf 11208417415) (lf 11208417415)) (lf 11879686309) (lf 6241755205) (lf 1153060609606779068)) (node (node (lf 1482899) (lf 1597552) (lf 1482899) (lf 1482899)) (lf 12416622757) (lf 1810651) (lf 3408169)) (node (lf 34636696870935) (lf 139100906021045) (lf 130307766132901) (lf 3514795)) (node (lf 55528894275589) (lf 1613893) (lf 62129722662989) (lf 10201096216))) (node (node (node (lf 92918464454791) (lf 117659019165736) (lf 92918464454791) (lf 92918464454791)) (lf 7449600047) (lf 5436465167) (lf 17249018049)) (node (node (lf 47830836387863) (lf 126458199326806) (lf 47830836387863) (lf 47830836387863)) (lf 12416622761) (lf 15101305037) (lf 3424565)) (node (lf 53328528793625) (lf 35738356146207) (lf 1044962122311188646) (lf 3457393)) (node (lf 10847144907794593103878) (lf 56630687899719) (lf 62129856897103) (lf 98966515908636)))) (node (node (node (node (lf 1204359) (lf 13087522846) (lf 1204359) (lf 1204359)) (lf 101716168335497) (lf 12101532526851584983048) (lf 991335)) (node (node (lf 112710479126669) (lf 136351522422836) (lf 112710479126669) (lf 112710479126669)) (lf 62125695639569) (lf 101553310987325458780586000) (lf 3547567)) (node (node (lf 1253401) (lf 15772467302) (lf 1253401) (lf 1253401)) (lf 4094124059) (lf 1794263) (lf 3227975)) (node (lf 106113677910161) (lf 35738221944865) (lf 66528037642313) (lf 3383707))) (node (node (node (lf 13221798021) (lf 12886237248) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 1679555) (lf 2072701)) (node (node (lf 7674638256168252833928) (lf 14362001475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482931) (lf 1728709) (lf 3490077)) (node (lf 120407194837147) (lf 35738221912093) (lf 17248821409) (lf 3359063)) (node (lf 319523) (lf 9445602264933595545776) (lf 1049465172316979368) (lf 9664552976))) (node (node (node (lf 1122313) (lf 1925283) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 15906513101) (lf 2105595)) (node (node (lf 12147957893) (lf 16913031292) (lf 12147957893) (lf 12147957893)) (lf 12416606359) (lf 68725987057755) (lf 3522857)) (node (lf 10551816850933027094542) (lf 139101174472885) (lf 1044961022799544484) (lf 3457381)) (node (lf 95119098552453) (lf 11953940561512599404548) (lf 68726792429645) (lf 123155503644696))) (node (node (node (lf 110512261111943) (lf 11275165736) (lf 110512261111943) (lf 110512261111943)) (lf 16040468655) (lf 16040730831) (lf 141304224555201)) (node (node (lf 87421443301523) (lf 136353804124246) (lf 87421443301523) (lf 87421443301523)) (lf 12953526425) (lf 123709890863261) (lf 3178813)) (node (lf 18143888220177) (lf 106115691405471) (lf 62129454243941) (lf 3252619)) (node (lf 15503532199) (lf 113812943986823) (lf 16040911023) (lf 109961632350236)))) (node (node (node (node (lf 1597587) (lf 125354929586206) (lf 1597587) (lf 1597587)) (lf 8560118009301034123428) (lf 128107132035209) (lf 25233924200)) (node (node (lf 87420906365063) (lf 109964048269376) (lf 87420906365063) (lf 87420906365063)) (lf 106114751783081) (lf 123709085573265) (lf 3457297)) (node (node (lf 153933775577110) (lf 917611) (lf 153933775577110) (lf 153933775577110)) (lf 16845889723) (lf 1761439) (lf 3424585)) (node (lf 123705863938201) (lf 11806208975238779502624) (lf 136904835916005) (lf 9663963152))) (node (node (node (lf 2617434119) (lf 13422362659) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430754) (lf 1925327) (lf 208915598639164)) (node (node (lf 1728659) (lf 15301640259) (lf 1728659) (lf 1728659)) (lf 1482805) (lf 5839052823) (lf 3227941)) (node (lf 51131384569869) (lf 68723570810925) (lf 1876069) (lf 3293533)) (node (lf 1859747) (lf 9445602263833815416992) (lf 893035) (lf 138548129792016))) (node (node (node (lf 22541666164741) (lf 16644333688) (lf 22541666164741) (lf 22541666164741)) (lf 8707709976289488437388) (lf 13758931085) (lf 2056431)) (node (node (lf 1286277) (lf 126457259802696) (lf 1286277) (lf 1286277)) (lf 12013854871) (lf 53332555702301) (lf 3260715)) (node (lf 12819095695) (lf 103915996946589) (lf 61029808136231) (lf 3195245)) (node (lf 125906229502117) (lf 13490495621) (lf 139104127590605) (lf 15771828248))) (node (node (node (lf 92919001325701) (lf 138549740404776) (lf 92919001325701) (lf 92919001325701)) (lf 8781505959783715618958) (lf 1958095) (lf 3187075)) (node (node (lf 10671562903) (lf 15033262176) (lf 10671562903) (lf 10671562903)) (lf 16711622809) (lf 16980353181) (lf 3375425)) (node (lf 53328528777233) (lf 1581247) (lf 66528037642343) (lf 3473785)) (node (lf 8486285992611741450374) (lf 127008023109831) (lf 62129722499121) (lf 126454307012636)))) (node (node (node (node (lf 4630585349) (lf 10604118046) (lf 4630585349) (lf 4630585349)) (lf 483375) (lf 1044945627757707400) (lf 17181909176)) (node (node (lf 927837191354310790) (lf 126456722931776) (lf 927837191354310790) (lf 927837191354310790)) (lf 97318390276241) (lf 123709085524113) (lf 3375385)) (node (node (lf 10805780631) (lf 16912449643) (lf 10805780631) (lf 10805780631)) (lf 1548349) (lf 193520556802128) (lf 3162443)) (node (lf 106113677861009) (lf 106115691421857) (lf 136904835915945) (lf 105562780467216))) (node (node (node (lf 11208302727) (lf 15033172003) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 1679437) (lf 141304224768189)) (node (node (lf 12147957907) (lf 1925187) (lf 12147957907) (lf 12147957907)) (lf 20669964324) (lf 118211594469526) (lf 3227943)) (node (lf 12684894365) (lf 106115557187765) (lf 1603340847951945764) (lf 3408225)) (node (lf 29139809902597) (lf 1614019) (lf 1925347) (lf 10939990040))) (node (node (node (lf 40134926016521) (lf 105564391079976) (lf 40134926016521) (lf 40134926016521)) (lf 3288719375) (lf 8707854109071898083468) (lf 17249050873)) (node (node (lf 1237015) (lf 136352864600136) (lf 1237015) (lf 1237015)) (lf 101167016493206) (lf 15101305051) (lf 3178801)) (node (lf 35736342749213) (lf 7084401006900703232156) (lf 128108608413863) (lf 3285391)) (node (lf 8412526037914533249156) (lf 8412634141899923931268) (lf 1135037413930598604) (lf 86871887822876))) (node (node (node (lf 110511187435657) (lf 109963242962996) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622097) (lf 62127843434569) (lf 3260675)) (node (node (lf 14429659287) (lf 138553498501216) (lf 14429659287) (lf 14429659287)) (lf 136901614280873) (lf 1843419) (lf 3506497)) (node (lf 53330676293657) (lf 12819325087) (lf 66527500754985) (lf 3219847)) (node (lf 10920940892388331929636) (lf 7896134315035445444742) (lf 13577312605488242360368) (lf 136349911810076))))) (node (node (node (node (node (lf 1204357) (lf 98966650126366) (lf 1204357) (lf 1204357)) (lf 92919941079177) (lf 40136939708425) (lf 1859763)) (node (node (lf 9887797121270329483268) (lf 12080472116) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62126769446957) (lf 53331750363153) (lf 3416479)) (node (node (lf 14429708439) (lf 136354743648356) (lf 14429708439) (lf 14429708439)) (lf 9150449853405299277976) (lf 1843407) (lf 3227973)) (node (lf 88521357598865) (lf 12819226783) (lf 66527500738633) (lf 3473789))) (node (node (node (lf 11074117765) (lf 12080021539) (lf 11074117765) (lf 11074117765)) (lf 1532077) (lf 876623) (lf 16980598971)) (node (node (lf 7674638247921714299016) (lf 138551351017536) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 864788446912544912) (lf 14698602707) (lf 3522841)) (node (lf 50029859676187) (lf 35738221977645) (lf 17248821469) (lf 3178833)) (node (lf 8265006124671624773776) (lf 141300197695665) (lf 136904835670185) (lf 123154966773776))) (node (node (node (lf 13355901063) (lf 15436374118) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 7315628109) (lf 1139548160517701820)) (node (node (lf 10537345157) (lf 16643981379) (lf 10537345157) (lf 10537345157)) (lf 846777897163571364) (lf 2056411) (lf 3424553)) (node (lf 10551681742394114621454) (lf 139100906021021) (lf 130307497435301) (lf 3539297)) (node (lf 88253503491431971867082756) (lf 55530505183301) (lf 62129722662957) (lf 13087473688))) (node (node (node (lf 110510650499207) (lf 123156577386536) (lf 110510650499207) (lf 110510650499207)) (lf 11879702695) (lf 7449731143) (lf 17248821441)) (node (node (lf 47830433718279) (lf 14362173526) (lf 47830433718279) (lf 47830433718279)) (lf 12416622745) (lf 16980386013) (lf 3473717)) (node (lf 35736342749201) (lf 1432179870104240174) (lf 1071984270166769830) (lf 3482023)) (node (lf 11745435815) (lf 98531217785703672605851654) (lf 62129856897071) (lf 105563585773596)))) (node (node (node (node (lf 1335431) (lf 109961766567966) (lf 1335431) (lf 1335431)) (lf 128105521225897) (lf 12101532530700077023240) (lf 991319)) (node (node (lf 112711552966797) (lf 138550545711156) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446929) (lf 101553901283135817486237712) (lf 3383707)) (node (node (lf 18143619768329) (lf 15435956326) (lf 18143619768329) (lf 18143619768329)) (lf 4228341787) (lf 14698602655) (lf 3293511)) (node (lf 123708011454623) (lf 11806208975238779502624) (lf 66528037642281) (lf 83572547584016))) (node (node (node (lf 1105927) (lf 1597475) (lf 1105927) (lf 1105927)) (lf 1925295) (lf 1794253) (lf 68726792364093)) (node (node (lf 150634838016019) (lf 14362894422) (lf 150634838016019) (lf 150634838016019)) (lf 12550840499) (lf 1810629) (lf 3522845)) (node (lf 981871590655615122) (lf 68723839311917) (lf 1153045214430625952) (lf 3359067)) (node (lf 1351843) (lf 9445602264933595545760) (lf 1117020816129196200) (lf 15771762704))) (node (node (node (lf 22541666164743) (lf 917539) (lf 22541666164743) (lf 22541666164743)) (lf 11611185293) (lf 14027432077) (lf 2105583)) (node (node (lf 1253509) (lf 117661166649416) (lf 1253509) (lf 1253509)) (lf 12819308695) (lf 53332555816989) (lf 3162411)) (node (lf 88521357615255) (lf 106115557073053) (lf 1062975421309026468) (lf 3506533)) (node (lf 125905692598437) (lf 13758963909) (lf 68726792429613) (lf 125354526933016))) (node (node (node (lf 84122371432581) (lf 15771959336) (lf 84122371432581) (lf 84122371432581)) (lf 12819226791) (lf 1695943) (lf 141303956119745)) (node (node (lf 10268893331) (lf 138552827412566) (lf 10268893331) (lf 10268893331)) (lf 16711688377) (lf 139103322218653) (lf 3211583)) (node (lf 35736342732825) (lf 12953575611) (lf 66527500755045) (lf 3408249)) (node (lf 127004935774343) (lf 127008023060679) (lf 16040714415) (lf 117658213859356)))) (node (node (node (node (lf 873787397950718084) (lf 126454441230366) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 1044949476249747652) (lf 141303956185273)) (node (node (lf 96216999387271) (lf 117660629778496) (lf 96216999387271) (lf 96216999387271)) (lf 97318524493969) (lf 123709085556937) (lf 3490067)) (node (node (lf 153933305790472) (lf 1925232) (lf 153933305790472) (lf 153933305790472)) (lf 12550824091) (lf 1695903) (lf 3457353)) (node (lf 106113677893777) (lf 1441187619047604256) (lf 128108608659657) (lf 10939924496))) (node (node (node (lf 4765048839) (lf 13423108168) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 1794243) (lf 1711436585126035516)) (node (node (lf 10403111059) (lf 15302418532) (lf 10403111059) (lf 10403111059)) (lf 169328817643556) (lf 188022327394326) (lf 3309861)) (node (lf 10478164998020239958042) (lf 68723570810909) (lf 59930430971941) (lf 3342685)) (node (lf 1351717) (lf 1597507) (lf 909419) (lf 85772107743256))) (node (node (node (lf 40133852209157) (lf 16912449571) (lf 40133852209157) (lf 40133852209157)) (lf 1433647) (lf 15906611405) (lf 16846282943)) (node (node (lf 1482909) (lf 13422649416) (lf 1482909) (lf 1482909)) (lf 12819161239) (lf 68725987057693) (lf 3309867)) (node (lf 7010483411371519295630) (lf 139100905971885) (lf 128108608643271) (lf 3309933)) (node (lf 125906229436549) (lf 125907571875973) (lf 139104127590573) (lf 10201464856))) (node (node (node (lf 110511187370117) (lf 105565196386356) (lf 110511187370117) (lf 110511187370117)) (lf 1450033) (lf 1695887) (lf 3195139)) (node (node (lf 118208171548823) (lf 15772418144) (lf 118208171548823) (lf 118208171548823)) (lf 106115288703145) (lf 139103053652125) (lf 3408193)) (node (lf 53330676293661) (lf 106115691307167) (lf 62129454243913) (lf 3506553)) (node (lf 1384489) (lf 127007486173319) (lf 13577312605488510992464) (lf 10469859356)))) (node (node (node (node (lf 4630814725) (lf 136350046027806) (lf 4630814725) (lf 4630814725)) (lf 876591) (lf 1044949476249747592) (lf 16712007864)) (node (node (lf 82209907429036952849055752) (lf 12885778496) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751766673) (lf 1008921229322191048) (lf 3408153)) (node (node (lf 12416458905) (lf 16913358972) (lf 12416458905) (lf 12416458905)) (lf 35738222026805) (lf 193520556802080) (lf 3244363)) (node (lf 123705863905425) (lf 106115557171377) (lf 128108608430249) (lf 9664225296))) (node (node (node (lf 13355786375) (lf 15033720928) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 5436448837) (lf 141304224653533)) (node (node (lf 1253523) (lf 1597547) (lf 1253523) (lf 1253523)) (lf 169328817643556) (lf 1794139) (lf 3260711)) (node (lf 14832378013) (lf 106115557187741) (lf 1603338648727093284) (lf 3440993)) (node (lf 55528894308389) (lf 1630403) (lf 2056427) (lf 92369177608216))) (node (node (node (lf 40134926082057) (lf 11274838056) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 1695823) (lf 17249050849)) (node (node (lf 17044108140563) (lf 138551887888456) (lf 17044108140563) (lf 17044108140563)) (lf 104465954029718) (lf 16980353243) (lf 3211569)) (node (lf 53328528793629) (lf 9298023808194401632412) (lf 127008828350631) (lf 3342703)) (node (lf 8412526040113556504708) (lf 1630279) (lf 1067481769849749676) (lf 10469269532))) (node (node (node (lf 110512261177481) (lf 117659824472116) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446959) (lf 62128917192783) (lf 3293443)) (node (node (lf 10671546515) (lf 126459138850916) (lf 10671546515) (lf 10671546515)) (lf 106115288604825) (lf 15101288607) (lf 3522881)) (node (lf 53330676293649) (lf 1564859) (lf 57731273269289) (lf 3375485)) (node (lf 10920940888539839889416) (lf 8486430125394151096454) (lf 13577312604388730732592) (lf 138548935098396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191c493c4f50ff9 0x1cfa494c31d0652 0x147c495c6a10ee6 0x24be15682da925b) (w 0xdbe1b783790469 0x14ba498c59f0835 0x1e0c3a449338cce 0x12da49ac7610e93)) (q (w 0x1a3e34e868f0e5a 0x1e3439649378232 0x24ee3c187809273 0x24fe318893d8e7a) (w 0x181c2b149418a3e 0xac06180169287 0x188c32049458962 0x3b40798016928f))) (q (q (w 0x252649d876081db 0x1afa4a5c0e5096d 0xc1442e46bf8eba 0x19744a3494d914a) (w 0x254617e861e929f 0x254e33586691131 0x254c47e866f114d 0xdb41bb823492a7)) (q (w 0x1aae3c186aa86ef 0x255631186610c89 0x23ec40f818f1149 0x25663c186f692af) (w 0x229a4adc3031299 0x21ca4aec6650cba 0x25364a6895b05fe 0x25524adc6230c89)))) (q (q (q (w 0x1e3439d495f869a 0x188c1ab864492c3 0x197430c49638cbe 0x1b924b3c59b12cb) (w 0x145440346e58ee6 0x22924b5c87f12d3 0x25b64ae89250cc2 0xb6a4b7c38505bd)) (q (w 0x16843ec4971870a 0x15224b9c7c90f9e 0xbc442e49758b4a 0xbac3e1497785da) (w 0x1cb24bbc9770f7e 0x7b42b2472d92c2 0x15924bcc3ef12c3 0x1d143a1497b87de))) (q (q (w 0x148c4bec6fd0e87 0x1b8a4c0c39512ff 0xadc1c7898392b2 0xe3e3a18520856f) (w 0xaf24c2c73d0a41 0x12f24c3c6870dc6 0xc043ec498987de 0x262e4a687bf0f86)) (q (w 0x190a4c6c3cf0961 0x197c4ad498f8c46 0x264e06887e49323 0x191a4cac29b0469) (w 0x266626589978b82 0x187a4cdc0d110b5 0x1a0434d499d8b4e 0x1a2e34586ac8d03))))) (q (q (q (q (w 0x222a34dc3d31105 0x1ce439146ad81a2 0x267e11084290dae 0x5a4d0c1eb05b9) (w 0xfc400b49a3818a 0x269e1a68644934b 0x1b6611086850db1 0x19124d4c2b305b5)) (q (w 0x189c11a49ab86b2 0x26be1b08396935b 0x10ea4c9c0cb1325 0xe5a4d8c4e109e6) (w 0x107a4d9c52312fa 0x8d24dac41d0892 0x1e0c37149b7848a 0x215446480169373))) (q (q (w 0x26ee3a286e89193 0x1f3a4dec3f10979 0x26aa4dfc7d70b02 0x5a4d5c4f50c46) (w 0xdfc11a49c18566 0x270e4c1839886ff 0x186a4e2c65d0c35 0xefc4d249c785fa)) (q (w 0x6bc0d88218934b 0x1dc63b987709393 0x182416e49cb8df2 0x1b5e36b8220939b) (w 0x23ea4e7c4e71321 0xb724e8c867060a 0x27060f683f31382 0x200e401880d002d)))) (q (q (q (w 0x3de07b80fb01e2 0x20ec45780ed1021 0x135c09c40ed81ee 0x6c40d982dc81ef) (w 0x1b9637287848273 0x274e31a880d8576 0x275e26b89d5866e 0x1e124d8c9b11289)) (q (w 0x1b9431a49d98ee6 0x268a4eec2c113b7 0x275c43e89a381b2 0x131421d84f111be) (w 0x236425089b10fda 0x270c16049df8362 0x27860df828b1387 0x82410282550469))) (q (q (w 0xca44f0886303d2 0x189c31e889511b6 0x234c4eb88df0cd6 0x10ec1ec845308aa) (w 0x2cc43e860b098e 0x12c40158017018a 0x26c43f6817113be 0xff4250861f0c32)) (q (w 0x1240d883bf11b2 0x18d2102c55f0aba 0x35400b463d89ae 0xaea4efc9b1094a) (w 0x1d842ff49e39306 0xbd417487c093cb 0x27a6326860a93cf 0x17042e1854b0f9d)))))) (q (q (q (q (q (w 0x25664ac878093d7 0x1e0c36249ed8726 0x161415c81fd0dc6 0xae24f7c1bf0516) (w 0x1dcc37c46e58dca 0x278c1cc49f18d8e 0x27d6147817f13e7 0x1f3c4fbc3d30a99)) (q (w 0x1f5a4fcc1b7037e 0x108424c878f13ea 0x135c4ee49f5879e 0x1f044fc89fb866e) (w 0x1efc10689f493f3 0x184c19b89f91316 0x19743ed420d8f82 0xba430f420d841a))) (q (q (w 0x187c10686189317 0x27d6165860a841b 0x83421d84a30c52 0x187c4ef87b71316) (w 0x1240d883bf07d6 0x8363ea855f0aba 0xcdc3e1866b0fb5 0x1b8c16049f98652)) (q (w 0x27fe34381b713fb 0x25943ed84d713a5 0x1f042ae861913f2 0x17fc0db89ea93a7) (w 0x1214145859103fa 0x27e60b587b893d7 0x1b143b089eb0fad 0xcac31a87810d0e)))) (q (q (q (w 0xbbc17987c30f7e 0x251426584f50fb6 0x7840d883bf0c02 0x8343e4855f0092) (w 0x1edc3e0855d0c3e 0x11bc1fe494593a6 0xefc165860b0942 0x157430f855f0092)) (q (w 0x12c2106c20d128a 0x262c10649458996 0x1dcc38a420d8aba 0x103c4f5c73f13a7) (w 0x1782501c5231403 0x28162a4854d04a2 0x1b1a503c3570469 0x28263b186c78ee6))) (q (q (w 0x18ca1a2c345140d 0x24fc28e4a078b82 0x1a1c3c086349417 0x283e49e8634941b) (w 0xcac15c4a118a4a 0x1a1c3c086329427 0x28562ea85488f03 0x8d250bc5d50a95)) (q (w 0x14fa1a3c34706b6 0x1a143414a19837e 0x1a16158860a8d07 0x161450dc1bf03f9) (w 0x287e1588234943b 0xe4a510c93d0a49 0x289628f8a2392fa 0x14924f6c9ed0c69))))) (q (q (q (q (w 0x283c28f4a27890a 0x252c396851e9453 0x157430c4a2b82ca 0x28be3158234945b) (w 0xe64518c9590c65 0x39449b4a338656 0x1c663a28718946b 0x1214100840f0d96)) (q (w 0x1a9a365c28b0b22 0x28de08d86a78d1a 0x28e614585c31465 0xed41d9834f06ed) (w 0x37408c4a3b8306 0x28fe04e80aa947b 0x19e633d86790005 0xeb233dc69f0235))) (q (q (w 0x46a520c26f04ce 0x17c365492d925a 0x290e2c5840c8d97 0x291646985c311b5) (w 0x290a523c0590231 0x37408a4a4380be 0x7c450f82da9493 0xab41634a4b8362)) (q (w 0x1b3634686cc949b 0x103a0f4c1e90469 0x17c527c4850b22 0x294e095814294a3) (w 0x1492346c68d0dd5 0x12142044a5593d6 0x1b4e369822094af 0x10a252cc58b1209)))) (q (q (q (w 0xcf411a471f8e3e 0xd541a18234867b 0xd564ac86388687 0x1d043b2c7670ec9) (w 0x297629285ff14b7 0x297e2428a55149d 0x46a530c65d1245 0x1e0c34f4a63809a)) (q (w 0x1d2438947838dc6 0x299e1458a1c94cb 0x1a8c38bc7670e2d 0x1e8a535c11b14d3) (w 0x2932536c4850916 0x1be41cb4a6f85d2 0x17c5358a4e94e3 0x29ce174892e94d7))) (q (q (w 0x1f9a53ac5d70a95 0xa53bc17d02e2 0x1b22339c6750ce6 0x29e635186758ece) (w 0x6dc0df854d1211 0x29f60b8851e94f7 0x1bda517c5bf145d 0x2a061cc8a7f941a)) (q (w 0x6dc0df854d1135 0x28d60b28a349507 0x1be4350c7730d41 0x196a543c115150b) (w 0xbbc44b4a898c46 0x2a363c182bc9517 0x1b8c15d4a8f8236 0x2a4e39e8a918d0e))))))) (q (q (q (q (q (q (w 0x19745164a958a46 0x2a662ae898a952f 0x46254dc3db0a99 0x17c08c4a85950a) (w 0x2a7e1458a32953b 0x2a860df858b03fd 0x26c645089b10fcd 0x1240d883bf13bd)) (q (w 0x1a944dd82ba93bf 0x148a551c1151377 0x462396c4b70e5a 0x135c52a4a6994d2) (w 0x2a96177861e94ab 0x11bc4ef4aa78aba 0x2aa6450820d14ee 0xf3c3438a8313f9))) (q (q (w 0x144428f843b0e7a 0x135c19b8a2b1012 0x11bc4ef83fd0fce 0xf7c1df88971552) (w 0x8342af855d0092 0x7b4553885d1142 0x46c506869e93fb 0x17c53b84d7066e)) (q (w 0x128444a89df1362 0x21744fe83ef07ea 0x6c41df8aa71142 0x26c60f6820d0092) (w 0x15744d88aa5114d 0x1b2c53049b1952e 0x7841ef83eb11be 0x7b443a820d1362)))) (q (q (q (w 0x27fc4fb46cb952e 0x27841cc89090dee 0x1ffc1948a610516 0xefc36589df07fa) (w 0x5f42af855d0092 0x21d448f820d1362 0x2422365ca9703da 0xb045508a7b07b2)) (q (w 0x1a1c34486e30d92 0x131c34f86a30876 0xb2c194860b0236 0x277c30f805f0ffe) (w 0xfbc1fa84a111be 0xefc48f88750d96 0x2a5c2af855d03c2 0x8344d8817d03da))) (q (q (w 0x46c53c8aa08d0f 0x1f8c1ec805f0fe6 0x28a426584d70962 0x16fc26389df0876) (w 0x81430f82cb0c16 0xefc1f783f50942 0x7b42af855d03c2 0x1a1c195820d02fa)) (q (w 0x1cf429146899362 0x1294159860a8d93 0x1b8e51b87468d97 0x216c4fec05f1259) (w 0x1f940b884d705e6 0x1a24447888913be 0xefc1fe861f040a 0x186454c8a97041a))))) (q (q (q (q (w 0x816024855d08de 0x222c344c28b1501 0x5f43f284d70662 0x222442d887713be) (w 0xbcc2378a99041a 0x27fe2ae861f05de 0x27fa506c6e90575 0x27843fd4a2b93ae)) (q (w 0x5c01489f70fe6 0x28ac32687e30d96 0x157c1df81b113be 0xcac106817d05e6) (w 0x12423786191362 0x27fc2ae82050c3e 0x2a041458916840b 0x135c06a87f89457))) (q (q (w 0x21bc36580171456 0x5f419582050b7e 0xefc0d889ff1362 0xbcc024820d0abe) (w 0x223a102c55d0c3e 0x2a6430c82050d0e 0x1492102c55d152e 0x1bc052420d92fa)) (q (w 0x1a1e17a861e80df 0x81610289b18aba 0x2ac051844f093d 0x27fe182861e889f) (w 0x28ae19b815f1451 0x182a53dc5c30c61 0x18ca18bc319062e 0x1ba18cc5cb066a)))) (q (q (q (w 0xa3c1ca406f8112 0x2a0e14483989503 0x27ba54bc3370fcd 0xd2419e4a998656) (w 0x2a9e174861a867b 0x152a554c7850c65 0x802555c54d08a6 0x8c2104aad9412)) (q (w 0x152422685d903b2 0x144421d83d10a9a 0x23841fe80e51026 0x157402483bf0362) (w 0x1f340fb88f70abe 0x2a64478846f1362 0x226432e88fd1102 0x198c0f088f90cca))) (q (q (w 0x187a557c205145a 0x193455784b913ea 0x262c516855f0aba 0x277c3f8455f8aba) (w 0x27d6543839893bf 0xcac4fa816f13bd 0xa2c32e88fd11ee 0x1f34332889911f2)) (q (w 0x81451686631362 0x22022afc55f08de 0x198c2ae855f1316 0xe622afc205145a) (w 0x219a4d8c33102de 0x28b4331855f03da 0x3d416d455f840a 0x1bac15e49df85ea)))))) (q (q (q (q (q (w 0x28b63c586eb8e02 0x16441008a790235 0x17c1004a8780be 0xa7c1b74aaf8b22) (w 0xb1a558c3af076a 0x92c3218603048a 0x2ad6244840e9567 0x2ade0928127133d)) (q (w 0x159255cc66f0c39 0x2af62ca8abb8a62 0x2afe00380050215 0xa92560c5ed0469) (w 0xecc1d7826d048e 0x27664ec874a9587 0x12f2562c02914dd 0x12f2563c1010952))) (q (q (w 0x4044644ac98942 0xd3448f833c9597 0xcfc1a78234959b 0x2b461e2854e959f) (w 0x187a382c77d0e09 0x76c1634ad38b42 0xb72113c227055e 0x268a56ac0470092)) (q (w 0x14c42b149a3877e 0x2b662cd861e95af 0x7d256dc7730ec5 0xf40904add84de) (w 0xb6c56a8adc95bf 0x2b7607e84bd05ba 0xecc1da8371159d 0x2b8e24b852e95c3)))) (q (q (q (w 0x1dcc3a544eb89d6 0x1dce3a2874e8e97 0x2b74572c0fd0271 0x2b9e276852e95bb) (w 0x15a2574c5c30c65 0x156c16c4aeb87be 0xb72576c3750cb6 0x3f4577c4bd0aba)) (q (w 0x78406e82dc95e3 0x1d363b3874c95e7 0x187a57ac0210241 0x2b6c38a4af78b2a) (w 0x99e13383b28e2b 0xebc1da829f06ed 0x2be60f882d895b7 0xb6257dc4e70c91))) (q (q (w 0x11456f4afd86ea 0x26de13489b695bf 0x17fa57fc03f0ac9 0x14ba4a4c6311292) (w 0x1a0c0014b01889a 0x2c0e125854e8d07 0xb62582c05d0821 0x2412133c37104ce)) (q (w 0xb72583c58f0b12 0x2540554b0983e6 0xdfe1c1837e9617 0xb62586c22d06bd) (w 0xe0c32d8b0f84e2 0x9bc16e4b118c46 0x103a137c2ad125e 0xa243d847158e2a))))) (q (q (q (q (w 0x170c5184b138516 0x1bfe38086fe962b 0x24ba58bc4890bfd 0xdd44974b1986fe) (w 0xab458883449637 0x1dce3b986a4963b 0x10601e80410145 0xb6205ac0b50c15)) (q (w 0xd0411a4b1f808a 0x9b45444b2186a2 0x180c32d4b239642 0x170c1aa8394964b) (w 0x1ace38086b2964f 0xe5a594c5430c81 0xcc43f64b2b9396 0x1bfc1cb4b2d91be))) (q (q (w 0x164c2c788da965f 0xab407a89709663 0x10061df84009667 0xfea2f8c5bb0be1) (w 0xefc1ff43fb877e 0x14ce1e1853287ff 0xf721fec3bf07f9 0x6c40fa43dd877a)) (q (w 0x17762dc85dc83eb 0x17822efc5b90bbd 0x6bc0ed45e18b72 0x7660d781d883b7) (w 0x77a0eec1af03b9 0xb8c58d41df835e 0x2cce1738b329637 0x174a4dbc1af136d)))) (q (q (q (w 0x16d42e845d38b6a 0x7960d681e48ba3 0xf9a1e6c3b90799 0x6ac0e343e78776) (w 0xf2e1dc83ca838f 0x7222f4c5b70bd1 0x64403741c98356 0x2cd6179899c80df)) (q (w 0x89a559c3571565 0x63456d42278462 0x27061df89c095b7 0x2c8a515c4d71455) (w 0x19fc0014b23874a 0x19de33b80028cff 0x2ba001c67d0005 0x1b3c11040af8d2e))) (q (q (w 0x1a5e36882208cfb 0x90a110c6d50441 0x1c7421442438db6 0x1b4639084288d9f) (w 0x10a236ac7230851 0x1cbc26144298e4a 0x1ac63c686b08987 0x1a52261c78d0985)) (q (w 0x1d1435246958ece 0x2be3a280ae8d4b 0x90a357c7010d5d 0x1dec35c42438e02) (w 0x1b6e3bd875a8d73 0x1b3a33ec77b0cf9 0x1df43aa46cf8ef6 0x19de3be86768e03)))))))) (q (q (q (q (q (q (q (w 0x1ad234bc77d0d2d 0x1db435e46b58eda 0x1c1e3b687068d7b 0xa386c76d0e19) (w 0x1d7411040038eba 0x1b463ae86d08443 0x1c22348c7390d21 0x1ce438747098e72)) (q (w 0x1c7639c872a8e1f 0x19fa390c7390e69 0x1ce436a467f8e72 0x1b0e37986c28dab) (w 0x5a379c8c1002d 0xf0400b44338866 0xef61de80168783 0x5a391c82f002d))) (q (q (w 0xedc00b4725917e 0xefe1df8016876f 0x5a1e1c3c3002d 0x10dc00b442d885a) (w 0x1cae4308016886f 0x5a397c8b7002d 0x224c00b47359156 0x1d1646680168e73)) (q (w 0x5a3aac8c5002d 0x22ec00b475b915e 0x1d9e3e380168ebb 0x5a3b6c8b3002d) (w 0x1e8400b477b90f6 0x5e3f580168efb 0x10ea00ac0150875 0x2c21d478d9066)))) (q (q (q (w 0x46008843a8017 0x1bca21dc84d0f19 0x6d429946f3909a 0x1c8e0d487228a67) (w 0xeda392c84b0e49 0x6d41e143b79062 0x1cae412872a8787 0x1cd2397c8430e5d)) (q (w 0x20b439c4735906e 0x1d1642c87448e73 0x1d6a3aac8510ea9 0x211c3ae475b9076) (w 0x1d9e3de87668ebb 0x1dea3b6c83f0ed9 0x1e5c3be477b9052 0x5e3f080168efb))) (q (q (w 0x2c8a3c6ca4b05bd 0x6fc15e439b8736 0x1e860df82b88f2f 0x1f1e194832b0ffd) (w 0x23223f0c9b90f41 0x246c0058011002a 0x20be3a4853c8fd7 0x20ce07c80ef1191)) (q (w 0x6fc2e186e50c65 0x13f428380108dcb 0x21ee129864490c3 0xdfc16d48938bbe) (w 0x22be4e583929157 0x22ce05f80cf0e55 0x22de14785c3162d 0x22ee43e83e51109))))) (q (q (q (q (w 0x22fe44585811105 0x23062c0858d11a5 0x231648485811245 0x23362b78581121d) (w 0x292e19583310fc9 0x114c449c8930c81 0x251c3118b178962 0x24ec5744b2389ce)) (q (w 0x158a59cc761166f 0x28242ff4b3b83da 0xa3402c848b0406 0xde61bc83b29413) (w 0xde21cdcb210736 0xde65588b210532 0xeba59ec4f50c89 0x5f451c439b8736))) (q (q (w 0x2d060be8a26967f 0xe625a1c0dd0979 0xa41634b45863a 0x8d411382af168f) (w 0xed41d78ab304d2 0xabe38183ca844f 0x2ace1458b150731 0x2aca5a4c4850821)) (q (w 0x92c4d64b4b82fa 0x89a4d6c6490c8a 0x9440ed4227869a 0x191430182c70052) (w 0x7840fe4b4d8c92 0xab452682d9036e 0xa7c14c8234969f 0x11fc241842896a3)))) (q (q (q (w 0x2d56301864696a7 0x266629289990bfd 0x1bb419d84cf0a3d 0xc2c36c867d16a6) (w 0x171c0dd853c8677 0x1914265851e8ddb 0xa2c1cc4b578c46 0x16d42db85f896b3)) (q (w 0x6b40d581fc96b7 0x2d7e353876a96bb 0x215448d8b510f65 0x3ac001869896c3) (w 0x2d3e1718b4e8d33 0x174e36a87570ba5 0x41c36ac37305b5 0x1dd23abc2ad05c6))) (q (q (w 0x241a5b1c6150cea 0x4525b2c58f0b0a 0x452579c1fd15e6 0xb8c5264b6781be) (w 0x190c22b85de96d3 0x2db628687ea96d7 0x1fca5b7c6a10235 0x35c3ee4b7181ae)) (q (w 0x2dd606b87ee96e7 0x5945bbc51516e5 0x35c53b4b7982e2 0x5c45bc8b7496f7) (w 0xfc406283bc96fb 0x2e0606e89bc96ff 0x14ec29e81c10795 0x29340db8af29707)))))) (q (q (q (q (q (w 0x2e1615682e315e7 0x2df45abc66116ad 0x2d9430a87770e86 0xd9428a87dc970f) (w 0xe5c1cc86ed0676 0x18b415a8b710fce 0x2d743b787490dfe 0x26645ad87790d9a)) (q (w 0x1d943bb87430c46 0x1bb606b86150eea 0x12f25c4c0d90e71 0x14cc1f78b8b9492) (w 0x228444a82ad0c16 0xfbc20c4b8d8942 0x191c30584af0a66 0x203c02685c1055a))) (q (q (w 0xd9410085f91036 0xad419d826104ca 0x12845ad8b5d0c5a 0xe5c4cc848508f2) (w 0x14545c68399065a 0x1b3435386ff0dda 0x26642428b870ef2 0x1d943bb87430c46)) (q (w 0x2d945be86150eea 0x1b343538b848ddb 0xeda5c2c6150ef2 0x31406c81151702) (w 0x1bb41dd8a511152 0x1de43538b7d0942 0x2d9430a87770e32 0x1a9c5be8af28ddb)))) (q (q (q (w 0xab430a87790d9a 0xfb420c4af396ca 0x12bc3ad8011170f 0x31406c84f109be) (w 0x17e402685c10c8e 0x23a413082650402 0x90411f853c971f 0x12144678b8f0676)) (q (w 0xe64311899908f2 0x2bcc1718897072e 0x2d6c37688ad11c6 0x1d243a1876516ba) (w 0x1ddc3ba86ff0d9a 0x2df430a87790ede 0x8fe3168b65056a 0x5c419dc0d70ff9))) (q (q (w 0x2bce22b86448ddb 0x191422b84df0fd5 0x26325bec623131e 0x144c5b6898d89e2) (w 0x1d8c4cc4b8f8942 0x17c2428b6f0e7e 0x2d943118b8f11ba 0x8fe11f88ed0dda)) (q (w 0x2c00880150e71 0x2e4629c85fe9333 0x17c24284110406 0x2e363118b8c9727) (w 0xe6444d88971726 0x1a9c36687190eca 0x1de43bb87750dfe 0x29dc18e8b650c2a))))) (q (q (q (q (w 0x2e5611f834d06b2 0x2d945c98b8f11b9 0x1b1c4e98765120e 0x22941cc86f90df6) (w 0xd6453b8b9511da 0x8fe11f831d069a 0x22604480730159 0xeaa585c0671615)) (q (w 0xb8c16d4b8f85c6 0x2e5e3ab8a76972b 0x2e3a5ccc7571135 0x120c2924b8f86e6) (w 0x13c07181189737 0x16d42db85f6973b 0x6ac29e8840973f 0x2dec5c78b729743))) (q (q (w 0x9dc0ac817102ca 0x41c4044b8f847e 0x2e9602f811a9747 0x2e9e3f683ef0fe9) (w 0x1a9c5d2828b1719 0x2e365b286150ef2 0x2ea60cb81830f25 0x1ddc3a18b571719)) (q (w 0x2e0a5d5cb650c2a 0x225a5d6c71f0e0e 0xa2c5c78bab16ae 0x18543bb8743047e) (w 0x29dc5c64b5796ca 0x2d5c1a68359112e 0x2df21acc23f0516 0x22941a6896d0a26)))) (q (q (q (w 0x8fc145835911da 0x170c29d423f8c5a 0xd661dc88b51196 0x5c40b28b970fb9) (w 0x2e361ba83aa96af 0x229c0b287571041 0x18344894b8f8516 0x237c5c583ef172f)) (q (w 0x1de43538b8f174a 0x2e2e2508b650c2a 0x1ddc5c7c7430a45 0x2eb25d7c6151757) (w 0x1fda5d8c47f0b86 0xd645d88bb381ae 0x2ed606b87e69763 0x13342698bb1175d))) (q (q (w 0x2e2c2e1863109ae 0x2e943b7893b0e92 0x18543bc86a716f2 0x2e6440a4baf96ca) (w 0x2ec61458b9982ca 0x2ede31885f50a49 0x2edc5b8c4d716e1 0x24ec5c58baf1762)) (q (w 0x18543b787770e86 0x1ffa5c5cb65047e 0x1d125d7c17101ae 0x31406c81151702) (w 0x24245c988df175e 0x1c643bc86cd0d4e 0x18543ba87650eee 0x1541e54b818942))))))) (q (q (q (q (q (q (w 0x2eb25d7c2030a82 0x11fc2418631099a 0x1d242e18b930bfe 0x1ddc38c876f1276) (w 0x1d945ad87790d9a 0x2e625c9c6150eea 0x1ddc3a1851f02fa 0xd645c58b811726)) (q (w 0x8fc30a876f0e92 0x2e045c98b7116ca 0x1dbc3a483591716 0x2dc65b2823f0c2a) (w 0x170c31884d716e9 0x24ec5b888ef11c6 0x8fc5b286150ede 0x22458588c896e3))) (q (q (w 0x2c2e06e81168113 0x2502376cb710dd9 0x24944838b818b86 0x1bb63768b71047e) (w 0x249437684d70675 0x2b2a11fc23f16e2 0x19844c7433b8212 0x46401a81fe8ddb)) (q (w 0xd636686a7009e 0xa4c2e887010dbd 0x123c36787268dbf 0x2b2e11e85d08e4f) (w 0x2dc608481010e89 0x7fa5c5c5b50c61 0x18e25c9c1ad0356 0xc8c31a4b998476)))) (q (q (q (w 0x2ec628a8808975b 0x1ddc3a18b790a3d 0x1d5c40e4bb78c2a 0x2eee02a811a9773) (w 0x2ef61a6834b0ffd 0x2dca5dfc6a70ef1 0x2ef65de83b106f6 0x2ef445389ab14ed)) (q (w 0x20825dec17102b2 0x10fc1e54bc18a2a 0x4a6094814a9787 0x29325e2c05f03fd) (w 0x21a5e3c2e3069a 0x1bc41b340878886 0x5340a3830f0442 0x11142238540828f))) (q (q (w 0x110e11e86de86cf 0x227a222c6d90eb1 0x228a223c91d12be 0x1d6649186df8cc2) (w 0x1d6413b81651779 0x2ee45d84bbd847e 0x19141618b1c9773 0x229c41688a10c46)) (q (w 0x5323acc7591636 0x18520a6c25b04ba 0x2f2608c8bbf977e 0x132c3ac8bcb81ba) (w 0x7940ff4bcd83f2 0x110c35c80590126 0x2b2c0a68753028e 0x183429e8bb9047a))))) (q (q (q (q (w 0x1d24358867506ce 0x111c34f869d0d46 0x2ed2049c1150996 0x3743ac41479636) (w 0x2ef45e684cb0126 0x20aa049c23f176e 0x132c049885712be 0xfbc2b04093976e)) (q (w 0x110e1c28820829b 0x52a223c5151039 0x1b4c1b18393061a 0x46a0a5cb9d0cf2) (w 0x18543bc86a703f2 0x1502186c09302fa 0x1c1438083cb1596 0x452247c48f0e52))) (q (q (w 0x1ae630a87790d4e 0x792247c367091d 0x123c29147018c1a 0x1c160a58698891f) (w 0x119438280df088d 0x17c24784270a46 0x1a9c37f82810236 0xd43bb87430d66)) (q (w 0x18543b787490ef2 0x5f414482790d72 0x2edc11f830d1776 0x18543bc86a702fa) (w 0x170432040938126 0x230c049430d8c46 0x103a049c23f109e 0x173c2a0442780be)))) (q (q (q (w 0x1b7438182930796 0x123e2da853c8527 0x8ee2e7823b0c65 0x1f7a382c0d70fd1) (w 0xab45ca472981ae 0x46406e81468ea7 0x18543bc86a716f2 0x46a0a3c1f909ae)) (q (w 0x7e40a3875982fa 0x51e30a87790d4e 0x10a40a584650a45 0x52e0be86830d32) (w 0x2dda0fcc02d0779 0x1334269814b01be 0x1d0c35986a70dfe 0x135c39487770e0a))) (q (q (w 0xd43b78749091e 0x2eec30a877902fa 0x18543bc817d0d4e 0xc8c1b183928297) (w 0x1a9c0a5811488cb 0xa0430a877902fa 0x2edc049814704f2 0x1a663ab8b728297)) (q (w 0x87412d825d0251 0xc33986a90526 0x17c5da869901be 0xe5dd87290236) (w 0xc094c0590235 0x1a9c5bc8035022a 0x1c140a3814b0d66 0x18543bc876f0e92)))))) (q (q (q (q (q (w 0x24c26984cd09ae 0x1cba001c23f176e 0x12f406c83f1018a 0xc48240938942) (w 0x3643974003847e 0x147a0a3c1090202 0x52e30a87770e86 0x1cba0a3c1471635)) (q (w 0x87600580150022 0x2e0a12ec23d1731 0x19f4381852308f6 0x1d0c3b78749133e) (w 0xc2c3668b5d0eee 0x1de437f8399072e 0xd945bb42938c2a 0x1de437f83970526))) (q (q (w 0x1bfc1cc832f0c2a 0x18bc5d986150ef2 0xe6426984cd09ae 0xa4e30a87790dfe) (w 0x6ec0fe80350e01 0x1bbc37886970d7e 0xc2c1b486cd16ba 0x1de437f83970732)) (q (w 0x1b0c38540358c2a 0x80a339cbaf03ca 0xa4a34cc1c100aa 0x19fa149c4d70e0a) (w 0x19ca354c6d716ce 0x80c1b3860d00be 0x1aa40dd824103fa 0x1d243538035173a)))) (q (q (q (w 0xe5c1858b5d0ede 0x1b3434c86ff0732 0x12c201ac6150ef2 0x16d429d84a1078a) (w 0xd9e25089888483 0x1bfc1cb8365088d 0x1742339c6150ef2 0x1c1429d832d088a)) (q (w 0x19cc01a83b90846 0x1d2426582930482 0xc2c3668b5d0ede 0x1de437f8399072e) (w 0xd6001823f0c2a 0x2ed41ba8a490ea5 0x135c30a87790d4e 0x12c45bf84bc8483))) (q (q (w 0x20b444a84a101b2 0x1d12211c7530527 0x37435c444581b2 0x2e22211c05f0846) (w 0xa4e14981090202 0xb840f08b630401 0x80a2e8cbcb055a 0x6dc339c11b14f2)) (q (w 0x1c643bb46a9949a 0x1afe5df811a8d67 0x132c14986c380be 0xd3442c8acc8527) (w 0x108c1b88b850ddf 0xdc437786a88847 0xa4c17184230ba2 0xd400182410996))))) (q (q (q (q (w 0x6bc0fc403596f2 0xe644e5861483f3 0xa4e45089988483 0xe5a01ac0350295) (w 0x6dc29f414b86ca 0x174602f8a368847 0x2ec2354c5b50a75 0x1bbe01a817d02ca)) (q (w 0x2d5c1ba834b169d 0xd430a87790d9a 0x24a001c0030dde 0x1de4353811501ba) (w 0xefa01ac17d0c2a 0xd44694093802a 0x18543bc8a3700be 0x51c001889b02fa))) (q (q (w 0x24ac08c40038006 0xe5838002806b 0x1b5a0a3c60d11c9 0x1d6a1a5c2790502) (w 0x23a400a800b0022 0x8fc00188ea8ddf 0x1c0604e80a68007 0x1c1629189eb0821)) (q (w 0xe64394cb6f0df1 0x2260c080888eaf 0x28f21b4c6f106d1 0x27c410046f180be) (w 0x42425e4999872e 0xf3c20c4acb87e2 0x28065008524959b 0xe4a5a7c6e30a45)))) (q (q (q (w 0x24825abc6a10df2 0x12c2001c003047e 0xf24206423f8c02 0x2dbe27887ea96cf) (w 0x18c44ecc9d90a75 0x80a5b9c5cd087e 0x8420c4b778cea 0x1dce3b9811a96f3)) (q (w 0xba45268ac503b5 0x2dfe1e2840c83b7 0x24b625884cb1259 0x27b626b833113d9) (w 0x24b25c1ca310725 0xf7c5a1492d8942 0x2e1628a880e9687 0x202a5cac97d0a3d))) (q (q (w 0x41c4b84b998a2a 0x2ebe32e898e973b 0x46252cc59114b1 0x2ede1008bb594f2) (w 0xb6449781e101ba 0x28f416e492f855a 0x266437c81e10d42 0xba44978361072e)) (q (w 0x236c1458585055a 0x36439a492f91a6 0x3142d68aef0212 0xba415684a10c3e) (w 0x22524ccc1f700be 0xf14382492f925e 0x1d52496c485125a 0x16b4577810901b2))))))))) (q (q (q (q (q (q (q (q (w 0x24b415682e90c3e 0x29640fb84a1018a 0x24b60018999125e 0xb1a497c469093d) (w 0x18724ccc1b3035e 0x2ee617d8a3d8cca 0x148a496c003125a 0xfe425e4bbd9256)) (q (w 0x35c06c8016977f 0x2f3606283f91797 0x35c5e581050fb9 0x3142d68bcd097a) (w 0x2dec17d84a10c3e 0x5940b8800303ee 0x1d2429d4105925a 0xfa41f88092925b))) (q (q (w 0x2dee1988b4a8127 0x245c00a80110ea9 0xfbc3278566979b 0x172c1aa8398979f) (w 0x19c20f4355865e 0x2f4e0628bca97a3 0x14ca538c6a114e1 0xf0c4f445338b7a)) (q (w 0x2dec3aa49e9958e 0x2f2c2228b890e5e 0x3642508acb018a 0x41608280030cba) (w 0x3641f880c5077d 0x2f2e174861c9713 0x2f2a579caf3175d 0xc5dc8003020a)))) (q (q (q (w 0x2ee61568b9c820b 0x76e1748b1d03b5 0x2dd25eac38115f1 0x225c47788eb16f6) (w 0x28a5bac10511c6 0x9445374b7b812a 0x188c58e81db0c86 0x20ec0edc2e90cba)) (q (w 0x4140fb800311d2 0xbec30e410596ea 0x2f5e17d861e96eb 0x4125ecc66b0c39) (w 0xbec30e80030cca 0x148a001c003020a 0x9f40a5410588f6 0xf1c2e6853a97b7))) (q (q (w 0x173622983dc878f 0x22a25eec04d042d 0x2f7e1dd83b90812 0xb625f0c2850731) (w 0x157c2b14be383ce 0xcac3194be58ac2 0x11bc25d83fc97cf 0x1d0c3bb44bb808e)) (q (w 0x5ec243852297d3 0x2fb6334861c97d7 0x2425f7c6630c39 0x92401284590282) (w 0xe6a012c0a50156 0x1d2c29d409186ea 0x92601e8afe8283 0xcac2e189d90c71))))) (q (q (q (q (w 0x116632982de8737 0x12843a5c4bd0092 0x135c19b8a2893b3 0x21a42c0887095ff) (w 0x246330809097e3 0x12f25f9c6611511 0xf024e6c0fd139a 0x11bc1ff4bf580d6)) (q (w 0x3cc0904bf7897a 0x1492079c063030e 0x18e25fcc5fd14b6 0x16344384bfb9442) (w 0x1584102856297fb 0x30060b5852297ff 0x1522601c5310a95 0x2c3a602c5950a62))) (q (q (w 0x314395427384e6 0x7cc55e4b0f81b2 0xab458f8a72980f 0x197458e8644963f) (w 0x11d42f84c098c46 0xdd45f98b110ab6 0xf9425b4b1195fa 0x17b45928afc9817)) (q (w 0x170c49f4b2583e2 0xcfc5a88a3a981b 0xd4c27a8954981f 0x2c4022872a9823) (w 0x2ffa609c2db05b2 0x186a60ac5950a62 0x92c1d64c178b2a 0x71c35a871e9833)))) (q (q (q (w 0x307625084b09837 0x12c256dcc0f15b5 0x68c1bc4c0f87a6 0x307e0848ac886f3) (w 0x18e2610c56d0a79 0x134c2e48a27127a 0x97612e8398927b 0xcac3724c23865e)) (q (w 0xae01584b0984b 0x22b2613c17d0229 0x163452b4c298c1e 0x22a2615c3b90776) (w 0x1582616c8b507a6 0x14fa617c5eb07d6 0x1acc2064c318b12 0x5400583b69867))) (q (q (w 0xeec2c9840c986b 0x6fc6184c378772 0x9440ec4c318772 0x30ee2f585689873) (w 0x185261ec3530c89 0x164c61b86b38d66 0x183445c4c3780be 0x310627a8646987f)) (q (w 0x175c31183510c85 0x311634687509887 0x1862623c46f0979 0x1b141014c498b36) (w 0x313662282b89897 0x147a627c32b13b9 0xa241cb4c5182d6 0xc0c337862098a7)))))) (q (q (q (q (q (w 0x315e331861898ab 0x186262cc6ff0ea1 0x114c2ef4c5b8b2a 0x317e02284bc98bb) (w 0x1d24145848513c9 0x166c29d885f1152 0x170c1dc856b0b3a 0x217c612887893cb)) (q (w 0x318e2ec81d898c3 0x1aca632c3d30a91 0xaea633cc2b0b1a 0x12844c64c698652) (w 0x132c0ac851e98d7 0x31be1f9841c98db 0x31c606583370fd1 0x30d645e80111869))) (q (q (w 0x269a639c5310a99 0x180432049a78cda 0x112422684b118eb 0x31e605f83b698ef) (w 0x31da63dc59d0c3d 0x274c37c4c778896 0x31fe182861c98fb 0x22e2640c28b0bf9)) (q (w 0x12a44c44c838c22 0x31e60678c78990b 0x105a643c6111159 0x11ac20c4c8987a6) (w 0x1d41db4c8b80d6 0xf4c60e4c8d80d2 0x32462378ac8991f 0xac44db4c9381fa)))) (q (q (q (w 0x86410d82dd05be 0x22e442f81ed05e2 0x325645e857b0b26 0x30d425384c50961) (w 0x57c5cc4c939926 0x13c445888cb15fe 0x21e425887e909ca 0x324c25080d10196)) (q (w 0xeec359840c9733 0xacc16e46b38772 0x22e442f81ed191a 0x1522646c57b0b26) (w 0x30e6302854d1872 0xbd4649c60f118d 0x2e665cc8c28992f 0x48264cc4e91321))) (q (q (w 0x1bfc1cc4c9b80d6 0x276264fc28b193b 0x33c1db8c8701f2 0x2bdc45c861d017e) (w 0x27665cc88c6876f 0x26bc17043b7876e 0x321e1b083909733 0xede1db82f513b1)) (q (w 0x1872646cc8d1929 0x27946414c958cba 0x325433288cb1122 0xedc30f861d116a) (w 0x30fe0f68c3e93cb 0x325c46189e51925 0x324e3b7861493cb 0x217c2c48c310e92))))) (q (q (q (q (w 0xbd41788879118e 0xcac5144c9785ce 0x13c444888cb1943 0x132c2628c3506ea) (w 0xb7c09084b102b2 0x11bc63c8049007e 0x128406884bd10f2 0x27944568c9701fa)) (q (w 0xb7a1dbc3b7116a 0x7b442f49e586ea 0x30d62b785891172 0xbd41db8bef1161) (w 0x140c45643b793b2 0x139c25849d98c1e 0x328e32f8946992f 0x7b416e4ca589ce))) (q (q (w 0xf401f89cc994f 0x2cbe1b08b2e939b 0x15ac2c68687118d 0x292c64382de9953) (w 0x34463c80cb007a 0x5642914c878242 0x1c5c37f8741190e 0x12141458bdf0e36)) (q (w 0x2fbc2d188b110be 0xf4c4548ca90c3e 0x272c1cc4c87876e 0x1e7c5258615051e) (w 0x564068819f032a 0x1acc458804d0242 0xf4c4548ca918ce 0x1ace64388c7076e)))) (q (q (q (w 0x319c458886118f1 0x22f435982f5118e 0xedc1e988a907b2 0x31e44e68c288d67) (w 0x2954615479f8242 0x64c45887e9090a 0x22a43cf81590342 0x224417683b707a6)) (q (w 0xbb451e479f8d66 0x29543cf88c694ab 0x22c2359c6b31122 0x1c6428188a91856) (w 0x22e43a784a11312 0x183c3068359115a 0x21e23a7c8b50b02 0x1e1c57480d118e2))) (q (q (w 0x187c2b583590e9a 0x22d4316874f118e 0x3184448474f8d66 0x1d3c17682e705e2) (w 0x21e2359c6b3116a 0xcc44c9474f81a2 0x230a614c32b0f3f 0x15ac64646b38d66)) (q (w 0x318619582ba9857 0x217c1788c3f05bd 0x22a41e988b51862 0x1d241db88c318ce) (w 0x22d2618c6150ede 0x191c2e085d70a76 0x202c0b58393063a 0x30c41b0837f070a))))))) (q (q (q (q (q (q (w 0x1bfc1dc88bd1062 0x22c43b787490ef2 0x232c311861513b2 0x5dc28f43b98d66) (w 0xee426584f50fd2 0x276445887770e86 0x1d3c35988cb0c2a 0x1d3e60c898e8773)) (q (w 0xac41388b21046a 0x2fcc33082db05be 0xee444882ed06ea 0x1acc46588bd1062) (w 0x1fa617a8c948773 0x1acc46583b9118e 0x181c4e085648773 0x162416e88b910be))) (q (q (w 0xf5445a8c350ade 0x231c61588a907a6 0x15ac1db88310c3e 0x164c61646b38772) (w 0xbc4463885f0b12 0xedc1dc86b305ea 0xedc07c8c78876f 0xee62d08686876f)) (q (w 0x792359c0810241 0x93c0ec480b8d7a 0x27061c282e09063 0x27661db8c370f89) (w 0x106260cc32b0725 0xa544ca4c2b80e6 0xb601681d8932b 0x27e2616c53112c1)))) (q (q (q (w 0x163430a49f982fa 0x4400a87669863 0x4261ac7d50016 0x243a61bc491092e) (w 0x2a2261fc57b0b1a 0xc4411a4c6786fe 0x31c6322864104a6 0x2f3648b800b1799)) (q (w 0x31e601480210425 0x321e24381690a45 0x1c40e6829d042d 0x243c1f78aba991b) (w 0x15ac5988b070afa 0x32ae2ec854e9953 0x99a616c5991859 0x6ac50942678c06))) (q (q (w 0x32b6331883c9427 0x28a2657cbef1079 0x12da658c4d70662 0x2c439144b787be) (w 0x32d630888449967 0xb1c1bf81cb03b5 0x6a44248383068a 0x2d265bc2e9055a)) (q (w 0x8d43918533062a 0x6a40e581eb03da 0xdfa05ac2ad1092 0xe0c1a282c703aa) (w 0x32dc15681a91092 0x15ac30f431585d2 0x32e606c8722996f 0x29cc58f8cbb8162))))) (q (q (q (q (w 0x1c8a18ac2e9062a 0x20043ef810301a6 0x32f6058816302de 0x3745abcb570229) (w 0x35c3ef8331197a 0x2c7c1b0831510ae 0x32f60588cb905d2 0x213a65fc2e917dd)) (q (w 0x169c42088231696 0x29e45c94b4b8b42 0x17c1f28a3494f3 0x33062428a009727) (w 0xab457e80451975 0x32ee65e882b05d2 0x32e25f1c37117c5 0xab416e81eb018a))) (q (q (w 0x46a65cc2e91976 0x32ba53cc05f14f2 0x29e441a4b4b9696 0x208c30f856b1696) (w 0x20ac3ef816f1972 0x6a418e833d0686 0x9bc18a88571092 0x10253cccbb05d2)) (q (w 0x8d44db8723049e 0x1f7c3ca837d0182 0x58c0b781791002 0x2d2e42481a902b2) (w 0x29a05ac1d10169 0x2c6265cc0ab0276 0xb1c42481a903aa 0x32ec17482ad14f2)))) (q (q (q (w 0xe5c62c8ba09633 0x210414585c30b0a 0x215c5a58b19109e 0x2d44118361062a) (w 0x29e456282c705ba 0x29cc174826f055a 0x2c6c41540b59976 0x14f205accbb016a)) (q (w 0x1654420826f8b86 0x1cf43a48611108a 0x12142b581ab1802 0x3f43298a7294f3) (w 0x2c665e580b50f76 0x29e441a859b1969 0x213c30f8b191072 0xba45e586651056))) (q (q (w 0x2ccc400831510ae 0xba465780b50f76 0xc5607e84bc816b 0x1c8a53ccaf115b9) (w 0x6b45e24af180d6 0x4244d04b198356 0x2f1606287229697 0x316617282ad1696)) (q (w 0x214c62c860f1071 0x5745ab4c59816a 0xd8441588010662 0xb6457e80dd0206) (w 0x1834422480185ba 0x1f7c40081f3195f 0xab406880d70f76 0x20065e280b510a6)))))) (q (q (q (q (q (w 0x2c625c4cb89158d 0x2b2c3914b6396c6 0x2d8c25088351712 0xb9c3dd860f1072) (w 0x6a462c88231002 0x200605a88530ad6 0x2e2605a860f10a5 0x32ca400c0d91001)) (q (w 0x36462c4bc5968e 0x20ac3308b1098b3 0x1de43668b5d0516 0x15ac156884f0c2a) (w 0x3164411880110ae 0x213a400c0b510a6 0x32ce5ae8b118516 0x32d630a87790d9a))) (q (q (w 0x15ac40082e31056 0x2d44298c591046 0x32ee30a88529003 0x2e8265ec16f0229) (w 0x42a661c7490b82 0xe4a05bc1eb016e 0x7c456b4cc582ba 0x7c41c182d895af)) (q (w 0x214c65782ad198f 0x163c6544cc9816a 0x2d442981f1196a 0xb8c4158c591046) (w 0x214a654c8391992 0x211405a8cb58c1a 0x213a654cb891952 0x3164664c8230b1e)))) (q (q (q (w 0x2f12665c0b510a6 0x8d41b587530212 0x2c46588882a978b 0xcf45b481d51789) (w 0x21240d48b1105c6 0x32a462c8823055a 0x2f1624e84209623 0xc29f883d078a)) (q (w 0x2e2441c8b111082 0x2d8c02c88350f2a 0x7fc02680d10f76 0x1dbc366874916ba) (w 0x6ac0d686150ef2 0x208c40080b510a6 0x48205acccb18b2 0xa2c5ae4795939a))) (q (q (w 0x4400a87229003 0x197c30c4b118016 0x2e2630289f696c7 0x208a62cc31d0c8d) (w 0x20bc36248019002 0x332e23a80109953 0x333642085c31741 0xff2667c16d0235)) (q (w 0x213a238c56308e2 0x168c4208ba10b86 0x284c4134cd18ad6 0x16046664cd3816a) (w 0x11c44b04cd59082 0x33660b2851e99af 0x186266dc9b919a5 0xa2c1cc817d195a))))) (q (q (q (q (w 0x32b6659884f0ad6 0xb62659c44d0a91 0xbcc30f4cdd8562 0x338617a8bec99bf) (w 0x1f7a671c4ef0c89 0xc74194864509ea 0x261e4c386c499cb 0x339605a8ce5104d)) (q (w 0x2e82673c46b0a5d 0x148a5d0c8410b02 0xdd45f94ce988f2 0x33b612585de99d7) (w 0x214c677c2ef1479 0x330c5d74cf18c1e 0x299c18e88570d8a 0x210441189ef1532))) (q (q (w 0x6b42b585950b3a 0x33c441580b5104e 0x21143078853109e 0x183c429861f0c22) (w 0x19d437b8cac9533 0xcac50986e71372 0xbd43dd80b5104e 0x214c54c82f31046)) (q (w 0x284e678882b0c1e 0x6b44f78c5b1081 0x184442280b5104e 0x20ac54c82f31046) (w 0x284c42b865d19e2 0x1974672860f10a6 0x20ac50988570c46 0x213c307885319e2)))) (q (q (q (w 0x209c0d582bc93df 0xbbc5ec4a13816a 0x213c145882b1533 0x33342d08aa4995b) (w 0x20d44158cad10ae 0x213c5ae8b190516 0x284c373874d0cea 0xfbc1688abc9427)) (q (w 0x210441a884506ce 0x16142c885790c3e 0x27bc41c8a130ad6 0x193c5f24a13909e) (w 0x284c66f88229633 0x334c6228cd0995b 0x197433288571056 0x3336179861c9987))) (q (q (w 0x284c4118cad1986 0x31fe32e8c7e9427 0x2f62656ca130f76 0x1b9c15c4cc38606) (w 0xca45ae8ce58cea 0x208c661882b0516 0x6ac06587df195a 0x1eec42780b5104e)) (q (w 0x215a5aec56b1426 0x2002656cb5d19a6 0x32b4373874d19a2 0x15ac4278cdb0d8a) (w 0x20aa400cb5d10ae 0x284c3dd880114aa 0x200650987bb0d0e 0x25e2415c8491621)))))))) (q (q (q (q (q (q (q (w 0x1dc20e49798a62 0x3c46424a1387ae 0x26d42538cca9623 0x1c8c07d82491312) (w 0xfbc2b08a131622 0x27bc41c88490a62 0x284e4008cb48e47 0x20044298723195d)) (q (w 0x2040ff88228e47 0x6b60d581ad009a 0x2d764f780fd1071 0x2624253846b1055) (w 0x6b420f89b516ba 0x27bc41c83ef0d9a 0x107403b8af0835b 0x6b43a8853f078a))) (q (q (w 0x284c42283ef1622 0x6ac39188410b02 0x200442989ef1072 0x20046188852835b) (w 0x6ac3758779094f 0x6b441a80b5104e 0xc7459e41ad909e 0x2d441381ab0572)) (q (w 0x17045d0884e8e47 0x2b5a415c80110a6 0x20ac1a388418bda 0x6a427a86410c8a) (w 0x1d3430688451092 0x214c31187230dce 0x140c41c41a99002 0x129c427472393de)))) (q (q (q (w 0xaf44dc876f1057 0x212605a88270356 0x2112509c8011975 0x212441a860d06ce) (w 0x20f40b8811501ba 0xaf437486a50e46 0x6b43dd81a90fbe 0x214c4f788390356)) (q (w 0x6a605a88271002 0x6b64dc876f1425 0x2d441381ab057a 0x6a642b81a90ad6) (w 0x163c41a89791045 0x335430a84a70ad6 0x1b9c4dc874d0ede 0x6a442789ef1072))) (q (q (w 0x2004429860d108a 0x2d441381ab057a 0x15ac5e788348353 0x200442986151056) (w 0x6a64f788390352 0x7b40d486eb0ef1 0x32bc05a88270356 0x214c664880110a6)) (q (w 0x6ac15e81ad1002 0x1f1205ac0b5104e 0xba458f41a9876e 0x6b63308c428357) (w 0x22da1dbc59912f1 0x188c57944a78b06 0x1c8e0b38bda8dd7 0x174a3ddc65f1645))))) (q (q (q (q (w 0x5dc4f645d38b6a 0x1f7e2208b728f8b 0xde2400c2e91811 0xa1c1aa43798cda) (w 0xaa411182aa86ab 0xaae32e86ea8553 0x2322375c3831649 0x2f1a411c87300da)) (q (w 0x71415e48278396 0x20d6179861a9057 0x14ba41cc4530c91 0x311429f483d893a) (w 0x170c5fd4845857a 0x18444884849890a 0x872429c60f109f 0x188c305421d9206))) (q (q (w 0x1a40f5821890af 0x289c417873c916f 0x98c2f449798b86 0x27be30887f493db) (w 0x18444894a138fde 0x24142c388da95af 0x184448648c19182 0x182a579c8e915e3)) (q (w 0x183c47d4b1f8c96 0x2382592c8e11647 0x5d43ee4b3d8c1e 0x5a43c84b5d8f26) (w 0x2b023c8cb5d02be 0x1e8a560c5690b76 0x121424588d916a2 0x122c24388da96bb)))) (q (q (q (w 0x2c00a877c96e7 0x191a5d0c7af0022 0xbac16f4bcf89de 0x5e45f04bdb86e6) (w 0x30261ea8c2a97c3 0x30ae07281630231 0x110629184410a3d 0x19da55bc0b5156d)) (q (w 0x2d43414677816a 0x19e605a86788d07 0x1b5a33fc0b50cfd 0x2d436c46d7816a) (w 0x1b4e05a86d28db3 0x1a5a33ec0b50cf9 0x2d41104697816a 0x267e05a899e8443))) (q (q (w 0x267a05ac0b50695 0x30c395434b88f6 0x31162d18cde9887 0x267a368c6d10e65) (w 0x31ea142c727050a 0xb442b3473385e6 0x2192168c36707de 0x2b62642c8e3037e)) (q (w 0x2482168c59b05a2 0x1ada656c8dd090a 0x17f235bc1c90cfe 0x443b64caf890a) (w 0x32d647b80150016 0x32ee27b84e31869 0x33260af8c110f6d 0x1062228c4511071)))))) (q (q (q (q (q (w 0xac01088398896 0x8c10a4ccb879e 0x6c40f44cd18436 0x1b3c39884d883d3) (w 0x88c116835c89b3 0x334e1728a4c8d9f 0x33560f783f90ac9 0xb7c16d81e7143d)) (q (w 0x2de266dc2f3143f 0x7845754b7987aa 0x33c60f6856895d7 0x2aba679c1e10ad1) (w 0x16f42dd842715d6 0x33de2c6891699eb 0x16f42dc859718c9 0x33ee30788e899f3))) (q (q (w 0x16f42dd8cfd829a 0x98c33e870299ff 0x17fc2fc801d1786 0x1d9450e82030a82) (w 0x1dbc3ba86cd0e92 0x185419a83250ef2 0x15060df85c30dca 0x2cee2de85bb1675)) (q (w 0x1c3638f870d07cd 0x482680c61111d1 0x18344864d038162 0x16f42dc8c649a0b) (w 0x16e42df864298cb 0x2b460db8ad08c87 0x2362683c60d1235 0x1a9c08b4d0998ca)))) (q (q (q (w 0x3436332865a9a17 0x341a687c0bf0de5 0x16fc2dd83751a1a 0x190e33586429a23) (w 0x1022684cd091205 0x168c30f4d1387ca 0x16fc250860a9a2b 0x188268bc2ad0b7a)) (q (w 0x3124486462185de 0x32a41014d199a22 0x222448f81bf0b86 0x9dc1cf82fb0c86) (w 0x1b344e98cf48c87 0x33d62ff876b0ec6 0x18743378cb516ba 0x190c5ec891f0b86))) (q (q (w 0x15ac119884d04ee 0x10e42ca821d122e 0x21bc02f84350862 0x2364688890d0b3a) (w 0x6fc67282028c87 0x23dc3378620909b 0x16f42dd864317fe 0x3462321cd11121a)) (q (w 0x166c5ff88f70cde 0x24342de85bb0c86 0xa843d746439a22 0x109c207886f00b6) (w 0x2d76321891b19ee 0x2d725ecc0031111 0x196a672c8d90912 0x34661ba85bb0b7e))))) (q (q (q (q (w 0xa842cf8ce51741 0x243421c84350862 0x2b442064ce59a22 0x23642d8805f0406) (w 0x21bc2b585bd0b72 0x165c3cb821c95a3 0x2224672886f15a2 0x15a416c83df055a)) (q (w 0xe9c2de85bb04ee 0x1de434686cd122e 0xdd430a87770e32 0x190c48d856b1a32) (w 0x10c421a8439186a 0x2222568cd11121a 0x165c10e8a1d149a 0x7f455781b711b2))) (q (q (w 0x2b440f0820b10de 0x245c1d383a504ee 0x243430a87790d9a 0x246c2b58d191a22) (w 0x10d421c8c350c86 0x31043fc41fd8862 0xf7c2b043a5923e 0x2e8448b848916ba)) (q (w 0x7f42de85bb0542 0x33dc30a87770e32 0x190c48d8d11121a 0x10c421a8439186a) (w 0x8040f08562874f 0x1b341d3886f00be 0x9dc67b86150ef2 0x190c48d85bd0b76)))) (q (q (q (w 0x10c421a8439186a 0xe9e0fe8d11121a 0x7f41d38cfd11b1 0x344448685bb0b7a) (w 0x10e461a86431236 0x23620fec431086a 0x343448d43a799f2 0xdd42dd85bf0c1e)) (q (w 0x16ec2df8d0c8c87 0xacc3794ad186ea 0x48416d8af5139a 0x16fc32d80fd0752) (w 0x1bbc0fe83750b76 0x190c21884350872 0x15220fec1fd05da 0x16e4114854b005a))) (q (q (w 0x167c151402d8b7a 0xea60fe822f0452 0xefa321c60f1235 0x18525aec0c70176) (w 0x8a41514b2b9656 0x246a5d0c22f03fa 0xca41d24ce59656 0xc742dc85bf0656)) (q (w 0x33de2508c96874b 0x33e627384a10055 0x23a45d0859d0c85 0x16ec024856307f2) (w 0x5f447b4cfd8b7a 0x247c3fc87d5179e 0xc7419583290242 0x1bfc1cb839102b2))))))) (q (q (q (q (q (q (w 0xd844448c310ef2 0x245c57782df055a 0x1674108820f1236 0xff425c81ed1676) (w 0x10d42df84bb19fa 0x7f445082770b72 0x33c225cc8d91742 0x2f3e5d085bd0b76)) (q (w 0x2cea678c0cf1a1d 0x2e845e784b90752 0x342225ccd050753 0xd722bdc56f0af6) (w 0x197432089c709ea 0x8cc2df8229175e 0x240a4e3c1fd0b72 0x236449d8c6515d2))) (q (q (w 0x148c1cc84850dee 0x25f40fe88a104ee 0x7f445082770732 0xcac4a888889743) (w 0x7f445089c7123e 0x27fc3ea817d1742 0x245c4e3891f1142 0x254625c891b03fa)) (q (w 0x246c4a88c5711ed 0xc9c36c49518972 0x260c1c849c7863e 0x2e860df89c29307) (w 0x26ca5e7c32f133d 0x25441514c6582fa 0x25460fe822f0452 0xe5a67ec2f50c39)))) (q (q (q (w 0x7dc1514d0582fa 0x34260fe822f0452 0x1fe403780bb0de5 0x12c0be81770faa) (w 0x14540a9815507f6 0xea4450816b1036 0x16ec2df865b0422 0x8a411781fd054e)) (q (w 0x169c28d8431093e 0x342443784b91236 0x247a037c43512a2 0x2ebc2ff81538b86) (w 0x26043a0831d0eca 0xd84242806f0a46 0x240c46c865b122e 0x12e448d85a30b4e))) (q (q (w 0x16ec2df8d0910de 0x7f445082770b72 0x240a037c9510ad6 0x54e2d1865d02a6) (w 0xea448685a71a0d 0x7f411489510546 0x9dc6724155845e 0x7f44a8856b1142)) (q (w 0xe9406b888887f7 0x135c37f87f9072a 0x247c2ff8a5d0ed6 0x12141fd865d02a6) (w 0x228413b815511b2 0x1bc15189170ad6 0x8bc0fe822912a2 0x3cc06386f282ab))))) (q (q (q (q (w 0x206c3fc83fb9a06 0x5f40b581770faa 0x246a379c8a102b2 0x1d9430a85ff02a6) (w 0x148c39f87410ee2 0x902672c56b090a 0x23642d3891b074a 0xb64156888919ca)) (q (w 0x245c2b588a104ee 0x83c379815506c2 0x8bc15382a30422 0x7f44a8806f0452) (w 0x23dc2818d0080df 0x1be1d4890d00de 0x80a0aac0fd05bd 0x12460f41fd80be))) (q (q (w 0x12462f421183ea 0x317e36c875e92a3 0x267a672c04907fd 0x187c48d4d098bce) (w 0x1bc104820b0972 0x24341088d008413 0xea4037822f0412 0x82633f86c080df)) (q (w 0x222459f82f310dd 0x187c4b2891f1316 0x186433188f7122e 0x1a1c3ea8aa51142) (w 0x262c179802c8417 0xb630f820b1206 0x82e26b80cb0ff1 0x1bca108c17d1449)))) (q (q (q (w 0x22840bf87af00f6 0x14ec53284088753 0x12c42658a0a8973 0x1cf43a4853b078a) (w 0xb42b584a10a46 0x1b0646c817d090a 0xf1425880cb09f1 0x148c39e87490a76)) (q (w 0x15ac21c84310942 0x23dc24288f7005a 0x1b043ea83a911b2 0x23dc48f861111d2) (w 0x22843318c9502a6 0x240c2ce890d147a 0x187448b85a70b46 0xe620a9c02d10de))) (q (q (w 0x1f41fd43a9972a 0x5dc3d7881b0ff2 0xfee0ac817f02d6 0x10c6016859b15e5) (w 0x10e64818b3f17b1 0x1f541fd820b1701 0x54c32e891f0872 0x12cc01685a11206)) (q (w 0x28f445084310c3a 0xd84632420b922e 0x33d21fdc65d1512 0x15ac29a85ad0b86) (w 0x80a218c8d903ee 0x1d1c2a786cd036e 0x16e43828523078a 0x247c21889030b7a)))))) (q (q (q (q (q (w 0xb42b585bb07f6 0x17c48b84850516 0x28f4450817d02a6 0x26ca1fdc20b11b2) (w 0x10c632e8a8906c2 0x247c51c879f1565 0x54c14585bb0862 0x23642428a3d1142)) (q (w 0xfec3ea89170416 0xfec06587d48863 0x28f445081770ff2 0xc744c044318862) (w 0x1974544898f06c2 0x54c14585b90b76 0x23642428a3d1142 0x1fe221cc9170416))) (q (q (w 0xcac19888890192 0x1f540a9828b0732 0x1bfc21c891f07f6 0x236424285230e8e) (w 0x245c51e88a10416 0x25bc56f81f48193 0x54c0fb822f01ea 0x28f4450816b1036)) (q (w 0xfec3ea80c902b2 0xb421889030b2a 0x3245f788f68193 0x16fc27786408193) (w 0xbd43ea41538b72 0x6fc2e1882e8417 0x196c1b0821087f7 0xc7456888a10b76)))) (q (q (q (w 0x16e432084cb131e 0xb406486170b7e 0x54c174835c8423 0x8a44c7821111ee) (w 0x32430b85b90466 0x3220a9cad1005a 0xba4444421185e6 0x54c48f8903184a)) (q (w 0x228448b821110de 0x3192114c0c915a2 0x8a42d088d9090a 0xd84108886f0516) (w 0xb406486170cb6 0x228448b85bb0b7e 0x1654578421195a2 0x22244378a391206))) (q (q (w 0x206c0b182e905e6 0x23dc281850b11d2 0x3240a9891f0422 0x2b444508917005a) (w 0x289a016c0c90416 0x10c1ff40c98dc6 0x82e0df826e82a7 0x341a108c02903b1)) (q (w 0x164c3614229805a 0x9be2e78c1a8467 0x10c60dd82810405 0x1042114c2291219) (w 0xb4321441180be 0x10e428188e88873 0x132c62c45cf91ee 0x5f428f83990c87))))) (q (q (q (q (w 0x1de437f85b90b7e 0x1f5430a87770e86 0x246c2e7886f0b1e 0x2282360c917005a) (w 0xd842dd86c117e6 0x148c2668b528d83 0x150448146c38a3e 0x236406b8c8f1112)) (q (w 0x132c26b84850ff2 0x206c0b2851f0a46 0x10e447485418a2a 0x1d0c2d986c1123e) (w 0x163c3ea86150eee 0xb448d85cf10de 0x198468c46c1922e 0x39c34146e3923e))) (q (q (w 0x16cc2a046f381c2 0x228437187770e86 0x18543bc86ff1a0a 0x21bc2e789170b1e) (w 0x1b043ea802d1236 0x7fa2a0c43911d2 0xc9431946c1837a 0x17d447bc99f0f3f)) (q (w 0x148c22084cd08fe 0x206c44481650a3e 0x22f42d985151a2e 0x1ddc3a1876f1276) (w 0x173c2c787d50c2a 0x2284371828304f6 0x245c43785410516 0x10e4474802d1236)))) (q (q (w 0x15d459d890c8a83 0x245c016891b0ad6 0x329c1ff45b38a82 0x26ce2cf8cfe917b) (w 0x8a2505c2870721 0x148c24288d91366 0x1d0c5f988a102fa 0x15042dd86150eee)) (q (w 0xb448d85cf122e 0x247c2d983610faa 0x147c32183928453 0x173c2dc85bf02fa) (w 0x1bfc114891f0faa 0x8a63bb87430ef2 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(18,8154397717272777048200),(21,14765670533),(22,2040043),(26,1589788262325731336),(32,6494006103054195196039),(55,1925297),(67,9887819639268466335748),(68,5030552625516973389041000359534712),(72,9335106449725059252384),(73,579421832775745762476176982148),(87,235846989168659),(90,14905446628855839596585),(91,64683767101067584267813015),(100,34155733486834873878650888),(118,689133764974657566),(121,828749752879423623),(123,85838345315539250143535116),(130,1585320400450560032),(148,1261030437799796753),(156,12349366422),(160,1896074823731028036),(163,126458199482454),(165,11806208967541325561887),(166,8781695141208057897161),(169,1035941177416278159),(170,968378385838686361),(212,548888),(213,136901949825159),(214,139103590424749),(227,10773132750418941878276),(228,10773348923201055662084),(236,810742502202318980),(237,76473745623141671935213730),(238,1026919682362613892),(239,1026919682631049348),(242,1324114368627269638),(244,8634116660276118233255),(250,1035923583082487942),(252,108312969494662),(254,89464347903039054343864345),(258,1121523314164293729),(260,1328598175166021636),(261,107599010140684363212693545),(262,1445708812874547232),(264,98967590600869),(270,1026940575633997924),(272,1806001728584532012),(275,42540427894171886084087061399695802528),(276,1697986262336503873),(281,544975689837969433),(285,1711436584655921197),(287,16846127300),(288,4464580475937112850464),(289,130870204740245898366582796),(292,1044962122310688903),(302,940931148534558564588571697184),(307,9445863475360981967008),(311,1393944955634461165888940487110925186152833028),(313,131403989008559),(322,1248986025796747394734326425294449235749904430),(329,981897982156210240),(340,105564995911824),(341,139104932700348),(343,1747438441694011396),(347,19647332235247981995261984),(360,1121527164602867913),(390,140754468700269),(394,118211594469529),(395,124258908332187),(396,1711436585461260333),(413,1117010915222388856),(414,8633945525140149616802),(417,8633927506343123763357),(418,9335106447525834768546),(419,9335106447525364908189),(421,17614238560735380151456110419145769004),(426,4612194975767178092576),(428,13135216812939207835715),(435,127008023060630),(436,1801474489457164318),(439,1053948428495978658),(443,8633945526239057166495),(444,76473192180267822750122129),(447,128655679652002),(455,1932097572630560800),(461,309519165813126863475016474677),(466,129196978839605),(467,129208120287304),(468,3579082717203525926944),(475,1040457422434017449),(476,136904567234713),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(483,13134644787616005333065),(485,1459208065542299652),(486,1459221259950268420),(494,1026932878649892996),(499,12027736546106405347334),(509,126035128889807458126962729),(510,963883583378350214),(511,1035941177416278150),(512,1035945575865442438),(520,99135754491495030840434713),(529,1603372184033337412),(531,99135754491495030974652441),(532,15053020595190753755202),(534,923326993851793540),(536,89464348029149190027550728),(537,932334193106534532),(539,986377388634980484),(540,1925207),(541,119860593524899),(544,193520556679200),(545,138551283908638),(546,1135006621698670716),(547,14429323294),(551,554659404659050867546205044872),(552,1153060606586691772),(556,141299593560214),(562,11806479192865621934111),(568,574474002033391393989526339718),(583,1603340298196131876),(595,111225787599526599590420497),(603,188029843726358),(604,32644834507269867032854596),(605,13423403159),(609,227055325896730),(620,262472305979671133941301526556),(629,9445872500153832251552),(665,15436906723),(672,15771959448),(687,136904701436071),(701,1058473463901921383),(729,15771828329),(742,1067478469435760772),(743,1925216),(744,1950098773577564185),(745,307042076661112988414421516332),(750,138554371768524),(751,130307430383788),(752,138554371571884),(756,1648378493358686254),(760,131407076245678),(784,140754200363201),(798,1711436584387575837),(825,31433842382078812738494472),(826,3481897),(827,1769950938648330244),(828,1787965337157812228),(829,228700566265864),(830,1751958533056086060),(831,1823994134176776196),(832,3318039),(833,1842008532686258180),(834,137454121795771),(835,16712007833),(836,37783101241484723941089312),(837,3514653),(838,3547445),(839,154487222747158),(840,3318025),(842,3481873),(843,1769972931565568044),(844,89464348029139843910148101),(845,905331839077220404),(848,3449113),(850,3514649),(851,3547417),(852,1603340298196131908),(853,3416349),(854,10268573748),(855,3547421),(856,3383583),(857,7416419872882147139734),(858,3252517),(859,247607956756593339174915981316),(860,544992731664162838),(862,3252519),(863,544992731664162824),(864,89464347812963213304201221),(865,1010265462141191375150966652960),(867,3449129),(868,228704928792608),(869,16779067539),(870,3547433),(871,864795044384989340),(872,12876304794493026664514),(873,1783483730447679532),(874,869295895098941590),(875,1819512527466643500),(876,1842030525603495980),(877,3187055),(879,141304223629376),(881,15772164220),(882,4612194980714644938793),(885,1153048511153373359),(886,139104060186812),(887,981902380337037398),(888,10330856764956007989273),(889,15089828501747556081668),(895,3547457),(896,4219251282054889266484086431613062),(898,31435650338658765123092488),(899,3252549),(900,3318085),(902,2150187984958800258232302042628102),(903,3318087),(906,13614165544744260255752),(907,3481929),(908,3514697),(910,3318097),(911,14610298737421724516418),(912,3318109),(913,1441187618040832017),(914,80273342496875),(915,2271892346101135253292025345753104),(916,176473763946504),(917,756685010740740136),(918,3579060207452397240342),(919,1026900988382969956),(921,16711999657),(922,900800198816596040),(924,864771401797632064),(929,3514721),(930,1134987379439861884),(932,3416421),(933,9482594843267664363655),(934,3481957),(935,77380587377136758519431341),(937,106115624247446),(938,80273342496880),(939,2398346971950310694920),(940,1261061226339966984),(941,963850593599782998),(942,1035908187637710950),(946,3481969),(947,684627416702812184),(950,1008886589873487968),(952,3449209),(953,196264973246472),(957,810728206269186100),(958,657604719426961424),(960,229256563884092),(961,2531609),(966,8634116662475946819734),(968,711654512695975969),(970,7932928701997742473351),(971,169331569106985),(975,1711436585125765173),(976,1387164214594281513),(989,139103523578066),(994,563003284097843229),(995,1134992872366907445),(1007,563007134804615245),(1008,1878056573977665577),(1012,16980582553),(1013,1117012568181407864),(1024,9335174026261874253986),(1025,711649014467035166),(1029,1787985130246430726),(1030,25568968757),(1041,74960817064825511073480744),(1043,1139516820744937641),(1045,169331569106949),(1047,1878060425221546020),(1048,810740302977540228),(1049,1116976830361927800),(1050,140754200363177),(1052,8154384229017440518280),(1054,9445746396615218036881),(1056,127558852845743),(1058,468429891147571236),(1060,309519165702428384634585186336),(1062,31435797822528365793714184),(1063,136354877866071),(1065,16644882519),(1067,139103389237426),(1072,128657961615495),(1085,9445872513899875238061),(1097,9445872513899271258316),(1109,8633904986695585251478),(1111,1697892797807820832),(1113,92369245487144),(1115,8560118005452407775367),(1117,8486403092793753395252),(1118,510091749819190306252889702534),(1119,1026919679208005684),(1120,125357748330601),(1122,1135032458745421929),(1124,1116972980930379896),(1126,126451958227045),(1147,517249969098023311461261407400700556984364),(1171,1139547059998621724),(1172,626473226892776309469433274421),(1173,2892057),(1174,1878060425221546052),(1175,1008921229187940551),(1176,69823140833611887920095368),(1177,1013430876397641888),(1178,3023205),(1179,3210048738393241862152),(1180,3383639),(1181,3416445),(1182,37783101264009320020279328),(1183,194072191795292),(1184,563009333559525408),(1185,1071984270166614182),(1186,14094467165),(1187,140754468831452),(1188,37783101313563760603562032),(1189,1540278906014392345),(1190,833250051756654632),(1191,139104932954332),(1192,118211594215559),(1193,1157562001754161216),(1194,139102986444988),(1195,9150310206077084893214),(1196,3121473),(1197,140754468700348),(1198,141303955292224),(1199,139102986444981),(1200,1044962122311188649),(1201,1139534415548293293),(1202,16980582632),(1203,139104932913353),(1204,118209580007454),(1205,98961818288158),(1206,141295566651456),(1207,101166211129494),(1208,101167016435862),(1209,8596867351469420511256),(1210,8707894651363880632489),(1211,101709120864280),(1212,2535581006341135288118527773671456),(1213,8560329705974398525606),(1214,2892097),(1215,176478126473248),(1216,29319402897474615681351712),(1217,1391648023146627120),(1218,1873550777474744352),(1219,19931766820),(1220,1040449725517078678),(1221,16712007861),(1222,139102315454665),(1223,140754468831420),(1224,139103322210492),(1225,10268082204),(1226,8633945523490613698722),(1227,1139548159443697773),(1228,103366442524835),(1229,92369244815400),(1230,136902688047273),(1231,262470492037476332793191841836),(1232,828760199313670279),(1233,109413554995334),(1234,7933005284632488460420),(1235,9335178524913699397813),(1236,104465953898643),(1237,140754468380829),(1238,633901773306272447823716139170),(1239,1441256888481480736),(1240,11806479192864883712025),(1242,1044947826982305928),(1243,1053947328648847525),(1244,3416373),(1245,18858082357),(1246,968389382095683719),(1247,1026904286045216792),(1248,97867676246166),(1249,2398346974700163596320),(1250,139104932921528),(1251,15089914069593136472110),(1252,1044936279962443912),(1253,3088705),(1254,968375085223190663),(1255,16980385980),(1256,8264974595073636040744),(1257,3449161),(1258,68725651185693),(1259,68725986730013),(1260,66525352976425),(1261,169882935853116),(1262,563000534983155748),(1263,1121500772766572697),(1264,34155880939183128199897120),(1265,21542436917),(1266,106115221471382),(1267,136901613223960),(1268,77681416956056404927496324),(1269,2892105),(1270,1648378493358686247),(1271,126454306889756),(1272,2629929),(1273,292766964685078560),(1274,2398346971950310694934),(1275,1044961022799585444),(1276,711652310518341665),(1277,563003283292323869),(1278,3579082721600297238553),(1279,136904768299161),(1280,257520848017045989606123896840),(1281,31435650338658765257310216),(1282,76170960756909156876255428),(1283,208923115102268),(1284,279807093712985176152765308945),(1285,11806425149670295044141),(1286,28723085365),(1287,194072191664188),(1288,4612122918174146920480),(1289,126458199769116),(1290,9335097462319832735940),(1291,9335097462319832735908),(1292,13134550210372348321833),(1293,89464348029142593159110694),(1294,89464680070535919931039782),(1295,70729171038960717128810646),(1296,1715924790516776992),(1297,1589806406750928928),(1299,12987016787981905764384),(1300,563003285909766176),(1301,563003283292282909),(1302,25568911396),(1303,138000387637410),(1304,176480005750844),(1305,4612172442924828983328),(1306,3579060201952221798408),(1307,238046415101960),(1309,633896029395834128106291191965),(1310,16711688376),(1311,4219251282054889275498432847478918),(1312,9445602263833815408807),(1313,99135643779503741924089881),(1314,1026930674592751688),(1315,10330361346455935041553),(1316,153941761589273),(1317,810733703222796349),(1318,103366442524836),(1319,99136086609449551411879944),(1320,99136086609449551411879961),(1321,66497856896837421320347788),(1322,16711688345),(1323,99136086640987943144570948),(1324,125351372595241),(1325,3023201),(1326,279807093712985204193264795680),(1327,279803768724151307705702940680),(1328,141303955292272),(1329,153940822065177),(1331,89464680070542517336350758),(1332,1481701871268839432),(1333,34155733401264832295206937),(1334,900799097895395409),(1335,136901815607460),(1336,1265547233580154912),(1337,136901949825174),(1338,9335097462319832473764),(1339,864776896871931929),(1340,70427862038360933298143385),(1341,1711436585461653596),(1342,1585320401322614809),(1343,176480005619772),(1344,96718234826099057001496593),(1345,11806208974137992675345),(1346,1445673074249875464),(1347,34154847844943360432537625),(1348,140754468847806),(1349,1121513967375269952),(1350,18858024996),(1351,238710573607624712),(1352,27984887861),(1353,23689920565),(1354,436893148347015200),(1355,7084252354570109820981),(1356,16980582593),(1357,1044961022799282309),(1358,10330505466592283009046),(1359,37783101313542317509255200),(1360,89464237222577360865640456),(1361,270245116848054294),(1363,140754200363189),(1364,230905831325756),(1365,1044961022799618212),(1366,13614165527149926465544),(1367,89464679944432381115809817),(1368,633896029395852146902847193233),(1369,37783101282017120587423776),(1370,99136086640974748803276808),(1371,2150128559605231334346751075393563),(1372,136904298733752),(1373,1044962122512515238),(1374,1121523316177813670),(1375,963857191877664901),(1376,69823804902881143901438114),(1377,633897540553135672388972970128),(1378,136901815607429),(1379,14430027923),(1380,14430027926),(1381,118211594494087),(1382,936861435925414024),(1383,8633945525139679756445),(1385,136904567234744),(1386,109413756452999),(1387,138553901154391),(1388,136904701452472),(1389,633896029395834120409508454545),(1390,69521167673649961417113753),(1392,633896029395834128106291200157),(1393,9445746396615486808224),(1394,118209849352345),(1395,9445746390018416705693),(1396,1711436585461653564),(1397,1071983720074371111),(1398,77380476876838841680855218),(1399,70428452356703584194543766),(1402,828750302635278469),(1403,136904701681848),(1404,1040435979876712623),(1405,1153060608667295932),(1406,106115221569702),(1407,563003283292291101),(1408,9445800442560800989344),(1409,8449626707038779580580),(1410,99135754491495030840434705),(1411,125352446599209),(1412,1040432680938946695),(1413,153941761531912),(1414,9298023808193663434908),(1415,99517077700648),(1416,1040449724912705683),(1417,79169199677481),(1418,1445724207446794300),(1419,77380587633867778487451858),(1420,1157562009003024610),(1421,12953493654),(1422,77380587561783793217347746),(1423,1157556511042060466),(1424,9335106449725394895010),(1425,136354475016279),(1426,136354475982944),(1427,2535581005434108737882547498123296),(1428,77380587633865579531305157),(1429,4464580475937247068192),(1430,9298059818841827450941),(1431,1950163646374346784),(1432,109959283810345),(1433,12148007065),(1434,16711753897),(1435,1878069771674361916),(1436,1661896989560578108),(1438,123159664599136),(1440,106389641527147772022104089),(1441,118211593429015),(1442,1441255788969852960),(1443,846777897163571333),(1444,99136086640987943144554504),(1445,968375086901174407),(1446,633901773084911518939671339176),(1447,436893146467737608),(1448,8633945523490613641361),(1449,123314603042287727034376258),(1450,1139540462862303411),(1451,2398355985746635202582),(1452,11806425149670160670752),(1453,1657386792460812336),(1454,896305396825923718),(1455,3023129),(1456,9150454357554480742416),(1457,139104932921569),(1458,1117018059497611305),(1459,99135754586070623149162501),(1460,106115490029732),(1461,77380587633862830215102636),(1462,1117010918913966200),(1463,9335169515515287289976),(1464,1135025313731870844),(1465,109957673000977),(1466,140754200043701),(1467,15680200863405396230152),(1468,114362699792517),(1469,53198639737299335484866695),(1470,9445872512798282973304),(1471,12101951378659562012680),(1473,4612172442925433061408),(1474,118210922348574),(1475,7674777890300112208007),(1476,1044961021792952484),(1477,208915598762076),(1478,869298094524989600),(1479,235851754373152),(1480,911158024905821670478988050469),(1481,31133418915280303409061913),(1483,138553901154425),(1484,96720633357740580454924320),(1485,12987016787981905797152),(1486,118209849475231),(1487,1657386792460812368),(1488,30527775292244086824968224),(1489,968379483134885918),(1490,1261048030589878297),(1491,7932996253789706584092),(1492,869283249304879120),(1493,207264452050976),(1494,1711436584052072507),(1495,139104932954300),(1496,118210385412126),(1497,12147580956),(1498,1337586683192983560),(1499,257506036793998641153001570312),(1500,118209849499807),(1501,1261030437799796741),(1502,154487893917728),(1503,1040449725516660871),(1504,138552894521374),(1505,1459210814321369092),(1506,8560302670631463428232),(1507,139101174407332),(1508,4464580457792821968904),(1509,17181909173),(1510,119860593524848),(1511,20771337592410081520240230993746149422),(1512,8560226109437932347527),(1513,12147802140),(1514,1040432680939151519),(1515,136904768495797),(1517,869287647956426902),(1518,8560081976655523119113),(1519,1477290635920277571),(1520,11806208974138261053457),(1521,869295895099072681),(1522,1121527164670107874),(1523,1711436585125814325),(1524,3088737),(1525,1585320400047513617),(1526,139104932864184),(1527,16711950520),(1528,1026913082138239016),(1529,139104194404542),(1530,63778253305456582278062212),(1531,8486470663288422318214),(1532,279807698175895011507852148768),(1533,37782916796576829731733536),(1534,756671264898752552),(1535,9187550532977523703905),(1536,1585320400517603359),(1537,1062977070912282788),(1538,1121526065091354820),(1539,1121523316177813639),(1540,936859236700397701),(1541,1540287703248609302),(1542,1589839395522650204),(1543,125908847050953),(1544,16980123805),(1545,7010591508208876027944),(1546,1121527164602982497),(1547,1153058409308528824),(1548,11806479192865823432736),(1550,14765711556),(1551,14430027911),(1552,13134590746619634556964),(1553,114859759342597481028755488),(1554,4612194980714980483113),(1555,1261061226339966998),(1556,84121028665405),(1557,10330568530181138620424),(1558,127008962560169),(1559,1044962122311262409),(1560,206716307120201),(1561,13909313446075121041416),(1562,981897982155882520),(1563,8634089656273023344775),(1564,70126147096801536703266948),(1565,1040455772629680294),(1566,9445872513898734166173),(1567,126451958227017),(1568,1139548160517439645),(1569,756691058054692904),(1570,16711983273),(1571,118211594543254),(1572,140754200355017),(1573,15348159470078624301064),(1574,196266852524068),(1575,563000535318700068),(1576,1585320401322909727),(1577,11806208975237504303121),(1578,1121523865665151129),(1579,16712007905),(1581,140754200355045),(1582,130307430326444),(1583,1652879341253935148),(1584,169333179818037),(1585,71637304344289428509073540),(1587,9445872507302603751586),(1588,169329153187869),(1589,139102650998985),(1590,193528878866529),(1591,8560329692229227577479),(1592,633901773896631326170330546338),(1593,1044962122512498852),(1594,1153060608667254995),(1595,140754468610253),(1596,828759099802173573),(1597,136904701313193),(1598,2695489),(1599,139104932405401),(1600,111225344864159681416273961),(1601,15435751491),(1602,8412679160296561352741),(1603,1585320400047562769),(1604,1044961021591625926),(1605,7637857378905661579399),(1606,8560068465856640852101),(1607,125908847091913),(1608,14430101654),(1609,27918278760),(1610,16980582584),(1611,139103322128580),(1612,139103321948317),(1613,7416419867933875028103),(1614,1950094376806252576),(1615,15975389310328519335968),(1616,4612122918173140230176),(1617,139104060448988),(1618,16980476129),(1619,1040432680939102358),(1620,1337628469937086500),(1621,8449626711987856973988),(1622,1117002666804518993),(1623,111225344864159682557190192),(1624,563003284097597469),(1625,8560320698774741164228),(1626,1008926177124515936),(1627,16711614569),(1628,7674638254518985408648),(1629,9335047910074916995096),(1630,1261043631738003478),(1631,16711950517),(1632,279805884528888644087987830792),(1633,139104932602009),(1634,11806208975238779363357),(1635,127005942497455),(1636,76471679218438219076198424),(1637,945868635180155013),(1638,17181909161),(1639,1261023840260202504),(1640,8560118009301034123397),(1641,103366241099940),(1642,8560329705974398263431),(1643,574474002033391393987513073798),(1644,1585320401322631193),(1645,75264266203015660738723990),(1646,104466155503782),(1647,16712007849),(1648,139104932864153),(1649,9445872513899069669533),(1650,1035941177416278183),(1651,1153045214430617760),(1652,193528073035808),(1653,16980492481),(1654,130307430383793),(1655,2040001),(1656,15771836550),(1657,1071983720075411495),(1659,139103322169540),(1660,139103322169477),(1661,15772336249),(1662,17181909145),(1665,828750302635253896),(1666,11806353092076257017881),(1668,18777597050402363529304283675741339692),(1669,238045945315336),(1670,1126036812013772990),(1673,99135754595085519656919108),(1674,136904567095465),(1675,15772344501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185411486e31141 0x8a62d9802d1236 0x190e0168cfb1235 0x1fc0cb8acb147d) (w 0x122c3fc88d90f5e 0x148c57f8479090a 0x206c44486e382ca 0x190c28a84a11a2e)) (q (w 0x16fc1b0865b0ce2 0x1bc21a822f0b76 0x8a4316851b0a82 0x1f5430a87770e86) (w 0x245c016891b0b9e 0x1ebe0be8c188b7f 0x228428a86e31035 0x128468b88890f5e))) (q (q (w 0x10d411785bf0c86 0x1bfc114854100de 0x18543bb87430ef2 0xb448d85cf0faa) (w 0xe9c481406f922e 0x8be26b8a7c8453 0x23a2037c5b300dd 0x18521d3c4391a2e)) (q (w 0x1a3415d4435915e 0xb448d86150ef2 0x22222a0c3a71112 0x12044cf43a7874e) (w 0xe941d345b38e46 0x27921d2c5411142 0x150603783a785da 0x15044a88cf100dd)))) (q (q (q (w 0x121428e45418942 0x23a42a083a48b7f 0x23a403780fd0872 0x132c29243a58872) (w 0x16242c982288873 0xb448d857b121a 0x7e2114c3a50ad6 0x240c2a4854b017e)) (q (w 0x33540a688d90b0e 0x2434114886f0c86 0x1bc1d2856b0af6 0x16e42de802d1236) (w 0x39c08b402d8b76 0x9640f2406f809e 0x80a0a6c1ff0406 0x19b45a641f980b2))) (q (q (w 0x17dc48a41ff869a 0x4ae09581568453 0xb021d2c28f0bfd 0xb720e1c3270386) (w 0xc8c319454185ce 0x161e1458b5a8af7 0xb6a2dcc80b0da5 0x15922ddc2ed06ea)) (q (w 0x6c411a45bd83e6 0xb6c16e836b06e2 0xab42a045cf805a 0x118423385f68a83) (w 0x6e419382c088c3 0x190e1b983ae8c67 0xdfa371c0950095 0x1c8e0168375105a))))) (q (q (q (q (w 0x1f56141827b0da5 0xae23fcc72305c1 0xd94369481b864a 0x9c418486f86c6) (w 0xb62418c54f004f 0xb02444c1b30362 0x2bf2199c1b90666 0x3a405748a185da)) (q (w 0x175c0ec40af8246 0xdbe016836e81d3 0xdda11ac02d0469 0xb43c64377805a) (w 0x22be0168a3a8f1b 0xd0a1a3c02d068d 0xb45024343805a 0xcf6016833c91b3))) (q (q (w 0x2b82474c02d159d 0xb44db4903805a 0xdfe016837e921b 0xd1248bc02d1641) (w 0xb458e4345805a 0x22ae01688aa9237 0x89a005c02d0015 0xb45584227805a)) (q (w 0x26b601689ac923f 0x424d9c02d16a1 0xb400a4011805a 0x21860168860802b) (w 0x20020edc02d03b5 0xb40484801805a 0x24e01680928123 0xde24dbc02d15b5)))) (q (q (q (w 0xb46384379805a 0x28960168c66940b 0x30da4cac02d1329 0xb466d4a39805a) (w 0x7a601681e89477 0x2472016c02d143d 0x2c3bd4a1f9716 0x299608182de947f)) (q (w 0x17fa53ecb330fb9 0x9842dc4aa58516 0x2b3e00a87449563 0x2c00a80110eb9) (w 0x228c0c187fa95a3 0x540088a3e95b7 0xed414d836e947f 0x6c44504adf875e))) (q (q (w 0x1d942fc48a18366 0x2c00a872a95c3 0xdbc4ca83b295e3 0x2b7c1a8834115e7) (w 0x2da590c661163b 0xac418d82d9029e 0x18e205bc02d046a 0x1664639414f8656)) (q (w 0x2c0088ace8c73 0xc7c19386d6959f 0x2cfe19887e29677 0x2d4600980091005) (w 0x2b7c19f834f15e5 0x24256fc667067f 0x7446694af39142 0xe041be82349703)))))) (q (q (q (q (q (w 0xa5414d80b686fb 0xb205bc375075a 0x145c149402d86fe 0x4400b43818a22) (w 0x19225cac00b002a 0x113420d4bd9849a 0x30406987669833 0x145c65a40c18f6e)) (q (w 0x4457840d38a22 0x306e2f385fc95e3 0x30de3ae859f12c1 0x31660d78bc710b1) (w 0x30de1e18c370e69 0x319627f8509147d 0x2d42321c3530c85 0x2d4600781b117b6))) (q (q (w 0x319e66881df0429 0x2322638c4ff1869 0x1592639c10301fe 0x33462ce847188e2) (w 0x2812669c6111109 0x296c2fe4cd58706 0x33c6123837e99b7 0x2f8e1568be30679)) (q (w 0x338a67ac65d12b5 0x73c53a4ce38cd2 0x33fe28487ea99f7 0xeaa680c5d70469) (w 0x114c2f043ab832e 0x343e2a6854b1a0f 0x12e2688c6ff0ed5 0x199444e44b98b86)))) (q (q (q (w 0x346668883969a2f 0x118e2ff84630bf1 0x346e28885170fd5 0x207219fc19b067d) (w 0x347606e80e512e2 0x4268fcbef11f1 0x19444a14d2187da 0x329e0f68ca705be)) (q (w 0x25f6292897d0731 0xefa691c7830229 0x16746534d2595aa 0x279617589e4994f) (w 0x5ec693c48b0a49 0x34ae33c886e9a53 0x5e402d828f0ead 0xcfe175833e9a5b))) (q (q (w 0x452394c7290725 0x3bc16e4d2f82c6 0x277e1c289de9a63 0x2b7a699c5a30c35) (w 0x6c410a4adf8336 0xa3c1cb4d35835e 0x2aa69cc17f1a6f 0xc9c0e44d3b8136)) (q (w 0x34e20e4c2bb057a 0x34f6245817f12fe 0x2a2269fc2870731 0x26426a0c5ed070e) (w 0x2da6a1c4ef068e 0x2de1758b1d0c46 0x1912697c0e51a5d 0x296c2914d45868e))))) (q (q (q (q (w 0x145c65d4a5b8bee 0x1ef431183470c8a 0x9a613489ac9977 0x166c30d4d47875e) (w 0x352e3e487d11a93 0xdba6a3cd471205 0x13ac2ef4d4d835a 0x188c23a865a9a9f)) (q (w 0x191426282929aa3 0x32ba6a9c6230556 0x5ec5234d558eca 0x189c5b589ac948f) (w 0xec44d98299053e 0x2dae0bd8128935b 0x20743fd8adb0c85 0x20544db87f28c87))) (q (q (w 0x2af256dc8430f52 0x1f526abc3df03c2 0x1af60a682030d7a 0x26ca6acc31d0581) (w 0x63448f83b30682 0xd1c6a94d5b86e6 0x20b460a85eb0bda 0x35762d086189aa7)) (q (w 0x1faa6afc24d03b1 0x263c4aa8457098a 0x2fcc6a885ed122e 0x6b642a81ad06de) (w 0x3a62a480e90a99 0x263e48385831241 0x218a5f8cb0717e1 0x265410d4d619662)))) (q (q (q (w 0x17b45f94d639392 0x272604089c897e7 0x243a6b2c5ed0ac5 0xb626b3c86b0b1e) (w 0xdbc5f94d6986de 0xdba5f9c91706a2 0x4439a4827904e 0x319a6b5c0150016)) (q (w 0xb02633c2eb03ce 0x15d447f47838f06 0x7a46b24d6d920a 0xf4450a41e9846a) (w 0x35960b787f0942b 0x28926b7ccfd0fad 0x17c45444d718bda 0x190458088929ae7))) (q (q (w 0x29413582a29603 0xdf43c64d75815a 0xbd407a81208f1b 0x1640bc86729aef) (w 0x34063138d009af3 0x35ee2ea84f70c81 0x35f628885171ad5 0x2d3a6bfc04f0231)) (q (w 0xd1a6c0c17d00be 0x5f45354d839a82 0x360e6c1864494d7 0x19226c2c44d1125) (w 0x19261a386451a02 0xd72680cd511ae5 0x88c6b84d738622 0x19026c3c8251a86))))))) (q (q (q (q (q (q (w 0x5bc3ab4d859b0a 0x2f6453a475780be 0x24d45524a758bae 0x362613f8b3a97b3) (w 0x202e1b2880b10dd 0xe62684c5e51a11 0x362e0bf897f92fe 0x27826c6c1b90571)) (q (w 0x260c1604d8f82de 0x36462428d809307 0xe42098c4c90261 0xbc445b44c993c6) (w 0x28662b98a18916f 0x82a2c3c58f0b0d 0xbdc5f1420b8ada 0x329e1798ca697c7))) (q (q (w 0x34a58ec2eb1639 0xeec38640d38a16 0x1c362db8d088777 0x25e205bc661016d) (w 0xbb457949798b06 0x342642881da95e7 0x1d1a6c9c6691891 0x15fc4874b2f965e)) (q (w 0x16c08d4d958b22 0x13ac6384d9782f2 0x31c6277818519ce 0xc741948ce30fc5) (w 0x36661778bec99c7 0x33fa6cdc60305c1 0x2e944394cff89fe 0x2e660f08b989b3b)))) (q (q (q (w 0x1eda62fcc5f0bd1 0x2f926cfc17702fa 0x368629885950bd6 0xa1c6d1c27f0db1) (w 0x15d42be88709b4b 0x2cc45fe8d608afb 0x21b42c7891497fb 0x369e1f983be9ac3)) (q (w 0x35b26d4c2f10059 0xac40f448cd919a 0x36ae18f82ba9adb 0x2352387c70f07cd) (w 0x1e5a6d6c8db0aea 0x46c34f8daf9372 0x186446e4db180be 0x23c46d888809b67))) (q (q (w 0x5f45474db590ce 0x256a547c1bf00be 0xc7419487fd09ea 0x241c490888d13c2) (w 0x256e0be861910e6 0x3846dbcd230579 0x1a3e34781149b73 0x1b141cb82611439)) (q (w 0x19fc59d8daf0dee 0x36e4339804f00aa 0x2d9414589e1143b 0x21cc4838921037e) (w 0x5f432e8919118e 0x36ec32e888c9b77 0x2a3c46d495b92b6 0x13d43f64a8f920a))))) (q (q (q (q (w 0xca402f8dbb8c8a 0x16144f08673063a 0x234a6dec28b037e 0x5f46dfcdbd1b22) (w 0x13c41864dc18c46 0x14442f18af10bee 0x20141c2865b1aa2 0x1d0435387651a5e)) (q (w 0x197429186230e8e 0x370e6d786f6861b 0x37164838d9311e1 0xc741948c990ff9) (w 0x207c34f8d2e9933 0x259447d850b1b5e 0x2d8c47c4dc59b8a 0x19a46d94dc79242))) (q (q (w 0x261c1014db391a2 0x261e0df8db300be 0x37264838b6311e1 0x142c3398163103d) (w 0x261c46e88fb00be 0x371414581bf0b0a 0x219a4c3cdc91b8e 0x22026e2c87316c6)) (q (w 0x37144c3888d16c6 0x19746df495b92b6 0x5f42cd8a8f0c46 0x6fc1458a1c930f) (w 0x231c483892113c2 0x5f42b589871232 0x218c242830c930f 0x261c43988710b36)))) (q (q (q (w 0x21f2186c17d0ad6 0x222c42d859b1b22 0x2f32186c30d111a 0x13fc2978ce718ee) (w 0x34bc08d881d02b2 0x19a42738daf0d3e 0x241446d88f900be 0x34c1a382aa930f)) (q (w 0x20fc40987f11a82 0x139c58040d38cba 0x5640b1816f01a6 0x261c311865d1b7a) (w 0x31dc27f821c943b 0x58c2978ce7102a 0x2642547c4e702b2 0x46c35286fd168a))) (q (q (w 0x139c02f8a8f168b 0x287447888d30cd2 0x261e2cd89870516 0x2f5404485db0545) (w 0x23430484a508ba 0x1ff467f83cf131a 0xe240b1816f103e 0x278250ec49d09ce)) (q (w 0x35e43d98a1d1932 0x248447d81bf0516 0x261c18389070b62 0x261e186856b0712) (w 0x1401087010f31 0x10ac63b845b0546 0x1b3c12980db1a5a 0x361c6718893094a)))))) (q (q (q (q (q (w 0x142c65287bb1322 0x19a427388630c46 0x21cc43388710b36 0xa8e1868389130e) (w 0x14bc4038c7718c9 0x2d14273815902c6 0x19a4273887d00be 0x216c440859b0516)) (q (w 0xc34151888d1116 0xcc0f242a392b6 0x33d2019c6970d76 0xc7419487b709ea) (w 0x19746c141e593c2 0x5dc3db84f50c46 0x7963de81e513f2 0xc7c19382610065))) (q (q (w 0xa2c4f083970067 0xc36312889284c3 0x14bc6738c77186a 0x299c101826102b2) (w 0x139c6d786f70d8a 0xa2c0f287cd0cd2 0x1f5c3e98585037e 0x1f643e087bf0f9e)) (q (w 0x3a20f2c5530546 0x9861e989f70052 0x267a151c5950a62 0x133c3ab830904f2) (w 0x29d43fd831d046a 0x11ec26586490c8a 0x21046c0851f0882 0x1d1c3198a610c46)))) (q (q (q (w 0x46c34f86a71372 0x230c48a885100be 0x1654298862d11b6 0x355c543430982fa) (w 0x18ce145817d14d6 0x192618e83291b75 0xb046be81b7142d 0x39437b880f1372)) (q (w 0x197432489f50732 0xc2414586330c46 0x1654298817d0546 0x19261ef8b7e8613) (w 0x6dc38b8abd0a9a 0x2a1c33986a303c2 0x17c2ca85310236 0x2d8c06946978b22))) (q (q (w 0xa2c34b816302de 0xc241518db31b8e 0x1faa069c1e50b2a 0x1a12151c6850946) (w 0xa8c11a43098946 0x9443118841185e 0x28541e989f70a92 0xa8e42a85310b2e)) (q (w 0xa8c46e8d911241 0x14c42cb82608547 0x1bf464c83988d2f 0x1c061458d9d0d4a) (w 0x58c4adc50b103d 0x1a5c46e89210e02 0x79406982a311f6 0x137c2788af081a7))))) (q (q (q (q (w 0x8d41848af08547 0xa8c3208a750baa 0x188c4208da10cba 0x34c43988250b2a) (w 0x222a069c1e50a62 0x2d8c43e88810c66 0x223442d859504c2 0x34e0f2853101a6)) (q (w 0x1edc420865d1975 0x30043dc852302ee 0x178c2fe87690e86 0x30541458591090a) (w 0x2d8c3e487cd0fae 0x1f643df859504c2 0x34e0f2853101a6 0x1b220f2ccdb0a45))) (q (q (w 0x18b44ae43099b5e 0x1b262cd86190d2f 0x40c371c0670dc5 0x1b22380c1f307e6) (w 0x36c444d46c981a6 0x19ac3104987912a 0x82250bc8a30c43 0x2d240a680e10792)) (q (w 0x1b14389806f022e 0x36bc104c05f0d3e 0x226c52c8a1d837e 0x18842a98891112a) (w 0x188443b4a17942e 0x5c43214a17942e 0xbbc3358db102ca 0x190e46d89051146)))) (q (q (q (w 0x203a53ac3751aa1 0x4543d180e51ab6 0x20dc6d7869f16d6 0x12145a74a8f9b62) (w 0x2a3c4698b4580be 0x2a3e4c3866b05de 0x224444a8a1d1135 0x356c3d14a1d8ad6)) (q (w 0x8225bfc837101e 0x12146d7871317be 0xbbc56d81bf16fe 0x5ec0b88a1d0cd6) (w 0x15ac3218a8f02ca 0x201c6ad879a8413 0x12145a7816502f6 0x222c177866b00be))) (q (q (w 0x824414887710fa 0x34c2a986c9142e 0x18b44a986188413 0x11e41e484108c87) (w 0x38435d852f0cee 0x46c08b814d02b2 0x1a7c362871300de 0x139c02f81bf1b5e)) (q (w 0x224444c88951136 0x23420a6c62d12a6 0x19de1778bed1b6a 0x56c3d38d5b1025) (w 0x351a0b6c83f02da 0x5b43f884f506a6 0x5641778bed107e 0x18b44a9814d0cee)))))))) (q (q (q (q (q (q (q (w 0x21dc6cc8880829b 0x3124321856b029a 0x154c316820912a6 0x24ac08a414d81a6) (w 0x826072852302db 0x16c33bcd5b0f31 0x20941048b4f100a 0x5ec33b88048d77)) (q (w 0x218c24286bb02ca 0x2fb4438859b10ce 0x2174177866b0c36 0x354c53b4677904a) (w 0x228c44a8485169e 0x17c4ae85950c86 0x98433b862d112a 0x165431085950a62))) (q (q (w 0x5360698677029a 0x1e3c1a981750f6d 0x1ef41b98d5b075e 0xd4c48f426182b2) (w 0x57c0b487b70f1e 0x1ef40ac82610f72 0x18865f9895484c3 0x16543e782610611)) (q (w 0x186c3eb87cd090a 0xbbc3358bed1a96 0x5343e087bf0f86 0x26b20a6c0d30aa6) (w 0x1ecc346818d1ab2 0x2d3c29180590e8e 0x98648381bf10aa 0x1ba405586a514c5)))) (q (q (q (w 0x245c1cf82c10132 0x356c0c689ad063a 0x98423c848b0f66 0x241c0df885506e6) (w 0x207c0728db68133 0x6b448381bf0132 0x24843ec8873111a 0xec43138b608133)) (q (w 0xdcc27a83530c8a 0x5ec0b8881f0ffa 0x1f6404c815902ca 0x264316896c8133) (w 0x2660a680d3114a 0x1882055c0291535 0x229447d818d89ce 0x34c0a6809910aa))) (q (q (w 0x34bc4958cd88133 0x188c43d894681a7 0x2d618f80b4829b 0x6b644587971209) (w 0x9860f983f30dc5 0xc261c98d89072d 0x27da1cfc1390f19 0x153a321c5310b2e)) (q (w 0xed233bc5d507b2 0x262134c3af04d2 0x31a43fe40998c1e 0x20d235dc8a5076b) (w 0x1aee35d86c98b3a 0x1ccc45289290575 0x13d435d863b0c7e 0x18fe2ed8d1a8c77))))) (q (q (q (q (w 0x71448386771a35 0x8d412b8b3b0cfe 0xaf415d81b70c7e 0x366c30382b10c8e) (w 0x2154463891905c2 0x39c40f8385114a 0x7b406e80e501c2 0x18fc25b8ac081c3)) (q (w 0xb84158860710aa 0x25842cf8cac896f 0x207c600894b07be 0x366c3038647096e) (w 0x1a7449c81ed05c2 0x5f408a86a70e8e 0x13045a944b7914a 0x34c60081490db2))) (q (q (w 0xe14490881f04fe 0x2d5c6828327063e 0x1ac4463891906c2 0x1d1c35286fd0d3a) (w 0x34e0be81150d4e 0xda20a4c0d518e5 0x5241da42218442 0x85c1e78cec8293)) (q (w 0x6dc03f859f0836 0xaf43d988dd185a 0x11e4245848507be 0x52440f8c011296) (w 0x12dc31186471242 0x1a9c49c874701a6 0x5f407081150d3a 0x7b431d8733114a)))) (q (q (q (w 0x137c5b740d38132 0x52618e82ba81c3 0x323446440d381a6 0x23742cf826103d2) (w 0xacc24584850f66 0x270449086070562 0x37442a81ed0a46 0x5f46978115103e)) (q (w 0x1a943a18733114a 0x34e04c80d30dd2 0x264069873311f5 0x34c399888c81a7) (w 0x19a436440d38132 0xda60f68cd684c3 0x1a7c4dc8149139d 0x2234452895b1a5e))) (q (q (w 0x34e04c80d304c2 0x31e2130c66b0d91 0xb6463982b1132a 0x7b4175837317b6) (w 0x12cc05b43b590aa 0xda205bc26110aa 0x319c03f80650a62 0x245c1d181a51ac6)) (q (w 0x2dc1a983510682 0x21540f682eb163a 0x25b42598261076a 0x84a05bc3890c5a) (w 0x101c3d982a10846 0x1d24089804d00b6 0x1cb43a3873d0d4e 0x237448384850a46)))))) (q (q (q (q (q (w 0x15ac2cf85991242 0x207c0728165016e 0x7b417588fb076a 0x98442a818d04c2) (w 0x2a6a05bc09901a6 0x2582069c53103a6 0x35c2089c3c3077e 0x139c32f8d43029a)) (q (w 0xc8419686d6831b 0x2de30780b6834b 0x9861bf82b105c1 0x1f642ce82f31389) (w 0x26604c80b70c1e 0x18042528c3d01b5 0x2de33684e7181e 0x23221a0c0c30ef5))) (q (q (w 0x8e41cc43a38186 0x234211cc3270582 0x1a343cb43b595b2 0x108e27a8d44880f) (w 0x10ec00880150779 0x9a21edc3db07b2 0x12145d542698336 0x39c6bf44b79862)) (q (w 0x13060b2880681cf 0x9a61a9866d04d1 0x296446d858511a5 0x18fe2c884108c77) (w 0x108a335c3c50d51 0x462211c6231a82 0x10bc28c469d977a 0x190c3e746b18856)))) (q (q (q (w 0x1f6235dc1b7037e 0xa2c4bf46e38c1e 0xa3c3cc478d890a 0x33c3b647998516) (w 0x2540524835817e 0x1124236801090f7 0x25fe1ee8c9692c3 0xb824d6c30518f5)) (q (w 0x249c3224a178566 0x2df2493c31d0652 0x298e5f98a1d94ea 0x137c547c4a30961) (w 0x2dbe07a896e9677 0x22725bfc0bf0ea9 0x11bc1fe4bab8c1a 0x2f6e4dd811a97ab))) (q (q (w 0xc6a5efc60905b1 0x72c163412f825e 0x16c46e431b85ee 0x128c3054c158f66) (w 0x3196308875c985b 0x36a633c3e5126d 0x31e62ea80150016 0xbbc048815112dd)) (q (w 0x188c1c38a04991b 0xac2e684b09933 0x348c3cb4cad8c82 0x1e0c08d4cbb82e2) (w 0x30f266bc3290f07 0x29a42074c3d89ea 0x309e4dd8c2694d3 0x30aa66dc2110a9d))))) (q (q (q (q (w 0x33b646e8ce380be 0x33fe26f84f11969 0x25fe273802b12fd 0x325a691c1a11265) (w 0x10ec00580150782 0x175427e886107b6 0x6846734d2f994a 0x348c6978d849a83)) (q (w 0x36b2691c62309ce 0x2c406d4c3f987e 0xc6c2ef8afa9a5f 0x139c4498603069a) (w 0x350e17181fe8637 0x1f34440805f1099 0x219c1458cfd1002 0xc7447c88f1107e))) (q (q (w 0x6fc66b48018556 0xbbc30e484d82de 0x47c3118b0099af 0x25fa6a2cbed09ce) (w 0xe842974d478c02 0x352e3228d850743 0x12c463b83a108a1 0x139c6a5860112fe)) (q (w 0x25fe3008c968743 0x352e57d86450b9a 0x354e27382c301b2 0x139c6c28c771a8d) (w 0x18945948b3a9aaf 0x19142a1897e8c4b 0x325a2a1c4e715f6 0x139c1ed8c7918ea)))) (q (q (q (w 0x2ca621d83c092ff 0x3543008d7b0022 0xf6c4bf8c970186 0x31d62a18b6292ff) (w 0x365446d857911a9 0x22542bb889c9ab3 0x1646254d639146 0x312e6d781bf051a)) (q (w 0x35c63fa81710fa1 0x1e3a6bec6111139 0x19126c1c7b702ea 0x2664414423f847e) (w 0xa2c2c782409333 0x36261f6841c9b0f 0x136a6c8c4b710c5 0x15437946d18da2))) (q (q (w 0x161e2c389149b2b 0x367619682810731 0x16ba6d6c661113d 0x6dc2a785510a62) (w 0x17fc10183c50b82 0x100c146805d160a 0x147c2678b5280bb 0x33c5bf45af8a46)) (q (w 0x2042d28420960b 0x16dc1144b7f87a6 0x741e642298b6a 0x185200ec40f0812) (w 0x181450a4be997d2 0x36ce60887dc9b63 0x27da69dc4931a75 0x7445e34db58b4a))))))) (q (q (q (q (q (q (w 0x36ee04c87d09b6f 0x2fc1e98da70839 0x190c0d780d30102 0x446d8898c81a7) (w 0x2cec20e84690802 0x2cee1e9808116fe 0x369e3fa85750ff5 0x30e26d8c00b0781)) (q (w 0xfc20b4dbd819e 0x40c1704dbf8842 0x19b46a08d229b8b 0xca46624d2389ce) (w 0x350606c8766998b 0x7e25b3c05716cd 0x188c4494dc7851a 0x7cc6e244eb89d6))) (q (q (w 0x15cc5ec8c209b8b 0x3726343885297b3 0x37226e5c61111e5 0x2a6444e4dc98b5a) (w 0x373630786111222 0x243c4358dc10fa1 0x37066e48dcd0c22 0x1fc427a88011125)) (q (w 0x1f342b9805f109a 0x23cc478886711f6 0x372430786231b82 0x184443545739b9a) (w 0x184432e89109003 0x23522b9c5730c1e 0x334c2b988938c22 0x24442d68b628ae7)))) (q (q (q (w 0x15ce2b9860f0c22 0x183c488884703b5 0x207a2b9c6110ae6 0x5dc0b587fd0846) (w 0x26bc32d442390aa 0x7943a385e30dfe 0x178c0f249af9802 0x8326e0c6230cb6)) (q (w 0xd8464c83970996 0x108c4d7881f1b82 0xa2c30788550c46 0x248424289070b16) (w 0x298c452420d8c1e 0x215447d8573041a 0x836307887311ba 0x1d7c070845f0bd1))) (q (q (w 0x170413286d90c8e 0x320418e832d0642 0x1d941cb8399154a 0x24643a387410dfe) (w 0x5dc29186230516 0x1ff430784850aa6 0x23ec316896d01ae 0x183c43989070b16)) (q (w 0x1e32190c60f1242 0x1ff2196c1770652 0x25b419684238196 0x24841908099111a) (w 0x21cc47d85730c5a 0x836106860f11ba 0x2d2455285390405 0x1c5c33a84850516))))) (q (q (q (q (w 0x132c5a643218eca 0x1d041cc8a27063a 0x76a196c17d0df6 0xa2c19683211086) (w 0x296402f82e91a12 0x148c5978dc0865b 0x1edc242828b02ee 0x26ac52c832d0fae)) (q (w 0x20940ed432d8132 0x76a196c099065a 0x264106832d106e 0x20fc0ed432d8ae6) (w 0x15cc1068099065a 0x14e667e820c865b 0x17a60bb83291741 0x83432e85390659))) (q (q (w 0x3ce0798b04865b 0x14e619686970419 0x2645ba882d03b5 0x15cc1068539065a) (w 0x836106853919fa 0x2fb46a98d450131 0xcb610685730cd2 0x26427382c31321)) (q (w 0x1a5e22885de8a73 0x14e62b985390419 0x46440f80dd073d 0xe6437c86a119da) (w 0xc741ab828b02de 0x14e40ff8b4d114a 0x1f644d5805f0ffa 0x83427385730132)))) (q (q (q (w 0x183c490887311ba 0x5644f0439f865a 0x188c446852f124e 0x348c0688d57114a) (w 0x8342738921073e 0x183c1968873120e 0x1bf45cc8aae873f 0xa2c35186a50cea)) (q (w 0x83432f839e8a73 0xe7e07e8988841b 0x160446b83b71201 0x1d7e48a8d610b1a) (w 0x1aa635483c5082d 0x249e50f84cb191d 0x2fcc1d88c6d12a9 0x140c47a89271b5a))) (q (q (w 0x212c1f786a91202 0x24ec3a483750712 0x9dc3bb87430ede 0x1d94114847916b6) (w 0x24543af86150eea 0x140c47a46a991ce 0x1f4a493c4851097 0x221c001875301fa)) (q (w 0x21b4480853d037e 0x140c2cf859711ea 0x8a449388d70d52 0x1dbc3ba87490eca) (w 0xdd42da89150c2a 0x14f6473890b0ebe 0x1fc480866b1261 0x235c3d683ef076e)))))) (q (q (q (q (q (w 0x21b423c84850916 0x1d9448a85870452 0x18543b787750e92 0xede44f890b11ce) (w 0x40408480d90e49 0x2472354c8e70cd7 0x1dbc49d8be719f2 0x227c1db88f50c2a)) (q (w 0x40408487250b6a 0x1aa4443853d11ce 0xede473890b0ebe 0x18543ba87650b0d) (w 0x159229ec53d113e 0x235a2c3c3ef0b3e 0x1d941148587124e 0x181c48a86150eea))) (q (q (w 0x1aa643681ed05c2 0x1eb648a84850451 0x212c30a87750eca 0x167c32c8566924f) (w 0x1aa449388d707de 0xedc29e886d03da 0xede48588e70ebe 0x16741798ca70c35)) (q (w 0xb7c328861a8a7b 0x193c30c46519286 0x186448c46a99286 0xcac5c1475f876e) (w 0x58c3af865d123a 0xbd440c889f0fa6 0xb744e0836106ea 0x242c2da86a905c2)))) (q (q (q (w 0x2402354c3b71232 0x1d44346886d0f2e 0x165448081bf091e 0x14f443686a90ebf) (w 0x1aa648583b71232 0x2c623afc75f10d9 0x1d7c25e86190c0a 0x239c29e86a90abe)) (q (w 0x157e1db89191216 0x197448e8a9f1229 0xbcc43686a98b6a 0xbbc44f81630c32) (w 0x1f4c08388190c3e 0x342c3a8475f81fa 0x21b402f81bf091e 0x166c2ce890111ae))) (q (q (w 0x3f43e9875f0b2a 0x242c473855f01ba 0x7922afc3b71232 0x21b444f816b0516) (w 0x1214335853d1636 0x206448a88d711ea 0xba45dc8ad917de 0x239c2db855f110e)) (q (w 0x157e1db89191216 0x186447a817d0d51 0x187c177889f0a06 0x14f443686870fa6) (w 0x15ac4c588870ebe 0x239c1db89190abe 0x193c62443b79216 0x339416f453d85a2))))) (q (q (q (q (w 0x19ae30683b68abf 0x2cd4114848511ad 0xa2c3c3886d0eca 0x24540be8a3317ce) (w 0x33bc64a889f123a 0x21b23afccb70b6a 0x249e5698b350006 0x1d0c51384d71765)) (q (w 0x235c2428b9f0ed2 0x24742b58915124e 0x20640b28c950c3e 0x177a493c8e71772) (w 0x2ebc155854504a2 0x177e553891b14de 0x23d43af8927110d 0x19ae335891917de))) (q (q (w 0x6fc24784070ea1 0x221c179886d1202 0x28dc3b5440785d2 0x17c2428b9f0ebf) (w 0x5f42d088d7122a 0x18642b584070ad6 0x221c44f817d0d52 0xbcc17482ef10da)) (q (w 0x249e3068918880f 0x1f4c1db866b080e 0x249a203c8e71096 0x1874493466b85ea) (w 0x1f4c32e89268fa7 0x32c3fb47d38cd6 0x5ac4a0484b89ae 0x212c2da85151032)))) (q (q (q (w 0x183448c8a3d113e 0x1f4c28188f5123a 0x239c1db84070cd6 0x221c5f3889e876f) (w 0x19ae17786d4880f 0x32ba36acdbd0961 0xa2c2f447d38b22 0x206607e82e08bd3)) (q (w 0x17e2425c4d71091 0x17ea493c5c30b0a 0x183c44b49319a22 0x37c07186829287) (w 0x6d430546838852 0x58c3c949ab8366 0x5843ce49af82f2 0x77a4d7c9af1012))) (q (q (w 0x151610d82130a8a 0x21544e0c60f1075 0x2c741718226943f 0x19041a88d4e844f) (w 0x19b427385730c8a 0x19b458e82270132 0x7541b783ae844f 0x15ce5e382e3069a)) (q (w 0x30f43208ce718f1 0x13f4113857309ce 0x2152113c6230cda 0x8fa2b9c60f1b32) (w 0x2f1c1a68afb0a8e 0x2de251bc4e70cda 0x2de05b849108de 0x2dc46e805b18cd))))))))) (q (q (q (q (q (q (q (q (w 0x28dc04c897f1222 0x36643ec84fd0cda 0x264429405b8c1e 0x26541d640b79b32) (w 0x350c1a688270c4e 0x16c05b89a705c6 0x255c3ec87b301ca 0x146c30784e71b32)) (q (w 0x68c0ac866d0712 0xb6202dc573044e 0xdbc1d682a51482 0xab41a6866d03aa) (w 0x31641718379178e 0x139c0ff40b78c5a 0x173205bc2e3016e 0x7d467b8afb06ce))) (q (q (w 0x173c16e822306a2 0x34003866d0202 0x371c47540078566 0x7fe2c48daf0d8a) (w 0x238c6428d9911da 0x21fc3e588650f4a 0xde405b805b000e 0x89e67c80da800f)) (q (w 0x238c4768c8503fd 0x21fc3e588650f4a 0x139c6cc8269044e 0x2dc02d8379000e) (w 0x1144673843a800f 0x89c27383530336 0x19b4009883b19ee 0x24c56383bc83ff)))) (q (q (q (w 0x33e41d08c6b1596 0x13f433684a119ee 0x183431088e484d3 0x139c13488ed06a7) (w 0x2dc0ff800705de 0x25fa003c4fd00b6 0xde647682698a02 0x13f41348d9906a6)) (q (w 0x7fc003866d09ce 0x1e02d84fd016e 0x9a405bc4e706a5 0x19b46db837903fe) (w 0x3664003805b09fa 0x23b441d80b684d3 0xc6a05bc05b1b32 0xc6e336834d08a2))) (q (q (w 0x14041ce84510029 0x89c159810105b6 0xc6c0ff833f163a 0x19b413480b719ee) (w 0x1c175805b09fa 0x16e2ab8532800f 0xd2003cd23000d 0x15dc689403580be)) (q (w 0x24bc2368560816f 0x2df20ffc449093e 0x17840f483130c9e 0x21542a382170496) (w 0x18a4305803f07b2 0x7bc2b183db0946 0x35b20f4c5310b32 0x21540f4854b039e))))) (q (q (q (q (w 0x14c4314860b0b32 0xff20f4c3db0946 0xf4c1ed81e90a1a 0x17ac1fa856083d3) (w 0x42408083bc844f 0xc6e19b82ba84d3 0xcfe6118bad0da5 0x12c21a9c6230c8d)) (q (w 0x36321bcc3db09ca 0x9fc39343a1866a 0x35c00b427d84fa 0x50455443ad89ae) (w 0x176244805c8283 0x15321fac32913c1 0x156c32d43fd8b2a 0x2bb2169c60305a6))) (q (q (w 0x91c11a8a2f0626 0xdd437583b3075e 0x10ee38685f68627 0x2a0a236c0b10215) (w 0x143451f449f82f2 0x183c43f45478a26 0x15ce02f8bc88aaf 0x189e0da81b10ad1)) (q (w 0x343a336c2f515c9 0x18b461288430b2a 0x21440da81af044a 0x188c25089aa8e4f) (w 0x20ea497c859104f 0x269e42a866d0c22 0x15342a589651a0d 0x26ae0da81af044a)))) (q (q (q (w 0x1ef251bc65d1a01 0xa2c39549a7934e 0xf94242872c9483 0xc142ce89c894b3) (w 0x6d40d8800f19a2 0x298e2ca89649393 0x1c9c42c8967065a 0x269c42389c90e56)) (q (w 0x19b441d80d10ef6 0x4c39c87bd10aa 0x1d6a336c00f0012 0x269e3078967904e) (w 0x21424e4c3611031 0x3c00487350b1a 0x2f744124a9f8026 0x32bc640840f04ee))) (q (q (w 0x1c640d881af090a 0x2a9e3ba87650eee 0x2a9c554c503107d 0x4c00780090e6a) (w 0x178c54f88511862 0x6c42b2856307be 0x3c0048735036a 0x11c239ac8470026)) (q (w 0x2a7e0da81b1001e 0x2439c87351381 0x7239ac013001e 0x10d200ec5c30bea) (w 0x30a455485f582d6 0x1454401882710b2 0x3c00980090e72 0x209e0d881b31392)))))) (q (q (q (q (q (w 0x27024e4c3310869 0x1cd639a856b104e 0x6c40d986591031 0x24009860f0eb6) (w 0xfbc3134827801e 0x211c39a88271382 0x189e33687bd0c1a 0x19b625080fd17ed)) (q (w 0x27da39ac4e515c5 0x22843de48278b42 0x6bc55547bd8c4e 0x346465748a1836a) (w 0x152c45085e09383 0x294463e83969143 0x269a553c17d0516 0x269e00780130012))) (q (q (w 0x189c555c17d096d 0x244648ae38712 0x2702572c00f0026 0x2a9c39549c19482) (w 0x158c2b4859d07be 0x6c400780090026 0x2c161c48627036a 0x4c2b5859d1381)) (q (w 0x189c0be800f0012 0x2c142f189650712 0x1d7430889669383 0x2400989c112cf) (w 0x27065718855001e 0x4c17e8a411a09 0xe24313800f0012 0x266406b835e9483)))) (q (q (q (w 0x1ebc4148a4106bf 0x8c411287470dfe 0x2b8c42a83890c4e 0x148a42ac9c110b2) (w 0x189c0be8855090a 0x2c7c30c48558712 0x12840da81b317fe 0x1c9c00188289333)) (q (w 0x4c2ce85950e56 0xe24313800f0012 0x12cc4238999125e 0x1a8c08d472795ca) (w 0x1cac397805f0642 0x2a7c668856b0b2a 0x2400988470e4e 0x100c0da81b1001e))) (q (q (w 0x2b941c4862702fa 0x1cac14589f48e4f 0x222417082f301ba 0x3c00481b30026) (w 0xcac1c486270362 0x21641c4862702fa 0x21541b08ae5146e 0x1c9e11587270aa6)) (q (w 0x1c9c41482e91111 0x1c9e42a836115ca 0x1cac5fe81650ae5 0xbbc17588031192) (w 0x222406e81070ece 0x6cc00982e11032 0x100c0d8800f0012 0x287a2b9c727105a))))) (q (q (q (q (w 0x20b42b9888905de 0x1c9c11287230e4e 0x6bc11288a08ae7 0xcdc3724723836a) (w 0x20665e988288e4f 0x4c00489a71191 0x6fc4174855801e 0x18c626686309143)) (q (w 0x1d72497ca070a9d 0x20dc0d786430c1a 0x4c00488c90ae6 0x324a4ccc843001e) (w 0x183c00149a79b5e 0x14d439589a71052 0x23244cc85810f7a 0x269e00780130012))) (q (q (w 0x1eba4e0c2e50271 0xb843bd8a0786c2 0x1a9c08a80dd1382 0x5f430a87790dfe) (w 0x16043de81b10366 0x232442a88591332 0x269c00780130012 0xa84175821290ab)) (q (w 0x240d881af0efa 0x20b44d3800f0026 0x211a4e0c04d10aa 0xa8410b860d0b3e) (w 0x45c0bd804d0efa 0x3c00480130d72 0x1a9c41b81b1035e 0x148a3bec6150ef2)))) (q (q (q (w 0x1d0c08789c10916 0x20b43be86150eee 0x16043de89a710aa 0x4c00488c91332) (w 0x2d42087c573001e 0x374087811b02ca 0x18543bc86a70efa 0x23244cc85810f7a)) (q (w 0x15cc00780130012 0x43e42a882d134e 0xa9a3bec5a10e45 0xa9e10c8d3500fe) (w 0x209a416c9b91055 0x43a413c1b5035e 0x894153484792ca 0x8ae11581b1035e))) (q (q (w 0xa9e0be828b0ce5 0x6c40d982ef15f9 0x29bc41441b3821e 0x6be0d7831d0656) (w 0x20942d382f30455 0x216439c81af1566 0x20dc087877d0e5e 0x3c00480130ae6)) (q (w 0x240d9873902fa 0x20620d7c013001e 0x211a0d9c32b0662 0x43c2b988370b36) (w 0x3c00481af12ce 0x20fa087c7bd0026 0x6be177810f1572 0x315a115c66f19ad))))))) (q (q (q (q (q (q (w 0x4f429745738b2a 0x2f2c414477d88a2 0x43c5544819984a 0x43c331883e908f) (w 0x215440c872a90ab 0x43c41f85730e5e 0x2400981af0e72 0x1b2642a86c9001e)) (q (w 0x21646c98cd10659 0x6c400785730d92 0x20ec087883f036a 0x8941af41b1908e) (w 0x6bc17488290462 0x203457441b5856a 0x1ce41afc32b065b 0x3c0048013035e))) (q (q (w 0x4c42c81b50ef6 0x6ca0dac00f0012 0x2f2c06d41b3801e 0x1b2608680090026) (w 0x142c401816313e5 0x198c36480d70ef6 0x168c395828b0c4e 0x6cc087883f0e46)) (q (w 0x1ce442c81b51086 0x3c0048013035e 0xd7409e8ce68367 0x16b42a1862512fe) (w 0x139c33482e916c6 0x354c1618c74836b 0x168c4d545438cd2 0x14bc09e8d4a8d93)))) (q (q (q (w 0x1c8e2738d5701b6 0x150c39186c90369 0x2400982250806 0x6bc313810d0462) (w 0x6cc3348bed0362 0x8fa0d8c10f107e 0x6d62738afb0d2e 0xb0c1ae813d09d5)) (q (w 0x6c441b8827036a 0x6bc118822509ce 0x20fc0d9866917da 0x183c464410f821e) (w 0x4c004810f035f 0x211c3ad410f801e 0x24009800f021e 0xa3c0bc83988013))) (q (q (w 0x4e0bc8128801f 0x241e083bf0979 0x5ac61a80ed021f 0x10dc2818cb502fa) (w 0x12cc004842d0866 0x4a6674841881db 0x27dc2c382070839 0x35ac395875d043a)) (q (w 0x15ac2c785750b02 0x10dc1e186151862 0x10b421983bf077a 0xefc18a41b18012) (w 0x6d600481b38782 0x87430a856b11b1 0xab44f442078ee2 0xab442b42259796))))) (q (q (q (q (w 0x1cfc60682068463 0xeb411288c90a3e 0xef41e182310e8a 0x32d407683c1077e) (w 0x10dc21684330a06 0x251465042078012 0x3b400483c1077a 0x10b42198503196a)) (q (w 0x81c3bd8009086e 0x15d42b2875c840f 0x241df83c30ad6 0xb3464a88c90d72) (w 0xf0c06e860b05aa 0x188c00480ed0782 0xefc25e82070e8a 0x6d43b380090782))) (q (q (w 0x44e2ce811281db 0x10cc0768cef0525 0x3b6004842d086e 0x1d0c08c804d0251) (w 0x1de43bb80dd0d4e 0xefc1de81b1021e 0x200c0b284b71ad6 0x23240da87670a2a)) (q (w 0x10dc2818cb501da 0x3b6004842d0866 0x1b9418e8375075d 0x315433785a10e5e) (w 0x2b4c10e410f8342 0x10dc0878739184a 0x43e004842d0866 0x10cc076860f0ddd)))) (q (q (q (w 0x4660048437085a 0x874094c5a111b1 0x43c1818739184a 0x10dc1e181190fd6) (w 0x242168433077a 0x13a406d410f8c5a 0x6c600483c1181e 0x2e540dac4e90961)) (q (w 0x6c439786e5066e 0x10cc1e083bd021e 0xad40048437085a 0x43c64b8744821f) (w 0x43e00483c1077a 0x1cbc0df8a2d14f5 0x10b41e1862d0252 0xef41e084b10996))) (q (q (w 0x330c14941298012 0x10dc219842d0bd2 0x168407441b18012 0x5c06d81b1043a) (w 0x12c4094874509ea 0xad41e083bd0786 0x10cc0878cb503ee 0x6bc0048437085a)) (q (w 0x10dc6b580ed0dde 0x43e004842d0866 0x10dc07686110ddd 0x30dc004842d0866) (w 0x43c3958009077e 0x4a626b8bd2821f 0xab4305864d0c39 0xf04087877b05d2)))))) (q (q (q (q (q (w 0x4643f583c30012 0x242168433086e 0x31940048112821f 0x10b421980ed0dde) (w 0x322089c009086e 0x8c43a281710252 0x1cac02f83c317a6 0xf0406887670226)) (q (w 0x10cc65f8cb5021e 0x4a60048437085a 0x2620d7c2451605 0x27543a241b1935a) (w 0x12c464b80170996 0x241e083bd036a 0x1af2103c1290ef6 0x2a8452785f70aaa))) (q (q (w 0x1c4c3b0805f00de 0x36bc3b3869f0d8a 0x1bbc2c887250196 0x81c65a848501da) (w 0x2421b842d0866 0x4a43bd81bf021e 0xc945ca81130e56 0x10b421986e5066e)) (q (w 0x4a43bd8009086e 0x1be2e181130e56 0x87446c859518c9 0xef41e1862d00de) (w 0x10cc21680ed0dde 0x1d9a037c009086e 0x323467e873914d6 0xe1451b8a8904e2)))) (q (q (q (w 0x16543ae83e50a32 0x1d14106865d01d2 0x1cac1038cb500de 0xef41e181290226) (w 0x10b421980ed0dde 0x43c2018009086e 0x1bc08c88c880df 0x15840f685b081d3)) (q (w 0xa2c5bb40ed8ad2 0x33b4490805f0d46 0x43e2b5859711ba 0x44e023837f05c1) (w 0x1fac08cc6291859 0xab42a6854b08a6 0x4a60868531060e 0xda41fb81e90a99))) (q (q (w 0x24820f4c6430a62 0x1c5c20682078b22 0x33b41e2805f0d46 0x4a41f5854d11ba) (w 0x23b429881e910e6 0x24da094c8a507be 0x165c43988dd00be 0x22940b181290b32)) (q (w 0x4a61ef88ed01ca 0x7a620b8cb311b1 0x11340ec80230835 0x8e46c854904a2) (w 0xb8c58d804515f9 0x3343ad421d855a 0x3e43ad4225817a 0x2c037424581de))))) (q (q (q (q (w 0x125c51c8015179a 0x198c673852f09fa 0xb36033887a80df 0xb5631b895916b1) (w 0x2a0a181c33102de 0x2ed4101417f82fe 0xda602f869c862b 0x30e460743ad82ca)) (q (w 0xa40ee85a107a6 0xf065ac8a608053 0xf0e0be832b0f05 0x23a220dca0f144d) (w 0x11ec39644378532 0x170c6268c2089d7 0x170c3c5814e8a87 0x161e2d386188a97))) (q (q (w 0x2a822cec4e511b1 0x2a2d8c05f176a 0xb02313c4f309c2 0x172c31b464d866e) (w 0x10fc1e643398672 0xcc40b98398879b 0x1a5e1768794887f 0xff234ec1bf1089)) (q (w 0x1a3463043fd8a62 0x23f2391c7790d93 0x1c9628d8c9517de 0xb52396c2f317dd) (w 0x168464442d59496 0x24c1f4800a8e73 0x11ac2258a3e8127 0x135c4c94745898a)))) (q (q (q (w 0x1d9e308887e8ebb 0x1dea3cacac30cb5 0x33f240cc0fb01e2 0x312410648278cc6) (w 0x14d430888850362 0x334a0d8c88f0cba 0x19740d8888318b6 0x13c425841b1911e)) (q (w 0x354428683db147e 0x20de250888f0cba 0x220425e83df154d 0x216c3e08503059e) (w 0x353417a887706c2 0x1684445887d106e 0x186425088290b46 0x20de447865d0c3a))) (q (q (w 0xb3c305805b0979 0x187430c86230592 0x20dc250888f0cba 0x31ac2788cac80b7) (w 0x16c6a8850d147e 0x197431184a1106e 0x6c443f405b911e 0x24c25e405b80b6)) (q (w 0x41c2508c6b0a1e 0xda45a18a028363 0x143e00280da859f 0x1f043acc05f0eb1) (w 0x20de3b586a710b6 0x14ea421c3f9183d 0x1472422c5c30ada 0x28f44464847941e)))))))) (q (q (q (q (q (q (q (w 0x291c2458bbc90ab 0xbbc42a493782f6 0x23a41d84855911a 0x7046548698928b) (w 0x164414185fe8383 0x240c21b891e92b3 0x240e0998992886f 0x128405984c70c15)) (q (w 0x21f42c6888a8167 0xfbc3a28416898f 0x5b60b68524923f 0x323c48f860d1109) (w 0x22fc2b584c707a6 0xfe440c84bc898f 0x8ca40cc77b01b6 0x14433c48bf82e2))) (q (q (w 0x31ec669405180ae 0x223248fc85b05e6 0x188444249678c1a 0x16c44688290c1a) (w 0x35346a849998c5a 0x151a4d5c661134f 0x1ac20c49c198d6 0x1de03b8bf493ab)) (q (w 0x16c44689c10aad 0x183442a49c18c5a 0x25a60b2896893d3 0x27ce159810105b9) (w 0x12c24dec4a11379 0x151c1e784190e8a 0x21f41f889bd0076 0xfc25e49bd8942)))) (q (q (q (w 0x24b43b04a0f8942 0x148c242888a925b 0x21f45ae87e502be 0x183444283ef07f2) (w 0x12f4259896b1052 0x3f425085031102 0x185250fc7770e86 0x27fa50fca1f098e)) (q (w 0x220c640885b0b46 0x49c09285c30e1a 0x1d9409b86370672 0x1cf43a086af1276) (w 0x15dc24285210e8e 0xcc444289bd1116 0x32c05f8819077e 0x5ac21e80cf1326))) (q (q (w 0x20a443c896b0a8e 0x1d7407e84bd0966 0x16c41388810942 0x287c42a8877111a) (w 0xd0606a83408673 0x294a287c00d0a1d 0x1d7614c89b311d2 0x1f0428189691101)) (q (w 0x266444748198672 0x25a63f284cb09ae 0x27924b5c9bd0681 0x8cc084885b03da) (w 0x206430688850682 0x25ac42a83390f82 0x2066281888112d2 0x27043f284d7111d))))) (q (q (q (q (w 0x140c440887d12d6 0x2d9c082826e92d3 0x1d1c29d853f1486 0x1a8c35387490e2e) (w 0xb2137c5710d3e 0x32e442d829d05e6 0x365c08d879b00be 0xfc442826f1052)) (q (w 0x220c5df83df0086 0xf641348449183e 0xac2588341078a 0x10f4414888710f2) (w 0x1f04265854702fa 0x13344b484a10672 0x135c3f2881910ee 0x2f3a016c5031102))) (q (q (w 0x1194682839906ca 0x12dc445426f82fa 0x22040be89690a8f 0xb444688770a06) (w 0xb619c87c11032 0xb402d85471119 0x140c440817d12d2 0x206443b83390f82)) (q (w 0x17dc3c08760805b 0x17e22a3c5c30b06 0xd9a3c0c56d125a 0x33ea414c3d504d2) (w 0xb324b4c5310b32 0xdb409542cd8932 0x1852095c1811366 0x178c679436d8b26)))) (q (q (q (w 0x25ae1458c810402 0x1f2a418c83108b9 0x5dc65846e38dc6 0x279627f8ace9333) (w 0x27fe06f80e31a55 0x287e06f80e30cf1 0x28b61b283630cf9 0x20f60cc84e91079)) (q (w 0x2142520c3f30b79 0x2a6c1de40098012 0xefc0eb83bd8a9a 0x14c42b1856103e6) (w 0x1d522b0c009018a 0xef40eb875581d2 0x754256854c877b 0xb8432b837f0c16))) (q (q (w 0xef40f98565008e 0x2406282ad0a62 0x30cc1b643bd8ac2 0x16f2256c05f0b26) (w 0x2a145ac456187f2 0xb741b9810a8b7b 0xab417182d915aa 0xb9c6988d248c17)) (q (w 0x207a32bc2ad019a 0x1f6443988a5021e 0x43e2cc859511da 0x1f2c47684ad119d) (w 0x4a440f44ad90ca 0x3fc1df41298fb2 0x7541be82e1008e 0x24820ebc2ad03ae)))))) (q (q (q (q (q (w 0xef42ca88518c1e 0x182e062860a9487 0xdfa521ca4311d5 0xb0c16c4a4f8446) (w 0x15741568a4f14a7 0x294a527c3bd0012 0x294e1de855d055a 0x272e30a89cb0721)) (q (w 0x17c1c88c7d0819 0x272c3ec887311ba 0x1f8c0b789c88723 0xa2c43988750f7e) (w 0x94c2a783c50722 0xd84188823503aa 0x293c1a1834514a6 0x165c2b58531063a))) (q (q (w 0x195c1ef85990b2a 0x290c1de80090aba 0xe4630788728623 0x182c0db81d7021d) (w 0xef4004855d0cae 0x5bc29c811a821f 0x36406b8c730ffa 0x17c0878a4d0252)) (q (w 0x183c3ec887311ba 0x16542cb82ad0622 0x157432b860b0b32 0x43e52183bd0012) (w 0x170436d89ed0bf1 0x11f41e6854f0e06 0x7f421381b7003e 0x1b3438c8765155e)))) (q (q (q (w 0x18543bc87770eea 0x233c256828b078a 0x43c43287cb11da 0x15ac29885530a6a) (w 0xf7c2cc85950b2e 0xef4004855d0cae 0x250c452401f9486 0x195c2ca860b003e)) (q (w 0x7e1de80090aba 0x2400f83f91345 0x228c24f87b0803f 0x183c3e5410f90e2) (w 0x75e27886468253 0x236a188c60f1021 0xef6475887119c6 0x233a1e6c60f10c9))) (q (q (w 0x754655440d8c1e 0x3714161812e884f 0xab4315837f05b2 0x7cc56081f30012) (w 0x2406c80d7085a 0x109c21780c5003e 0x2da2097c53107b2 0x109e1b7833d03aa)) (q (w 0x4224fc1630fb9 0x7cc2b485eb0232 0x14c4156812f003e 0x46607c8b08803f) (w 0x7c097c0d90ea9 0x357c0eb401f818a 0xdfc4b484ad8cee 0x7cc00f853105c2))))) (q (q (q (q (w 0x152229cc5d50c46 0x182e2ec855d87b6 0x73c130c2610469 0x18e62cc86391082) (w 0xbd42ca865115a9 0x2372328c04703e6 0x81e5fe8873040e 0x16646d481cf116d)) (q (w 0x1d5430580108db7 0x2442082610a62 0x9863aa804703e6 0x29422d845519b5) (w 0x19c222dc52d0a52 0x9d4154845b0cee 0xb8432d82b1046a 0x14c40ec837f1b36))) (q (q (w 0x10c01f8011003e 0xe9c00486db0ca2 0x15643aa81f3008e 0x14c4256427584c2) (w 0x176400486db003e 0x7cc6cd801104ea 0x20c222dc755008e 0x19c4294852707b2)) (q (w 0x14c46cd865b08b6 0x194400486db003e 0x15640f98047074e 0x4413a85d904c2) (w 0xcac4c142618eaa 0x2494452828b08b7 0x12b644688731242 0x116c293c60f11dd)))) (q (q (q (w 0x32c3fd45298516 0xcac21a815d0a5b 0x14a62948923103a 0x116a051c11f0145) (w 0x14a443888750f32 0x12b405185571286 0x153c0d781b7004e 0x7c29885391a4a)) (q (w 0x81c021803f07f2 0xfcc32880090db6 0x1d540f98047074e 0x29c0d340a38bb2) (w 0x12c406584e50896 0x153c0d78121004e 0xf6405186090592 0x17641308361070a))) (q (q (w 0x14c436d83a704ea 0x440f98009003e 0x1d540218047007e 0x12c4279850e804f) (w 0x176460240a38c12 0x34941ba837f060e 0x7c1ed80a305c2 0x11c00881f30012)) (q (w 0x18e2013c0270eaa 0x24023802707b6 0x30ea013c75503e6 0x143a08fc1f307ee) (w 0x6be25184b109c2 0xf6c2ae8c6307f9 0x10ca130c5950a62 0x243213ac0bf019e))))))) (q (q (q (q (w 0x3146a042c98562 0x10ce144843e87ef 0x147c29184cd0695 0x22f4563434b8882) (w 0x1faa22dcb4b0202 0x359a256c4dd09ca 0x198453a45298afa 0x15662738cfe8a73)) (q (w 0xd02122c0fd0489 0x3441fb434181ae 0x15f63348c7487ef 0x109a069c5a501a5) (w 0x137c312442786e2 0x177e32e85de8c4b 0x2cea31cc0f90d2d 0xf8427540d381a6))) (q (q (w 0x19460cb875c89d7 0x822144c2891af1 0x87c13e420982ca 0x162c190421f850a) (w 0xa165c5833e84fb 0x17200ec5f30039 0x9ac04e405d83ee 0x242204ec0ad014a)) (q (w 0x244a052c9130ade 0x101a190c9230aea 0xdfc66e433f8b6a 0x15be004837e880f) (w 0x17ce46f858d1245 0x2c32338c00b0ea9 0xb8c6b446978446 0x3c407d876c8db7)))) (q (q (q (w 0x14c42cb897a8e07 0xb3604682cc8ebb 0x2b420b9c17318a5 0x19a42778ce709fa) (w 0x14ac472860f1222 0x183c488866918ee 0x4f44c8452b91ca 0x13bc334852b0a5e)) (q (w 0x14ae472860f1222 0x14045688c770ef9 0x14ac27d84ef19ee 0x424170452b8cbe) (w 0xd1e1a38c408efb 0xd60be80351681 0x23bc43a8c7b15ad 0x1e6643a82f30a06))) (q (q (w 0x335a392c2f50e49 0x279245bc8a712a6 0x14bc67388210936 0x5640b187b509d2) (w 0x213433982890ffe 0x17c5e5888f037e 0x24242c587250fb6 0x146c45b88df0f32)) (w 0x22dc3cc828b0cc6 0x2c5c9230a36 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8412530502476195242009),(3,16980385985),(4,163),(5,119860593524869),(7,11806425149670160539665),(8,119860593524871),(9,1261043632543309841),(10,119860593524883),(11,702641815212294172),(14,6653432572926306143524798847303729),(15,15504023733),(17,41875387953297746902003608734978605221),(18,8154397717272777048200),(19,69823915673428575634210948),(20,9187469451138377777317),(21,14765670533),(22,118209580343348),(25,262474118335261281219997130761),(26,279803768724151304956923813910),(32,6494006103054195196039),(40,14647043593583743614985),(45,136901278269492),(46,61151141169391593008353158916802420753),(55,1121520017038975136),(59,7785431311701242953865),(67,9887819639268466335748),(68,5030552625516973389041000359534712),(72,1139516820946174112),(73,8043748802220925706402),(76,1139537711398584407),(78,515045321926098099812703469702),(81,7564047874715941011591),(82,9298194966416557285481),(85,127558718603397),(87,1932092070978363411),(89,124259512541331),(90,122105418783588687511167017),(91,99136086636478846428848196),(96,815235104430587928),(100,34155733486834873878650888),(105,76473118411317472434397337),(112,1139547059999326328),(115,10330568516987066195975),(116,80273342496881),(118,74962182506742967994745030),(121,828749752879423600),(123,85838345315539250143535116),(130,1585320400450560032),(135,96721149875578548196442137),(137,7342605876639214878855),(140,1040432680938971271),(143,127008761307271),(148,117657945710616),(149,477898356109135971996419629198),(151,12147900550),(152,102265185853586),(156,12349366422),(160,4612172464368527114300),(163,126458199482454),(164,20671078453),(165,11806208967541325561887),(166,140754468700333),(167,14020088505352482988085),(169,1035941177416278159),(170,968378385838686361),(182,3579082725447983898646),(185,11806208975237504278545),(191,11806353092076122742801),(198,1139537714418565277),(210,14905446628856040898589),(212,548888),(213,136901949825159),(214,1387234041636192297),(215,986396082614501511),(216,1139528916714930335),(217,7932829618957179732100),(218,123709152592029),(224,32644834507252272698957829),(225,1387164214929825837),(227,10773132750418941878276),(228,93098061459261193252569092),(235,1139548160517578940),(236,810742502202318980),(237,9335174022960722018466),(238,1026919682362613892),(239,1026919682631049348),(242,34156213156237183216386080),(244,76170886956420412210725060),(250,1035923583082487942),(252,89464347790445215033270289),(254,89464347903039054343864345),(255,70126220951347221061238981),(258,1121523314164293729),(259,136352864993385),(260,436896997979709465),(261,107599010140683813456879657),(262,1139536063473451095),(264,98967590600869),(270,12953493639),(271,152464114477142015958780081212701322723377),(272,3910993502291873857566),(274,963869836328353878),(275,1044962122311327951),(276,202317321011280),(277,16711950529),(279,1585335794820947993),(280,139103389237429),(281,544975689837969433),(282,102266259734690),(284,11807303351597028188192),(285,1711436584655921197),(287,1153060607593316540),(288,4464580475937112850464),(289,130870204740245898366582796),(290,84122774044758),(292,1044962122310688903),(302,940931148534558564588571697184),(304,5050891988826462662457761843183748),(307,9445863475360981967008),(308,968382232652865668),(311,3568289390562598732611920067987327424508715033),(313,131403989008559),(314,113810326364294),(318,1052283189273656539128162230280),(322,980563370873363775201135149088),(324,3837215523849770311697),(329,981897982156210240),(337,1139532215585407016),(339,279805884528767029303581024264),(340,105564995911824),(341,139104932700348),(343,1747438441694011396),(347,19647332235247981995261984),(356,105015374389413),(358,61964864567030738534408327),(359,35727261950257228509371432712771149832),(360,1121527164602867913),(361,1153049613215096999),(362,3651220003732659028513435479777312),(385,309519165960660268822827343897),(388,1000352269977598010409617891360),(390,9445872501804106473676),(392,117658348363806),(393,77379849678512244976271520),(394,257506036793989633953746829320),(395,124258908332187),(396,1711436585461260333),(397,169333179719709),(400,1135033558257049705),(406,563012082606768181),(409,1387137825308483613),(412,118209580834868),(413,1117010915222388856),(414,869298644079460514),(415,1711473423597674603),(416,10537189428),(417,851279847053607069),(418,1139514621721690274),(419,9335178530957926088861),(421,58488567378209362339718681320772436000),(425,139104060407996),(426,4612194975767178092576),(428,13135216812939207835715),(431,563012082606809141),(435,127008023060630),(436,29319402933491865948987414),(438,206716306792489),(439,106115691282594),(443,869299742987010207),(444,8449622215535994978509),(446,105014904504479),(447,12819202210),(448,112163072237632),(455,1932097572630560800),(456,136350716846120),(461,309519165813126863475016474677),(463,1040449725517078681),(464,1387177408263987241),(465,1116979028244332664),(466,111225344855152482161532945),(467,106114013405334),(468,3579082717203525926944),(469,58337681405931764137042065),(470,29319402933491865881878550),(474,9187519003378930417736),(475,876630),(476,136904567234713),(477,262474119257666047147497807878),(478,693311106910616632402588721177),(479,896305396087570564),(480,792359307813590646659219791904),(481,37782510824070576615923720),(483,13134644787616005333065),(485,1459208065542299652),(486,117659019452456),(493,125908712800453),(494,1026932878649892996),(499,12027736546106405347334),(506,34155880939179279103819805),(507,12147802136),(509,126035128889807458126962729),(510,1121523316177797284),(511,1035941177416278150),(512,1035945575865442438),(515,842274296932122786),(518,117661166936136),(520,99135754491495030840434713),(525,37783101264017566357487648),(529,136349710483484),(531,1031430430359199906),(532,15053020595190753755202),(534,923326993851793540),(536,89464348029149190027550728),(537,11806479192864413949969),(538,4464580475937247166496),(539,77378373727300121684844689),(540,1585388571379499040),(541,500914421643819640010504582637496452988972),(543,11806479192864883712017),(544,193520556679200),(545,138551283908638),(546,1135006621698670716),(547,14429323294),(551,554659404659050867546205044872),(552,1153060606586691772),(556,141299593560214),(557,64987363763665778966339731),(560,13577312604388730724423),(561,13577312604388730724400),(562,11806479192865621934111),(566,963857191877664902),(568,70126220951341722898841734),(583,1603340298196131876),(591,5829873724570430832665),(595,111225787599526599590420497),(598,1117016417478754424),(603,544997683828957216),(604,309519165813126856878282293316),(605,13423403159),(608,6641539488606366998553),(609,227055325896730),(611,968372884052189236),(612,292768064666509360),(620,262472305979671133941301526556),(629,3579060206902842753046),(647,98966516727943),(659,138552827412601),(660,126455112474729),(661,1139537164662710374),(662,10268573724),(665,15436906723),(668,16980238529),(670,136904701567177),(672,99516943638678),(673,37783101291044111051563044),(674,4807386692408058821700975837905028),(675,37783101322569309785497660),(677,130568600713360667660787765),(683,117659824758836),(684,139103053660256),(686,8707908163813708087502),(687,69520835587228885514125462),(688,1044962122311327879),(695,1564844),(697,136904701681889),(701,1711436585125814331),(702,1139547610292166844),(707,140754200109225),(709,9298280534816255967356),(718,76170886956420413821526212),(727,1010265461698437987234662842397),(728,250085952787394322802864758806),(729,3568263527607189246879915393821370851401130001),(732,32040297616812779986280454),(733,106114818711702),(734,279794096136858633875023380488),(735,1585329197751697481),(742,1067478469435760772),(743,869295895099048086),(744,1950098773577564185),(745,307042076661112988414421516332),(750,138554371768524),(751,1139547607271907490),(752,138554371571884),(756,34155881083301065054822429),(760,131407076245678),(761,1135017065582633065),(762,36573843402994766265679903),(773,70126147164367627486863533),(784,1139537714083274914),(786,1153060608466002139),(787,121509860581509),(792,1711436585126076507),(793,5050891988822588355237347967967257),(796,968380033495408775),(797,125357748199465),(798,1711436584387575837),(799,99136086532888357612363801),(801,127008962584740),(804,12101960436988187844616),(806,1387177408263913501),(808,544751954487240799467821211788),(811,896315842790441113),(821,1121502422034014358),(822,1035946125218226310),(824,981897982155833478),(826,3481897),(827,1139536614974398628),(828,1787965337157812228),(829,228700566265864),(830,1751958533056086060),(831,1823994134176776196),(832,3318039),(833,2150158270771006118226982751887364),(834,137454121795771),(835,16712007833),(836,37783101241484723941089312),(837,3514653),(838,3547445),(839,391851652635893782),(840,3318025),(842,3481873),(843,1135012671898640540),(844,89464348029139843910148101),(845,905331839077220404),(846,468429891147571241),(848,3449113),(850,3514649),(851,3547417),(852,77682670870709529645228064),(853,3416349),(854,10268573748),(855,3547421),(856,123159665287326),(857,7416419872882147139734),(858,3252517),(859,247607956756593339174915981316),(860,544992731664162838),(861,69822882358438749249249304),(862,49183728018801824099406388264465137670),(863,544992731664162824),(864,89464347812963213304201221),(865,1010265462141191375150966652960),(867,3449129),(868,238052656554037),(869,16779067539),(870,3547433),(871,864795044384989340),(872,307041169708493860410606764060),(873,1783483730447679532),(874,70126147137333933349601433),(875,1819512527466643500),(876,1842030525603495980),(877,7121258461852519940258),(879,141304223629376),(881,136353804386328),(882,4612194980714644938793),(885,1153048511153373359),(886,139104060186812),(887,981902380337037398),(888,10330856764956007989273),(889,15089828501747556081668),(895,3547457),(896,1040442025512673415),(897,8265109703064537825376),(898,31435650338658765123092488),(899,3252549),(900,3318085),(902,279808000370424893023302664236),(903,14942322109752514502662),(906,13614165544744260255752),(907,3481929),(908,3514697),(910,3318097),(911,14610298737421724516418),(912,3318109),(913,207266330976309),(914,136904298406012),(915,4612194980714175078429),(916,2398355985746635202568),(917,756685010740740136),(918,16711950505),(919,1026900988382969956),(921,16711999657),(922,1153045213423935648),(924,1121522215256924358),(929,3514721),(930,121510062096436),(932,3416421),(933,9482594843267664363655),(934,3481957),(935,77380587377136758519431341),(937,106115624247446),(938,9798992004),(939,22065294554938933353095193),(940,10330613570577740668953),(941,963850593599782998),(942,1040457422434017446),(943,202862043013128),(946,3481969),(947,117659824611380),(950,1008886589873487968),(952,3449209),(953,196264973246472),(957,810728206269186100),(958,968378385436033159),(960,34156213174254881670201392),(961,2213847999418753818632),(966,34155733401262084791279648),(968,711654512695975969),(970,633900865099139612619203412112),(971,169331569106985),(972,1135044010395533352),(975,1711436585125765173),(976,1387164214594281513),(982,1657383493724545097),(983,96718677692073663508422681),(989,139103523578066),(990,1335320),(994,563003284097843229),(995,1134992872366907445),(1001,111225344864155832655675433),(1002,14610330271413866733609),(1007,563007134804615245),(1008,1878056573977665577),(1012,16980582553),(1013,1117012568181407864),(1020,801735302813237312),(1024,126455112196136),(1025,711649014467035166),(1029,262474118335261271873208705030),(1030,25568968757),(1036,968380034837094452),(1037,1387177408666705956),(1041,74960817064825511073480744),(1043,16711950489),(1044,1040449724913066146),(1045,169331569106949),(1046,229254952820741),(1047,1878060425221546020),(1048,4787215711312213236697871265726632),(1049,1116976830361927800),(1050,123155571064928),(1051,913654156853283910429398540340),(1052,8154384229017440518280),(1054,1153045213155139729),(1056,127558852845743),(1057,15503908999),(1058,13134644792563942072388),(1059,563003285909930044),(1060,309519165702428384634585186336),(1061,309519165702428374188352077853),(1062,30527775260712291088408584),(1063,136354877866071),(1064,16643915863),(1065,16644882519),(1066,106114952658996),(1067,139103389237426),(1072,15101165703),(1079,14610298723676822274079),(1085,62870046294216368882516103),(1092,12752191651),(1097,126457259679816),(1104,15385071003414905135145),(1109,828760199515095190),(1111,77378373727307818400473245),(1113,92369245487144),(1115,1135044003617308736),(1117,8486403092793753395252),(1119,4464548955136492544025),(1120,125357748330601),(1122,1135032458745421929),(1124,1116972980930379896),(1126,126459139006569),(1132,9298203974172413624516),(1140,869298643609600157),(1147,517249969098023311461261407400700556984364),(1153,10537345076),(1163,1139516821281816738),(1165,9445872480361213501602),(1167,1121495269100650536),(1171,111225787599531549271654441),(1172,626473226892776309469433274421),(1173,2892057),(1174,1661887643107762244),(1175,114856402490096809503858748),(1176,11843318662559812943920),(1177,1013430876397641888),(1178,3023205),(1179,4169401032363879874577),(1180,3383639),(1181,3416445),(1182,37783101264009320020279328),(1183,194072191795292),(1184,563009333559525408),(1186,633883637795466583818462560413),(1187,140754468831452),(1188,37783101313563760603562032),(1189,1540278906014392345),(1190,833250051756654632),(1191,139104932954332),(1192,118211594215559),(1193,1157562001754161216),(1194,139102986444988),(1195,9150310206077084893214),(1196,111225344855139287552073769),(1197,136354542321694),(1198,141303955292224),(1199,139102986444981),(1200,1076480171736342663),(1201,1139534415548293293),(1202,16980582632),(1203,136351522283572),(1205,500944830229261687292675226320011211907080),(1206,141295566651456),(1207,101166211129494),(1208,101167016435862),(1209,8596867351469420511256),(1210,8707894651363880632489),(1211,101709120864280),(1212,309519165702428384634584989728),(1214,29319845686888028388589600),(1215,633901773121827541579378098328),(1216,29319402897474615681351712),(1218,1873550777474744352),(1219,564561111288952120633165348889),(1220,1040449725517078678),(1221,16712007861),(1222,139102315454665),(1223,1117018059967373385),(1225,10268082204),(1226,869296994543542434),(1227,1139548159443697773),(1228,68725986828317),(1229,92369244815400),(1230,136902688047273),(1231,262470492037476332793191841836),(1232,828760199313670279),(1233,109413554995334),(1234,7933005284632488460420),(1235,9445872502352989659298),(1236,104465953898643),(1237,1139536613699231906),(1238,136904701190297),(1239,864777999537676313),(1240,11806479192864883712025),(1241,869296994543485073),(1242,1044947826982305928),(1243,77378373727300121617735825),(1244,3416373),(1245,18858082357),(1246,968372884991442996),(1247,1026904286045216792),(1248,139101711269940),(1249,2398346974700163596320),(1250,139104932921528),(1251,15089914069593136472110),(1254,968375085223190663),(1255,16980385980),(1256,8264974595073636040744),(1257,3449161),(1258,7674750867053080682631),(1259,68725986730013),(1260,66525352976425),(1261,169882935853116),(1262,563000534983155748),(1263,136901144338585),(1264,34155880939183128199897120),(1265,21542436917),(1267,136901613223960),(1268,106114952519732),(1269,2892105),(1271,126454306889756),(1272,2629929),(1273,118209849376915),(1274,2398346971950310694934),(1275,1044961022799585444),(1276,711652310518341665),(1277,563003283292323869),(1278,3579082721600297238553),(1279,2150098845719631791801134525636612),(1280,257520848017045989606123896840),(1281,31435650338658765257310216),(1282,77380587633858430155210914),(1283,96721112788409775122980889),(1284,279807093712985176152765308945),(1285,11806425149670295044141),(1286,28723085365),(1287,118207567437959),(1288,4612122918174146920480),(1289,126458199769116),(1290,9335097462319832735945),(1291,104464745939091),(1292,13134545706772720951337),(1293,89464348029142593159110694),(1294,9445872512797410558072),(1295,14647012049144898576388),(1296,1715924790516776992),(1297,1589806406750928928),(1298,1153060608801079458),(1299,12987016787981905764384),(1300,563003285909766176),(1301,563003283292282909),(1302,14352044306644888551455),(1303,138000387637410),(1304,176480005750844),(1305,4612172442924828983328),(1306,3579060201952221798408),(1307,1139547610358988974),(1308,1013429776953188487),(1309,9187334327205899813014),(1310,16711688376),(1311,981897982156111924),(1312,1044962122311213191),(1314,1026930674592751688),(1315,10330613552982870114321),(1316,153941761589273),(1317,810733703222796349),(1318,103366442524836),(1320,99136086609449551411879961),(1322,16711688345),(1323,99136086640987943144570948),(1324,34155954870289455863037974),(1325,34156213174255431157678112),(1326,279807093712985204193264795680),(1327,279803768724151307705702940680),(1328,141303955292272),(1329,139104932913381),(1330,855785095411523719),(1331,89464680070542517336350758),(1332,257515709381291294091886379016),(1333,34155733401264833905893401),(1334,900799097895395409),(1336,1265547233580154912),(1337,136901949825174),(1339,864776896871931929),(1340,70427862038360933298143385),(1341,1711436585461653596),(1342,815237304728928284),(1343,176480005619772),(1344,96718234826099057001496593),(1347,34154847844943360432537625),(1348,140754468847806),(1349,1121513967375269952),(1350,18858024996),(1351,14765744324),(1352,27984887861),(1353,23689920565),(1354,436893148347015200),(1355,7084252354570109820981),(1356,16980582593),(1357,1044961022799282309),(1358,10330505466592283009046),(1360,89464237222577360865640456),(1361,270245116848054294),(1362,111225344855152482161532969),(1365,4464621025926817783833),(1366,13614165527149926465544),(1367,89464679944432381115809817),(1368,32040297639337375192899590),(1369,37783101282017120587423776),(1370,99136086640974748803276808),(1371,2150128559605231334346751075393563),(1372,136904298733752),(1373,1044962122512515238),(1374,1121523316177813670),(1375,963857191877664901),(1376,69823804902881143901438114),(1378,136901815607429),(1379,14430027923),(1380,14430027926),(1381,118211594494087),(1382,936861435925414024),(1384,1035947774888738918),(1385,136904567234744),(1387,138553901154391),(1388,136904701452472),(1389,633894216007104664372227833872),(1390,69521167673649961417113753),(1391,8301904129063793213597),(1392,15680241429891399876656),(1395,9445746390018416705693),(1397,1071983720074371111),(1398,77380476876838841680855218),(1399,70428452356703584194543766),(1400,981897982156013608),(1401,139101174235289),(1402,828750302635278469),(1403,136904701681848),(1404,1040435979876712623),(1406,106115221569702),(1407,563003283292291101),(1408,77380587633862830483800224),(1411,125352446599209),(1413,153941761531912),(1415,99517077700648),(1416,1040449724912705683),(1417,79169199677481),(1418,1445724207446794300),(1419,77380587633867778487451858),(1421,12953493654),(1424,9334921797191528104096),(1425,136354475016279),(1426,136354475982944),(1427,2535581005434108737882547498123296),(1428,65894242622850078675615876),(1429,4464580475937247068192),(1430,9298059818841827450941),(1432,109959283810345),(1433,12148007065),(1434,16711753897),(1435,1878069771674361916),(1436,1661896989560578108),(1438,123159664599136),(1439,6198808639032118452264),(1440,106389641527147772022104089),(1441,118211593429015),(1442,4169401049957139742745),(1443,846777897163571333),(1444,99136086640987943144554504),(1445,968375086901174407),(1447,436893146467737608),(1449,123314603042287727034376258),(1450,1139540462862303411),(1451,2398355985746635202582),(1452,11806425149670160670752),(1453,1657386792460812336),(1455,3023129),(1456,9150454357554480742416),(1457,139104932921569),(1458,1117018059497611305),(1461,1261061224729354257),(1462,1117010918913966200),(1463,101166211129497),(1464,1135025313731870844),(1465,109957673000977),(1469,53198639737299335484866695),(1471,1031438677367398553),(1472,125906699329705),(1474,118210922348574),(1475,7674777890300112208007),(1476,1044961021792952484),(1478,869298094524989600),(1479,235851754373152),(1480,911158024905821670478988050469),(1481,31133418915280303409061913),(1483,138553901154425),(1485,12987016787981905797152),(1486,118209849475231),(1488,30527775292244086824968224),(1489,968379483134885918),(1490,1261048030589878297),(1491,7932996253789706584092),(1492,869283249304879120),(1493,126456723087424),(1495,139104932954300),(1496,118210385412126),(1499,257506036793998641153001570312),(1501,1261030437799796741),(1503,1040449725516660871),(1504,138552894521374),(1505,1459210814321369092),(1506,8560302670631463428232),(1509,17181909173),(1510,119860593524848),(1512,8560226109437932347527),(1514,117661167575174),(1515,136904768495797),(1516,279807093676109723846278717476),(1517,270245116848054280),(1519,116011228922022),(1520,11806208974138261053457),(1521,869298644079419554),(1522,1121527164670107874),(1523,1711436585125814325),(1524,23690420328),(1525,1585320400047513617),(1526,139104932864184),(1527,16711950520),(1528,125355600846953),(1529,1139537712271302818),(1531,8486470663288422318214),(1532,279807698175895011507852148768),(1533,37782916796576829731733536),(1534,109962438058089),(1535,9187550532977523703905),(1536,1585320400517603359),(1537,1062977070912282788),(1538,1121526065091354820),(1539,1121523316177813639),(1540,936859236700397701),(1541,1540287703248609302),(1543,125908847050953),(1544,16980123805),(1545,7010591508208876027944),(1546,9150485859658302169097),(1547,1153058409308528824),(1548,71637415024765417651994760),(1549,111225344837137533896097839),(1550,14765711556),(1551,14430027911),(1552,13134590746619634556964),(1554,4612194980714980483113),(1555,3578961117264337903638),(1556,84121028665405),(1557,10330568530181138620424),(1559,1044962122311262409),(1560,206716307120201),(1564,70126147096801536703266948),(1565,1040455772629680294),(1567,126457259958377),(1569,756691058054692904),(1570,16711983273),(1571,118211594543254),(1572,140754200355017),(1573,34155991781773307946410001),(1574,196266852524068),(1575,563000535318700068),(1576,1585320401322909727),(1579,16712007905),(1581,140754200355045),(1582,130307430326444),(1583,33551602663459632861003820),(1584,169333179818037),(1588,169329153187869),(1589,139102650998985),(1591,8560329692229227577479),(1592,633901772974145470159763210264),(1593,1116980128896811128),(1598,2695489),(1599,139104932405401),(1600,111225344864159681416273961),(1601,15435751491),(1602,8412679160296561352741),(1603,1585320400047562769),(1605,7637857378905661579399),(1606,9335174003718261850271),(1607,125908847091913),(1608,14430101654),(1610,16980582584),(1611,139103322128580),(1613,7416419867933875028103),(1614,1950094376806252576),(1615,15975389310328519335968),(1616,4612122918173140230176),(1617,139104060448988),(1618,16980476129),(1624,563003284097597469),(1626,1008926177124515936),(1629,30528955852333008499712022),(1630,1261043631738003478),(1631,16711950517),(1632,279805884528888644087987830792),(1634,11806208975238309601309),(1635,127005942497455),(1636,76471679218438219076198424),(1637,945868635180155013),(1638,17181909161),(1639,1261023840260202504),(1641,126455917502516),(1642,9445872513898734149794),(1643,17181909185),(1644,1585320401322631193),(1647,16712007849),(1648,139104932864153),(1650,1035941177416278183),(1651,1153045214430617760),(1653,16980492481),(1655,2040001),(1656,105016045478050),(1658,139104932823228),(1660,139103322169477),(1662,17181909145),(1664,1153060608264356014),(1665,828750302635253896),(1666,11806353092076257017881),(1669,238045945315336),(1670,1126036812013772990),(1674,136904567095465),(1675,1157562008867749952),(1677,136353133355128),(1678,6789203521437276774423),(1679,136901546606688),(1680,981896882443313287),(1682,7342632901535245418628),(1683,12987016787981905428497),(1684,12987016787981905371153),(1686,4169292959169311350801),(1687,810733705035440260),(1689,1153058409173942441),(1691,11806425149670294814737),(1692,11806425167262682431505),(1693,62569327548896197049720968),(1694,508960088569397265),(1695,11806425149670160703520),(1699,9335183030162929844424),(1700,1153058409308299448),(1702,1139536612759691426),(1704,140754468593854),(1706,128452537793668148296753200),(1707,9445872501804441936072),(1708,126457259827241),(1709,77380587377133458239512721),(1710,140754200338633),(1711,851279296895164548),(1713,1035937878343753792),(1714,8264843959344669401113),(1719,140754199379992),(1720,8486204919017993150497),(1721,7084410015749225414812),(1722,515041091128496350622567727240),(1723,1121484278817038472),(1725,9445872513899338244253),(1726,126456722808896),(1727,10330361346455935041543),(1728,3579028678406379479065),(1729,5756068777312087449624),(1730,9445872513899271258321),(1731,4464621008333759127584),(1732,8560221605838170685575),(1733,3579028674007997480977),(1735,279804976653788186213557182489),(1736,60452489631737908973338656),(1737,1139547610426384585),(1738,123615875086324775648419849),(1741,138001461330070),(1742,11806208965891655467037),(1743,702645111263600673),(1744,136904701681871),(1745,123616834497173789994262572),(1746,15089945617330784911409),(1747,1035913684323213340),(1749,169329153237045),(1751,229254952820777),(1752,65894242622850079749456006),(1753,1139516819200262172),(1754,1031448572972048548),(1756,3209972179399069605907),(1757,9334863232799689334808),(1759,1044949476249731207),(1761,176478394687529),(1762,1040435979473903751),(1763,89464680084040120937947153),(1765,126458870366295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162c3318c5b15ad 0x162c28188ee8b17 0x171451682ae8b17 0x6fc50c8c210b8e) (w 0x244c3e38163056e 0x142c624883d1042 0x371c34c87b50cc6 0xaf437386750e9a)) (q (w 0x16140df88b70516 0x1f6c3cc851b123a 0x248c2c584030e4a 0xade2d08c56855f) (w 0xabe15789090b16 0xabe1578cbf00b5 0x137625184dd181d 0x91c3ca82670549))) (q (q (w 0x91e1ba83b3075e 0xc041c4895d1a65 0x190c1e9802284cf 0x30642a442a58a62) (w 0xf7c61d43d187a2 0x171607d8c9a8b17 0x1d3a2e3c2ad05b9 0x7c472435186a2)) (q (w 0x292c14583a88ce7 0x27f44de83411116 0x4546ca811a8e4b 0x1e565f488548e9f) (w 0x130628a84c10a3d 0x1e5419c87c11032 0x10fa3cac855098e 0x1e54440443f851e)))) (q (q (q (w 0x16c4468557000e 0xce43e04799911e 0x18543ba827d00be 0x155c4e0887d0b0a) (w 0x206602d888d111e 0x206444084a10f75 0x155c29a879910ee 0x1e66447805b111a)) (q (w 0x140c440893f0981 0x155c19c802d0f82 0x249a40cc7990b86 0x12c42f183c5125a) (w 0x29040f986050ace 0x166c061877b07e6 0x132c2e1858501aa 0x223e3cc84d70fca))) (q (q (w 0x12142ff8993106d 0x7dc26b888f10fa 0xa2c3cc85c30b0a 0x22de2858806911f) (w 0x209c3e086a71856 0x16f607285bc917b 0x5640cc88071496 0x11e43cd852f0a16)) (q (w 0x22f43b58aa5094e 0x1f04624887d00be 0x223c44088270cc6 0x1614265802d10fe) (w 0x22343cc88850b86 0x1e2c53d488f9032 0x140c02f887f117a 0x1f043318c4910fa))))) (q (q (q (q (w 0x22f63cc888d104e 0xb563f2817705a9 0xd04486c3f317a1 0x122c43e879b0b36) (w 0x25244468479090a 0x223c45e888105aa 0xa2c3cc85c30b0a 0x2202447c8851032)) (q (w 0x155c3ca88bd8a06 0x1e56447887710aa 0x135c16a488f93d2 0x22042e180cb0fca) (w 0x21dc40c888d104e 0x1d9a16ac799111e 0x1e6453d8795005a 0x1b5c3848bc29033))) (q (q (w 0x1a64552892704ca 0x1bfc36687651a0a 0xcbc40c878b0f0e 0x221c0be8ab30646) (w 0xb543e085c30b0a 0x22da191c28b0f32 0x4443e0469982c6 0x220428187668e13)) (q (w 0x215443b83230ecf 0x2d4a191c7950c26 0x123240cc5c30c62 0x287c38480590fbe) (w 0x220434c83970442 0x1b64369871d1032 0x70443c88870dae 0xb543e085850b86)))) (q (q (q (w 0x215443b828b0f32 0x5646ba41c18c26 0x2d64041879b009a 0xcbc1218be10862) (w 0x15ec0e082370376 0x1d843c38aa508f2 0x179c37f86a70d9a 0x1d443a4874d0bca)) (q (w 0x1614191853b0f02 0x7dc3e087950b86 0x21dc145879905aa 0x1e544b3861310aa) (w 0x7dc41b8aa48107 0x140c43f41bb890a 0x20c0dd87668383 0x1e5416a888f10ee))) (q (q (w 0x20e2c287990b86 0x6ee44585a11106 0xff2037c4e900dd 0x7840db8abd0c92) (w 0x274c363820103fa 0x1224534424380be 0x15cc669432381ca 0x1cb442d80831106)) (q (w 0x614573448d9116 0x70624681c08ae7 0x5dc3e080c70fc9 0x184c42a887702fa) (w 0xa12246c1c11102 0x9fc37f893b0d6a 0x1d1c39e832f038e 0x170c424897914ba)))))) (q (q (q (q (q (w 0x15ac4458485144e 0x220c59a887d0c3e 0x70444082f3188a 0x184c42a887700b6) (w 0x123400c81f7005a 0x2b1c237845a8033 0x1d2a0e3cb4b0ef6 0xacc66687550212)) (q (w 0x6417981c70c12 0x1c943e04019966a 0x1454403816b0672 0x21dc02d81c11102) (w 0x216c016861310aa 0x297c44540198032 0x184c42a887702fa 0x71e02f81c11102))) (q (q (w 0x101429285d10e8d 0x21dc0e0888102fa 0x71e0e3861310aa 0x7044408a6b1115) (w 0xa16309885510ee 0x22ec202896b1115 0x100c2b5828507be 0x1d9433a84b10c0a)) (q (w 0x71c265811b0d46 0x6443f805f078a 0x21dc0e0888102fa 0x222a142c61310aa) (w 0xa1461c88830106 0x135c25887e501aa 0x7dc1e281c70996 0x71e0e0888100b6)))) (q (q (q (w 0x11a424c8a8f147d 0x108420e879b0e8a 0xa160dd804d00b2 0xa625880291711) (w 0x1f9435286fd1361 0x108401f83410236 0x220c01487450e72 0x7dc0be80830516)) (q (w 0x16c309885510ee 0xa140dd81c11102 0x71c43e888b0377 0x6443f891f078a) (w 0x22ec2b584b8838f 0x31143998cdf1106 0x71c00c887f00b6 0x70444084850806))) (q (q (w 0x1c6c3178c9c850b 0xa2c2c88411154a 0x16c142885b106e 0x215443b817d021a) (w 0x220424281c70c26 0x1ccc42d405b8382 0x274c05b88850c7e 0x5f402d8a270e7e)) (q (w 0x21fc309885510ee 0x220424281c70032 0x6ea02dc88b0382 0x21f444580830d36) (w 0x2cd443e408380b6 0x16e041885b00b6 0x20e0bb83311095 0x2de42d89ad19a5))))) (q (q (q (q (w 0x5dc19884d712f9 0x70602d89e68377 0x1f0444582d5016d 0x220c00c887f00b6) (w 0x16c57b8cd280b7 0x6600c887f0382 0x16e11a8a2f0d09 0x130205bc45711b1)) (q (w 0x131c30a87770e86 0x223419c87c1005a 0x22342ab88bd0032 0x10dc12340198032) (w 0x2562016c66715be 0x165c15241c18b96 0x54e2398152838f 0x91e476860d0ce5))) (q (q (w 0x62142c33d0031 0x141c37742a5869a 0x12420e42d589fa 0xd0606284448673) (w 0xd3606181030e5d 0x10160be8a231681 0x29c2208c51316d9 0x1072222ccbd02de)) (q (w 0x167c22dc3ef1052 0x2efc3aa447380f2 0x12e607d8bbe891b 0x9dc1a7813b04a9) (w 0xc543fd81dd0bba 0x6fc65d8abf0d62 0x54400c809900be 0x21c411a890502b2)))) (q (q (q (w 0x305c18982ad0562 0xdd44448aed0dd6 0x146c30d856b0caa 0x37408684b30cca) (w 0x156c2f844c1921e 0xdd426082df04e2 0x1844332861b08ea 0x131e05e87548983)) (q (w 0x374072866b1039 0x156e06187548aaf 0x115c5e6457b81aa 0x177628188f88b97) (w 0x2f3231fc3250575 0x17143aa46498a1a 0xbe617c80cd017a 0x1bb44d384c50b95))) (q (q (w 0x241c486df12aa 0x195606880188b97 0x243a335c60f11d5 0x40409746738c1a) (w 0x2421387530212 0x62342c9210cd6 0x87400c469981b2 0x1ac634c87548d37)) (q (w 0x1b1e00c80c50d36 0x23ac36fc3670ce5 0x1ec452380dd01ca 0x1a3418d87fb032e) (w 0x248c30a87790d4e 0x33bc490887111b6 0x5242e581ac8e13 0x1de43468871056a))))))) (q (q (q (q (q (q (w 0x1f5c36387090c2a 0x52647c8cef1242 0x1d740f889170b95 0x2484004860f11d6) (w 0x71c1f7866a835b 0x5245f88529035a 0x33bc49082b511b6 0x3f436f41498d8e)) (q (w 0x24840a4860f11d6 0x24820a4c8db19de 0x6b646d8cef0dbe 0x4043aa84730ce5) (w 0x33bc4908009035a 0x52446d84a11596 0x52667789210cd6 0x2b1c60f80d50ea9))) (q (q (w 0x275c48787fb07de 0x248c30788eb0c1a 0x23e4677892111b6 0x31ac29c8648835b) (w 0x236c0d6860f11d6 0x2b720d6ccef1242 0x1d541598b110952 0x3f42e286b315ea)) (q (w 0x248417c866a83e3 0xdac4ca8b8c85f3 0xc3a9887117c6 0x183c17188f90012) (w 0x248417c87d70d0a 0x23ac084812e85f3 0x33bc49080c50c1e 0x5240d6801905f2)))) (q (q (q (w 0x23aa097c8db19de 0x183c097881d0a2a 0x62097ccef1242 0xf420c414985c6) (w 0x146c2ee41ad8092 0x424080875485c7 0xb8e17188ea85f3 0x33bc097836b90a2)) (q (w 0x51e3078146825f 0x11ce01e803b05bd 0x62254c60d11a9 0x3443ed452981ae) (w 0x172e30788e48b8b 0xe622eec60f11c5 0x18cc43246499262 0x29042b088cf11d6))) (q (q (w 0x2aa342c5950a62 0x1d54055c5950a62 0x311436586850d67 0x16542988bff0c96) (w 0x1444407468598b6 0x18cc37a89391296 0x18ce195817d16b2 0x24e44a585111009)) (q (w 0xcac31982bb0dc2 0x28d4288881c8c67 0x18cc43888db00be 0x290460383df004e) (w 0x1a1405586cb0eaa 0x192c00f8019188a 0x36842ca853117fe 0xf7c535463398b6))))) (q (q (q (q (w 0x14c45208c0711be 0x1a1643a89230b2a 0x1ace29886cb0d65 0x7a61f783d703d1) (w 0x311431986850d65 0x16542988bff0c96 0x14c40f443d798b6 0x18ce32586b283d3)) (q (w 0x165462d853117fe 0xf144e984088d0b 0x16443e981af0ec6 0x1f241ef8027090a) (w 0x340028a41180e 0x1f5c3df828b0d0a 0x31143438da107ae 0x14c45ff85e3003e))) (q (q (w 0x1a1c3ed43d78b2a 0x368413080148813 0x7c29886cb0c52 0x1a16420805a84c3) (w 0x192418e84390c89 0x10e62fd87690e86 0x31221ebca6307ad 0x16542988a410c66)) (q (w 0x28d428888088bf7 0x1acc60383df004e 0x316c055864b04c2 0x2254622885d00be) (w 0x16542988bff0bf6 0x182c14940279b42 0x1f0a055ca2f0c52 0x9e2ca80270d0e)))) (q (q (q (w 0x89c2f680ab0d65 0x2ffc01388970ac2 0x241eb85950a62 0x2ae1778af6804f) (w 0x9441084027804e 0x84600f8c0507fa 0xe640b185111025 0x23442c882430df2)) (q (w 0xa2c19585fb07b6 0x219c47c88990f9a 0x25946d0866311fa 0x6405585950d0e) (w 0x8445f28c5b003e 0x23f2055c5950a62 0x9c0554211855e 0x30c0744027988a))) (q (q (w 0x1c4c5a440ab81aa 0x160c02b83c9105a 0x9f43518ba48487 0xa4e02f817d04c3) (w 0x2a8435e803714a1 0x17c2c286c50e26 0x126c29743c9837e 0xff63378d4887af)) (q (w 0x2efc06780bf0365 0x5c44a045958942 0x1f9a2fdc5c309ae 0x1b9419b860b8196) (w 0x1874337885d0f86 0xbd417787c28c53 0x641af86290c67 0x1f3a314c733197e)))))) (q (q (q (q (q (w 0x18a60138629104e 0x2432324c6c90f15 0x166c62b449d893a 0x181c30b82488c97) (w 0x1ea46e282df10f6 0x15cc2648d2d06c2 0x3a40f98185069a 0x2efc47142498186)) (q (w 0x1a8408880dd01ca 0x20540b18b590df2 0x3a422484550492 0xa2c0da802b07ba) (w 0x234c02f84e90186 0x16f20dac32b0c96 0x142c40a424982c6 0x6d425088e30492))) (q (q (w 0xcac32588d300be 0x226a0dac35f10d2 0xff21a6c1b50456 0x66c016435f85de) (w 0x22542cd849c805b 0x3a401786bd00be 0x1b146e3879d01aa 0x154c37283251142)) (q (w 0xd340df85850b86 0x18a40da80c3113e 0x3a611580270e66 0x6d4074822b10b9) (w 0x14a43148733004e 0xcdc196886881d3 0x278c4d841b58fc6 0x234c1af889b0516)))) (q (q (q (w 0xcb600c83370dca 0x1fb4612835f0fcd 0xcb600c832d0fe6 0xd363f98c250fcd) (w 0xcdc1afc28b0ead 0xf74372889a87bb 0xcb4115834d066e 0x18a43998027036a)) (q (w 0x3a665f801901d2 0x36bc14586c503f9 0x238c3e58c85119e 0x6428188651516) (w 0x2d8c1068bcb0ad6 0x33846c9866917da 0x1ccc01380e9055e 0x338404c82e281d3))) (q (q (w 0x146c17a8d1e836b 0xef4285881c85c7 0x1a7c11588a30a06 0x1f8432582e30fae) (w 0xabc11588a30656 0x21c44828019036a 0x1ccc01380e9197e 0x6d606887d681d3)) (q (w 0x874189815108d9 0xba458d866517ae 0x1a9c54e88da82a3 0xcc431a878b15b2) (w 0x347406b87fb09ae 0x12cc0a888a302fa 0x248c08688f90012 0x76c00182e9055a))))) (q (q (q (q (w 0x6d443888f90012 0x6d61b88af882a3 0xb62171cad90419 0x1a940f086fd140e) (w 0x236c68e8a9d0b62 0x248c482817d15b2 0xc4c0ac85b0865b 0x199457e861b03c2)) (q (w 0xcb4451812f0aae 0x54400c88f90012 0xb8c438890501d2 0xd2a189c0270e66) (w 0x11941cc828104f2 0x1f8437b873d04f3 0x20740b58ad911b6 0x33bc451832b13be))) (q (q (w 0x23e448283130fae 0x6443889151186 0xb8c49180e902a2 0x9e2189c0270e66) (w 0x1d643eb427982d6 0x1ec413c881d01e6 0x1a943a186f702fe 0xcac15c86e91372)) (q (w 0x21c448a88c31146 0x130468640f39246 0xe841a5427986e6 0x9644dc87471036) (w 0x16c418a869f0d4e 0x20740b280e5153a 0x6fc48a88c304f2 0x1f5a12cc87100be)))) (q (q (q (w 0x18ec079825914aa 0x24140df8ad911b6 0x180c171892310e2 0x54400c88f90626) (w 0x3ce013873301d2 0x1a343c5832b0c69 0x3a439981510032 0xbe42464259804e)) (q (w 0xc4e07e859484f3 0x9e401584cb04b1 0x23ac30482b30f42 0x54400c832b01e6) (w 0x2414399887101d2 0x27e454e4259804e 0x1a7c5ce87d701ba 0x12843f08a7915de))) (q (q (w 0x248c19588f90c3e 0x241412c88711146 0x6449180f311d6 0x9c39980e902a2) (w 0x2b6446d42599146 0x24189425984b2 0x30c01582788627 0x21343fd832d89ea)) (q (w 0x128418987d700be 0x228c12c8ad911b6 0x54400c8871120a 0x23ac013873301d2) (w 0xacc57740f381e6 0x3ca12cc2f904f2 0x11d45e640f3947a 0xfbc1688ccb098a)))))))) (q (q (q (q (q (q (q (w 0x1bc2168c4a10056 0xcac3f08c470d3e 0x1fec27a86271246 0xb4446d805f109a) (w 0x228c0be89050056 0x21343fd42d18942 0x262446d805f0186 0x128416882f904f2)) (q (w 0x19ea168c8a3120a 0x1d521a6c05f0fc2 0x30ac40e80c30e02 0x228c37b869f021e) (w 0x21c442687fb0fc2 0x1f82087c8a30656 0x156c3fd43718656 0x21bc40e89d70e02))) (q (q (w 0x1bdc1cc87af0502 0x16433c87b106e2 0x36e40878055009e 0xcac1a688db037e) (w 0x245443888a302fa 0x132c547410f9186 0x11e424c8bcd0a4a 0x10843d8873d07d6)) (q (w 0x13402c8371083a 0xcac1a688db0b36 0x3543fd437182fa 0x43c1ea8371109a) (w 0x5f4438834d11b6 0x228c491832b11f2 0x1f5c16888eb0132 0x6407982f505de)))) (q (q (q (w 0x241447c887102a2 0x3ce0748733004e 0x234c37e8485171d 0x5f4612832b16b2) (w 0x9f43a08522821f 0x54646f848500be 0x43e087817d1212 0x233c642805f054d)) (q (w 0x43e00c810f0132 0x170c19288a10791 0xb46453827d8dca 0x227c44a8a8b0132) (w 0x1ccc2a9810f1136 0x6417782f501e6 0xd36013863b05d2 0x1f2c61280990fb5))) (q (q (w 0xd341b8c7cf0c66 0x6417a80f3004e 0x368c361434d85d2 0x1d943a3879f0bfe) (w 0x1a7c35186a71276 0x2a4c36143bd82fa 0xcac0be81150de6 0x26e40e142438486)) (q (w 0x170c121869f077a 0x121404c88750387 0x217443188650b06 0x21b442f88690f7e) (w 0x3cc3998027069a 0xba400c82ef05ea 0xe643cf8da48487 0x1d0c37b878b0d86))))) (q (q (q (q (w 0x5f437489b90d1a 0x21d42e18c610656 0x1efc42e88650132 0x9c436885f10d2) (w 0xbbc17a80f30e66 0x232a1a6c2e90032 0x22d44568c250132 0x82441043bd8032)) (q (w 0x2ac486870108f2 0x278414487c70f6a 0x166c48481bf0b0a 0xbd400c809902fa) (w 0x1d3c361428985d2 0x1bf435087430793 0xcac4808b590df2 0x5f400c8289184a))) (q (q (w 0xa2617a82e9077a 0x1b9c33a8ab114cd 0xa2c6e18397057a 0x2784193831f076e) (w 0x1614153804f02fa 0x154c1448c8511c6 0x640798733004e 0xa261a6824305d2)) (q (w 0x2024153c7010155 0x1a7c39e83c902ca 0x224444f82431b5e 0x1e7437283370fce) (w 0x161445385c31412 0xbd4545809901e6 0x64013889b037e 0xa24177834d05d2)))) (q (q (q (w 0x3cc013834d06e2 0x90e174801905ea 0xe5c53380330405 0x6fc37b86c516b2) (w 0x1eda019c28b0b0a 0xcb2101cd9f07ea 0x1f6c10182898942 0x1efc3e78633184a)) (q (w 0xbd40798733004e 0x80e12182e90032 0x2252196cdaf0065 0x21721a6c367168a) (w 0x1d5a1b8ca77130e 0xcb43f988d30652 0xcb625983b70516 0xac25885cd128d))) (q (q (w 0xdc419685130546 0xa2453b865d1892 0x1ccc01385530942 0xba400c82ef01e6) (w 0x1f8a151c2030486 0x20a406188630106 0x2401584b104f2 0x14f4431432d8942)) (q (w 0x53c3c48743144e 0x5f42e1832d0996 0xcb6434885d10ea 0xdc64698c2511bd) (w 0x17c01a8b431981 0x225201ac17d06e2 0xedc01a889b05a2 0xdc41a640358966)))))) (q (q (q (q (q (w 0x9e40618a77168a 0xd4265802b05f2 0x154c250853d0c76 0x90c10182a3065a) (w 0x3cc17782e90032 0xb3a01ac0270e66 0x90e242820380be 0x218c04180d70fc5)) (q (w 0xcb400c82a395b2 0x28f443a886910ba 0xc4c3df42cf992a 0x3cc3998027059e) (w 0x81422c42cf806a 0xd4250861d097a 0xb461ba8350840b 0x646128a3d0f85))) (q (q (w 0x1f6a196c7cf07ee 0x3f4084832d192a 0xd40798027040a 0xb4c30d432d859e) (w 0x19941ba82db05be 0xe001801885a7 0x17c0be828b0629 0x80e2508202869b)) (q (w 0x6fc1a68ba302ca 0xd36242858501ba 0xd4644a8c9506e1 0xd3444d817d0405) (w 0x36400c8351090a 0x81417c832d01e6 0x9c01a8ad90c76 0xdc4054203859e)))) (q (q (q (w 0x2b140da833c806f 0x28f410141b5855a 0x3941d64203806a 0x5c43328ada840b) (w 0x81401a836902f6 0x80c47180f3090a 0x37416942cf804e 0xd444d88d3059e)) (q (w 0xad4101810d021e 0x9c39980f30c76 0x8a449a848e859f 0x12140df855304fa) (w 0x2a3408b422981e6 0xb3c13ec05f037e 0x1b9c33a8aa0865b 0xdcc16f879703c2))) (q (q (w 0x26410288a71042 0x37402f810d056a 0xcf41698896867b 0x121401a832d01ba) (w 0x43408782cf0452 0x1ccc07982b50406 0x10da114c0270c76 0x1e8c3f681970cca)) (q (w 0x170c3728a09066e 0x2254467809911be 0x43c16781bf0452 0x3cc3998009021a) (w 0x18ec15a8203006a 0x8341b8410f804e 0x8a64678cef112a 0xb3e44b8c2511dd))))) (q (q (q (q (w 0x1f6c06585e90ffd 0x1cf428e42d3984a 0x170c24284d7105e 0xb4c3e188a70c16) (w 0x8a431d81bf192a 0x9c39980350406 0x1fca169c10f01e6 0x24240dd832d8196)) (q (w 0x226c471828b041a 0x8a424282d30f9e 0x9c3998203021e 0xdcc532410f81e6) (w 0x2b64677810e8453 0xb8c432410f806a 0xcf606587e285a7 0xd36677885d0106))) (q (q (w 0x70e24285830385 0x1efc0e18a3d10b9 0x21b456c8863069a 0xb4c43a886510be) (w 0x21a407980350406 0x43e3998027021e 0x20c3f18cc70685 0x2b140da887510ba)) (q (w 0x4642638863041a 0x21a4156800915b2 0x76c15188748387 0x2b6443142a390d2) (w 0xdcc4028209090a 0xa8c42e81b51826 0x2443281c30f7e 0x12140dd41b5855a)))) (q (q (q (w 0x234c3f981c38516 0x135c18142a39136 0xb4c14987ec85a7 0x20c3db42938b86) (w 0x1f9a149c2930f92 0xa8c14987c30bf6 0x33bc56c80d701a2 0x5f40a840d1836a)) (q (w 0x24242e288a715b2 0x76c67781b501a2 0x80c08780190012 0x3cc3998027006a) (w 0x46406684c6806b 0x35c3f840d1855a 0x7f43628b370662 0x1fc2087c28b0b0a))) (q (q (w 0x293418e83430eae 0x3443e6810f036e 0xab466388f10012 0x22641da88670516) (w 0xb8c47e40d199de 0x962068c8e101a2 0x344250861f01b2 0x3094332889881a3)) (q (w 0x33f4470820d0422 0x34400c88670626 0x1ccc0798ad911e2 0x43e01a80e9004e) (w 0x30940a8ccef1131 0x34400c8867036b 0xd447880f30e66 0x363a0edc0e9004e))))))) (q (q (q (q (q (q (w 0x254c3f881fd8652 0x264470861d0512 0x43c3e681db11fa 0x23c407980d10032) (w 0x3a401a8867004e 0x2e8400c40d18e66 0xa243f8410f8516 0x22643e6816f03b7)) (q (w 0xba404c88e105de 0xca40ed420385ea 0x2644708203021e 0x6444c8c2511fa) (w 0x34417a82e905de 0x3cc01a88f110ce 0x9e013873301d2 0xd603e81871aed))) (q (q (w 0x34646f8099119d 0x2a4a074c80d0c6d 0x1bf412e40f3866e 0xcbc34f86a51276) (w 0x61e1478d8a821f 0x10742b38961083d 0x80e18c88f683b7 0x14ba106c0cb0fe1)) (q (w 0x157212cc4e71aae 0x13d43f7425d8baa 0x124451c8db08513 0x2c5944293892e) (w 0xa8e59f88748017 0x247448a82d30fed 0x1140ed42e38b6a 0xa2c4d840458076)))) (q (q (q (w 0xa8e151885c83b7 0xc4e44b83310fdd 0x5600a80110ce1 0x1ec218cc19907ad) (w 0x44005432f96e6 0x4626280148017 0x188c32e82ab0c8a 0x253c2ea82d48557)) (q (w 0x138c27b801485ab 0x137c27880148687 0xd462898621069b 0x34a21b8c4970029) (w 0x521d6cb6b1256 0xc6467383b589fa 0xf5e0ad8aa2877b 0xe6a17ec2fd0031))) (q (q (w 0x1294149439b8ada 0xf4c26e8c0f0842 0xfae276831887bb 0x20021fac61110c9) (w 0x621fec865004e 0xf6c25842fb85f6 0xc36217830c8893 0x7560ea8349058d)) (q (w 0x3072163c4df0619 0x11561a6842f87b6 0x22cc22583f113a9 0x11661e784a10962) (w 0x1efa1c8ccef0721 0xcf60b2815f067a 0xcf4246c4b710e1 0xcf6677887310c6))))) (q (q (q (q (w 0x33bc43985150799 0xcf619e8805091f 0xf342868c6b15e1 0x125e67788730a72) (w 0x128456580d51885 0x1f8c1c88865093b 0xcf424b887509ae 0x14742428870867b)) (q (w 0x18543bb8743067a 0x21cc24e8863040e 0x1454402420799de 0x21c46358d90867b) (w 0x14344028af102be 0x33bc4398539091e 0x40406c872a8723 0x275c00c8753043a))) (q (q (w 0x1f8c1c8887506ea 0x2d1c00c40d9840e 0x21cc06c83cc840f 0x140c1e640d999de) (w 0x219c6778873043b 0x140c43340d981b2 0xf361f48c8a8723 0x1caa1f4c3d30da9)) (q (w 0x123e2508ccb158e 0x123c258803b1071 0x144c5788ac9079e 0x14a2247c50d0942) (w 0x217431682a30656 0x14346238af0892f 0x2834242838e8983 0x116426b817710c6)))) (q (q (q (w 0x21744cd80cb0fc6 0x21d4677849710e2 0x218c2428a94871f 0x1166677885d02fa) (w 0x307427989d70fc5 0x33bc24b8459079e 0xe4c1b081aa88b3 0x123a263ccef10ba)) (q (w 0x1d0c513886307e2 0x1f8c26b84c70dfa 0x116400c80d7161e 0x125c1c787bf02fa) (w 0x33bc42e887510e2 0x35e013886b07ea 0x26ea028c0510235 0x143427c438f8656))) (q (q (w 0x42439580d50056 0x35c250851b0162 0x2c606b84a10982 0xff206bca730031) (w 0x133451440b18162 0x85c162821a87fb 0xc3c0a2822088b3 0x26c41c98cbd04fe)) (q (w 0x4dc35386ff06aa 0xc3e198816f0d5e 0x620e5c1cb0031 0xd2400c42e985d2) (w 0x36e15a80da8693 0x6205ec0bd0031 0x33400c40c5818a 0xb0e1618018819b)))))) (q (q (q (q (q (w 0x62162c2c50031 0xb9400c42f785ee 0xb9e173801885cb 0xd72156c2ad0031) (w 0x74400c435d856a 0xc1e15a830683a3 0x7720ecc2b503b1 0xad40ef41dd856a)) (q (w 0xd5e1ab801883bf 0x6224bc9630031 0x2ccc00c44c1949a 0xd161a28018898f) (w 0x62264c91b0031 0x257c00c44df8ea6 0x6ae0d5801889c7 0x62276c2b51871))) (q (q (w 0xad436744f79346 0x15062a080188a7b 0x62060c0c10031 0x29f400c45579702) (w 0x26615a80988abb 0x36ea2b9c2b51ae5 0xad44bf4583856a 0x166e2ef80188b2b)) (q (w 0x34ba2a2c2b50a89 0xad401145b1856a 0x16d615a8d5e8047 0x62118c2310031) (w 0x32fc00c401f803e 0x109e21380188b7b 0x28a19fc2b5067d 0xad441840a3856a)))) (q (q (q (w 0x6be15a81ae8b9b 0x143a1fbc3f70031 0x195c00c450f856a 0x17ee36d80188bbf) (w 0x71a2e3c5c70031 0xad401441c7856a 0x91e12380188053 0x62301c98b0031)) (q (w 0x89400c45c58b8a 0xd061a08018844b 0x62068c2b501a1 0xad41f441d583aa) (w 0x6622c8018856b 0x8061008aeb081d 0xfa608180ff0eb5 0x2a2a207c15b0465))) (q (q (w 0x13cc00a44598712 0x17c06444e189c2 0x189e13b8aae8193 0x18a60338c091191) (w 0xdc231dc9e316b1 0xa3c51943718922 0x1a64464449182f2 0xec564464b818a)) (q (w 0xfc4338c4190caf 0x275c06286991192 0x2374635844b124a 0x23b420884af11da) (w 0x1faa357c7fd0cf7 0xe8a359c4c50896 0x16d42a743a381aa 0x16d62588605019e))))) (q (q (q (q (w 0x105c2878021077d 0xf4c1ee84a50526 0x10b21dfc4dd181e 0x16c21eec0d50186) (w 0x4bc45144178056 0x208428288ee885b 0x1984168450591fa 0xca414488ee85a3)) (q (w 0x18ec47542898656 0xf4c01488650512 0xa244f040298b42 0x16940e885508d7b) (w 0x1b1e41388ec8d87 0x188c32085170685 0xc144ce88ce8d93 0x5dc29046cf91da))) (q (q (w 0x1e243a180cb0fde 0x12142e1832b0c6e 0x3114471889711d6 0x23b436388e10d9e) (w 0x1b5606587ee8d9f 0x1b1c47086cf09ae 0x1b3c63f88ee8d9f 0x9144d046cf91da)) (q (w 0x1b3c15680cd044a 0x23b433288ed060a 0x89647683050c3a 0x175c3c6831d175d) (w 0x28f22ebc65d144a 0xe1440846cf88b2 0x20ec2eb8a8902d6 0x1fa447645d78cba)))) (q (q (q (w 0x238c16788ea8db7 0x89436d838910ca 0xa2c0dd86d4859f 0xee446788eb090a) (w 0x23b436d88ef059e 0x89443286c711c2 0x1b3c44b42258caa 0x8964768225059f)) (q (w 0x9d21dcc289112d 0x1dc1e9841907da 0x177a13ac009017e 0x128413a8401035a) (w 0xf4c20c84210b2e 0x177e05f800900ee 0x3a2089c1130801 0x176408946c789ae))) (q (q (w 0x6b42ef84ab0b9a 0x165c13a800b0802 0xf4c5bf84210832 0x128425186050c12) (w 0x44e05f800900ee 0x27ea0d6c1770c75 0x3a42e0854f036e 0x23ec3fe833709ae)) (q (w 0x33c27685a1124a 0x44c149860507a6 0x3a605f84a30012 0x6b213ac44b09f1) (w 0x11342f041ad866e 0xf4c6da8975039e 0x5fa149c1130c0a 0x32c074417f94fe))))))))) (q (q (q (q (q (q (q (q (w 0x71c0a340e98526 0x1284225800b08d2 0x3a405f84a30226 0xa4e13d8c1a838f) (w 0x51a200c3371521 0x12840e382b50b2e 0x11a400540e981d2 0x16944ba841d089a)) (q (w 0x1dc251860507a6 0x1de08980bf0012 0xd3422685b503ad 0x11ac25186010016) (w 0x2fc08983d301d2 0x23ba03bc65500ee 0x52074c7ef0802 0x13742728a39170e))) (q (q (w 0x1d540358c0f07a6 0x44e03b80cf017e 0x920e3c493170d 0x31ba021c4190086) (w 0x131413a41d78b2e 0xf3420c834d056b 0x51c1e6c06b07e2 0x1d54089806b03ae)) (q (w 0x32c60780cf017e 0x2dfa226c3d300ee 0xf342d280d3056a 0x33c05f87550226) (w 0xf4c03b80cb181e 0x10040af898481a7 0x23ec3fe8925103e 0x112c2348010856b)))) (q (q (q (w 0x1aca008c077181e 0x10742d083cd88d6 0x1d54226806b0022 0x1dc60780cf017e) (w 0x5d4292401187a6 0x10043d9873d0916 0x1ac26581890086 0x1ecc0ce804288d3)) (q (w 0x229423482b50916 0x21cc1a68925035a 0xfb447d89210ffa 0x4421084190b42) (w 0x1ac089844d01a6 0xf4c32a80bf0eaa 0x303c26580cf0196 0x18343fa401180ee))) (q (q (w 0x1ae30687d08087 0x23ca03bc4e71679 0x6b61f780d38c1a 0x1fba15ac2c50aa1) (w 0x128c005444d8c1e 0x314464400b894a 0x12ae321885288d3 0x23ea262c61111d9)) (q (w 0x5f40b184ed92b6 0x16d600887d9114a 0xdc40ac84e91265 0x16d62da88fb09ba) (w 0x13b22efc50b11f5 0x1f642da87fd02b6 0x19c0e344ed8022 0x11bc3148418838f))))) (q (q (q (q (w 0xb34005446f8926 0x11bc27084b10156 0x56449083d30186 0x59440f817b0f66) (w 0x1f6427681710ffa 0x19c2ad400b8022 0xeb4411446f80e6 0x13a447d80c301aa)) (q (w 0x443ec89210996 0x122c10444ed8f66 0x180649988fa8b6b 0x23b43d989210b6a) (w 0x1f6423784ed191e 0x23b2276c81f0022 0x11ac27645b58b6a 0x23ec2458b4e89db))) (q (q (w 0x443ec89210a12 0x11bc3d9804d0016 0x8c4fb44ed89da 0x2daa011c3d3142a) (w 0xa3424585ff16be 0x17342e086010d67 0xf4c011856b082a 0x2324036803f0fb2)) (q (w 0x208c23787b31242 0x13b427080c301aa 0x52011c0110a52 0x441e98023035e) (w 0x30c06a88c90a52 0x1814607402389da 0x8e27684e10046 0x24940d7c32b0c75)))) (q (q (q (w 0x354258882309ea 0x24841e986050186 0x1eca237c8a50016 0x104c439862902fe) (w 0x236419584150b4a 0x13cc27a88fb124a 0x22941e984cb09d2 0xb720bfc0c308de)) (q (w 0xec036803d060e 0x5fc25880ab0c12 0x14a4008892107a6 0x4fc64785b482ff) (w 0x65c47d881f0f66 0x5fc011819b0306 0x8e00887d91242 0x249409fc09910a5))) (q (q (w 0x2c08d869f0802 0x1f6401187fd009a 0x1b4325417f8022 0x1a84009430790e6) (w 0x1a5404f40138df2 0x46c1d686a3026a 0xa2c2458013001e 0x1cc03384688027)) (q (w 0x229418380130f66 0x8c3fe804d0016 0x5fc49080110fb2 0x1a6423984688027) (w 0x5fc00484270292 0x100c33d40138026 0x23b464780230ffa 0x52416f40138026)))))) (q (q (q (q (q (w 0xe1440f409f884e 0x1be4350811101ca 0x2294170836102e6 0xf43d982ad013e) (w 0x208c3aa80670076 0x1f64004802101b6 0x1ff4026800b0022 0x23ec28188ed0046)) (q (w 0x2c5ed403d8026 0xcdc00887d9009a 0x1ff42528c97124a 0xf4c01e80c50046) (w 0x137a009c01311f6 0x14a4357402385f2 0x1a640628754807b 0x12b41f6864a826b))) (q (q (w 0xf4c26e83710832 0xab469241738026 0x13dc004800d000a 0x165c429417f8012) (w 0x10721d6c8ed060f 0x323c476817f060e 0x214a0bfc01307a6 0x1a6446488ed03ae)) (q (w 0x4c1e984a50942 0x15241a680b683af 0x24442988597185e 0x2de0bf83d30c22) (w 0x2dc4768acb0269 0xce446440b783ae 0x92c06280190d32 0x232200cc4570bc2)))) (q (q (q (w 0x38406286991b12 0x1694361801902ff 0x229200cc01307a6 0xc0c0238049013e) (w 0x1a6446487fd083a 0x5fc49280c50a52 0x1f6449083d30012 0x21cc26580130022)) (q (w 0xf4c15a85c10032 0x23ec01e8307016e 0x12aa00cc40302e6 0x323c47680b7058a) (w 0xc745ac40198032 0xdc41d68420807b 0xf4c47d84dd0a06 0x14c442940498026))) (q (q (w 0x28a204fc5a511b2 0x132c49280490016 0x252c30883e6816f 0x1d3c3888d1b103e) (w 0x24e422f88c701ce 0x39c04f887281cf 0x1d1c35383d30806 0x144c476851f0e76)) (q (w 0x443ec800b0092 0xcdc3fe84e109e6 0x132c00c8925016e 0x2de4a08924813f) (w 0x2dc26b857b0ff9 0x15241e885c107e6 0xf4c298859711b2 0x12449280130016))))) (q (q (q (q (w 0x27c64788ed10a6 0x323c28980e08017 0x194c66a40138016 0x4fc47640498c46) (w 0x640058013013f 0xba42cd40138022 0x87431e8866816f 0x39e06c885d0656)) (q (w 0x267c24e810510c5 0x18d411e84d3099a 0xe641c9825b17ce 0x217c436816b08ca) (w 0x183c432821d10ce 0x1f8c06c885d0656 0xcf439e86f701ce 0x21a209fc60f10ca))) (q (q (w 0x6dc29b85c11806 0x15ac15c8be710d6 0x217419586150c1a 0x4fe09f89b901b2) (w 0xcac1cc823d17cd 0x217c436834a82e7 0x1ebc195839904b6 0x2174433817d02e6)) (q (w 0x119419e417f81b2 0x120414841d790ba 0x148c2208b53043e 0x1b640bf86dd07fa) (w 0x96c0b981d70cfa 0x1efc0be87af0732 0x1ddc37f87430196 0x39c3f1813f0ef2)))) (q (q (q (w 0x21b406c885d0656 0x219410e886710be 0x18f2073c5290c1e 0x36407387e30546) (w 0x39e316821d10ce 0x219c06c899910b9 0x12745fe413f843a 0x1dc409f87e30c2a)) (q (w 0x183c43280e70f0a 0x2174555887081cf 0x87443388631822 0x39c43a80cb0f7e) (w 0x5dc2468862827f 0x4fc3f1821d10ce 0x4fc06c885c827f 0x123c286809281b3))) (q (q (w 0x21d4049c98d104a 0x219425080d901ce 0x144c22a40d98c1e 0x14344b285ad01cf) (w 0x4fe06c8873004e 0x24e09f84a10125 0x21cc04980b10721 0x9c43583f501b2)) (q (w 0x17da049c0d910e6 0x302c47640b188fa 0xbfc04940d991ba 0x1fac0138ad0827f) (w 0x75e2ea801482ff 0x8fc32284511a8d 0x14f4322421d89ce 0x340210fc6231a02))))))) (q (q (q (q (q (q (w 0x28941bf85ef0bd6 0x1f6c1958b58847b 0x24a11fc7c30fae 0x14a43db425b8aae) (w 0xad628187cc8547 0x278215cc0550f05 0x238c35e8cf5063a 0x24c47588cf0052)) (q (w 0x253a014ca99112e 0x321435e8bd90b82 0x23ac01388e511c6 0xb1654c88970126) (w 0x2fe42e084cb129d 0xb142eb85e30872 0x23942bc8029090a 0x23ac049828b004e))) (q (q (w 0x184c11287cb02fa 0x19743118a99112e 0x1a8a162cc9505d2 0x2a1c08d85551aaa) (w 0xa2c2bc805f14d6 0x139c16a42ff82fa 0xa216ac2c511c2 0x9c16a85ad0806)) (q (w 0xb1447086690c32 0x23841748bec8053 0x52014c029058a 0x142416a830d0632) (w 0x1e943f7881109de 0xa40bc816f02c6 0x1f2c16288e10cd2 0x2a6444b8613044a)))) (q (q (q (w 0xb1632e85870053 0xd7452d85c10d91 0x225a16ac38902fa 0x238424282d5191a) (w 0x8943e5883b0a16 0xb1446785770c26 0x8b411188eb11ca 0x188c32d82710bc6)) (q (w 0x35441558027146e 0xb1c28c42d58cba 0xa4316800704ce 0x11cc2a242678cba) (w 0x9cc55f80b90eaa 0xd0c4a78a3b05e6 0xaac16a826706ba 0x88c116826d04e2))) (q (q (w 0xd8451b8d510cb6 0x184c11280271076 0x2e632e86230052 0x34cc1868bed0a31) (w 0xbcc32e8d510052 0x8b4155835d0686 0x9c51b8d510446 0x9b61c4865d0052)) (q (w 0x9ce01482f317d9 0x23845a082891445 0x132c30982250f96 0x9b41c18a0504e6) (w 0x1f2c41d881102c6 0x188c4758613044a 0x2e416288cf0cba 0xe1c2738a0484db))))) (q (q (q (q (w 0x9b416a865d1076 0xee420242738c46 0x2814265827311c2 0xe2413682d5070e) (w 0x184c11287cb1076 0x233c32e862311d6 0x225a05cc0b9058a 0xb52136c0b90a72)) (q (w 0x9b41558267073a 0x2e444b84591642 0x296a05cc0291076 0x9b64a782678b82) (w 0x197405c82fd0c39 0x3fc23640298052 0x2e60d580d70eaa 0x9ce075800100c1))) (q (q (w 0x51a162c4890749 0xd3216ac83b17e6 0xb5616a89550a72 0xa9427184570dd9) (w 0x7460e88092854b 0x232217eca6d065d 0x1172078c0f101f6 0x345404943038b82)) (q (w 0xc360098906860f 0x24a18cc93b0c79 0x2c5c320406980d2 0x1cb43728092865f) (w 0x5fe1bc817e8673 0xcf619b84d70c6d 0x3ee07d8951074d 0x2fc08687bd0366)))) (q (q (q (w 0x86610c80928367 0x5521a1c5290fe1 0x26d465a415585da 0x135c0b88a1086f3) (w 0x15dc2c68910870f 0xe76481855c8723 0x3061c281ab0181 0x3043ec85150251)) (q (w 0x5dc0b5839d13f2 0x30428587cc8183 0x1ee40ae82a28183 0x1f72060c6550182) (w 0x3040b781630a16 0x145459242a38a52 0xa8c409838501ae 0x35e060816302fa))) (q (q (w 0x1fba151cdcb11c1 0x1fd43ee81070c22 0x58c0b780d70a52 0x11343fe40c18182) (w 0x1b8c060802702de 0x1ee206bc0c1004e 0x1eda1cec16f02ba 0x1f321cec39d093e)) (q (w 0xe964fc881302c6 0xeb60bb816b0fb9 0xee66cf8d650f99 0x14a41dc850301ad) (w 0x5c0ae880281af 0x46448180cd017a 0x30406b84c705ce 0x58c3ec4017855a)))))) (q (q (q (q (q (w 0x276445440c1903e 0x1434289801481af 0xf4602686be8233 0xfa21f3c0271a2d) (w 0x9c51b43e9820e 0x6060c082cc87db 0x17ea166c197086d 0x16dc62f43f5855a)) (q (w 0xa4e2bc8292880b 0xef2076c02701d9 0xf044ae43bd8332 0x7a62cb81e88783) (w 0x720c3c48b030d 0x4e4455401d8b92 0xc1618280928273 0x24a14dc29b0125))) (q (q (w 0x734049429d853a 0x72e0e58092839b 0x24a14ac2950125 0x168c04942a18542) (w 0x10562d380928827 0x24a21bc5990125 0xbcc04944398b3e 0xc06180809285e7)) (q (w 0x24a175c2eb0125 0xa5c04942f785ee 0x83e1078092852f 0x24a03dc07b0125) (w 0x204049407f80fe 0x1d603a80928103 0x24a038c0710125 0x1b4049406580ca)))) (q (q (q (w 0xbc6178809280db 0x24a172c2e50125 0x7bc04941e783ce 0x7b60f6809283df) (w 0x24a0e7c1cf0125 0x1e404941d383a6 0x7ae0f5809280f3 0x24a10ac2150125)) (q (w 0x86c04942138426 0x24e10b80928437 0x7620fac1f703e9 0x7dc0ee41d983ee) (w 0x85e0fb82a883bb 0x16aa154c1f70b59 0x133428f41f783ee 0x153412881d888a3))) (q (q (w 0x7b42b241d98a92 0x115e008889488ab 0x24ec16081b7125d 0x7b417582de88bf) (w 0xf5a236c37308d3 0x5f412043d781ca 0x6e00d82bc88df 0xfcc55d4481822e)) (q (w 0xc84462858f03da 0x1d521f9c9230be6 0x1236178807513e6 0x73c3aa84a50d09) (w 0x163c298864303a6 0x17cc42c89230642 0x107403c8b70891f 0x149c1f7882906ce))))) (q (q (q (q (w 0x162405285f310b2 0xdba052c48f1212 0xbac10c82d9039a 0x123e0f5875486df) (w 0x18542b583f30149 0x29663489b90ede 0x9c3e88a551139 0x127623f852087e7)) (q (w 0xe8e2508acb0745 0x127e0f682eb15f9 0x23743d98c151569 0xf5e1eb881e894b) (w 0x3a162c5c10589 0x12ae3d984a518fa 0xb62058c5e50161 0xe405444ad83d6))) (q (q (w 0x3e43aa4039815a 0x1d52054cd030242 0x1d52056c0a908e6 0x2bd431c84c78176) (w 0x137607e82ed0326 0xb7a26fc1cd0425 0x157a271c1eb0212 0x13b62508ac9188e)) (q (w 0x131a29bc3271415 0x2bd407e8121139a 0x1284565855a898f 0x1a64062876c8a8b) (w 0xb6c1c181f48a93 0x14341bc42db93e6 0x20447983ef0a26 0xde62b5858f0aea)))) (q (q (q (w 0x18721c1c0cb0f99 0x33942aac2df0ca6 0x9c07e82f5097a 0xc0451e4557988e) (w 0x1a3463088990abb 0x23cc47c88450ea2 0x23c42b8869d004e 0x13cc25883c507b6)) (q (w 0x9c4798513196a 0x157e28688d10942 0x14a22b2c2fb1479 0x372a2afc8fb0abe) (w 0x144c2ac4571804e 0xca447e889912aa 0x20d22c3c31d066e 0x13b22ccc4a10972))) (q (q (w 0x184447044ed81fa 0x167e20a86868b37 0x33c41a87030e95 0x23cc2cd861d0942) (w 0x166e47d89d1004e 0x3e607c81eb074d 0x10dc29881d31535 0x116e21c845a83a7)) (q (w 0x157447d883f01a6 0xdd401145a391a2 0x12c413a84188047 0x143465a8c6b079e) (w 0x13da2d2c5130942 0x13de41f85a507e2 0x34a2d1c5a31131 0xbe22d2c4a11312)))))))) (q (q (q (q (q (q (w 0x33bc47d85a50042 0xfc432b40219132 0x33bc0d688fa8b4b 0x1b9447841ad9132) (w 0x23f422588f9191e 0x143465a8acd18d6 0x8427b8587035a 0xffa010c7f10a26)) (q (w 0x2aca0d6c42b0a1e 0x112e19883ff82de 0x6ca07dc4a101f5 0xac41b741b38942) (w 0xa6c14a81df046a 0x10e40f6821b0432 0x13de06780a886df 0x161e6928c1f0ea9))) (q (q (w 0x15222d3c4150c3d 0x169a2a4c4a11596 0x18140ec45ab85e6 0x16d62508bf68b5b) (w 0x12322dbc03b141d 0x40416d448d83da 0xb2410d41018566 0x8d210dc2df05ba)) (q (w 0xdfc15882df03ce 0xacc24742359156 0x2c8a164c97112de 0x98c50d42db8ae2) (w 0x16ea131c27b124e 0x1d426f437f8566 0xacc02d87550536 0x3e40f686070c12)))) (q (q (q (w 0x2f5209fc13f093e 0x181c56085630872 0x7b4111822d0bda 0x3e609f849f01f2) (w 0x2d6209fc0ef06fd 0x2dea116c0171852 0x86c10c437f80ca 0xf4c2d684b08437)) (q (w 0x15d447c44df8b42 0x79c1fa456391e6 0x138a1a4c349050a 0x251a1fac37505d6) (w 0x26ac1a6850d03ae 0x14e41a6832e83af 0x15d60eb84a10c46 0x684067813f0159))) (q (q (w 0x6861758375015b 0x2b61ba82ed0159 0x42a1dac5070769 0xacc28585030a1e) (w 0x7b424f802d05be 0xdd4056800905d6 0x16b60cd89448a0f 0x522ddc2b301b5)) (q (w 0xed22e4c4ff0a12 0x1d43aa45cd8e6a 0x72c260407580d2 0x1504066848e8baf) (w 0x19410940bd817a 0x19fc18440cd83d6 0x1eb446b448f93fe 0x7ac08485c68a83))))) (q (q (q (q (w 0xd5c2eb410985ca 0xb6c47045c785ca 0x2f607e80bc85b7 0x9bc214cda50851) (w 0x29605287fe84df 0x175e143805713fd 0xb22f0c0070fb5 0x18bc21d402d85d6)) (q (w 0x148a2f5c4cd09a6 0x31c05445ef88fe 0x17ce0ca808105e2 0xb6410381e70689) (w 0x171c455856f05f2 0x84a0f3c2ad05ca 0x1f6a16bc2d719e2 0xeaa2e3c82102ca))) (q (q (w 0x123410d43ab8542 0x15840f680fd05e2 0x52246c4370a62 0x2042868513136a) (w 0x11522b0c3ef0872 0x16a22ac49f0c0e 0x1bac5ef860705a2 0xdd417581ed093e)) (q (w 0x11c23842d18cc2 0x7b41ba82df08aa 0x115624f860705d6 0x17de03680790ea9) (w 0x3e22fdc16b096d 0x3e61ba81ed02aa 0x11c401f80470435 0x7b429884371576)))) (q (q (q (w 0x11c63918c3082ab 0x2d659580b50869 0x2bca16ac2d5112d 0xac43fc4601833a) (w 0x18d61d284b68c53 0x19fc11c886f0169 0x15437f868d0cf2 0x1afc3bc80df01c6)) (q (w 0x2d60b286150d72 0x1f0a31cc5d51945 0x1ae231ecbb102ca 0x134c5cd46418b1e) (w 0x114434186408c87 0x1de43538bbb0bde 0x18543bb87430c86 0x80a320c1650b1e))) (q (q (w 0x98e13185c308c2 0xfae33383eb0769 0xd2a230c375114d 0x17443bc464386c6) (w 0x31ac08c45d182ca 0x19403887548c8b 0x1194228826e80e3 0x1d54036841884df)) (q (w 0x3142708275134a 0x2425086990962 0x13b2036c015079e 0x18d43e444ed85e2) (w 0x73c33b46358fae 0x10d430385a90f8e 0x349410d80cb02b2 0x7ac11a812106c2)))))) (q (q (q (q (q (w 0x340028c1f0b6e 0xbc407e84ed017a 0x30fc00486130cda 0x145408c8635017b) (w 0x2f605e81188b6f 0x2f605e85b70f99 0x19cc0be84b70951 0x2e1413788de8b6f)) (q (w 0x110425b847f1152 0x2f2137c17d0a46 0x37c24740bd8b6e 0x1bfc11c86b90883) (w 0x123e30a87790d1a 0x1ae408d80e300ae 0x18d630a87790d4e 0x2f65d580bd01a5))) (q (q (w 0x33c25e80bf1349 0x1512325c4a101fa 0x2bfc3db854581aa 0x1f0c3e687db074a) (w 0x19ce3068ba68caf 0x29406e89d7097a 0x1de435383dd022a 0x128456584030c2a)) (q (w 0x323c2708da68cef 0xc8619088cd13ae 0x19de32583a50ced 0x229c4eb85450fcd) (w 0x192c32b83210cee 0x143403680150012 0x2f432285150a26 0x81c011406d81a6)))) (q (q (q (w 0x113a011c2ad0692 0xbdc01140bd832e 0x97400a40238012 0x976004835081a7) (w 0x1f5c2fd85150f71 0x1ac217bc7cd0f86 0x7b4172810913e6 0x35406189a48693)) (q (w 0x4241a043518012 0xbde17b87c88683 0x2e5c32bc9d70ce5 0x75c197467786a2) (w 0x128431184f10cc2 0x33c3aa41d78012 0xb7a33ec0bf0cf7 0x19842ba467f83da))) (q (q (w 0x19fc27645758012 0x1f5a33fc2f101fa 0x1f343dc87c30bf6 0xbe42dd82e08bf7) (w 0x7b401588430af6 0x15d4024867f00da 0x5428184a109e2 0x2420185130a1a)) (q (w 0x1a0e25b89228b77 0x16ec47e8bc102d6 0x171c34146858a06 0x1a14230867f0d07) (w 0x145428185bb11fa 0x240f344618806 0x9e20f3c4610682 0xbc40f680cf13e6))))) (q (q (q (q (w 0x140c25082f700da 0xd061fa857a85ef 0x1eda230c40305ee 0x19fc3dc84611456) (w 0x100c28a82f706ea 0x3e4336446183ce 0x11843e682f701f6 0x118600484030a06)) (q (w 0x24ec3a181730695 0x1ddc1b283630dfe 0x18542fa87790ede 0x73c02d45bb8656) (w 0x210429883db0a9a 0x16e004856b1182 0x12dc46185bb1145 0x9bc40e454d82ca))) (q (q (w 0x1bfc3a1854d1762 0x16c30a87790eee 0x143428a84a100da 0x79c31684030a26) (w 0x140c23084b3076e 0x12dc2bd87fa84df 0x15ec3ee454d87ea 0x9bc1fa854d02ca)) (q (w 0x11840f3851513ae 0xbe44d4875484df 0x15ec18d87f088c3 0x22643bc83f50d1a) (w 0x9bc47c84711862 0x46a0f3c1e70a06 0xd24036426f82ca 0xd260f3831b8a06)))) (q (q (q (w 0x79e1a481e70045 0x228c0658c690ff5 0x18543bc868d096e 0x182a1a4c1e70b26) (w 0xeb20b5c16b02be 0xd240b58bb10196 0x5f431e416b8a2a 0x15362fd82330693)) (q (w 0x79c28a850302d6 0x5ac32a854c82d7 0x5ae0f385150a06 0x248c3eb860105f9) (w 0x5ac20184b70a46 0x164c30a87770e86 0x32c3ff454d83ce 0x540eb8bc102be))) (q (q (w 0x1ee22ddc5130a1a 0x15342dd87db1992 0x1f5a2a6c16b0a2a 0x153425b8aff0a5a) (w 0x137626e816a8a5b 0x14743f984cb0891 0x11263fd848507f6 0x57c26b85bf1039)) (q (w 0x128426e84488b77 0x16ec3b7850d0a26 0x1ddc3a1854d0a5a 0x14540f385930c2a) (w 0x893 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8412152194057900466201),(3,16980385985),(4,163),(5,1135043460908785784),(7,11806425149670160539665),(8,15369576601),(9,136354811420792),(10,14631420108),(11,4362502177),(12,1117018615159128116),(13,169328347521029),(14,812186593374793230410540695601),(15,15504023604),(16,67707778903680222342152233),(17,118210452422696),(18,8154397717272777048200),(19,2040039),(20,139104932773974),(21,14765670533),(22,1013416029903364136),(25,8437762201608271202782193664729120),(26,1121506818805407889),(27,262474118556631218402674139167),(28,7674638256168252833927),(30,11806767449630455439392),(32,6494006103054195196039),(33,126454307168284),(34,70126220915305778919956615),(36,139102986428578),(40,119996218102232281767944210),(45,571994192355575046733950689320),(46,61151141169391593008353158916802420753),(50,79723788034088),(52,84121834545192),(53,126454038732824),(54,8486511198433310613544),(55,1121520015763570845),(56,80274080735272),(58,84122438541352),(59,1139532216121892960),(60,110510113595432),(61,84122371432488),(63,110510650499112),(64,110511187370024),(65,37783101282034713646080029),(67,9887819639268466335748),(68,5030552625516973389041000359534712),(72,1139516820946174112),(73,8560081975006121230376),(76,1139537709519003701),(78,515045321926098099812703469702),(79,9335169511662566703157),(81,7564047874164373119029),(82,9297861642869325439029),(84,828750302635163780),(85,10537189489),(86,15101075609),(87,1932092070978363411),(88,111225344855152483705151561),(89,124259512541331),(90,20106723629185686712482752977130741785),(91,139104932347956),(92,9187442423491420258356),(94,4543769842967571968301209161416840),(96,9150296712871999447073),(98,1204276),(100,34155733486834874482688025),(102,6789194542829217570856),(104,69823362190011879207272501),(105,9335097462319832842446),(107,109959283499049),(108,103372308125991633848950806),(109,702645114552483893),(112,1139547059999326328),(115,139103590629591),(116,15385719582238077272117),(118,8781690635959162962118),(120,9150553418602596302968),(121,194072191344669),(123,85838345315539250143535116),(124,1040437627667554344),(125,118210453250183),(128,8486470648991214256169),(130,1585320400450560032),(132,118206560108584),(135,10367633169960086642720),(137,125909182521497),(140,1761484),(143,127008761307271),(148,117657945710616),(149,477898356109135971996419629198),(151,12952928328),(152,102265185853586),(154,1097780),(156,101167016542358),(159,12953264275),(160,4612172464368527114300),(163,15436791929),(164,12953526324),(165,11806208967541325561887),(166,140754468700333),(167,14020088505352482988085),(168,136904230830144),(169,126457260597391),(170,8523427204029648142376),(181,968379481121890377),(182,3579082725447983898646),(185,114859759342582636816474144),(191,69219305189670870863249510),(192,7564070381167729320071),(195,508960088569380881),(198,1139537714418565277),(208,123708011388968),(210,14905446628856040898589),(212,548888),(213,136901949448244),(214,69520798693740735813058613),(215,4612194960922965778464),(216,1139528916714930335),(217,118210453250180),(218,616561844022212776850608267305),(221,4612122911576070422557),(224,111225787599515054718165033),(225,37783101264007120459997213),(227,932355636938809479),(228,93098061459261193252569092),(229,95118829191208),(230,95118829854760),(231,125905692565544),(232,125905154768936),(233,127008962027560),(234,8449478081654073696308),(235,139102650998977),(236,70126147164355527891656745),(237,96718677764131256136867865),(238,1026911433608568873),(239,1026915284114505781),(242,34156213156237183216386080),(243,118205620756520),(244,9298199470572048031877),(245,11208286248),(246,15503515688),(247,127004801294376),(248,968384433152589977),(250,1035923583015108649),(251,1117020816129425449),(252,89464347790445215033270289),(254,34155880939179279103795225),(255,70126220951347221061238981),(256,446499651663900788226638423720145010892808),(257,517249969199440316075822910370519823327278),(258,29319661219451688064376857),(259,846777896961876020),(260,436896997979709465),(261,107599010140683813456879657),(262,123155570753564),(263,128105521225768),(264,138555176222816),(265,6789194543930004275240),(266,8560118009300832780328),(267,105564995715113),(268,8560118003803140194344),(269,8560118003802200670248),(270,9445872501804441862332),(271,633901773158698497433935249461),(272,3910993502291873857566),(274,117658012811350),(275,1044962122311327951),(276,869295894293635207),(277,16711950529),(278,96719710835868969290072105),(279,1585335794820947993),(280,139103389237300),(281,544975689837969433),(282,828756900309024808),(284,11807303351597028188192),(285,1711436584655921197),(286,1153060606720704674),(287,792357794553513398161083990040),(288,4464580475937112850464),(289,4361238033757600764634021211930649),(290,84122774044758),(291,1117018616031264820),(292,279800745413419528413704822792),(300,9445872501804441862304),(301,125906698272808),(302,139103724822721),(304,2292162378419719047767606014713864),(305,284383376397439531876315933385431141361209286267936809),(307,71633024271780577085620256),(308,968382232652865668),(310,5132066190358526275053957432344608),(311,1261061224058265608),(313,46196027622608639522112334557918339078),(314,9298167940976811319452),(316,1040449725516628100),(318,3726571094801937276950),(322,869298643609600052),(324,8154424698183241670709),(329,13577312601638340780073),(330,106114751782952),(331,97318524297256),(333,106114751766568),(334,97318390079528),(336,106114751537192),(337,126458871332960),(338,139101979811892),(339,8523301073000626004081),(340,1049465172316979241),(341,139104932708540),(342,1466420),(343,138555177050236),(346,118207701319704),(347,136904567431369),(348,18135842833758628912242693),(353,12685090868),(354,111229919670200759797424145),(355,140754468765915),(356,828749752677990440),(358,9445602261633315610769),(359,136903559659584),(360,1139537712271081512),(361,309519165960682786820964196377),(362,1139528361589784640),(363,472950223541132554774550478888),(365,15034138720),(369,76168082501811126191595545),(370,12415565864),(371,12416393268),(372,16711622708),(373,12953526312),(376,12416393256),(377,16711622696),(379,7933000777181818060824),(380,14429642884),(381,136902151184436),(382,109960827248721),(383,34155954870281758744846361),(384,136902151184424),(385,8117504253867792105581),(386,136901614051368),(387,136904567095336),(388,1000352269977598010409617891360),(390,136352931709028),(391,1072093857122443868025108275225),(392,117658348363806),(393,7896071240446439505981),(394,257506036793989633953746829320),(395,124258908332187),(396,1878069770600284189),(397,968379481121521704),(400,5111736737525655989895899999117365),(401,18777455026484348793042802607000789000),(406,125354594041884),(407,9445872513899271258322),(409,1387137825308483613),(412,75263933868855918030454837),(413,1117010915222388856),(414,14020088505352818434077),(415,1711473419906539573),(416,118210453282856),(417,123151745187868),(418,1139514621251829812),(419,9335178530957926088861),(420,7932964726392955871257),(421,58488567378209362339718681320772436000),(422,16980353230),(424,118210990497949),(425,139104060407996),(426,4612194975767178092576),(427,139100905906228),(428,13135216812939207835715),(430,7084401006900166230069),(431,34154847921514999659601945),(435,127008023060630),(436,29319402933491865948987414),(437,16644841584),(438,206716306792489),(439,4685801179857093708936137968885800),(440,123709689569481),(443,869299742987010207),(444,554662124778934884375213187168),(446,105014904504479),(447,53198639737299335484858408),(448,112163072237632),(449,123155839189016),(451,4612122911575734722585),(455,154489772843061),(456,1117019159009239113),(461,309519165776233375327597371445),(462,711654513232584737),(463,1040449725517078681),(464,1387177408263987241),(465,1117010918578036856),(466,1008893188150665249),(467,106114013405334),(468,3579082717203525926944),(469,58337681405931762861875240),(470,711654509541597217),(474,1843404),(475,876630),(476,1008892088639037473),(477,262474119257666047147497807878),(478,1153045214430208145),(479,4706086072595375068549585390731317),(480,96723548317088701649068064),(481,37782510824070576615923720),(483,13134644787616005333065),(484,479164098140114835557433659434000066019353),(485,1459208065542299652),(486,136354274615416),(488,617059676382822425),(491,614066016483033818049145970713),(493,125908712800453),(494,112710814769286),(499,141303955112000),(500,87421308928086),(501,123708011421841),(502,139104932577454),(505,136896043286552),(506,118210453102632),(507,8993013784),(509,126035128889807458126962729),(510,563003285842657312),(511,309519165702284251852175548441),(512,229256563433501),(514,4095636594410358423596),(515,842274296932122786),(516,1135044010865295384),(518,117661166936136),(519,4464440851152578519065),(520,136353871921272),(521,136904835899432),(522,136904835670056),(523,8117513234126059266101),(525,37783101264017566357487648),(529,136349710483484),(531,1031430430359044148),(532,2292174755704676234238833057022001),(534,7516782656),(535,1031445275578392782),(536,89464348029149190027550728),(537,11806479192864413949969),(538,4464580475937247166496),(539,128108608659496),(540,128108608430120),(541,500914421643819640010504582637496452988972),(543,11806479219254303629329),(544,29231292883012466368212186667717929857543634468868),(545,138551283908638),(546,2398355979149364109334),(547,14429323294),(548,64985408052961759388409880),(549,37783101282017119312257049),(550,117658214146076),(551,554659404659050867546205044872),(552,1585335794821455904),(554,8560329699376322060328),(555,1031429878052356160),(556,1121513967912951894),(557,8523364146485488844840),(559,1032535088501744182747610972213),(560,968378385838424196),(561,13577312604388730724400),(562,11806479192865621934111),(564,1040437629546577960),(566,1040437627466203176),(567,36573843402994766131363865),(568,4612231016109606182965),(569,104465953792135),(576,11364455386439483572229),(582,1040457422433624104),(583,1349348909755331442425043676255257149361405956),(584,37783101313542317509124113),(587,1139534415548227636),(590,12987016787981905813536),(591,127006546477096),(594,6653244428708837631189820144926745),(595,111225787599526599590420497),(596,126457259958344),(597,41210124707816125652313339872011583513),(598,855785096216633384),(603,544997683828957216),(604,1040449725516685447),(605,13423403159),(608,103366442385460),(609,227055325896730),(610,136353804124263),(611,7932928701998010933398),(612,9445872480361213345844),(620,262472305979671133941301526556),(623,75264081870698852899004457),(624,14832746653),(625,968378385838432296),(629,3579060206902842753046),(630,8486470657790193115176),(635,101165808427144),(642,1134975282261442590),(643,1040455221933154344),(647,85772108619829),(659,138552827412601),(660,1286196),(661,1139537164662710374),(662,64984227353241455438331928),(665,15436906723),(667,11806425149670294986797),(668,16980238529),(670,864795044049289269),(672,1657434621216620641),(673,37783101291044111051563044),(674,14430052509),(675,37783101322569309785497660),(676,1008924527520645172),(677,130568600713360667660787765),(678,7932658464575864774680),(682,136901547049110),(683,9187446938089385304214),(684,139103053660256),(685,10537189508),(686,16711688232),(687,67707778899177174417211488),(688,1040449724912705576),(689,1035951067718557792),(690,16711688244),(695,1564844),(696,136904230830167),(697,7084410015748688412725),(698,16980304065),(701,1286278),(702,1139547610292166844),(705,9334737104521325355032),(707,7932928711893951070340),(709,1040455772629418055),(714,633901773121827541579377868853),(716,1040454673654554720),(717,1008890437224366120),(718,76170886956420413821526212),(719,136902687793192),(721,67707778610913259603623976),(722,118210989990023),(723,136902688047144),(725,16711753768),(726,633893309312767016789217656989),(727,1010265461698437987234662842397),(728,702645114888028213),(729,3568263527607189246879915393821370851401130001),(730,1035946125218201734),(731,8486403060358831415321),(732,32040297616812779986280454),(733,106391301860217944226930717),(734,16711950388),(735,1585329197751697481),(738,138546787024920),(739,9297870665461944557601),(740,15101165727),(741,126458199482470),(742,140752589496480),(743,869295895099048086),(744,13909281920875782987801),(745,307042076661112988414421516332),(747,153825243599987664419887988331581316194313),(750,125358687854692),(751,136350113136736),(752,1013416029232005144),(756,34155881083301065054822429),(757,4103507276490550193379988303330092996650025004),(759,1585329197751590944),(760,131407076245678),(761,1013420427614298152),(763,110510717607976),(769,16712007732),(784,1139537714083274914),(786,1153060608466002139),(787,89467041307831544928583705),(788,842267699459571776),(792,1711436585126076507),(793,136901613322264),(794,164715443085367609833557971255117012525081),(796,1139536614907412685),(797,4169256927623043686432),(799,169333179768885),(800,2535600816102031415762283099578393),(801,3925101313739088660782903041346037108388921375),(802,16980304073),(804,209465354231861),(805,118210990194841),(806,1387177408263913501),(808,544751954487240799467821211788),(810,1253428),(811,532374366708186513485830094901),(821,14362288240),(822,1035946125218226310),(824,7933036810931808010375),(825,7932996253790981652508),(826,3481897),(827,5111736737525471513447963111784501),(828,1787965337157812228),(829,10268852358),(830,1253510),(832,3318039),(833,76168156491464251427004489),(835,16712007833),(836,37783101241484723941089312),(837,3514653),(838,3547445),(839,391851652635893782),(840,3318025),(843,1135012671898640540),(844,1089588),(845,12953116724),(846,468429891147571241),(848,3449113),(850,3514649),(851,3547417),(852,77682670870709529645228064),(853,3416349),(854,10268573748),(857,34156139369260885760745489),(858,3252517),(859,247607956756593339174915981316),(860,544992731664162838),(861,69822882358438749249249304),(863,544992731664162824),(864,89464347812963213304201221),(867,4612172460517484830749),(869,16779067539),(870,3547433),(871,136903560536150),(872,307041169708493860410606764060),(873,1783483730447679532),(874,117658012532764),(875,1819512527466643500),(876,1842030525603495980),(881,136353804386328),(882,4612194980714644938793),(887,981902380337037398),(889,15089828501747556081668),(895,3547457),(896,1040442025512673415),(897,8265109703064537825376),(898,31435650338658765123092488),(899,3252549),(902,279808000370424893023302664236),(903,14942322109752514502662),(906,13614165544744260255752),(907,3481929),(908,3514697),(911,14610298737421724516418),(912,3318109),(913,207266330976309),(915,4612194980714175078429),(916,2398355985746635202568),(922,1153045213423935648),(929,3514721),(932,3416421),(934,3481957),(938,9798992004),(943,202862043013128),(946,3481969),(953,196264973246472),(958,968378385436033159),(966,34155733401262084791279648),(968,711654512695975969),(971,169331569106985),(975,1711436585125765173),(976,1387164214594281513),(983,96718677692073663508422681),(989,139103523578066),(994,563003284097843229),(995,1134992872366907445),(1002,14610330271413866733609),(1008,1878056573977665577),(1012,16980582553),(1013,1117012568181407864),(1043,16711950489),(1045,169331569106949),(1047,1878060425221546020),(1049,1116976830361927800),(1050,123155571064928),(1054,1153045213155139729),(1059,563003285909930044),(1060,309519165702428384634585186336),(1063,136354877866071),(1064,16643915863),(1065,16644882519),(1067,139103389237426),(1072,15101165703),(1079,14610298723676822274079),(1085,62870046294216368882516103),(1097,126457259679816),(1111,77378373727307818400473245),(1119,4464548955136492544025),(1120,125357748330601),(1124,1116972980930379896),(1140,869298643609600157),(1172,626473226892776309469433274421),(1177,1013430876397641888),(1179,4169401032363879874577),(1180,3383639),(1181,3416445),(1182,37783101264009320020279328),(1187,140754468831452),(1189,1540278906014392345),(1190,833250051756654632),(1191,139104932954332),(1192,118211594215559),(1195,9150310206077084893214),(1198,141303955292224),(1202,16980582632),(1206,141295566651456),(1207,101166211129494),(1208,101167016435862),(1209,8596867351469420511256),(1211,101709120864280),(1214,29319845686888028388589600),(1216,29319402897474615681351712),(1223,1117018059967373385),(1227,1139548159443697773),(1231,262470492037476332793191841836),(1234,7933005284632488460420),(1239,864777999537676313),(1241,869296994543485073),(1243,77378373727300121617735825),(1244,3416373),(1247,1026904286045216792),(1249,2398346974700163596320),(1250,139104932921528),(1251,15089914069593136472110),(1255,16980385980),(1257,3449161),(1259,68725986730013),(1261,169882935853116),(1262,563000534983155748),(1264,34155880939183128199897120),(1265,21542436917),(1269,2892105),(1271,126454306889756),(1272,2629929),(1273,118209849376915),(1274,2398346971950310694934),(1276,711652310518341665),(1277,563003283292323869),(1278,3579082721600297238553),(1279,2150098845719631791801134525636612),(1280,257520848017045989606123896840),(1281,31435650338658765257310216),(1284,279807093712985176152765308945),(1286,28723085365),(1289,126458199769116),(1291,104464745939091),(1292,13134545706772720951337),(1294,9445872512797410558072),(1295,14647012049144898576388),(1296,1715924790516776992),(1298,1153060608801079458),(1299,12987016787981905764384),(1302,14352044306644888551455),(1303,138000387637410),(1304,176480005750844),(1306,3579060201952221798408),(1310,16711688376),(1312,1044962122311213191),(1314,1026930674592751688),(1316,153941761589273),(1320,99136086609449551411879961),(1322,16711688345),(1323,99136086640987943144570948),(1324,34155954870289455863037974),(1325,34156213174255431157678112),(1328,141303955292272),(1344,96718234826099057001496593),(1348,140754468847806),(1352,27984887861),(1354,436893148347015200),(1355,7084252354570109820981),(1356,16980582593),(1361,270245116848054294),(1365,4464621025926817783833),(1366,13614165527149926465544),(1367,89464679944432381115809817),(1371,2150128559605231334346751075393563),(1372,136904298733752),(1373,1044962122512515238),(1376,69823804902881143901438114),(1379,14430027923),(1380,14430027926),(1381,118211594494087),(1385,136904567234744),(1387,138553901154391),(1392,15680241429891399876656),(1401,139101174235289),(1407,563003283292291101),(1408,77380587633862830483800224),(1411,125352446599209),(1413,153941761531912),(1417,79169199677481),(1418,1445724207446794300),(1427,2535581005434108737882547498123296),(1430,9298059818841827450941),(1432,109959283810345),(1435,1878069771674361916),(1436,1661896989560578108),(1438,123159664599136),(1440,106389641527147772022104089),(1442,4169401049957139742745),(1444,99136086640987943144554504),(1447,436893146467737608),(1449,123314603042287727034376258),(1450,1139540462862303411),(1451,2398355985746635202582),(1452,11806425149670160670752),(1453,1657386792460812336),(1456,9150454357554480742416),(1457,139104932921569),(1458,1117018059497611305),(1461,1261061224729354257),(1463,101166211129497),(1474,118210922348574),(1480,911158024905821670478988050469),(1481,31133418915280303409061913),(1483,138553901154425),(1492,869283249304879120),(1499,257506036793998641153001570312),(1501,1261030437799796741),(1506,8560302670631463428232),(1516,279807093676109723846278717476),(1525,1585320400047513617),(1526,139104932864184),(1527,16711950520),(1533,37782916796576829731733536),(1536,1585320400517603359),(1544,16980123805),(1546,9150485859658302169097),(1550,14765711556),(1554,4612194980714980483113),(1555,3578961117264337903638),(1556,84121028665405),(1560,206716307120201),(1567,126457259958377),(1571,118211594543254),(1573,34155991781773307946410001),(1574,196266852524068),(1575,563000535318700068),(1576,1585320401322909727),(1579,16712007905),(1582,130307430326444),(1588,169329153187869),(1589,139102650998985),(1592,633901772974145470159763210264),(1593,1116980128896811128),(1600,111225344864159681416273961),(1601,15435751491),(1603,1585320400047562769),(1606,9335174003718261850271),(1607,125908847091913),(1608,14430101654),(1610,16980582584),(1615,15975389310328519335968),(1616,4612122918173140230176),(1618,16980476129),(1624,563003284097597469),(1629,30528955852333008499712022),(1634,11806208975238309601309),(1639,1261023840260202504),(1643,17181909185),(1644,1585320401322631193),(1650,1035941177416278183),(1651,1153045214430617760),(1653,16980492481),(1655,2040001),(1656,105016045478050),(1658,139104932823228),(1660,139103322169477),(1662,17181909145),(1666,11806353092076257017881),(1669,238045945315336),(1670,1126036812013772990),(1680,981896882443313287),(1683,12987016787981905428497),(1686,4169292959169311350801),(1691,11806425149670294814737),(1692,11806425167262682431505),(1693,62569327548896197049720968),(1694,508960088569397265),(1695,11806425149670160703520),(1702,1139536612759691426),(1704,140754468593854),(1708,126457259827241),(1709,77380587377133458239512721),(1710,140754200338633),(1713,1035937878343753792),(1719,140754199379992),(1720,8486204919017993150497),(1725,9445872513899338244253),(1726,126456722808896),(1727,10330361346455935041543),(1728,3579028678406379479065),(1729,5756068777312087449624),(1730,9445872513899271258321),(1731,4464621008333759127584),(1741,138001461330070),(1742,11806208965891655467037),(1749,169329153237045),(1751,229254952820777),(1753,1139516819200262172),(1759,1044949476249731207),(1762,1040435979473903751),(1763,89464680084040120937947153),(1765,126458870366295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12140e085eb0575 0x143421741c18c7e 0x14b42dd87b709c2 0x112428985150a9a) (w 0x164c30a87770e86 0x1e5c3e744dd83ce 0x1de4346844909ba 0x11260f385930c2a)) (q (w 0x5c40b28db30b8d 0x4c226ec10d0466 0x117c18e8143062e 0x30c0e088170a62) (w 0x98c40a41c18942 0x14741e284cd0382 0x2d2404684e11752 0x1e4c3ee848514a2))) (q (q (w 0x13742e889d7103a 0x1504224805f17d6 0x24ec38c87430eca 0x1ddc3ba86cd0d1a) (w 0x185406b87790ede 0x143400a843d0a2a 0x79c2c984030a26 0x1a6c1fb40d782d6)) (q (w 0x8cc0e0c0d702d6 0x14a43ee426383ce 0x1a0c117826302ca 0x70430a87770e86) (w 0x5ac06b8655054a 0x144c28680150a2a 0x83206bc1e70b26 0x2d6447c416b8652)))) (q (q (q (w 0x1de437f889902d6 0x79c2c986550c2a 0x12f20e0c50301ae 0x1664031802502a6) (w 0x20d413a819d0e06 0x12c43d380cf0196 0xfec47883db00ba 0x184c0eb88fd11f2)) (q (w 0x1b343b784030942 0x1d943bb87190ef2 0x5432a86150eea 0x79c2c985130a1a) (w 0x1fc2012c50301ae 0x22640e0815d0706 0x35c40987cd004a 0x8cc012c5150a06))) (q (q (w 0x189c020406383ce 0xc740a1404183c2 0x1df415882bb0262 0x15ec06183750082) (w 0x5404684f30a2a 0x140c47c85130a1a 0x58444c87f10f4e 0x18c0ac816302b6)) (q (w 0x1a3436685151026 0x164c01286150ef2 0x10628180d703ce 0x104031815b0685) (w 0x140c06b8813004a 0x31ac3e440258a2a 0x2fc3aa40418fb6 0x10425c802b00c7))))) (q (q (q (q (w 0x2d4c14840d78942 0xd9451686d90dba 0x5cc2d98241086a 0x1de437f832b08ca) (w 0x1d0c228876f1276 0x1f0a098c6150eee 0x4c43f381438196 0x132c06b8aff067e)) (q (w 0x24ec3a1851f0a46 0x1b430a876f0eee 0x143400a843d0a06 0x35e0d480250a26) (w 0x32c3e48acb07b9 0x144c28680150942 0x2aea0a9c009004a 0x15841f789bf03da))) (q (q (w 0x15ac281806d05ee 0x192c3dc40d781ae 0x9428a80d7170a 0x3ec33e40d78012) (w 0x1e422d806a81f7 0x25dc1fa837508c2 0x35c07d87c90712 0x234a035c009004a)) (q (w 0x236c25889e107b2 0x237c3f684f10652 0xe7c5cb40d7912a 0x128406580d718d6) (w 0x94289850d002a 0x12f457f867281af 0x35c01284a101fa 0x12841cf40d78196)))) (q (q (q (w 0x6a61958a9682e7 0x8fc3db83190ded 0xcac3e48c6b02a6 0x1ac06b80410f86) (w 0x144c2868015004a 0x237c0b98b9681af 0x5406b81d7004a 0x11820a9c5130a1a)) (q (w 0x12e41ba82ed019e 0x94250860d11aa 0x1b9457f87f28383 0x10a0ebc0110196) (w 0x32c0b981d7066e 0x54c012812f0382 0x1eda021c0d700d6 0x1aec17c89fb01aa))) (q (q (w 0x1ac30687d106ce 0x144c28680150082 0x10601280430f92 0xeb43f3815f1011) (w 0x12641a884188087 0x32c3f6406b80fe 0x35e0128b8502be 0xfc404e808b00c5)) (q (w 0x1e4403e84990832 0x145406b83cf0196 0x564289850d002a 0x106401d875480c7) (w 0x30c06a807d9592 0x1e3c3db849906a2 0x1f240b4815f079e 0x145402080630f72)))))) (q (q (q (q (q (w 0x94289850d002a 0x269413a86708083 0x314258852907ee 0x1f2434c8c6b079e) (w 0x140c25080410caa 0x94289850d002a 0x16c61f40418012 0x16e28685130942)) (q (w 0x9a4031ca1704f1 0x124258802b03da 0x132c09888df0b6e 0x1ddc3a1851f0a46) (w 0x5421e84a10c2a 0x2e1402085130a1a 0x2401288d71152 0x22e012889500b6))) (q (q (w 0x1ae406e836700d9 0x16c206bc5030082 0x1074022807907ba 0x241e783ef06ce) (w 0x1e62b58321008b 0x540458c6b01ae 0x10408685130a1a 0x235c45480b48117)) (q (w 0x945c288951662 0x29445340d78082 0x37425e83510cae 0x10401284a10d72) (w 0x5404580d718d6 0x762052c5130a1a 0x2c1c190853103d2 0x143400a83cf18d6)))) (q (q (q (w 0x294098c56b0a26 0x272045c08b01ae 0x65c046804d0072 0x237c4eb87ed04de) (w 0x145417e82a10aea 0x22c289850d002a 0x1de43538025170a 0x1ddc3a1852308f2)) (q (w 0xe602d86150082 0x3741b386770979 0x10401284a10d72 0x5401c804d98d6) (w 0x31ac03c85130a1a 0x144c28680150072 0x12a201cc041021a 0x4bc32088df04ba))) (q (q (w 0x22a45c280390116 0x16e020802511ae 0x144c2868015009a 0xe601c805b0262) (w 0xd441ee84990ce1 0x2e143ee8793079e 0x14540b8817b02ca 0x24289850d002a)) (q (w 0x13401c831a809b 0xe401180250082 0x8e0128041009a 0x287c38f847f11b5) (w 0x1fb435c8bbb099e 0x1d0c28f85230a52 0x18543bc87770d4e 0x22a45c28015087a))))) (q (q (q (q (w 0x13401c802311ae 0x144c28680250082 0x1f2011c0231662 0x3142948275134a) (w 0x1a6463583cf0962 0x10402680390046 0x143400a85030942 0x8e00480250a26)) (q (w 0x140c012864b11a1 0x11201cc0090046 0xf442d140418872 0x1f34020806d0712) (w 0x144c28680150072 0x140c012802311a2 0x158c1bc80448083 0x5447c80410ad6))) (q (q (w 0x8c46885130a1a 0x82020c503004a 0x323c2798a910656 0x23e2010cc6b11fa) (w 0x1dbc01088f107f6 0x234463588fd0c2a 0x144c2868015004a 0x23e2010c5030046)) (q (w 0x8c28180210b1e 0x1fc403587a68043 0x1161e7815b02c2 0x10402280390f99) (w 0x144c28680150042 0x8c46885151026 0x23442a48503004a 0x8628180250046)))) (q (q (q (w 0xfb41a985db0821 0x8e00482350446 0x9617982f10fb1 0x2411a835b0045) (w 0x1bfc34682388047 0x30542438b4e8073 0x34fa020c8dd0f66 0xc241b28a2d138e)) (q (w 0x1162f787470dfe 0x11402dc515103d 0x248439887370e42 0x246406587d902fa) (w 0x4cc31686d109b6 0x1042022c8c71232 0x24a022c045087a 0x1b2c42b82cb00e2))) (q (q (w 0x16a4299823503be 0x24a413b85d50bb6 0x243118393072e 0xd1c135809280d7) (w 0xf7c2e081b70096 0x2452b853b0a7e 0xaf41c58b908097 0x1d54165804b0576)) (q (w 0x14cc365885700e2 0x121431189070b52 0x113a025c92111ba 0x4f414b809700ca) (w 0x17541a983470af6 0x1ac1b080230096 0x146c21580d505f2 0x32c3ec817d0942))))))) (q (q (q (q (q (q (w 0x104400486450c46 0x1d243a3868d0dfe 0x1d9439f89d30e7a 0x237424285230e82) (w 0x5f432280411242 0x99a011c0cb0fb2 0xc7c494827f080a 0x188c1c983970a6e)) (q (w 0x10629187470dfe 0x3540f682f900c5 0x8c2a9804106c2 0x32c3ec817d0942) (w 0x248432288dd090a 0x14c411380d28047 0x8c2b5898f0722 0x23740228425097e))) (q (q (w 0x8e49084cb0c8a 0x307408c8453129d 0x452011c4cb0046 0x1a9c01c8cc513fe) (w 0x207c3a380570dfe 0x246428a8523169e 0x31a2020c177118e 0x194c27640458d1a)) (q (w 0x1d541ed84b9065e 0x3c405f850d188e 0x12c401586450c46 0x1043ec404b8942) (w 0x191446e84850096 0x2372020c9210ffa 0x24441c8856d061a 0x2fc25c87548097)))) (q (q (q (w 0x132c02040638942 0x176c2b940418046 0x33d432e8119043e 0x2ca032c027129e) (w 0x102035c0150a66 0xe24265802300ca 0x10606587d88047 0x1c7c5ab80df00a1)) (q (w 0x1bf43508743020a 0x5f419587af0df2 0x2c4383801c80a3 0xa1c214886f07c6) (w 0x1bfc4e987650732 0xd8c3a3873f0e82 0x12141958a94803b 0x104036c17d1242))) (q (q (w 0x135c3fe83a311ba 0x1552011c023124a 0x16d203cc2f305f2 0x9c17c807903d6) (w 0x46203ec4a10056 0x307403e808b879e 0x74291407d8996 0x15dc242832b00a2)) (q (w 0x24e209861a803b 0x27fa011c07d0045 0x11ec35383691776 0x5f4321899f0e8e) (w 0x146028836306ca 0x14414081b91385 0x5f446389190656 0xe8c02088dd00b6))))) (q (q (q (q (w 0x230c02840418ffa 0x17c5a283c30372 0x313450c405182fa 0xf6c469807d837e) (w 0x14446a850d0a26 0x9c19584b3076e 0xe3c08d4051878a 0x3074028880f00be)) (q (w 0x1334020851502fa 0x132c01184d709a6 0x1440458c1c80a3 0x32c3e840518996) (w 0xcb43e740978fea 0x2961ec8118813b 0xf1404b807d013a 0x144013832b183a))) (q (q (w 0x135c26984cd0082 0x2372020c0230996 0x5f43228921168a 0x14602089250046) (w 0x17fc64085e50ba5 0x1bec4dc87650666 0xa2c2428b590dee 0x2762bf81770652)) (q (w 0x4c46e88c71242 0xca41e2807d120e 0x133c48880cb0ffa 0x1ff4258806309aa) (w 0x132c25080cb0056 0x1443ec80410046 0x1f44065806480a3 0x121401383891b02)))) (q (q (q (w 0x19746bd811880c7 0xbd426340b18c46 0x132c03188d48167 0x243c02089130046) (w 0x244c3228051004e 0x18e02880270082 0x1f6c17f808b11bd 0x34e4918c1d0196)) (q (w 0x188c32e80b1065d 0x132c06980b18942 0x2741e988de81a7 0x133c0bb89e11212) (w 0x1ffc3e38c1d09aa 0x34c26588cb1246 0x132c1c48064813b 0x10401180d3013a))) (q (q (w 0x2ca011c06300a2 0x14ac479404181fa 0x18e26580b080a3 0x140c108808b0abd) (w 0x8c2658063183a 0x9c006810080c7 0x125424d8014801b 0x323c1e7806a8117)) (q (w 0x16c406d85b5188e 0x128460e802b0a1e 0x18c265806b804e 0x1f405288f080c7) (w 0xf140b5802711e6 0x18c2818c1d0b36 0x23ea031c0230996 0x8e01180630a06)))))) (q (q (q (q (q (w 0xe6408a85d70235 0x18e37b869f0726 0x1e450c805f0ee5 0x254444d83cf112a) (w 0xf143aa83db002a 0x30c1a4850d0a26 0x128460e802b00d6 0x33bc01384cb113a)) (q (w 0x15ac34e87ce80d7 0x144c1e2861907b6 0x30742ae86650a1a 0x8c265806b0f86) (w 0x2292035c02302a2 0x1f603580230aea 0x1ff204ec5e301d9 0x1f449284d701aa))) (q (q (w 0x1182052c06b11f6 0x29417583f506ea 0x2960358023114a 0x145440f81651689) (w 0x13452440b19242 0x2d941fd8ac90d3e 0x23740058351120e 0x1ff449289210162)) (q (w 0x1f64052892509ae 0x13603588fb00fa 0x1ae27d8501085d 0x241a016c0090059) (w 0x1d7c2fe407d8dca 0x17c146848902c2 0x19d438b8200814b 0x5842f1811b0d46)))) (q (q (q (w 0x17c1468489014a 0x140c02640a58b22 0x128401581b2809b 0x8c452804d0996) (w 0x2c626b84228057 0x1f9c26b8065114d 0x295401188990996 0x134065804d0056)) (q (w 0x106c46e40238a06 0x241c2e186c68057 0x5c4011802b0026 0x1ff42ba8925066e) (w 0xae49088fb0fb2 0xaa026c6310875 0x1914492402b8682 0x1454220881e80cb))) (q (q (w 0xe408d803100ae 0x1bfc353817d02da 0x24842428b410e8e 0x231c47d88a511ba) (w 0x152a01cc0231232 0x241c3228925061e 0x248448c80230026 0xe8c3fe40578fb2)) (q (w 0xac452803900ae 0x5f4650402b8fb2 0x15e06488dc8073 0x4c483872700c9) (w 0x8c3fe817100ae 0x248401588fb0fb2 0x26c270865080cb 0x26e004812b0142))))) (q (q (q (q (w 0x16a02bc02300ad 0x23ec3ec805702ca 0x1941d189210056 0x15e4ed864c8057) (w 0xdda015c5030055 0x24457405b8012 0x2860048a2e80cb 0x23a2059c0090509)) (q (w 0x241a240c98012 0x35e00484c881a7 0x24206dc0091365 0x244db40918012) (w 0x3b60048a2481bf 0xdf2078c0091581 0x246ad41018012 0x4660048d4c820b))) (q (q (w 0x632097c0090c41 0x2464641318012 0x2de00480b682a7 0x109a0adc0090599) (w 0x24095416b8012 0x5ce0048cf08257 0xefa0c6c0090361 0x2402441978012)) (q (w 0x6c6004823c8093 0x16b20d9c0090b0d 0x2416b41c18012 0x77e004845a83af) (w 0xb420f3c00906dd 0x2411a41e98012 0x83600484068403 0x192a07cc00901f1)))) (q (q (q (w 0x144c1a640098012 0x2fc03a4223865e 0x229407d802a817f 0xa740e780cc81f7) (w 0x2a410d81a70b52 0x19b4067806903d6 0x80428a82f101fa 0xe2401580fd05e2)) (q (w 0xa2c4be406981f6 0x5dc01180690153 0x121407d87fd0652 0x1a647d892111ba) (w 0x15a2113c3f90cf5 0xb7430382270cb2 0xbc40f689f305be 0x1a4015822781fa))) (q (q (w 0x8c46e84850152 0x1ff419481771242 0xac00488fb01f6 0x16c1d740098a06) (w 0x48405d807480b7 0x24065802a80d3 0xae0b48d268013 0x1940c1829b00b5)) (q (w 0x9ec0f18aac80b7 0x199404940a98526 0x104c30c40938602 0x188c25082228177) (w 0x48632e80bb01f7 0xbcc18341698012 0x22111c00903c7 0xf1c026422f8aba)))))))) (q (q (q (q (q (q (q (w 0xcd43a4893b0eca 0x212439e8741064a 0x1362e18485144e 0x229c6b1889b0692) (w 0x8d60138891113a 0x16d4672800500f1 0x5b406e8ac91922 0x8d40be8485004e)) (q (w 0x240118223045e 0xe4451400582d2 0x5a400289230aba 0x27e2002c0090046) (w 0x9418340398a2a 0x53a012c0050012 0x170c2ae87c30c92 0x5a43ed80250f9e))) (q (q (w 0x2401180050fae 0x1a9c3a3851c800b 0x14340734025890a 0x1e4154896480f3) (w 0x27ac28e414f804e 0x121456483df14a2 0x9602f80251616 0x944fe8165088d)) (q (w 0x307427981ac804b 0x2b2464883db002a 0x6ba0b4c0270a1a 0x33bc08387c3074a) (w 0x1f6c28d81690fae 0x18ca083c025029e 0xaa43e7861f184a 0x9c0a787db020e)))) (q (q (q (w 0x8c00280250fae 0x10f427c40058012 0x138c385857b0796 0xd8413f86d905e6) (w 0x1a343d783990c7e 0x7143c58c1d0dfe 0xe6c2a18637078a 0xd540f188d3148a)) (q (w 0x157444a817d0656 0x235446b87c90a36 0x237c46d80270a1a 0x1400480230242) (w 0x940a78008804b 0x5f41958688820f 0x236c3e48cef112a 0x14012810711be))) (q (q (w 0x3ea002c0090046 0x24286865d01ce 0x14540318812804b 0x157c19583b91522) (w 0x2410888b11132 0x39e1798bee80c7 0x157425983b700c6 0x960048005004a)) (q (w 0x1401280e70f99 0x39c47c40258012 0x960028009004a 0x14012850311a1) (w 0x1ac2728014804b 0x33bc031406b8a02 0x53c3e688f911ea 0x23440048005004a))))) (q (q (q (q (w 0x155a002c0050a06 0x1400484a101fa 0x1ffc0c88040800b 0x1fc5e240258f6a) (w 0x16ac0024041878a 0x11ac6df40638012 0x229a03fc4e10af6 0x2a6444d410785de)) (q (w 0x168403f41219212 0x227203fcc8f07a6 0x287c6bf414f8456 0x1f544cf80850cf2) (w 0x1c32042c27b0506 0x17042ff85f90906 0x15e40db81b90aa2 0x48c04289dd02d3))) (q (q (w 0x3dc09b8125024e 0x1cf43b0868b093a 0x20242008a0d0d3e 0x1fc28a87e70352) (w 0x22442d0834907a6 0xf9c4ae8665113e 0x216201842d1aba 0x12840d48acb0155)) (q (w 0x33bc44d88a70dca 0x100c2168645010a 0x48e32287da810b 0x5420b6ccef0f85) (w 0x5b404281ad8a06 0x4940938168810b 0x26e43b281370582 0xa2c37b86fb0d56)))) (q (q (q (w 0x232c3ff88210782 0x1f1c01389131246 0x1a4c02a8086824b 0x51451681110a42) (w 0x3dc09b8d9d0866 0x1a2c3a186f70f8a 0x2a443fd881d0d4a 0x1f1c092863b141a)) (q (w 0x16841e9807f0a2a 0x5f46ae86a90cba 0x2ac3ff4055810a 0x21e491890903fa) (w 0x15e19581bf00ad 0x241402b85450ff5 0x19145658087035e 0x21402a817d0942))) (q (q (w 0x23e40da88f080ab 0x1fc1dc40578a06 0x23e4108832b0c76 0x2146ae82b70cba) (w 0x15c108407f80aa 0x15603f80550c8a 0x102419580390c75 0x1f5c6ae865d0b42)) (q (w 0x48a01cc08500aa 0x1f5c01c87cf184a 0x15415a808500aa 0x24002802300c6) (w 0x295420184568073 0x257407d88a680ab 0x6443ce405794aa 0x1cf431b81a90056)))))) (q (q (q (q (q (w 0x170c0df8579105e 0x2264105874d0f0e 0x14540f88bef1012 0x15444d805705ea) (w 0x434201842d07e6 0xe2015c59f14aa 0x244a02ac0050022 0x243c47f8c250c8a)) (q (w 0x95409c4057804e 0x2f6456585c10c12 0x122c0ee8755042e 0x94063813b0322) (w 0x278418e83290f8e 0x5640d78909037e 0xbd40f8800d192a 0xac02b8a5501fa))) (q (q (w 0x209c47840258b3e 0x30943f4821080af 0xac2cf802500ae 0x32546278922804b) (w 0x167c0df802b05ea 0xe402a8025120a 0x160048023000a 0x1eca004c0a30029)) (q (w 0x255c0d18023814a 0x296a012c8fb114a 0x251c2e08ceb0bc6 0x30443fe81710996) (w 0x237400388fb090a 0x207c17581048057 0x305402f89391296 0xac5138a010e76)))) (q (q (q (w 0x23ec1f28171090a 0x1c488804b0ffa 0x24944b680991822 0x2374452892111da) (w 0x272015c7d9000a 0x241c2bd8547008e 0xbac303843705be 0x24840f6849f08aa)) (q (w 0x28a01cc37511ba 0x47c6e287eb07b6 0x35428880c30eaa 0x814483881f0a62) (w 0x135c3fe80390dca 0x1f6400288ed090a 0xe61ba88dd1242 0x24cc40f808b0045))) (q (q (w 0x241c29880250a16 0x23ec27e85070dca 0x1f6446e89210072 0x8e45284cb0056) (w 0x30541e2817b0e09 0x15ac1d584b10f66 0x127c22a82eb0c12 0x15a2012c37511ba)) (q (w 0xec405e864f007e 0x371409585170c0e 0x2ac04a8c7303e6 0x60c1ba892101aa) (w 0xe435987b28073 0x942c88205103e 0x2484476851b090a 0x132c3ec800511ba))))) (q (q (q (q (w 0xcdc3fe862f063a 0xf8423e87148073 0x164413b84d908c6 0x66c1d8843d00be) (w 0x23ec33383b5005a 0xcdc31787fd0072 0x231c1ba8023063a 0x229449088ed1232)) (q (w 0xac3ec800511ba 0x17c68540399222 0x196c3158b60807f 0x17e42ff85e30912) (w 0x207c072803f0ed6 0x16441d882770a16 0x8c016831d0c5e 0x1ff4333819b06ea))) (q (q (w 0xe426684d111f6 0x2374452892111da 0x244401587d9000a 0x23b428583d68047) (w 0xfac3d94039800a 0x39455181610097 0x15ea02ac00511da 0x121442340578206)) (q (w 0x207a03fc92100c7 0xe43fe850b00aa 0x1f6446e807f11f6 0x13842c584a48073) (w 0x94303856b0756 0x7b424f845505d6 0x248446e848506ea 0x294425a8116804b)))) (q (q (q (w 0x1a9c4e9802500be 0x121428e87470e7e 0x237449088ed11f6 0x1ff418e87d9000a) (w 0x12a012c039066e 0x1a8c483867500ba 0x164402f811704fa 0x1c6c3b588dd1242)) (q (w 0x142c40f80e5007e 0xcdc3fe8025005a 0x1446e88ed0072 0xac45289110fb2) (w 0x1426240238046 0x23b43088022804b 0xa9c3d94023800a 0xae5b281bf1412))) (q (q (w 0xb617585f703cd 0x22943ec80c30056 0x8c00589070b86 0x249426b87fd1242) (w 0x1447689110132 0x127c159802c8057 0x13c13d8314805b 0x296a01cc3bb133e)) (q (w 0x1a3c01c846708fe 0xac40f80e502ca 0x246446384cd09a6 0x2d942e187d90806) (w 0x1b9419a8325037e 0x8c005802d120e 0x2644928921114a 0xae00288ed1222))))))) (q (q (q (q (q (q (w 0x1ecc66c82a7103d 0x20bc50487fd0e7a 0x2d940df802b0e4e 0x2c48385c3005a) (w 0x249401188a50fb2 0x1447689110132 0x312c3d9402b9242 0x141c0d1890716ca)) (q (w 0x24843ec85cd0016 0x23b448880990046 0xac47d8667000a 0x176422e400b914a) (w 0x18440054023811e 0x2372005c00511da 0x23b404c892500da 0xae3ec800b000a))) (q (q (w 0xe6492832b184d 0x207c01fc7010af5 0x61c3d9803901ca 0x1f6419584d70ffa) (w 0x144768099124a 0x244401589210016 0x207c06180888073 0xe643fe8c5104ee)) (q (w 0x1ecc37f80450e86 0x11e4245878b0f12 0x170c01c8bfb0c6e 0xcac0158013120e) (w 0x24844888099124a 0x2c0be800511da 0x27a012c0250fb2 0x942ef402b800a)))) (q (q (q (w 0xe602f8248804b 0x1f6401280c11545 0x2c01589250656 0x394012881e8017) (w 0x143ec88ed0016 0x960728cba8017 0x2c52c80f91221 0x237400288ed114a)) (q (w 0x1e8408c89068057 0x4bc34680e11aa2 0x296429189110e8e 0x2494452802b0cc2) (w 0x2374242800511da 0xbb4005402b9242 0x24944528091114a 0x1462015c02b02b2))) (q (q (w 0x2bcc29c82c70312 0x2c015801312da 0x1449288a50a36 0x16c14a80c88057) (w 0x2c428e404b80ca 0x244406c89390e76 0x248446e84850016 0x32c0054055800a)) (q (w 0x2c07c805480b7 0x288202ac02b114a 0x1ecc26b833d0916 0x5640c9819d0ffa) (w 0x241c2e184f70016 0x154040800b0026 0x253401588a51242 0x2c403140558016))))) (q (q (q (q (w 0xac005892111ba 0x174009807c80bb 0xae02a802b1242 0x4fc42781f30cf5) (w 0x2c00288ed074e 0xae01580dd114a 0xac18e896d1439 0x1ff202ac8a5124a)) (q (w 0xac02a833700b6 0x1563c689208057 0x3d417880cf0591 0x2374005805500b7) (w 0x176015832902ee 0x23741c88155131d 0x9dc0f240639242 0x7342b482130bc6))) (q (q (w 0x20cc25d80f100ea 0xb7c30382b10566 0x131448881ed05b2 0x121400582f100c6) (w 0xac0bb892111ba 0x93c1094065800a 0x1ecc23b807b014e 0x2a0407083cd04ee)) (q (w 0xd842b780491302 0x241c041892500ca 0x131448881ed02aa 0x121460087470dfe) (w 0xca40bb88dd1242 0xac02e881f05e2 0xca402a800b000a 0x108c46e802b02ee)))) (q (q (q (w 0x9345aa40498016 0x7ac06682dd04a2 0x20cc100867d053a 0x71a02ac2f1019e) (w 0x154070867d095e 0x15406581a680ab 0x20417884f700b6 0x2d4c55b84c280ab)) (q (w 0x14841b286d90906 0x1d0c6628465093a 0x1e2c3bf87890dfe 0x108c26b833d06aa) (w 0x16c40f8919118e 0x20417884f702b2 0xe2402a89250b86 0x2484005851b0056))) (q (q (w 0x1560248013120e 0x241c02a85e90845 0x124015800b0026 0x199c2e640139242) (w 0x62c05f84f68057 0xb14652404985e2 0xbc437d876500c6 0x68445288dd1242)) (q (w 0x2c00988fb000a 0xd740f6820c80ab 0x197c4e7821f029a 0x139c02a8a8106c2) (w 0x574194892105e2 0x2294024881f0ffa 0x4c47d800b0342 0x102c02986b680ab)))))) (q (q (q (q (q (w 0x26e44e980af057e 0xf1437b86f90dfa 0x181c1b0854f1502 0x84c16e82df0496) (w 0x8dc0e7802f03d6 0xca417882010cfa 0x47429a848902ba 0x231c0aa891107ca)) (q (w 0x67c3d9806311ba 0x207c476892109ee 0x23ec0d088a50092 0x1400582f10026) (w 0x241c59c84a68093 0x1ecc02a89250092 0x248417884f7033e 0x22943fe832911ba))) (q (q (w 0x4c47d800b0342 0x1d2024c00b017e 0x65403484f701de 0xbc400988fb0092) (w 0x20cc09c40498016 0x197c0678609029a 0x14e08984e70f76 0xb7c1b08a310729)) (q (w 0x13dc0ac867d03d6 0x170c14782f10102 0x1ecc0298925023a 0x241c452819f0652) (w 0xbc408981a109ee 0x17cc3fe80811242 0x2c00988fb0092 0x14e00985de8093)))) (q (q (q (w 0xca4024815d0c75 0x24843fe8053103e 0x23ec00580ad114a 0x2e00580cb0026) (w 0xb6a009c611121d 0x12141c34049800a 0x15ac1364053866e 0x33ac30d834d0bc6)) (q (w 0x15632e82ef0a72 0xe1410f8d510699 0x9c2c18209102e 0x2c32e80050052) (w 0xa424280550c22 0x9c00980050016 0x156002800b0052 0xfb4686827102a5))) (q (q (w 0x57c3e187b906f6 0x2c02a817102ee 0x9c4f740558c46 0x2c002802900b7) (w 0xa4013889300aa 0x197467e800b000a 0x15600282db0016 0x8943e5805311dd)) (q (w 0x289a029c00511d6 0x9c48984d701e6 0x18446b8405d8c22 0x4a02ec02700ba) (w 0x1960058063804e 0x154029800b00ba 0x1a1c64f841280bb 0x20c29288ff0e8e))))) (q (q (q (q (w 0xfcc19b84d702ee 0x121408680271226 0x154029805d0c22 0x9c02980130016) (w 0x1fba009c0550016 0x14e005800500b6 0x9c00280131425 0x9c44940138016)) (q (w 0x2c00288cf00ab 0x15c447040138026 0x4e009804880b7 0xb3c005863b0b55) (w 0x1f2c4778171066e 0x1447582250052 0xae2024c0130016 0x2954453405d837a))) (q (q (w 0x105430c40698fb6 0x1f6c008890880db 0x1f637985ae80eb 0x28f203fc61107e5) (w 0xaaa041c8a7020e 0xe141f68d510a7a 0x4840128809010b 0x16ac4ae8cd71aba)) (q (w 0x1f2041c00b0106 0x46c0fd8b5b1906 0x1a843b287430582 0x1be437d86fd1372) (w 0xa2c5ac89f50dee 0x207202ec32900ba 0x35744828025010a 0x1742d5892314c2)))) (q (q (q (w 0x16ac01380830712 0x325403440258016 0x33f44b9405d8c66 0x100c03a865d12ca) (w 0x17a45308d6e80eb 0x16ac012805d00ea 0xd43ce40258016 0x2a6401ac0430f86)) (q (w 0x5c40bb817500d2 0x124009800b004a 0x284686402595fe 0x145c14f82990be2) (w 0xdd46c187b90766 0x18cc01a8a550cca 0x5c40bb817502be 0x2c013802502b2))) (q (q (w 0x1416d80530026 0x9611588968027 0x2a01ac00b000a 0x9c6be40438456) (w 0xd4021800b0093 0x29542f040358026 0x17611287ca8087 0x184447540698c22)) (q (w 0xbcc30e4075921e 0x2c331863b0016 0x23aa03ec16f0652 0x1d2032c00500ca) (w 0x2c013800500fa 0x13da01ac0350026 0x1f4203dc19f00f6 0x1743088027104e))))))))) (q (q (q (q (q (q (q (q (w 0xd4009800b000a 0xa4477401380a6 0x244c608889c8053 0xa40098611004e) (w 0x271201ac0050016 0x178c52d856b05e6 0x1bfc1c983611512 0xc742e085230e8e)) (q (w 0x121432e8cf5129e 0x10544b2405382fa 0x14e013805311aa 0x14c3e883051929) (w 0x9c479891309ea 0x2c01480130c22 0x52029c035000a 0xc743c6407d8926))) (q (q (w 0x33d2041c17d19ea 0x23fc01987e1063a 0x20c46a80d509be 0x13d40be80271216) (w 0x1401480130c22 0xce01a80530016 0x14e014802715ad 0x137a041c00b000a)) (q (w 0xcc041408581aa 0x1401480271b96 0x9c04b40338016 0x4c099800b0107) (w 0x2c01480878c22 0x2b82019c0050066 0x2d6407686fb0bc6 0x253c18e835b0b82)))) (q (q (q (w 0x22632e828b19ea 0xcc00280630051 0x4f412c40298016 0x19a403680bb043a) (w 0x4f467385948067 0x19a4277857d0c4a 0x14bc0ac808880db 0x1b415482c706e2)) (q (w 0x13bc01a857916c6 0x19a4013851b00a2 0xa41578033021a 0x7e201ac00b0026) (w 0x20f436287b11626 0x241415481bf1b5e 0x2d8c451856b00da 0x9c0198035000e))) (q (q (w 0x2c15786690026 0x22201ac10d0052 0x31c43c787b902ce 0x2d8c03682a9107a) (w 0x32c3eb87c30af2 0x14427780330086 0xabc33480270a36 0x4c0058029006a)) (q (w 0x179c49d82028053 0x321c52d873d0bca 0x59402684d3099a 0x238c40887a50b86) (w 0x1994049804b02b6 0x4c4678577090a 0x9c47288e7115a 0x1444b84590052))))) (q (q (q (q (w 0x225c22c85a70016 0xce005800511c2 0x30c3aa81eb0451 0x8ec202403581aa) (w 0x1d943cf85ff04be 0x13ac39e87411276 0x594242852314b6 0x15ac46a85c301ca)) (q (w 0x186c2d388ff102e 0xf9c18080930096 0x184401388f3113a 0xcc00580130052) (w 0x3541f482c88067 0xff400e82f31022 0x239c47288cf127a 0x4c0058027115a))) (q (q (w 0xcc0be80290656 0x354164401d800a 0x374072881705e6 0x4c00580271546) (w 0xcc195817d003a 0x16ac00e86110052 0x9c00282a30016 0x9c00280750016)) (q (w 0x1b3c005401d8016 0x5f40d74033800a 0x1401988970087 0x12d41b440338052) (w 0x12e02f84851406 0x1eac1f382ef01bd 0x4c44e804b02f6 0x121410288171ab2)))) (q (q (q (w 0x12e005802711aa 0x12c195817d0f19 0xa4005802711aa 0x12e00e80330c22) (w 0x1360138cef1139 0xea447f84cb0109 0xcac0be828b184a 0x12c3088027009a)) (q (w 0xa4009800b0066 0x1402d401d803a 0x76032800b003a 0xce30881330105) (w 0x1400e808700b9 0x74073800a803b 0x136013814e8097 0x20243ce89af0645))) (q (q (w 0x8ac331850b077a 0x134274805f07ca 0x144115889480a3 0x740098005004a) (w 0x2c013804b1ab2 0x1e944f1800e804b 0x13a40028663077a 0xcac005801d0026)) (q (w 0x11ca007c029004a 0x76443d81010c2e 0x1814297808d0046 0x5fc045801507b6) (w 0x34b43d5850909fe 0xe43aa8817030a 0x13a446a88ff01aa 0x9c00e80130186)))))) (q (q (q (q (q (w 0x94612832b0016 0x1844007804b0052 0xcc02e400f801e 0x4c0058005001e) (w 0x7420a8c56801f 0x1732011c00f0016 0x1ba012c19b0cde 0x1b346e3879d0332)) (q (w 0x226c0df820b0ea2 0xa40268579004a 0x13a40078023010a 0x960058013003a) (w 0x1ea41e783030921 0x20f41b888610276 0x309433184fd0b9a 0xa40118085004a))) (q (q (w 0x13a4005800f0156 0x50a012c013003a 0x4c00e800b0456 0x6540374033804a) (w 0xce401180850f9e 0x3c01280330656 0x74274800b0052 0x9c00280750026)) (q (w 0x18246e240058016 0x3e11980048017 0x225a009c8bf0009 0x183c2e581e91556) (w 0x1200ec0050042 0x7447780238c1e 0x105a00ec0050042 0x1f9c236849f0c12)))) (q (q (q (w 0xa602b846c804b 0x3c2019c4b70009 0xbac01a4039869e 0x7fa01ac7f5113a) (w 0x25bc30380a3041e 0x40c6e2837f10f6 0xe0404680d50eaa 0x30c014879d00e2)) (q (w 0x7b42df84cb004a 0x1d0c2018385006a 0x744eb8c310eee 0x5ec0be8159000a) (w 0x11c01c40258066 0xac415983ab0216 0xbac23481ed0c0e 0x1f743c98375093e))) (q (q (w 0x5ec0128809102e 0x275c019817d02ca 0x19ac0028021003a 0xb5200ec0050042) (w 0x9600280210c1e 0x15ec6e285170011 0x942e383850a22 0x3c0be85cb089a)) (q (w 0x2d241e280130042 0x1ddc38c805f0b26 0x26002801d06da 0x2e258800b0af5) (w 0x2c270811f0af5 0x204447183850a62 0xfec30788e50fde 0x2d241e280090ba2))))) (q (q (q (q (w 0x1dbc009805f0042 0x164c1b687770e32 0x23aa004c005003a 0x1401080090046) (w 0x8459e80050c1a 0x140108129000a 0x1e00388968013 0x1b4c2dc86c1143d)) (q (w 0x1834002400b81c6 0x1e00388ee801f 0x142c40881630c69 0x22b4473858d000e) (w 0x22009c0050042 0x141c44b401d8a16 0x1401088e508e2 0x36c0f08628804b))) (q (q (w 0x9ec0e08aaf053e 0xdd4005866704ae 0x1fbc06e88970f4a 0x103c08b816302c2) (w 0x9402f82330742 0x1b34353858d0c7e 0x239c61887790d1a 0x140108811115a)) (q (w 0x18340048013003a 0x26002860f000a 0x128467c80c304f1 0x4e01080048017) (w 0x2600480050cd6 0x1400ec0210251 0x843e540098012 0x2392014c005004b)))) (q (q (q (w 0x8447740338042 0xe60108810806b 0x2382023c021112d 0x84456404b8042) (w 0x1460758480809b 0x1a9c08a80310d7d 0xca018c6150ef2 0x15e002803503d2)) (q (w 0x15e02b80470009 0x45435f803104e5 0x16e30a87790d4e 0x2e3f6800b11a1) (w 0x10e41f781ed0acd 0xfc3d2405d8016 0x17446788110fde 0x142c470403f8a0a))) (q (q (w 0x88469c805a80bb 0x1a4430a87790dfe 0x1960be86d70d02 0x123a036c02111c5) (w 0xc4032801b8036 0x1a346d5817d0d7e 0x19600286150ef2 0x1bfc1108d3700b5)) (q (w 0x1a0434886150ef2 0x1afc018801b0dae 0x18543bc868d1b56 0x4028401b800a) (w 0x1b2c3aa81c9005e 0x14c40e983e91b36 0x1401c81ed00da 0x17e46cd89968003))))))) (q (q (q (q (q (q (w 0x45c18e838d01ba 0x1a3435380610576 0x18543ba87650ef2 0x2a018c179000a) (w 0x15ec3f7400b831a 0x20ac018802f0016 0x196423a85590002 0x1a34353803f0bc6)) (q (w 0x1de40f68045006a 0x58c01c81790c2a 0x1ad4032801b000a 0x1b5c36986910d02) (w 0x1de4019868d1b56 0x156a000c0050c2a 0x84144401b83a6 0x7b46cd85c10c8e))) (q (q (w 0x99418e80dd0bf2 0x3414237811506c2 0x1de435386ff02fa 0x1430a87750eca) (w 0x2c02e402f84fe 0x11401a802f0072 0x2e00286150ef2 0xcc00581630295)) (q (w 0x1bfc02b800104fe 0x1400486150ef2 0x2e01088ea8003 0xedc000802f800a) (w 0x2b1c2fb81de8003 0x22e445488ad07de 0x14c4520801a8063 0x290436587548037)))) (q (q (q (w 0x1604036853103a6 0xfe311856b11d6 0x4c47288cf11de 0x2400280310002) (w 0x6e21c801a8003 0x6002860f0001 0x238402281310fdd 0x1430a846f0ef2)) (q (w 0x225c4758327050e 0x404c803f03d2 0x4c2e5800901a2 0x140098527000a) (w 0xc624c807c8003 0x1643f782a70f49 0x2d435f83290072 0x239c456858f1b0e))) (q (q (w 0xf201fc17d000a 0x4c44e7850b073a 0x1de437f803f11c2 0xb54475858f0c2a) (w 0x34400080050132 0x2400280130b96 0xf602c8cce8003 0x149a01fc597032d)) (q (w 0x600280130002 0x34ec0ab812d0029 0x40c03380950136 0x60c1b980ab0302) (w 0x11639a85c8802b 0x6002860d0001 0x1fba028c021119d 0x6c01640578042))))) (q (q (q (q (w 0x240288033008e 0x1400089d700ae 0x16e3918614805b 0x6c475806d0b02) (w 0x14402b802d0042 0x44eb80090066 0x1834002860f000a 0x63c022402d800a)) (q (w 0x14401088e10cce 0x12a022c0470072 0x11c002802d0a0e 0x3c019405d800a) (w 0x14307800500ba 0x50402087a4801f 0x142e185810922 0x1672019c5030656))) (q (q (w 0x1b4298803f07a6 0x431684390066 0x12c28188eb001e 0x140048051005a) (w 0x12c28181470046 0x4cc002802d0046 0x6c019806c807f 0x140c00288eb0872)) (q (w 0x15c0028503028e 0x8c028804b007e 0x14004802d001e 0x163c02d400f8002) (w 0x240008045000a 0x3c002802f0a36 0xcac0b18b588037 0x1fbc01e87a4805b)))) (q (q (q (w 0x140c015819b0346 0x1bfc353802d008e 0x163c00d86150ef2 0x1440078001005e) (w 0x1e9200dc0050012 0x2dac01c8545002a 0x18543bc86a700a2 0x15c00280470b1e)) (q (w 0x1341db864113ae 0x12c002802f0086 0x400280090036 0xa4002860f001e) (w 0x261958b368003 0x6002860f0001 0x1aa007c8c10009 0x10fc3d2401589f6))) (q (q (w 0x32c178807b0fde 0x2600080090dee 0x15cc0f7811d05c1 0x94c065867d1602) (w 0x1eec4e780770c12 0x23bc652865f0c46 0x1447183890012 0x225a004c00105b6)) (q (w 0xb6c47280090342 0x26009802f0002 0x4400dc2f102a9 0x54004800111ca) (w 0x183c002804b0012 0x33c1224009800a 0x10e417881ed0436 0x2042014c0010102)))))) (q (q (q (q (q (w 0x41788b6f1802 0x1d0c005848503da 0x89c00286150eee 0x140148051001e) (w 0x123400d400f8002 0x400780110002 0x1430785530012 0x8c07c80468013)) (q (w 0x51c0048001000a 0x260028021000a 0x3e00983110009 0x4c00080cb0899) (w 0x442ee401b800a 0x5dc1948d868023 0xb6c01782d50036 0x4c47780050012))) (q (q (w 0x8e06580008037 0x18e44e181bf0bb9 0x3c0d886ef02ba 0x197c65284fd04a6) (w 0x1fbc19489cf0a16 0x139c017828b0046 0x14004801b000e 0x1b52003c01311de)) (q (w 0x1dba007c0010026 0x4c002861501d2 0x1c00781330c5a 0x1032003c0050c1e) (w 0x164c00980010022 0x2400280070b12 0x91a002c6550003 0x4d2003c6130c1e)))) (q (q (q (w 0x14a2004c0010212 0x4003400f8002 0x169420e40078042 0xf4c09a83f10b42) (w 0x14a43ff40118002 0x1284491824302e2 0x15fc10880050fb6 0x9c489801111be)) (q (w 0x4003892503c6 0x3600681b28023 0x2442008c0790021 0x444768611003e) (w 0x14a009c001000e 0x2da008c0130022 0x4c008801b8002 0x4e00086988023))) (q (q (w 0xf22010c0010189 0x5cc239402382e2 0x7ac17282150432 0xa5410940298002) (w 0x7440b580b308e6 0xae00081eb04b6 0x1c016c0050fb1 0x12b40b980cc805f)) (q (w 0x15ac45289210956 0x23241f280290056 0x8434c88ed063a 0x744172800904b6) (w 0x2444156801911ba 0x40178007003e 0xd8c3a3834a8013 0x1ca4353810f06ca))))) (q (q (q (q (w 0x1ff426b83310236 0x5447d8017001e 0x2374017800900be 0x1c48c88c70032) (w 0x145440f80010022 0xcea004c00711da 0x5240ea85cf0d32 0xab44768009114a)) (q (w 0x7c4298001000e 0x70c3db40078002 0x2b4c00340098fae 0x660f18006802b) (w 0xba4156800d119d 0x6ac3aa401f8002 0xba4156800c8053 0x70c3f7400d8002))) (q (q (w 0x44007800d11d6 0x1a6400c8015003e 0x7e000800705d2 0x640068565112d) (w 0x400f80070d32 0x1a843a18022803f 0x1fb45ac86f90dfa 0x22a446d88d7165a)) (q (w 0xa2011c62d0f92 0xab41c2897101fe 0x2072014c00105d2 0x1f72015c90f1726) (w 0xa2c24282050376 0x8c00480290056 0x6434c8027001e 0x141748015003e)))) (q (q (q (w 0x40088017000e 0xba400a80548013 0x1a008c001000e 0xa4404401580fe) (w 0x8e013889d1726 0x54011816b0171 0x7c25980090022 0x640038699000a)) (q (w 0x16f416d40098002 0x1a6400c800d0012 0x1d52003c001000e 0xbea004c06700e6) (w 0x4161400d8002 0x5600082ac8023 0x125a00cc00106ad 0x4356401f8002))) (q (q (w 0xa600084c08047 0x35a015c00101a5 0x4001402f8002 0xce00081aa8007) (w 0x1a6a01cc001040d 0x4118403d8002 0x10600085bc807f 0x1712021c0010c05)) (q (w 0x417340458002 0x14600082e8809b 0xb9200bc001002d 0x40e540538002) (w 0x6000822c80ab 0x229202bc2111249 0x1a5c0fa4047808e 0x8401c875480b7)))))))) (q (q (q (q (q (w 0x8400987548073 0x10c44f88d9c8027 0xb6402d80388043 0x14400a80270066) (w 0x1540eb80288067 0xb7416c803b0ade 0x14c00a801303d6 0xe601e80128053)) (q (w 0xa011c0230fad 0x1c001403b8c1e 0xec011403d8052 0x12a01dc0070052) (w 0x248a01dc03b0c1e 0x1fea029c9210036 0x8c0be800f1962 0x2292011c03b00a6))) (q (q (w 0x8c47c40538072 0x1041b54023885a 0x72011c02300ab 0x3714009401d800a) (w 0x1a1c01382a880b7 0x1c3eb800b1242 0x9c428400b8052 0x100c0058611121e)) (q (w 0xec03189208017 0x8c47c800b0006 0x1862005c0070052 0x1c01386630552) (w 0x15400540238052 0x15e401388fe8017 0x1c0148b650b0a 0x9600280248077)))) (q (q (q (w 0x60008c291629 0x2c9a016c01b0059 0x1edc1b084d70662 0x1f343ec800f0066) (w 0xb402280050f9e 0xa400b828b0712 0xb6005801d000e 0x7c6c28c5d1b7d)) (q (w 0x139c65280130c46 0x1a2009c0070cbe 0x7e016801d0a06 0x143ec80270fa1) (w 0x12a00ec01d003e 0x183c01480070006 0x23f2025c01d003f 0xc46888e10c8a))) (q (q (w 0x111202ac029000e 0xcc1b0844301ca 0xe24492800f0ffe 0x2c02a804b0516) (w 0x1d5202ec029003a 0x10841ea83cf1a42 0x128c0048031083e 0x14cc0fb803f0d96)) (q (w 0x1c014801b0c46 0x39414584448013 0xdc51a40318052 0xa40728021176e) (w 0x69423f870e806f 0x13c4fa82090d1e 0x154c0188365006e 0x39449b87b30012))))) (q (q (q (w 0x23ec00b828b0076 0x3c3fe89071232 0xc600380290036 0x34f4110830b030d) (w 0x16424580210152 0xec2a980090f66 0x241c48c88fb002e 0xa400d800f0ffa)) (q (w 0x16c4884009800e 0xc440f83850012 0x12c02e801b002a 0x2600e800b00aa) (w 0x2446e801b11bd 0x3c3fe40098096 0x12c48385c305a6 0xa400e800b0012))) (q (w 0xd641e44015800e 0x1bf43a486a10e86 0xd8468286f70df2 0x5400782e30066) (w 0xa2c1c4803b0006 0x2c004862d003a 0x560038029002e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5645266698637729603625),(1,1026874047126118425),(2,153),(3,229),(4,123153624399937),(5,112),(6,16711688377),(7,157),(8,1548473),(9,139103792013513),(10,123151812460609),(11,532513),(12,16980091053),(14,532504),(15,15033376793),(17,16711950536),(18,8120877080),(19,2040039),(20,40),(21,16980091054),(22,15032918040),(23,140754468446392),(26,138546787590230),(28,193),(30,6510264345),(32,2040033),(33,2040040),(34,16912449560),(35,136352327450688),(36,136902083272768),(38,1515673),(40,2039993),(41,16643981376),(43,138546787582048),(118,140754468847788),(168,136904230830144),(214,136903626850368),(237,96718677764131256136867865),(251,1117020816129425449),(281,544975689837969433),(304,2292162378419719047767606014713864),(340,1049465172316979241),(343,138555177050236),(393,7896071240446439505981),(431,34154847921514999659601945),(511,309519165702284251852175548441),(518,117661166936136),(549,37783101282017119312257049),(881,136353804386328),(1255,16980385980),(1304,176480005750844),(1372,136904298733752),(1526,139104932864184),(1655,2040001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743024 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x23c4007844b0fe1 0x2c004801d002a 0xd2004c0070052 0x17b40764015939e) (w 0x4c00c802b03ee 0xa401a80150cbe 0x4e004860f000e 0x197c4e78011005d)) (q (w 0x4c28d80570023 0x1445f640138012 0x140c2064015855e 0x2400a801311ba) (w 0xcc451881da8027 0x241c2e1800f0ffa 0x1fbc18983fe802b 0x140c1c488e3001e))) (q (q (w 0x5200cc0070052 0x2400e80190c1e 0x1c014800b0026 0x2a004c0090082) (w 0xa4004805f04c2 0x1c47d890702fa 0x10a009c02d003e 0x100c00980270552)) (q (w 0x4e00380290012 0x1b8a00ac50311d9 0x140c4e7802f009a 0x5200cc0450cbe) (w 0x241a00dc013004a 0x6c30787d90002 0xa4009800b0032 0x5c1194001800e)))) (q (q (q (w 0x5600a8029002f 0xa400480170001 0x4c00a8008802f 0x4449240158002) (w 0xcc41af40118c1e 0x4400b800f0ffa 0x240058001002a 0x8a000c0290026)) (q (w 0x400980090806 0x401c80468003 0x402940098c1e 0x143e140098012) (w 0x16004800119de 0x444b803d0359 0x542005c0050012 0x1400480010006))) (q (w 0x3455c80070052 0x122001c0090016 0x33bc00180090002 0x12) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  intro h28 h44 h59 h64 h74 h91 h106 h108 h111 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u47 := (R u111 Z2382 111)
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
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3961,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1014 u28 28),Z1817,(R u121 Z2940 121)⟩,⟨⟨Z187,Z4041,Z187,Z187⟩,Z1193,Z2020,Z3326⟩,⟨⟨(R u91 Z554 91),Z4142,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1438,(R u111 Z2413 111),Z3620⟩,⟨Z805,(R u91 Z1596 91),Z2658,Z3874⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3979,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1870 u108 108),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z382,Z4074,Z382,Z382⟩,Z1225,(R u121 (R u106 Z2093 106) 121),Z3434⟩,⟨⟨(R Z616 u108 108),(R Z4162 u120 120),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1503,(R (R Z2459 u47 47) u64 64),Z3666⟩,⟨Z822,Z1644,Z2687,Z3905⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4001,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1085 21),(R u37 Z1907 37),(R Z3205 u122 122)⟩,⟨⟨(R u74 Z491 74),Z4094,(R u74 Z491 74),(R u74 Z491 74)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u37 Z2285 37),Z3505⟩,⟨(R u74 Z715 74),Z1530,(R Z2567 u58 58),Z3761⟩,⟨Z899,(R u101 (R u65 Z1703 65) 101),Z2753,Z3923⟩⟩,⟨⟨⟨Z164,Z4021,Z164,Z164⟩,(R u21 Z1140 21),(R u37 Z1959 37),(R u127 Z3294 127)⟩,⟨⟨Z516,Z4124,Z516,Z516⟩,(R (R u91 Z1393 91) u123 123),(R u106 Z2362 106),Z3563⟩,⟨Z782,Z1553,(R Z2641 u123 123),Z3827⟩,⟨Z936,Z1770,(R Z2803 u120 120),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3966,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1020,(R Z1839 u44 44),(R u121 Z2944 121)⟩,⟨⟨Z284,Z4045,Z284,Z284⟩,Z1199,Z2030,Z3335⟩,⟨⟨(R u91 Z558 91),Z4146,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1447,(R u111 Z2417 111),Z3639⟩,⟨Z809,Z1606,Z2662,Z3878⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3984,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u85 Z1064 85),(R u37 (R Z1888 u5 5) 37),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z403,Z4079,Z403,Z403⟩,(R Z1233 u120 120),(R u121 Z2106 121),Z3446⟩,⟨(R Z643 u5 5),Z1512,(R u111 Z2469 111),Z3690⟩,⟨Z830,Z1652,(R Z2694 u120 120),Z3910⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1105 85),(R u101 Z1932 101),(R Z3210 u122 122)⟩,⟨⟨(R u74 Z497 74),Z4098,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u91 Z1368 91),(R u111 (R u101 Z2317 101) 111),Z3512⟩,⟨(R Z747 u47 47),Z1537,(R Z2588 u122 122),Z3776⟩,⟨Z906,Z1728,Z2767,Z3928⟩⟩,⟨⟨⟨Z175,Z4026,Z175,Z175⟩,(R u85 Z1157 85),(R u101 Z1985 101),Z3302⟩,⟨⟨Z525,Z4128,Z525,Z525⟩,(R u91 Z1424 91),(R u106 Z2368 106),Z3569⟩,⟨Z786,(R (R Z1579 u27 27) u63 63),(R Z2646 u123 123),Z3831⟩,⟨Z969,Z1796,(R Z2832 u63 63),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3971,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1034,(R Z1844 u44 44),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R Z298 u69 69),Z4065,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1205,Z2042,Z3357⟩,⟨⟨(R (R Z586 u10 10) u28 28),Z4151,(R (R Z586 u10 10) u28 28),(R (R Z586 u10 10) u28 28)⟩,(R u85 Z1475 85),(R u127 (R u111 Z2424 111) 127),Z3651⟩,⟨Z814,(R (R Z1628 u28 28) u64 64),Z2666,Z3896⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3991,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1069 85),(R u101 Z1892 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4085,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u121 (R u91 Z1274 91) 121),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3460⟩,⟨(R Z670 u69 69),Z1516,(R u121 Z2516 121),Z3742⟩,⟨(R u85 (R u65 Z868 65) 85),Z1656,(R Z2699 u120 120),(R Z3914 u120 120)⟩⟩,⟨⟨⟨Z150,(R Z4010 u120 120),Z150,Z150⟩,(R u85 Z1109 85),(R u101 Z1936 101),(R u127 Z3246 127)⟩,⟨⟨(R u106 (R u74 Z501 74) 106),Z4105,(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,(R u91 Z1375 91),Z2339,Z3519⟩,⟨(R u111 Z757 111),Z1541,(R Z2593 u122 122),Z3783⟩,⟨Z924,Z1750,Z2777,Z3933⟩⟩,⟨⟨⟨Z179,(R Z4030 u120 120),Z179,Z179⟩,(R u85 Z1168 85),(R u101 Z1996 101),(R Z3316 u120 120)⟩,⟨⟨Z542,Z4133,Z542,Z542⟩,(R u91 Z1428 91),(R u106 Z2372 106),Z3610⟩,⟨Z790,(R u91 Z1584 91),Z2650,Z3860⟩,⟨(R u91 Z980 91),Z1800,(R Z2855 u120 120),Z3952⟩⟩⟩,⟨⟨⟨⟨Z35,Z3975,Z35,Z35⟩,Z1039,(R Z1866 u108 108),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z334,Z4070,Z334,Z334⟩,Z1216,Z2050,Z3427⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4156,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u85 Z1493 85),(R u111 Z2430 111),Z3658⟩,⟨Z818,(R (R Z1632 u28 28) u64 64),Z2677,Z3900⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3997,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1077 21),(R u101 Z1901 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4089,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u111 Z2207 111),Z3498⟩,⟨(R Z697 u10 10),Z1520,Z2560,Z3756⟩,⟨Z894,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z3919⟩⟩,⟨⟨⟨Z158,Z4014,Z158,Z158⟩,(R u21 Z1130 21),(R u101 Z1940 101),(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z4109,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,(R (R u91 Z1389 91) u123 123),(R Z2351 u42 42),Z3525⟩,⟨Z777,Z1545,Z2626,Z3817⟩,⟨Z930,(R u106 Z1755 106),Z2798,Z3937⟩⟩,⟨⟨⟨Z183,Z4036,Z183,Z183⟩,Z1187,Z2011,Z3321⟩,⟨⟨(R u91 Z546 91),(R Z4137 u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1432,Z2379,Z3616⟩,⟨Z794,(R u127 Z1588 127),Z2654,Z3864⟩,⟨Z1001,Z1811,(R Z2881 u64 64),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3962,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1015 u28 28),Z1818,(R u121 Z2941 121)⟩,⟨⟨Z247,Z4042,Z247,Z247⟩,Z1195,Z2025,Z3327⟩,⟨⟨(R u91 Z555 91),Z4143,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1439,(R u127 (R u111 Z2414 111) 127),Z3632⟩,⟨Z806,(R u127 (R u91 Z1597 91) 127),Z2659,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3981,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R u37 Z1874 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z400,(R Z4075 u120 120),Z400,Z400⟩,(R Z1230 u120 120),(R u121 (R u106 Z2096 106) 121),Z3436⟩,⟨⟨Z619,(R Z4163 u120 120),Z619,Z619⟩,Z1504,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3668⟩,⟨Z823,Z1646,Z2688,Z3906⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4002,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1102,(R u37 Z1909 37),(R Z3206 u122 122)⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R Z4095 u120 120),(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,(R u74 Z1326 74),(R (R (R Z2299 u41 41) u47 47) u61 61),Z3506⟩,⟨Z721,Z1532,Z2579,Z3762⟩,⟨Z901,(R u101 (R u65 Z1704 65) 101),Z2764,Z3925⟩⟩,⟨⟨⟨Z172,Z4022,Z172,Z172⟩,(R u21 Z1142 21),(R u37 Z1961 37),(R u127 Z3296 127)⟩,⟨⟨Z517,Z4125,Z517,Z517⟩,(R u91 Z1421 91),Z2365,Z3564⟩,⟨Z783,Z1556,(R Z2642 u123 123),Z3828⟩,⟨Z943,Z1771,Z2806,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3967,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,Z1841,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z286,(R Z4046 u120 120),Z286,Z286⟩,Z1200,Z2031,Z3337⟩,⟨⟨Z560,Z4148,Z560,Z560⟩,(R u21 Z1449 21),(R u127 (R u111 Z2418 111) 127),Z3641⟩,⟨Z810,Z1608,Z2663,Z3879⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3987,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u85 Z1065 85),(R u101 Z1889 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z404,Z4080,Z404,Z404⟩,(R Z1234 u120 120),(R u106 (R u74 Z2150 74) 106),Z3452⟩,⟨Z647,Z1513,(R u111 Z2470 111),Z3694⟩,⟨(R u21 (R u1 Z836 1) 21),Z1653,(R Z2695 u120 120),Z3911⟩⟩,⟨⟨⟨Z139,Z4007,Z139,Z139⟩,(R u85 Z1106 85),(R u101 Z1933 101),(R u127 Z3239 127)⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z4099,(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,(R u91 Z1369 91),Z2329,Z3514⟩,⟨(R Z748 u47 47),Z1538,(R Z2589 u122 122),Z3778⟩,⟨Z920,(R Z1734 u42 42),Z2768,Z3930⟩⟩,⟨⟨⟨Z176,Z4027,Z176,Z176⟩,(R u85 Z1158 85),(R u111 (R u101 Z1986 101) 111),Z3303⟩,⟨⟨(R Z538 u27 27),(R Z4129 u120 120),(R Z538 u27 27),(R Z538 u27 27)⟩,(R u91 Z1425 91),Z2369,Z3570⟩,⟨Z787,(R u91 Z1580 91),Z2647,Z3832⟩,⟨(R u91 Z970 91),Z1797,(R u127 Z2849 127),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1036,Z1854,Z3052⟩,⟨⟨Z305,Z4066,Z305,Z305⟩,Z1206,Z2044,Z3372⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4152,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,(R u85 Z1478 85),(R u127 (R u111 Z2425 111) 127),Z3653⟩,⟨Z815,(R (R Z1629 u28 28) u64 64),Z2667,Z3897⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3992,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1073 85),(R u101 Z1894 101),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4086,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R u121 (R u91 Z1277 91) 121),Z2170,Z3467⟩,⟨Z671,Z1517,Z2537,Z3746⟩,⟨(R u85 (R u65 Z873 65) 85),Z1657,Z2700,Z3915⟩⟩,⟨⟨⟨Z154,Z4011,Z154,Z154⟩,(R u85 Z1111 85),(R u101 Z1937 101),(R u127 (R u111 Z3247 111) 127)⟩,⟨⟨(R u74 Z502 74),Z4106,(R u74 Z502 74),(R u74 Z502 74)⟩,(R u91 Z1378 91),Z2343,Z3521⟩,⟨(R u111 Z769 111),Z1542,Z2594,Z3810⟩,⟨Z925,(R u106 Z1752 106),Z2778,Z3934⟩⟩,⟨⟨⟨Z180,Z4031,Z180,Z180⟩,(R u85 Z1170 85),(R u101 Z1997 101),Z3317⟩,⟨⟨Z543,Z4134,Z543,Z543⟩,(R u91 Z1429 91),(R u106 Z2373 106),Z3613⟩,⟨Z791,(R u91 Z1585 91),Z2651,Z3861⟩,⟨(R u91 Z982 91),Z1801,Z2872,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3976,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1040,Z1867,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z335,Z4071,Z335,Z335⟩,Z1219,Z2052,Z3428⟩,⟨⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z4157,(R (R (R Z591 u10 10) u28 28) u44 44),(R (R (R Z591 u10 10) u28 28) u44 44)⟩,Z1496,Z2435,Z3660⟩,⟨Z819,Z1634,Z2681,Z3901⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1078 21),(R u101 (R Z1904 u69 69) 101),Z3187⟩,⟨⟨(R u74 Z486 74),Z4090,(R u74 Z486 74),(R u74 Z486 74)⟩,(R (R (R (R Z1311 u10 10) u25 25) u28 28) u58 58),(R u111 Z2214 111),Z3500⟩,⟨(R u74 Z708 74),Z1525,(R (R Z2562 u49 49) u58 58),Z3758⟩,⟨Z896,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z3920⟩⟩,⟨⟨⟨Z159,Z4017,Z159,Z159⟩,(R u21 Z1131 21),(R u101 Z1941 101),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R u74 Z506 74),(R Z4110 u120 120),(R u74 Z506 74),(R u74 Z506 74)⟩,(R (R u91 Z1390 91) u123 123),(R Z2354 u42 42),Z3534⟩,⟨Z778,Z1546,Z2627,Z3818⟩,⟨Z932,(R u106 Z1758 106),Z2799,Z3938⟩⟩,⟨⟨⟨Z184,Z4037,Z184,Z184⟩,Z1189,Z2016,Z3322⟩,⟨⟨Z547,Z4138,Z547,Z547⟩,Z1433,(R u111 Z2409 111),Z3617⟩,⟨Z795,(R u127 Z1589 127),Z2655,Z3866⟩,⟨Z1005,Z1812,(R Z2883 u64 64),(R Z3957 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3963,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1017,Z1819,(R u121 Z2942 121)⟩,⟨⟨Z265,Z4043,Z265,Z265⟩,Z1196,Z2028,Z3328⟩,⟨⟨Z556,(R Z4144 u120 120),Z556,Z556⟩,Z1440,(R u111 Z2415 111),Z3633⟩,⟨Z807,(R u127 (R u91 Z1598 91) 127),Z2660,Z3876⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3982,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u85 Z1061 85),(R u37 Z1879 37),(R u121 Z3137 121)⟩,⟨⟨Z401,Z4076,Z401,Z401⟩,(R Z1231 u120 120),(R u121 (R u106 Z2100 106) 121),Z3437⟩,⟨⟨Z621,Z4165,Z621,Z621⟩,Z1507,(R (R Z2461 u44 44) u64 64),Z3670⟩,⟨Z825,Z1647,Z2689,Z3908⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4003,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1103 85),(R u37 Z1910 37),(R Z3207 u122 122)⟩,⟨⟨(R u106 (R u74 Z495 74) 106),(R Z4096 u120 120),(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,(R u74 Z1328 74),(R u111 (R u101 Z2304 101) 111),Z3509⟩,⟨Z736,Z1533,Z2580,Z3763⟩,⟨Z903,Z1712,Z2765,Z3926⟩⟩,⟨⟨⟨Z173,Z4024,Z173,Z173⟩,(R u21 Z1144 21),(R u37 Z1962 37),(R u127 Z3297 127)⟩,⟨⟨Z519,Z4126,Z519,Z519⟩,(R u91 Z1422 91),(R u106 Z2366 106),Z3566⟩,⟨Z784,Z1561,(R Z2644 u123 123),Z3829⟩,⟨(R Z962 u27 27),Z1773,Z2812,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3968,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R Z1842 u44 44),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z288,Z4047,Z288,Z288⟩,Z1201,Z2033,Z3339⟩,⟨⟨Z565,Z4149,Z565,Z565⟩,(R u21 Z1455 21),(R u127 (R u111 Z2420 111) 127),Z3645⟩,⟨Z811,Z1620,Z2664,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3988,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),(R u101 Z1890 101),Z3158⟩,⟨⟨Z405,Z4083,Z405,Z405⟩,(R u121 (R u91 Z1265 91) 121),(R u106 (R u74 Z2152 74) 106),Z3456⟩,⟨Z648,Z1514,(R u111 Z2471 111),Z3716⟩,⟨(R u21 (R u1 Z842 1) 21),Z1654,(R Z2696 u120 120),Z3912⟩⟩,⟨⟨⟨Z141,Z4008,Z141,Z141⟩,(R u85 Z1107 85),(R u101 Z1934 101),(R u127 (R u111 Z3240 111) 127)⟩,⟨⟨(R u74 Z499 74),Z4100,(R u74 Z499 74),(R u74 Z499 74)⟩,(R u91 Z1370 91),Z2332,Z3515⟩,⟨(R Z749 u47 47),Z1539,(R Z2591 u122 122),Z3780⟩,⟨Z921,(R Z1737 u42 42),Z2770,Z3931⟩⟩,⟨⟨⟨Z177,Z4028,Z177,Z177⟩,(R u85 Z1159 85),(R u101 Z1987 101),Z3306⟩,⟨⟨Z539,Z4130,Z539,Z539⟩,(R u91 Z1426 91),Z2370,Z3598⟩,⟨Z788,Z1582,Z2648,Z3854⟩,⟨(R u91 Z971 91),Z1798,(R u127 Z2850 127),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3973,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1037,Z1863,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z331,Z4067,Z331,Z331⟩,Z1213,Z2046,Z3395⟩,⟨⟨(R (R (R Z588 u10 10) u28 28) u44 44),(R Z4154 u120 120),(R (R (R Z588 u10 10) u28 28) u44 44),(R (R (R Z588 u10 10) u28 28) u44 44)⟩,(R u85 Z1488 85),(R u127 (R u111 Z2427 111) 127),Z3654⟩,⟨Z816,(R Z1630 u64 64),Z2675,Z3898⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3993,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1896 101),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4087,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1288,(R u59 Z2190 59),Z3491⟩,⟨Z691,Z1518,Z2541,Z3747⟩,⟨(R u85 (R u65 Z875 65) 85),Z1658,(R u37 (R u21 Z2710 21) 37),Z3916⟩⟩,⟨⟨⟨Z155,Z4012,Z155,Z155⟩,Z1128,(R u101 Z1938 101),(R u127 (R u111 Z3251 111) 127)⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4107,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,(R u91 Z1381 91),Z2344,Z3522⟩,⟨(R u111 Z770 111),Z1543,Z2613,Z3811⟩,⟨Z927,(R u106 Z1753 106),Z2796,Z3935⟩⟩,⟨⟨⟨Z181,Z4032,Z181,Z181⟩,Z1180,(R u111 (R u101 Z1998 101) 111),Z3318⟩,⟨⟨(R u91 Z544 91),Z4135,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1430 91),(R u106 Z2374 106),Z3614⟩,⟨Z792,(R u127 (R u91 Z1586 91) 127),Z2652,Z3862⟩,⟨Z985,Z1808,Z2875,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3977 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1050 21),(R Z1868 u108 108),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z352 u69 69),Z4072,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1220,Z2055,Z3432⟩,⟨⟨(R u74 Z592 74),Z4158,(R u74 Z592 74),(R u74 Z592 74)⟩,Z1500,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3661⟩,⟨Z820,Z1635,Z2682,Z3903⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3999,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),Z1905,Z3188⟩,⟨⟨(R u74 Z488 74),Z4092,(R u74 Z488 74),(R u74 Z488 74)⟩,(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58),(R (R Z2220 u108 108) u123 123),Z3501⟩,⟨(R u74 Z709 74),Z1527,(R (R Z2563 u49 49) u58 58),Z3759⟩,⟨Z897,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101),Z3921⟩⟩,⟨⟨⟨Z160,Z4019,Z160,Z160⟩,(R u21 Z1132 21),Z1957,(R u127 Z3291 127)⟩,⟨⟨Z512,Z4111,Z512,Z512⟩,(R (R u91 Z1391 91) u123 123),(R u106 Z2356 106),Z3545⟩,⟨Z780,Z1547,Z2630,Z3823⟩,⟨Z933,Z1761,(R Z2800 u120 120),Z3940⟩⟩,⟨⟨⟨Z185,Z4038,Z185,Z185⟩,Z1190,Z2017,Z3323⟩,⟨⟨(R u91 Z548 91),Z4139,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1435,(R u127 (R u111 Z2411 111) 127),Z3618⟩,⟨Z796,(R u91 Z1591 91),Z2656,Z3868⟩,⟨(R Z1011 u28 28),Z1813,(R Z2884 u64 64),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3964,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1018,Z1822,(R u121 Z2943 121)⟩,⟨⟨(R Z270 u5 5),Z4044,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1197,Z2029,Z3331⟩,⟨⟨(R u91 Z557 91),Z4145,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1446,(R u127 (R u111 Z2416 111) 127),Z3635⟩,⟨Z808,(R u127 Z1599 127),Z2661,Z3877⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3983,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1062 85),(R u37 Z1880 37),(R u121 Z3138 121)⟩,⟨⟨Z402,Z4077,Z402,Z402⟩,(R Z1232 u120 120),(R u121 Z2102 121),Z3439⟩,⟨Z622,Z1511,(R u111 Z2464 111),Z3689⟩,⟨Z827,Z1650,Z2693,Z3909⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4004,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1104 85),(R u37 Z1913 37),(R Z3209 u122 122)⟩,⟨⟨(R u74 Z496 74),Z4097,(R u74 Z496 74),(R u74 Z496 74)⟩,(R Z1336 u122 122),(R u111 (R u101 Z2316 101) 111),Z3510⟩,⟨(R Z746 u47 47),Z1536,Z2586,Z3764⟩,⟨Z904,Z1724,Z2766,Z3927⟩⟩,⟨⟨⟨Z174,Z4025,Z174,Z174⟩,(R u85 Z1156 85),(R u37 Z1970 37),(R u127 Z3300 127)⟩,⟨⟨Z521,Z4127,Z521,Z521⟩,(R u91 Z1423 91),(R u106 Z2367 106),Z3568⟩,⟨Z785,(R (R Z1575 u27 27) u63 63),(R Z2645 u123 123),Z3830⟩,⟨(R u91 Z967 91),Z1788,Z2813,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3969,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1033,(R Z1843 u44 44),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z293,Z4048,Z293,Z293⟩,Z1202,Z2034,Z3341⟩,⟨⟨Z570,(R Z4150 u120 120),Z570,Z570⟩,(R u21 Z1461 21),(R u111 Z2421 111),Z3649⟩,⟨Z813,(R Z1627 u28 28),Z2665,Z3895⟩⟩,⟨⟨⟨Z88,Z3990,Z88,Z88⟩,(R u85 Z1068 85),(R u101 Z1891 101),Z3178⟩,⟨⟨(R (R (R Z429 u10 10) u25 25) u41 41),Z4084,(R (R (R Z429 u10 10) u25 25) u41 41),(R (R (R Z429 u10 10) u25 25) u41 41)⟩,(R u121 Z1268 121),(R u106 (R u74 Z2161 74) 106),Z3458⟩,⟨(R Z666 u69 69),Z1515,(R Z2487 u108 108),Z3733⟩,⟨(R u85 (R u65 Z862 65) 85),Z1655,(R Z2698 u120 120),Z3913⟩⟩,⟨⟨⟨Z149,(R Z4009 u120 120),Z149,Z149⟩,(R u85 Z1108 85),(R u101 Z1935 101),(R u127 (R u111 Z3245 111) 127)⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z4104,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,(R u91 Z1373 91),Z2333,Z3517⟩,⟨Z751,Z1540,(R Z2592 u122 122),Z3782⟩,⟨Z922,(R u106 Z1749 106),Z2771,Z3932⟩⟩,⟨⟨⟨Z178,Z4029,Z178,Z178⟩,(R u85 Z1166 85),(R u111 (R u101 Z1995 101) 111),Z3309⟩,⟨⟨(R u91 Z541 91),Z4131,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1427 91),Z2371,Z3608⟩,⟨Z789,(R u127 Z1583 127),Z2649,Z3859⟩,⟨Z972,Z1799,(R u127 Z2852 127),Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3974,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1038,(R Z1865 u108 108),Z3096⟩,⟨⟨Z332,Z4069,Z332,Z332⟩,Z1214,Z2048,Z3408⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R Z4155 u120 120),(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,(R u85 Z1490 85),(R u127 (R u111 Z2428 111) 127),Z3656⟩,⟨Z817,(R (R Z1631 u28 28) u64 64),Z2676,Z3899⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3994,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R u101 Z1898 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4088,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1309 u10 10) u25 25) u28 28),(R (R (R Z2192 u41 41) u44 44) u47 47),Z3495⟩,⟨(R Z694 u10 10),Z1519,Z2554,Z3749⟩,⟨Z883,Z1659,(R u37 (R u21 Z2716 21) 37),Z3918⟩⟩,⟨⟨⟨Z156,Z4013,Z156,Z156⟩,Z1129,(R u101 Z1939 101),(R u127 Z3252 127)⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4108,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,(R u91 Z1384 91),Z2345,Z3524⟩,⟨Z771,Z1544,Z2623,Z3816⟩,⟨Z929,Z1754,Z2797,(R Z3936 u120 120)⟩⟩,⟨⟨⟨Z182,Z4035,Z182,Z182⟩,Z1182,(R u111 (R u101 Z1999 101) 111),Z3319⟩,⟨⟨Z545,Z4136,Z545,Z545⟩,Z1431,Z2375,Z3615⟩,⟨Z793,Z1587,Z2653,Z3863⟩,⟨Z989,Z1810,(R Z2880 u64 64),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3978,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1052 21),(R Z1869 u108 108),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z379,Z4073,Z379,Z379⟩,Z1222,(R Z2058 u120 120),Z3433⟩,⟨⟨(R u74 Z603 74),Z4159,(R u74 Z603 74),(R u74 Z603 74)⟩,Z1501,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3665⟩,⟨Z821,Z1643,Z2683,Z3904⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4000,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),(R u37 Z1906 37),Z3198⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z4093,(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,(R (R (R Z1313 u10 10) u25 25) u58 58),Z2276,Z3503⟩,⟨(R u74 Z710 74),Z1529,(R (R Z2565 u49 49) u58 58),Z3760⟩,⟨Z898,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101),Z3922⟩⟩,⟨⟨⟨Z161,Z4020,Z161,Z161⟩,(R u21 Z1133 21),Z1958,(R u127 Z3293 127)⟩,⟨⟨Z513,Z4112,Z513,Z513⟩,(R (R u91 Z1392 91) u123 123),(R u106 Z2361 106),Z3546⟩,⟨Z781,Z1550,Z2636,Z3825⟩,⟨Z934,Z1765,(R Z2802 u120 120),Z3941⟩⟩,⟨⟨⟨Z186,Z4040,Z186,Z186⟩,Z1191,Z2019,Z3325⟩,⟨⟨(R u91 Z550 91),Z4141,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1437,(R u111 Z2412 111),Z3619⟩,⟨Z797,(R u127 (R u91 Z1592 91) 127),Z2657,Z3873⟩,⟨(R Z1013 u28 28),Z1814,(R Z2885 u64 64),Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

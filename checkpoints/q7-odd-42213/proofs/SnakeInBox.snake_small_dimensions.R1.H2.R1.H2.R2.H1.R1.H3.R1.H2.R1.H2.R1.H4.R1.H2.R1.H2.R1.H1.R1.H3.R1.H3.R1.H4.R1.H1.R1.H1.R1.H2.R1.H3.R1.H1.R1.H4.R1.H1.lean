import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s2742599 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 11437260579116744491030) (lf 1892521) (lf 3408255)) (node (lf 1812111379) (lf 34638307647519) (lf 1859795) (lf 1812111379)) (node (lf 1008894837821505680) (lf 1679557) (lf 141304224751841) (lf 1008894837821505680)) (node (lf 4228243495) (lf 1843405) (lf 3178821) (lf 4228243495))) (node (node (lf 10000375941) (lf 136901614297269) (lf 68726792429613) (lf 2031736)) (node (lf 47830836371463) (lf 140200551866551) (lf 7986798647) (lf 47830836371463)) (node (lf 1026915284316102788) (lf 62128917192781) (lf 3326211) (lf 1026915284316102788)) (node (lf 8781505959783715618958) (lf 69825364451359) (lf 3440987) (lf 8781505959783715618958))) (node (node (lf 10134610055) (lf 68723839311925) (lf 140203907735783) (lf 125356540198966)) (node (lf 120407194837147) (lf 9445602264933595545760) (lf 17114816699) (lf 120407194837147)) (node (lf 100617059360903) (lf 132506252353681) (lf 3408169) (lf 100617059360903)) (node (lf 106114751766697) (lf 122609976598687) (lf 3342701) (lf 106114751766697))) (node (node (lf 112710479126669) (lf 139101174472877) (lf 974965) (lf 136354475212896)) (node (lf 1318945) (lf 15503909063) (lf 14093884494345342271550) (lf 1318945)) (node (lf 12483674284) (lf 122609976533143) (lf 3473717) (lf 12483674284)) (node (lf 12148170899) (lf 13134604257418382426148) (lf 3424633) (lf 12148170899)))) (node (node (node (lf 9798992004) (lf 11437512784544503480342) (lf 1876137) (lf 1179664)) (node (lf 1220629) (lf 96111964126363120197550110) (lf 8121131061) (lf 1220629)) (node (lf 29139809902597) (lf 1695823) (lf 141303956250817) (lf 29139809902597)) (node (lf 7449600047) (lf 16980385949) (lf 3211591) (lf 7449600047))) (node (node (lf 7231862348606289805445) (lf 136902151184565) (lf 132507057627309) (lf 126454307012636)) (node (lf 118208171532435) (lf 140200551833759) (lf 17181909176) (lf 118208171532435)) (node (lf 56628003282983) (lf 12396644407632502292496) (lf 3383707) (lf 56628003282983)) (node (lf 35737416605737) (lf 105785658228184424664121374) (lf 3490145) (lf 35737416605737))) (node (node (lf 13356032135) (lf 68723570810925) (lf 140203773452463) (lf 138550679928886)) (node (lf 10537361549) (lf 178125984538628) (lf 1711436586065756220) (lf 10537361549)) (node (lf 1384489) (lf 1761491) (lf 3162411) (lf 1384489)) (node (lf 132503030833297) (lf 9371954918371161129118) (lf 3342703) (lf 132503030833297))) (node (node (lf 96217938927759) (lf 9298023808194401632412) (lf 974947) (lf 131956697071716)) (node (lf 53330676293663) (lf 127008023044231) (lf 1153061709118423230) (lf 53330676293663)) (node (lf 90673421238059478307602444) (lf 122060220711062) (lf 3424567) (lf 90673421238059478307602444)) (node (lf 11363464594523139899412) (lf 1062975421309026468) (lf 3539321) (lf 11363464594523139899412)))) (node (node (node (lf 4630585349) (lf 101717107859607) (lf 2039977) (lf 1474612)) (node (lf 10537312403) (lf 140200686117051) (lf 8523817079) (lf 10537312403)) (node (lf 10773132750418941878276) (lf 7449731087) (lf 9482770506746634698944) (lf 10773132750418941878276)) (node (lf 12819243183) (lf 1135030266031079580) (lf 3244363) (lf 12819243183))) (node (node (lf 4764803079) (lf 9224227824150620029082) (lf 69826572574823) (lf 126454441230366)) (node (lf 118209782210711) (lf 35738356260913) (lf 8389615675) (lf 118209782210711)) (node (lf 56628540203047) (lf 123709085573265) (lf 3178789) (lf 56628540203047)) (node (lf 62126769446953) (lf 123710025162911) (lf 3424613) (lf 62126769446953))) (node (node (lf 92918464454791) (lf 106115557187741) (lf 1974385) (lf 136352327729216)) (node (lf 1302559) (lf 15369543813) (lf 16980599021) (lf 1302559)) (node (lf 1333091880732508168) (lf 14698569875) (lf 3309867) (lf 1333091880732508168)) (node (lf 1466419) (lf 17248821457) (lf 3457393) (lf 1466419))) (node (node (lf 97316511015049) (lf 35738356211759) (lf 1007699) (lf 136354877866086)) (node (lf 88521357631633) (lf 1695949) (lf 141304359002353) (lf 88521357631633)) (node (lf 11611185293) (lf 1827035) (lf 3277119) (lf 11611185293)) (node (lf 11363716799950764670996) (lf 13208400238163494748198) (lf 3391869) (lf 11363716799950764670996)))) (node (node (node (lf 9463472261) (lf 855785096552431766) (lf 62129722662989) (lf 1835104)) (node (lf 12147990677) (lf 106115691307167) (lf 8523800679) (lf 12147990677)) (node (lf 125906229469349) (lf 16040845519) (lf 3195139) (lf 125906229469349)) (node (lf 11745419407) (lf 69825498701903) (lf 3359063) (lf 11745419407))) (node (node (lf 4765048839) (lf 68723570860085) (lf 69826438291535) (lf 136350717116456)) (node (lf 32437673631771) (lf 1441187619047604256) (lf 17114833147) (lf 32437673631771)) (node (lf 100617059377319) (lf 14027432081) (lf 3211559) (lf 100617059377319)) (node (lf 106114751783081) (lf 140202699612375) (lf 3408231) (lf 106114751783081))) (node (node (lf 11342520453) (lf 106115557138605) (lf 1657386792527724592) (lf 136353804124246)) (node (lf 87421577519247) (lf 1468220762757849094) (lf 14093884496544902529118) (lf 87421577519247)) (node (lf 163831125229612) (lf 6376054855) (lf 3178801) (lf 163831125229612)) (node (lf 3959873587) (lf 15436906723) (lf 3539315) (lf 3959873587))) (node (node (lf 7674638256168252850316) (lf 69823350956063) (lf 111830139851395718072385586) (lf 138554572243056)) (node (lf 106113677893777) (lf 5436448837) (lf 141304358969537) (lf 106113677893777)) (node (lf 1433647) (lf 1843419) (lf 3473729) (lf 1433647)) (node (lf 846776247694688404) (lf 1892581) (lf 3506557) (lf 846776247694688404))))) (node (node (node (node (lf 1106053) (lf 11437512784544503578662) (lf 1974501) (lf 3441023)) (node (lf 10134659219) (lf 69823216672815) (lf 137454121795762) (lf 10134659219)) (node (lf 1351717) (lf 1941709) (lf 141304224751809) (lf 1351717)) (node (lf 3154436111) (lf 2072801) (lf 3227973) (lf 3154436111))) (node (node (lf 11074117765) (lf 106115288719529) (lf 13429788193594314162220) (lf 2064508)) (node (lf 47832447049751) (lf 140200551866527) (lf 7986667575) (lf 47832447049751)) (node (lf 1026919682362613892) (lf 53331750395921) (lf 3350935) (lf 1026919682362613892)) (node (lf 1450033) (lf 69825364418639) (lf 3490139) (lf 1450033))) (node (node (lf 11208351879) (lf 68723839311917) (lf 140203907735759) (lf 126456051843126)) (node (lf 120407194820755) (lf 9445602264933327044768) (lf 2072701) (lf 120407194820755)) (node (lf 127005875364007) (lf 8855446076609906966672) (lf 3424553) (lf 127005875364007)) (node (lf 97318390276241) (lf 140202699514015) (lf 3162479) (lf 97318390276241))) (node (node (lf 918820095555379332) (lf 103915996946589) (lf 1007733) (lf 138553498501216)) (node (lf 35736342749213) (lf 14430036103) (lf 115457101795695841518534718) (lf 35736342749213)) (node (lf 4094042157) (lf 122060220809414) (lf 3522869) (lf 4094042157)) (node (lf 12550856883) (lf 13134604253569890156580) (lf 3449251) (lf 12550856883)))) (node (node (node (lf 1089541) (lf 93696104730988573316399126) (lf 2040049) (lf 1277980)) (node (lf 29139004465171) (lf 96114251522628260181950494) (lf 8389566565) (lf 29139004465171)) (node (lf 55528894308389) (lf 6376005711) (lf 141303956119745) (lf 55528894308389)) (node (lf 7449468943) (lf 2072781) (lf 3227975) (lf 7449468943))) (node (node (lf 1105927) (lf 1116998273120780456) (lf 1080994217999302828) (lf 136349911810076)) (node (lf 118209782145171) (lf 140200551768223) (lf 2056315) (lf 118209782145171)) (node (lf 30239321546759) (lf 15101206735) (lf 3178761) (lf 30239321546759)) (node (lf 62125695672361) (lf 140202833862875) (lf 3514795) (lf 62125695672361))) (node (node (lf 7305658333200028598407) (lf 68723570810909) (lf 140203773255855) (lf 123158187999296)) (node (lf 12684861595) (lf 1679557) (lf 1711436586065690684) (lf 12684861595)) (node (lf 26940786663461) (lf 1728659) (lf 3195179) (lf 26940786663461)) (node (lf 132504104607913) (lf 9371954918370892693662) (lf 3375473) (lf 132504104607913))) (node (node (lf 113810124972175) (lf 1564735) (lf 974931) (lf 136354743648356)) (node (lf 35736342732817) (lf 1712327) (lf 1153061708313116862) (lf 35736342732817)) (node (lf 11879686309) (lf 8120967255) (lf 3473719) (lf 11879686309)) (node (lf 11363716799950764785700) (lf 1892455) (lf 3187075) (lf 11363716799950764785700)))) (node (node (node (lf 2483200005) (lf 855785096552530086) (lf 1117024664420122792) (lf 1490998)) (node (lf 12147925139) (lf 106115691372719) (lf 8121147495) (lf 12147925139)) (node (lf 10773348923201055662084) (lf 14966989007) (lf 9482761497348356702400) (lf 10773348923201055662084)) (node (lf 11879702671) (lf 1826911) (lf 3293515) (lf 11879702671))) (node (node (lf 4764852231) (lf 1548349) (lf 62129856897071) (lf 136350046027806)) (node (lf 118209782145159) (lf 1441187619047702576) (lf 8523833435) (lf 118209782145159)) (node (lf 56628540137479) (lf 132505178595473) (lf 3195173) (lf 56628540137479)) (node (lf 62125695639569) (lf 140202833862863) (lf 3457381) (lf 62125695639569))) (node (node (lf 9731907719) (lf 139101174472891) (lf 1657386792662171728) (lf 138551351017536)) (node (lf 86441664369572614550798358) (lf 1630279) (lf 17249050813) (lf 86441664369572614550798358)) (node (lf 1333091880732491784) (lf 1613973) (lf 3326251) (lf 1333091880732491784)) (node (lf 3691421747) (lf 15101206689) (lf 3482023) (lf 3691421747))) (node (node (lf 6493974569610265067656) (lf 35738356211743) (lf 1007667) (lf 138553901154406)) (node (lf 106113677910161) (lf 1794253) (lf 141304359002337) (lf 106113677910161)) (node (lf 15906218149) (lf 2056411) (lf 3375425) (lf 15906218149)) (node (lf 846777897163571364) (lf 13208400242012120989734) (lf 3416479) (lf 846777897163571364)))) (node (node (node (lf 10000343173) (lf 855784546461073558) (lf 68727060930637) (lf 1867876)) (node (lf 12147925125) (lf 140200686117039) (lf 8523800663) (lf 12147925125)) (node (lf 99517413499013) (lf 16040714383) (lf 3227907) (lf 99517413499013)) (node (lf 16040452263) (lf 69825498701855) (lf 3178841) (lf 16040452263))) (node (node (lf 9597689991) (lf 68723570860061) (lf 69826438291503) (lf 105565330604086)) (node (lf 50029859676187) (lf 1441187618913386528) (lf 16980599003) (lf 50029859676187)) (node (lf 96218610196615) (lf 123709085556881) (lf 3227943) (lf 96218610196615)) (node (lf 106114751783057) (lf 122610245099679) (lf 3424615) (lf 106114751783057))) (node (node (lf 24740957921293) (lf 106115557138589) (lf 16175194349) (lf 138552827412566)) (node (lf 8191210140627843104918) (lf 14430101703) (lf 14093884496544902529086) (lf 8191210140627843104918)) (node (lf 1433773) (lf 5839052823) (lf 3375413) (lf 1433773)) (node (lf 3691405331) (lf 1876069) (lf 3252619) (lf 3691405331))) (node (node (lf 7674638256168252850312) (lf 34638576148511) (lf 2056419) (lf 138555109113976)) (node (lf 123705863938193) (lf 7315529805) (lf 141304358904033) (lf 123705863938193)) (node (lf 3288719399) (lf 15101288605) (lf 3506497) (lf 3288719399)) (node (lf 846777897163456660) (lf 1974503) (lf 3539325) (lf 846777897163456660))))) (node (node (node (node (lf 1204357) (lf 11437512784544503578646) (lf 2040037) (lf 3473791)) (node (lf 10403111059) (lf 69823216672799) (lf 8389599349) (lf 10403111059)) (node (lf 29140078370853) (lf 1679501) (lf 141304224686273) (lf 29140078370853)) (node (lf 7449468967) (lf 1843357) (lf 3293509) (lf 7449468967))) (node (node (lf 11074183301) (lf 136902151184567) (lf 139104396091621) (lf 2080894)) (node (lf 47832446984199) (lf 105015642808479) (lf 2039929) (lf 47832446984199)) (node (lf 1368103) (lf 62127843418129) (lf 3416479) (lf 1368103)) (node (lf 35737416622121) (lf 69825364418591) (lf 3211615) (lf 35737416622121))) (node (node (lf 11208417415) (lf 68723839311901) (lf 140203907735727) (lf 131953610063926)) (node (lf 981886983952621714) (lf 9445602263833815416992) (lf 1711436586065756268) (lf 981886983952621714)) (node (lf 127005875298439) (lf 6107619411) (lf 3457321) (lf 127005875298439)) (node (lf 106114751766673) (lf 8265145767599913156766) (lf 3244399) (lf 106114751766673))) (node (node (lf 9961593105863934074886) (lf 139100905971885) (lf 958515) (lf 139653010145376)) (node (lf 35736342749201) (lf 127008023109831) (lf 1153061709118554334) (lf 35736342749201)) (node (lf 7315267629) (lf 122060220809366) (lf 3359031) (lf 7315267629)) (node (lf 12282388627) (lf 13134604257418382180388) (lf 3473785) (lf 12282388627)))) (node (node (node (lf 1409359877) (lf 101717107957911) (lf 16712081577) (lf 1294366)) (node (lf 29139004465157) (lf 106115691405495) (lf 8389566517) (lf 29139004465157)) (node (lf 55528088969221) (lf 7449747535) (lf 141303419248833) (lf 55528088969221)) (node (lf 91277957943850287122137102) (lf 1679517) (lf 3162443) (lf 91277957943850287122137102))) (node (node (lf 1543577607) (lf 4228358203) (lf 1135037413527748780) (lf 100066161770526)) (node (lf 100615985488007) (lf 9371810785588751483038) (lf 8523849851) (lf 100615985488007)) (node (lf 56628540153895) (lf 16174948559) (lf 3244303) (lf 56628540153895)) (node (lf 62126769446957) (lf 123710025162959) (lf 3375461) (lf 62126769446957))) (node (node (lf 1122313) (lf 68723570745373) (lf 1080995317645164718) (lf 125357211287616)) (node (lf 10805813397) (lf 1876165) (lf 14020088513050675347516) (lf 10805813397)) (node (lf 1333091880732508196) (lf 14698602707) (lf 3244331) (lf 1333091880732508196)) (node (lf 8855301943827497320616) (lf 1843297) (lf 3408241) (lf 8855301943827497320616))) (node (node (lf 96217938911367) (lf 35738356244535) (lf 974899) (lf 138553766936676)) (node (lf 53330676293661) (lf 114362498449544) (lf 1148555359906676926) (lf 53330676293661)) (node (lf 12685025453) (lf 23086432342) (lf 3522871) (lf 12685025453)) (node (lf 11363716799950764785684) (lf 13208400242012121219142) (lf 3219847) (lf 11363716799950764785684)))) (node (node (node (lf 4630683653) (lf 855785096552530070) (lf 1941613) (lf 1572928)) (node (lf 99516339626117) (lf 106115691372703) (lf 8121147479) (lf 99516339626117)) (node (lf 99517413531813) (lf 16040730831) (lf 3162371) (lf 99517413531813)) (node (lf 16040468655) (lf 69825498701915) (lf 3342667) (lf 16040468655))) (node (node (lf 2617434119) (lf 68723839311931) (lf 69826572574799) (lf 125355600674856)) (node (lf 819742003734659206) (lf 1441187619047702560) (lf 8523833403) (lf 819742003734659206)) (node (lf 10846928735012546469894) (lf 15101206733) (lf 3227941) (lf 10846928735012546469894)) (node (lf 62126769446929) (lf 123710025097375) (lf 3539301) (lf 62126769446929))) (node (node (lf 11342520455) (lf 103916399665309) (lf 1657386792662171696) (lf 123159664394326)) (node (lf 86441664369572614550765582) (lf 56630687948871) (lf 1153060609606910140) (lf 86441664369572614550765582)) (node (lf 6789194545579406164104) (lf 14094467220) (lf 3391789) (lf 6789194545579406164104)) (node (lf 3959857203) (lf 1153045214564843680) (lf 3539313) (lf 3959857203))) (node (node (lf 7674566190327676371080) (lf 69823350956087) (lf 811091) (lf 139653412798566)) (node (lf 123705863954577) (lf 1794255) (lf 141304358969585) (lf 123705863954577)) (node (lf 15906218125) (lf 1794203) (lf 3408193) (lf 15906218125)) (node (lf 846777897163571348) (lf 1071983720075411622) (lf 3441021) (lf 846777897163571348)))) (node (node (node (lf 11074084997) (lf 106115288719541) (lf 68727060930605) (lf 1884262)) (node (lf 1237015) (lf 140200686117023) (lf 8523800631) (lf 1237015)) (node (lf 125906229502117) (lf 1712209) (lf 3252619) (lf 125906229502117)) (node (lf 16040583343) (lf 69825364451415) (lf 3211609) (lf 16040583343))) (node (node (lf 10134560903) (lf 35738221977645) (lf 13503521126143398363182) (lf 117659958689846)) (node (lf 87421711769747) (lf 7121298999747529801888) (lf 16980598971) (lf 87421711769747)) (node (lf 100616656707719) (lf 15101206673) (lf 3309863) (lf 100616656707719)) (node (lf 132504104607919) (lf 140202699612319) (lf 3457383) (lf 132504104607919))) (node (node (lf 86321394720901) (lf 139101174472885) (lf 17248952557) (lf 139652339056726)) (node (lf 8191210140627843104910) (lf 15503843527) (lf 14093884496544902398014) (lf 8191210140627843104910)) (node (lf 1532077) (lf 52232641470535) (lf 3391797) (lf 1532077)) (node (lf 12282405043) (lf 59930162274341) (lf 3375481) (lf 12282405043))) (node (node (lf 7674638256168252833928) (lf 69823216705591) (lf 2056403) (lf 139654620758136)) (node (lf 123708011454621) (lf 7315497029) (lf 141304358904001) (lf 123708011454621)) (node (lf 4228259887) (lf 2072795) (lf 3522881) (lf 4228259887)) (node (lf 1499191) (lf 2040039) (lf 3359103) (lf 1499191))))) (node (node (node (node (lf 1204359) (lf 11437512780695877238806) (lf 16711983273) (lf 3539327)) (node (lf 7748434236364146507923) (lf 69823216607263) (lf 8121131109) (lf 7748434236364146507923)) (node (lf 55528357437477) (lf 15906480269) (lf 141303956250849) (lf 55528357437477)) (node (lf 4228243471) (lf 15101173917) (lf 3342661) (lf 4228243471))) (node (node (lf 13221798021) (lf 106115288703145) (lf 139104396091565) (lf 125354795368476)) (node (lf 100615985488019) (lf 140200551833775) (lf 206716307161204) (lf 100615985488019)) (node (lf 30239724216359) (lf 62128917192721) (lf 3547567) (lf 30239724216359)) (node (lf 62125695688745) (lf 69825364353055) (lf 3318163) (lf 62125695688745))) (node (node (lf 13355901063) (lf 33538661785629) (lf 140203773452495) (lf 136351656640566)) (node (lf 1286173) (lf 1613893) (lf 14020088513050675347516) (lf 1286173)) (node (lf 1035923583082487942) (lf 6107586579) (lf 3522857) (lf 1035923583082487942)) (node (lf 132504104607917) (lf 9371954918371161194654) (lf 3285391) (lf 132504104607917))) (node (node (lf 87420906365063) (lf 139100905971869) (lf 1007735) (lf 126459138850916)) (node (lf 53328528793617) (lf 118211393151111) (lf 1153061709118554302) (lf 53328528793617)) (node (lf 7315234853) (lf 118211594469526) (lf 3408183) (lf 7315234853)) (node (lf 1482805) (lf 15906676901) (lf 3506553) (lf 1482805)))) (node (node (node (lf 2483101701) (lf 105015777091735) (lf 1974441) (lf 1376296)) (node (lf 99516339626131) (lf 106115691405471) (lf 7852564533) (lf 99516339626131)) (node (lf 55528894341157) (lf 7449731143) (lf 9482770506747171700960) (lf 55528894341157)) (node (lf 11879702695) (lf 2072733) (lf 3195211) (lf 11879702695))) (node (node (lf 2617319431) (lf 12819341499) (lf 1957999) (lf 125354929586206)) (node (lf 118208171532423) (lf 1581121) (lf 8389615707) (lf 118208171532423)) (node (lf 56627600613383) (lf 14027448465) (lf 3359007) (lf 56627600613383)) (node (lf 35737416572945) (lf 140202833862871) (lf 3391845) (lf 35737416572945))) (node (node (lf 1188959098322862084) (lf 106115557187765) (lf 1144045712428351662) (lf 126456722931776)) (node (lf 6936696433977169445004) (lf 1613957) (lf 1711436585663037500) (lf 6936696433977169445004)) (node (lf 1333088032240467976) (lf 14430134419) (lf 3260715) (lf 1333088032240467976)) (node (lf 8855234388183685070992) (lf 1585320401457250336) (lf 3441009) (lf 8855234388183685070992))) (node (node (lf 927837191354310790) (lf 69823350956091) (lf 1007715) (lf 131956831289446)) (node (lf 53330676293649) (lf 181425459019852) (lf 141304359002361) (lf 53330676293649)) (node (lf 12684992677) (lf 12765696389844703002650) (lf 3211583) (lf 12684992677)) (node (lf 11363716796102272647188) (lf 13208400242012121219110) (lf 3375485) (lf 11363716796102272647188)))) (node (node (node (lf 4630814725) (lf 828762948696850582) (lf 68727060930661) (lf 1753174)) (node (lf 10537312389) (lf 140200686117047) (lf 8121147447) (lf 10537312389)) (node (lf 99517145063557) (lf 14966972615) (lf 3187075) (lf 99517145063557)) (node (lf 12819226791) (lf 69825498701911) (lf 3211601) (lf 12819226791))) (node (node (lf 4764917767) (lf 33539064504349) (lf 69826572574767) (lf 126455112319016)) (node (lf 963857191810515078) (lf 11806208975238779502624) (lf 8255135803) (lf 963857191810515078)) (node (lf 10847144912193109417990) (lf 16174948557) (lf 3309861) (lf 10847144912193109417990)) (node (lf 91882494649641645491191824) (lf 140202833862815) (lf 3359079) (lf 91882494649641645491191824))) (node (node (lf 9731907717) (lf 139100906021045) (lf 1657386792661942320) (lf 126458199326806)) (node (lf 122606352326807) (lf 56630687883271) (lf 2089087) (lf 122606352326807)) (node (lf 385069) (lf 1761367) (lf 3457327) (lf 385069)) (node (lf 3557187603) (lf 6913040483) (lf 3424627) (lf 3557187603))) (node (node (lf 7674638247921714299016) (lf 69823350956079) (lf 811059) (lf 136355548954736)) (node (lf 123708011454623) (lf 14631420108) (lf 141304358969569) (lf 123708011454623)) (node (lf 8707709976289488437388) (lf 16846151899) (lf 3440961) (lf 8707709976289488437388)) (node (lf 828761849185206420) (lf 16711999717) (lf 3473789) (lf 828761849185206420)))) (node (node (node (lf 13221568645) (lf 101717107974313) (lf 68726792429645) (lf 1966192)) (node (lf 47832446984211) (lf 105015911309471) (lf 7986798679) (lf 47832446984211)) (node (lf 125906229436549) (lf 62128917192783) (lf 3293443) (lf 125906229436549)) (node (lf 16040452239) (lf 52232909938719) (lf 3227993) (lf 16040452239))) (node (node (lf 11208302727) (lf 35738221977629) (lf 13503584176538181550126) (lf 123157516910646)) (node (lf 102815008792731) (lf 9445602264933595545776) (lf 17114816731) (lf 102815008792731)) (node (lf 127005875314855) (lf 16174948497) (lf 3375401) (lf 127005875314855)) (node (lf 132503030849681) (lf 140202699579599) (lf 3539303) (lf 132503030849681))) (node (node (lf 95118293082253) (lf 106115557073053) (lf 9445818464107209818288) (lf 126458870415456)) (node (lf 8191210140627843072142) (lf 13893165191) (lf 14093884496544365527102) (lf 8191210140627843072142)) (node (lf 1532079) (lf 103367511432038389123694614) (lf 3424565) (lf 1532079)) (node (lf 12550840499) (lf 13134604257418382426180) (lf 3408249) (lf 12550840499))) (node (node (lf 1543675923) (lf 69823216705567) (lf 2056371) (lf 1543675923)) (node (lf 123708011454609) (lf 1712333) (lf 141304358772929) (lf 123708011454609)) (node (lf 7449485359) (lf 1794205) (lf 3547567) (lf 7449485359)) (node (lf 34638307680295) (lf 16711999657) (lf 3383707) (lf 34638307680295))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19fe07182730569 0x1372340c1dd0429 0x12741428683895a 0x5bc0b880ce8d0b) (w 0xa4414d81608d0f 0x11ac23884dc8523 0x16be2f985ae88e3 0xefc1b146898b9a)) (q (w 0x16662ff85988d17 0x1a361f88477040d 0x1a12347c5ff0ac9 0x17cc2f846918736) (w 0x1a5621884da8d27 0x137434bc4730409 0x1a6e0e982048d33 0x17bc34ec5ff0bf9))) (q (q (w 0x1a8616783548d3f 0x1a4c2e646a38136 0x1a9e22984c50d4b 0x1aa628185010c95) (w 0x1aa4331850b0ca5 0xa3c14c81608cc7 0xa661eb83ec851f 0x1aa62fe85ff0bb9)) (q (w 0x198431980f70ca1 0x19862f985748c67 0x194e27c84ef0ca5 0x12a2afc5e30abd) (w 0x1a3c2ad404b85c6 0x186c20286208d57 0x16a62d585a88d5b 0xd9a357c6610ab9)))) (q (q (q (w 0x12e426a46b185c2 0x1ad617183688d67 0x15ca35bc27509b9 0x17fc2f746b98bfe) (w 0x1af634785728d77 0x80a35fc1c102c1 0x80a0c1c1870306 0x11940f441878aca)) (q (w 0x17fc2e541e983e2 0x15442d3859283e3 0x7d22b2c15905de 0x22360c09303c2) (w 0x72c15f46c38126 0x1b1e17180088d8b 0x154a364c11503f5 0x177a2a9c1590a46))) (q (q (w 0x37a365c55d0be6 0x79410a46cd853a 0x1b4623b83e28d9f 0x157233ec49b0cf9) (w 0xb8c1b346d38be6 0x99e13381f48dab 0x17f236bc2a102c1 0x1b6615c86b98d72)) (q (w 0x15dc36dc5e30bc1 0x16da36fc4a70dbb 0x1b8e2d686e18bfe 0x562372c4b309b9) (w 0x7c42fe45518aa2 0x1b32373c4db03e3 0x1a52366c0f7076e 0x99a374c4990d72))))) (q (q (q (q (w 0x157c2fa426783ba 0x17d2375c1ed0abf 0x157c26446ed8bc6 0x1b0e04d86c28abf) (w 0x120a377c4ad0991 0xd241b2437386e6 0x184411086128de3 0x1bd613a82028de7)) (q (w 0x182a330c6610be1 0x157c0f546f7871a 0x18322afc48d0496 0x40c0a646f981d2) (w 0x1bf625c84e48df7 0x15a630185e30ad1 0x146a37fc4dd0406 0x1c06000854d0bb6))) (q (q (w 0x150a381c26502c1 0x95c38145438bc6 0x14942f884c884af 0x1c160e981ea8e07) (w 0x7da383c46f07c1 0x74c101470983ba 0x148629185208e17 0x7d414f816f02c1)) (q (w 0x148e0ee868103ee 0x1912386c10b0299 0xad2322c641082e 0x1c460f6870f8d5e) (w 0x131a389c4c102c1 0x107426347158cc2 0x147428d80008e2f 0x61e29481868a37)))) (q (q (q (w 0x14760cb818f057d 0x1312294c0bf01b5 0x7740f9471985fa 0x151e29385468e37) (w 0x158a38ec5270ad9 0x1c040ac45278a4e 0x1c7e20a84c48e03 0x1c22390c11d0e35)) (q (w 0x15340ac47238442 0x1c9623b82028a9b 0xbba393c46f07bd 0x93c0b045918b22) (w 0x98c12a81608e53 0x1cae33084ce84ab 0x19e22e8c5d30ba1 0x1c3227ac4ef09ea))) (q (q (w 0x940fa472d8362 0x1cc60b781f48e5f 0x1c6a37ac49d0de9 0x88434047338442) (w 0x1cde23984dc8e6b 0x145628b85150001 0x139a28bc5d30a89 0x11b410045458972)) (q (w 0x74c10342018412 0x1ce602f80788413 0x7b439dc4730991 0x1496292855d0be2) (w 0x13122aec70f03d5 0x92426345f1882e 0x964394470f883a 0x5be0b782688e53)))))) (q (q (q (q (q (w 0x1cf626c81f108a9 0x1af615c86bd0401 0x53239fc3b10de1 0xd241aa47418a8e) (w 0x1d162ff85ac8e87 0x1d1e1d2827909b9 0x7bc3a4c47707c1 0x15fc2f185630b62)) (q (w 0x11522b1c5fb0bea 0x6ec39446e78dce 0x13623a5c2c30582 0x2ec2b2474d8862) (w 0x1d142fe40b98172 0x7c422b45fd87c6 0x71c22d81768e8b 0x1d462f186028e9f))) (q (q (w 0xab23a9c50b0951 0x2da3aac15b02ba 0x582001c0050006 0x5b40e740058892) (w 0x1d5e16182c1032a 0xd8a3acc6ed0b61 0x1cbc399475b875a 0xd3c1b3472f83ba)) (q (w 0xd9a3afc0ab0ebb 0x97c0b047618692 0x1aec2db476384a2 0xf5c20b83ef098e) (w 0x4840f945b78916 0x85a35dc15d03be 0x173a3b2c0470092 0xfbc2dd84550bc6)))) (q (q (q (w 0x16da3b3c4170b9f 0x1d9a2dbc4ad0862 0x1a123b3c3d70862 0x11cc1054769874a) (w 0x174c301856b09c6 0x138e2dd85bd0bc6 0xb0a344c68908a9 0xa4c3b1476b837a)) (q (w 0xfb23b6c2c3058a 0x15b4105476f88de 0x181c1f7857f08ee 0x28c1d2876909c6) (w 0x178c2d8420b850a 0x13343ac83e089c7 0x13362458421020e 0x16ea2b6c41509a9))) (q (q (w 0x71c14745b18ea2 0x16f23a8c2c1058a 0x93426645bd8ba6 0x1dc620b84c6899b) (w 0x5ba2d9c5d30b65 0x5be0fb81f5045e 0xa3c3b9c18f0585 0xa3a3bac2590e52)) (q (w 0x1dde16082c5038a 0xa3c0dd80690341 0x1ddc12c87290eea 0x50e0a182128343) (w 0x13242f0c6ed0bc1 0x13641ac83f28ddb 0x1dd6146816086b3 0x84a05fc0bf0461))))) (q (q (q (q (w 0x740fd4231852e 0x148400047798036 0x8cc13582c08a43 0x1df60de87288ef7) (w 0x1dce14987730425 0x82a0a2c145042d 0x1a406f420b8862 0xab611782ac8eff)) (q (w 0x9a236bc2a70dad 0x47c0fb415f82be 0x1e060cd8212823f 0x1e0e25c82a709ce) (w 0x7743408197042d 0xadc35c84e08f0b 0xf5c1f747878862 0x1a043c282ac8f13))) (q (q (w 0x1cc639881f6855b 0x1e1a3c5c3af06c9 0x15fc2be478d8362 0x15fe1eb83f08afb) (w 0x7d43c285230559 0x6cc30f42ad83ba 0xa5c34045238c12 0x7743c182568f1f)) (q (w 0x1e0e38984e684af 0x1e4601f804300e5 0xa3e07b828f0585 0x84a105c4a30415) (w 0x178c2dd4793808a 0x98412981608b77 0x105c39582b684a7 0xade24a867c84c3)))) (q (q (q (w 0xbb233ec4ad0e8d 0x1114389474785a6 0x18a2222c4eb09d2 0x1b62314c673048a) (w 0xb1233ec67d04f2 0x48236cc259038e 0x1e3a0b8c02302e2 0x884397478f843a)) (q (w 0x1e5624c86948e5f 0x158a35bc49d0d6d 0x3cc3bb4563891e 0x1bfe24e86fe8eef) (w 0x1e32130c48b04c1 0x12643c3478d8932 0x19f624d867c8f0f 0xd620d0c0f30341))) (q (q (w 0x147c0004359893e 0x628c80008a3f 0x56228cc54902b1 0x153c0ac45498a96) (w 0x5a62aa816882b3 0xbba0c6c5570319 0x163c177454b8b1a 0x15562c982ee8a9f)) (q (w 0xdba177c59505dd 0x16841b745578b46 0x16362eb847886df 0x14ba23cc5d908f1) (w 0x17cc0b4452f8bfe 0x6362e9818c82d3 0x155a2c6c5e30b19 0x17ac2e145578b56))))))) (q (q (q (q (q (q (w 0x14662f585188b1f 0x14ca2a5c5eb0a95 0x17b400045338bda 0x15262f685488003) (w 0x14d22a7c5ed0a9d 0x176c29d45358bb6 0x160e2ed85828a77 0x167a2c5c5db0b15)) (q (w 0x171c0ac45938bb6 0x16162d3858482b3 0x155228fc5a70a3d 0x12643b345558b4e) (w 0x167e24c85b68b2b 0x1204267841507d1 0x1b7c15d43e986aa 0x168608583e48903))) (q (q (w 0x168e08586d103d5 0x4240eb81d50e01 0x168a2d3c1e903da 0x168e24786d30b5e) (w 0x149c271874903d5 0x105c26385fb0bea 0x8122d5c48d0216 0x1dc22dbc2730146)) (q (w 0xecc17b45c38916 0x1a4c26245c78756 0x105c25687690c02 0x1cc413481f48ba7) (w 0x7b2134c47f0982 0x175e0e984a70d96 0xad22ecc6d70429 0x7da2edc4a70dba)))) (q (q (q (w 0x121c33645e3822e 0x122c2e945eb890a 0x15842d983e08ba7 0x123c2d581eb08de) (w 0x1dd22f6c4170216 0xb1416081bb038a 0x16ac23985ec8be7 0x17b611982ba8b57)) (q (w 0x77c0f9c02503e5 0x1cac15d45ff8d76 0x19b60d884170916 0x1a4c1f0846f0989) (w 0x13a235dc48b0b5e 0x17fc0fa46cb8972 0x6ec0b045ff83be 0x4b41f741c5838a))) (q (q (w 0x1b92368c3d70862 0xc8417746dd872a 0x1064229431f863e 0x1b9609687888dbf) (w 0xaea05fc1df017d 0x2a4043472b8362 0x2f40f08087869e 0x76c1024749811e)) (q (w 0x1dc610e871a8ecf 0xfc20b5c16b0241 0xb7c1764775825a 0x1b4624e86d08f2f) (w 0xbda345c2db0d15 0x1e6e1c5879986fa 0xd8a3cec3490d16 0xfb23cfc2db0782))))) (q (q (q (q (w 0x1e861eb84310932 0x81a3d1c4730405 0x17c039412b8256 0x2bc35a406780ce) (w 0x1e9620b83de8d6b 0x143a3d3c4ad0b85 0x143e16282bd052e 0x132236ac0af0da9)) (q (w 0x1eae11d87a98962 0xdfc3d6c38d05ed 0x1ec61a4868b0f5f 0x1ece0be817f09b5) (w 0x7ec0fc81dd0455 0x1ede17083628f6b 0x161a211c1650845 0x543dcc2c90a42))) (q (q (w 0x77410e81f48f77 0x13c627886fc8f7b 0x1112365c2a90d95 0x87414b82bf04b2) (w 0x11dc1f847bf89fa 0x1f0e0be82028f83 0x1e2201bc03707e1 0x17920bdc17f02f6)) (q (w 0x9743de45b38b66 0xde01a80368f8b 0x80a3e3c2f90591 0xf5c1ef47c984d6) (w 0x108c2a985c08f97 0x15fe249857e8847 0x53a2e0c727098d 0xe4c1b447cd8026)))) (q (q (q (w 0x1f4604e87cf85a6 0x136a3e9c39909b9 0xc041c847d5896a 0xccc03c47d786aa) (w 0x172421e433380d6 0x1efc0e384448fb3 0xafa3dfc4fd052e 0xa2a3edc21d052a)) (q (w 0xb8c1b1428b8ae2 0xb8c05983668ae3 0x1f762be82b485c7 0x137e270846709bd) (w 0x137a270c2b90d72 0x11cc35b47df8b62 0x1ade347869d040a 0x11123f0c4a10dc9))) (q (q (w 0x1e0a222c4fd0522 0x13f40e381bd0522 0x96c04c87bc8f07 0x13143ac83de8f7b) (w 0x1f8e245841f05f2 0xf5c372830f07e1 0xd52187c12d0942 0xd243db47e58596)) (q (w 0x27416983688f6f 0x1fa61b883c88fcf 0x2d23f5c4bd09a9 0x2d61b28363008e) (w 0x155238ac7150569 0x16423f6c399072a 0x14fa1cac399072a 0x127426d4187830e)))))) (q (q (q (q (q (w 0x1ace27786b28fdf 0x6843a5819d0e51 0x582079c0f30eee 0xbda0d0c1c7037a) (w 0x12843ba41c785b6 0x7e40b880ce8e97 0x1ade24e86b68eeb 0x1312351c3490d45)) (q (w 0x9d435b4777895e 0x1fc604983548d6f 0x7d237dc5430df5 0x67422641f383e6) (w 0x1fd618186b28fe7 0x1ba625686e90571 0x11522b6c2330ad9 0x17441f087890296))) (q (q (w 0x1fe625684d88fef 0x12b43fdc48b0be1 0x26412a81f48ffb 0xe6c13c84e08fff) (w 0x15f42f686b289c3 0x1b942e785bf082a 0x173e28184a8882b 0x80a01cc03905b1)) (q (w 0x17b625082710262 0x1e2099c133040d 0xbda00cc07b0032 0x1b961c0807986f2) (w 0x20061da832b07a9 0x126421884ad0e79 0x140628084a88e7b 0x1b9a401c4f70951)))) (q (q (q (w 0x1e0a373c417095a 0x13e425447838882 0x20161a482e289f3 0x1a0c25687030c01) (w 0x10c426f47038496 0x202613c839b100f 0x202e36c82910581 0x1ca3acc759099d)) (q (w 0x1a0a406c069031e 0x6743c0480f8936 0x7743c98734833b 0x1e4e02281468f03) (w 0xfde21883f70c6d 0x1e923a6c4990e99 0x114a3d2c3d70916 0x67438941f183e2))) (q (q (w 0x67636b84eb09d2 0x136a408c18f028d 0x98c39048138b62 0x205605987608e43) (w 0x177240bc3d707c1 0x9042d548198d1e 0x20761d984ea9037 0x914377481f8886)) (q (w 0x20862ef84a68ddf 0xd9a3a0c7410b69 0x6bc15c482385b6 0x3d607a83d4904b) (w 0xda2413c34906c5 0x312173c0af05ce 0x1fcc27440c586ea 0x1c7437a437589ca))))) (q (q (q (q (w 0x2241f447f38b7e 0x20a60f581ed0206 0x1ac2415c2cd0e85 0x10943f546b18692) (w 0xc4c18a84ea884b 0x1c5e1218716862b 0xbb207ac3b701e9 0xd2434547eb8626)) (q (w 0x20b6135821a8d17 0x12a21a6c34d06c9 0xd243c5482f89de 0x20c617983c88f17) (w 0x7d2419c2450901 0x4643844835843e 0x15c1764709843e 0x95415180be906f))) (q (q (w 0x6fc05fc1610e26 0x6e435f47138392 0x9f414185648373 0xfc40c281348d7f) (w 0xcd417b413587da 0x1b5c2a243358656 0x12b412584c88a8b 0x29409581129073)) (q (w 0x15442a6851f0a6a 0x67c18d844c9077 0x1dce23f8772889b 0x178a41ec2210951) (w 0x38c2ed483f8136 0x17942534841848a 0x77441f48438a2e 0x2064253483f843e)))) (q (q (q (w 0x1f7e3ef83ee9033 0x1b6439482910ed5 0x8942e7476b9016 0x211611284f89017) (w 0xeb61d682db06c5 0x1e022d8c5b10e99 0x128c2db42218442 0x168624785a08b6f)) (q (w 0x20e2134c4b904d1 0x125c2eb4781891a 0x138607484e08baf 0x17023b5c4fd0ed5) (w 0xbd41e545c18916 0x12242eb43c7878e 0x175e24687028797 0x1f7a381c0830eb9))) (q (q (w 0x123c1f1475d8932 0x1c023efc3d70216 0x5f4116807f006e 0x81c0a681ef03d6) (w 0x1c742a385270e16 0x1c0609684a103a6 0x1c040a6816303d5 0x4b40e985470a4e)) (q (w 0x6240c3814c8e03 0x1f8409684a102f6 0xdc03f851e82f7 0x7bc1f18207002a) (w 0x14fc36985af0d1e 0xf5c0e9848f0a82 0x61e096810b0942 0x149c380800d03dd)))))))) (q (q (q (q (q (q (q (w 0xbf4164453f83a6 0x16d41f183e10022 0x16140c3814f0a7e 0xf5c096848f0aa2) (w 0x5ee08581d302f6 0x61e25b834708f1 0xbf42c885830591 0xd1c0c387b8868f)) (q (w 0xf8417e816502f6 0x123c29f85b507c6 0x53c018814d061e 0xf5c250812d07e2) (w 0x61e39283ee8063 0x19c20bec17f02fa 0xea21a3c495093e 0x81a1d4c54f0b4a))) (q (q (w 0x18f20edc09f03b6 0x19621f8c495092e 0x11e61f886470946 0x205a25bc7070b85) (w 0x141fa45418eb2 0x160e27786fc800b 0x129a2c2c1dd1069 0x1d1426f45a58d52)) (q (w 0x196616788368c7b 0x1aa6259839d09b1 0xe761ce83a30ac9 0x1cda279c4f30d95) (w 0x101c33446cb88da 0x101c33346778cee 0x3a438843ff87fe 0xe6c26e84630d96)))) (q (q (q (w 0x129c310440784f2 0x1b6c1cd84dd08c6 0x3a413c82b50aee 0xd9c18b87e88dfb) (w 0xdb42c98590862f 0xfdc31a45938642 0x9e426f880907fe 0x103433b43f78736)) (q (w 0xfde25283f70c1e 0x1fe03f808101a5 0x1464087810507ed 0x3540c584dd096a) (w 0xe6c13c84df01d2 0x34e252836c8103 0x14b42c8832300c9 0x34c1af80330a36))) (q (q (w 0xc441e780810b36 0x4c23880d50316 0x14bc074807f0b32 0x9e41cd84df0dba) (w 0x10f408281348067 0x44a032c5c50a9a 0xf7c298808182a2 0x1940ab817f030a)) (q (w 0x164417d8323009e 0x14ac18687c7063e 0x148429e83cf0b02 0xd6c050851b0a3e) (w 0x1b7426f86cb0b6e 0x137425a846f08c6 0x9e41cd80e900fe 0x12942cd836d0026))))) (q (q (q (q (w 0x5fc1ef808080cb 0xdc21e408182ae 0xdb42ce85330102 0x164c2a582fb05f2) (w 0xd401683cf061a 0x1942c785150142 0x129423784630066 0x3a403f86e10026)) (q (w 0x137c36e852f0d1e 0x16a413c839b09ba 0x15dc2bd85af0a86 0x3a415a85730aea) (w 0x157437e840704f2 0x137423186cb01d2 0x1572016c2790736 0x19ac20086390216))) (q (q (w 0x1044019c67107f2 0xb423084990922 0x9e4074839b0d96 0x42c4158666806b) (w 0x2241fe86370cae 0xcc01a87110aba 0x118424d84990922 0xe6c13c86cb005a)) (q (w 0x1f74303402d81d2 0xb60748279005a 0xce1eb84310eb9 0x14da01ac5150a55) (w 0x1862032c1130a3e 0x2061b5807f8706 0x1b84103847707dd 0xd3c05583648143)))) (q (q (q (w 0x35608581ee81a7 0x43e24884930ce9 0x7ac0f6801300c9 0x136418584528027) (w 0x17442ee869d086a 0x87c38d40658bca 0x4d636b84ec8227 0x1a520abc12d0e15)) (q (w 0x10c4373417f895a 0x12b437684a68317 0xad6421815283db 0x85217dc12d02a1) (w 0xf82188c2130f26 0x12b4262431f8e82 0x1a7436582028647 0x80e2f485dd0e3a))) (q (q (w 0x1bd21a7c1dd0425 0x1c7424c812d0f82 0xd7e2ee86e10bd2 0x129a01ac035009d) (w 0x14d42a6404f890e 0x118c37f436d8222 0x80e10184a708ca 0x154c2e443df8726)) (q (w 0x205c371817a87ef 0x16ac12482390216 0x131a1ffc48d082e 0x52c1f74407895a) (w 0x52e2d785bb102e 0x17dc37084e30fed 0x10361eb85ef0bea 0x170c22a82b10f29)))))) (q (q (q (q (q (w 0x16f434985cb0c0a 0x10c420b85b90dc2 0x1aea21ac7a1095a 0x7aa21ec10b082e) (w 0xaca229c10b091e 0x118624c817f0d72 0x1362238c1d503d5 0x1f521ccc3990872)) (q (w 0x6040a8443984de 0x12d6058873e82a3 0x159226ec21f0d01 0x12b43a6416382c6) (w 0x12442d286828a2b 0x106c2624521890a 0x1e5220dc5df0d26 0x11bc1f7452b8ede))) (q (q (w 0x14be218874d0a5b 0x13a28dc0a50a35 0x14fc0a74533892e 0x13ca29ac10b07ae) (w 0x6640a344f3876e 0x13aa29bc0df0086 0x131a29ec2a909f6 0x12c4263453f8842)) (q (w 0x14fe121853e8963 0x186430583890c45 0x7660ec85508713 0x582258c2350961) (w 0x8542a5c28d0526 0x3600687cc8abb 0x11c226fc43709bd 0x11cc26244718472)))) (q (q (q (w 0x41412381e88af7 0x163e14b84e88b03 0x1d9a2c8c12d07e5 0x8743094593813e) (w 0x186407b860c8b33 0x16760d884588b37 0xea22dbc2710aa1 0xea635f856504f6)) (q (w 0xb0416281c10521 0xa440dc82c28383 0xa4615581608373 0xf8a2e2c241099d) (w 0x105c1f245c987ae 0x1b5c12a86c887cb 0x39430445f7854e 0x94412f81b88c6b))) (q (q (w 0x18b20dcc4ff0382 0x46408941c181ee 0xa9414f81608233 0x23c04a800884a3) (w 0x70431f425f8c16 0xa7e21b84da8383 0x10de128852902c1 0x22294c7b30565)) (q (w 0xab2316c0ad014e 0x15760ee87310aba 0x19a2e1c6a50b85 0x10c43b7405180a2) (w 0x17c639385f080cf 0xbda028c1c300a1 0xc3422a41c3870e 0x112c276463788b2))))) (q (q (q (q (w 0x14a613b85288c73 0x2233bc8130f11 0x128c32146958eca 0x3f40dc46a5893e) (w 0x1ae619384568373 0xc22dbc26d0b6d 0x16d42d685470dc2 0x74c1eb810b07c2)) (q (w 0x84c28e83108b5b 0x16062c085a68a3b 0x169e370869d0a5d 0x68235fc04d05d9) (w 0x116c2a24425884a 0xa8c148445b884e 0xa8e19780748523 0x7322a2c689102d))) (q (q (w 0x64e03e80750326 0x15a60ab8569100d 0x1aa2344c10503d5 0x128c0ed46a98936) (w 0x1b2624887f883b7 0x164a191c4850645 0x59421145938946 0x1b8e24284a68847)) (q (w 0x5fa0c5c4990315 0x12840ab417f8932 0x1646250859082af 0xe62373c48d0e1d) (w 0x122c1f243998932 0x171624685c487cb 0x17da22dc45d08b5 0x12642d3445d843e)))) (q (q (q (w 0x5f6098817c8b4f 0xc2297c4990a5d 0x12742b440318216 0x17de251883a8ad3) (w 0x5f2028c0f100a1 0x123c2d6417d8942 0x1aae35581568b5b 0x1bb6128877f086d)) (q (w 0x36a1fbc3f7087d 0x3b4305443f8182 0xf0c15586388deb 0xa8e03582a28c73) (w 0x99a37ec2d30d7d 0x4da133c60b04be 0xe3c3054137805e 0x1c061fe86208dff))) (q (q (w 0x1852383c2250951 0xdac380470b9016 0x1c3e03580de8e03 0xa2a380c70100fd) (w 0x6440b0415982b2 0x8dc12385508517 0x1c6e1b586188e23 0x188206ac48f01a9)) (q (w 0x4142fb47258102 0xf12082c1d30216 0x186a179c2f105e6 0x17de08583c587f2) (w 0x1f62095c0a50255 0x23428f47278aa6 0x1eea388c7110116 0xc20ebc1e903ae))))))) (q (q (q (q (q (q (w 0x145c2de80d5011a 0x74c2b3856b0da6 0x72c11382be8063 0x7a6051860c811b) (w 0x151c293800d01a9 0x42c2d688170b6a 0x3609681d3091e 0x74c006856d08a5)) (q (w 0x112c14d881c8acf 0x112e227845e8537 0x14d62a3812d0a69 0x159a2b6c3b307a9) (w 0x6fc0b045ad8d56 0x4de09b814c837f 0x4b42d346ab82a6 0x1cde0c481588b4f))) (q (q (w 0x42c22981d70b45 0x1aa621886a883af 0xfb204fc09f0a35 0x18721aec47506ba) (w 0x27c09944758e02 0x9b42db854d0a3e 0x4fc10f834e813f 0x3543888452827f)) (q (w 0xaec3578452869f 0x47a28dc0ed047e 0x1784253451f8136 0x5cc22d842a8b6f) (w 0x1ccc35987f507ce 0x8943a9417384ae 0xf9e0d8851a84af 0x19da215c41708a9)))) (q (q (q (w 0x116e24e82830262 0x1b643a8877d051d 0x19de1d5858e851f 0x1972357c5af0f95) (w 0x11942bd465d8922 0x132c23184ce88cb 0x15ee05580088997 0x105c00946b38166)) (q (w 0x52c3014013883a 0x1454218873d0c02 0x52e20b848b07ae 0x1b7a20ec2490d11) (w 0x8fc01646898642 0x78e0f181a0805b 0x2da230c1b108c1 0xee417b46d98106))) (q (q (w 0x162c2a646df877e 0x90415942d985b2 0x12442d284da8e03 0x132a39fc485095a) (w 0x9f43ea43dd87ba 0x138621884e08e83 0xe61f7803907d9 0x11523a2c2850ad1)) (q (w 0x105c21884ad0b86 0x1bb605886ec8b87 0x14ba3a8c4310e7d 0x15ac38e85bd0c0e) (w 0x15ae04e83688a5f 0x11623a9c05f019d 0x120a3acc3270366 0x114118475d83ba))))) (q (q (q (q (w 0x1d960ee821d0f1e 0x198626586610e55 0x1b4c349873b08a5 0x1d9e23784c88e77) (w 0xc7e09683d7063d 0x8223b7c0f71001 0x6ec3b14209825a 0x1df60d8814c8377)) (q (w 0x1c021a6c3bb0699 0x941aa47018362 0x1dfe1a48027804e 0x33a3adc2e50eb5) (w 0x1fc23c4c083010a 0x3ac15d47938696 0x39441242bb848a 0x1eee0fe86f28f2b))) (q (q (w 0xc4c1a147c19006 0x1f1e1be81c68687 0x170e2e1877b0315 0x9ac263869f02fd) (w 0x68c16282c30466 0x12b424584170b86 0x67e0cf806e8b87 0x1dee24c88130fc1)) (q (w 0x12b4342869f0ff5 0x1d5e3ab84e68d0b 0x153c1ca84b30e99 0x1dea1cac5890b16) (w 0x1c74096849d0f46 0xd9a259c7e10b7e 0x1bc41dd854f838e 0x162e05883490716)))) (q (q (q (w 0x61e38e85bb030d 0x1fea2ddc3930d6d 0x12640a546b7881a 0x78e0f182be8ef7) (w 0x180a36fc38d0dbd 0x127426d8607030e 0x1e8e1638742830f 0x1b8434e83950071)) (q (w 0x1db40dd85f2872b 0x6f412984248377 0xdde1bb8482837b 0x67a212c5b70645) (w 0x9d43f7419f8636 0x17ce04487428637 0x10c4370869d0a55 0x121424881ec8a57))) (q (q (w 0x16962d2880683db 0x6f201bc0370265 0xb4c1f641338a0a 0xfb634b831a837b) (w 0x20c207ac33d01e9 0xefc278469785e2 0x3c437644438886 0xba6174836689e3)) (q (w 0xd9e0f280ab042d 0x1482357c6af0b99 0x30c04346ed8736 0x30e2428406810f) (w 0x71a203c4bf06e9 0x17023b6c38d06fe 0x11522e0c5af0d26 0x1ac2357c4310d5e)))))) (q (q (q (q (q (w 0x84a3e5c2cf0d66 0x4a23fc4ed08fe 0x1324267846f006e 0x1c7429386930dc2) (w 0x17a42ef85dd0116 0x125c24284a70796 0xa2a009c24b03a6 0xde0aa822f02da)) (q (w 0x123438b84730839 0x177c34985e90a4e 0x55615b865c8117 0xdca117c0110591) (w 0x254014428b86a2 0x1626080048053 0x152c394811d0ee1 0x1cc42ec82ac856f))) (q (q (w 0xe0417b42ad83ba 0xaee0d782ba86a3 0x90c1598165098d 0x203c0c487f882cb) (w 0x556252815486e7 0x19da14dc4ff0535 0x12743a044c7897e 0xade14982b6899f)) (q (w 0xd72095c4a30255 0x13bc0b9435d88d6 0x1076246841c82e7 0xa3a002c47b0009) (w 0x1264295428f8a1a 0x14ae245873a88d7 0x27a0ebc6d303ad 0x59c382409f893e)))) (q (q (q (w 0x149c24282490186 0x17662ef86930bd2 0x84a0adc15b02bd 0x5320afc21d0a96) (w 0xc2c364465d8f86 0x6241f9430b861a 0x15b417b430d8302 0x15b61bc8381066a)) (q (w 0x1d0a259c4310965 0x87c2f1467785a2 0x1b8434645e383ba 0x1a362f485dd0e3a) (w 0x73a04fc5ed013d 0xb040b687570ee6 0x85a0b6c2970586 0xa1434c41cf83ba))) (q (q (w 0x8cc08185408583 0xb0e20b81f503ee 0x5d60ba83070859 0x1ff2183c39706e5) (w 0x1b8c1b9c5df0d26 0x4a41f745418922 0x7240df44338866 0x6e00d8742837f)) (q (w 0x13fc0dc81bb02d9 0xd7c3f3820082db 0x17a438e8275025a 0x6ee17a84068373) (w 0x97409985ff0341 0x151c32e41338396 0x18420e4c1270e3a 0x16c0b441cb8e52))))) (q (q (q (q (w 0x5a612e861080b7 0x2217ac4410a79 0x19c3a6435f85d2 0x9a6134861080cf) (w 0xb1216cc2d90e95 0x22162c25d0266 0x1a82048c0970122 0x158c2624097812e)) (q (w 0x14f6205861e880f 0xde41c083ad05ed 0x2a437843ad8692 0x158c04b80088ac7) (w 0x6322b1c3490d6a 0x60c21d813102fa 0x20fc30841318506 0x60e1a2836e82fb))) (q (q (w 0xbb20c6c21d0c21 0xbb2024c049007e 0x78c28e436f808e 0x14762db80c283c7) (w 0x14722dbc24b0c15 0xbda2ffc4890496 0x143414b84c7103e 0x159405c8182898f)) (q (w 0x9fc143841f0db6 0x10941eb84a7099a 0x18741d284ad0a42 0x182c30d860d0c4a) (w 0x554311860f0c2e 0x100c3b783830bd6 0x103c03c830907f6 0xe04263850d070a)))) (q (q (q (w 0x86203cc61f075a 0x112a01fc03f007a 0x152c14981a10852 0x184205cc2f1051a) (w 0x88c36241558f7a 0x9fc14385648307 0x1b0c055855c84ff 0xd2435182e30012)) (q (w 0x184410e836b0c2e 0xa1e03c861909ae 0xafc04687831021 0xbcc02b857a811b) (w 0x100c0ba842d00ee 0x35c080833f08be 0x13f43b587bf0f1e 0x68412c825b043a))) (q (q (w 0x66c0cc8141049e 0x189203bc6250e52 0x77410e80770462 0x1d94046823080ef) (w 0x1dc312829709fa 0x87403c861f050e 0x2e203bc61103ba 0x23614b833707f6)) (q (w 0xcfc17680530011 0xd4c36081010d2a 0x4cc0f987db019a 0x141412e87c5058a) (w 0x184410e81dd00ee 0x48a03bc0790c3e 0x841aa4027804e 0xd9c30b4021859e))))))))) (q (q (q (q (q (q (q (q (w 0x185a05cc1470012 0x1bc430b40cd8166 0x113c18c80b9019a 0x84031833f08be) (w 0xa4c1fd802702ee 0xa340d0854b011a 0x20426a840308fa 0x14142a58427071e)) (q (w 0x83c2a786168043 0x11f404680810042 0x152c21384d50976 0x187c03b81e70a0a) (w 0xa4c129861f081e 0x186c08588168043 0x68422f40278c1e 0x120c18c84bd09a2))) (q (q (w 0x208c16d820d06c6 0x14141a4879b065a 0x60c20183d903c6 0x8630f85050042) (w 0xfec01080810c2d 0x16cc02740218c3e 0x122430d861d004e 0x532013c3fb021e)) (q (w 0x7540eb8423025e 0x149c2d1845305fa 0x13c2f485df0a8e 0x183c30d861d0216) (w 0x130c1fd8027021e 0x8412981790466 0x187c20180770c3e 0xa22010c61f081e)))) (q (q (q (w 0x10fa013c5490ade 0x42c35d4063877a 0x23605782e880ef 0x154a05cc2250c29) (w 0x3f40b640cd8486 0x406153814281af 0x12da087c6b306bd 0x105c24585af0d26)) (q (w 0x4ce06280ce8247 0x5061c3837b05ed 0xf9a0a1c1b10855 0x1a4c2f8416d83a6) (w 0x5d620b848b0b5e 0x5e613a827107ed 0x149c0e4812b069d 0x128c08581d30e3a))) (q (q (w 0x66e122866c8307 0x105c2e083dd0245 0xaac06e41a18d26 0x9543a940dd80d2) (w 0x23c05e80dd017e 0x33c02f80be811f 0x26430840bd81ba 0x1fd41b882f68133)) (q (w 0x168417c84588393 0x78e34f87a683ab 0x39c1e741e78a2a 0x17bc190839481cf) (w 0x10c420b87fb0d4e 0xe6425683d70932 0x4b43be420d895a 0x8c612d8610843b))))) (q (q (q (q (w 0x6ea114c2290c21 0x1ff20ddc3fd0756 0x836245820d0d3e 0x139422f84ab0e3d) (w 0x7ce0f98610849f 0xd52129c3c30e1d 0x2a41b4425b88fa 0x1c7434e83ec8153)) (q (w 0x127413a85e90bba 0x9c6161861084bb 0x1842143c48d0a49 0x78430842898e6a) (w 0xaae397861083c3 0x1842131c2630c21 0x454308411b8236 0x7de0fb8610822b))) (q (q (w 0x184215fc6810c21 0x96430841f583ea 0x7e60fc861084b3 0x18420fdc1fb0c21) (w 0x24c3084095812a 0x26e04d86108127 0x1842113c2270c21 0x87c3084117822e)) (q (w 0x7760ee8610843f 0x18420efc1df0c21 0x994308411d823a 0xb0e399861084cb) (w 0x184212ac2550c21 0x1e3c30842c58e46 0xba63bc861085b7 0x1842178c7310c21)))) (q (q (q (w 0x1e14308416f82de 0x47e08f861085e7 0x184217cc7490c21 0x1ffc30842fd8f6a) (w 0x3ce07986108633 0x1842110c2210c21 0x1c84308432d8eea 0xcfe3518610866f)) (q (w 0x18421a7c7090c21 0x1614308435f8e26 0xe56361861086f7 0x1842089c1130c21) (w 0x1574308439989ba 0xf3e2cc8610877b 0x184212fc25f0c21 0x46430840bf817e))) (q (q (w 0xf7622e86108233 0x1842133c2670c21 0xa3c308413f827e 0x5ce0b98610851f) (w 0x18421f3c83d0c21 0x1e4c30843ed8eba 0x109636086108847 0x1842213c7650c21)) (q (w 0xab430842b7856e 0xa60148610855b 0x1842214c51f0c21 0x73c308415f82be) (w 0x10ae2f18610839f 0x1842047c08f0c21 0x10c401c40bd817a 0xe8413f403987ae)))))) (q (q (q (q (q (w 0x1ecc0b1427f874e 0x19422a8777045a 0x17442ef86930a3a 0x177434e873f0bca) (w 0x121424884a70836 0x9143304065895a 0x8a4006861282c7 0x182c0b186150172)) (q (w 0x105c1ea838501c2 0xbdc31183b30656 0x187c1c083830952 0x183c0dd83fd0c3a) (w 0x13dc202861b0822 0xe0c311400d8c42 0x8b61c1867a8377 0x14b2195c3dd027d))) (q (q (w 0x8d406643a188ce 0x2f406e8254819b 0x37620b84ca817b 0xe9e176803d0ec1) (w 0xf7625382870bbd 0xe72216c1ed0c45 0x596256868302ca 0x5d43d5801706d9)) (q (w 0x5d620b86930d76 0x192a1b6c0810c45 0xa14019443f875a 0x9d4259444b8736) (w 0x78e0f1817e889f 0x61c23987f30741 0x6cc31e418784ea 0xa3a0d9c431064e)))) (q (q (q (w 0xbfc1c8428f81ee 0xe46125828685ff 0x28e09680a30d79 0x185a229c32f0f2d) (w 0x784241445d8e36 0x114e029845288bf 0x63615b818d0431 0x20ac19f80930011)) (q (w 0x4bc09485808127 0x16e42fd83f30a4e 0x10c425682870992 0x5ca097c24b091a) (w 0x13ec40f41738f76 0xa1e08d81f88433 0xcce1af805d0665 0xd7e1c5879f0f31))) (q (q (w 0x6b40f5816708a9 0x9dc26f4167847a 0x4420c87b8835b 0x1e82008c3e307c2) (w 0x904395423d8b62 0xf8e30a861f0c46 0x9a41a583d907d9 0x4f41ca8009069e)) (q (w 0x5f40ee813f0426 0x44c01b821284d3 0x85c36b803d022a 0xde09e81dd04d2) (w 0x106c21c82770739 0x1a74218817f0a2a 0x177c34987170bba 0x1ff430d4113895a))))) (q (q (q (q (w 0x1a4c089861d07f2 0x189424884a70bbe 0x1aaa134c4850c2a 0xc8c20f81650562) (w 0x1534081860f0a76 0x8cc11a81f906f6 0x151c2be81dd03fa 0x14fc2ee869d0bd2)) (q (w 0x124425385df0d26 0x2640f684ad090a 0x18541fc861b07d6 0x182c12281ec84ef) (w 0x182a0f6c61504ee 0x18641228277870a 0x1a740f683070a52 0x129c2f485dd0afa))) (q (q (w 0x12b424286150922 0x694158816483db 0x177c34985e90afa 0x59611a85dd0d3a) (w 0x8bc09480cd0b0d 0x1c640b28153029a 0xdec081860f0b92 0x914305809903f2)) (q (w 0x151c25681dd0466 0x177c34985af0bd2 0x100c30d84a7085a 0x188c24286150922) (w 0x188c0f6861f0c3a 0x204312862304d2 0xdf40e3875e819b 0x1d0c3f282cf0012)))) (q (q (q (w 0xe5406686170692 0x5360668617100a 0xc4c167801b05d9 0x71c41183630d66) (w 0xd241c5837d0f36 0x202c31080810c2e 0x185c1d2852082cb 0xa54306826b075a)) (q (w 0x59431182970c4a 0x7b63768618834b 0x18941358621034a 0x188c14a860d052e) (w 0x18820d2c70702ca 0x1484310426986d6 0x183a158c6250c46 0x52e0a583078822))) (q (q (w 0xff4284861d0c3e 0x189424d83a50562 0x52a158c61b0c46 0x186430f84990736) (w 0xff428585090c3a 0x185c1d681ec8297 0x9ac158814b0c42 0x18340b28623034a)) (q (w 0x186c14b8625052a 0xff437686208297 0x1d6c37241a58c4a 0x14841d286170692) (w 0x18641fe86210c4a 0x1d4430f41a5834a 0x187412b86210806 0x594311814b034a))))))) (q (q (q (q (q (q (w 0x189413582950c1a 0x101428741ed852e 0x1b8c31040f981f2 0x18240e280f9044a) (w 0x187c204860f0366 0x180c36d85d70c16 0x188c30c839b0d06 0x100c312861d0932)) (q (w 0xe6c2eb860b0ec6 0x187424c81ed0c32 0x9ac0a582b7034a 0xa5c312828d0526) (w 0x59431182950c1a 0xe4c107836481f3 0x185c29081f50692 0x182c0ee80cd0132))) (q (q (w 0x132411982450482 0x3e430a848504d6 0x177c34984ad09ae 0x52e2488485094e) (w 0x129a0b2c3850c31 0x16bc36d83e108d2 0x5920d2c5750aee 0x69415c81b38df2)) (q (w 0xbf430781030362 0x185404c825506f6 0x1c520d2c61b094a 0x38c0e2c5db08ce) (w 0x7120f6c485048a 0x6cc30541c5890a 0x9ac12081c503da 0x3e430a82a90c1a)))) (q (q (q (w 0x12140d2814b0c4a 0x105c0f6860b054e 0x1894154860d0c36 0x9ac07c86150296) (w 0x102430741c587f2 0x98c01b839483db 0xde08c834f043e 0x186c20b85c50349)) (q (w 0x121425385df0d26 0xbf208cc4930c2a 0x47401b809904aa 0x9040d985da806f) (w 0x12941358119006e 0x189436b82a70552 0x71430e84930296 0xde07c8615090a))) (q (q (w 0x124c01b88410c15 0x121413581c50c3a 0xaa430680f90c2a 0x210201bc14b0c4a) (w 0xecc1274119890a 0x1f401d806f033e 0x13ec02f803b8e72 0x68c30c86090682)) (q (w 0xacc07086f901ca 0x1a4c2f4857d0bb6 0x182c24284a70bbe 0xea037c60d0232) (w 0x17c1a080fb09f6 0x1db43b0403b8c16 0xdac18c8617041e 0x1a4c304803b0c32))))) (q (q (q (q (w 0x182c24284a70bbe 0x9040ee860d0232 0x187c30e849300de 0xaa415386d7006e) (w 0x1854135814b0c4a 0x87c18c403b81f2 0x1f60ee860b054e 0x1e5430481bf0075)) (q (w 0x1bc120807d0c1e 0x129c2f4857d0232 0x1214135861d0926 0xa8415380f90c2a) (w 0x1894154860d0dae 0xee01b861f0296 0xec01b83fb0c3d 0x182429186b88077))) (q (q (w 0x7c426d406f8c3e 0x2405386d880fb 0x7ea07dc2210512 0xd0c17641198462) (w 0x82a08ec3610d2e 0xe8c1d4414b825a 0x69612584ca833f 0x1f1a0dfc40f0c1d)) (q (w 0x4dc15a41c58716 0x11e41fe8656826f 0x20320f8c1fd0942 0x2405f805d003a) (w 0x97c05382c505e2 0x1eec11082890426 0x1eb205fc2a903ba 0xaa4031820b84a6)))) (q (q (q (w 0x94e1e187ae849f 0xc540fc801d00e9 0x1ebc19985130196 0x20412980bd01b2) (w 0x185c12f800900ba 0x93c05880ad014e 0x1bd415480bf0c42 0x3b407786f90c12)) (q (w 0xabc07081dd079a 0x7cc0ad8310817f 0xb441f440cb83ba 0x13ec30f81a10c36) (w 0x64a06cc69301ea 0x46c00e80230662 0x3d406c84fb0dca 0x188424284a70bbe))) (q (q (w 0x182404d817d0f82 0xe14305824501d6 0x29c30b8009093e 0x38415780b1015a) (w 0x186427986230c3a 0x14dc10d4023817e 0xedc15480230732 0x2fc30c80e103ba)) (q (w 0x36607182768047 0x2fc30c80230c1a 0x17c3c481328047 0x4d205fc15d04c6) (w 0xcec17b84bf0756 0x1cc03a81950662 0x3ac1a081cc81d7 0x50a039c07300ea)))))) (q (q (q (q (q (w 0x41c15984b10e6e 0x48c2be86930ba2 0x6c42f485df0bca 0x12543718417048a) (w 0x185c30f860b090a 0x7f4310861b0c46 0xbd406883f909ae 0x183c1fe84f3076e)) (q (w 0x1d601182a9027e 0x4d2068c0b1070a 0x1403980610b8e 0x11c0208045017e) (w 0x50c2178635007a 0x1b8c04c85e50ba2 0x187c1c4860d092a 0x2dc310861b0c2e))) (q (q (w 0xfe41fe80e1055e 0x31c06883cd0046 0xe1c2e340618c1e 0xfd423d84e500e7) (w 0x13ec05b8045008e 0x34401180610882 0x87c0808318808b 0x11601181dd008a)) (q (w 0x1b5c12a868703f5 0x7ea023c20f054e 0x40412a878902e2 0x20c19583f903ba) (w 0x1416e81c280c3 0x112403984ed097e 0x844196826304aa 0x214195804700c2)))) (q (q (q (w 0x3840ee80450106 0x1832022c02307f2 0x186305804781c6 0x64a022c0d1008a) (w 0x95427d82e907a2 0xcac0ee8101033a 0x1304276407380ba 0x33c0a080c5088e)) (q (w 0xb9417b408380ba 0x112427684bf000a 0x1cc108808304aa 0x18241c3803b017e) (w 0x1884004838904be 0xff407082af01ca 0x2ac1d783cd0046 0x11403080470166))) (q (q (w 0x16068860d01a2 0x2c4022c6f90c31 0xff422e8620808f 0x1600280470046) (w 0x1d2011c6f50c31 0x18401180050f16 0x1822039c385008f 0x18c30c80ef0416)) (q (w 0x114154804501c2 0x16002804700e6 0x1862023c0cd0c2d 0xbcc18c406381de) (w 0xe1402281dd0162 0x1cc157804680e7 0x5ac1614073800a 0xcdc02f80510f22))))) (q (q (q (q (w 0x94404a825f04aa 0xa241de821705e6 0x1407081dd0c42 0x18240228073018e) (w 0x2034109405180c6 0x1741288255003a 0x2417881f503ee 0x29c06381dd04be)) (q (w 0x18c3048051015a 0x6200ec0e1008a 0x63c3168069067a 0x660ee82a50426) (w 0x64022c1dd0631 0x8cc230853c8033 0x97c13381f50c46 0xff430e80c703ba))) (q (q (w 0x1ea028c60f04f2 0x884022833d0322 0x18840288041007a 0x7400c860d0c4a) (w 0x1044070800500e6 0x14f200cc0730c42 0x84c0d781250b2a 0x10ac128861b0c1e)) (q (w 0x241788623023e 0x2b4053825f04ce 0xff4072861d0c1a 0x77431086250c12) (w 0x6403980c7000a 0x1404c83bc8033 0x12d402340198032 0x8c00282af003b)))) (q (q (q (w 0x118201ec01900c2 0x182c30e861f048a 0x183c28386230c4a 0x85c09e84a90a02) (w 0x14135803d0c42 0x2b40ee81450046 0x2b415f801900c2 0xef2020c01900c2)) (q (w 0x5bc0654045872a 0xff40ee83950a02 0x114053800902fa 0x8c0308005055e) (w 0x6401e86210082 0x8c00e86208033 0x643dd8005055e 0x9541438436803b))) (q (q (w 0x10c0cc825f0012 0xbe406383b101be 0xf605881dd0436 0xc040bb80710051) (w 0x2417b811b0606 0x1ac060826300be 0x37c06d84f10086 0x2c40ee821b05f2)) (q (w 0xeec1e087ac8053 0xf403186090052 0x188402380e10076 0xabc00280190f76) (w 0x534311401d803a 0x141578621003a 0x182002c0190f76 0x1992002c0050366)))))))) (q (q (q (q (q (q (q (w 0x128c0f84019875a 0xa61e082e6803b 0x1a6a01ec0630c11 0x12342384041892e) (w 0x1160ee815e8087 0x1a32023c43b08b5 0x12442ff40518942 0x17e24c806680bb)) (q (w 0xb02030c0f10179 0x12442d24063893a 0x1a61d0835880cf 0x4c2035c1090209) (w 0x10640ea40718932 0x1d6245827080e7 0x183a03dc48b080d 0x10043074083822a))) (q (q (w 0x256111860e810b 0x183a05bc2270c1d 0x45c307405580aa 0x2fe10f860e817b) (w 0x183a060c1390c1d 0x16430740c58276 0x32e09e860e80b3 0x482066c149028d)) (q (w 0x52411540cf8292 0x36e0a4841281a3 0x44a06fc11d078d 0x122c0ba40e18932) (w 0x3961fe861c81c7 0x186a075c0990231 0x6f41b440ef887a 0x136c04e839308de)))) (q (q (q (w 0x1c74142804100ce 0x177434e86e10bd2 0x10c42488489094e 0x7941bb81c680cf) (w 0xd94004876107b2 0xb3c16586b30f96 0x2082080c34905c6 0x41624382410a56)) (q (w 0x42621e85df0dc5 0xf72089c26d00d5 0x1f2427641158912 0x16443a5842f08ee) (w 0x4b4250868f0dc2 0x13c0d085de822f 0x46e24981048233 0x1ff208ec22909f1))) (q (q (w 0x10c424c811f881a 0x17620b805c8243 0x1a7440387cf08d5 0x1a5440a80088263) (w 0x26c3bf82c48267 0x6e00f801a826b 0xd9c10a81970199 0x11200fc1e50156)) (q (w 0x11612c81cb0182 0x17a42ee86e10a69 0xde41da82f68183 0xf541bc83348273) (w 0x12fc18282f68277 0x4f627584e90e9e 0x86427583ab06a1 0x32c05981ce827f))))) (q (q (q (q (w 0x1430940bf817e 0x35e04a80d68197 0x50624984970c85 0xda423e82d3022d) (w 0x45e104809d06ca 0x124c00281b11065 0x184c31186150c16 0x1439541458c3a)) (q (w 0x17a42be808b0486 0x1c0400282b88117 0x52611c87a8828f 0x3d630680f50c11) (w 0x1b1c004805505d9 0xcfc21187af05fe 0x182a0a6c2f70596 0x110c3cc415d8722))) (q (q (w 0x4c305415f8716 0xf6422f40138c3a 0x53404986c7097e 0x4c309414d867e) (w 0x1e7430f87b10c46 0x454044825a8027 0x5ae252851306ea 0x15fc217812508fd)) (q (w 0x6942f786e10532 0x2540f6861b082e 0x124c305824b02d6 0x18743d782cf006e) (w 0x4c359861f0c46 0xd241b182d306ca 0x5341d6879d0d16 0xd8c1d6868b0f3a)))) (q (q (q (w 0x6fc3db83490ae2 0xde14587d68027 0x177438e81170c39 0x50425386130bd2) (w 0x45e3db80130912 0x3ba0a0c79d0c45 0x4542ef80890cee 0x182c249824b094e)) (q (w 0x1db4244861f0c3a 0x1edc37883630d66 0x50408b80130692 0x185408d861a81df) (w 0x11b4375411b8c3a 0x4f411981150992 0x12ac12d8089004a 0x13f422282970b1e))) (q (q (w 0x2416786230236 0x1edc201857101a6 0x12241a481170d16 0x4e077815f0026) (w 0xd241b181c50c45 0x7841ec8036804b 0x1b1c049876d072a 0x1edc19f857106c6)) (q (w 0x4c01284c30692 0x1b3c0044013875a 0xe2c31140258d66 0xefc1dc82f7006f) (w 0x1b7c00940ef8026 0x129c2f081a4822b 0x187430d8493082e 0x454305808503da)))))) (q (q (q (q (q (w 0x6fc077861f0912 0xe34044815c81df 0x129c30d85df1056 0xdc07784890212) (w 0x4c1df83b905ee 0x157c3d7860a822b 0x119c249861d0bee 0x3bc30f811508da)) (q (w 0xefc1dc82f7006e 0x92c37b41158026 0x124c25385df0a56 0xfec201861d0c36) (w 0xdc0778489022a 0x4c1df83b905ee 0x1b1c17f83a681df 0x1f942118099072a))) (q (q (w 0x3bc19f838b0596 0xee417b83af0692 0x1b2a009c013077e 0x7a077c1d1105a) (w 0x1f2003c3fd000e 0x13aa00fc4990862 0xe6c3a2407d889a 0x45e0428670822b)) (q (w 0x46e1a4879f0f5d 0x2209ec1d301a9 0xd241af414d8052 0x57e106861a82bb) (w 0x18320b5c3070c41 0x188c08a816f82ba 0x18841fe861d0c4a 0x188a08ac16b0c3e)))) (q (q (q (w 0x186a03fc11500fe 0x5c61ff8115880a 0x18841fe807f0c3a 0xf9203fc61f02d6) (w 0x1ec27180890f46 0x42c3fe84170bea 0x19cc20284ad0cce 0x19d432786431016)) (q (w 0xdc4413417587fa 0x189a0bbc2ff05d6 0x1ea097c499025e 0x4ba03dc10b082e) (w 0x25c16781770e8e 0x89400380090036 0x12b4261807b0c9a 0x57a03dc34905c6))) (q (q (w 0x184c4058623080a 0x5d41ab86250c2a 0xeb431f40978c3e 0x4bc383843e825f) (w 0x197a097c0970cc6 0x19020afc3fd075a 0x123420286450d6e 0x1ec08085f282eb)) (q (w 0x10c40ba8405075a 0x12b430f815f0932 0x1fc04b812f0032 0x188a03dc16b0c42) (w 0x186c306881b02ba 0x6c420280e509c2 0x1ec310816b0c3e 0xeb430c407b8c4a))))) (q (q (q (q (w 0x50203dc07b00ff 0x1014309861b07fe 0xff430e8615108a 0x206c0a040978c3e) (w 0x25c30f84050c36 0x1ee310816b00f6 0x1ee03d840b0c41 0x12b416a83a30479)) (q (w 0x54c01781d6812f 0x150c2e880730e5a 0x15d42bb85790b5e 0x6c4076823f0e56) (w 0x13fc2b6402f8216 0x7ac38881ee80e7 0x4be03d86168203 0x19ca0a0c3970c49))) (q (q (w 0x54e31083fd08ea 0x4042c884630b61 0x4ac0ed806b06b6 0x156c141827d040e) (w 0x10c42d385690a5e 0x74c1fe86a50c4a 0x5040a9816b025a 0x187c309812f0c42)) (q (w 0x145c008814e80d7 0x15840ed812b0b6a 0x159c08580310306 0x4b430d848f07ae) (w 0x188c20284b9060e 0x74c072861f0ca6 0x8740ed81128023 0x199c09685ed02ae)))) (q (q (q (w 0x150c0e983fd080a 0x1cac2b985770d1e 0x8fc310830702da 0x9b40d4817a8063) (w 0x60c2d6851b0b7e 0x13d425c84050cd2 0x44018866f0cf2 0x188418383fd03a6)) (q (w 0x4430940318c26 0x1884035803101da 0x1c2c3114011825e 0x1592035c6210063) (w 0x118c16a832102ce 0x17c22b826f08e6 0x1e1c21886a90e9a 0x18941cb81ad0c3a))) (q (q (w 0x1b8434e86d30ba2 0x1cac2b985750af2 0xc1c11f83fd0362 0x17e310806b0c3e) (w 0x1ae05c882f0c45 0x1ac356802f0c3d 0xbe310805f060e 0x4401780ed0061)) (q (w 0x186a008c12f0c42 0x187c18384050b56 0x182c008824b0c42 0x7042e140118c32) (w 0xa7403e402f874a 0x2740f486cd076e 0x17e0dd80108063 0x5ac07281710c25))))))) (q (q (q (q (q (q (w 0x1852035c61f0c42 0x44035862104ae 0x206c08a401180be 0x17c008862100d7) (w 0xbda008c61f02d6 0x188a02fc37d08a6 0x2e6008807d871e 0x22076c32f05ed)) (q (w 0x184a080c05900aa 0xffc089c615108a 0xe5c31284050c36 0x1dec356411581ca) (w 0x44e07281130c4a 0x454089817101c9 0x186405c86170c42 0x5ac035816b00f6))) (q (q (w 0xe1430f80b90c42 0x46310840b0022 0x1ae31f85010c45 0xa7a03dc4030c35) (w 0x52205cc1a702a2 0x177c34980110912 0x4561c1865a8227 0x4412484210185)) (q (w 0x6140c0873e8187 0x17a42a387b30e1a 0x124425385dd0d3a 0x4ae25680110912) (w 0x3b208ac1150ca9 0x20408a40ed8672 0x660098018822b 0x10ec09483a109b1)))) (q (q (q (w 0x4ec1c081388253 0x6fc30f412f81ee 0x17602e80108273 0x1a74373827f0e99) (w 0x177c2ee841b0d26 0x12442448751094e 0x1ca09dc4ad0022 0x10c013414181fa)) (q (w 0xe4c085812b0d06 0x2c408d86f10c4e 0x1a742f485270922 0x15520a4c0110bba) (w 0x154420f86dd0fa6 0x4ac03b8043004e 0x52431781518216 0x149c2ef84ad0922))) (q (q (w 0x442ee869d0bd2 0x5240a886408293 0x149c2ef84ad0922 0x442ee869d0bd2) (w 0x107423986e68293 0x54e0f6861a82a3 0x4c312805d80ba 0x55e09c80110c2e)) (q (w 0xf0401480a90011 0xdf43cd82cf038e 0xf2a054c34906aa 0x162c30980a90112) (w 0x185c0ab8623006e 0x1e6a0abc60b0022 0x177437080390612 0x442488489094e))))) (q (q (q (q (w 0x1c42a4858902a6 0x1c7437080850c3a 0x129c2f485dd0bca 0x12242c5861303a6) (w 0x185c00986250922 0x91c31181390022 0x182c0ab824b046e 0x55e1d686168073)) (q (w 0x4c312805d0271 0x17630b860b0022 0xbb41b180ed01bd 0x16416781c71046) (w 0xb8c012837d0f36 0x4e422880f9012a 0x188c1a4802d0c2a 0x55c30c805d006e))) (q (q (w 0x4c31280390c1a 0x9630b860b0022 0x122404e88190081 0x189430982850922) (w 0x10630680110026 0x10435880670c39 0x183409c80250c26 0x185c00986250072)) (q (w 0x185c08d80258022 0x187409d807c8073 0x185c0098625010a 0x183401281390022) (w 0x105c0a940258072 0xdb430f843100ca 0x940df80850c3a 0x9040d040398022)))) (q (q (q (w 0x92c06b860a80b3 0x186c02c81a10c2a 0x177c01c862503da 0x187c24a8489094e) (w 0x94008836d037e 0x17612582768073 0x1764038841b033d 0x1d4425685150d52)) (q (w 0x1c742f281d306da 0x177434e86e10bd2 0x4424a8489094e 0x18540a0860a80cb) (w 0x186c08c80590496 0x177c032862503da 0x184c042861d094e 0x122430c836d0072))) (q (q (w 0x187c0088025092a 0x44012836b037e 0xe142db852a804b 0x122403d84a70bbe) (w 0x185c1b68495004a 0xe630c801100fe 0xe430f81090789 0x185c24a836d004a)) (q (w 0xc3202cc01100fe 0x38401380b90dfa 0x1224256813b0ea2 0x177434e86e10a8e) (w 0x149c2ef869302a2 0x44c1bc83350bd2 0x1b8c084861b059a 0xdb424a80390c3e)))))) (q (q (q (q (q (w 0x4403f80250c2e 0x9e02c861d0c32 0x12240ac87670865 0x1a4c0a885dd0dc2) (w 0x187408985270bbe 0x904380802700b2 0x1b8c2f4857d0c2a 0x941b684950c3e)) (q (w 0xe4008807f0c2e 0x20430a83e301b2 0x1b8c2f486190afa 0x185c1b68039092a) (w 0x166008802500fe 0x182c12584890991 0x9c312807301fa 0x177c349861900b2))) (q (q (w 0x185c1b684950dc6 0x20a2032c01100fe 0x192033c0110912 0x182c125806708e6) (w 0x189402c807301fa 0x1a4c2f48527004e 0x186c16686e30bbe 0x9401c861f0212)) (q (w 0x1fc30b849506da 0x19a013c6190022 0xb3401381d300ba 0x177c30d85270d26) (w 0x187c37181090bd2 0x185c24a836d0072 0x44012861900fe 0xc2c07381b6804f)))) (q (q (q (w 0x16a42a38727026e 0x14e428c85590bce 0x1a4c061812b0a92 0x17a429380430bbe) (w 0x9c1cd86c90216 0x122425385dd0d3a 0xe60088491004a 0x35409280ab01dd)) (q (w 0x2c00a814f0012 0xe43ef82c9045e 0xb8c0a4841f0736 0x151c1a4810500ee) (w 0x1e042ee869d0b5e 0x4ac2a98587004e 0x42c2f485270086 0x129c2ef86930186))) (q (q (w 0x124401284890c36 0x7f400880130c4a 0x1a4408d860c8017 0x182c0058613002b) (w 0x177c34980270f02 0x122425385dd0d3a 0x185c00986250922 0xb437f400b8022)) (q (w 0x842c586150c1a 0x440098625004e 0xb61fd861c8043 0x187c01086130182) (w 0x12440128489094e 0x188c00880130c4a 0x100c30b861b0016 0xdac013400b8c3e))))) (q (q (q (q (w 0x1832005c0110016 0x1d3409d83930ac6 0x1a7425683f90c3a 0x182c1b9861b0bba) (w 0x129c2ef86930f02 0x189400584890922 0x1faa010c0110026 0x43c1be83c90036)) (q (w 0x1f2c3db858b0ebe 0x9c1e682e10692 0x8431180110026 0x2c22884a501b6) (w 0x2200dc0250022 0x71c38180ed0cb2 0x20ac166837d00be 0x1874218806f0716))) (q (q (w 0x1144013801b07f2 0x124425385e50ba2 0x2c24480130c4a 0x8431180250022) (w 0x2a4020401b8c2e 0x84311838b0d62 0x4f4044801b0c2e 0x124425385e90a4e)) (q (w 0x122430b80130c4a 0x6c30980250022 0x1f441f94021878a 0x4b410484310b4e) (w 0x6c30980210c3a 0x17a42ee871d0dc2 0x4c3128491094e 0x4400584890c2e)))) (q (q (q (w 0x44013836b004a 0x4606482a28017 0x177412e809d0261 0x18f200dc43104ea) (w 0xc9c21882850736 0x148c304861d0c1a 0x1e6c02f83f90052 0xb34049861f0c32)) (q (w 0x189403d8037075a 0x2c009862307b6 0xb8c049402183da 0x9600583490c26) (w 0x188c04086170042 0x1ea010c4050c42 0xfe430e402787b6 0x11dc2b582068053))) (q (w 0x16441f7839305a6 0x1c7409684310b4e 0x1b8c2ee86e10bd2 0x9c30f8029093a) (w 0x13c0210c2e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(1,117658348609669),(2,100609676443681),(3,9187446923794593243177),(5,53),(6,140203840512120),(8,62567814839319309665312904),(9,17114521721),(10,115460348580283750166569015),(12,118205956694112),(13,113949191170649776819019831),(14,14362271799),(15,38387896287284599861149758),(16,1876092),(17,123155771826209),(18,15369691190),(19,8449180809437875986473),(20,1876070),(22,1974374),(23,23386178469684169463282470294964488780612375339062),(24,5192928280498898865038376628051991),(25,38387564200851427920691238),(26,81073589989720068),(29,105015642398841),(30,123154966519841),(31,855785096552194183),(34,869298644212678696),(35,4686022490508392587311),(36,114362363994247),(37,7932847631706153353351),(39,206716307161189),(40,13909308940825219350550),(42,9195020328),(45,1032474635974962230622274428945),(48,631416521285304317371212767284),(49,115463853326531619520241686),(52,115465624213971494951903270),(53,9187307311102673289270),(55,13577884581333018877993),(57,140202833617056),(58,455615737116792050061920739380),(60,1013416031312355440),(61,1974372),(64,16979533911),(65,95118829191208),(66,1892392),(67,8080642276071874658451),(69,113948010570021857602674729),(70,1040449725516734599),(71,631416521322206814367086944308),(72,10537312390),(75,38388006967746293205229647),(76,10537312308),(77,10000310324),(79,51509674140275880401838574466934915076),(80,1022632168554671294810721402902),(81,2089303610390289922561633939619871),(90,8191322758107861598354),(91,106115287646248),(94,90718635196456),(95,968374534258720808),(98,96218475716648),(101,35737752207393),(102,1035923583015108649),(103,1026915284114505769),(104,1116998273120780329),(105,122060220588179),(110,1711436585461653564),(113,8458074323888448792483364426022941),(114,2039910),(117,869295894159401012),(121,9445602261633114185780),(122,1153061707439128592),(124,12953575607),(125,75263528333258758328188980),(128,9799016488),(138,1139528361791397984),(139,136347495743528),(141,14429708445),(142,140204444229684),(143,21104030026474908230729115608531378217),(144,314474553190503138225136902185),(145,15385147569556372815908),(148,945894393560890515443480387625),(151,140752589430943),(153,7932928714643803881604),(154,1121514516997251124),(156,917544),(159,9445881516151394803902),(161,111225787599531549271793705),(162,41875347296849817537852971886221623337),(163,792336938111085706143752126505),(165,314474553079777626238512078879),(166,968387730009636996),(170,106115154288692),(171,1843286),(173,1135012671898640540),(174,16980304031),(177,37783101313542316703875101),(178,1286240),(180,139101174472756),(183,16980303902),(185,1148557009911996468),(188,274853519207739438184538759212),(191,14093884498193834369086),(195,4685968447310448222246),(197,38388006967746293205024816),(198,8449478081103512387636),(205,37783101282017119312281629),(220,933473892936837304670130462761),(221,1843324),(223,1974312),(228,9408979025201760682172),(229,106115557081140),(236,1819484489450373164),(237,1396163716931960851),(238,12282388532),(239,12550823988),(240,12013690932),(241,38388006967746293205024828),(243,38388006967746293205286972),(244,86867257516055),(246,1876008),(249,846777896961876020),(250,846777896961998900),(251,828760198978109492),(253,846777896022474804),(256,1396149973036613654),(257,38387859416306751245836326),(262,38388006967746293205311574),(268,1148550411231813822),(270,89464680079549716725309476),(272,1121500773101920308),(276,136902151184436),(278,136354542354552),(280,106115556941876),(299,136904298733751),(301,16845930644),(304,309519165702284252952962400288),(306,139100905906228),(308,16643792983),(324,1121500773102043188),(327,8892344059559383654452),(328,140200551743647),(333,1148541613930717359),(341,1121499673590276148),(342,7084378487251285475380),(349,11806479192864413949969),(353,1121499673590530100),(354,1121496923536261172),(364,487301465229118700892230413833396904337414),(365,1148524020133707828),(369,118211594346631),(375,224306412503116),(376,828760199582089268),(380,968361341596360756),(381,10920936392637465042952),(387,2039848),(391,13208332683068297371689),(395,76775054691294902970728598),(396,828760199649271860),(397,14093884496544365289527),(399,287234733911821991750637264932),(410,15101280465),(415,14429495348),(419,136354877857879),(422,120410952949910),(430,13208364209366274596947),(438,8322490455),(439,936856484767137927),(458,10000318516),(470,1843415),(487,106115287662644),(495,67402300461510728975048742),(499,140754199961652),(504,117659958976631),(507,38085258954455229361668140),(522,1563334791505235060120725194066512684089944202931614302240),(529,13154541620),(530,103366442246196),(531,1148524020133584948),(532,1031425481684066356),(538,38388006967746293205090369),(549,314470925933374899175100301343),(551,38387564200851425974476841),(558,15034138745),(562,208915598770227),(576,36574359997397222918848544),(600,14020088509751603241019),(615,1720444884026351671),(652,213858904293420),(657,131951059410985),(665,206716307021879),(670,2039920),(672,572025880273887333),(674,287236245327382478658266857508),(675,3547433),(680,222105241501740),(681,224854020571180),(682,222657145061452),(683,15827855906080488570906),(696,122060220809351),(702,3547457),(705,1148557009912447198),(709,139102650818719),(710,127243944051482240049889330),(713,1396163717401862163),(714,38388006967746293204910118),(717,106113677393950),(718,13577312604387119996969),(719,38388006967746293205008422),(727,3416421),(733,15238014977424344145942),(734,3481959),(743,139104932602040),(744,3481969),(745,38388006967745192753815583),(757,138553766912117),(766,14130728433550205943844),(788,9298194926832661831741),(793,9150310206077084893214),(795,1657386792527716400),(796,1148555357825917087),(802,8855464076159572877366),(830,38388006850631808615448607),(831,11806208974138932191261),(834,38388006967745193223577631),(836,13577312605488041173069),(839,3383607),(841,3416445),(846,3383679),(855,314471832996706020120186093616),(856,15503909014),(858,122060220391559),(859,20771662180299868307491892001707434025),(863,114362498449417),(867,118210855846020),(872,108203546837467422882455593),(874,118211594150023),(880,3383655),(881,206716575621238),(882,1843406),(884,314474553079777614144353992736),(887,14020097521899197177885),(889,136901613240372),(893,1896106156053831718),(906,309521886338974364513270726688),(910,3547447),(914,16980574295),(917,11806425149670160670752),(926,38388006967749042118574128),(938,1144019871287582878),(940,13577312604388260651025),(948,14093884498192089145375),(957,38388006967746293205286953),(966,2576145825245948775514051426197536),(973,2072782),(974,17114833111),(978,13134644792563942072388),(979,14020097521898996146236),(981,1711436585662636061),(983,1687709),(984,17114521757),(987,15503966423),(989,136901614297140),(1003,9298167939327006572692),(1009,4612235513113841639501),(1014,1824027674583752780),(1021,1711436586065731685),(1027,14093884491596093440062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742599,get4 s2742599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1b84096843100d1 0x127437185dd0d3a 0x9c201861f0052 0x9e01081ed0c42) (w 0x1894014c01308b9 0xd201bc621004e 0xb4c15d8051014a 0x3c1c282ed0c16)) (q (w 0x6c410e82fb009a 0x1c740ed85470afa 0x4b424b86e30bd2 0x3e31280130c2e) (w 0x148c16986bf05f5 0x1cc01880ff00a2 0x151c007861509fe 0xcd4371812d0bd2))) (q (q (w 0xfe41bc861f0c3a 0x841ed807b059a 0x18940098617092e 0x81409381d88063) (w 0xa042a940358402 0xbbc2aa803504f6 0x7b40188036806b 0x3aa013c0270c42)) (q (w 0x185a018c00b016e 0x184a012c027004a 0xdbc0c64037804e 0x10a40048049007e) (w 0xcd41c28145079e 0xb341bc861f0846 0xdac30c807b0076 0x8424284c307b6)))) (q (q (q (w 0x2c0ee83f903da 0x18840128027006e 0x5343d74021880a 0x282012c00b05f2) (w 0xf7c0dc40278d1e 0x2201bc275025a 0x7da01cc05300ae 0x2c0fa403f8016)) (q (w 0x10e00582288083 0x262024c00b03f5 0x2c04d404d8016 0x14e00581e080a3) (w 0x77202bc00b0221 0x2c0ef40598016 0x17e005816880bb 0xb0a032c00b04c9))) (q (q (w 0x2c14440678016 0x1c600586f280d3 0xaaa03bc00b0589 0x2c0e5407b8016) (w 0x1fe00582da80fb 0xc62044c00b05e1 0x2c11040938016 0x26600581f2812b)) (q (w 0xe5204dc00b067d 0x2c1e740a18016 0x2a60058172814b 0x109205cc00b07cd) (w 0x2c21340c18016 0x32600582ac8187 0x55203ac00b00e9 0x2c3dd40d58016))))) (q (q (q (q (w 0x186005806081af 0x8c206cc00b01e5 0x2c04740db8016 0x37e005828e811f) (w 0x2da070c00b01c5 0x2c07d40b78016 0x2f600580bc81c7 0x20a002c00b0009)) (q (w 0x2c08e40838016 0x2fe00580be81cf 0x4d2022c00b0089 0x2c06540eb8016) (w 0x2e00581448197 0x3b60d581a70aa1 0x6fa077c15b0199 0x188430d8533006e))) (q (q (w 0x185401084990c26 0x3ce24586ee806f 0x185c30f80370059 0x2ac18b80d2805b) (w 0x135c04d82e30012 0x26400440378692 0x2843eb40998182 0xd342c5811b0daa)) (q (w 0xde01b83490162 0x22016c617005a 0x2742dd40b18136 0x6c30e86b10f6e) (w 0x8430d85330bba 0x185c310802d0c26 0x6e30b80370c2a 0x4e2016c08302c1)))) (q (q (q (w 0x18341c980378d0a 0x188c1a480250ae2 0x2f40608009071e 0x35401880db0c26) (w 0x96010861b016e 0x57406083490169 0x201c08185fc8063 0xd4c30e804907ae)) (q (w 0xc4c1768085058e 0x6fc30f80310f36 0x1b1c306839b050a 0x121c04d815d0202) (w 0x188c02f80c10c36 0xc60108613016e 0x28400480bd0091 0x2fc01840838182))) (q (q (w 0x2dc311805f0106 0xde1cd80368063 0x23430e820d0271 0x21a02fc3490106) (w 0x28400487d700a6 0x1b402540538692 0x14c02a80af018a 0x186c05b805f00fa)) (q (w 0x26c01884c3004a 0x11404c40258042 0x11605b8059017e 0x186c01280370c19) (w 0x8402286130062 0x188a012c6190036 0x1a74305838f002a 0x121c24884a70bba)))))) (q (q (q (q (q (w 0x187200ac0210c36 0x80c04e812d0d62 0x1c741cd828500c6 0x129c2ee869d0bd2) (w 0x121c0b780318922 0xb6201bc0210c36 0x187418783d70252 0xac35a808d0726)) (q (w 0x1b841a4809b00a6 0x124425385dd0d3a 0x13143d58421090e 0x183401b8623095a) (w 0x1a4c00a80c70062 0x121c24884a70bbe 0x2c200ac0210c36 0x3e410a80b30156))) (q (q (w 0x5430980a500b2 0x185c30c80250036 0x6e18380158c42 0x4ca012c53d0029) (w 0x33a015c05901d6 0x1c01540318eaa 0x1872015c0d7000f 0x8430a861b089e)) (q (w 0x1160038612806f 0xda025c12d030d 0x1c4022405387fa 0x5400d802500a6) (w 0x16543f680ec808b 0x36428186230ef6 0x1834344806f099e 0x16f422585cb0c0a)))) (q (q (q (w 0x1b44218812d0dc2 0x10c228861b01ca 0x1c32040538042 0x6c02280530086) (w 0x17e0108025002a 0x1ada031c0430b9d 0x1924256848b0c8a 0x84218849908a2)) (q (w 0x14c021805f000e 0x6c012804500c6 0x1c321405f802a 0x114021805300be) (w 0x9400d801507fa 0x188a003c6170c32 0x6e00380158e4a 0x182a012c269000d))) (q (q (w 0x116010861b01e6 0x33a029c0210c35 0x14f4012405f8112 0x164269804080c7) (w 0x92020c0b901ae 0xff40318037060e 0x2b40184037804a 0x494119821700ce)) (q (w 0x38c13580330f1a 0x16402080510142 0x1854309861d0196 0xff41cb835709ae) (w 0x84183805300e2 0x18c00380370c46 0x191439e4031804a 0xc1c05c81b10c86))))) (q (q (q (q (w 0xff422883970c2a 0x130c28880370042 0x114400384d70062 0x188a018c02500c6) (w 0xc400d80430b9e 0x3943bd83068037 0x9401083970c36 0x186403180070036)) (q (w 0x1a00dc157000f 0xe1400340258706 0x1a4c1b680450063 0x14c24384a70bbe) (w 0x188a019c01b0936 0xde1ab83cd022a 0x1a020c1bb000d 0x4ba01bc01b006e))) (q (q (w 0x1852022c0d10a1a 0x1da4306804501be 0x177434e80070c26 0x14c24381bf094e) (w 0xcc01b801b0936 0x1c03c8614808b 0xce3108033008a 0xfe010805f007d)) (q (w 0xce30f840b0065 0x25410980ef0131 0x11606b805907fa 0x199c01984310095) (w 0x15a025c0210c82 0x47a028c5190a62 0xcc20b848b0862 0x14600b805080af)))) (q (q (q (w 0x14c01b85410065 0x6c2e98032806f 0x19ac1fe804a80bf 0x19ac1838021006e) (w 0x2025c021006e 0x1e941f08597002e 0x1c742d783290b26 0x181c30081b50fc6)) (q (w 0x9d418d818b003e 0x122c2568007079a 0xf5c2188097082e 0x6c019843505ae) (w 0x94311804b0c26 0x5e01b86208003 0x600b800101c9 0xdc00383070459))) (q (q (w 0x1abc0288544803f 0x1802012c0330862 0xaf4135817f01c2 0x93431980250346) (w 0xf34119805f0476 0x122c32880b7000e 0xcc3358047082e 0x191c000801f095a)) (q (w 0x1632012c021006e 0x17d40ff86e106ba 0x78c0f3859f0bde 0x10c41eb80250f4e) (w 0x12b400d849b0066 0xdc335848b0c8e 0x18ac08b8021003e 0xc1c01b8007070a))))))) (q (q (q (q (q (q (w 0x193402b864e803f 0x7c000801b0936 0x8400b83fd0082 0x199c0a5862e804b) (w 0x11e010801b0066 0x11c02f80570c61 0x7c00d849b025e 0x9428583fd0082)) (q (w 0x1dea012c007002e 0x142c321806b005e 0x18ec32083fd0086 0x400f80250c8e) (w 0x6c0198007079a 0x5a000c021006e 0x1bec03b401f860e 0x56c39580910aee))) (q (q (w 0x29c004807b0466 0x49406685950c5e 0x9ac03480950426 0x35c1fe80590dd2) (w 0x19f415784c3002e 0x6c00f80330362 0x8400080050082 0x18a413587148013)) (q (w 0x12b42618031008a 0x400282af003e 0x2433384170916 0x104019801707fa) (w 0x95c00340098042 0x7a000c001002e 0x193420b848b0242 0x10401980090002)))) (q (q (q (w 0x24000864f0042 0x1894000c01707fa 0x1c0098616800f 0x5400bc6210013) (w 0x5c1b581648037 0x6fc06e861e803f 0x177c349860b048a 0xd1c00d801f009e)) (q (w 0x188402983eb002e 0x6e0408008802f 0x5c00fc0850c39 0x18e43d74017860e) (w 0xdac004402584b6 0x5c30a402f8c42 0xbe0178618802f 0xe7c3fd85570bf1))) (q (q (w 0xc61a284af0176 0x1d4024805d0059 0x15416f82ed06a6 0x1b9414d807d0106) (w 0x7c03980b707a6 0x5c01781bb00a6 0x5e18380070272 0x7e00b82730145)) (q (w 0x3d2016c53d005d 0x5c12282bb0cfe 0x10bc135813e8067 0x7a409680270402) (w 0x18541fd812f0c3a 0x184c1c2860b0066 0x15f42ee801509f6 0x121c25385e90e3a))))) (q (q (q (q (w 0xeb430b84950c36 0x8400b840b0c42 0xec10c86e4804f 0x185c3108015004e) (w 0x1c30f83ad0816 0x940014015805a 0x24c01f80c9059e 0x9600b8059009a)) (q (w 0xfa013c02b002d 0x1a001c0030142 0x66c30540298052 0x1e7401186230c36) (w 0xae01080170f62 0x27a00fc0e9003d 0x1a4c15c81db08ca 0x17542e6857d0e3a))) (q (q (w 0x5c09681b10eb2 0x23c01c8010805b 0xbdc1e180f100c2 0x46026837f071a) (w 0x41c304803d0059 0x122c20b831f021a 0x5c010861b0362 0x8c0b1860a805b)) (q (w 0x186c20b802d0022 0x5c0d8801f0c1a 0x1940e440118042 0x160c27383c30522) (w 0x1052016c4ef0972 0xe3c011802d085e 0xf5c30680110c46 0xff430e812d003e)))) (q (q (q (w 0x6c400e861b0c42 0x8400b86190c2e 0x54014802b0c26 0x6241fb4011800e) (w 0x2a4310401d8c6e 0x9ac1228260803f 0x9c01280450c16 0x188c30d862101ae)) (q (w 0x140d882af003e 0x1c0148021002e 0x3a008c0150022 0x1e942ce82c7063a) (w 0x174430d8613082e 0x1b8c2ef85e50b5e 0x5c24983830c46 0x2a007c0210002))) (q (q (w 0x3c2f581fd070a 0xabc00a83eb0706 0x2e01080170022 0x48c159810702f1) (w 0x18dc1c2860b048a 0x184c20b81430962 0x15f434985d10c36 0x1b8c2f485df0bca)) (q (w 0x17ac31181b107e2 0x3e01080170036 0x186c20b801d0285 0x8d42be85d1028e) (w 0x12042f485e50116 0x1400484950dc6 0x6c31185eb001e 0xf3400c80150362)))))) (q (q (q (w 0x5c000800b0022 0x3400340058042 0x542288011000a 0x41c126805a800b) (w 0x18dc22c8325006a 0x7a401885230c12 0x13fc097859b01fe 0xe14305861500e6)) (q (w 0x204311841708a2 0x17a438e85df079a 0xbc25385e50ba2 0x1c0098617092a) (w 0x186c3108487002a 0x260108017000a 0x1fc06180f70005 0x1c30a8073014a))) (q (w 0x5c002861300b2 0x1884009802f0012 0x39c30a4003800e 0x400180050c4a) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h28 h44 h64 h76 h100 h106 h110 h116 h122 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2742599 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1362 u28 28),(R u116 (R u100 Z2683 100) 116),Z3882⟩,⟨(R u1 Z411 1),Z1570,(R u121 Z2942 121),(R u1 Z411 1)⟩,⟨(R Z825 u76 76),(R u110 (R u101 Z1936 101) 110),Z3302,(R Z825 u76 76)⟩,⟨(R u21 Z1140 21),(R u110 (R u106 Z2366 106) 110),Z3632,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z66 65),Z1424,Z2771,(R (R Z3937 u12 12) u76 76)⟩,⟨Z530,Z1592,(R u57 Z3014 57),Z530⟩,⟨(R Z932 u81 81),Z2025,Z3327,(R Z932 u81 81)⟩,⟨Z1180,Z2398,Z3737,Z1180⟩⟩,⟨⟨(R u65 Z125 65),Z1513,Z2837,Z4057⟩,⟨Z648,Z1655,(R u121 Z3144 121),Z648⟩,⟨Z979,Z2057,Z3509,Z979⟩,⟨Z1219,Z2426,Z3817,Z1219⟩⟩,⟨⟨Z288,Z1541,(R u57 Z2914 57),Z4138⟩,⟨Z777,(R u100 Z1799 100),(R Z3236 u64 64),Z777⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2214,Z3568,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u121 Z1271 121),(R Z2563 u52 52),Z3860,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1366 u28 28),(R u116 (R u100 Z2689 100) 116),(R (R Z3895 u12 12) u76 76)⟩,⟨Z459,Z1574,(R u57 Z2950 57),Z459⟩,⟨Z897,Z1958,Z3308,Z897⟩,⟨(R u21 Z1144 21),(R u110 Z2371 110),Z3644,(R u21 Z1144 21)⟩⟩,⟨⟨Z87,Z1433,Z2795,Z3954⟩,⟨Z551,Z1598,(R (R (R Z3101 u108 108) u122 122) u123 123),Z551⟩,⟨Z943,(R Z2033 u36 36),Z3341,Z943⟩,⟨Z1193,Z2406,Z3762,Z1193⟩⟩,⟨⟨(R u65 Z130 65),Z1518,Z2850,Z4063⟩,⟨(R u110 Z706 110),(R (R (R Z1734 u33 33) u36 36) u42 42),(R (R Z3181 u46 46) u64 64),(R u110 Z706 110)⟩,⟨Z989,(R u121 (R u106 Z2093 106) 121),Z3517,Z989⟩,⟨Z1224,Z2432,Z3825,Z1224⟩⟩,⟨⟨Z334,Z1550,(R u57 Z2920 57),Z4144⟩,⟨Z787,Z1811,(R Z3260 u123 123),Z787⟩,⟨Z1102,(R (R Z2221 u108 108) u123 123),Z3575,Z1102⟩,⟨(R Z1309 u28 28),(R Z2592 u122 122),Z3864,(R Z1309 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1375,(R u116 (R u100 Z2693 100) 116),(R (R Z3923 u12 12) u76 76)⟩,⟨(R u106 Z492 106),Z1583,(R u57 Z3000 57),(R u106 Z492 106)⟩,⟨(R Z904 u17 17),(R u37 Z1974 37),Z3314,(R Z904 u17 17)⟩,⟨(R u85 Z1157 85),(R u110 Z2379 110),Z3665,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1496,Z2811,Z3974⟩,⟨Z557,Z1608,(R u57 Z3112 57),Z557⟩,⟨Z954,Z2046,Z3488,Z954⟩,⟨Z1200,Z2415,Z3778,Z1200⟩⟩,⟨⟨Z173,Z1529,Z2859,Z4076⟩,⟨Z724,(R u106 Z1758 106),(R u110 Z3192 110),Z724⟩,⟨(R (R Z1014 u28 28) u52 52),(R u121 Z2109 121),Z3524,(R (R Z1014 u28 28) u52 52)⟩,⟨Z1235,(R u110 Z2475 110),Z3829,Z1235⟩⟩,⟨⟨Z385,Z1558,(R u57 Z2924 57),Z4151⟩,⟨Z805,(R u101 Z1889 101),Z3292,Z805⟩,⟨(R u85 Z1108 85),(R u110 (R u101 Z2304 101) 110),Z3610,(R u85 Z1108 85)⟩,⟨(R Z1314 u28 28),(R Z2618 u52 52),Z3874,(R Z1314 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1392 u123 123),Z2765,(R (R Z3931 u12 12) u76 76)⟩,⟨(R u106 Z504 106),Z1587,(R u57 Z3010 57),(R u106 Z504 106)⟩,⟨Z924,(R u101 Z1998 101),Z3319,Z924⟩,⟨(R u85 Z1167 85),Z2390,Z3716,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1507,Z2823,Z4031⟩,⟨Z621,(R (R Z1631 u28 28) u64 64),(R u121 Z3132 121),Z621⟩,⟨Z967,(R u100 Z2050 100),Z3500,Z967⟩,⟨Z1213,Z2420,Z3786,Z1213⟩⟩,⟨⟨(R u100 Z183 100),Z1537,(R (R Z2885 u52 52) u64 64),Z4130⟩,⟨Z761,(R (R Z1787 u33 33) u36 36),(R Z3232 u64 64),Z761⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u44 Z2175 44),Z3545,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u57 Z1248 57),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3841,(R u57 Z1248 57)⟩⟩,⟨⟨Z403,Z1563,(R u57 Z2929 57),Z4163⟩,⟨Z817,(R u37 Z1906 37),Z3297,Z817⟩,⟨Z1129,(R u110 (R u106 Z2356 106) 110),Z3617,Z1129⟩,⟨(R Z1339 u122 122),(R u116 (R u100 Z2676 100) 116),Z3878,(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1363 u28 28),(R u116 (R u100 Z2685 100) 116),Z3883⟩,⟨(R u65 Z434 65),Z1571,(R (R (R u121 Z2945 121) u122 122) u123 123),(R u65 Z434 65)⟩,⟨Z883,(R u110 (R u101 Z1939 101) 110),Z3303,Z883⟩,⟨(R u21 Z1141 21),(R u110 (R u106 Z2367 106) 110),Z3635,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1425,(R Z2777 u53 53),(R (R Z3938 u12 12) u76 76)⟩,⟨Z531,Z1595,(R u57 Z3015 57),Z531⟩,⟨(R Z933 u81 81),Z2026,Z3328,(R Z933 u81 81)⟩,⟨Z1182,Z2399,Z3739,Z1182⟩⟩,⟨⟨(R u65 Z126 65),Z1515,Z2840,Z4058⟩,⟨Z657,Z1657,Z3158,Z657⟩,⟨Z980,Z2061,Z3510,Z980⟩,⟨Z1220,Z2428,Z3818,Z1220⟩⟩,⟨⟨(R Z295 u69 69),Z1543,(R u57 Z2915 57),Z4139⟩,⟨Z780,(R u100 Z1800 100),Z3237,Z780⟩,⟨(R u21 Z1078 21),(R (R Z2217 u108 108) u123 123),Z3570,(R u21 Z1078 21)⟩,⟨(R u121 Z1274 121),(R Z2565 u52 52),Z3861,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨Z35,Z1367,(R u116 (R u100 Z2690 100) 116),(R (R Z3918 u12 12) u76 76)⟩,⟨Z465,Z1579,(R u57 Z2951 57),Z465⟩,⟨Z898,(R u37 Z1960 37),Z3309,Z898⟩,⟨(R u21 Z1145 21),(R u110 (R u106 Z2372 106) 110),Z3645,(R u21 Z1145 21)⟩⟩,⟨⟨Z88,(R Z1445 u76 76),(R Z2802 u117 117),Z3958⟩,⟨Z554,Z1599,Z3105,Z554⟩,⟨Z944,(R u100 Z2042 100),Z3351,Z944⟩,⟨Z1195,Z2411,Z3763,Z1195⟩⟩,⟨⟨Z139,Z1519,Z2852,Z4070⟩,⟨(R u110 Z707 110),(R u106 (R u100 Z1749 100) 106),(R (R Z3182 u46 46) u64 64),(R u110 Z707 110)⟩,⟨Z990,(R u121 (R u106 Z2100 106) 121),Z3519,Z990⟩,⟨Z1226,Z2433,Z3826,Z1226⟩⟩,⟨⟨Z335,Z1553,(R u57 Z2921 57),Z4145⟩,⟨Z791,(R u116 (R u100 Z1850 100) 116),(R Z3262 u123 123),Z791⟩,⟨(R u85 Z1103 85),(R u44 Z2229 44),Z3577,(R u85 Z1103 85)⟩,⟨(R Z1310 u28 28),Z2594,Z3866,(R Z1310 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1389 u123 123),(R u116 Z2695 116),(R (R Z3924 u12 12) u76 76)⟩,⟨(R u106 Z495 106),Z1584,(R u57 Z3001 57),(R u106 Z495 106)⟩,⟨(R Z906 u17 17),(R u101 Z1986 101),Z3316,(R Z906 u17 17)⟩,⟨(R u85 Z1158 85),Z2382,Z3668,(R u85 Z1158 85)⟩⟩,⟨⟨(R u1 Z101 1),Z1500,Z2813,Z3978⟩,⟨Z558,(R (R Z1628 u28 28) u64 64),(R u57 Z3117 57),Z558⟩,⟨Z956,Z2047,Z3489,Z956⟩,⟨Z1201,Z2416,Z3780,Z1201⟩⟩,⟨⟨(R u100 Z174 100),Z1530,(R (R Z2880 u52 52) u64 64),Z4077⟩,⟨Z747,Z1765,(R u110 Z3200 110),Z747⟩,⟨(R (R Z1015 u28 28) u52 52),(R u110 (R u106 Z2161 106) 110),Z3525,(R (R Z1015 u28 28) u52 52)⟩,⟨(R u57 Z1239 57),(R u110 Z2476 110),Z3830,(R u57 Z1239 57)⟩⟩,⟨⟨Z400,Z1559,(R u57 Z2925 57),Z4152⟩,⟨Z811,(R u101 Z1891 101),Z3293,Z811⟩,⟨(R u85 Z1109 85),(R u110 (R u101 Z2310 101) 110),Z3614,(R u85 Z1109 85)⟩,⟨(R Z1336 u122 122),(R Z2619 u52 52),Z3875,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1393 u123 123),Z2767,(R (R Z3932 u12 12) u76 76)⟩,⟨(R u106 Z505 106),Z1588,(R u57 Z3011 57),(R u106 Z505 106)⟩,⟨Z926,(R u101 Z2000 101),Z3321,Z926⟩,⟨(R u85 Z1168 85),Z2392,Z3725,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1510,Z2824,Z4050⟩,⟨Z622,(R (R Z1632 u28 28) u64 64),(R u121 Z3137 121),Z622⟩,⟨Z968,Z2052,Z3501,Z968⟩,⟨Z1216,Z2421,Z3787,Z1216⟩⟩,⟨⟨Z261,Z1538,(R u116 Z2886 116),Z4131⟩,⟨Z773,(R u100 Z1796 100),(R Z3233 u64 64),Z773⟩,⟨(R u85 Z1060 85),(R u44 Z2179 44),Z3563,(R u85 Z1060 85)⟩,⟨(R u57 Z1251 57),Z2541,Z3854,(R u57 Z1251 57)⟩⟩,⟨⟨Z404,Z1565,(R u121 Z2939 121),Z4165⟩,⟨Z818,(R u37 Z1908 37),Z3298,Z818⟩,⟨(R u21 Z1130 21),(R u110 Z2359 110),Z3618,(R u21 Z1130 21)⟩,⟨(R Z1340 u122 122),(R u116 (R u100 Z2679 100) 116),Z3879,(R Z1340 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1364 u28 28),(R u116 (R u100 Z2687 100) 116),Z3884⟩,⟨(R u65 Z443 65),Z1572,(R u57 Z2947 57),(R u65 Z443 65)⟩,⟨Z894,(R u110 (R u101 Z1940 101) 110),Z3305,Z894⟩,⟨(R u21 Z1142 21),(R u110 (R u106 Z2368 106) 110),Z3639,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1427,Z2790,(R (R Z3939 u12 12) u76 76)⟩,⟨Z532,Z1596,Z3052,Z532⟩,⟨Z936,Z2027,Z3331,Z936⟩,⟨Z1187,Z2401,Z3752,Z1187⟩⟩,⟨⟨(R u65 Z128 65),Z1516,Z2841,Z4061⟩,⟨(R Z670 u69 69),Z1658,(R (R Z3179 u46 46) u64 64),(R Z670 u69 69)⟩,⟨Z982,(R u57 Z2076 57),Z3512,Z982⟩,⟨Z1222,Z2430,Z3821,Z1222⟩⟩,⟨⟨(R Z323 u5 5),Z1544,(R u57 Z2918 57),Z4140⟩,⟨Z785,Z1808,(R Z3258 u123 123),Z785⟩,⟨(R u21 Z1080 21),(R (R Z2219 u108 108) u123 123),Z3572,(R u21 Z1080 21)⟩,⟨(R u121 Z1277 121),(R Z2567 u52 52),Z3862,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1370,(R u116 Z2691 116),(R (R Z3919 u12 12) u76 76)⟩,⟨Z476,Z1580,(R u57 Z2953 57),Z476⟩,⟨Z899,(R u37 Z1961 37),Z3310,Z899⟩,⟨Z1154,(R u110 (R u106 Z2373 106) 110),Z3661,Z1154⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1449 21),(R Z2804 u117 117),Z3965⟩,⟨Z555,Z1603,(R u57 Z3106 57),Z555⟩,⟨Z945,(R u100 Z2043 100),Z3385,Z945⟩,⟨Z1197,Z2413,Z3775,Z1197⟩⟩,⟨⟨Z141,Z1520,(R Z2855 u117 117),Z4071⟩,⟨(R u110 Z710 110),(R u106 (R u100 Z1752 100) 106),(R Z3183 u46 46),(R u110 Z710 110)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u121 Z2102 121),Z3521,(R (R Z1011 u28 28) u52 52)⟩,⟨Z1230,Z2435,Z3827,Z1230⟩⟩,⟨⟨Z343,Z1554,(R u57 Z2922 57),Z4146⟩,⟨Z793,(R (R u100 Z1866 100) u108 108),(R Z3263 u123 123),Z793⟩,⟨(R u85 Z1104 85),(R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44),Z3579,(R u85 Z1104 85)⟩,⟨(R Z1311 u28 28),(R Z2615 u52 52),Z3868,(R Z1311 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1390 u123 123),Z2753,(R (R Z3925 u12 12) u76 76)⟩,⟨Z502,Z1585,(R u57 Z3002 57),Z502⟩,⟨Z920,(R u101 Z1987 101),Z3317,Z920⟩,⟨(R u85 Z1159 85),Z2385,Z3670,(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1504,Z2814,Z4026⟩,⟨(R Z559 u76 76),(R (R Z1629 u28 28) u64 64),(R u57 Z3118 57),(R Z559 u76 76)⟩,⟨(R Z957 u17 17),(R u100 Z2048 100),Z3491,(R Z957 u17 17)⟩,⟨Z1202,Z2417,Z3783,Z1202⟩⟩,⟨⟨(R u100 Z177 100),Z1532,(R (R Z2881 u52 52) u64 64),Z4124⟩,⟨Z749,Z1782,(R Z3206 u122 122),Z749⟩,⟨Z1036,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3528,Z1036⟩,⟨(R u57 Z1242 57),(R Z2486 u108 108),Z3832,(R u57 Z1242 57)⟩⟩,⟨⟨Z401,Z1560,(R u57 Z2926 57),Z4153⟩,⟨Z812,(R u101 Z1895 101),Z3295,Z812⟩,⟨(R u85 Z1112 85),(R u110 (R u101 Z2311 101) 110),Z3615,(R u85 Z1112 85)⟩,⟨(R Z1337 u122 122),(R Z2646 u123 123),Z3876,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1421,Z2768,(R (R Z3933 u12 12) u76 76)⟩,⟨Z512,Z1589,(R u57 Z3012 57),Z512⟩,⟨Z927,Z2011,Z3322,Z927⟩,⟨(R u85 Z1170 85),Z2394,Z3726,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1511,(R Z2829 u53 53),Z4055⟩,⟨Z645,Z1653,(R u121 Z3138 121),Z645⟩,⟨Z970,(R u100 Z2055 100),Z3505,Z970⟩,⟨Z1217,Z2424,Z3789,Z1217⟩⟩,⟨⟨Z284,Z1539,(R u116 Z2896 116),Z4132⟩,⟨Z774,(R u100 Z1797 100),(R Z3234 u64 64),Z774⟩,⟨(R u85 Z1062 85),Z2181,Z3564,(R u85 Z1062 85)⟩,⟨(R u121 Z1265 121),Z2560,Z3858,(R u121 Z1265 121)⟩⟩,⟨⟨Z405,Z1566,(R u121 Z2940 121),Z4166⟩,⟨Z819,(R u37 Z1911 37),Z3299,Z819⟩,⟨(R u21 Z1131 21),(R u110 (R u106 Z2361 106) 110),Z3619,(R u21 Z1131 21)⟩,⟨Z1341,(R u116 (R u100 Z2681 100) 116),Z3880,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1365 u28 28),(R u116 Z2688 116),Z3886⟩,⟨Z455,Z1573,(R u57 Z2948 57),Z455⟩,⟨Z896,(R u101 Z1941 101),Z3307,Z896⟩,⟨(R u21 Z1143 21),(R u110 Z2370 110),Z3641,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1431,Z2794,Z3953⟩,⟨Z550,Z1597,(R (R (R Z3074 u28 28) u52 52) u64 64),Z550⟩,⟨Z941,Z2031,Z3339,Z941⟩,⟨Z1189,Z2402,Z3756,Z1189⟩⟩,⟨⟨(R u65 Z129 65),Z1517,Z2849,Z4062⟩,⟨Z671,Z1712,(R Z3180 u64 64),Z671⟩,⟨(R Z985 u81 81),(R u57 Z2083 57),Z3515,(R Z985 u81 81)⟩,⟨Z1223,Z2431,Z3823,Z1223⟩⟩,⟨⟨Z331,Z1545,(R u57 Z2919 57),Z4141⟩,⟨Z786,Z1809,(R Z3259 u123 123),Z786⟩,⟨(R u21 Z1083 21),(R (R Z2220 u108 108) u123 123),Z3574,(R u21 Z1083 21)⟩,⟨Z1288,(R u116 Z2580 116),Z3863,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1373,(R u116 (R u100 Z2692 100) 116),(R (R Z3922 u12 12) u76 76)⟩,⟨Z491,Z1582,(R u57 Z2955 57),Z491⟩,⟨Z901,(R u37 Z1970 37),Z3311,Z901⟩,⟨(R u85 Z1156 85),(R u110 (R u106 Z2374 106) 110),Z3663,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1475 85),Z2806,Z3973⟩,⟨Z556,Z1606,(R u57 Z3111 57),Z556⟩,⟨Z946,(R u100 Z2044 100),Z3460,Z946⟩,⟨Z1199,Z2414,Z3776,Z1199⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1527,(R Z2858 u117 117),Z4072⟩,⟨Z718,(R u106 (R u100 Z1753 100) 106),(R (R Z3184 u46 46) u64 64),Z718⟩,⟨(R (R Z1013 u28 28) u52 52),(R u121 Z2106 121),Z3522,(R (R Z1013 u28 28) u52 52)⟩,⟨Z1231,(R (R Z2459 u46 46) u64 64),Z3828,Z1231⟩⟩,⟨⟨(R Z352 u69 69),Z1557,(R u57 Z2923 57),Z4150⟩,⟨Z797,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3291,Z797⟩,⟨(R u85 Z1107 85),(R Z2299 u46 46),Z3608,(R u85 Z1107 85)⟩,⟨(R Z1312 u28 28),(R Z2616 u52 52),Z3873,(R Z1312 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1391 u123 123),Z2764,(R (R Z3930 u12 12) u76 76)⟩,⟨(R u106 Z503 106),Z1586,(R u57 Z3003 57),(R u106 Z503 106)⟩,⟨Z923,(R u101 Z1995 101),Z3318,Z923⟩,⟨(R u85 Z1166 85),Z2388,Z3690,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1506,Z2815,Z4027⟩,⟨(R Z560 u76 76),(R Z1630 u64 64),(R u57 Z3124 57),(R Z560 u76 76)⟩,⟨(R Z962 u17 17),(R u100 Z2049 100),Z3495,(R Z962 u17 17)⟩,⟨Z1206,Z2418,Z3784,Z1206⟩⟩,⟨⟨(R u100 Z180 100),Z1533,(R (R Z2884 u52 52) u64 64),Z4126⟩,⟨Z757,Z1785,Z3211,Z757⟩,⟨(R u21 Z1044 21),Z2170,Z3540,(R u21 Z1044 21)⟩,⟨(R u57 Z1245 57),(R u57 Z2490 57),Z3837,(R u57 Z1245 57)⟩⟩,⟨⟨Z402,Z1562,(R u57 Z2927 57),Z4162⟩,⟨Z813,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3296,Z813⟩,⟨Z1128,(R u101 Z2316 101),Z3616,Z1128⟩,⟨(R Z1338 u122 122),(R u116 Z2675 116),Z3877,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1422,Z2770,(R (R Z3936 u12 12) u76 76)⟩,⟨Z528,Z1591,(R u57 Z3013 57),Z528⟩,⟨Z929,Z2019,Z3325,Z929⟩,⟨(R u85 Z1171 85),Z2395,Z3727,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1512,(R Z2832 u53 53),Z4056⟩,⟨Z647,Z1654,(R u121 Z3143 121),Z647⟩,⟨Z971,(R u100 Z2056 100),Z3508,Z971⟩,⟨Z1218,Z2425,Z3792,Z1218⟩⟩,⟨⟨Z287,Z1540,Z2909,Z4134⟩,⟨Z775,(R u100 Z1798 100),(R Z3235 u64 64),Z775⟩,⟨(R u85 Z1066 85),Z2196,Z3566,(R u85 Z1066 85)⟩,⟨(R u121 Z1268 121),(R Z2562 u52 52),Z3859,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z408 1),Z1569,(R u121 Z2941 121),(R u1 Z408 1)⟩,⟨Z823,(R u110 (R u101 Z1933 101) 110),Z3300,Z823⟩,⟨(R u21 Z1133 21),(R u110 (R u106 Z2362 106) 110),Z3620,(R u21 Z1133 21)⟩,⟨Z1352,(R u116 Z2682 116),Z3881,Z1352⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

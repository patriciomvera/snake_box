import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2570405 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211631) (lf 286725) (lf 286725)) (lf 92919941079177) (lf 15906480325) (lf 130307497500845)) (node (node (lf 112709673787525) (lf 126454307012636) (lf 112709673787525) (lf 112709673787525)) (lf 132503030833321) (lf 14765555860) (lf 1859763)) (node (node (lf 14429708439) (lf 1376363) (lf 14429708439) (lf 14429708439)) (lf 35738221912093) (lf 53332689936415) (lf 141304358904001)) (node (node (lf 1318945) (lf 123159664394326) (lf 1318945) (lf 1318945)) (lf 811075) (lf 56631493189671) (lf 3522869))) (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (lf 1532067) (lf 16040730831) (lf 132507192058063)) (node (node (lf 82209907429036952849055752) (lf 125354929586206) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 6863008549520194945170) (lf 23086235734) (lf 140754200477928)) (node (node (lf 10805747849) (lf 131953475846196) (lf 10805747849) (lf 10805747849)) (lf 9298023808194401697948) (lf 140202699612375) (lf 3227907)) (node (node (lf 123705863954577) (lf 139653010145376) (lf 123705863954577) (lf 123705863954577)) (lf 1630279) (lf 66528037642343) (lf 3178821))) (node (node (node (lf 4764917767) (lf 3473791) (lf 4764917767) (lf 4764917767)) (lf 12684992653) (lf 16174948559) (lf 13577312605488510992432)) (node (node (lf 12013756563) (lf 548899) (lf 12013756563) (lf 12013756563)) (lf 16577388695) (lf 1810525) (lf 1711436586065559612)) (node (node (lf 981886983952621714) (lf 139650191573046) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216672815) (lf 6510321697) (lf 3178773)) (node (node (lf 1368227) (lf 16644923512) (lf 1368227) (lf 1368227)) (lf 14027382981) (lf 16712016101) (lf 3424599))) (node (node (node (lf 11342520455) (lf 15771762704) (lf 11342520455) (lf 11342520455)) (lf 12819226791) (lf 6107619411) (lf 9445818464106941382832)) (node (node (lf 1482901) (lf 16107462768) (lf 1482901) (lf 1482901)) (lf 12685107379) (lf 15101304989) (lf 141304358887647)) (node (node (lf 8117414157133615890572) (lf 15033983072) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9371810785588751548574) (lf 59930162520101) (lf 3211559)) (node (lf 8412526040113556504708) (lf 1695939) (lf 68727060930661) (lf 3375461)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (lf 15637749925) (lf 15906480269) (lf 1957999)) (node (node (lf 918828892453707908) (lf 138548935098396) (lf 918828892453707908) (lf 918828892453707908)) (lf 8855301943827497320616) (lf 6376054807) (lf 16712130791)) (node (node (lf 100615985488019) (lf 16912810108) (lf 100615985488019) (lf 100615985488019)) (lf 68723570810925) (lf 69825364418639) (lf 141304224686305)) (node (node (lf 53328528793617) (lf 15772336214) (lf 53328528793617) (lf 53328528793617)) (lf 1859779) (lf 13208364209366475784230) (lf 3473719))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 16040845519) (lf 140203773452495)) (node (node (lf 7674638256168252850316) (lf 131951999451166) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387137825643986964) (lf 6376104027) (lf 8389615675)) (node (node (lf 1269787) (lf 105565330604086) (lf 1269787) (lf 1269787)) (lf 35738356244511) (lf 122609976598687) (lf 3326211)) (node (node (lf 15100813469) (lf 136354743648356) (lf 15100813469) (lf 15100813469)) (lf 12027664488512300269574) (lf 132506789404901) (lf 3211591))) (node (node (node (lf 13355786375) (lf 86871082516496) (lf 13355786375) (lf 13355786375)) (lf 4228259887) (lf 15101206733) (lf 132507192107241)) (node (node (lf 29139004465171) (lf 14362001443) (lf 29139004465171) (lf 29139004465171)) (lf 1581239) (lf 53332555702301) (lf 1153060609606910172)) (node (node (lf 51131384602653) (lf 123158187999296) (lf 51131384602653) (lf 51131384602653)) (lf 140200686117047) (lf 141302345490593) (lf 3244315)) (node (node (lf 55528894341157) (lf 17047576702) (lf 55528894341157) (lf 55528894341157)) (lf 127557309087940) (lf 16712016041) (lf 3211609))) (node (node (node (lf 9731907717) (lf 86871887822876) (lf 9731907717) (lf 9731907717)) (lf 16040452239) (lf 1794259) (lf 1007667)) (node (node (lf 30238650327059) (lf 16912769148) (lf 30238650327059) (lf 30238650327059)) (lf 16845856923) (lf 16980353229) (lf 9445881521099734106302)) (node (node (lf 86441664369572614550798350) (lf 15436636262) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 11806208975238779502624) (lf 13134568226422340206628) (lf 3195179)) (node (lf 10846928735012479320070) (lf 1053962173398220994) (lf 68727060930605) (lf 3539301)))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 6376005711) (lf 69826572574799)) (node (node (lf 113810124972175) (lf 11275583518) (lf 113810124972175) (lf 113810124972175)) (lf 3959857203) (lf 135804653068439) (lf 17114783959)) (node (node (lf 118209782210711) (lf 12080144436) (lf 118209782210711) (lf 118209782210711)) (lf 139100906021045) (lf 140202833862875) (lf 141303419248833)) (node (node (lf 53330676293661) (lf 139652339056726) (lf 53330676293661) (lf 53330676293661)) (lf 15369609413) (lf 9076870068535266394278) (lf 3211583))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (lf 7315365933) (lf 1712209) (lf 9372026984762365821102)) (node (node (lf 1543675923) (lf 1376291) (lf 1543675923) (lf 1543675923)) (lf 1499191) (lf 14967087323) (lf 16980599003)) (node (node (lf 120407194837147) (lf 123157516910646) (lf 120407194837147) (lf 120407194837147)) (lf 69823350956087) (lf 9371954918371161194654) (lf 3482023)) (node (node (lf 123708011454609) (lf 15772467302) (lf 123708011454609) (lf 123708011454609)) (lf 15503909063) (lf 136905372803303) (lf 3195211))) (node (node (node (lf 11208417415) (lf 98965710602256) (lf 11208417415) (lf 11208417415)) (lf 3154436111) (lf 123709085556881) (lf 141303419363505)) (node (node (lf 1220755) (lf 15301640227) (lf 1220755) (lf 1220755)) (lf 1482921) (lf 15101305051) (lf 1153060608667254972)) (node (node (lf 85837127663781805736230924) (lf 15772155968) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200551866551) (lf 1013431976714698912) (lf 3522845)) (node (node (lf 125905692598437) (lf 138555109113976) (lf 125905692598437) (lf 125905692598437)) (lf 127557309087880) (lf 909419) (lf 3178845))) (node (node (node (lf 11342585993) (lf 98966515908636) (lf 11342585993) (lf 11342585993)) (lf 35737416605713) (lf 14698569875) (lf 2056439)) (node (node (lf 47832447049751) (lf 12215189558) (lf 47832447049751) (lf 47832447049751)) (lf 35738222026781) (lf 9298167940976811278492) (lf 9408965512754617893054)) (node (node (lf 105014031999119) (lf 16107044931) (lf 105014031999119) (lf 105014031999119)) (lf 1441187619047604256) (lf 1062977070778040516) (lf 3457327)) (node (lf 127005875314855) (lf 6241755205) (lf 110016824881924623630434348) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (lf 1925293) (lf 7449862223) (lf 110620845065368920025317422)) (node (node (lf 927837190414786694) (lf 10603749406) (lf 927837190414786694) (lf 927837190414786694)) (lf 12282405043) (lf 1108003719927611542) (lf 16577650871)) (node (node (lf 10134659209) (lf 125356405981236) (lf 10134659209) (lf 10134659209)) (lf 139100905971885) (lf 123710025162911) (lf 9482770504547611443392)) (node (node (lf 123705863954589) (lf 15772418144) (lf 123705863954589) (lf 123705863954589)) (lf 15369543813) (lf 9076870067985174806694) (lf 3473729))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 53331750395921) (lf 62129856913489)) (node (node (lf 10134659219) (lf 12214255651) (lf 10134659219) (lf 10134659219)) (lf 1396149973036613654) (lf 14967070875) (lf 2072701)) (node (node (lf 837756402579759250) (lf 15772074038) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576148511) (lf 1843297) (lf 3178761)) (node (node (lf 319523) (lf 139653412798566) (lf 319523) (lf 319523)) (lf 118211393151111) (lf 136904835915945) (lf 3342667))) (node (node (node (lf 145136138895364) (lf 13087408144) (lf 145136138895364) (lf 145136138895364)) (lf 91277957943850287122137102) (lf 16174948497) (lf 9445818464107210014928)) (node (node (lf 10537312389) (lf 1925155) (lf 10537312389) (lf 10537312389)) (lf 2039977) (lf 14832853149) (lf 1720444884831944766)) (node (node (lf 6936696433977169445004) (lf 139650862661696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140200551833759) (lf 6913040483) (lf 3178789)) (node (lf 125905692565637) (lf 12175328519692063703106) (lf 1958123) (lf 3473761))) (node (node (node (lf 1155085) (lf 13087506460) (lf 1155085) (lf 1155085)) (lf 97318524493969) (lf 14765670596) (lf 2056419)) (node (node (lf 12282159251) (lf 14362673238) (lf 12282159251) (lf 12282159251)) (lf 68723570860061) (lf 53332690034719) (lf 141304359002305)) (node (node (lf 8191075032088930599054) (lf 16912449603) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1597507) (lf 1062977070777794724) (lf 3391797)) (node (lf 127005875298439) (lf 14832771277) (lf 139104396091565) (lf 3178861))))) (node (node (node (node (node (lf 286727) (lf 3244399) (lf 286727) (lf 286727)) (lf 11879653543) (lf 13758931085) (lf 8855504637150434525356)) (node (node (lf 95118293082253) (lf 15771861020) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607917) (lf 1761367) (lf 1728691)) (node (node (lf 12282159239) (lf 1925288) (lf 12282159239) (lf 12282159239)) (lf 68723839311917) (lf 69825498701855) (lf 141304358772929)) (node (node (lf 35736342749213) (lf 125358687682646) (lf 35736342749213) (lf 35736342749213)) (lf 1614019) (lf 13208364209916567371846) (lf 3359031))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (lf 1925307) (lf 14027448463) (lf 140203907735759)) (node (node (lf 6493974569610265067656) (lf 126454441230366) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482805) (lf 23086432342) (lf 2056315)) (node (node (lf 1319061) (lf 136351522422836) (lf 1319061) (lf 1319061)) (lf 9298023808193998979228) (lf 122610245099679) (lf 3252619)) (node (node (lf 123708011454623) (lf 126459138850916) (lf 123708011454623) (lf 123708011454623)) (lf 56630687948871) (lf 66528037642341) (lf 3227973))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 14027448465) (lf 13577312605488510795824)) (node (node (lf 14161240211) (lf 1597475) (lf 14161240211) (lf 14161240211)) (lf 105015642742935) (lf 68725987057755) (lf 1711436585126035516)) (node (node (lf 1286173) (lf 12885450816) (lf 1286173) (lf 1286173)) (lf 69823216672799) (lf 12986944728738600452128) (lf 3195157)) (node (node (lf 1466531) (lf 16912449643) (lf 1466531) (lf 1466531)) (lf 13356277897) (lf 15638241449) (lf 3490135))) (node (node (node (lf 1122439) (lf 131951059927056) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 5839151123) (lf 9445818463007429755056)) (node (node (lf 10537312389) (lf 16643981347) (lf 10537312389) (lf 10537312389)) (lf 12685107355) (lf 139103322218701) (lf 141304358887615)) (node (node (lf 1302559) (lf 15301640259) (lf 1302559) (lf 1302559)) (lf 9371810785588483047582) (lf 59930430971941) (lf 3227943)) (node (lf 1368103) (lf 1794255) (lf 62129722662989) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (lf 15637815465) (lf 8707854109071898083468) (lf 69826572574823)) (node (node (lf 9961593105863934074886) (lf 139648446742556) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8855301943827497320592) (lf 5839052823) (lf 16712130775)) (node (node (lf 118208171532435) (lf 17047027838) (lf 118208171532435) (lf 118208171532435)) (lf 68723570810909) (lf 69825364418591) (lf 141304224686273)) (node (node (lf 53330676293663) (lf 131955757547606) (lf 53330676293663) (lf 53330676293663)) (lf 1613893) (lf 128108608413863) (lf 3506487))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (lf 4094042157) (lf 14966972559) (lf 131407143362735)) (node (node (lf 7674638256168252850312) (lf 136350046027806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1387141674136010772) (lf 6241869907) (lf 8523833435)) (node (node (lf 10404369013426366930962) (lf 12214362166) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 69823350956091) (lf 140202699579551) (lf 3350935)) (node (node (lf 123705863938193) (lf 138553766936676) (lf 123705863938193) (lf 123705863938193)) (lf 14430101703) (lf 136904835916005) (lf 3227975))) (node (node (node (lf 10134610055) (lf 9663963152) (lf 10134610055) (lf 10134610055)) (lf 3288719375) (lf 16174948557) (lf 141303419363565)) (node (node (lf 29139004465157) (lf 14362632278) (lf 29139004465157) (lf 29139004465157)) (lf 1499305) (lf 68725987057693) (lf 1153060609606910140)) (node (node (lf 51129237020685) (lf 125357211287616) (lf 51129237020685) (lf 51129237020685)) (lf 140200686117039) (lf 141302345474257) (lf 3293467)) (node (node (lf 55528894275589) (lf 136355548954736) (lf 55528894275589) (lf 55528894275589)) (lf 114362498449544) (lf 9150666052579048063144) (lf 3227993))) (node (node (node (lf 11342520453) (lf 10469269532) (lf 11342520453) (lf 11342520453)) (lf 8781505959783715618958) (lf 1728659) (lf 811059)) (node (node (lf 47832446984211) (lf 17046683683) (lf 47832446984211) (lf 47832446984211)) (lf 9224227824150620029082) (lf 14832738461) (lf 9445881521099733975230)) (node (node (lf 86441664369572614550765582) (lf 876611) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1441187619047702576) (lf 13134550210374361710628) (lf 3244331)) (node (lf 10847144907794593103878) (lf 1679437) (lf 68726792429645) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (lf 1433773) (lf 7449747535) (lf 69826572574767)) (node (node (lf 96217938911367) (lf 98966650126366) (lf 96217938911367) (lf 96217938911367)) (lf 3557187603) (lf 1108007568553951430) (lf 17114783927)) (node (node (lf 118209782145159) (lf 13087703092) (lf 118209782145159) (lf 118209782145159)) (lf 139100906021021) (lf 123710025195679) (lf 9482770506747171700928)) (node (node (lf 53330676293649) (lf 125359358771296) (lf 53330676293649) (lf 53330676293649)) (lf 13758931077) (lf 8781695141208057757862) (lf 3375425))) (node (node (node (lf 13221666949) (lf 3473789) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 62128917192783) (lf 9372022478413690945710)) (node (node (lf 1812111379) (lf 1376419) (lf 1812111379) (lf 1812111379)) (lf 1396149973036711974) (lf 16846135515) (lf 16980598971)) (node (node (lf 120407060603027) (lf 125356540198966) (lf 120407060603027) (lf 120407060603027)) (lf 35738356146207) (lf 9371954918371161129118) (lf 3514795)) (node (node (lf 8265006124671624773776) (lf 131956831289446) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14430036103) (lf 16175145191) (lf 3244363))) (node (node (node (lf 13355901063) (lf 100065222246416) (lf 13355901063) (lf 13355901063)) (lf 7449468967) (lf 132505178579089) (lf 132507057856689)) (node (node (lf 99516339626131) (lf 15302156388) (lf 99516339626131) (lf 99516339626131)) (lf 2039989) (lf 139103322218715) (lf 2089087)) (node (node (lf 121506840682651) (lf 131954281152576) (lf 121506840682651) (lf 121506840682651)) (lf 140200551866527) (lf 1153045214564941984) (lf 3359007)) (node (node (lf 99517145063557) (lf 139654620758136) (lf 99517145063557) (lf 99517145063557)) (lf 127557309071496) (lf 876643) (lf 3244381))) (node (node (node (lf 1187977) (lf 100066027552796) (lf 1187977) (lf 1187977)) (lf 62126769446957) (lf 14832787653) (lf 2023651)) (node (node (lf 47832446984199) (lf 12886278208) (lf 47832446984199) (lf 47832446984199)) (lf 68723839311931) (lf 1826911) (lf 141304359002361)) (node (node (lf 122606218043535) (lf 16107724912) (lf 122606218043535) (lf 122606218043535)) (lf 1441187618913386528) (lf 1062977070778040484) (lf 3178801)) (node (lf 127004935774343) (lf 7315497029) (lf 139104396091621) (lf 3539303)))) (node (node (node (node (lf 873787397950718084) (lf 3408249) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433763) (lf 7449731087) (lf 110621361578709332567638062)) (node (node (lf 927837191354310790) (lf 13087522846) (lf 927837191354310790) (lf 927837191354310790)) (lf 12148170899) (lf 1108007568553853078) (lf 2039929)) (node (node (lf 1237141) (lf 126455917625396) (lf 1237141) (lf 1237141)) (lf 139100905906333) (lf 140202833862863) (lf 9482761497348356702400)) (node (node (lf 10805829777) (lf 131956428636256) (lf 10805829777) (lf 10805829777)) (lf 15369609413) (lf 1908841) (lf 3506497))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (lf 12684992677) (lf 62127843418129) (lf 62129856913457)) (node (node (lf 10403094675) (lf 12215148598) (lf 10403094675) (lf 10403094675)) (lf 12819292327) (lf 14698569883) (lf 68727732019293)) (node (node (lf 981871590655615122) (lf 131953610063926) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216705591) (lf 6510338141) (lf 3293455)) (node (node (lf 417827) (lf 16107044971) (lf 417827) (lf 417827)) (lf 127007486173319) (lf 15638257833) (lf 3227987))) (node (node (node (lf 9731907719) (lf 117657408552976) (lf 9731907719) (lf 9731907719)) (lf 11879702695) (lf 132506252353681) (lf 9445818464107210014896)) (node (node (lf 12147990677) (lf 1335403) (lf 12147990677) (lf 12147990677)) (lf 1116998272919437480) (lf 139103053766813) (lf 1720444884026638398)) (node (node (lf 8117288054694580748428) (lf 14362001475) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 140200551768223) (lf 15504023779) (lf 3195173)) (node (lf 125906229436549) (lf 1695949) (lf 1925347) (lf 3490145))) (node (node (node (lf 15944059559941) (lf 117658213859356) (lf 15944059559941) (lf 15944059559941)) (lf 132503030849705) (lf 14765670548) (lf 2056403)) (node (node (lf 14429642899) (lf 15033761888) (lf 14429642899) (lf 14429642899)) (lf 35738221977645) (lf 53332690001999) (lf 141304358969585)) (node (node (lf 8191210140627843104918) (lf 16913031292) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 565315) (lf 1892455) (lf 3424565)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 132507057627309) (lf 3309933))))) (node (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (lf 11879653541) (lf 15906611405) (lf 9298240007368015970476)) (node (node (lf 112710479126669) (lf 131951865233436) (lf 112710479126669) (lf 112710479126669)) (lf 132503030800529) (lf 5839151127) (lf 1126035161941164210)) (node (node (lf 14429642887) (lf 16107503728) (lf 14429642887) (lf 14429642887)) (lf 68723839311901) (lf 69825364451415) (lf 141304224751857)) (node (node (lf 53328528793629) (lf 126458199326806) (lf 53328528793629) (lf 53328528793629)) (lf 1630403) (lf 13208364209916567371814) (lf 3408183))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (lf 1053944579064430754) (lf 14966972615) (lf 140203907735727)) (node (node (lf 7674566190327676371080) (lf 10604077086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387141674136125476) (lf 23086432352) (lf 8523849851)) (node (node (lf 1220745) (lf 138550545711156) (lf 1220745) (lf 1220745)) (lf 1564735) (lf 140202699612319) (lf 3260675)) (node (node (lf 10805813393) (lf 15772450916) (lf 10805813393) (lf 10805813393)) (lf 56630151012359) (lf 1621361844068098150) (lf 3293509))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (lf 15906218125) (lf 132506252353743) (lf 13577312605488242360368)) (node (node (lf 7748434236364146507923) (lf 1335363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9076653868811560468630) (lf 68725718605853) (lf 141304224653533)) (node (node (lf 51129237069845) (lf 13087801408) (lf 51129237069845) (lf 51129237069845)) (lf 96114251527134608856825886) (lf 141302345490653) (lf 3277079)) (node (node (lf 1859747) (lf 16913358972) (lf 1859747) (lf 1859747)) (lf 15638077639) (lf 16712081641) (lf 3539287))) (node (node (node (lf 11342520455) (lf 136349106503696) (lf 11342520455) (lf 11342520455)) (lf 12819226767) (lf 12470404365078690807826) (lf 1007715)) (node (node (lf 12147925125) (lf 16644333688) (lf 12147925125) (lf 12147925125)) (lf 12819325083) (lf 123709890863261) (lf 141304358756543)) (node (node (lf 52228882882575) (lf 15302418532) (lf 52228882882575) (lf 52228882882575)) (lf 1581121) (lf 59930162274341) (lf 3309863)) (node (lf 56628540203047) (lf 1925327) (lf 62129722662957) (lf 3424613)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 1695823) (lf 62129856897103)) (node (node (lf 87420906365063) (lf 10603487262) (lf 87420906365063) (lf 87420906365063)) (lf 1466419) (lf 12617996332616565440534) (lf 16712130743)) (node (node (lf 118209782145171) (lf 100067638165556) (lf 118209782145171) (lf 118209782145171)) (lf 68723570745373) (lf 69825364353055) (lf 141304224555201)) (node (node (lf 35736342732817) (lf 136353804124246) (lf 35736342732817) (lf 35736342732817)) (lf 1459208065340948484) (lf 131407143297191) (lf 3522871))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (lf 7315267629) (lf 16040714383) (lf 9372026984762366017742)) (node (node (lf 7674638256168252833928) (lf 138549069316126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058213) (lf 6376087635) (lf 8523833403)) (node (node (lf 10404369013426501148690) (lf 13087719478) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738356211759) (lf 140202699514015) (lf 3416479)) (node (node (lf 15100813457) (lf 139653278580836) (lf 15100813457) (lf 15100813457)) (lf 15503843527) (lf 15638257893) (lf 3293511))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 14027432081) (lf 132507192107217)) (node (node (lf 1243008891726479364) (lf 15033172003) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 2039991) (lf 68725718491165) (lf 1153060609606779068)) (node (node (lf 85835946946058649289785356) (lf 126456722931776) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 140200686117023) (lf 141302345474209) (lf 3391773)) (node (node (lf 10773348923200854310916) (lf 138554572243056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1044949476048404616) (lf 1925227) (lf 3277145))) (node (node (node (lf 1122437) (lf 10940022812) (lf 1122437) (lf 1122437)) (lf 1450033) (lf 14698602707) (lf 679987)) (node (node (lf 30238650327047) (lf 17046986878) (lf 30238650327047) (lf 30238650327047)) (lf 1548349) (lf 16980353181) (lf 9445881521099197104318)) (node (node (lf 88521357582479) (lf 1925187) (lf 88521357582479) (lf 88521357582479)) (lf 1441187619047702560) (lf 128108474425541) (lf 3309867)) (node (lf 96218610196615) (lf 5436448837) (lf 68726792429613) (lf 3408231)))) (node (node (node (node (lf 1597575) (lf 3391859) (lf 1597575) (lf 1597575)) (lf 1417379) (lf 6375989319) (lf 69826438291535)) (node (node (lf 113810124955783) (lf 100066161770526) (lf 113810124955783) (lf 113810124955783)) (lf 3959873587) (lf 999917328870719638) (lf 16577781975)) (node (node (lf 7896026205551422750854) (lf 117659824472116) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 139101174472885) (lf 123710025162959) (lf 9482770506747171569856)) (node (node (lf 10805829789) (lf 126458870415456) (lf 10805829789) (lf 10805829789)) (lf 1876165) (lf 9076843046387410583718) (lf 3408193))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 53331750412305) (lf 1974385)) (node (node (lf 5570207763) (lf 12080021539) (lf 5570207763) (lf 5570207763)) (lf 1396149973036711958) (lf 14832853147) (lf 17114816731)) (node (node (lf 102815008776339) (lf 126456051843126) (lf 102815008776339) (lf 102815008776339)) (lf 69823350956079) (lf 9371954918370892693662) (lf 3547567)) (node (node (lf 1335331) (lf 136354877866086) (lf 1335331) (lf 1335331)) (lf 15503777927) (lf 132506789404841) (lf 3260747))) (node (node (node (lf 13356032135) (lf 105562780467216) (lf 13356032135) (lf 13356032135)) (lf 4228243471) (lf 16175079633) (lf 141303419347153)) (node (node (lf 10537312403) (lf 15435874339) (lf 10537312403) (lf 10537312403)) (lf 1581225) (lf 123709890977949) (lf 1720444884832075870)) (node (node (lf 121508719730843) (lf 136352327729216) (lf 121508719730843) (lf 121508719730843)) (lf 105015642808479) (lf 1153045214564843680) (lf 3490079)) (node (node (lf 125906229469349) (lf 139654889193596) (lf 125906229469349) (lf 125906229469349)) (lf 630851) (lf 1007723) (lf 3318163))) (node (node (node (lf 11342585993) (lf 105563585773596) (lf 11342585993) (lf 11342585993)) (lf 62126769446929) (lf 14832787605) (lf 2023635)) (node (node (lf 10256777031044682629126) (lf 1376323) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 33539064504349) (lf 53332690034775) (lf 141304359002353)) (node (node (lf 122608365592727) (lf 16643981379) (lf 122608365592727) (lf 122608365592727)) (lf 17248559295) (lf 1044961022799544484) (lf 3211569)) (node (lf 127005875364007) (lf 7315628109) (lf 132507057823949) (lf 3178857)))) (node (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 14027448519) (lf 110621361574202983892762670)) (node (node (lf 82209907429036952849072140) (lf 117658348077086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12550856883) (lf 9076798001593970114710) (lf 25233924200)) (node (node (lf 1319063) (lf 12080472116) (lf 1319063) (lf 1319063)) (lf 7084401006900703232156) (lf 123710025097375) (lf 3162371)) (node (node (lf 12953329823) (lf 136354475212896) (lf 12953329823) (lf 12953329823)) (lf 13758931077) (lf 62129454243941) (lf 3522881))) (node (node (node (lf 1543626759) (lf 3408255) (lf 1543626759) (lf 1543626759)) (lf 11611185293) (lf 62128917192721) (lf 62129722499121)) (node (node (lf 10403111059) (lf 12885426211) (lf 10403111059) (lf 10403111059)) (lf 12819292311) (lf 16846119067) (lf 1711436586065690716)) (node (node (lf 981886983952629915) (lf 136351656640566) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823216705567) (lf 6510338129) (lf 3457297)) (node (node (lf 811043) (lf 16108052592) (lf 811043) (lf 811043)) (lf 127008023044231) (lf 136905372803301) (lf 3277139))) (node (node (node (lf 92918464454791) (lf 123154966773776) (lf 92918464454791) (lf 92918464454791)) (lf 12819243183) (lf 8855446076609906966672) (lf 8892402629997261095088)) (node (node (lf 1286293) (lf 1925283) (lf 1286293) (lf 1286293)) (lf 94905178124558541550665754) (lf 15101305037) (lf 141304358985967)) (node (node (lf 8117414157133615939732) (lf 14362894422) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7084410014100092207262) (lf 8634112179769926238370) (lf 3227941)) (node (lf 6641602578041397330052) (lf 1679555) (lf 2056427) (lf 3514795))) (node (node (node (lf 42333143965709) (lf 123155772080156) (lf 42333143965709) (lf 42333143965709)) (lf 132504104607919) (lf 14094467220) (lf 2056371)) (node (node (lf 10671546503) (lf 15302197348) (lf 10671546503) (lf 10671546503)) (lf 35738221977629) (lf 69825498701911) (lf 141304358969569)) (node (node (lf 8191210140627843072142) (lf 17046683715) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 581699) (lf 61029942616103) (lf 3473717)) (node (lf 8486285992611741450374) (lf 14027432077) (lf 139104127590605) (lf 3342701))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342703) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11342749833) (lf 14832738445) (lf 9298226494919463764140)) (node (node (lf 918828891648401540) (lf 136349911810076) (lf 918828891648401540) (lf 918828891648401540)) (lf 7084346957107568115856) (lf 6376054855) (lf 17114800375)) (node (node (lf 14429905047) (lf 16644374648) (lf 14429905047) (lf 14429905047)) (lf 33538661785629) (lf 69825364451359) (lf 141304224751841)) (node (node (lf 35736342749201) (lf 14362173526) (lf 35736342749201) (lf 35736342749201)) (lf 1728707) (lf 13208337187768711561254) (lf 3424567))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (lf 1417261) (lf 16040714439) (lf 132507191861423)) (node (node (lf 7674638247921714299016) (lf 15771877406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387141674136125460) (lf 1794139) (lf 8389615707)) (node (node (lf 87970997764232) (lf 139650057355316) (lf 87970997764232) (lf 87970997764232)) (lf 35738356244535) (lf 140202699579599) (lf 3293443)) (node (node (lf 12953329821) (lf 131956697071716) (lf 12953329821) (lf 12953329821)) (lf 56630687883271) (lf 1621361844068098148) (lf 3162439))) (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 123709085573265) (lf 13577312604388730732592)) (node (node (lf 1220629) (lf 1597603) (lf 1220629) (lf 1220629)) (lf 1499317) (lf 68725987057741) (lf 139104127525053)) (node (node (lf 51129505521685) (lf 117660629778496) (lf 51129505521685) (lf 51129505521685)) (lf 140200686117051) (lf 123710025113761) (lf 3162395)) (node (node (lf 1351717) (lf 17046683755) (lf 1351717) (lf 1351717)) (lf 15637979273) (lf 16175145129) (lf 3178841))) (node (node (node (lf 9731907717) (lf 139647641436176) (lf 9731907717) (lf 9731907717)) (lf 16040583343) (lf 1761491) (lf 1007699)) (node (node (lf 1237015) (lf 16912449571) (lf 1237015) (lf 1237015)) (lf 12550824091) (lf 139103322218653) (lf 9445881521099734106334)) (node (node (lf 86441664369572614550798358) (lf 15435874371) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356260913) (lf 13134568226422340206660) (lf 3162411)) (node (lf 56628540137479) (lf 1794243) (lf 68727060930637) (lf 3457381)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (lf 385069) (lf 5436465223) (lf 62129856897071)) (node (node (lf 113809185431687) (lf 10940039198) (lf 113809185431687) (lf 113809185431687)) (lf 3691421747) (lf 135804653068487) (lf 17114783975)) (node (node (lf 118208171532423) (lf 105565196386356) (lf 118208171532423) (lf 118208171532423)) (lf 139101174472891) (lf 123710025195735) (lf 141303956250849)) (node (node (lf 53328528777233) (lf 138552827412566) (lf 53328528777233) (lf 53328528777233)) (lf 1679557) (lf 9076870068535266394310) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (lf 7315234853) (lf 8781650092566125265038) (lf 8855513644349823500462)) (node (node (lf 1204243) (lf 139648580960286) (lf 1204243) (lf 1204243)) (lf 846776247694688404) (lf 6376087579) (lf 17114833147)) (node (node (lf 87421711769747) (lf 117659958689846) (lf 87421711769747) (lf 87421711769747)) (lf 35738356211743) (lf 8265145767599913156766) (lf 3449251)) (node (node (lf 15101075617) (lf 15435915366) (lf 15101075617) (lf 15101075617)) (lf 13893165191) (lf 128108608659625) (lf 3162443))) (node (node (node (lf 13355835527) (lf 11275468816) (lf 13355835527) (lf 13355835527)) (lf 4228243495) (lf 132506252353741) (lf 141303419363537)) (node (node (lf 10537312403) (lf 15033720928) (lf 10537312403) (lf 10537312403)) (lf 1581237) (lf 12839366271999406604316) (lf 1139548160517701820)) (node (node (lf 85837127663781805736280076) (lf 12885778496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 105015911309471) (lf 1153045214564942032) (lf 3490077)) (node (node (lf 95119098552453) (lf 139654083887216) (lf 95119098552453) (lf 95119098552453)) (lf 127556637982856) (lf 893035) (lf 3293529))) (node (node (node (lf 11342520453) (lf 11275567132) (lf 11342520453) (lf 11342520453)) (lf 62126769446959) (lf 14430134419) (lf 1666398938913718322)) (node (node (lf 47830836371463) (lf 12080971828) (lf 47830836371463) (lf 47830836371463)) (lf 35738222026805) (lf 139103053652125) (lf 9445881518900173848766)) (node (node (lf 122606218076303) (lf 1925315) (lf 122606218076303) (lf 122606218076303)) (lf 11806208975238779502624) (lf 130307766132933) (lf 3326251)) (node (lf 127005338443943) (lf 7315529805) (lf 110016382146554406048989228) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 1532077) (lf 7449731143) (lf 69826438291503)) (node (node (lf 113811198828687) (lf 105563719991326) (lf 113811198828687) (lf 113811198828687)) (lf 3691405331) (lf 1108007568553951382) (lf 16577781943)) (node (node (lf 10805764245) (lf 123157382692916) (lf 10805764245) (lf 10805764245)) (lf 139101174472877) (lf 140202833862871) (lf 9482770506746634698944)) (node (node (lf 88521357631633) (lf 15033262176) (lf 88521357631633) (lf 88521357631633)) (lf 1613957) (lf 9076870068535266164902) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686285) (lf 62128917192781) (lf 62129856946225)) (node (node (lf 82814444134824463330082835) (lf 12080930868) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1396146124410372118) (lf 14967070931) (lf 17114816699)) (node (node (lf 120407194820755) (lf 12214689846) (lf 120407194820755) (lf 120407194820755)) (lf 69823350956063) (lf 9371950412022486253726) (lf 3383707)) (node (node (lf 303139) (lf 138553901154406) (lf 303139) (lf 303139)) (lf 127008023109831) (lf 16712016103) (lf 3293515))) (node (node (node (lf 7305658333200028598407) (lf 9664225296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449600047) (lf 15101206673) (lf 141303419314353)) (node (node (lf 12147925139) (lf 15436374118) (lf 12147925139) (lf 12147925139)) (lf 2040001) (lf 16980353243) (lf 1720444884832075838)) (node (node (lf 103914654638229) (lf 138551351017536) (lf 103914654638229) (lf 103914654638229)) (lf 140200551833775) (lf 1153045214430625952) (lf 3522847)) (node (lf 125905424130181) (lf 647235) (lf 1941739) (lf 3408225))) (node (node (node (lf 1384585) (lf 10469531676) (lf 1384585) (lf 1384585)) (lf 11216124826914795126800) (lf 14832672917) (lf 2023603)) (node (node (lf 10671546515) (lf 1597608) (lf 10671546515) (lf 10671546515)) (lf 68723570860085) (lf 69825498701915) (lf 141304359002337)) (node (node (lf 7010483411371519295630) (lf 16644595832) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 17248559265) (lf 1062975421309026468) (lf 3375413)) (node (lf 127005338427527) (lf 14027432133) (lf 139104396091597) (lf 3260777)))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (lf 1925295) (lf 14966989007) (lf 140203907735783)) (node (node (lf 82209907429036952849072136) (lf 123155906297886) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12282388627) (lf 8120967255) (lf 17249018089)) (node (node (lf 1237129) (lf 15772057652) (lf 1237129) (lf 1237129)) (lf 9298023808194401697964) (lf 140202833862815) (lf 3187075)) (node (node (lf 15100813471) (lf 138553498501216) (lf 15100813471) (lf 15100813471)) (lf 15369543813) (lf 66527500755045) (lf 3547567))) (node (node (node (lf 2617434119) (lf 3441023) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 15101206735) (lf 13577312605488510992464)) (node (node (lf 12013723795) (lf 12886237248) (lf 12013723795) (lf 12013723795)) (lf 12282290327) (lf 9224371956933029675162) (lf 1711436586065690684)) (node (node (lf 981886983818403986) (lf 138550679928886) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638307647519) (lf 6510338081) (lf 3490067)) (node (node (lf 1351843) (lf 16643981419) (lf 1351843) (lf 1351843)) (lf 8486466157489704943750) (lf 16175145189) (lf 3359063))) (node (node (node (lf 9731907719) (lf 125353990062096) (lf 9731907719) (lf 9731907719)) (lf 11879702671) (lf 1728595) (lf 9445818464107209818288)) (node (node (lf 1220741) (lf 16107044899) (lf 1220741) (lf 1220741)) (lf 12819341499) (lf 16980386013) (lf 141304358985951)) (node (node (lf 8117414155484147122316) (lf 15033172035) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9371810785588751548590) (lf 1876069) (lf 3309861)) (node (lf 8412490009117514285188) (lf 1794253) (lf 1941613) (lf 3539297))) (node (node (node (lf 86321394720901) (lf 125354795368476) (lf 86321394720901) (lf 86321394720901)) (lf 97318390276241) (lf 120960373522580) (lf 1859795)) (node (node (lf 12282224791) (lf 15436415078) (lf 12282224791) (lf 12282224791)) (lf 68723839311925) (lf 53332690001951) (lf 141304358904033)) (node (node (lf 8191210140077751713934) (lf 17047249022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 680003) (lf 57731273252903) (lf 3506485)) (node (lf 11342766245) (lf 14832738501) (lf 139104127590573) (lf 3162479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x60c4ebc32f06d9 0x251c24f894893b3 0x24bc24f893093b7 0x277e35286d893bb) (w 0xd2c11249e18686 0x199c36c4347868e 0x18c036801a8697 0x2796381855693c7)) (q (w 0x202c3f1c82f0fc5 0x21e201808693cf 0x27a634885270925 0x1e0a3dfc83b0f7d) (w 0x140c4f049eb9076 0x27be417882c93db 0x9a404c49f18fae 0x19dc340859093e7))) (q (q (w 0x27de30586d693eb 0x27e633a867b0dcd 0x1b644fdc6690569 0x1ccc41f878b13fb) (w 0x1cbe3e087c30e5e 0x1f0628e851307d1 0x1b244ffc67b08f5 0x280e14782b49403)) (q (w 0x1abc3644a0581e2 0x28263488496940f 0x20ec41c4a0b8202 0x1b64507c82b141b) (w 0x2846352850b0d82 0x284e07b80fd0035 0x125624a86750935 0x11f250ac5150756)))) (q (q (q (w 0x28660728a17872e 0x18fc35e89ef1015 0x287616c88f29437 0xb3c4794a1f92aa) (w 0x15642c14a2185a2 0x1d36417874c9447 0x289641c883b1031 0x289e35786f90d99)) (q (w 0x1e52514c0e108f5 0xb5c50f4a2b905e 0x28be41487b0945b 0x287c51682d5120d) (w 0x28b622a854e943f 0x19ba518c6af0d99 0x154a409c7371026 0xb4c4834a338e06))) (q (q (w 0xd6c1124a3585a2 0x28e637986a0946f 0x1dda3bdc81f0ef5 0xe541e74a3b93d6) (w 0x28fe2e18570947b 0x290647982cb1251 0x290e16482d511e1 0x1cdc3bb4a419482)) (q (w 0x29161d885948e6f 0x1de23edc7dd0fb5 0x1f5c2a14a479456 0x292e1d884989493) (w 0x12fa526c519092d 0xe3c23c4a4f8a46 0x23bc16c892294a3 0x1b2a51aca3514a7))))) (q (q (q (q (w 0xecc24d4a558d5e 0x125224dc6910a56 0xcc436c4a578766 0x296e41d879294b3) (w 0x264a52ec6f71461 0x69c4344a5f8b3e 0x298e4f5879294c3 0x299644382d910dd)) (q (w 0x2242533c0e110e1 0xaca534c89705aa 0x1202128c25504a2 0x6540bc4255871e) (w 0x29b622a855694d7 0x23ba537c28f0551 0x17cc3684a7181c2 0x1cce399874e94e7))) (q (q (w 0x1d3e48782d511dd 0x3844934a759442 0x279e4f3864694ef 0xf643b687d50f6d) (w 0xecc00d4a798422 0xc5618a86cc94f7 0x1dba53ec2ed0d99 0x243a3b7c2110e56)) (q (w 0x20bc40d4a7f834e 0x119c23d4a818ef2 0x282e2958a0a9507 0x299a542c195024d) (w 0x13b423d4a6781ba 0x2a260ca8890950f 0x2a2e47782cb1219 0x2a2c16882c711e1)))) (q (q (q (w 0xf3c1fb83d09517 0x2a3e4178778951b 0x25de47289770035 0x2a4648082cb126d) (w 0x2a4e16582d91279 0x2a5627785f70da1 0x120254bc3b30931 0x2a661c784eb01aa)) (q (w 0x20e21a8c3510449 0x2a6e1b88a5b94b6 0x243a54eca4706e5 0x29ea54fc917035e) (w 0x65444f4a7b870a 0x207c40e4aa18352 0x1a74552c7971547 0x295a554c371154f))) (q (q (w 0x137c2a94aab8a1e 0x6a40934aad833e 0x1fae41d87ea955f 0x12fa558c6ab0db1) (w 0x1db41084ab38d62 0x2ad626f8a5c8edb 0x2ade0cf851f0aa9 0x2ae647d82d91339)) (q (w 0x203434e87311041 0x2aee20086588e63 0x109425883ff07d1 0x12fa55ec5550aae) (w 0x6a55fc4710266 0x3ec44dc88f1136 0x2272560c101020a 0x2b04465895d1426)))))) (q (q (q (q (q (w 0x54626581509427 0x20c2561ca6306d9 0x207c4184ac58ef6 0x2b1656286c0958f) (w 0x1a12564c4cb0d81 0x13ac12a4acb8966 0xf4c1fc8480959b 0x11ac1f489e3071e)) (q (w 0x197438b49e388d2 0x135c25986f10c0e 0xe541e083e90962 0x278c23e847b071e) (w 0x34400d49e3870a 0x278e1c289e301be 0x49a567ca47054d 0xe7c23e4ad180e6))) (q (q (w 0x2b56233849695a7 0x20aa56bca0f0d7d 0x15043604ad993d6 0x20ec3c9882b06da) (w 0x1a9419882b30f06 0x1b0456c82b28f07 0x243256cc6a50662 0xdaa56dc2cd05a6)) (q (w 0xcc41594add865e 0x2b863c9836c95bf 0x2b8e1988ac30565 0xdb4515ca2b1059) (w 0x123439a87c495cb 0xeb44f147c58f1a 0x16342c580550382 0x1e0e17f878293c7)))) (q (q (q (w 0x87c130825b13c5 0xb3416c81fb0426 0x1540e0853905ae 0x278e2c586890d42) (w 0x1202573c3950ae9 0x2b141524ae989d6 0x2002562c30b0996 0x1864517c3d9145e)) (q (w 0x2bb635786e695d7 0x1e1e41f881f0f0d 0x1c82577c6d90566 0x2bc6003876b102e) (w 0x15c42ba823f0c09 0xc4418c822495e7 0x1cb441686c095eb 0x2be61cf8af295ef))) (q (q (w 0x15a257dc28f0549 0x17f42b84afd8cca 0x2c0614782b295ff 0xc4e189831b0449) (w 0x31218dc72b0e51 0xa7434247298536 0x1cae3ee87c2853b 0x1a123e1c3311601)) (q (w 0x1a943604b038d62 0x140c1a18aee960b 0x20ac3604b078d4a 0x24cc2f0893a9613) (w 0x2c3657286c09617 0xa9c587ca4706d9 0x10742fd83e89623 0x17ee1c286610cb6))))) (q (q (q (q (w 0x2c4e33082390cb1 0x892303c6590c0e 0x28ac35f4b158d6e 0x2c662f486be962f) (w 0x1a58dc6370d7d 0x201a390c7230e42 0xfcc35e47238ede 0x1e3639a878c963b)) (q (w 0x8423c0c7350f01 0x177c35e4af195e2 0x1dae3b58210963f 0x159a590c66b0565) (w 0x1ecc1ec4b238cca 0x2c9651586c28f67 0x26b2406c80f1019 0x2732593c9ab0de6))) (q (q (w 0x273a594c6f30df6 0x2ca659489d50e0a 0x8940fd86b30539 0x1984589825b0406) (w 0x4c425f429d8382 0x2042595c6b50a4a 0x1cd63ce86470e6a 0x582060c0c10541)) (q (w 0x19a436c42a180fe 0x1c7c38e8006965b 0x1c7e3ca83728e3b 0x1bc258ac5dd1629) (w 0xae2597c6b50a4a 0x1abc3744b31865e 0x186419587229667 0x2cd636a86d904ae)))) (q (q (q (w 0x11ea59bc28f056d 0xe7c2ba4b398982 0x1a941988b0c9677 0x2cfe1ac86f0967b) (w 0x572561cac31601 0x19a43604b41825e 0x1de44168b43854e 0x209c3a3472d8e5a)) (q (w 0x1de6073817c8e8f 0x20b647c84fd1215 0x2d1606a812f0189 0x1bc25a3c46b053e) (w 0x19a41534b4986a6 0x20d43bf8b429697 0x2d3603380a49687 0x24225a7c0710155))) (q (q (w 0xcbc5804b5185b2 0x2d5658782a496a7 0x1afa5abc5e10d79 0x2d325acc5e90612) (w 0xb8c18f4b4d80fe 0x2d760ad823516b7 0x21d235bc6b71691 0xa145a74b498616)) (q (w 0xc8410b8322969f 0xc8e51d82a68643 0x162e344858b0d41 0x242a51dc6890d41) (w 0xe2c2404b5f85b2 0x2d8e233847c96c3 0x278c5b2c69b1571 0x162e2c58b5f0dfa))))))) (q (q (q (q (q (q (w 0x2d9e28583370db1 0x2da633083fb0cb5 0x20fa5b5c60b0da9 0x156c2ca4b6d903e) (w 0x1f925b7c6890b56 0x14542494b71958e 0x11b4287849296e7 0x2dde237849896eb)) (q (w 0x1a645bcc4670931 0x2df6086897696f7 0x18c25bfc469027d 0x8f40b04b81884e) (w 0x185430b8a789707 0x2e1e28589e0970b 0x155a5c4c6650b05 0x2e362718b8b8892))) (q (q (w 0x20e23f2c81f0fc9 0x2db43f747378e6e 0x247c3e088928fdf 0x203c3f847c19226) (w 0x155240fc5870fe3 0x14542aa48398a32 0x178435f4b6d888a 0x275428588ac971f)) (q (w 0x203c3f34b91931e 0x2e4e26084808fcf 0x20725cac02b0901 0x2b1e360881d958e) (w 0x1b425cbc4df0d99 0x1440fd4b9989be 0x1b2a130c2610586 0x1242ca42c38be6)))) (q (q (q (w 0x2e76070847c9737 0x16525cfc6790dd1 0x1a542cc4ba18d1e 0x2e962338b9c9747) (w 0x2225d3c3fb0aad 0xc6c0034ba98812 0x2eae34785908637 0x22a25d6c50f0929)) (q (w 0x2aa5d7c93b01e2 0xcdc5084bb1811a 0xd461ab83509423 0x1b6a1abc59b07a5) (w 0x182c1b78bb394b6 0x2ed62ac858486df 0x28225dbc3b507a1 0x2408a4bb98a2e))) (q (q (w 0x1cac2464bbb8016 0x19d423d472b9086 0x2ef630586409087 0x161a3cec79f0f39) (w 0x2442174bbf8ab2 0x2f0e58a86e89783 0x2f1622a85b307a1 0x136023804d0145)) (q (w 0x8925e3c4df08f5 0x1d5a5e4c317061e 0x2b5c4ef47578f3e 0x2f2e35286d695af) (w 0x2d9a5e6c3b51789 0x189458a4bcf8d4a 0x1baa5e8c6ef0dd6 0xcdc54d4bd3864a))))) (q (q (q (q (w 0x28dc5e84a9b979e 0x28de347861f0d6e 0x2f4645680f1127d 0x2c5411283530dd5) (w 0x1bb433886ee97ab 0x228c07889348ddb 0x2f5e28589de8ddf 0x21a4f9c42d13e5)) (q (w 0x7041304087805e 0x18ce2ec863284c3 0xefa316c5d90c59 0x176431743bf870a) (w 0x15761c4855c8c5f 0x7f20fdc1c103f5 0x176431841fd8382 0x180e2eb86028c63))) (q (q (w 0x77a302c5d70c09 0x6fc0ee41df837e 0x7860df81e083bb 0x2e02060c2e70181) (w 0x173c2f84b818bb2 0x17be2e785ee8be3 0x7aa0f4c1b903d1 0xdfc23241eb8372)) (q (w 0xea61be83a888cb 0xe3230dc5d10c35 0x174430e438d86f6 0x18662e886188c3b) (w 0x126a0e6c1b70399 0x6945a6449b821e 0x2cc60788b30969b 0x17ea55ec3831579)))) (q (q (q (w 0x17445c245fb8432 0x1c9e3938006970b 0x2da003c725000d 0x1d9c10840b78e7e) (w 0x8463b482108e4b 0xb7212cc77104b1 0x1ebc1ec42dd8f1e 0x1d9e3d883d88e7f)) (q (w 0xf623b4c7b507b1 0x1ee41ec47718f6e 0x1e3e3dd846487b3 0x19ba232c7bd08c9) (w 0x20ec3a9466f902a 0xb7641d82dc8ea7 0x1cf2337c82f0cdd 0x203c12c473d901e))) (q (q (w 0x1d563ee875484b3 0x1d4205bc7dd016d 0x209c3d347518f3e 0x1e9e41387fe8f3f) (w 0x1cfa392c8270e49 0x20a43a1473f904e 0x1d6e414875a8e87 0x1d9a108c8290421)) (q (w 0x205c3ae47679052 0x1d8e40b87628ebb 0x1eaa3d1c8170f45 0x205c3e547ab902e) (w 0x1e3e40b878e8f5f 0x1a3d8c8050fed 0x20143b44007900a 0x1cee3ea873a8ed3)))))) (q (q (q (q (q (w 0x1e923a5c7d50e95 0x1f543d647a58faa 0x1ed63ea87ce8f5b 0x1dc2393c7d50e4d) (w 0x25bc00d47718faa 0xf861f0801a8f6f 0x6a1c3c3870035 0x230c00d43838706)) (q (w 0xde61bc801a8f73 0x6a1c2c3850035 0xf7400d43898712 0xf9e1f3801a87bb) (w 0x6a3ddc8f70035 0x251400d47bd92ca 0x1f3e4bd801a8f97 0x6a3eac97f0035))) (q (q (w 0x257400d47dd92e6 0x1ffe496801a8fef 0x6a402c9690035 0x244c00d480f92c2) (w 0x205e42c801a902b 0xfa200dc8790035 0x231c1f440198032 0x3e00783e8904f)) (q (w 0x209a00ac01507d1 0x23743db43e991ba 0x15760e2855c8f6f 0x1ee2060c1c30181) (w 0x23141bc47b9836a 0xe260e2838886f3 0x1ef23ddc8b30f75 0x22fc3e547bd91a6)))) (q (q (q (w 0x1f3e47487ce8f97 0x1f723eac8ed0fa9 0x232c3fb47dd91c2 0x1ffe45d87fe8fef) (w 0x203a402c8d71009 0x22dc40a480f919e 0x205e4268816902b 0xe1a00dc86d0035)) (q (w 0x188c413c015001e 0x15da414c46b13f2 0x130433f86c30bbe 0xdca417c48108fa) (w 0x298c1b4483b954e 0x209a426c32f140a 0x175c2fb88290a36 0x11ec500846b08d2))) (q (q (w 0xcdc554482789be 0x21660318bcc9053 0x12042358397070d 0x222243cc4df08f6) (w 0x2bc2461c2fd05fe 0xf4a149c2930522 0x231e22a85bf072a 0x3c00a801912ed)) (q (w 0xe641e948f79382 0xe0a489c5bf08aa 0xad2496c10301f2 0x231a4a2c32f01e2) (w 0x1a5c2ca495d80ee 0x1e3415a496183e2 0xd0c5c3884512cb 0x524b4c0f1051e))))) (q (q (q (q (w 0x1b324b7c5110a36 0x25ee30189738486 0x12044bfc4010cf6 0x27e626f8a0108f6) (w 0xa9a5ecc3431409 0x2a06147869d1502 0xdb25edc38b08f9 0xbf441d4aa5954a)) (q (w 0x2a96552869c97bb 0x37c3dd4bdf866e 0x171c1e84be181a2 0x99c1ae4be388aa) (w 0x2f963578aed0dd6 0x2f9e490860b1235 0x2fa619b832f1281 0x24ec5f5c28f1289))) (q (q (w 0x2aa613a8aa897db 0x24625f7caa713b1 0x273a5f8c9210b46 0x24ea5f9c9ad0b46) (w 0x27325fac9330b46 0x26ca5fbc9ab0b46 0x21c25fcc59f0b46 0x1b225fdc2ff060a)) (q (w 0x11142a7497b92f6 0x11ac1c14bfd8a36 0x25ea5ffc4811452 0x281c35784790802) (w 0xbf44264c0189be 0xa3c1918a04909b 0x3e43dd4323865e 0xbf44ec40f98206)))) (q (q (q (w 0x2a7654e82a49807 0x180a602c6090dad 0x1abc3754c07847e 0x13de27b8ab09813) (w 0x302e219843707b1 0x312606c67b0931 0xa6c607c46f0216 0xad2069c0d3025e)) (q (w 0x1a446044c11852e 0x30562ef8a549827 0x1b3260bc52111ed 0x14ac2494c198d66) (w 0xd0c28186da9837 0x307e1d783ca983b 0x126427980e713f9 0x10143664c218926))) (q (q (w 0x30961d589e89847 0x23da613c4e914a1 0x1f2a614c5290a46 0x30ae00780150032) (w 0x125a616c6690565 0x543ea4c2f81ce 0x2b2618c9c9001e 0x2ec2619c07f00d2)) (q (w 0x182c2c14bb180be 0x110c0564c358ab2 0xcf619e86d8986f 0x6dc0de856911a1) (w 0x6ec61782b69873 0x295a617c4670372 0x17842b34c3b821e 0x175435f89c2987b)))))))) (q (q (q (q (q (q (q (w 0x1a945c74c3f8b9e 0x310e063847a9883 0x1252622c10f152d 0x1aa43604c478a52) (w 0x25da625c2f91893 0x2df2626c10b021e 0x93436b4b7d8226 0x44424c4c4f8492)) (q (w 0x1cfc3fc85f098a3 0x1fe62e7822d07de 0x9241238c2d189d 0x1a541d88492985b) (w 0x17c611685f098a7 0x302262ac6f515d9 0x174c2b44c5786b2 0x316e37a8c1298b3))) (q (q (w 0x256262ec2f31891 0x161a62fc8970a56 0x91c5da40418082 0x1f9c4104c61849a) (w 0x10601f804098c7 0x1982632c3ed0719 0x15642b34c678c3e 0x31ae095816898d3)) (q (w 0x250a045c08b02d5 0x5ae4bc89710e16 0x173c2f8876f0ff9 0x17542e886d48be3) (w 0x1e963d2838c8ffb 0x31b619586ad0db1 0x2252637c3b10b1d 0x173c62c4c718a56)))) (q (q (q (w 0x1aec2b0881298b3 0x31ce59186be8d77 0xe0a638cc711281 0x92c6354c75806a) (w 0x6400a87bc8497 0x187c38d4c6b801e 0x31d263bc6eb0de2 0x13cc24a4c75837e)) (q (w 0x30ae4a88c2a98f3 0x1bc263cc3a118f1 0x1ab436b4c7b8d46 0x11f41ff84f098fb) (w 0x32062fc8a5498ff 0xe12641c6f51461 0x1fec2f74c858032 0x201c30c45ef8ee2))) (q (q (w 0x3c00a87f68ff7 0x1bc2643c9890032 0x44c24c4c898cf2 0xf2a645c6990766) (w 0x23dc2258c8d871e 0x124c24c8521008a 0xecc2338691184a 0x32463ce836c991f)) (q (w 0xdc2649c79706d9 0x136c47b4bb39766 0x1acc3674c9589de 0x31346148494992f) (w 0xad43348a589933 0x2f0a64dc9eb141a 0x1c04141827d068e 0x327633d84789787))))) (q (q (q (q (w 0x1b6264fc4e911ed 0x2dc42b34ca1941a 0x3296220842e9947 0x314a653c38f08f9) (w 0x5b40534c5388ce 0xec41e8416d815a 0x23da655c5b31953 0x2c12656c4410896)) (q (w 0x5463a4ae595ca 0x1b9c33c858e995f 0x132c1828b0c9963 0x2c5e58b836c961b) (w 0x32ce31083ad0b2d 0x30c64e480191861 0x30aa65ac8450db5 0x295265bc5230a52))) (q (q (w 0x9f41124cb98de6 0xecc642427d8506 0x543ee42838756 0xad2642c9bd0032) (w 0x326a65dc79313d6 0x286265ec32f0a06 0xe4c1e94cbf88ce 0x2c941b94393889a)) (q (w 0x1252660c3030bd2 0x14a42494cc38762 0x2c0c1f44cc58756 0x2c0e1c483850386) (w 0x7ea64dc3311935 0x331e2ca858f04c6 0x11721c9c0690725 0xf42664c3d1151a)))) (q (q (q (w 0x176c2ae4ccb883e 0xf4401583c88abb 0x333e133862e999b 0x32e2609cc1315da) (w 0x11bc1c34c239846 0x334e35286d499a3 0x181a66ac2330145 0x13a45034cd78c46)) (q (w 0xcdc5d94cd98bee 0x1bec3504cdb8a06 0x1a1c51c4cdd8d0e 0x337e21086309473) (w 0x1c8e0f287230c35 0xcb4670cc6106e1 0x339602183a899c7 0x339e19681e50565))) (q (q (w 0x160a674c1e7056d 0x161a207c413081e 0x124a1d2c3a503ce 0x16cc2c74ceb8a42) (w 0x162c2c84ced8c3e 0x1a1c369858f0b17 0x33c617f86be99df 0x77a679c59f0d39)) (q (w 0x3cc0f541df872a 0x33de21f855499eb 0x1a9450d4cf98a3a 0x19bc41e4cfb8c16) (w 0xd8410e836299fb 0x10ac025809a86c3 0x33fe21283be86c7 0x1eea680c6931665)))))) (q (q (q (q (q (w 0x1b62681c0f701fa 0x1c243644d0589e6 0x342626f84809a0f 0x25ea685c5f30d91) (w 0x17846394d0d8ade 0x29360808a4c9a1f 0x150a5cdc0471735 0x3ec3dd49f193e2)) (q (w 0x343e17f8d0e9a23 0xbfc2f08ca30d85 0x34562ef85669a27 0x241268bc107092d) (w 0x20f268cc8fd0b46 0x277c57bc6a515ee 0x7f268dc4cb0616 0x7f602a82630b1a))) (q (q (w 0x1eea2c6c6f91665 0x18c1c34d1d8092 0x3f403387ba9a3f 0x182c36d4d2181ee) (w 0x77e1cb81de9a47 0x278e2c789e30b21 0x34962d5855b0ae1 0x1eea693c1df0901)) (q (w 0x278a072c0e501ae 0x34a634485ab0ab6 0x302261ec5591879 0xe5423c4d2b8d0e) (w 0x34be3f786d69a5b 0x15a2698c2350145 0x1552699c5590b3a 0x6ec1594d3588aa)))) (q (q (q (w 0x27ac40c4d378372 0x34ee2ad86849a73 0x226269ec39708f1 0x123269fc8770262) (w 0xde26a0c50b0e5e 0x34f423d8d438176 0x1b5a6a2c4b50976 0x20ac1b58b1b9636)) (q (w 0x19bc4098795107a 0xe041bf828f05fe 0x1caa6a3c3310d4a 0xdf40788bcf0a16) (w 0x1894376472b86fe 0x350e06f8d429a93 0x38c6a5c3970901 0x1a7463185669a9b))) (q (q (w 0xe041bd85a31a9f 0x354e22b85509aa3 0x63469f4d558356 0x17846a84d57830e) (w 0xcc44098ae09ab3 0x60437f897d0d4a 0xe041bf85510a9e 0x256a6adc2ff051e)) (q (w 0xeb42c74d5d893e 0x358634786291abf 0x1b9a6b1c2d111e9 0x282a6b2c68f0c3e) (w 0x2ba40074a0b88ce 0x25b41bc813b072e 0x2ba4653801895d3 0x119c4b68a0b184a))))) (q (q (q (q (w 0x204c5844ae99a86 0xe041bf828f05fe 0x107c1e386069613 0x1254214812712e2) (w 0x2f400c81531ab2 0xde4278828312c6 0x2e7450c83ff072a 0x1a9438a8b091222)) (q (w 0x1a6c4b688c50d72 0x2ba44be8d4308ce 0x17c20a9c4c11286 0x338c2b38c350456) (w 0x2834636836d06e2 0x20643ce87e30fd6 0x167c34e88251036 0xe041bd88c106fa))) (q (q (w 0x259a1eac33107aa 0x125427983d50d2a 0xde414180bd0932 0xe541cb819112c6) (w 0x13b4274847d10ee 0x25b4462815312f2 0x2ba44be8d4308ce 0x350c23d894312be)) (q (w 0x257c24f895b08ce 0x4ea0a9cd451256 0x15421eac1a9033e 0x31ba1ffc515087e) (w 0xdf46a045f18d2a 0x11ea574c0f106fe 0x338e1ea80bb0186 0x3506093807705b5)))) (q (q (q (w 0xe5c1bc8bff017a 0x1a6c6a18481118a 0x338e6a2815319c6 0x359e311851b0dd9) (w 0x4ec09e801905ca 0x6400783789ad3 0x25b41fc84451ad7 0x13742708d689adb)) (q (w 0x35a64b686ff156e 0x1a945848d631221 0x25f426084df12f2 0x54c6718d6d1ad2) (w 0x2c2649589431a8a 0x15dc0eb81db05b5 0x85c23e86050cfe 0x35141bc813f073e))) (q (q (w 0x35a61ca847c9a8b 0x35644b18d450186 0x137c26e84e112f2 0x25c40a98ce30d36) (w 0x1a720a9cd431612 0x1a943378b099036 0x350e3f18b0899c7 0x54c6a2c2d511e9)) (q (w 0x35b611f81dc82a7 0x71c417c395105d 0x292e34a8a4a9adf 0x35c63888d5912e1) (w 0x35ce311852d0dd9 0x15e26bac4ed0d9d 0x13b46a54d77872a 0x1a8c4094d4b81be))))))) (q (q (q (q (q (q (w 0x15526bcc38106fe 0xeac24c4d7b888e 0x35fe0cd8ad09afb 0x33726c0c2d911e9) (w 0x1ddc1534d838b8a 0x361e2768a829b0b 0x28ea695c6f31a55 0x36044ba4d898b6e)) (q (w 0x11ea0a9c1531b17 0xa140564c7f98fe 0x363e65d836c9b1b 0x1a826c8c6a514b1) (w 0x28126c9c6870dfa 0x256c19780f10f8a 0xdf428f85171132 0x36426cac4f306fe))) (q (q (w 0x36544be86a519fa 0xa3c1c0837f09e6 0x2f4e3518bd29b2f 0x28ea6ccc5c10d41) (w 0x13042a84a3b8b56 0x119c2494d9b8862 0x124c02984969b3b 0x368620086029b3f)) (q (w 0x43c1dcc3b90929 0xcbc0c58370821f 0x1a2c2338d9e9b47 0x1d563aa878a9b4b) (w 0x119c3458105152d 0x369e20f80148f17 0x125420f846d0029 0x1a2c1e88a8d0932)))) (q (q (q (w 0x1a826d4c04700a2 0x36b63458dab8e1e 0x28f26d7c0510931 0x6642a94a3d876a) (w 0xab615685729b63 0x342433a856f0d41 0x3f40be4db39402 0x1baa6dac01107aa)) (q (w 0x15c26dbc6e7199e 0x13f46c84db9872a 0x36f614782a69b77 0xa9a6dfc0c7054d) (w 0xe545b14dc185fa 0x371629480149b87 0x4fa6e3c467184d 0x2a1a25ec6b3097a))) (q (q (w 0x372e2338dc981ba 0x125425c8dc50275 0x371600883b31b8e 0x37121bbc377024d) (w 0x371623381051b92 0x258a6e6c44107a5 0x24442cf80e11ad2 0x19bc551828f0d3a)) (q (w 0x1a946c8883d107e 0x259c279869112fa 0x292c24a849912f2 0xdfc4b683b31b8a) (w 0x250c23381050702 0x19ec3664dc59a8a 0x25d46e281529b9f 0x11ea6e2c92b1b02))))) (q (q (q (q (w 0x35726e8c4bb096a 0x37166c089751b8a 0x4fc18e84bb1451 0x1b3436482e30486) (w 0x374e1b284df097a 0x259a6eac3b5079d 0x168c2d08963147a 0x244417e8a810b36)) (q (w 0x18c09380c701c2 0x2ba444c819f01fa 0x1c244be89710662 0x54c0088dd30dee) (w 0x21dc4958d8112ea 0x154a51ecdc512be 0x4fc09c84b90346 0x250c38686cd05c6))) (q (q (w 0x37144af84df147a 0x4e60a98011097a 0xed42ad81f31741 0x154c2008da6897b) (w 0x49a51ec6c90aae 0x2ba444c80fd00c6 0x1bdc4a1897d0662 0x342433d8a3d0e1a)) (q (w 0x6a406e8dd108f6 0x139c495815312da 0x4e66e2895f0272 0x28f625c85190275) (w 0x1d560b387550569 0x2ba60088dcb1479 0x2e8638681af0aa5 0x256c0828ae914ad)))) (q (q (q (w 0x37144af81530272 0x295e0828aaa8273 0x154c2a884550e25 0x1b4c3958899033e) (w 0x12d425c897906ca 0xcbc1828d3e9557 0x355c13a837106e6 0x1bfc22b897110ae)) (q (w 0x12d425c85530aa2 0x2764531894495d3 0x67c0d4889910ee 0x258c0638d689a7f) (w 0x25c45478d59054e 0x154c57486ff0f2a 0x244414782ff1a7e 0x25e4555897d1452))) (q (q (w 0x12d425c84bb12ea 0x30ea25dca5712b6 0x36c4884a578a32 0x49c24a8d97147a) (w 0x18c00881050766 0x25bc2cd8a8c81b7 0x1cac40c897d0d3a 0x3f424688990f7e)) (q (w 0x25b41be80e700a6 0x1cae279806306fe 0x244439580e1024d 0x52395c0631b2e) (w 0x36d40278095151a 0x2fec54082e50b36 0x374488813b027e 0x18c4b680c701c2)))))) (q (q (q (q (q (w 0xf5406d895b0e56 0x166c106472b8022 0xdac34e81c704da 0x2a3c3c98819054a) (w 0x281416d878513d6 0xd94151828f05fe 0x349c1574a3d865e 0x28f448882d109c2)) (q (w 0x50410b82e705c6 0x14407e88990276 0x36c4ad872b024e 0x25d44bc83d500c6) (w 0x257c09c84bb0022 0x24ac0a98d811b8a 0x4e6224855081b7 0x36e06d8d451285))) (q (q (w 0x38409dc3950901 0x54e2338d2c8283 0x256c173c4671451 0x12ee40c869c87ab) (w 0x171c47a472b8fd6 0x2aae235847a947b 0x35aa574c4671495 0x197a6a2c96d002a)) (q (w 0x1dc5f14d5784ba 0xee608283b89ad7 0x18126cbc06d1225 0x11ac6b44da7848a) (w 0x37162ad85749b6b 0xdaa6e9c51d0aa1 0x1ad425f4dd78662 0x10843764dd98a22)))) (q (q (q (w 0x35bc1524ddb883e 0x209440d878113de 0xa3c540869d018e 0x258c27088770616) (w 0x35be26f89791ab2 0x259c1ca83ad0791 0x258c6b7859b0b42 0x351426f89791ab2)) (q (w 0x23d26b7c4dd09a2 0x259c2cf896312ba 0x1dc47a495d875a 0x13446a2895d07a2) (w 0x338a4aec59b09ba 0x250a671c38106fe 0x2adc0d7889917de 0x25f437f851b0aaa))) (q (q (w 0x35bc4b8895d19c6 0x25e46a288770616 0x137c26884e109ba 0x10fc6a2495d851e) (w 0x25764ae83f909a2 0x23d41d5807707a1 0x34fc5f7895b0b36 0x21dc4a1889905fa)) (q (w 0xa3c0d481af033e 0x257421f85511222 0x1f145ec4d6f9222 0x25f44ad87c581e2) (w 0x147428d85151132 0xdfc1be8d6f09e6 0xdf43e24d6f9222 0xdd44a147c586fe))))) (q (q (q (q (w 0x13c540817705fa 0x3f41e983cb0b36 0x155c43b837900c6 0x31c06f80dd01a2) (w 0x351412a8449071e 0x257406d819f0a26 0x24ac6b18d6f1222 0x1c0c0d78b8a86eb)) (q (w 0x365428889431a8a 0xdd444c87c512fa 0x358c6b7891112ba 0x27821bac4f31256) (w 0xe041bf86a519fa 0x1f146e389788f8b 0x143c44c897d1a8a 0xdd44ad85190a2e))) (q (q (w 0x35bc488828f09e6 0x1b221bac92b1ac6 0xfdc1fd84790cf6 0x35142348ab28f8b) (w 0xc2c06e88769b2b 0x204c0638777054e 0x11a425f86a308f6 0x250a6eec38106fe)) (q (w 0x113c6ad854f1ae2 0x2a026adcd5912e2 0xc2c224806306ae 0x37c06e838710ee) (w 0x2944240846b018e 0x35146ad89630736 0x35bc1ba88c51bba 0x358c488828f12ba)))) (q (q (q (w 0x34fa1abc0db1256 0x154443b894305fa 0x95422480dd1742 0x256a69fc95d051e) (w 0x25e46ca8d3f1b8e 0x36c6b7837506ae 0x24ac6b1891112ba 0x1a541d8859686af)) (q (w 0x257603183be86eb 0x294269fc19f0a6d 0x2c626adc4dd08ce 0x6642a84b198606) (w 0x35be19882b49ac7 0xd5c6c54d71851e 0x362e2368d9e86af 0xa926cac3f90f89))) (q (q (w 0x1e3465a4ddd85fe 0x377e2378a4a996b 0x1a2c6638da90b29 0xad26d4c5b70762) (w 0x11043304de181ce 0x37961ca83c89bc7 0x379e1d584410b7e 0xdb26f4c3ad07a1)) (q (w 0xd0c5094deb8322 0x259c34a8a4b1842 0x283451e8971186a 0x209440c878d0fd6) (w 0x11f434e8963072e 0x36044ba837d1ad2 0x166c4ad84671256 0x37b620f83ca9843))))))))) (q (q (q (q (q (q (q (q (w 0x37be082849500c6 0x37c068847707c2 0x18c1f04df18756 0x107c33b83d1018a) (w 0x37ce1d584950932 0x37d608280fb06f1 0x11f461083971be6 0x119c4f4897d1be2)) (q (w 0x351424f895b0756 0x36c46284d709d2 0x36044ba835712be 0x250c5fd83729843) (w 0xb54168818104da 0x1dc26c8127041a 0x37cc0f188f51a8a 0x15ac51e8bbf038e))) (q (q (w 0x20643ce87e30fd6 0x167c34e88251036 0x25c46fa8a4b12ce 0x329c4b183971ab2) (w 0x23141be8d6908fa 0x25e406d838106f6 0x127c4ad84671842 0x36044ba835712be)) (q (w 0x2a042cd83ce947b 0x21dc18580630766 0x37423b891106f2 0x31c07080df01a2) (w 0x256c61089791256 0x25d41ab895f093e 0x7243914c219b02 0x15ac3548bbf0b06)))) (q (q (q (w 0x20643f1866f0fd6 0x167c34e8ce31036 0x23041bf83d706fa 0x35641c0837b12d6) (w 0x24ac1478d8112ea 0xf5e6108a3c86fb 0x3092391c0df15a5 0x127c1ea48c188ce)) (q (w 0x36044ba835712be 0xf5c23d43d587ae 0x2a5c1bc496b88ce 0x25ac06f80d11bea) (w 0xdf44b1496b88ce 0x1a5423c8967072a 0x24441eb846712d6 0x257c6ae897907aa))) (q (q (w 0xdf66c0897506ae 0x25d41ab849f12bd 0x167c2b343d59b02 0x25f24b5c38106f6) (w 0x1484176819315c6 0xb5425f86cd1286 0x215c2cb846d03c6 0x116432686551a8a)) (q (w 0x1dc1d88cab0882 0x168c34a89710bee 0x1a8c47a89670b36 0x1f8c337896b0ace) (w 0x36c1c0837b06fe 0xdf41eb835712be 0x24ac14783d512b6 0x215e2ef8d8112ea))))) (q (q (q (q (w 0x78c52580e7056d 0x35142cb846d1287 0xec465584410c9a 0x168c4b885f700ee) (w 0xdec2b388f50b36 0x24ac147837d0702 0x1e142ef8d8112ea 0xf544ad869510ae)) (q (w 0x165c33f894286f7 0xa3c2cd83b10b1e 0xf544ad86951256 0x1e146c089750d3a) (w 0x293c44c49439036 0x25f46a28c1d08da 0x250c304861f0c42 0xd5c4af80db0bee))) (q (q (w 0x20f41ea895b07ae 0xdec3f08d7910ae 0x36e495837d051e 0xdee6c08d5112e9) (w 0x25c406d8cf312cd 0x177c42b881b06f6 0x281a06dcd8112ea 0xdee1be83d70dea)) (q (w 0x35e417e819115c1 0x257c6e586cf10ee 0x256c1be83d706ae 0xcc4495828f07aa) (w 0x24ac06d837b12fa 0x31c0c88b1090af 0x119c6e5847b10ee 0x257c198885705da)))) (q (q (q (w 0x256c1be83d706ae 0x25f4495828f07aa 0x36121abc0db06f6 0x11ec36480c71af2) (w 0x5ac36882ed08ce 0x1ae41eb863506ae 0xa3c1ea895b06fa 0x2a0a0b5c0db1256)) (q (w 0x256c1768a81018e 0x36044ba83d707aa 0x35e41eb86cf1256 0x36044ba869d1032) (w 0x168c495837d051e 0x25d406d816b12e2 0xb9c48840db9b02 0x256c1eb896301b6))) (q (q (w 0xf5c0a940db87aa 0x36e06d83d512b6 0x23d20b5c46d092d 0x2b521abc0db0596) (w 0x15c21bdc699020e 0x19fc1bec5751ada 0xf5e22a83d287ab 0x95242bc0d11b69)) (q (w 0x226606f887789ba 0x1abc2f986f50d91 0x250e03b83d29257 0x11e24adc4671771) (w 0x1bdc503496389be 0x2b524b8c4df12d7 0x145c37349798d32 0x28f611e81dc92fb)))))) (q (q (q (q (q (w 0xdb2527c693167d 0x1a41e54a9785fe 0xf6c2228cd680d3 0xef46684ad38dfe) (w 0xef634a8495092e 0xadc19380b115e1 0x2572570c2b319ce 0x25761e483d3084e)) (q (w 0x2bc630f868f0b2d 0x8ec59fc03503b9 0x19e4610c5730ae2 0x1c142f98a730d92) (w 0x161c12981e899a3 0x110c5e04cd78b06 0x64c0c588489783 0x8941898c9699c7))) (q (q (w 0x4fe172813e992f 0xb9621f84490029 0x892680c3511a01 0x1b241218d4585be) (w 0x3c6424d518d9a 0xa4c1534c85937a 0x1a442368cea8527 0x356607e8a8499d7)) (q (w 0x2b2209fc13f02f1 0x1b02564c6a50616 0x41c24a4d5d8612 0x294626e8a509adb) (w 0x35e63b5875d0399 0x18ba6c0c22f0d85 0xa926c2c269085a 0x27bc54783091b02)))) (q (q (q (w 0x6dc0dd8ddc9b03 0x22d417f8b0f1b6b 0x37763458ad4961f 0x22c26f8c181024d) (w 0x4444464df385b2 0x37de03187b89beb 0xdb26fcc60b0b09 0x115432e4dfb8306)) (q (w 0x37fe35288ea9bfb 0x2aa58fc4c1163d 0x2352700c45b035a 0x6e41d083b1177e) (w 0x381669c869c9c07 0x1ee2556c51f1559 0x381e00780150032 0x382630f868f1665))) (q (q (w 0x382e0dd81b915bd 0x31ba706c46f0f71 0x1da42324c6f8ab6 0x384616888b09c1f) (w 0x236429185291c0d 0x6f40dc8df89c27 0x385621480149bf3 0x318e34e8c631871)) (q (w 0xe3270bc30b10d5 0x42b585690bd6 0x22c2000c1bd036e 0xbfc45e8e1985aa) (w 0x6ec1528e11116a 0x2a3c70888b5036e 0x38446da88b49c37 0x38761ca847e9b6b))))) (q (q (q (q (w 0x38742ad84eb15e5 0x168c46a88d1072a 0x166c46c88df0b42 0x378e3118de29c3b) (w 0x387e0f983b50b29 0xe5446f85a311a1 0x13c1e78be31c43 0x49c05d80df0f72)) (q (w 0x147c03b817b02fa 0x127c2cd88cd033e 0x37cc47182db0d3a 0x22d445e87c311d6) (w 0x34dc192881b1c22 0xadc078888d01ce 0x6e470d87851172 0x22c25f1ce190376))) (q (q (w 0x2f8e5f18d378596 0x15c2711c49f1199 0x187c6774e2587f6 0x102412286029c4f) (w 0x38ae27386cc9c53 0x23ac24f8aad1199 0x238c5f188e70f86 0x223470888b51be6)) (q (w 0x6ec0dc82b701e2 0x14742898e06955b 0x137c2ab85530f8a 0x18945e447c591b2) (w 0x6743e28e229c5b 0x2f8c4738aad117a 0x3c44468df311c6 0x1f160dd81b9056e)))) (q (q (q (w 0x2f8c473870d1c45 0x49a556cdf311c6 0x1bdc7114e2f80ee 0x2ab445e87c311d6) (w 0x2f8c47381b90f8a 0x384445a8df311c6 0x1c247108d088f8b 0x239c34e849f119a)) (q (w 0x2ab66f988e317c6 0x373e26f8dcf178d 0x31c1768aad1c46 0x2a3c40c8a6f054a) (w 0x6ec3e2878513d6 0x238c5f188e7036e 0x1f1670888b51be6 0xdb2556c41f0aad))) (q (q (w 0x3443dc4be3866e 0x34dc45c4e2181be 0x167c46a47c58f8a 0x16c466e4d3791a2) (w 0x388e2d88e2699bb 0x2232587ce11161d 0x381a617cc2f0a56 0x1b41e74e0791b2)) (q (w 0x3ec6ef4e278732 0x2a342368e149bbf 0x4145cd8a4b092a 0x163c7138ddf0f72) (w 0x236434a855b0762 0x37e270ac7c51192 0x33ac40c88eb0fd6 0x2a3420f80150d3a))))))) (q (q (q (q (q (q (w 0xecc031849507a2 0x1f1446488d9020a 0x238c70a88d50b42 0x1cac6fc4e319be6) (w 0x37e66f988e30b42 0x38ce6f9872b11c5 0xe847138e0d0931 0x6f40dc8e330b0e)) (q (w 0x38c46f988e30b42 0x23546fc88eb0d22 0x38363e288c91c2a 0x389c3c483a1103d) (w 0x3ec45c87b9056e 0x38c470680e7020e 0x6e470a88d50b42 0x1f1446481bd0376))) (q (q (w 0x22c23c4cdf311c6 0x381c546881f80ee 0x18246758aed0a4e 0x168c0dc8bb51c06) (w 0x37cc471878911a2 0x23246fc88eb0d22 0xbb460a4e038f8a 0x1e043f182a51872)) (q (w 0x23ac70187f30fda 0x22d40db81bb1bf2 0x1e2446885a31c22 0x22e260acdf311c6) (w 0x6e40738107056e 0x30e63e288c90376 0x1254236841f1c0d 0xf445468c391496)))) (q (q (q (w 0x23241d8878d103e 0x1b46fb481f8f8a 0x1fa42b5838b079e 0x23541d88ddf103e) (w 0x1e2446885a3182a 0x1f1446481bd036e 0x1e2646f8df311c6 0xbf43f4cdcb10d5)) (q (w 0x23240db81bb054a 0x207e70888b50f8a 0x372443582fd1bd5 0x232470888b508ce) (w 0x116c41c4c158f8a 0x6340c1884b111a 0x22d417e836d0302 0x212e3e288c91c22))) (q (q (w 0x1e5460a88cd0fd2 0x1f14464881f151e 0x30563c48e19117a 0x381c2fb84e90d91) (w 0x232435785270a42 0x64438f4df78f8a 0x198c4358a8f04da 0xbb41fc84ef054a)) (q (w 0x6dc0dd86cb0d92 0x13be2fb8e11116a 0x96c3688235050d 0xa745b483f908a6) (w 0xb14165805503fa 0x19e433d867d0932 0x1a6446685f709de 0x223445c85191c26))))) (q (q (q (q (w 0x37dc47583370662 0x1e243e288c911b2 0x386445e8c15064a 0xcc44bc88b883fb) (w 0xc940fe8c5b11d6 0x232470c88bd182a 0x285a0fec7890f8a 0x1f14464825b88ce)) (q (w 0x6ec54782a9018e 0x1e140db8e11116a 0x41407d8c390f72 0x1f1446481fd053b) (w 0x37cc63188e283fb 0x17dc227866289df 0x1f1457488c88cc7 0x19f238fcc390cfb))) (q (q (w 0xa763e288c9053a 0x101429085271c0d 0x18243668a550dce 0x1fac152858505da) (w 0x6e441288190f02 0x22d40de81b70376 0x1a440fe859b1c22 0x1a7435787c51192)) (q (w 0x37cc47181fd0b36 0xa7446a8df911d6 0x171c458429d91be 0x7f6473829d03fa) (w 0xdcc304826d0cb5 0x15042cd85df0daa 0x2c1434e86bf0a76 0x384445a82ff0d4a)))) (q (q (q (w 0x206c3ca8777141a 0x36d43c08837151e 0xa760fe8df311c6 0x3745748d691a6d) (w 0x232434e8c3908ce 0x14ee6f988e30f8a 0x166c304826d16d1 0x62c2c3858906e6)) (q (w 0x23542908e070742 0x2b546128499111a 0x30e450584670e3e 0x6e414e88eb0d22) (w 0xbfc3e288c9037a 0x1fac4f58e11116a 0x36d454787950eee 0x2f4c360429d83fa))) (q (q (w 0x153c0c084c1161e 0x232434885171a6a 0x384445a82ff0f8a 0x7f46da8781106e) (w 0x19f614e88cd08aa 0x23ac58284c102a5 0x1a742cf88d10cfa 0x22d417f87c51192)) (q (w 0x20dc547881b1c22 0x37cc4718db50f02 0x37d4574478983fa 0x1f4c267884b066e) (w 0x22e41fa84ab0f1e 0x382c58286bf1026 0x6f400281bb0d4a 0x22d417f87c51192)))))) (q (q (q (q (q (w 0x1e543bb89eb1c22 0x36d43c08837151e 0x235414e88cd03fa 0x19f447540058f12) (w 0x14ec4354005800a 0x386c56287851036 0x384445a81b70376 0xa9429d8e16853b)) (q (w 0x1fcc3f587811032 0x30e424c83a10b12 0x6f40db81bb0372 0x384445a87c51192) (w 0x166c5e18b688a77 0x14ec70385870c12 0x282424c85210742 0x6d40dc8691184a))) (q (q (w 0x1445e81bd11b2 0x1fb43e288c908ce 0x1e1438f88d51872 0xa746ff81fd1c36) (w 0x134470341b583fa 0x113c70341bd89ba 0x2db42a985570a1e 0x2db40de87c51192)) (q (w 0x6d446687c51192 0x22f40da88cd035e 0x168434e4005800a 0x206c38f88d5036b) (w 0x1446f8e1b0f0a 0x166f988e303fa 0x1e820dec5170925 0x420b83a90f3e)))) (q (q (q (w 0x6e42cf8bb5177e 0x37cc47187c50006 0x23442f084ee8003 0x7f60838d7c8007) (w 0x2ba4468800111a9 0x1f1446484671ad2 0xbf43f488e68003 0x6ec3bb82a51b6a)) (q (w 0x22d43e288c9036e 0xa7616a88bd1c22 0x27ac56f82cb1171 0x22f40dd81b9053a) (w 0x207c45e429d85aa 0xa7447580050df2 0x27ac5a98c2e882f 0x1be445e84170eee))) (q (q (w 0x23ac34880050372 0x22d43e288c9053a 0x105e16588b91c22 0x126400083b31c41) (w 0x1fac3f382b701ce 0x6e43bb877d13d6 0xa7447586910376 0x232423382cb1172)) (q (w 0x620b88e70f8a 0x119c6b48e1d0005 0xaa406387c51192 0x6dc152830b10d6) (w 0x237c70888b50376 0x46da88bd0e02 0x105c4738df311c6 0x22c414e88eb000a))))) (q (q (q (q (w 0xe0b983628003 0x3822002c4091b4d 0x1bfc5fe41b78dea 0x6ee2cf8bbe8373) (w 0x30d214ec68913c5 0x60c42643638b3a 0x13be31e87f8882f 0x2b4a29dc6af1845)) (q (w 0x1bfc413458787ca 0x19f637b8c008b13 0x2c32380c0e117fd 0x1a44609471f8322) (w 0x1e3e0c58cda8f13 0x31da3cfc2731981 0xf8c29a47b98d1e 0x19cc2cb45318a62))) (q (q (w 0x1bcc29d45358b26 0x164e2de8cd08a77 0x32ba2cbc0b916ed 0x38a40b047c58032) (w 0x1e8c1c647d38da2 0x72c154438d8f66 0x1fa63498c568f47 0x9341248b210b09)) (q (w 0x1fe64d28c6a8fe7 0x1b4240fc6930d09 0x1f5218cc5f90632 0xada413c10501f6) (w 0x2642425c0eb052e 0x22ba426c50309fe 0x2136426889d09fa 0x1784435cafd171d)))) (q (q (q (w 0x3f407b880e911b 0x21240c788689163 0x6140c48846916b 0xa3c3c14189916a) (w 0x211e55685528f07 0x191245ac6f315d9 0xdaa45cc24704a6 0x22f6198828f1976)) (q (w 0x57413282411a89 0x9960bd8a6b02b6 0xad4159803f01e9 0x114024849481eb) (w 0x2336512869c9193 0x179453c48d193c2 0x42b5856907e6 0x1a541d88b7491ab))) (q (q (w 0xd0c07882b891b3 0x1a61cb806891bf 0x1aae35585050da9 0x29e2471cbe90e5d) (w 0x239e00085050a12 0x11fa475c6f70fd1 0x459a49798cfe 0x2ab60008b8493c7)) (q (w 0x1a38ec0010e39 0x418d40078002 0x1c8600087208637 0x1db2393c0010e4d) (w 0x43b7476d8002 0x1dae000876a8edf 0x842392c0010e49 0x453c42118002)))))))) (q (q (q (q (q (q (q (w 0x2b4e0008ae094f3 0x35e2149c0010525 0x3543dd40018002 0x2b866e5888095bf) (w 0xdbe1b785bb1369 0xdbe1b785c71395 0x2c4257ec397079d 0xcdc2818b2d0316)) (q (w 0x6cc2608c96961b 0x10e40e281270a86 0x9ec2f988650ae6 0x8344e583d9050a) (w 0xdbc4d4860b0c2a 0x89c11481c903d6 0x1c9c18d876b0eca 0x3b40f182530e42))) (q (q (w 0x326c3e180e70162 0x27044e880771526 0x174429c816306ca 0x1ab427b89df0db6) (w 0x71c06385030db2 0x1f6c3c989eb0042 0xcdc586836d0f36 0x7aa1b7c3570316)) (q (w 0x15f4587c7270eca 0x1f0c05880ed04a6 0x2c864f585031936 0x2cd61658a8313b9) (w 0x2da6499859f1269 0x24ec2338d691956 0x10c431c82cb13ba 0x14e459a84c10a86)))) (q (q (q (w 0xdbc34e8b2100ee 0x31c28186db06ae 0x1e5c55187930042 0x2c341b6879b0fb6) (w 0xa921b7c18b066e 0x140c596836f0ef6 0xcdc0c58c93066e 0x18e6258853286df)) (q (w 0x2b5423d8499084a 0x23c4083869908ce 0x1a7424f8b2111f2 0x14e40b186d3120e) (w 0x31ba3bdc357018e 0x1dec36d4b218b5a 0x2a8c3c983370a06 0x2a3c15280210f2e))) (q (q (w 0x62c1b7836d0f2a 0x2c3419b8503165a 0x1dee393876c86df 0x128c2d387b10f99) (w 0x128c3d787b2966b 0xb344784437886e 0x59a5bbc2d916eb 0x1d02059c0b10166)) (q (w 0x4ae066812b0e8e 0x335a0b3ccbd16ed 0x1dac30c81c90b4e 0x7322d3c8030ba2) (w 0x16942b347478eb2 0x83c30b87470b4b 0x302c3d983ef0b4e 0x1e842e8841318ca))))) (q (q (q (q (w 0x106c0b445a78fea 0x150c26481450f66 0x1c9c18d87650b4e 0x251424580ef0e42) (w 0x13dc36d85d1165a 0x33436c86ad0cca 0x140c0c580b30e82 0x1f1c2518021066e)) (q (w 0x16940e6441b8d36 0x102107c20f0c2e 0x1dac30c81c9166a 0x1ebc3ad87b1041e) (w 0xfb425187c90f9a 0x104c21b873f07de 0x5a409581450a86 0x1e9c38e80ef007a))) (q (q (w 0x19942e881670836 0x2cc3f580210d36 0x13dc3a989eb0316 0x140c36c86ad0db6) (w 0x1f8c3ed8357066e 0xdb43c987950f36 0xdbc58683370316 0x140c596818b16aa)) (q (w 0x3244422403d866e 0xf60c58337007a 0x2ce11f82330cb9 0x3be0e687270ebd) (w 0x1c843b687490495 0x1d8c0f4412b8e4e 0x1a1c45a41458ed6 0x1a1c34489b882cf)))) (q (q (q (w 0x3c00a880e82d3 0x16320f4c9990032 0xfe41e5420f9c5a 0x329c69e80270497) (w 0x30c5bf436f871e 0x41446481268187 0x1cfc3e884ce87df 0xa9c01080ee8837)) (q (w 0x104431f40ef854a 0x206450686110daa 0xc72208c821101a 0x1eca21bc213043a) (w 0x1862245c4fb09ea 0xd4437844a3849a 0xad453189d88993 0x37c24044cf865e))) (q (q (w 0x115432c458d872e 0x36e22d2c5d70bb2 0x176c2eb85a78b5a 0x1cfe0738ae88dab) (w 0x17642c880550b1d 0x1a944fb47478bb6 0x1d4e551869c8e93 0x1d662ed85d71b71)) (q (w 0x1d6e3528ac70d39 0x240a3afc5e914f1 0x170c3ac476585aa 0x127c4e047a1934a) (w 0x1ebe3ac89a48f4f 0x220a3d8c6a50d79 0x15ca3e3c9c51aea 0x177436447cd838e)))))) (q (q (q (q (q (w 0x2cfc2b847d18bae 0x31c54047f58ae6 0x22d61cf85769007 0x2592563c0d10709) (w 0x16ec144496581ce 0x1d9410f82190b66 0x80e1018590961b 0x2cd62ed85d9161a)) (q (w 0xafc1cb8ac7024d 0x11644cc83d3035a 0xec44c4849f00e6 0x2cd4143828903f6) (w 0x2c342c887470b1e 0x87c46e85d90432 0x1de215fc7650bb6 0x22f445385450a9a))) (q (q (w 0x34417f896908f6 0xb444e28385123e 0xf5c04c8709072e 0x87c46e82850b4a) (w 0x1d944a8826d07ca 0x26603b849f1332 0x343c0688bc71389 0x247c3f189ef070a)) (q (w 0xb4440d838b072e 0x168c22b869d07a6 0xed404c89bd0516 0xd7c33a88dd0432) (w 0x1a3c4e4821f0446 0x1d944a886971272 0x2694586849f1332 0x262448180770daa)))) (q (q (q (w 0x2664e082bf0d2a 0x2f141e884570515 0x2c3448180770132 0x1a544c4849f1332) (w 0x87c10c89c1057e 0x16e410140998eca 0x26434485db0bb2 0x1c3c22d86588407)) (q (w 0xa242d8829d1332 0x86404c8203050e 0x176c2eb821f0bb2 0x2ec1c240998eca) (w 0x33c1c242038066 0xa1e0d2812701b2 0x1e345068b2d0565 0x1f1a145c8251032))) (q (q (w 0x175c2ee82ff05fa 0x119c4b142b385da 0xd7e03a83d2857f 0x15364e4852b0de1) (w 0x17642ee85170de1 0xcc42a688a68b4b 0x17642ee8325065e 0x16e634889c88a9b)) (q (w 0x2544136854d1bae 0xcc42dc46d58eca 0x2bf43db454d8a9a 0x49c07e80f7077e) (w 0x2a0419780c7114e 0x1e741b582cb1272 0x1a7441d88250302 0xacc3ac89a50b3e))))) (q (q (q (q (w 0x26c413683e500ee 0x2544168891f0132 0xb2c49c43e58eca 0x2544136836b0daa) (w 0x167c3d745b98eca 0x20943ce85b88dab 0x26c415986d50d3a 0x2544168891f0132)) (q (w 0x25f204cc3e50eca 0xf962ec85dd0d22 0x27022dcc4df0fa1 0xdaa04cc09905b2) (w 0x2644814747948e 0x1d6624f89888133 0x26604c820b1205 0x147c49c832f114d))) (q (q (w 0xc9437486ed0d26 0x12523bcc5d90bba 0x166c34e47af8202 0x16941bd835c8f8f) (w 0x1a44111821f0a2e 0x1546d7421f9416 0x1f463b788068b4b 0x240a403c60f14f1)) (q (w 0x1a9435f48dd85b2 0xad405880ee92fb 0x2e3c0f3828f054e 0x1a9417f87c31632) (w 0x27bc42287810f1a 0x26961988749107a 0x2e3c320836713ed 0x1fc44f788091082)))) (q (q (q (w 0x182c2f087ed0fd6 0x1c443043678d4a 0x210606e84f08fe3 0x291e2f285e314f1) (w 0x15da586c38b1725 0x4245a24b19838e 0x25c2084c46b053e 0xbdc35f4b358bae)) (q (w 0x1a945b54b3f8d52 0x2dfe46689de968b 0x7ac5c2c2110ec1 0xcd4195876c977f) (w 0x27de5c489f69787 0x2e26430818d06d9 0x16e25e9c2d11205 0x34409345b98e12))) (q (q (w 0x2ffe165890297fb 0x20a22dcc5b91389 0x6b4453886104ea 0x23744e08181033e) (w 0x9d43f881269803 0x1e745408dd7018e 0x1e3419882b501ce 0x23744e0869d104a)) (q (w 0x26f460082b3051e 0x26645e9891f0b72 0x25445ff893905b6 0x106a2dcc8dd17a6) (w 0xdb420c84a9028e 0xcc46c88a810dae 0x2c141fa8bff1272 0x16e435282ff0d7e))))))) (q (q (q (q (q (q (w 0x20643ce89ef141a 0x254434e88251036 0x2f4c48f896d0b9a 0x35622dcc8dd1382) (w 0x21c3db87f180b6 0x5740b0812f005e 0x86427080dd0902 0x16e63b285b88f6f)) (q (w 0x229c441830513b1 0x191a600c19f0352 0x8bc6c082291b36 0x1dac3548b8e845f) (w 0x25b42e6822f01de 0xfc39082a513de 0xdac58082b5048e 0x20343c6881b12da))) (q (q (w 0x843ce8c011042 0x1a744128781054a 0x270417f8a81051e 0x2f6c687496d91ba) (w 0xcb437880010cea 0x8bc4b68325064e 0x31c2e685d90bba 0x203440d89ef0fc6)) (q (w 0x843ce8c011042 0xbfc5408781054a 0x1e344a288a70a3e 0x2cd44e2869d104a) (w 0x8be14788dd1382 0x197c22d87791711 0x32411789bd0dfe 0x251445387b71106)))) (q (q (q (w 0x20943ce878d1802 0xc7c17f869d1502 0x24e41478b35138a 0x176410c895117fe) (w 0x266404c85d70446 0x2f4c48f85b91392 0x8663b288dd1382 0x26241f28703043d)) (q (w 0x26642dc89c90432 0x175c2ec8dfc8433 0x8642cd89990132 0x27042d187a08133) (w 0x86610c890311ba 0x26610c80991379 0x182c5b586650b09 0x87e07987208433))) (q (q (w 0x88e38e87410199 0x8be12782570b09 0x95e04c88dd0f4d 0x3d607a80070e89) (w 0x218408080dd1afd 0x6440c988a71106 0x20943ce836d0316 0x2ffc49c854d0d3a)) (q (w 0x26446e89c112a2 0x95e3b282571312 0x29e21f2cbd3123d 0xacc1f2454d886a) (w 0x95e3b2825712a2 0x262159c04f02f1 0x17c446e89c10eb2 0x95c2cd86d51362))))) (q (q (q (q (w 0x17642ed88dd1382 0x95e28f88ea8133 0x1afa1a2c7910689 0x72415543e58d52) (w 0x11541e445b985f6 0xbcc1f245cd8b66 0x175e2d98af087cb 0x17660cf81ad1091)) (q (w 0xf2219ec6ad0679 0x1b6a2edc4550b7e 0x23402b45dd8c26 0x1b560d48a6c8be3) (w 0xd423a0c6930589 0x1d0404c8349117e 0xca4199876a8693 0x1d6670088508e8b))) (q (q (w 0x1d960a581470139 0x1de637b86f51335 0x21a236ac4e70da9 0x1c2c4a44791833e) (w 0xb451e47a18e12 0x25223dbc5770f4f 0x204a424c6f90dee 0x3ac05b48618522)) (q (w 0x220e0c6883a816f 0x229e48b87091241 0x30422d4c5a90ae1 0x17fc0ee48dd81d6) (w 0x16a62ad85a891d7 0x8921a3c099068d 0x26455e42258132 0x247e04c8af89207)))) (q (q (q (w 0x2bca189c0990625 0x26430349398132 0x254604c8a368c0f 0x2f221a8c09906a1) (w 0x26457a496d8132 0x266604c8bd49313 0x52007c099001d 0x26400c40158132)) (q (w 0x25be04c896e8033 0xa0a13ec09904f9 0x2646a842838132 0x26f604c8da89363) (w 0xb924e0c0991a01 0x26413242e58132 0x1f1604c87c484cb 0x83a264c0990991))) (q (q (w 0x3c40a40998132 0x2716196876c841f 0x272600780190ffd 0x201251bc0190f9d) (w 0x28f60078019002a 0xf2255ec0750795 0x171c1eb4af18b76 0x541074af380ee)) (q (w 0x643dd4af58032 0x6745304af9801e 0x2cd61ad8d4894c3 0x5f25b5c35b0449) (w 0x4fe07e8095027e 0xa925c4c2ff0d85 0x64c4334bc98cd2 0x16be2d78dc497a7)))))) (q (q (q (q (q (w 0x28de0078015146d 0xa94077822906d5 0xbbc17d876c97ab 0x2ffe182886e97b7) (w 0x3632600cbc90d81 0x21f2605c1ad08b6 0x21ba3c8caa10f22 0x1b43dd4a899512)) (q (w 0x33c06c880e9823 0x9ec14082249827 0x308e2e3820d182b 0x29865308195112d) (w 0x30be0d781a910e9 0x89261acd53109d 0x1b9a1a7c355069e 0xd561df8425084e))) (q (q (w 0x302459984290a5d 0x7b404980568a5f 0x6400a801a8127 0x4bc13246e7801e) (w 0x149429681e884cb 0x11542e386609873 0xbec0e482a498af 0x213c0d48ad098b7)) (q (w 0x5457c4ad190de 0x272600a89c895f3 0x2052631c27517b9 0x22c444f4c658172) (w 0x99607b82649163 0x1b5a635cbdf1121 0x5c1324c6f8c26 0x2b411e81e084cb)))) (q (q (q (w 0x1d422b820d1866 0x3246309864098ef 0x28c2649c1a91c5d 0x1c1c7154a318de6) (w 0x3dc07e8976992f 0x111c22888f6995f 0x32f628e88f69977 0x23da660c6270cbd)) (q (w 0x1efc2464cd18a4a 0x336e07b87fe8f7f 0x2282591cb2316ad 0x153a680c7bd01ee) (w 0xf7c1fd85571a7e 0x34de4bd86c907b6 0x1642408c79d1021 0x32426a2c6d70c12))) (q (q (w 0x8a43204c4f989e 0xa5467e8c7c9923 0x79c3904d498d5a 0x183c0f285849aa3) (w 0x1d7e2f3875e8c1f 0x23526bac5ed11cd 0x14c1594d798cca 0x363613783708567)) (q (w 0x366e2fa83910af1 0x369e288851b11ed 0x3052668c52d19a1 0x138c57a4da986a6) (w 0x10741df4daf89a6 0x1bc26dac3cf07a6 0x37160be8db99b0a 0x37ce3ce878117a9))))) (q (q (q (q (w 0x336a6fac6730ae9 0x3dc3ea4cdb81fa 0x34bc5da4df781fa 0x37e60f182b69a5f) (w 0x11546b5890315e5 0x37f622288f69207 0x37fe5828a0f1b75 0x23da701c44f0aad)) (q (w 0x147c6d84e078a22 0x382e098815a9c13 0x2582706c1e70ef5 0x10f432249619702) (w 0x64c13a83708c8b 0x12f62e184bc9703 0x191a708c0910155 0x9e41124e13901a))) (q (q (w 0x138c47b427984fe 0x2e344ce427f89a6 0x271619389c489c7 0x295270ac3371a45) (w 0x3f43e545ff8bfe 0xc4c3664a5581ee 0x38661d685949c2f 0x1abc37484291811)) (q (w 0x7ac0e48b849c37 0x26242ff8998970b 0x14d21adcc0906b6 0x68c44845ff8c42) (w 0x302611d81dc9333 0x1b6430986111af1 0x15d2308c33d0db6 0x1652475c57111d6)))) (q (q (q (w 0x168c4c9405180a2 0x75c2d74d799336 0x109c1e545af8732 0x269c2d089a29c3b) (w 0x17fe1d685fe934f 0x89257fc39115fd 0xd4c1124e218bf2 0x357e3108d5e9c4f)) (q (w 0xdb4715ca5b1659 0xb0a716c33115c6 0x17cc33886731842 0x15ca161c5bd0e0a) (w 0xb12610c7f50466 0xd4c5b54e3181fe 0x18240f1853496d7 0x18be3178b329c67))) (q (q (w 0x2e9e3648ba712f5 0x2b4052825f0511 0xa263938bda84bf 0x2be23f4cc390fd1) (w 0x1dc45e14c398a4a 0x37c60738df09c6b 0x18ba71bc3fb12f5 0xb7c18e462f9c36)) (q (w 0x38de71b86c885bf 0x154a403c60d100d 0x3641504e079c0e 0x49c01885748543) (w 0x2c4271cc06d0732 0x1d1c1534e2b9c56 0x2c823a3c28f0662 0x50c5304b218d2a)))))))))) (q (q (q (q (q (w 0x336e07f8cda94c3 0x17fa6cdc5bf1b35 0x1c2433145ff8b66 0x1b5638486d48cc7) (w 0x302a6a9c1ad1aa5 0x16cc6af4c0b80e2 0x2ef62d08bbc9abf 0x13221b3c59d06cd)) (q (w 0xa5c05b44c98d26 0x95e12b87e8816f 0x1d7a008c011027d 0x173c523413f8b9e) (w 0x1fa62e888068ebf 0x35223f9c1e50fe5 0xac447148078676 0x291e0d58c7691c7))) (q (q (w 0x23523fec7fd13c5 0x118c05b48d598b2 0x461f18010816f 0x238a132c0cf04c9) (w 0x1c1c6c444638da6 0xd6e1ad8be491c7 0x163a4f1c19f19f1 0x111c57c4be5883a)) (q (w 0x1b443598e2098ef 0x35261898cf98d9a 0x189e22086270cc1 0x1962330c50b1c29) (w 0x134c69b495d92ba 0x1e1c3304e218d62 0x32f271dc331140a 0x36a43764cbd8a26)))) (q (q (q (w 0x35226d4c6231bc6 0x108c3184d49966a 0x15c04983d10a6a 0xf42049c3b503e6) (w 0x10fc007442380c6 0x18a45e04e3d8892 0x1f4430e4bc18a5a 0x1f460c388648c3b)) (q (w 0x33da703c8471c0d 0x381c13f8e3f8a36 0x9fe4ce86f709c6 0xd6a271ce2b06d9) (w 0x49a1adc6f30d0e 0x18a46774e0780ce 0x339a715c55b0b56 0x32d61988617196a))) (q (q (w 0x14444b78019041d 0x1b5a720c51b041f 0x17542e885d319fa 0x33f63c68d708ba7) (w 0x390e47e859f11fd 0x374a722c5a11209 0xed41c24dd3887e 0x26b42cf89b89c8f)) (q (w 0x24642cf891a9c93 0x297e52f89949c97 0x892726c19f1205 0x235a60cc9891832) (w 0x2eaa727c8d30b3e 0x7040e288ed0c3e 0x269e5fc89a69757 0x22125fcc6790d99))))) (q (q (w 0x234a728c87f0b46 0x246a729c8e10b46 0x35c272ac9210b42 0x14446424e5781ce) (w 0xaac0e582929cb3 0x1ac44bd42938b72 0x396e35886c88b73 0x8fc36280311a4d)) (w 0x2b9c350857111d6 0x6c5872a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,32040223829836485148057604),(1,122607224676495),(2,138554573168781),(3,1805979735667294212),(7,119860593524869),(8,8191286701821508419719),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(30,4685909879624235917343),(32,13208337187768711176199),(38,6494006103054195196039),(40,74357498236005667501695111),(52,114362498031749),(67,108313439240333),(69,389327891109150983242244042177918649106438),(73,5152326320672601964820857619546247),(76,631425893670518123384773517474),(89,8892402627796626940069),(91,15827698258648691277843),(96,100067639189659),(97,116010960257179),(105,968373436358566035),(109,1491011),(114,99517077823622),(119,6247229765882061438279230744051718),(122,51509329287318229683920250671667920900),(124,100616589467780),(132,100615985537171),(135,999917328669073543),(149,1753254225954763819422961832527388271059811970501207703556),(156,1013431976714674336),(157,15369732244),(159,309519165997544756919495245870),(160,15369732277),(162,32038674285319895036256262),(168,703187724824897537175839735820),(169,15369732311),(179,1148557009912447198),(180,136905774579814),(181,1108007568822427798),(182,62870636590030026458628232),(196,711654512695975969),(218,206716307120231),(219,1148557009375518910),(220,1148550411231920335),(221,13208413748962578186278),(222,9408947486809692717254),(230,1315106069726666756),(238,810742502202318980),(239,108313439436965),(240,1026919682631049348),(244,1008926177124515936),(245,1324114368627269638),(253,819750800968704134),(254,1108003719927685303),(257,7342691439533838475398),(263,77077323039681759478710324),(264,1769972931565568044),(268,945894393560867997995703713830),(271,119989097627488584571437060),(273,2435096330065307287556),(274,102266259734690),(279,13208337187768711503919),(293,995408230879887496),(296,1396146124410445839),(298,14765629588),(299,77380661434336727245512800),(300,128452426897000134244352014),(301,14429618309),(303,4868293345967529398097962876371080),(304,105014636109975),(306,8191345248616664244371),(316,837766848812695697),(318,1085473625552068770),(319,9408979024647776305248),(321,8043748802220791185540),(323,60150036978055297937506438),(324,2150098845719558045365482201071620),(325,13909417040410885677094),(329,51177428023221085793878941840464576518),(334,9187550532977523703905),(336,8117414157133615865989),(342,8707908163813707849909),(345,8191250673024489439367),(351,139103322169540),(353,76473745681695617137934504),(366,124826092160020613624643610),(367,7084410015749225414812),(370,123709689569415),(371,14765711541),(393,1139514621251829917),(394,9445872513898734166197),(396,9445872508950931742893),(397,1842008532686258180),(400,1135012671898681500),(401,26296534923593984560586772),(414,1720444882952609823),(418,118479379190005248588890142),(419,1148524020670759074),(420,77075773310498890396647488),(421,1720444882952806462),(423,860288145685758111),(424,1148522920622260386),(426,633902378359595182179548192902),(427,67),(429,42374274431837276079937585243319869602),(431,1044949475913965713),(432,1144019871287656606),(433,13208440776058035019846),(435,108505778346419773397311553),(439,115462479855749),(442,1071984270166909094),(443,1157531217173840008),(444,80273342496835),(445,14899929271),(446,70126147164355531113824388),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(454,32039854985043497856811012),(457,127557107327109),(466,108202698242201285713911815),(468,1468220762757849094),(476,122060220784775),(478,8523395679379461947524),(479,1035945575865442438),(490,70126147096801536703266948),(491,1085495068646211720),(492,15053020595190753755202),(494,923326993851793540),(496,932334193106534532),(498,1711436585125814331),(499,986377388634980484),(500,119860593524899),(503,999917325514866823),(511,1013430876867518624),(519,13208337187768711651407),(520,113945944521174806136946767),(523,26296534901074886576562205),(525,262472305979671133941301526556),(529,127557309087879),(539,864795044384989340),(561,103670074928323276749135894),(562,1801489334743490578),(581,119687567288493311217205314),(586,122060220711062),(589,140202162249863),(593,13503521126143398363185),(605,27649843304),(606,1148544913941799047),(612,77078245444448234050519202),(615,19647258425752038611853334),(625,314465182133603519358027694100),(631,37480722203630075017445425),(635,1720444883154198590),(663,5192928284428498070106432943407262),(664,1144037465621446814),(666,1071984270166769830),(669,1148557009912176828),(678,17614238560735380151424580822902341649),(686,15436906723),(707,77078319244940828349309135),(708,9408979020803848028308),(709,616568497283720817802066059390),(710,1802373),(713,76473745654667421699965096),(715,1108003719121903763),(722,1108003719927357575),(723,129757876101346),(724,1085497268072390852),(727,127008962322565),(732,77380587588826833874542796),(742,1085494518890414276),(745,572015982051573810),(747,1148550411634393254),(748,123705862897680),(749,1085493419378786500),(750,14093884491595489198127),(759,2271899778577775274351287710793772),(760,59847953106111429574983815),(765,633898146676441616215547707565),(767,132506654990502),(769,1080994217999302828),(770,1135039063399170220),(771,633901471333153050184327495884),(775,108203030288100962167349295),(776,34897321296802865514502310159146617903784384561183),(780,13503521126143398363182),(781,13503584177088541343790),(782,311994441502579288907440308268),(787,9445818460806728515759),(790,1144046262788341966),(791,633902378470275652120437309614),(792,1144046262788145326),(793,1144045712428351662),(796,9371954918371362455710),(802,111225344864159682556985361),(816,115457101755155196991250463),(817,9335137996365679403184),(823,1878068121400131634),(830,9408979020254294057170),(853,1720444884026613847),(859,9408947493956987871391),(861,1022576255403432186992226877477),(866,626472924587516475052981125288),(874,139104395993245),(883,981897982155915292),(886,1153061708313116862),(887,8486322015906839584791),(896,990891434696556676),(910,1751936540138848260),(911,4612235510912603635741),(912,1787965337157812228),(913,15369650309),(914,1751958533056086060),(915,1823994134176776196),(916,7748447747163028619411),(917,24093073512),(918,15385147558008749203476),(919,12655038443398636167190),(920,24764162152),(921,3514653),(922,11843318661460032880688),(923,3137845),(925,3318031),(926,3481873),(927,15503908887),(928,9408695262138332397718),(929,3219733),(930,14610298723676822274079),(931,38385793119740276307787796),(932,14093884498193834369086),(933,3318043),(934,3416349),(935,12080119860),(936,3547421),(937,28253823080),(938,232751467765222564116929134614),(939,3547423),(940,596755107654527193536763691024),(941,4686036011203080978492),(942,3252517),(943,279807395833728110513388732462),(945,3252519),(946,673467491848248150193405566990),(947,14499618272979467206722),(948,14794766178158820032578),(949,1783483730447679532),(950,1819512527466643500),(951,1842030525603495980),(952,14942340130748496445506),(956,1157565308946219104),(957,262463237744553761983627837444),(960,3547445),(961,38388006895667805359087654),(963,3137847),(964,633902378470248625024578281678),(965,16711868551),(966,3547447),(967,4685968444011913281567),(968,88517128732700),(974,3547457),(975,4612194975767178092576),(976,1157564208629153856),(977,11363649242107861958661),(978,222656205463556),(979,98967322140813),(981,3252551),(982,3318087),(983,122060220711071),(984,1711437685778645084),(985,14610298737421724516418),(986,3318105),(987,71335072983970160288530573),(988,5172638446277990141194655717916862),(989,92368775725188),(990,1026900988382969956),(991,15237433991083321770006),(992,8302039248048467902494),(993,11437553318590417379366),(994,981897982156251301),(995,25234841721),(997,864771401797632064),(998,1062977070778040357),(999,1134987379439861884),(1000,9150233644881338966047),(1001,5192923328738667914020240177209492),(1002,1143994578694602878),(1005,3514721),(1006,1080944183911415920),(1009,3416421),(1010,3449189),(1011,3481957),(1012,279808000370424893023302664236),(1013,3383655),(1015,3137895),(1016,716158662347989127),(1017,108210298305266000844955695),(1018,71335183677961894102401192),(1019,963850593599782998),(1020,1026940575633997924),(1021,15053047628335000698926),(1022,7748194942241286616875219410231340),(1023,819735405523927094),(1025,5497674726698989838389),(1026,1035908187637710950),(1027,4685968444562810036279),(1030,3481969),(1031,1008886589873487968),(1032,3023169),(1033,1860053722890649650),(1034,810728206269186100),(1035,657604719426961424),(1038,3121529),(1039,9408965501757622247602),(1043,1144032512986611838),(1044,38387859353240412604334111),(1046,1144031964371361887),(1047,14020556910503813685308),(1052,9445746393866908729503),(1053,4464580475937112850464),(1056,9298167940976811278485),(1057,16577691796),(1059,1153045214430617760),(1060,1157565308946088000),(1061,1396163716931960851),(1062,1144031963700273247),(1067,1876115),(1068,132506655137927),(1072,15237560097920202006581),(1077,7708197100478707265419444872511524),(1083,15101173908),(1084,1139534411655708806),(1089,36573843258876828470976529),(1094,940942028867029693286547161124),(1100,15101173893),(1101,711649014467035166),(1107,9482765963555997745204),(1112,1008889338518044702),(1114,1062975421308764293),(1116,13577312602188096593959),(1118,38385793119740276307787798),(1120,17114521807),(1121,1134992872366907445),(1123,132506520920200),(1124,122060220211335),(1126,25703686248),(1128,38388007003775639509983263),(1130,484580867950477526198262923972349360717860),(1132,127008694296791),(1134,1396163717401862163),(1135,11437553330685045162015),(1137,139104932913377),(1139,2576128491667288936085707345477676),(1141,626467786025566774630070681732),(1147,1117012568181407864),(1153,1153054010858872992),(1161,1085493419378278533),(1167,76171182117838041390874757),(1173,1148557009375502556),(1174,887309742778802308),(1180,76171182117838041390874820),(1185,127557309071529),(1186,11437373174605322534943),(1192,633902378027486230457500319903),(1197,140202833797270),(1198,633898146602654646518786162884),(1200,5152326322788259321894618845790377),(1201,139103322128580),(1202,1950141655940522034),(1204,4686035992508094652447),(1205,1148557009039925468),(1206,1139516821281816738),(1207,1148541615004549255),(1208,140204713017569),(1209,9445872513899875238061),(1211,1116972980930379896),(1212,124809335308436),(1213,77380587633869427754893516),(1214,1711437685778645052),(1215,633901773527709959895014596805),(1220,1139514621721690274),(1228,1013416030306050078),(1234,314474553079777614694311190581),(1235,1080990369707925609),(1240,77380587633858430155210914),(1246,9187519004480523124904),(1248,77380661434355418943291554),(1250,14905446628856175190060),(1252,981897982156128310),(1259,11806208974138932199455),(1260,11806208974138932191261),(1261,1008923977161056320),(1262,1008923976489967670),(1263,1720444885033271358),(1264,14093884498192558907423),(1265,140752589545631),(1266,9408852908468268966048),(1267,13171484234767120597040),(1268,1148536116574019782),(1269,3383607),(1270,14093884498192760234015),(1271,3416445),(1272,14056855885013754445856),(1273,131401304367238),(1274,1071984270166614182),(1275,7748766872050630666602952947974206),(1276,9445872508401713160340),(1277,1396183508611162134),(1278,115463853326531619990200342),(1279,16846127252),(1280,1153060608667254932),(1281,1396149973036736534),(1282,11437373172956055117855),(1283,1153061709319864540),(1284,1148539965200285846),(1285,17114521759),(1286,3383679),(1287,3137917),(1288,38388006873161902521286687),(1289,83021986971678),(1290,123709488226454),(1291,14094073989),(1292,14094344325),(1293,309521886228302930912586989648),(1294,16711680064),(1295,983104),(1296,1482816),(1297,13208364209916567396422),(1298,3137913),(1299,1148557007965921468),(1300,14765670581),(1301,3121473),(1302,1153054010859307228),(1303,13540387581146570522690),(1304,1148557009912299708),(1305,9408852909568585900192),(1306,983092),(1307,1135026966690889852),(1308,140204713124072),(1309,140754200355045),(1310,1035947774888738918),(1311,1062975421309026473),(1312,524342),(1313,1581110),(1314,9076843046387410722982),(1315,4706083596713820645676997105918097),(1316,15348127970173423058976),(1317,127008023134358),(1318,1108009217821393055),(1319,9408965508355497320607),(1320,15101214925),(1321,12080578612),(1322,864778549764063296),(1323,123709487833223),(1324,14093884496543291547703),(1325,3137857),(1326,1148557008301686972),(1327,8486529217774857560160),(1328,88521222651934),(1329,2629943),(1330,10469965852),(1331,9999646748),(1332,10603724830),(1333,8191070527389791600782),(1334,1153054010859290784),(1335,1387138925356941332),(1336,11275509812),(1337,9445872508951536042172),(1338,524340),(1339,139647976980532),(1340,262470492037476332793191841836),(1341,968383332164452484),(1342,1153060609606778941),(1343,810736454149341236),(1344,4464580473187998277652),(1345,14765711508),(1346,716158662482231432),(1347,139102315061396),(1348,92369781506076),(1349,442420),(1350,127557107761288),(1351,3416373),(1352,876598),(1353,11342381110),(1354,9445872508949925167261),(1355,11806479192865823432736),(1356,13758603411),(1357,38388006850631808615448607),(1358,19647258416744840498020384),(1359,810736450055700532),(1360,88521222914078),(1361,3449209),(1362,4464580475937247166496),(1363,21542936680),(1364,36574175475913290428973073),(1365,14765162643),(1366,314470321470415540720478142508),(1367,1013396237888684168),(1368,1720444882952871998),(1369,9335052421375286984858),(1370,140204712927420),(1371,1153061707440586911),(1372,15033368672),(1373,77380144857964063808397509),(1374,936857587298934929),(1375,9224371956933029240979),(1376,118207634505758),(1377,19647332235249081842450464),(1378,37783433305389451108974621),(1379,896305396288897156),(1380,14020097521897922011165),(1381,9076816019291618558130),(1382,13758603412),(1383,1445688469291941908),(1384,8301791520380000894992),(1385,3456759802610970310560007358970267057571020804),(1386,135254830145686),(1387,38388007008281438160666684),(1388,314474552304843223513463930918),(1389,16710549556),(1390,11806208974138932330527),(1391,756691059061342340),(1392,1139537163991171100),(1393,38385793119740276106379296),(1394,38388006873149807692054560),(1395,127558718603428),(1396,15503909014),(1397,2271904730338006202848682145497134),(1398,9445881522749001547998),(1399,38387896201690914952200230),(1400,1040445876421034153),(1401,132506252247209),(1402,981897982156111924),(1403,1724948484660625468),(1404,119860593524904),(1405,1387141674270367780),(1406,127556637491333),(1407,1139538264443338957),(1408,1396149973036736550),(1409,5132058759699407531524040141357188),(1410,1711437685778513980),(1411,38388006895662307465281567),(1412,27918278760),(1413,8855464076159572877366),(1414,9932873797),(1415,30830043577577798159613956),(1416,19647332235247982129446932),(1417,9445818464106941382829),(1418,1148555905367113890),(1419,37783433354935644885319712),(1420,1062975421309026341),(1421,7748821341412801999240958117904433),(1422,14020088513049064480837),(1423,1711498165360763002),(1424,130857387729111),(1425,7708197100478707265419444872773700),(1426,1445724207111176252),(1427,9482747975546707083364),(1428,1157562001888608368),(1429,9408830389920510238877),(1430,1720444882952634419),(1431,9408947493956786569375),(1432,11437373174605322436639),(1433,9445881522749001547966),(1434,9445881516150320652447),(1435,1396146124611698710),(1436,14094073949),(1437,1044961022799282309),(1438,38388006873149807557795872),(1439,1711436585125765173),(1440,66497856775239681491239059),(1441,15790975927630359339028),(1442,14093884498193834369118),(1443,824246153520529555),(1444,7084252354570109820981),(1445,1387176309222187028),(1446,936835043887792261),(1447,8892267485169968095374),(1448,16913473660),(1449,11437274089915827929119),(1450,19647332235247982129479712),(1451,14020088513050473963612),(1452,14020088513050473570349),(1453,9298023808193998979227),(1454,41875144472763756836151099224833032332),(1455,17047691390),(1456,14765162565),(1457,14430011540),(1458,16711942240),(1459,14093884496542821785631),(1460,8486529194685113376822),(1461,1148522919883980959),(1462,9445818456958974943392),(1463,1121523316177813670),(1464,3121509),(1465,9076811512392852299974),(1466,16711483446),(1467,2039862),(1468,135254360244374),(1469,118210789040278),(1470,9150553435095270719608),(1471,4686036011203080994878),(1472,11806425167262682431505),(1473,66497856833789775383339156),(1474,2150187988282608288812496662601734),(1475,14093884498192089145375),(1476,14020088505352482988085),(1477,1153045214430601376),(1478,1153060607928934560),(1479,14020088513050473963580),(1480,9372081014208897974367),(1481,13154549853),(1482,120956212289669),(1483,1153060609606820028),(1484,1153060608667295932),(1485,9076843046387410083975),(1486,14094467253),(1487,9445881518900173889726),(1488,1139534415682830529),(1489,8781690634858913120422),(1490,14430011573),(1491,633901773896658352168423358624),(1492,1067447680156934276),(1493,1085495069048594558),(1494,1013430327111630998),(1495,8855256897381701705751),(1496,7674638256169192398983),(1497,38387453479834795660148768),(1498,13208364209916567396390),(1499,1044962121102721159),(1500,1148541614467727510),(1501,963870386419851397),(1502,111225861422538290866479152),(1503,32040297616812779986280454),(1504,9408879922918536241297),(1505,14905541226988472623148),(1506,1085494518890414216),(1507,139103322128532),(1508,1387176309222187044),(1509,1720444885033402430),(1510,1085494518889906311),(1511,14093884498192089227295),(1512,9297978755151536250903),(1513,9371594577066536214561),(1514,435612606965043340591911241923478046261254),(1515,14093884498192089202719),(1516,11437553330685045284895),(1517,14905446628856040955950),(1518,36573843258872980180303901),(1519,38387859353240413409640479),(1520,11275509894),(1521,11806488200064943783967),(1522,74357719601440902302277839),(1523,8855473082259450224692),(1524,1144014365272825887),(1525,11437373174605322559519),(1526,767595366621231942009599991839),(1527,36573843258876828940754973),(1528,8855464075059792781364),(1529,9372026978707803414633),(1530,8855464076159304409142),(1531,9298240002412830990441),(1532,1153060608063275196),(1533,810733703222796349),(1534,87970997756040),(1535,756690507694350397),(1536,114859316620739711664037924),(1537,11806208971390018904093),(1538,1720506457818873918),(1539,1080994217999302821),(1540,851279296895164548),(1541,1085491216597000332),(1542,1130538760830238870),(1543,7932901679850289528979),(1544,92368775749766),(1545,1008892638194090080),(1546,1085469776657326242),(1547,77078171589914098054824056),(1548,77380587498728999716487330),(1549,9408947481311798935711),(1550,14093884489946423025695),(1551,936862535100989575),(1552,71335183677961894102442152),(1553,72844643581776435227148424),(1554,140202162667727),(1555,16980263117),(1556,9150589481488032718968),(1557,981897982156210240),(1558,14094708658021262041135),(1559,123705863176220),(1560,1144034165945630846),(1561,7674638256169058181253),(1562,8302034753244129132560),(1563,7637744768020833730696),(1564,9408843893572164190367),(1565,122060220391559),(1566,107599010140684363347304516),(1567,208924121587772),(1568,14020097521898996146236),(1569,14765670421),(1570,1108003719927292039),(1571,968387732626989206),(1572,1711436584052031547),(1573,1711436584052023325),(1574,9150553421901131186296),(1575,945897415875457571913424764975),(1576,9076766473646994022559),(1577,15503966423),(1578,9408979023553701462238),(1579,9445818464106471358633),(1580,1603340298196131876),(1581,11363649248705133297709),(1582,1711436584052072507),(1583,8228216236355917185054),(1584,13208337187768912715823),(1585,299615645498681670246345187345),(1586,6641507992001781465140),(1587,77380661380308928101482672),(1588,13134568226422474448964),(1589,415995610455780537674611785760),(1590,1720444882952659003),(1591,14093884496544566591535),(1592,8228216230858358964254),(1593,940942028867007175288410374204),(1594,108312969494662),(1595,8302016732800721682577),(1596,118207567093831),(1597,9408947493956987895931),(1598,1720444884026376251),(1599,9298167939327006572692),(1600,9445881522748665594029),(1601,1148557009375428796),(1602,1080983771162443888),(1603,981902380337037398),(1604,9408947493957323702462),(1605,118211594346631),(1606,114362968227976),(1607,9408956502805039865976),(1608,111225344864161882049978405),(1609,1013402835428229268),(1610,9335169515514481582200),(1611,9335178538108174434461),(1612,74961333834901890245099640),(1613,15237582613718174720022),(1614,16846127300),(1615,9335169515515287289976),(1616,1860056473280430142),(1617,14056905430107817787460),(1618,8892402622299001897102),(1619,14094540948),(1620,1044962121573073032),(1621,1085494518219407496),(1622,1117025213370474616),(1623,1116980128896811128),(1624,633902378211985201893505482950),(1625,9076883579334148350118),(1626,38387195225417763256680495),(1627,8228216242957416915008),(1628,1148557009912430780),(1629,9150598490336890331256),(1630,9150598493085333971064),(1631,14429888645),(1632,77380144848943670346776751),(1633,127008492937366),(1634,1108003719927685279),(1635,609136625549358428175966994566),(1636,72544109475047531231707272),(1637,1044957722989609096),(1638,127557309087877),(1639,1080995317645164735),(1640,9408956492908697215096),(1641,1720444885033402462),(1642,52292129844532700460974216),(1643,886453928013460644046087569414),(1644,1153061709319905485),(1645,87421308928054),(1646,140204444623079),(1647,1144046262788169902),(1648,7261894951168312449307894763348000),(1649,711647912471830561),(1650,1468220762757849127),(1651,11437445232199360462895),(1652,11437445226701466550279),(1653,140202431144134),(1654,9408947495606859612358),(1655,9408961004756541432034),(1656,14020088513050138124341),(1657,206716307038309),(1658,88859811269309688327757847),(1659,1153045214564835488),(1660,77380587593326033307549858),(1661,314474553079800153585719410768),(1662,15975452360722967076886),(1663,1035950524204638342),(1664,8412395414831426732062),(1665,92369648279684),(1666,1720497661725851710),(1667,9335178533710866424028),(1668,139103322013844),(1669,9445872513900143747292),(1670,5192923331761425261500518847054021),(1671,7708197100478707247403394881036341),(1672,968366288995926148),(1673,2535581006341135292622127065735221),(1674,13135149190774271000644),(1675,1108007568553951415),(1676,1080989266169765993),(1677,38388006895683748747452445),(1678,896308694622478468),(1679,950348591616041092),(1680,756692158707277961),(1681,14093884491596093440062),(1682,1121526065091354820),(1683,990886487297138836),(1684,1121527164602982497),(1685,1148557009912316094),(1686,15369732306),(1687,314473646274736963223181312038),(1688,57128128270896396512624776),(1689,13134590746619634556964),(1690,1153054010859307168),(1691,5192925808548567145361565156081878),(1692,3088695),(1693,9224480049372071608498),(1694,14765670533),(1695,76775091584784699926102177),(1696,74960485185585412266180756),(1697,23958855784),(1698,7748489605220487460358430080843838),(1699,38388006967726499579748405),(1700,5192928284428313593659592614863005),(1701,16979828869),(1702,14765236357),(1703,4464598511778850947140),(1704,119989687923298944350830596),(1705,123709958094993),(1706,1013431976714281105),(1707,77380144857966262831538351),(1708,716158662347915399),(1709,15101255885),(1710,14020088513049064284205),(1711,1108018014988288207),(1712,1148545463832297679),(1713,8302034753246813479069),(1714,9445881521099398504670),(1715,9445881516150522241214),(1716,15369650324),(1717,132506252263593),(1718,122060220711095),(1719,11437553318590417354774),(1720,11437553318590417379350),(1721,9445881516149314142367),(1722,172884213794315999365151217887529065201710),(1723,129757943210148),(1724,8855464099249048592480),(1725,9445746397715132317841),(1726,1108003719927685270),(1727,87421241950353),(1728,15385147558008279416877),(1729,17114800369),(1730,131957436235919),(1731,139102650605716),(1732,17181909223),(1733,1108007568822427783),(1734,11806425149670294937632),(1735,19647332235249081641074710),(1736,14093884498192558989367),(1737,140204444549345),(1738,140754468610253),(1739,132506520920197),(1740,140754200477925),(1741,132506520756388),(1742,135254830145734),(1743,1108007568553951367),(1744,1080994217999245484),(1745,11806353092075787255839),(1746,136904097587335),(1747,9408956494009484279928),(1748,5192928280801204093415231963021471),(1749,1121531563320606945),(1750,1121528813937500375),(1751,9335065932723052249140),(1752,9445746397716004724893),(1753,633901773859715322775500120212),(1754,8560325195776425787526),(1755,633902378359595187678180262094),(1756,631424986976148929156377723023),(1757,115457101809195093984813111),(1758,1387141674270367764),(1759,1387190602873348146),(1760,11363487112521276694548),(1761,15369691284),(1762,42374213577184149730500987348122329238),(1763,16980304077),(1764,16980263069),(1765,16980304029),(1766,1085495067438252168),(1767,1153060607928795284),(1768,14698111124),(1769,1013430876330262687),(1770,1044962120297414791),(1771,11806488200064943972400),(1772,9408852908469007302810),(1773,1153061706366836926),(1774,136904097587350),(1775,15503909011),(1776,1396198901773951026),(1777,9445881516150992003248),(1778,127558718456006),(1779,132506520838351),(1780,1044962121103302792),(1781,11806353092076257116189),(1782,1004416529646256264),(1783,968387732627292295),(1784,81372987531287),(1785,71946493676246669305866396131615981574),(1786,1112516666678870180),(1787,1144001726661034110),(1788,1396207697397170198),(1789,11806208975238779363357),(1790,74962293160180313788874872),(1791,314474552489432276284576596023),(1792,8892344050210917433480),(1793,9445818456959310471328),(1794,20871848040),(1795,720658413684662405),(1796,9445881507354093281437),(1797,66499000473372251483439244),(1798,17614360195764928077432756408097587204),(1799,262470492332655769768214151186),(1800,62871780364728738858016904),(1801,15680241428791619616816),(1802,115457101755155197461012511),(1803,77380587633858429014261917),(1804,9076843046387410657446),(1805,9445881522749001294014),(1806,1076474674043977864),(1807,9076843046387410346119),(1808,633902076238793720267974336726),(1809,1148554810352263394),(1810,8560320698774741164228),(1811,9408699760789754757279),(1812,131957302001805),(1813,1148554809681158351),(1814,38386863053417298511839264),(1815,92919471194260),(1816,9076653868811560468639),(1817,1044962120431427623),(1818,2576128490155799620174094575067180),(1819,77380587633869427754893521),(1820,8560320698771452379269),(1821,314470925933311831188131192863),(1822,123709689569413),(1823,1153061707440578720),(1824,9408852910117267865652),(1825,1035953269896061033),(1826,1080956277666685031),(1827,1040440926202380420),(1828,9371981942711529709673),(1829,8486529193585601749044),(1830,1153054010858872991),(1831,1035953269560516713),(1832,8855464061865653248028),(1833,1080989265834221673),(1834,8855473082259047522356),(1835,11437661439067005837365),(1836,77077876451020516003250288),(1837,1153060608667255003)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570405,get4 s2570405 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570405 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b9c47580311a11 0x39762ad85ad072a 0x2be272fc4470aa1 0x2a1a730c4d709d2) (w 0x17c2731c0d508d6 0xc42404e6580be 0x39a61cf8b3b1ccf 0x25ce3578973140d)) (q (w 0x39960fc83b51cc9 0x39ae38486f51341 0x5f2736c33518dd 0x16b45734e6f8122) (w 0xe6c2bb4e718ab6 0x135c64f4e738bfa 0x156c0eb8b3a993f 0x86c4b085909677))) (q (q (w 0x25860f88697038a 0x39d617883010ed9 0xc1e17a83070ed9 0x17dc613867b1a0d) (w 0x17602e85f09cef 0xf4a148c291054d 0x2d0273cc39508ae 0x3544bb4b4181aa)) (q (w 0xaac11483729cf7 0x11ac23c4e7d85f6 0x35c467a87c29cff 0x385e2768e1699eb) (w 0x19c433c86a31a89 0x12044bf8a009a8b 0x2a1e276897f950e 0xe0a740c67b1a59)))) (q (q (q (w 0xe6c1f480150032 0xfa41c2439b873e 0xe5c1c7846b08d2 0xf4c23d83ad076a) (w 0xe1a741c5b707a2 0x11ac2ca8b9b0382 0x120401583c30cfe 0x1a242db8e8308f6)) (q (w 0x13b409d8a869d07 0x3a1655f8018950f 0x3a1e26b84e915e9 0x3a26017802b0149) (w 0x1f0c079826f161d 0x1e343ce8d711bae 0x1dac3b18cf49d17 0x88e1ab82228ec7))) (q (q (w 0x39b21f9c3f30f49 0x9d442747a58cd2 0x2f74736c90519eb 0x1c9a746c181035a) (w 0x10b402b4e8f8192 0x203a748c3bb0b32 0x36f2749c0d101be 0x2340524e9585fa)) (q (w 0x3a662dd80929d2f 0x3a564428e951275 0x22a42ec8c630f21 0xe6a2ecc19f0302) (w 0x1f2c38689f9108e 0x342426f81270056 0x18c5e3846908d6 0xbf443e402b824e))))) (q (q (q (q (w 0x318e06380dd1b7a 0xbf46de80cb1d15 0x1e346b880eb0f02 0xa940108e8a9d37) (w 0x3ac3c0828f1b7a 0x11fa745c78d1ae2 0x1f4c33d8d450ade 0x3a2c17686cd0da2)) (q (w 0x3a6c43e879109da 0xcc438c81e318c6 0xd5c2bd83650f86 0x1e345ec87811336) (w 0x1a8c5b3447f9342 0xbb417e86cd0f22 0xe1c1c189628adf 0x3c00c83e90fa7))) (q (q (w 0x137c5364d45802a 0x1fea74ec7091d17 0x32c393476f8ede 0x11ea183c3070192) (w 0x34423d47fb88d2 0x1e8e06587a29d3f 0x11e2750c4d712f5 0x3a9626b8ea388d2)) (q (w 0x36f2753c0d10fb9 0x262754c2ed018e 0x1a1204cc317068e 0x70c0e283e908d2) (w 0xc741708684862f 0x11a449589730aba 0x1abc0db852f09ae 0x17e411a865e85c3)))) (q (q (q (w 0x24a417e8872868f 0x1b3470b82e08cbf 0x14bc59984d70c4a 0x107c1a3452f8d5e) (w 0x84c10b835c9257 0x2cce2e286a086bb 0x281c4bd84010901 0x6bc74e4e178d5e)) (q (w 0x25b413e8cc09d57 0xd44297427d861e 0x3364467869304ae 0x27044958aec84af) (w 0x2f1a187c6230d26 0x28b2297ce9d0246 0x24ae26f890b0a22 0x258a4e0c5111ac9))) (q (q (w 0x643e94cc1870e 0x6e23e9c015001e 0x24ac3e9890b09be 0x10a41a347d38bee) (w 0x1154516831d1862 0x3a2c4b181a9071e 0x1b2433d86b30d62 0xc721a3c4df140e)) (q (w 0x17e43e982210daa 0x14b459a4347868e 0x242c07085888bf3 0x6e418b46b39166) (w 0x2502364c4df0b12 0x19ec20086c9058e 0x28a46848a010cea 0x189a3e9c4df01c2)))))) (q (q (q (q (q (w 0x33e2313c1e90b8e 0x7b41c3492b92da 0x10dc6118dc91cc6 0x210a0f6c077043a) (w 0x58c19182e1018e 0x1abc36682ed0906 0x11a42928ab2843b 0x87444f8d7303d2)) (q (w 0xc4c4d8822505c6 0x24c42c681e103da 0x233c241891704ae 0x1b344b98cd91292) (w 0x11a431341ed8d5e 0x7b460c827b1452 0x7b666c88cf12e6 0x233c12b830f1901))) (q (q (w 0x95e22083d0843b 0x166c52f83ad00ee 0x105c6d4889e85c3 0x378c1e8826d084a) (w 0x24c42e380770882 0x233c2418917043a 0x7a416889a11292 0x7b427684d710fa)) (q (w 0x7a20f6c9a119b2 0x2b1a10ec4d709d2 0x3762187c58912de 0x2bd418e846905c6) (w 0x6a466c8a5d12e6 0xc7626f89271d3a 0x11a417e8c430645 0x2564618888b115e)))) (q (q (q (w 0x2bcc2c6838f061e 0x3a740d4819f1ad6 0xc7426f8a2d09be 0x189e1658940863b) (w 0x2bcc2c6838f061e 0x137c18e8a2d1ad6 0x30c42348a28863b 0x171c62b86630c4a)) (q (w 0x137c18c8c1904f6 0x11a4091847a8cc7 0x35aa421c19f0a6e 0x25b626f8a2d084a) (w 0x2792563c3951d49 0x1abc71b8c23835e 0x38470b4c4389be 0x646604c8189be))) (q (q (w 0x25bc1cd83e9001e 0x17f426f8ba10a22 0xe0c23c4ba192e2 0x36541f480151983) (w 0x388433d80df01a2 0x6bc69b89f90aae 0x6bc4234cf989be 0x7dc1dd85989a6f)) (q (w 0x2e8471b41f78c56 0xeee35784df1846 0x385c315c1230aad 0x2e8626f86af1c6e) (w 0x33e26d4c43f0a9d 0x153a6ecc4df1a6e 0x19e41564de38892 0x17cc6858a730b26))))) (q (q (q (q (w 0x3aac4a642ad8b7a 0x137c6d98bc68b27 0x342e1f4838694e7 0x55c16f84370c5d) (w 0x36ce26f8a5d12e6 0x3886222851d0aa9 0x389a18cc3191831 0x347a2fccd730bf2)) (q (w 0x163423d812708d6 0x3f407b83829833 0x389e2c68c190902 0x23ea745c0dd09da) (w 0x1cc1e94ead893e 0x3ac62ef85709d5f 0x5264ecc9d0d99 0xc9470d41f783ee))) (q (q (w 0xdb413989c49c37 0x2ec43dd4eb386e6 0x288a0cbc1971866 0xf4a306c60d0746) (w 0x3742404bb18b5a 0x23cc38589049867 0x11342218af89d6b 0x3ae60fc80569d6f)) (q (w 0x221475dc1951d15 0x2a0275ec8a911c2 0x3a9a0a4c149028e 0xb444494ea781be) (w 0x39d41968d8c9d7f 0x24826c6c7711d66 0xb2c49d4e7585a2 0x225c74588749d83)))) (q (q (q (w 0x32c5404e8b917e 0x170c1e94ec385fa 0x87a762c39500ee 0x110c6f4421f81d6) (w 0x3b2633f8afe9d8f 0x3522708c4431c21 0x2343ea4d498dea 0x3b362e18ae69d97)) (q (w 0x215c1ca8e47079d 0x252c59dcb3b00ee 0x391e45f859b0b46 0xed41c1846b1d3d) (w 0x1dc2c683d107a6 0x2cea74fc59b1ca6 0x254a59dce71037e 0x167c4a54e479c8e))) (q (q (w 0x3b246134ecf929a 0xf3c20e83bf002a 0xe5403b8ec51d4a 0x3b462cd89a71d93) (w 0x252a769c00f070d 0x23ca76ac9530b46 0x3b667568ed79d56 0x23bc4378c031121)) (q (w 0x67c412879d1807 0x137c3848a6d0daa 0x127c34e88fb11e2 0xebc29b46d59c86) (w 0x21e42c484690846 0x11540708a29033e 0x1c2426f8a2d14da 0x120c76c86d51d5a))))))) (q (q (q (q (q (q (w 0x38b43594edb9166 0x1f4c5ef88948d67 0x10ac13581e30d66 0xbb432486530a6e) (w 0x28042c4846906c2 0x384514819f1b9e 0xd9427981810906 0x390c26f87090632)) (q (w 0x1b5426f8a2d14da 0x3ab43848edb1db2 0x3a04683426b9166 0x9ac2f98ead09be) (w 0x242c1a38c8284d7 0xd1e4cc88f28633 0x17cc1ca85bf12b9 0x1c2426f83188b13))) (q (q (w 0x67c2b78c6a8633 0x1a7440c8a0d0302 0x29b424f88ef0632 0xc661b284df0e12) (w 0xc62324c4df1ced 0x16247218ed9058e 0x9ac756870908aa 0xd8c485426b8906)) (q (w 0xf522c4c90511fa 0x2b1c67c465381be 0x34dc5c683bb15f2 0xeee26f870d035e) (w 0x38dc33a8db30aad 0x1bdc33e8e171902 0xa9a359c4df0d5e 0xbf436ac2930f4a)))) (q (q (q (w 0x21bc0638a710f4b 0x22440cf8ebb1c4e 0x242c2c48661074e 0x1e043f58a0d0d66) (w 0x23f434e88251032 0x240445988f51c8a 0xeec47984df120a 0x120c135849f11f6)) (q (w 0x242c1928d228b13 0x13cc37b8a0d058a 0x2064029805511e2 0xf2c54085510aae) (w 0x18c17e8e8d0d3a 0xe1c06382e510de 0x30cc47786750d06 0x34b409d88571d4a))) (q (q (w 0x23cc2c483950282 0x3914241858d0776 0x137c13589051166 0x2caa135c49f11f6) (w 0x310c6ec43bb88d2 0x389c45745898e1a 0x1241e447d391da 0x3024367404987a6)) (q (w 0xebc00a85fd1ce6 0x205403182e50796 0xe54752858d0282 0x34b4235867f0cf6) (w 0x9ac47f414189be 0x127c16a894884d7 0x5140e488d492bb 0x348c19e83a7049e))))) (q (q (q (q (w 0x2f641b18bb50d56 0x1e342ac860b0a16 0x1fac40d87e3104a 0x9aa4ccc819141a) (w 0xc3c4214ac792ba 0x28b46b5858d084a 0x3aac74e88bf0c92 0x127c3d084df0906)) (q (w 0x1e86563826b061f 0x1d7c42a843b0c7d 0x72417a805d14f2 0x34415482a70f96) (w 0x3a2c147860f018e 0x67c52a89291c5e 0xe840f188970596 0xd8c5da86ab1332))) (q (q (w 0x1fac506880d0c1a 0x209440c88210f02 0x253c26f858d0d3a 0x252c4a9860b0ab2) (w 0x29d4241858912b2 0x9ac24185890d66 0x1e844d38ac706ae 0x1e8c636877a80bb)) (q (w 0x1224093879118b6 0x7940f388dd01ce 0x35c46318bd9051e 0xaa64cb83310f86) (w 0xaa417ac2cb1261 0x20643c68781141a 0x1dc48b869d104a 0x264c1b281ed05a2)))) (q (q (q (w 0xb4448b443b893e 0x1e0450682a90f43 0x1a7441288190f1a 0xbd403b849f1cd6) (w 0xaa624f89930876 0x27147598df10569 0x3b0c54080c90e4e 0x2a1c62d887d05fa)) (q (w 0x266c4cb8c63051e 0x10ee3c0878d0f3a 0x33a242ac2fd1bf5 0x27143b58727043e) (w 0x37c41b648bf864e 0x2a0406488bf056a 0x3aec43e82fd1d86 0xa3c62d8945113e))) (q (q (w 0x127c467899718c6 0x20943c0878d0f3a 0x1fac30787a10d3a 0x264c2ac869d1032) (w 0x1dc24f82a91336 0x9ac24f8a5f05ea 0x2a02154c35700ba 0x3aec063888b05fa)) (q (w 0x1e8645788ed0fa6 0xcc43e9c2d1124d 0x1c244b6831c9333 0x1c244b68662950f) (w 0x223c331831c958f 0xd94198832f12da 0x2b1c543431d8e12 0x35ac1df80130cc7)))))) (q (q (q (q (q (w 0x1c24135848312da 0x28342b7836c950f 0x1a7441288190f3a 0x326c25d456f8302) (w 0x3afc28580f1158f 0x67c18e8a870ade 0x9ac24f87091d3a 0x1e822b7c4df06ca)) (q (w 0xcbc4cc87a18bb2 0x28143d0499989be 0x20943c689990fa6 0x1e8626f849f0d3a) (w 0x49c0a180c71d29 0x122469180771d7a 0x28146b885d901ce 0x20643c68781141a))) (q (q (w 0xac424f869d104a 0x3c464d47d38662 0x121c69149998a16 0x283473a848786c6) (w 0xcc434e88190fd6 0x2a1c1688918950f 0x15bc35987a10fa6 0xaa402e836504d6)) (q (w 0x336434983168adf 0x198c45d88ed0d5e 0x35aa349c70912da 0x210a3e9ca2d19fe) (w 0x28b46b587d3075e 0x22ee74e870909be 0x1a4c369826b0906 0xaa402e836504d6)))) (q (q (q (w 0x1acc31346938ade 0xaa402e836504d6 0x2ef2359c6930ade 0x1d7c46a81450452) (w 0x18345da86ab074e 0x24ec49b860b06c6 0x1fac40d87e30ab2 0x20844068819141a)) (q (w 0x1a7419583350596 0x28342438ec08c1b 0x183434e88190fd6 0x121c1658932890f) (w 0x9ac2b786930d66 0x1f4a02ec35700ba 0x192451688bb12de 0x137c02e89a70e12))) (q (q (w 0x17613584830552 0xaa6220844b001d 0x120c243c5c31d91 0x396202ec26b00ba) (w 0x121c2c4456f8a36 0x9ac241894d0b26 0x164e02e849f132a 0x198c306c6f71741)) (q (w 0x127c4ca826b1372 0x164c1b2805d11ae 0x220475d86ee8d27 0x259c1588e9b1ae2) (w 0x1e342c9805d11ae 0x1aac16589348d57 0x22ec4d9869d104a 0x127c4ca86930da6))))) (q (q (q (q (w 0x1a4e02e848304d6 0x9ac34982d11235 0x120c135848700ba 0x198c36988ba890f) (w 0x120c2c98ed106ca 0x235c24f899504d6 0x203a02ec48700ba 0x3ab2135ce931556)) (q (w 0x11646f4448792ba 0x389c42e821d00e6 0x16cc4678181031a 0x1a4e75d887c8b27) (w 0x3cc10e8e1b0569 0x257c0f6843b1c2e 0x2684347878d06ca 0x20943c08c63051e))) (q (q (w 0x121c48b89930d3a 0x3ab402e849f00ee 0x2174763821c83db 0x233c0c0818d1c4e) (w 0x8340798df88877 0x2f74759826d0e4e 0x1dc0f687790876 0x3ab44cb895f0b76)) (q (w 0x17463189a10f1a 0x227c54080c91d86 0xa940e3879d13b2 0x1a744128781051e) (w 0x127c48b848705fa 0x7b624f8ead05ea 0xa3c4a28ebb113d 0x20943c68487119e)))) (q (q (q (w 0x7b443e89170d3a 0x127c75682f5093e 0xdb42c9889e83db 0x11fc198899918c6) (w 0x1e7402e849f0d36 0xbf43698a0d0f02 0xbd4349889e85eb 0x7b416589311332)) (q (w 0x3ab424388cf122e 0x127c34e8819104a 0x396a0f6cead05a2 0x14d40f4864f0c9a) (w 0xed40f98a8d07a2 0x1dc10e858d04d6 0x35e447d859b05c2 0x7b602e849f03da))) (q (q (w 0x120c76b858911e5 0xac416d426b83da 0xb8613583650d36 0xbd6135831903d9) (w 0x3a4218cc60d1215 0x23c40fc80630206 0x11a41c78af90f76 0x342433a867f08d6)) (q (w 0x40e26f858d178e 0x2f8443780390f49 0xd5c48088fd120a 0x283408180dd018e) (w 0x206417082f50632 0x1a74412878104d6 0x40e477805d03da 0xac04980d10f95)))))))) (q (q (q (q (q (q (q (w 0x2f6444b819f14aa 0x163403b85bb12b2 0x34e402e84df121e 0x183416589290d3a) (w 0x7b4241830f0b12 0x2eac331402b8206 0x7b402e86d30c1a 0xdb43588a7c8127)) (q (w 0x604212831d0a6e 0x3a745168e4d1ad6 0x7b426f84830e12 0xd9402e85bb0126) (w 0x2a0417d876284d7 0x31b436d80c704a6 0x121424481270ba6 0x35c43e185d901ce))) (q (q (w 0x2834412878d051e 0x1a7440c89990662 0x205407e8e9885c3 0x224c0cf8e2701a2) (w 0x1e844cc82e1116e 0x1dc2c6809304d6 0x209440c879d0b76 0x137c2bd849f0d3a)) (q (w 0xd9408181ed00ba 0x1094421426b8056 0x1c2474e8a2d1ad6 0x16ec70f42e189be) (w 0x1ffa17ac67f0cea 0x11ac17a887912c2 0x1b52187c5bb178e 0x24cc3ff865f0072)))) (q (q (q (w 0x28341b2893b126e 0x1a7441288190f02 0x34406e82cb121a 0xb84313830f018e) (w 0x9ac2dd858d0126 0xd5c081802b06ca 0x7b426f805d0906 0x357c3648d3e8057)) (q (w 0x137c3848e9d145a 0xaba081cd09071e 0x2622135c6cf180e 0x9ac459887903ee) (w 0x19fc234838f0206 0x342433a867b0d06 0x17424180e11452 0x40e0f6802b09be))) (q (q (w 0x21e40e08e19062d 0x19ec33f82f5071e 0x16ec5e38d090cea 0xac168810283ef) (w 0x4841c28bc48057 0x29b442c887901a2 0x16344598d190e12 0x24c170410389be)) (q (w 0x40c2cd84831d56 0x24e02e81ed0056 0x63443185a310bd 0xa3c72882fd1622) (w 0x2fcc1658bf50662 0x162430684571c8e 0x3740498e9f17e2 0x120c08181f7018e))))) (q (q (q (q (w 0x7b401584df00ba 0x24c16881028127 0xae02e81ed0056 0x22d2049c0b10445) (w 0x3974756410383b6 0xac02e85ad1676 0x2cec0a08eac8243 0xa8c015805d0b5a)) (q (w 0x6445aa402b8242 0x2ac4308405d85fa 0x242c19888f08243 0x1ab419d86d88283) (w 0x84417782a483db 0x7ac58787610396 0x237415a80f318b6 0xa3c3c687811602))) (q (q (w 0x7de0838a4a83d7 0x9ae1d885bb0b29 0x253a170c81d0d39 0x1b5a17ac91d19e2) (w 0x33341c1430f94b6 0x15c42fa84f0862f 0x35a4240867f08d2 0x18cc0594319872a)) (q (w 0x84e10983db0896 0x2ca445688c30079 0xcbc478431d92ae 0x150a21dc18b06da) (w 0xec448d447f8a02 0x140616c88ee890f 0x1314111458985a6 0x164e1ab87210f66)))) (q (q (q (w 0x20dc36b863719e1 0x1d1c3bb8781141a 0x174e352828f054e 0x23f45aa855b0f99) (w 0x33c45c781470bbe 0x2c3a2ecc6a5160a 0x35c43e18c6f007e 0x20dc415878d141a)) (q (w 0x174c06480cb0bb2 0x241435289a511fe 0x23ec37e870f1216 0xb641ab890910de) (w 0x162414788c30d3e 0x5046c988fa8bb3 0x144c26885508c1b 0x120432984788c23))) (q (q (w 0x193628e8e5e8c67 0x1762329c3950c65 0xb3434f82d90c1a 0x176616682d911e2) (w 0x1b0c0e385df1aed 0x1e5454789ef054a 0xa3c461819106e6 0x21ea306c69b14ca)) (q (w 0x31c4f58a83128a 0x62c21d8b110f26 0x13042658869065e 0x84000443b851e) (w 0x1c7c02e8b110d52 0x21bc4488191065e 0x1834139826f1202 0x230c16682d90876)))))) (q (q (q (q (q (w 0xb64482855f051e 0xb342c488f11212 0x62ec82d90d3e 0x1e542f089ef0d85) (w 0x241421d8c0311fa 0x230c16980011212 0x162416c82cd11e2 0x2cf448540018bb2)) (q (w 0x222a21dc1910996 0xc7421d8869007a 0x23c400086350df6 0x230c16682d905ae) (w 0xb12000c5d90b12 0x231c4d5431d820e 0x794697443b933e 0x19cc49c460d8682))) (q (q (w 0x1a4e37b87888cc7 0x1ac422a8d2d1c6d 0x134c2a7846909a6 0x190e408864289a7) (w 0x1a1234fc2fd17bd 0x2502355c1c3038a 0x1ace4ac88af13ae 0x124a364c50f09a5)) (q (w 0x14546d446d58756 0x15cc11e87f48ddf 0x1b5628a86d48ec7 0x16623bcc51519ed) (w 0x166634a84930cfe 0x35ea15fc383057d 0x1a440de47898a2a 0x1b245c68d44837b)))) (q (q (q (w 0x1e8638681af0ef2 0x14ca3d2c6711819 0x1ece24a8499096e 0xa0a1ddc4d90775) (w 0x1f362cb8ad50962 0x1f4e089810d0705 0x3be2f485e101dd 0x1c622f4cc5d0ed5)) (q (w 0x1b4636886cf0d5e 0x1a242ad85ab0b1d 0x207603988509023 0x210e1cd84dd08f1) (w 0x19ec3518d05092d 0x1a0c65348798ce2 0xe141c38492916b 0x23562798b7e9177))) (q (q (w 0x1d4c4188d4318e5 0x25766508792926f 0x15d24b0c2fd0079 0xbfc01e45758b56) (w 0x1b04353813e92cf 0xaaa09fc4cb1896 0x34b4063867f1632 0x1afc26085df0276)) (q (w 0x16524b6c3950d82 0x1a541d881c1038a 0x148457a49899196 0x169418b49d78a4e) (w 0xec434a8ddf0792 0x16960158914862f 0x1daa1bec5bd06f9 0x7045d147ab8f56))))) (q (q (q (q (w 0xb643dd4a55838a 0x296e009800d002e 0xfc0588021161d 0x296e52d88e494fb) (w 0x2a1e34386f30c5d 0x1abc355c4670d55 0x1a9446686d69563 0x22dc53382ae961f)) (q (w 0x70c17682ff060a 0x145c6ce4b19837e 0xcc418e87fe9653 0x340e18017064a) (w 0x1eea18ec1c10026 0x3400b8b2b8b76 0x250c4594ba18026 0x24dc31f838b0862))) (q (q (w 0xfd46ba49438bc2 0x334c19583350d7e 0x2eac58786a5160a 0x283440689430fba) (w 0x206c40c882113de 0x2c64738869d0f7a 0x3400b8ba11312 0x236c46281bf0026)) (q (w 0xcc41878dd69287 0x834165826d0ffe 0x2eac45986a500ee 0x5c58c8e711ca6) (w 0x7040df8013001a 0x38c2187c9430b36 0xcdc3ff888f0d2e 0x70c00b83250662)))) (q (q (q (w 0x70e0e08013001a 0x1f2a4a1c30f11ad 0x4c0068017061e 0x9ac3dd430f91ae) (w 0x23a401587f70d2a 0x7140e08609061e 0x235c009800d002e 0x29561d88a54861f)) (q (w 0x2e3c25185eb145d 0x27bc3de836b0d7e 0x209440d8e710f3a 0x1a7458c85090a0a) (w 0x236c46281bf16fe 0x1a9446b81c31286 0x5c009802b11d2 0x36ec46744a3801a))) (q (q (w 0x1e4c0938a0d033e 0xdac44780e7018e 0xbfc4b488bd0e8e 0x834168826d102a) (w 0x23a40e081bf00ee 0x3400b80130056 0x29544658ba10f76 0x70c00680170026)) (q (w 0x166c25141c391ae 0x1a5c0e187fe8947 0x3400b84a30b22 0x232c0e281c10026) (w 0x1b0a0e1c8d714aa 0x1642251c4810982 0x70c3ea868f1656 0x7140e088d7061e))))))) (q (q (q (q (q (q (w 0x4c00680170f96 0x22cc2e387dc8387 0x19a44b687bd171e 0x31c0708815054e) (w 0xc3e009800d002e 0x4c45ec2d10f75 0x1b0a46bc00d002e 0x23842f08d0f161a)) (q (w 0x20bc3de88b30b8e 0x27bc18788d7102a 0x209440d87810fc6 0x6fc2cd869d1632) (w 0x5c3e5802b11d2 0x1eea187c013001a 0x15ec2418db500ee 0x3400b80130386))) (q (q (w 0x233c2708160905f 0x6040c6819310da 0xa1441d8817010e 0x22cc03b820d04da) (w 0x70410a88d7063e 0x17843ee8b190442 0x1f8c417838b18d2 0x393c3e5869d1036)) (q (w 0xac47481c30af6 0x7140df8ae70f7a 0x886009800d002e 0xa3c45982cb0ffd) (w 0xc7e009800d002e 0x882417c8bd116d 0xc7c1534221861e 0xc7e34e88250f02)))) (q (q (q (w 0x38457388151c9e 0xc3c11080c71632 0x70c2bd81c5037e 0x5c3e5802b11d2) (w 0x88652d8013001a 0xc3e1c585650945 0x119400383a50ed1 0x231435d84ab016a)) (q (w 0x1e3f5855911b6 0x282c1368add1135 0x2c142e387d5041a 0x1dc2f580070fba) (w 0xc3c45989371a1e 0x6fc1478afb0396 0x1e043ce8b190382 0x206c4f787e3104a))) (q (q (w 0x1fdc2cf869d1032 0x1e0098017001a 0x1c3ff82cb0f75 0x31c0098017001a) (w 0x1e2cf8b19063e 0x25844478a13188d 0xfa461283ab11da 0x2a0c5e384d7119e)) (q (w 0x372c00d8dc708ce 0x3400b80130fee 0x1a6454087fe863f 0xe96009800d002e) (w 0x3400b83ab1605 0x338c46744658026 0x46408b84e3014a 0xc28a8529083e))))) (q (q (q (q (w 0xfa418e849909e6 0x1ac447684650926 0x31c1d286ab1562 0x22400d82fd063e) (w 0x1c4748dc71b96 0x70c10d82150b3e 0x343fb84670f96 0x1eea001c013002e)) (q (w 0x6fc00188d31d9a 0x4c0068017038a 0x4c0068017105e 0x2e2a001ca5b0442) (w 0x1c44536400789ba 0xb543dd411989ba 0x4c00b8003037f 0x1784709400d801a))) (q (q (w 0x5e19d8c7c8027 0x70e2c28ce50b05 0x20e20e2c4e10901 0x14546ce42158346) (w 0x8862e486a08437 0x375a18ec4d10aa5 0xc7e35283311636 0xcee26e84d107d1)) (q (w 0x124a1d2c4d11a59 0x3415f43e98d16 0x16843058b0e857f 0x1a5434888050faa) (w 0xe141f489770926 0xafc3e7800d070e 0x20fc2d0875287d3 0x1a544ef8977100a)))) (q (q (q (w 0x2e9440a44658d16 0x3644422878d1ae2 0x126407381070ffe 0x13cc28b87d508ca) (w 0xe0c15f87cf07d2 0xafe0068387070a 0x341c383850931 0x2c3c6e587ce87d3)) (q (w 0x20143ea85a10c16 0x1a2c34a869112ee 0x6443738a1307d2 0xf9c15f81e90316) (w 0x120c00683dd07c2 0x1ffc19887d4857f 0x226a1f4c6990d22 0xcc419b87ff18a2))) (q (q (w 0x341c383850faa 0x1272251c2bf07d2 0x62c44d8a130a56 0x2ca40f4449d8906) (w 0xafc1f484a3093a 0xf741f0838507ce 0x205215fc00d070e 0x372c5d2801b05fa)) (q (w 0x126408d847c893b 0x341c383850706 0xbfc6c744a38d22 0x115c55e44ab851e) (w 0xdc413a88170f76 0xe141c18c9b0f26 0x128c3ea82bf001a 0x40408385330ffe)))))) (q (q (q (q (q (w 0xe1c1c2849901ce 0x341f383e10946 0x12741b6453389e6 0x348c422849d8f3a) (w 0x1a5423288050f9e 0xafc1c184f30a66 0x119600684a30faa 0x1f3c0da849d1049)) (q (w 0xe0c2d0860b161e 0x128c3ea800d057e 0x6d434588f6836b 0x119445d8695100a) (w 0x341f383e107ba 0xcdc5098498836b 0x128c3ea81b507d2 0x120c0068387070a))) (q (q (w 0x6d40df8c2a836b 0x341ee83e707c2 0x6fe2db8cc6836b 0x29e215fc0c71725) (w 0x7245e443e989f6 0x1fa2184cb590612 0x18fc0e486a7099a 0x34cc59f8b8f0d86)) (q (w 0x20843f189ef101a 0x1a7418585e11036 0x341c38cc088cb 0xf3c03a845c893b) (w 0xac42044a38792 0x18d425185c912ee 0x6d464383850706 0x341ee83e107ce)))) (q (q (q (w 0x25da251c49d0f76 0x170c2e487bd08ca 0xf2c1e784310b36 0x13843e7801b00ee) (w 0xde423e84a312c6 0x1eec1c383850706 0xf3a00dc00d093a 0x6c40285bb00ee)) (q (w 0x1eec00683850706 0x6c45e88148037 0xde614c881e8037 0x2e0a0dfc689037d) (w 0x313c53c44658476 0x133426282f9061a 0x14740cf801085f3 0x12760d78a32861b))) (q (q (w 0x24e2251c6f709a5 0xf32299c3c91c4a 0x8fc1fd81dd0052 0x1db21e6c9390ae2) (w 0x11f22b2cbc30bba 0x1c8c1c446ab81be 0x19cc24b8d9f01f6 0xbe45c746bb8cfe)) (q (w 0x178435287b10822 0x2064506881b13de 0x348a17cc821101a 0x31841b44411941a) (w 0x20943ce8559045e 0x38221b4c8190fd6 0x3382391c6ff09c2 0x3822117c559045e))))) (q (q (q (q (w 0x3c00d47538dfa 0xb9400c8769990a 0x155c28887bd8892 0x1f2e37e8553108e) (w 0x30023e7c05f1d2d 0x30c23fbca8f13de 0x27e23ffc44708a2 0x3434350480594e6)) (q (w 0x280433a867b0802 0x29a40bc47b0902 0xd4733481f811a 0x35a41ca83d4905f) (w 0x28c0688eca9073 0x5aa41fc19b024e 0xbfc5aa48418a46 0x25045f4828f10db))) (q (q (w 0x226e13889c4911f 0x22ee48582d913a5 0x11f245ec8371711 0x2fcc44648c58062) (w 0x22364ea89cf135a 0x1a742cd83d717e5 0x234c0eb890a91a7 0x20bc26087f71036)) (q (w 0x75e0e38029006a 0x18c1d987c7079d 0xc41ca88570faa 0x2502469c8bb1b86) (w 0x215c53787d51916 0x31c23381c714ee 0x275246bcdc30062 0x1f3444584e90616)))) (q (q (q (w 0x322c3ea80b901aa 0xaac53789410d32 0xaae063846711da 0x234c412878111ad) (w 0x1460288cc68f9b 0x234e27584d9001d 0x235e34a83b716e5 0x11ea462c4671189)) (q (w 0x392434e48db89a2 0x3143ea48e19496 0x125424b83b30cee 0x2382474c4b1096a) (w 0x15642b587e31036 0x71c52589b91c92 0x209c1c589ad08ce 0x9a43184035806a))) (q (q (w 0x1f3401a88ba91c3 0x12c405c8978806b 0x80461887d504d6 0x11042258029008a) (w 0xec462983c9079e 0x2fcc724869515d2 0xaac53b40b98b36 0x11e434e88250f02)) (q (w 0x119c0e388c508fa 0x1f3448580350172 0x137470140359176 0x806234847c8173) (w 0x1c02135c4e11a4d 0x223472484c110b2 0x19a40ea81d30d82 0x133c49387e313de))))))))) (q (q (q (q (q (q (q (q (w 0x3c44478bef0f2a 0x71c47688af0d66 0xac4ea830506ca 0x216472441d58562) (w 0x9d443342ab911a 0xaac4638e79139e 0xdcc34e80d10faa 0x1e5440d88371c5e)) (q (w 0x2a3c3c08df70fce 0x249c57d81d70efa 0x7540cf820905a2 0x127c4d080770c4e) (w 0xac4ea8305038e 0x75645d80351322 0x242a155c49f1341 0x1dc48541d583aa))) (q (q (w 0x9960ca82648c4f 0x4bc45782cb111d 0x78411d823d02be 0x3740e38a29124e) (w 0xaaa359c85708d6 0x2754359870189c2 0x2642359c9910056 0x223c493477d8e02)) (q (w 0x268464982d1125a 0x30cc6ac88af093e 0x37401589d511da 0x71c35987d50efa) (w 0xaaa313c6271322 0x74c49382ff03ae 0x264401589d50c4e 0x75444588bb006a)))) (q (q (q (w 0x9ac0d4846483af 0x37424f89a109c2 0x75444581d704d7 0x75645d80351322) (w 0x22ec01a826b1321 0x8cc016808883af 0x1ffc04880ab014a 0x8ce26e84d11862)) (q (w 0x1e9c0ee808d19a9 0x49c06880e10faa 0x1cc119882f1bee 0x64443388af1342) (w 0x75c445818d0306 0x3b120ebc1d50302 0x8f404481e107fa 0x8141688df7107e))) (q (q (w 0x26840388233105e 0x60c0c88867115e 0x7860c0888b031a 0x291c457818710cd) (w 0x8141688df70276 0x49c4d0820903fe 0x78406e8181093e 0x56c5ad816083ff)) (q (w 0xb40e981cf040b 0x6041b2802b03fe 0x78438081e101ba 0x22ec0ea81d7040e) (w 0x2562016c0351322 0xb6485802d05aa 0xd6182818d06e5 0x17320e7c55b0ae9))))) (q (q (q (q (w 0xe5c35541d38762 0x30c425886ba83ab 0x19fc23c8d9b1bce 0xe5401685bf15ce) (w 0x49432a83d283af 0x264424f89d30d42 0x19fc23e857903ae 0x16fc57383950ce6)) (q (w 0x136423d402d805a 0x75e24f88ba824b 0x292c413811f15f9 0x78623383b10b66) (w 0x7fe4458dc913a9 0x15a45ed802307e5 0x81e57d8a6f0ad6 0x7fe17f82fd03fd))) (q (q (w 0xe5c618828304ad 0x371c541847d09ae 0x11ea104c46711da 0x11044138c3111d2) (w 0xf3c1e88a8d072e 0x2f4c41d423388ce 0x182432d826d050a 0x177c11983a10b06)) (q (w 0x275438a830f18e6 0x7fc54080c70412 0x27bc3f58ce7040e 0x20643c687810fc6) (w 0xa3c34e88251036 0x25044e9859f0ab2 0xb6403b89591372 0x271c16a81e10596)))) (q (q (q (w 0x75c4c884670a72 0x242c2e3802d135a 0x249c168890a805b 0x3740e2402d805a) (w 0x75e2708550838b 0x78623580d708f5 0x156c0b4858b1021 0x1b45d883be82d3)) (q (w 0x106436b42078012 0xfc50685931b22 0x13343c980210192 0xdb44368b111b1e) (w 0x1a941478ae3167a 0x133a104c3050662 0x1bfc633423381ce 0x9ae37e8d88847b))) (q (q (w 0x13c2155c2b115b5 0x37921f9c3db07c6 0xeac00744658b82 0xfe457a42838506) (w 0x11ea2b5c4b1083e 0x15d626084cb14ce 0x36422bcc6871b31 0x2bd22c5cbfb15ee)) (q (w 0x49a2c9c451088e 0x26a313c0d900da 0x47450a409b84d2 0x2c9401a42698ef2) (w 0x27845078b568cb7 0x1a2c6ce46ab8d4a 0x1c0626e8af48d67 0x1c5608280fb1029)))))) (q (q (q (q (q (w 0x2ce23bcccf50069 0xa0c24c477d8cfe 0x119c6e38ad50a46 0x1ffe3828b328f9b) (w 0x1e4a088c1110f99 0x380c57a47cd9936 0x20463648b6d1b5e 0x209e222844f15e9)) (q (w 0x154c2ab850f0b25 0x1e242728af48b27 0x13960d5859309aa 0x154c2ab850f104d) (w 0x164c5b687008b27 0x29d22c9c59309a2 0x13042c6478986ca 0x224c48685030d56))) (q (q (w 0x20be0808715020e 0xe841d883631235 0x1a1c5cf829c907f 0x137428d8af490cf) (w 0x2a7c2c9488d8962 0x50c5334593922e 0x210e4218af4911f 0x16a245dc0bf0d09)) (q (w 0x15ac1e445a98bea 0x12522facc530762 0x15ac037806518ca 0xf9a032c3c9079e) (w 0x2bd442b88c581be 0xecc6f388b70896 0xe546e1815300ca 0x17d472a88ef1d8a)))) (q (q (q (w 0x1962cd839502a6 0x1c522fac0771955 0x17d42b588e98b1a 0x392c4778c531496) (w 0x196233806517e2 0x1ec22fac9d71411 0x10b404d48ed85c2 0x24b63d788928137)) (q (w 0x250e38a846703a9 0x10742d2856b092a 0x25b634c8d1692c7 0x2bd24b1c9631d0d) (w 0xfe42688979887e 0xe542ad893893af 0x28062cd8bf113c3 0x249c6e1882f1231))) (q (q (w 0x309406e84951242 0x2bd427882830882 0x24941fc856b116e 0x2fba417c4670a72) (w 0x3444624a2f97f6 0x22dc1d983c108fa 0x20be4b1882f08ce 0x20bc24a81d50e29)) (q (w 0x15ac24f891508ce 0x15ac4eb89168ad7 0x20be1a18b0e8ad7 0x5aa462c3310dad) (w 0x294a4b1c68b0202 0x107435949d78ad6 0x291e69689189467 0x295623489d70bc2))))) (q (q (q (q (w 0x127c48a88e90be9 0x296e23483df13ae 0x214413a87310c8d 0x249c52d891708ae) (w 0x295421885a119f6 0x291e2ce8a468e63 0x1fa2398c7311469 0x191c31f827307ca)) (q (w 0x1f8c3f3880b1066 0x24642f0859d18d2 0x131c23c83950716 0x275c2188911122e) (w 0x279a323c469094e 0x21442f08c6904ea 0x10c469684571232 0x11a4751838b13ae))) (q (q (w 0x275c3238a4713ae 0x27da323c73108d2 0x1cc630587eb141a 0x24341d083310976) (w 0x249c38a896d092a 0x11a41f1850f0d26 0x16942d0857b0c6a 0x25ec67587188d27)) (q (w 0x34f434981530782 0xf7c1b289d71d4a 0x1694358863508d2 0x191c49285011246) (w 0x18f423f813e8c8f 0x1f6c50586c31126 0x208c493826f13de 0x1a743ad883b1036)))) (q (q (q (w 0x132c0c8849f122a 0x246a09fc3051222 0x1c54525838b18d2 0x214440e80690796) (w 0x140c496463d88ce 0x16ec1e8469389e6 0x23bc31f807717ce 0x63c2a187d9101a)) (q (w 0x18f20c7c635087a 0x15ac032818f1a86 0x191c53a418f8d26 0x1b3a31ec91b1242) (w 0x249417686cd0caa 0x18f453a8b7f17be 0x245c44981850686 0x19457a850f0a46))) (q (q (w 0x248c4868a67071e 0x1a6423d8479124e 0x13cc20f86910d16 0x292c24a84990f4a) (w 0x18f623389d711d2 0x248431fc8cd1a45 0x1dc31e83d10b8e 0x123c32ac91b00ca)) (q (w 0x171c477448f8686 0x1060208ce88f4b 0x2bd23ecc7151495 0x16923f4c5230a52) (w 0x202e280892300ca 0x16940a98de71d0d 0x125240ec5011246 0xe842c148e98506))))))) (q (q (q (q (q (q (w 0x16b41318594925b 0x18c434a83b10ab6 0x18c1e545958c5a 0x37c141801b0c5b) (w 0xe5426b88570ad6 0x22dc0a98dc31b8e 0x248428089230b4a 0x35b42d2456b903a)) (q (w 0x2312318c5011246 0x2434198881d93f6 0x39c4f58a0d0c62 0x140449185a5092a) (w 0x1404491880b0976 0x1cac41f44bb89e6 0x202c2d284bb0c63 0x1404491856b1232))) (q (q (w 0x202c31885a48977 0x442318c56b1232 0xcdc4498699116e 0x1a7440c8a0d0db6) (w 0x248c2d284bb1016 0x289436d41118a02 0x44448683310d3a 0x1404491880b0976)) (q (w 0x2f9c39f8c9a8223 0x206448685a50222 0x248c31a880b0d3a 0x330c5f344bb8a02) (w 0x248c31a85a50222 0x1cae25d84f30a02 0x39c15c81e30b31 0x1e3425d84f30e56)))) (q (q (q (w 0x2434198869d104a 0x2f9c1d886091016 0x248c2d286350222 0x2ba45f344bb8a02) (w 0x248c31a85a50222 0x169425d81070a02 0x1392088c5011246 0x245c43888510dee)) (q (w 0x16940c58183030e 0xf3a25dc5011246 0x23bc2dd820d18ea 0x78c25d837104da) (w 0x2a9c412878d0572 0x224c036832f0d3a 0x377c38a8105121a 0x16941d881070202))) (q (q (w 0x249c28089231016 0x1dea272c0e70222 0xad40f38295052e 0x1e34139826f0572) (w 0x12ec553882506e2 0x224c00e832f0d3a 0x41c0808715121a 0x202c2d2891d1222)) (q (w 0x246c0738111124e 0xa5e280892309ca 0x16942338dc70be9 0x249c14b85011246) (w 0x1b468f41118222 0x248c23385a4852f 0x1e842d244bb8a02 0x44448785011246))))) (q (q (q (q (w 0x4043f4849489cb 0x25ec260818e8e57 0x1b64309875f0d46 0x24440f68c1d09ee) (w 0x245c31a856b1232 0x16946e5887109ca 0x23341a185011246 0x202c349872b1126)) (q (w 0x22dc14184e5122e 0x2bd46128927081a 0x140449184bb0b4a 0x7f634c81fc831f) (w 0x169457a818f121a 0x63e28089230976 0x15ac0c786b11d41 0x248c2d28dc70c6a))) (q (q (w 0x123c477418f8a02 0x125424c8699121a 0x12ec2d287d90e2a 0x63c37c89270a06) (w 0x14044918111121e 0xf2a247c4e5122e 0x18f4247806d072e 0x123e28089230b4a)) (q (w 0x2a0c25dc0d11029 0xecc74384e58b1a 0x1694247856b8756 0x249a247c5011246) (w 0x243c0c786f90c62 0x44628089230222 0x248c2d28dc70e55 0x44424788930a02)))) (q (q (q (w 0x63e3488c548223 0x140449184e50b49 0x248c2b585a4891f 0x195447744e58a02) (w 0x123c3d284228ad7 0x24842d28e870c7a 0x140449184e50222 0x1c543d28ccc891f)) (q (w 0x123c22084e5092a 0x248c2d281111242 0x7f42d246318a02 0x7f624785011246) (w 0xd0c27984e50ad5 0x149c49381fd121a 0x123c31885291126 0x7f628089230b4a))) (q (q (w 0x1a542d983171965 0x248c2d288b703fa 0x248424784410a02 0x149c0c741118222) (w 0x119c088418f8c46 0x140449181118b4a 0x128c413854e83fb 0x248c2d28daf0a2e)) (q (w 0x3362247c6f50a02 0x90404444e58dea 0x15544eb85528c63 0x12b405a8e0e8cab) (w 0x12b6385892a816b 0x1fa444983430ad5 0x13cc1c789271246 0x12541e586910d16)))))) (q (q (q (q (q (w 0x1f64082863d0932 0x322c1d9890d00c6 0x2e522b5c4670012 0xcdc5bf463d81be) (w 0x1c5603b88ee8d27 0x1952395ca2f10e1 0x15ac0da473f8e06 0x17d465380df01a2)) (q (w 0x21c20dac94308ce 0x8446258c5d14fe 0x130c36086bd0462 0x186c40087670d4e) (w 0x952118c91d1222 0x8c420985430982 0x27bc1f581270302 0x8c641187db1036))) (q (q (w 0x37c068856b1029 0x7f449282310827 0x288c0dd8253036a 0x1b4c2fa80650e2a) (w 0x28242798bb9122e 0x250c34884990742 0x121c40c87eb08ce 0x250c23386910932)) (q (w 0xe6c209847c836b 0x1a446be81b51232 0x250c2338a090a42 0x24920dac0650d3a) (w 0x28344ef81bb83fa 0x6d449383431032 0x104c0934231921a 0x24946c8890f033a)))) (q (q (q (w 0x13cc118889303fa 0x283448689430e2a 0x6d4493869d1032 0x9b43ac441380ca) (w 0x245c552836b031a 0x20943ce871f060a 0x299c6ac44878d3a 0x121e027848710e2)) (q (w 0x3744097819f09e1 0x3140938ca708f6 0x2cf22b5c67701a2 0x13040c0819517f6) (w 0x205406f8d3d024e 0x1ae435284870ad6 0x1c5453a81bb0662 0x1940da8927121a))) (q (q (w 0x119c2098497092a 0x1c442c944879286 0x2aba2b5c917121e 0x229c5cb459381ba) (w 0x1cac5f7892505da 0x245c2b5859310e2 0x121c44982310a06 0x1a7420984970ce2)) (q (w 0x250c38a8467121a 0x18d40da892700ca 0x13cc03286928463 0x121e164890e8827) (w 0x2a12209c413124d 0x1d6a2b5c87114ce 0x224c2b583050996 0x121c03287150826))))) (q (q (q (q (w 0xdec4a181fd124a 0x104e0da89270462 0x21c45fd818317bd 0x245c52685931126) (w 0x7f449284870826 0x1c5423382310d32 0x6d449380651286 0x164c3958a8a83fb)) (q (w 0x8c603289430e2a 0x8c448b850316fd 0x6d44938065066e 0x14640cf86548463) (w 0x224c2b5813f122e 0x1c541b287130462 0x6d4032869b1286 0x29d435c81fd1242))) (q (q (w 0x1db2032ca530376 0x80c25f413f84a6 0x136470541b588f2 0x80e35a8db683fb) (w 0x1bac4d8826715d9 0x6ac2a842318d5e 0x104e37a823084cf 0x31ca243c4d10e01)) (q (w 0x3ae22b5c7e313de 0xd8a2fac063076a 0x3ba1b1ce150fde 0x1b0436186650082) (w 0x1e343c089ef0fd6 0x209440d88190192 0xa3c2d0869d1502 0x1edc205461b8616)))) (q (q (q (w 0xccc19487248817 0x11c62388aca8653 0x1f7206bc0d7055d 0x13a436746938036) (w 0x1c062858bb28d7b 0x1c9642e8187113d 0x102a3acc39b0ae1 0x101c204840307fa)) (q (w 0xdfc1c0886087fb 0x186440087670422 0x93431d83f5045a 0x33c461f84190952) (w 0x1b5c1b5869d160a 0x1e5440d88370db2 0x1ddc5478781141a 0xe0617f86a50d72))) (q (q (w 0x18dc20c84a915d5 0xdac36c86d7049a 0x206450688250f3a 0x33c41fa86b9187e) (w 0x27bc17f8b050d4a 0x4dc062424d9036 0xe0c57c846b01a2 0x1ff2201c397071e)) (q (w 0x1a945828635141e 0x19e4527890b0e26 0xf1c0be89f30b1e 0xb3409384c10576) (w 0x278c28e8dd31212 0x15ec1b28bc7033e 0xeb420681f90d2e 0x35fc16388ef05fa)))))))) (q (q (q (q (q (q (w 0x39b401a41f183e2 0x35fc1f9884f0b9a 0x50c1d689090902 0x34406f83e08577) (w 0x2d1c03683e0878f 0x2244544886f024e 0x1f1c1e44409878e 0xfcc3cb843f1546)) (q (w 0x120420481430576 0xac44883ad078e 0xb344838ae911f2 0x134426e8af88577) (w 0x12a62408ead0813 0x21bc0938b471821 0x18665f088911512 0xe5c1c1829f0805))) (q (q (w 0x100e5f088910952 0x213c67a8d191105 0xaec6bf8305072a 0x24244488be10c32) (w 0x241c57488f90056 0x17d2254c905059a 0x22442ff84a9012a 0x23bc17f8936812b)) (q (w 0x23f468c82c70bc2 0x17d6482838b072a 0x1a7447e80131041 0xf3c218859b0b5a) (w 0x241467a85f50796 0x3ab2009c2cd120e 0x3994031801310b2 0x23e40158909076a)))) (q (q (q (w 0x100c166890715d2 0xb3447c8907012a 0xd94001889115d2 0x25610381dc8027) (w 0xf3a2fac19f0c21 0xe141c186930b66 0xe3c22583d28c6f 0x38e40ca83188c77)) (q (w 0x77406f806d1226 0x15c4202823f1272 0x16b473883950c66 0x1f447343198ab6) (w 0x89c3a881f1029e 0x89441b83350656 0x4a409a8b0515ca 0x63406284c11216))) (q (q (w 0x1eec23d8c7f0dfe 0x1a0433f8607109e 0x35fc0a183970b66 0x12a46af86210882) (w 0x18641ed83e30576 0x7e417f840317c2 0x23bc47c890703ea 0xb2c48080130632)) (q (w 0x1a5c57482cd058e 0xd5c07f81630d72 0x5a2009c3650006 0x97458a40ff8b56) (w 0x1afa09ac23d1aca 0x5a6181836b045a 0x7c626884dd11ed 0x23fa0fac1831535))))) (q (q (q (q (w 0x137c10e41f99c8a 0x3fe2bd80fe843b 0x258a116c5110945 0x694150423d8a46) (w 0xaee26e8de284bb 0x2012163c5c31675 0x351c4d243038e0e 0x100e20f8a328633)) (q (w 0x9f2251c5d10edd 0xb1c764427d8e16 0x7060e08316858f 0xbe218bc3050cb5) (w 0x316409042f98b46 0x228c2cf88a08243 0x26dc2cf89aa8953 0x81411d81608c33))) (q (q (w 0x21c102423b8f4e 0x1c440d78d34810f 0xbd62e782f48cb7 0x27022d4c3910b51) (w 0x29b233cc6ff0d6a 0x1a5e0d7865b0962 0x10ba35fcabb0c0d 0x1bfc55b470b888a)) (q (w 0x1dbe3e68be28ebf 0x203a3cbc6a516ad 0x29123d0c0fb020a 0x1e9634a855b0b5a) (w 0x2e623a9c4e10ea5 0x111438947a78e12 0x19723dbc8470aa2 0x166c2ef8a0d180a)))) (q (q (q (w 0xdb45528b170f26 0x354555465d8d4a 0x28f425b8dc88f8f 0x1c1c27388470aa6) (w 0x1f364c2802b136a 0x151c269843f1479 0x26d43838d950f9a 0x23fa2a3c9850056)) (q (w 0x55c64b86710442 0x139c38385470aae 0x8864c2802b136a 0x11ec18186750ffd) (w 0x261401589b50442 0x1c02110cdcb09ce 0xac48444e7866e 0xc76289831c8a8f))) (q (q (w 0x1552380c5c51b59 0x21123e6c55307f2 0x117c462849912ca 0x1f66198866d0cce) (w 0x35523eec28f1621 0x13846d847e989c2 0x1ff62708d4c8fdf 0x4c609884d5097d)) (q (w 0x22fa1d2c4690749 0x187c43344d599ce 0x149437548018df6 0x127c4cf46eb8d6a) (w 0x2bec1838a6e900b 0x39c41ca83cc860f 0x20144e843cd8ab6 0x11a42688a28900b)))))) (q (q (q (q (w 0x137407082549017 0x203e1928dea84ab 0x1ca409b812f18fd 0xd0c4fe472988d6) (w 0x21861d783d0907f 0x219e2cf85591a9d 0x2452441c4550ebd 0x1952453c49f00ca)) (q (w 0x22fe37f80b91c82 0x2bd41c78af311dd 0x233648b85110a36 0x1bb44138b130269) (w 0x1bfc45b861f0cf2 0x392c38a88c6826b 0x1624491859b026a 0x243c54f873e826b))) (q (q (w 0x3b144774715922e 0xb8436185e11232 0x1bfc49084c113ae 0x245c2c489230caa) (w 0x209e37f8a2c8e7f 0x214245bc2750069 0x20943ce88b71aa6 0x229c48b48c78d3a)) (q (w 0x244e2d88daa914f 0xbce17982951b1d 0x120248bc4e10f95 0x1bc1e9439d873a) (w 0x1cc143406f8732 0xfec04a42878766 0x349449c8533047e 0xcc46f54095839e)))) (q (q (q (w 0x14ce1588a8a839f 0x365c1098af303b9 0x84e2df8d9b0722 0x1952495c0d91c0d) (w 0x11542a849378332 0x140445389229287 0x2bd42438138914f 0xf362d683cc8273)) (q (w 0x229a4b1c2451751 0x63c24748bf917e 0x4d439589250b4a 0x67c46681a91126) (w 0x24342808923117e 0x4d645385390a66 0x142c4928bfb0edd 0x19448a85a501e2))) (q (q (w 0x6040cf81a91126 0x248c29988a7121a 0x243c09a89270a02 0x277c2798942891f) (w 0xdb42608793141a 0x243419888a7167a 0x2fec09a89270a66 0x20425d81268edf)) (q (w 0x18442a88af502e6 0x24404688a7090e 0x116c6058071169e 0x60c0c6889310a2) (w 0x20643888a70ede 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9482761497892609032257),(1,1573027),(2,138554573168781),(3,140752589529248),(6,163),(7,119860593524869),(8,8191286701821508419719),(9,1040432129907859521),(10,119860593524871),(11,1720444884026351671),(12,119860593524883),(13,80273342496881),(21,16979533911),(22,139654150996065),(26,11806479192864883712017),(30,4685909879624235917343),(32,886458763716739102561779728391),(36,127557309071495),(38,6494006103054195196039),(40,609136625549358428175966994583),(46,29318849481636657039179805),(50,14429880372),(52,114362498031749),(55,1044961021591363717),(64,596741506833156109438743486516),(67,41875144485144063923347094947568451728),(69,389327891109150983242244042177918649106438),(73,126113435359428612),(74,2810232856133857735116150890026092585075245224),(76,77078356160951919358484642),(77,131402243891334),(89,8892402627796626940069),(90,262472003489930288054682533909),(91,15827698258648691277843),(92,1153054010859167904),(96,100067639189659),(97,116010960257179),(105,968373436358566035),(107,846776247694688403),(109,1491011),(114,99517077823622),(119,51177813418727112107920468847133605894),(122,51509329287318229683920250671667920900),(124,100616589467780),(127,1121527164602982526),(129,1062975421308903557),(132,100615985537171),(135,999917328669073543),(136,139100301500468),(140,1085491219013312672),(144,520010609877152226476819235011253307211807),(146,120410617389204),(149,1753254225954763819422961832527388271059811970501207703556),(152,75566165760667020611018909),(154,1148550408210751540),(156,68010268689589598663475252),(157,15369732244),(159,14905469169393964777511),(160,1144014372185055295),(162,32038674285319895036256262),(164,36573843384974869593858077),(168,703187724824897537175839735820),(169,15369732311),(179,1148557009912447198),(180,114859759342613973703311405),(181,1108007568822427798),(182,62870636590030026458628232),(196,711654512695975969),(199,1148557009375387855),(203,62870636630566821956829329),(218,5071152112789361013403091452731526),(219,1148557009375518910),(220,1148550411231920335),(221,12080611380),(222,1148541614467727558),(223,75264155684695099590377606),(224,8560329699926749085863),(225,886463599641382996314285588558),(226,15101100189),(230,1315106069726666756),(231,96718751479049958212427805),(233,1085494518890553540),(234,1720453),(235,1013431975908999325),(238,810742502202318980),(239,108313439436965),(240,14765432979),(244,1008926177124515936),(245,589386673847065438610858665177499052711982),(246,1720444882952609847),(248,1117016417478754424),(250,38388006850631808615440413),(251,127008023134391),(252,1080990365681393769),(253,819750800968704134),(254,8080394567646874599564),(255,9371891814639795150901),(256,14698446996),(257,633902378211994207992644591822),(258,5111711971772587458231506138464396),(259,69218899316263053487014021),(260,314474552821352054828417941533),(263,77077323039681759478710324),(264,1769972931565568044),(265,76775681912126304075489460),(266,9445746393866908999839),(268,945894393560867997995703713830),(269,1108009217821368518),(270,139103053660256),(271,14647106643980540108804),(272,1139537164662710374),(273,126112335646474244),(274,102266259734690),(278,140204712927451),(279,886461786031288140784654999584),(280,77380661434359819607441570),(281,45639348037428051154559005),(285,5111711971772587440219856609452180),(286,136903896260767),(293,995408230879887496),(294,933445177628094913627862581301),(296,1396146124410445839),(298,15101173941),(299,1085495067438268552),(300,128452426897000134244352014),(301,14429618309),(302,990895282651799685),(303,4868293345967529398097962876371080),(304,105014636109975),(306,999920074226901139),(307,8302034753246813462673),(308,140752589611215),(309,140204444541153),(316,837766848812695697),(318,626470506366834265832541364386),(319,9408979024647776305248),(321,981902929958592674),(323,7932996257091933094033),(324,2150098845719558045365482201071620),(325,13909417040410885677094),(328,1387141674538803220),(329,51177428023221085793878941840464576518),(331,116009349562505),(334,9187550532977523703905),(336,8117414157133615865989),(340,132505782591621),(341,16711606324),(342,77380587629366377950445736),(345,8191250673024489439367),(349,140752589668557),(351,13154099221),(353,76473745681695617137934504),(355,1139538264443240617),(366,124826092160020613624643610),(367,7084410015749225414812),(368,25569468520),(370,123709689569415),(371,14765711541),(377,37781330218942360132517910),(378,14020390286112150470763),(380,7646782895130054720405976321114141),(385,1139547611030364308),(387,6247244621162348395399592877989894),(388,114859316620751259287593005),(390,1013423726283423879),(391,114853413662641073013882917),(393,1139514621251829917),(394,9445872513898734166197),(395,37782916774043986040168465),(396,38388006967746290789048373),(397,1842008532686258180),(398,1153045214363123871),(399,7748821399743546596133909719121975),(400,1135012671898681500),(401,26296534923593984560586772),(404,14352044306644888551455),(413,123709890871459),(414,1720444882952609823),(418,118479379190005248588890142),(419,1013402285940146206),(420,77075773310498890396647488),(421,1720444882952806462),(423,860288145685758111),(424,1148522920622260386),(426,633902378359595182179548192902),(427,67),(429,42374274431837276079937585243319869602),(430,864796144030818462),(431,1044949475913965713),(432,1144019871287656606),(433,314470925933374897526839713823),(435,108505778346419773397311553),(436,933438225492970886117168898080),(439,115462479855749),(442,1071984270166909094),(443,1157531217173840008),(444,9408965501757622247605),(445,14899929271),(446,616566985794377865346520776836),(448,765085332285368784425711026229),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(454,32039854985043497856811012),(457,127557107327109),(461,125908712800453),(462,120960037585029),(466,15369773275),(468,1468220762757849094),(476,122060220784775),(477,140202430685341),(478,8523395679379461947524),(479,1035945575865442438),(483,113810326331526),(486,76171182113334439884259496),(490,70126147096801536703266948),(491,1085495068646211720),(492,15053020595190753755202),(494,923326993851793540),(496,932334193106534532),(498,1711436585125814331),(499,986377388634980484),(500,17614238573117501033245926504272347180),(503,999917325514866823),(505,1135030266232430748),(510,8449626711986783191181),(511,1013430876867518624),(513,136903627776207),(516,123709890871464),(517,4787215711312213236697871265726632),(519,13208337187768711651407),(520,15237582624166085640254),(521,77078356160951921304895650),(523,26296534901074886576562205),(525,262472305979671133941301526556),(529,127557309087879),(539,864795044384989340),(541,9298244455434923311200),(561,103670074928323276749135894),(562,136904567292102),(568,9076816019291618295955),(575,106389051208812818512216095),(579,1013431426019131444),(581,119687567288493311217205314),(583,1085473075393470516),(586,122060220711062),(589,140202162249863),(590,1148541614937571521),(593,33854018585804027250196524),(596,8486529181490973843486),(597,37781330218940160975044630),(598,9335137989766461898914),(606,1148544913941799047),(612,77078245444448234050519202),(615,19647258425752038611853334),(617,1153060607929073883),(618,3456759802611396243640586916833859183545827332),(625,314465182133603519358027694100),(626,140204713058509),(627,38387453448309597328900127),(631,37480722203630075017445425),(635,1720444883154198590),(640,16711581748),(663,139104395993298),(664,1144037465621446814),(665,1499188),(666,1071984270166769830),(669,1148557009912176828),(675,92367299223639),(678,17614238560735380151424580822902341649),(686,15436906723),(690,8195039304452853096163089016373292),(693,126035128867289459990233148),(695,9408920465212465315952),(698,945824647734861876),(700,140754603155685),(707,77078319244940828349309135),(708,2039860),(709,445705566935737865860366737463),(710,1802373),(713,123705595445384),(714,9372026984762030350542),(715,1108003719121903763),(716,8781690632659889864870),(722,1139528365549494324),(723,129757876101346),(724,132506655170765),(727,127008962322565),(732,77380587588826833874542796),(742,1085494518890414276),(745,2576175538828136249009048058765332),(747,1148550411634393254),(748,9482761497892474323009),(749,1085493419378786500),(750,14093884491595489198127),(756,980563363679048018061489979436),(759,2271899778577775274351287710793772),(760,59847953106111429574983815),(762,123709756670111),(764,77380661380295180246335647),(765,633898146676441616215547707565),(767,132506654990502),(769,1080994217999302828),(770,1135039063399170220),(771,633901471333153050184327495884),(774,314473646274736963223181254703),(775,108203030288100962167349295),(780,9298194966416557285481),(781,2535600816101920712779843645120541),(782,311994441502579288907440308268),(787,87971467542661),(789,1153045214430625941),(790,114362498449543),(791,633902378470275652120437309614),(792,918838238302544004),(793,8560320695475333660840),(795,8523125425466923597956),(796,9371954918371362455710),(797,132506722082952),(798,14765072517),(799,38387859393794253418905662),(801,11843318662559812943920),(802,111225344864159682556985361),(803,66196400173633820154142772),(804,139104395993293),(806,8302025738897511932049),(809,1044961022396760232),(810,9445746397713320378420),(813,132506252460225),(814,40047212550011432054132979680590397472),(815,7084369465202650300469),(816,115457101755155196991250463),(817,76171440408285519812329668),(823,1878068121400131634),(828,1148550411634614491),(830,9408979020254294057170),(841,131951194325124),(843,1153054010859282625),(847,314473343821745462803484106781),(853,314474553079768622890031177759),(857,136904097587398),(859,9408947493956987871391),(861,125909316911319),(862,1139548160517578940),(863,633901471333153050184327495877),(866,626472924587516475052981125288),(868,1153060607929049303),(872,626472622134718654160500687036),(874,1108009217821393103),(883,981897982155915292),(885,9445881518898898518175),(886,1153061708313116862),(887,1153045214430683343),(896,136905372737751),(901,72846562295392469364818062),(906,9408839375671637049396),(910,1751936540138848260),(911,4612235510912603635741),(912,1787965337157812228),(913,1148550411231420573),(914,8264852992934283845665),(915,1823994134176776196),(916,76170591592305613681623187),(917,3651220003732954158389372245147679),(918,15385147558008749203476),(919,12655038443398636167190),(920,124826276857169123924820030),(921,3514653),(922,11843318661460032880688),(923,3137845),(925,3318031),(926,3481873),(927,42373645607800109049184816876021579828),(928,9408695262138332397718),(929,3219733),(930,14610298723676822274079),(931,38385793119740276307787796),(932,14093884498193834369086),(933,3318043),(934,3416349),(935,12080119860),(936,3547421),(937,1148554809277931677),(938,232751467765222564116929134614),(939,3547423),(940,8707908163813708087502),(941,4686036011203080978492),(942,3252517),(943,1148550411231821983),(945,71335183677961894102368397),(946,673467491848248150193405566990),(947,14499618272979467206722),(948,8855419053362740609158),(949,1783483730447679532),(950,1819512527466643500),(952,14942340130748496445506),(956,792332405340292495669318623249),(957,262463237744553761983627837444),(958,15234924637),(960,3547445),(961,38388006895667805359087654),(963,3137847),(964,1581108),(965,16711868551),(966,3547447),(967,4685968444011913281567),(968,88517128732700),(971,14020097521898996146268),(974,3547457),(975,4612194975767178092576),(976,1008924524165496928),(977,11363649242107862032389),(978,127008962699430),(979,1139543212715417788),(981,1472735356159115308),(982,3318087),(983,122060220711071),(984,1711437685778645084),(985,628947897159989211547749826710),(986,3318105),(987,5152356036069026970201406563680416),(988,5172638446277990141194655717916862),(989,92368775725188),(990,1080987620258488526),(991,15237433991083321770006),(992,8302039248048467902494),(993,11437553318590417379366),(994,981897982156251301),(995,14765236371),(997,9408961005855583207584),(998,1153045214564819104),(999,7674566198024459092103),(1000,9150233644881338966047),(1001,7932987261437885997188),(1002,1143994578694602878),(1004,609131486396694052388878164023),(1005,3514721),(1006,19647332235249081842401300),(1009,3416421),(1010,3449189),(1011,3481957),(1012,123709957578897),(1013,3383655),(1015,1153045214564442269),(1016,716158662347989127),(1017,108210298305266000844955695),(1018,71335183677961894102401192),(1019,15385147558008749203492),(1020,1026940575633997924),(1021,14765744276),(1022,15100780677),(1023,139104933036273),(1024,77078208564476386293039201),(1025,5497674726698989838389),(1026,1135043460572610647),(1027,4685968444562810036279),(1029,15101288629),(1030,3481969),(1031,11806776448033617313821),(1032,633901773564549397697394901044),(1033,1860053722890649650),(1034,810728206269186100),(1035,9445872513350320750740),(1038,945879886451019090203496603670),(1039,62870636590026727588167815),(1043,1148550411231936732),(1044,38387859353240412604334111),(1046,1144031964371361887),(1047,38388007003778938715955231),(1052,8560320673483221794948),(1053,4464580475937112850464),(1055,115463853326531619520241686),(1056,1108005919286091926),(1057,69219305189670870863740980),(1059,1153045214430617760),(1060,1157565308946088000),(1061,1396163716931960851),(1062,1144031963700273247),(1066,11806208975238309601309),(1067,1876115),(1068,132506655137927),(1072,1044949476651892871),(1075,544994935452770372),(1077,7708197100478707265419444872511524),(1078,37781330218939061262123040),(1083,15101173908),(1084,14094442994028134785086),(1089,140203907621023),(1094,9408852910118408716340),(1095,10537312308),(1100,15101173893),(1101,122105418783589787157012497),(1107,15033860148),(1112,1008889338518044702),(1114,13758783636),(1115,11806479219254303629329),(1116,13577312602188096593959),(1117,9224480046622016987283),(1118,15938549889018276356149),(1120,17114521807),(1121,1134992872366907445),(1122,14093884496544365289527),(1123,306291020768303457533416941488809418588189),(1124,122060220211335),(1128,38388007003775639509983263),(1129,121509860581509),(1130,8227819882754733834302),(1131,1040455223410835663),(1132,127008694296791),(1133,123709756686484),(1134,1396163717401862163),(1135,11437553330685045162015),(1136,1144046262788145295),(1137,139104932913377),(1139,2576128491667288936085707345477676),(1140,8191336271656999207062),(1141,626467786025566774630070681732),(1142,4686036011203349512284),(1147,1117012568181407864),(1153,1153054010858872992),(1161,1121531563320598753),(1163,9408961005855582716061),(1167,76171182117838041390874757),(1173,720662262109577349),(1174,13208765033582005379170),(1179,77379554490067520473767988),(1180,76171182117838041390874820),(1185,1085491220154384544),(1186,11437373174605322534943),(1192,633902378027486230457500319903),(1197,140202833797270),(1198,1445725307562344510),(1200,4685909879623765975069),(1201,130302598029444),(1203,4686035998006323879967),(1204,4686035992508094652447),(1205,1148557009039925468),(1206,122060220809399),(1207,1148541615004549255),(1208,140204713017569),(1209,1153061709319733421),(1211,1116972980930379896),(1212,8302016732800721780788),(1214,1711437685778645052),(1215,77380587588826833874034836),(1220,127558852304982),(1228,15237582609869884022815),(1235,1080990369707925609),(1240,77380587633858430155210914),(1246,9187519004480523124904),(1250,14905446628856175190060),(1252,981897982156128310),(1259,121510062096436),(1260,11806208974138932191261),(1261,1008923977161056320),(1262,1008923976489967670),(1263,1720444885033271358),(1264,9298240004619035779276),(1265,140752589545631),(1266,9408852908468268966048),(1268,1148536116574019782),(1269,3383607),(1270,14093884498192760234015),(1271,3416445),(1272,14056855885013754445856),(1273,131401304367238),(1274,1071984270166614182),(1276,9445872508401713160340),(1279,16846127252),(1280,623994323872323131641604939828),(1281,1396149973036736534),(1282,11437373172956055117855),(1283,1153061709319864540),(1284,1148539965200285846),(1285,17114521759),(1286,3383679),(1287,3137917),(1288,38388006873161902521286687),(1289,83021986971678),(1290,123709488226454),(1291,14094073989),(1292,14094344325),(1293,309521886228302930912586989648),(1294,16711680064),(1295,983104),(1296,1482816),(1298,3137913),(1299,1148557007965921468),(1300,14765670581),(1301,3121473),(1302,1153054010859307228),(1303,3651220003732954158389372244975645),(1304,1148557009912299708),(1306,983092),(1307,1135026966690889852),(1308,140204713124072),(1309,140754200355045),(1311,1062975421309026473),(1312,524342),(1313,1581110),(1316,15348127970173423058976),(1317,127008023134358),(1320,15101214925),(1323,123709487833223),(1324,14093884496543291547703),(1326,1148557008301686972),(1327,8486529217774857560160),(1328,88521222651934),(1329,2629943),(1330,10469965852),(1331,9999646748),(1332,10603724830),(1333,8191070527389791600782),(1334,1153054010859290784),(1335,1387138925356941332),(1336,11275509812),(1338,524340),(1340,262470492037476332793191841836),(1341,968383332164452484),(1342,30830043577577799434821653),(1344,4464580473187998277652),(1345,14765711508),(1347,77078356174462170967818414),(1348,92369781506076),(1349,442420),(1350,127557107761288),(1351,3416373),(1352,876598),(1353,11342381110),(1354,9445872508949925167261),(1355,11806479192865823432736),(1356,13758603411),(1358,19647258416744840498020384),(1359,810736450055700532),(1360,88521222914078),(1361,3449209),(1362,4464580475937247166496),(1363,21542936680),(1364,36574175475913290428973073),(1366,314470321470415540720478142508),(1369,9335052421375286984858),(1370,140204712927420),(1372,15033368672),(1375,9224371956933029240979),(1376,118207634505758),(1377,19647332235249081842450464),(1378,37783433305389451108974621),(1379,38387859353256356663975958),(1380,14020097521897922011165),(1382,13758603412),(1383,1445688469291941908),(1384,8301791520380000894992),(1385,3456759802610970310560007358970267057571020804),(1386,135254830145686),(1387,38388007008281438160666684),(1388,314474552304843223513463930918),(1391,756691059061342340),(1392,1139537163991171100),(1393,38385793119740276106379296),(1394,38388006873149807692054560),(1395,127558718603428),(1396,15503909014),(1397,2271904730338006202848682145497134),(1398,9445881522749001547998),(1399,38387896201690914952200230),(1400,1040445876421034153),(1402,981897982156111924),(1404,119860593524904),(1405,1387141674270367780),(1406,127556637491333),(1407,1139538264443338957),(1408,1396149973036736550),(1410,1711437685778513980),(1411,38388006895662307465281567),(1412,27918278760),(1413,8855464076159572877366),(1415,4686036011203483729982),(1416,19647332235247982129446932),(1417,9445818464106941382829),(1419,37783433354935644885319712),(1422,14020088513049064480837),(1423,1711498165360763002),(1424,130857387729111),(1425,7708197100478707265419444872773700),(1427,9482747975546707083364),(1430,1720444882952634419),(1431,9408947493956786569375),(1432,11437373174605322436639),(1433,140754200477937),(1434,9445881516150320652447),(1435,1396146124611698710),(1438,38388006873149807557795872),(1439,1711436585125765173),(1440,8117414157133750182035),(1441,15790975927630359339028),(1442,14093884498193834369118),(1444,7084252354570109820981),(1445,1387176309222187028),(1446,936835043887792261),(1448,16913473660),(1449,11437274089915827929119),(1450,19647332235247982129479712),(1451,14020088513050473963612),(1454,41875144472763756836151099224833032332),(1455,17047691390),(1456,14765162565),(1457,14430011540),(1458,16711942240),(1459,14093884496542821785631),(1460,8486529194685113376822),(1461,1148522919883980959),(1462,9445818456958974943392),(1463,1121523316177813670),(1464,3121509),(1466,16711483446),(1467,2039862),(1468,135254360244374),(1469,118210789040278),(1470,9150553435095270719608),(1471,4686036011203080994878),(1472,11806425167262682431505),(1474,2150187988282608288812496662601734),(1475,14093884498192089145375),(1476,14020088505352482988085),(1478,1153060607928934560),(1479,14020088513050473963580),(1480,9372081014208897974367),(1485,9076843046387410083975),(1486,14094467253),(1490,14430011573),(1491,633901773896658352168423358624),(1494,1013430327111630998),(1495,8855256897381701705751),(1499,1044962121102721159),(1501,963870386419851397),(1503,32040297616812779986280454),(1504,9408879922918536241297),(1505,14905541226988472623148),(1506,1085494518890414216),(1509,1720444885033402430),(1510,1085494518889906311),(1511,14093884498192089227295),(1512,9297978755151536250903),(1514,435612606965043340591911241923478046261254),(1515,14093884498192089202719),(1516,11437553330685045284895),(1518,36573843258872980180303901),(1519,38387859353240413409640479),(1520,11275509894),(1522,74357719601440902302277839),(1523,8855473082259450224692),(1525,11437373174605322559519),(1526,767595366621231942009599991839),(1527,36573843258876828940754973),(1528,8855464075059792781364),(1529,9372026978707803414633),(1530,8855464076159304409142),(1531,9298240002412830990441),(1532,1153060608063275196),(1533,810733703222796349),(1534,87970997756040),(1535,756690507694350397),(1543,7932901679850289528979),(1545,1008892638194090080),(1546,1085469776657326242),(1547,77078171589914098054824056),(1548,990880989202006164),(1549,9408947481311798935711),(1550,14093884489946423025695),(1551,936862535100989575),(1552,71335183677961894102442152),(1553,1148541614803255489),(1554,140202162667727),(1555,16980263117),(1556,9150589481488032718968),(1558,14094708658021262041135),(1559,123705863176220),(1560,1144034165945630846),(1561,14765555869),(1562,8302034753244129132560),(1563,7637744768020833730696),(1564,9408843893572164190367),(1565,122060220391559),(1566,107599010140684363347304516),(1568,14020097521898996146236),(1570,1108003719927292039),(1571,968387732626989206),(1572,1711436584052031547),(1573,1711436584052023325),(1574,9150553421901131186296),(1577,15503966423),(1579,9445818464106471358633),(1581,11363649248705133297709),(1582,1711436584052072507),(1583,8228216236355917185054),(1588,13134568226422474448964),(1590,1720444882952659003),(1591,14093884496544566591535),(1592,8228216230858358964254),(1594,108312969494662),(1595,8302016732800721682577),(1596,118207567093831),(1597,9408947493956987895931),(1598,1720444884026376251),(1599,9298167939327006572692),(1601,1148557009375428796),(1603,981902380337037398),(1604,9408947493957323702462),(1605,118211594346631),(1606,114362968227976),(1607,9408956502805039865976),(1608,111225344864161882049978405),(1610,9335169515514481582200),(1612,74961333834901890245099640),(1613,15237582613718174720022),(1614,1153060607593316540),(1615,1139547059999326328),(1617,14056905430107817787460),(1618,8892402622299001897102),(1619,14094540948),(1620,1044962121573073032),(1621,1085494518219407496),(1622,1117025213370474616),(1623,1116980128896811128),(1624,633902378211985201893505482950),(1626,38387195225417763256680495),(1627,8228216242957416915008),(1628,1148557009912430780),(1629,9150598490336890331256),(1630,9150598493085333971064),(1631,14429888645),(1634,1108003719927685279),(1635,609136625549358428175966994566),(1636,72544109475047531231707272),(1637,1044957722989609096),(1638,127557309087877),(1639,1080995317645164735),(1640,9408956492908697215096),(1641,1720444885033402462),(1643,886453928013460644046087569414),(1645,87421308928054),(1646,140204444623079),(1647,1144046262788169902),(1649,711647912471830561),(1651,11437445232199360462895),(1653,140202431144134),(1654,9408947495606859612358),(1655,9408961004756541432034),(1656,14020088513050138124341),(1657,206716307038309),(1658,756683909819277361),(1662,15975452360722967076886),(1663,1035950524204638342),(1664,8412395414831426732062),(1665,92369648279684),(1669,65894242622850078675615876),(1672,968366288995926148),(1673,2535581006341135292622127065735221),(1674,13135149190774271000644),(1676,1080989266169765993),(1677,38388006895683748747452445),(1678,896308694622478468),(1680,756692158707277961),(1681,14093884491596093440062),(1682,1121526065091354820),(1684,1121527164602982497),(1685,1148557009912316094),(1686,15369732306),(1688,57128128270896396512624776),(1689,13134590746619634556964),(1691,1153045214430617793),(1693,9224480049372071608498),(1694,14765670533),(1696,74960485185585412266180756),(1700,631425893485965129096285642909),(1701,16979828869),(1702,14765236357),(1704,119989687923298944350830596),(1705,123709958094993),(1707,77380144857966262831538351),(1708,716158662347915399),(1709,15101255885),(1710,14020088513049064284205),(1711,1108018014988288207),(1712,1148545463832297679),(1713,8302034753246813479069),(1715,9445881516150522241214),(1716,15369650324),(1717,132506252263593),(1719,11437553318590417354774),(1720,11437553318590417379350),(1721,9445881516149314142367),(1724,8855464099249048592480),(1726,1108003719927685270),(1727,87421241950353),(1728,15385147558008279416877),(1729,17114800369),(1730,131957436235919),(1731,139102650605716),(1732,17181909223),(1733,1108007568822427783),(1734,435580207154399965940830382033066233430045),(1735,19647332235249081641074710),(1736,14093884498192558989367),(1737,140204444549345),(1739,132506520920197),(1740,140754200477925),(1743,1108007568553951367),(1744,1080994217999245484),(1745,11806353092075787255839),(1746,136904097587335),(1747,9408956494009484279928),(1754,8560325195776425787526),(1756,631424986976148929156377723023),(1757,115457101809195093984813111),(1758,1387141674270367764),(1759,1387190602873348146),(1760,11363487112521276694548),(1761,15369691284),(1762,42374213577184149730500987348122329238),(1763,16980304077),(1764,16980263069),(1765,16980304029),(1766,1085495067438252168),(1768,14698111124),(1769,1013430876330262687),(1770,1044962120297414791),(1771,11806488200064943972400),(1773,1153061706366836926),(1774,136904097587350),(1775,15503909011),(1776,1396198901773951026),(1779,132506520838351),(1781,11806353092076257116189),(1782,1004416529646256264),(1783,968387732627292295),(1785,71946493676246669305866396131615981574),(1786,1112516666678870180),(1790,74962293160180313788874872),(1791,314474552489432276284576596023),(1792,8892344050210917433480),(1794,20871848040),(1798,17614360195764928077432756408097587204),(1800,7637744768021773295752),(1806,1076474674043977864),(1808,9445818456958437687455),(1809,1148554810352263394),(1811,990880989202079892),(1812,131957302001805),(1813,1148554809681158351),(1814,38386863053417298511839264),(1815,92919471194260),(1817,1044962120431427623),(1818,2576128490155799620174094575067180),(1821,314470925933311831188131192863),(1822,123709689569413),(1823,1153061707440578720),(1824,9408852910117267865652),(1825,1035953269896061033),(1828,9371981942711529709673),(1832,8855464061865653248028),(1834,8855473082259047522356),(1835,11437661439067005837365),(1840,139103053660328),(1841,16979828883),(1844,1044961022799741061),(1846,1080956279209861169),(1847,67103020796430335752716433),(1848,15504023716),(1852,1044961022732017800),(1853,9150292207624044707960),(1854,96725429056282854917668884),(1855,14765555859),(1857,1121523315573915796),(1858,75566055071188231870718099),(1860,7674732831760427630725),(1863,122406174444905658178387972),(1865,123155302629472),(1870,139104395993248),(1873,14765744324),(1875,131951395651696),(1876,1387212599078608949),(1878,123156577591383),(1879,127557309071505),(1880,1044961022799544429),(1881,1000352269977598010409483690016),(1882,1157564203730337856),(1883,119860794556561),(1885,139099093852317),(1890,15369633961),(1891,1044962121035686024),(1894,125909249368228),(1895,8486529200182671515712),(1897,65894242622850079749456006),(1898,8855464081656862548032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570405 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248c2d287091021 0x251225dc8a70a02 0x2114246878d0cda 0x1f040738d9108c6) (w 0x2b3471783a109e6 0x243422a8d6b03ae 0x299c09a89270a66 0x50c4538065122a)) (q (w 0x123c25d89250102 0x23ba040c8ef121e 0xd9454f87111206 0x20645385390102) (w 0x1c0c24e8d37041d 0x39044534135914e 0x25e44eb87fa841f 0x275c453848107ee))) (q (q (w 0x123e21f88a688c7 0x1a3c69d8bf1118d 0x11a425f891b0182 0x123c57a86b50c8e) (w 0x14cc09a820f121e 0x169449280811242 0x248c2318a6713ae 0x229c22488a70a02)) (q (w 0x99e2708266826b 0x6c432a888d13c9 0x1caa0d8c8a70e06 0x229c299890d038a) (w 0x140449185a5124a 0x166c1af88ee88c7 0x83c449838f08c6 0x4d40d8890f0a3e)))) (q (q (q (w 0x1d473c420f914e 0x248c2cd88ef17e2 0x1d604088a70a02 0x231c44981a10e7d) (w 0x21c45fd80750e56 0x6c4487820f04ce 0x229c29c8533121a 0x20449085a5124a)) (q (w 0x1d609a85011246 0x6c628f819903ad 0x75e19781871551 0x75c449851f1ac5) (w 0x1e7445b887109c2 0x14cc486869d104a 0x24842d28925114e 0x4d428089230102))) (q (q (w 0x205203ac07510a2 0x12f403784dd1cfe 0x39545f88a01072a 0x1694040859b11de) (w 0x4d445385011246 0x243c09a8c2280df 0x4d6453806f00ea 0x4d4243851b0e29)) (q (w 0x229c29c806f00ea 0xf8c101406f924e 0x1be032806e80eb 0x23ba088c1111249) (w 0x229c224838f15e2 0x248c0dd86b91402 0x2c3a09ac0810a02 0x14044918be71caa))))) (q (q (q (q (w 0x1d3c19881bb0102 0x75e0378533121a 0x2e1c5fd89371125 0x27bc5068915063e) (w 0x206403284f30f3a 0x1a745bf88251036 0xcc438981d7026a 0x6ec35c874f06ca)) (q (w 0x1b4c4538533121a 0x2484280892300de 0x1fbc5fd41358102 0x229c1b2831f0e26) (w 0x20943ce86b90da6 0x2064506881b13de 0x1bc299890d0d3a 0x140449180811242))) (q (q (w 0x120417c8a668377 0x15441d283c11232 0x24741d684870272 0x204490806f1222) (w 0x229c2808923026a 0x224c0dd890f0346 0x2834453891517ae 0x2dfc279869d1032)) (q (w 0x19403785011246 0x194198874e80cb 0x1960378533121a 0xe94421846b1029) (w 0x2fc41d683b50b5e 0x1404491806511de 0x44409a8081114e 0x1960eb85011246)))) (q (q (q (w 0x36f2037c27d0d95 0x144424e40818616 0x4d620a85828223 0x321a09cc3f11639) (w 0x19620d1c5110a36 0x11144238429163e 0x3a407682228377 0xb6a0ebcd8f0042)) (q (w 0x3402101c12700e2 0x1fe2107c16301fa 0x35fa13ec5130a3a 0xbe606e807f041e) (w 0xc7e53c826f0bdd 0x1d21afc527182d 0x38c50b43f18a42 0x118e3528ad6882b))) (q (q (w 0x35a4573803106f9 0x3fa243c5c5072a 0x144c09840ff8c3e 0x2b5433b8c0e8263) (w 0x35608580d5025e 0x30ec06a84150d25 0x1fcc12c40d588ce 0xd04128861703ca)) (q (w 0x7946168258891f 0x9461a082510c2e 0x1ad42908abf14f5 0xd0616a890484b3) (w 0x280c15b824f1c19 0x96c349424f851e 0x96e08280fb1d4e 0x5ae348852102d5)))))) (q (q (q (q (q (w 0x127602a80470795 0x436089810d0d25 0x3332089c2e112f9 0x10ba170c5b30762) (w 0x44a217c3ab0a2a 0xeac10d44bb8616 0x12f61d685cc8437 0xf82280c5b31311)) (q (w 0xac4c245a5804e 0x173601589808b5f 0xdca2f7cdd31391 0x101469246118c86) (w 0x156c734891f073e 0x18143fa439f8b56 0x190e3348cf08c2f 0x191e6a687c70035))) (q (q (w 0x47c1e783970035 0x2ba41d88ddf020a 0xe4149411f8b6e 0x190e32182a68cab) (w 0x2be2365c38f15f1 0x19c00d471588a2 0x1f8c4f7886a8037 0x19fc525472b8bc2)) (q (w 0x1d3e23582968e7f 0xede31083b70a69 0x11c1e8864f19bd 0xac45b781bf04c6) (w 0x35a131c55b16ee 0x16c1c340d78536 0x34c23b7c1271256 0x2c8a102c2050122)))) (q (q (q (w 0x1f062f087e313de 0xe7600788d30739 0xbca3f7c2ff1b79 0x179c18f42f3864e) (w 0x9cc3618c5d0bc2 0x2c44010821e863f 0xac406d886d1b1e 0x7aa3f9c2ff051e)) (q (w 0x20461b587f5848e 0x27bc1b685411609 0x36ec422883d0f3a 0x164430488c48a83) (w 0x2b6441581e3141a 0x1c9a40ac6a5160a 0x316c4e280f30042 0xadc42582a5054e))) (q (q (w 0x36c3c687811602 0x2e22421c28f0562 0xcbc6c7484b93de 0x130440a485181e2) (w 0x1b6c3c38d70902b 0x124c24c84f301ce 0x2dc43cb486b8662 0x2236082869290e3)) (q (w 0x1876198832d0c39 0x2ddc5af833111e5 0x224c13588fa9127 0x1622449c2d705b2) (w 0x372c43e48a785fe 0x2bac25782dc917f 0x241216ec4190946 0xb645b286891226))))) (q (q (q (q (w 0x12be44683bc8947 0x15cc2ec81a90475 0x23f42ad85ab1476 0x1b0462085df0982) (w 0x19417f86a519e2 0x29f211dcb5105a6 0x35c43e182a518de 0x20ac3c68781141a)) (q (w 0x174c063823b106e 0xb4c032828f05fe 0xac406d857b0d4a 0x238c5a884a316ee) (w 0xb6416b889316ca 0x211c28887148477 0x128e0d685530aae 0x2d9411d826b16bd))) (q (q (w 0x8ee16c82d711e6 0x156c2db82d30129 0x38ac135c395012b 0x12bc07d83bc8ba7) (w 0x2b321cfc6e1073e 0x40462344af81ba 0x211e16b8a1c8e2b 0x2f02092c4690249)) (q (w 0xc3c395488d875a 0xc3e4f785e10ad6 0x2d7a2b5cb1316d5 0x66c3e7472b99ba) (w 0x1cc32880ac8f9f 0x194611d8d291b12 0x97c11cc2391841 0x16ac03982d3015a)))) (q (q (q (w 0x211c1b282d90ab6 0x83c5fe83829127 0x16dc7578073072e 0x211c1b280030336) (w 0x83c3288892841f 0x12328c19b0f9e 0x362416987630c96 0x34a4002c5ab0ab6)) (q (w 0x53a3b1c23b05b2 0x1e540bb874d0252 0x9b411b837316d6 0x3f4046805b0156) (w 0x2d7c10780790336 0x64418284cb167a 0x19443b182f910fe 0x1ae41b2800316ee))) (q (q (w 0x2eda0bbc8470476 0x1b8c0bf420f9736 0x1f145af81370a4a 0x349450683911b76) (w 0x3dc152823f0eee 0xeb41c281c703ba 0x83c66389f31ce2 0xb4c032828f05fe)) (q (w 0x2ddc15886891b12 0x211c1b2800305b2 0x8ec69485ab0ab6 0xeb41cc8206826f) (w 0x16ac09b8009198e 0x2ddc15886890ab6 0xb6447e413785b2 0x4de0bb8137040f))))))) (q (q (q (q (q (q (w 0x36220bbc8370d85 0x9ac11d8d290c9e 0x4dc1038d290842 0x4de35c823b05b2) (w 0x2dbc66481a50099 0x156c3448b9b076a 0x2fac448404d8b56 0xcbc448426b8f1a)) (q (w 0x177c2b981c716aa 0x338c13588371712 0xf0c74280a70982 0x6fc349809b0782) (w 0xe6430b8239009a 0xa3c17f80950722 0x19471586e10dba 0x1416987170002))) (q (q (w 0xb645bb82b11b12 0x211c35c83650a72 0x8ec69485ab0ab6 0x1364b38890800b) (w 0x388c5af82d300ca 0x8ec16c855b000a 0x12ac2c44005908e 0x2284197818b01e2)) (q (w 0x8ec5bb8137000a 0x1616c88f9108e 0xc94198880116bd 0x16c4423823b16ee) (w 0x26e16c88f8812b 0x19209bc0dd10dd 0x223457c41bf81c2 0x299442784eb09b2)))) (q (q (q (w 0x6040c881931c4e 0x33bc3be8b888473 0x18443ca860913de 0x8ec13a843d06e6) (w 0x3a135c84705fe 0x1eec1c983970402 0x22346bf80fd01ee 0x1a6c11c826b109e)) (q (w 0xd94001823b05b2 0x16dc1698065108e 0x1e0426588bc8403 0x31c06e82a710de) (w 0x80438b423985fe 0xd9411d85391b12 0x178411c86b9108e 0xa3c002823b05b2))) (q (q (w 0x211c169806516ee 0x80416c89048403 0x62c0788d8e8403 0xa3c17f8891065e) (w 0x26c100858904d7 0x2ddc16c823b108e 0x1caa1c8c63505f3 0xdb43c98a0d1b76)) (q (w 0x254169806505fe 0x26c423823b05f2 0x1e7440842f996ee 0x36ec3c188451202) (w 0x1cac17f82b101b6 0x8ec16c8b770af6 0x25404d8005108e 0x80445440058b12))))) (q (q (q (q (w 0xe4417c818b000a 0x2242002c8470476 0x306c38b409b85b2 0x26f41d88d890cfe) (w 0xb645bb82b10d12 0x211c1b2823b0a72 0x26e04d80050d72 0xac406d80ef1711)) (q (w 0x1e544f78a8f051e 0x88a077c2ff06da 0x2c407680ef0996 0xcbc588886d0042) (w 0x12ac0c5828f05fe 0x62c5bb832f00ca 0xb4c11d88470136 0xac439f89bc8137))) (q (q (w 0x26c48240b196ee 0x1a0440a409b85b2 0x5bc0678c0f02b6 0xef43e780a907ba) (w 0x2be44958453010a 0x21bc1db823d0202 0x1e0c0f18891109e 0x141b280030d12)) (q (w 0x6046f5828f0b62 0x9b41b681930316 0x19417f823b06d6 0x211c04d809505a6) (w 0x26a054cb7705b2 0x94c16e40ef99ba 0x277c36b8c5b07d6 0x8f45068a8f15f2)))) (q (q (q (w 0x22443c98795076e 0x1e0c05481e31202 0x3bc5af86a5007a 0xb4c032828f05fe) (w 0xb6415880db0af6 0x14423823b16ee 0x26c04a85b10c6a 0x8f43258758812b)) (q (w 0xedc2ad8d291476 0x1e0c0f188fd1122 0xb64169806512ce 0x14423823b16ee) (w 0x1cac04a809b0b62 0x2c9c6c440058136 0x26e3698005012b 0x34a451d8a39073d))) (q (q (w 0x8ec66e809b0b56 0xe42383650006 0x16ac16c8a390ba5 0xc04a86d301fe) (w 0x28da001c6d3000a 0x16a438b40958d8a 0x98c213809515fe 0x1a242ad8d291476)) (q (w 0xd9411d853905b2 0x23f42db8005108e 0xe16c800305a6 0x11a436284871271) (w 0x1a2416983df072a 0x16ac2ad800305b2 0x13b443d4003840e 0x54210829c812b)))))) (q (q (q (q (q (w 0x191c33f838f1d06 0x372461980dd024a 0x26e2db823b09da 0x283439381ed0ac9) (w 0x7240648793007e 0xdb45718d8f0396 0x64417e805d09c6 0x240404d886f0153)) (q (w 0xb6411d82b101b6 0x36243798b5f0662 0x1945bb828f108e 0x13f4482800305a6) (w 0x2d7c3ff82d90476 0xe3448d890de6 0x23e4058811f04b5 0x1a2416c87ff0006))) (q (q (w 0xe00282d91212 0x3b4a002ce3d1999 0x26e224843f05ca 0x77a058c00f1a15) (w 0x2422059c0d70166 0x222077c8f317fe 0x29605580a5046e 0x3fe00c80150ed1)) (q (w 0xad408fc7871189 0x5be198866d0cce 0x2efa058c0150161 0x13a407f41df85de) (w 0x2ec1c1420189ae 0x2ee23c8d3d097e 0x47e352811f1ae1 0x3102103c32f0955)))) (q (q (q (w 0xa9a111cb45141e 0xa3c1048b05028e 0x8a45e14147860a 0x1d2469986410f5a) (w 0x28343f2880d0386 0x20ac4188833081e 0xd9c2ac87971436 0x1a942ce85e10c16)) (q (w 0x8ee1688064846f 0x134a12dc4d11d45 0x13843e342638e0e 0xa3c1988b10853b) (w 0xf4c235809a85a3 0xb761ca83a51a5a 0xbe607f82e510c1 0xd9e47d8d931215))) (q (q (w 0x10221c8c1a9122d 0xe4e37e87cb1c7e 0x67c67a84171121 0xe444378393035a) (w 0x2be21c8c63511f6 0x145c1f882690576 0x1bf431a839111f2 0xf3a134c68711f6)) (q (w 0x370c5f083b300c6 0x390c24f88f9072a 0x2441c43918b36 0x11f414b82d31b6a) (w 0x215c1ca85c10006 0x23ec407817e85a7 0x10243ca84b1096a 0x13c4488a8f002a))))) (q (q (q (q (w 0xa9c1fc841d00a6 0x21bc1e983cf0646 0x18c17f828f0c66 0x2f8453880e101ba) (w 0xe5447882d3018e 0x120c45985c1059a 0x150c35383e882ff 0x312c36085eb0bda)) (q (w 0x23d411c81910996 0x1f6c06e886f1202 0xa9c3c088370efe 0xb9211cc0c705fe) (w 0x10c411c88fb04b6 0x339c5f0806307a6 0xbfc153877713d6 0xa3c00188ff018e))) (q (q (w 0x241211cc2cd11e2 0x115c22a884f116e 0xe661cb8db484b7 0x211a1cfc50f15f1) (w 0x7e458743b786ca 0x135c0da847a8783 0x398436641b58d62 0x4647108af88787)) (q (w 0xd944488347063a 0xace15983be868f 0x16e210dc68b0435 0x167461e43e987be) (w 0xfa626b83e887e3 0x149c4f4842715d9 0xe6c6d0440f8d22 0x25cc23c80990a42)))) (q (q (q (w 0x39841e18a070462 0x23e43488467081e 0x22cc37c86af0056 0x18b204cc3b7120e) (w 0x11e45f083f90766 0xe6e1c7846718fe 0x50c29c852115f2 0x2f845b143c39216)) (q (w 0x105e23386911b3e 0x367c07d83970f75 0x105c3488467092e 0x309448580990786) (w 0x31fa04cc90b08ce 0x23e21e1c67b0d6a 0x241c04c8417893e 0x54c7214099876e))) (q (q (w 0x36e405544538d3a 0x121e469858c88af 0x1eec25fc467184a 0x3741f78a0901f6) (w 0x2be2269c1a708ce 0x134c2938521095e 0x105c485809910de 0x30e204cc3b7120e)) (q (w 0x14b473744d38a5a 0x155c28d840889c7 0x23ec38185258aaa 0x2be22b9c90b0132) (w 0x3464224843f074a 0x102408845a9920e 0x242c224843f15f2 0x6bc2b9809911f6)))))))) (q (q (q (q (q (q (q (w 0x154a04cc09911f6 0x11142048af90a22 0x14da088c0b90a4a 0x6bc32d86970376) (w 0x20f45bf89ef0b36 0x58c2858b870686 0x23e42a386a5068e 0x23c438880990da6)) (q (w 0x6ee1db89070592 0x390c28786cb03a5 0x119c2048d2d145a 0xedc48381bb0e22) (w 0xaec46a890883a7 0x74c04c83430c92 0xedc48382c911e2 0x1c4422a82151122))) (q (q (w 0xe7c51641d38376 0x6ec388840903a6 0x74c0d78b6c83a7 0x241a0ddc7110376) (w 0x23ea0e9c3b7082e 0x241c0dd8215882e 0x333468842bb876e 0xaec1d583b9092a)) (q (w 0x390a15dc59b0882 0x18c3dd8ddf1bce 0xedc4838ccd07a2 0xaec212859b0882) (w 0x241c0dd88fb082e 0x3aa403242bb876e 0xc5447886cd1506 0x1a8c75a82c911f2)))) (q (q (q (w 0x277c36c89090a8e 0xedc483863506ca 0x283441287810132 0xb2447843159032) (w 0x130418a8343068f 0x2640dd88fb0a06 0x941f6838c873f 0x177c2a185690ace)) (q (w 0x13b4437806f030a 0x242435186651d6a 0x277c36c84f7062a 0xd94459890111ea) (w 0x140c220840d0c6a 0x2064506881b0fc6 0xaec34e88230fb6 0x241c04c81bb11f6))) (q (q (w 0x41c5bd406f876e 0xe7c037834311e2 0xeac6f388fd0d3a 0x6ec47d849f11f2) (w 0xaec04c83b7120e 0xaee1d5871480df 0x1bc1c6c891082e 0xedc48381bb11f6)) (q (w 0x3ec2c687ba80df 0x114c57483ed820a 0xedc48384c1073e 0x377c08287ba873f) (w 0xd0c520444995d2 0x16342248453062a 0x6ec47d850306ca 0xc561db89070132))))) (q (q (q (q (w 0xe5435d8eb10f61 0x20f42cd8e4313de 0x23c41a189ed16fe 0x242431c896d18a6) (w 0x119c1cf83151cc2 0x1bc36983b7120e 0x6ec47d850302c6 0xedc48384170132)) (q (w 0xdd218ac1bb11f6 0x340c60c43758b66 0xe7e459858d01ba 0x1ac42918c3b0175) (w 0x119c6e38a8315f2 0x24242a38e6111f2 0x27bc56440bb9166 0xe7c229886f1036))) (q (q (w 0x2ba43c4819d0132 0x2ec24f88f90202 0x241c03783151122 0x6760dd88fb076e) (w 0x370c0638081068d 0x1e04551869d1c86 0x26456488371062 0x23e40808ae90f12)) (q (w 0xc5444880bb093e 0x23ec1db890700de 0x136457c41bb8376 0x6740dd886f095e) (w 0x140c468406f80de 0xe7c5218d191122 0x2be423484d91ad2 0x1bc04c83b7120e)))) (q (q (q (w 0x67606e8acd034e 0x4ec1a18d1916fd 0x2641db89071486 0x7e20d3c0dd00de) (w 0x2dfc47e859b13c2 0xedc48383430d56 0x1ae403789050132 0x140c0d384c11482)) (q (w 0x374566809906ca 0xedc483819d071a 0x2ba430d88fe833b 0x241447a81010f12) (w 0x105c1db890700de 0x21bc26583b7120e 0x69e1b28a41033a 0x346c47e8a711b85))) (q (q (w 0xb2447883430d56 0x69c448850303a6 0x24140ce886f0996 0x290a0cec09900de) (w 0x182c1e041a78562 0x2641db890711fe 0x11464641bb920a 0x235c57482e515f2)) (q (w 0x22441a181bb11b2 0x1bc04c8a570766 0x69c478819d11f6 0x4cc57c41bb88ce) (w 0x16341ff815d0f76 0x12ec26082ed10de 0x34642f088ed0226 0x21dc6e1806511fa)))))) (q (q (q (q (q (w 0x6ec0d78be1059e 0x241c03789050132 0x4ce0ce88fb076e 0x21dc20487fb15f1) (w 0x67447d8be10377 0xf3468c869c83a7 0x20c447f8aa3075a 0x374c26086c10c36)) (q (w 0x1944b4830b1122 0x1ae4037890511ea 0x26435283b7120e 0x69c478819d11f6) (w 0x2882167c13311f2 0x13846e9431586ca 0xb3c4b4886f1122 0x2640e9831500ca))) (q (q (w 0x4cc47c81a711e2 0x74e0ce88fb035e 0x13045c38dd31121 0x206c40c87c1141a) (w 0xe2c1ca869d11fa 0xebc17c83cb0b36 0x24141ed83e3087e 0xedc483809900de)) (q (w 0x4cc47c81a711e2 0x18c0ce88fb035e 0xb7468c42cf83a6 0x31c04042dd8b36) (w 0x3f4437812714ea 0x28345c38891073e 0x1a7441288190f02 0x18c167840905ba)))) (q (q (q (w 0xd9445981af03a6 0xedc483809900de 0x69c478819d11f6 0x772099c13311f2) (w 0x180426e87bb03c2 0xf4c2b889390052 0x16a41ca8e710ab6 0x241c2cd8d1903f2)) (q (w 0x1bbc3648af88053 0x23e46e384df0e1a 0x24241db89070a8e 0x2f84541419d8266) (w 0x241c099854711f2 0x2e1453841a7876e 0xa2c0908d230c26 0x322c4788343183a))) (q (q (w 0x140c19e81a70072 0x240447a80bb1122 0x2a0c0ce88fb08ce 0x2064506881b0fc6) (w 0x23e40a988fd0d3a 0x1bc48281330a8e 0x2ee1db89070132 0x18c1dc85cb1995)) (q (w 0x23e403783ab0892 0xedc48381330a8e 0x2a0c05d8be10243 0x23e423381531a7a) (w 0xedc48381330a8e 0x42e08584948177 0x112440c841111fd 0xe5c28183430d3a))))) (q (q (q (q (w 0xaec478847d1122 0x1bc48282c917c2 0x151c47c84670132 0x67447d83b7120e) (w 0x4cc48480bb1cc2 0x69e1d58dee833b 0x6740048121072a 0x23e448480bb1cc2)) (q (w 0xedc48381330a8e 0xc408680508177 0xec434a8e710ab6 0x34640fc8dc315d2) (w 0x151c47c80bb0b36 0x1bc1db89070266 0x1794648856880a3 0xa845a087ba80df))) (q (q (w 0x38e0718ade8177 0xf241e98e691a39 0xe5423c846b0cfe 0x4860928c76821b) (w 0x23ec0cf84091285 0x2f8432a88fc8267 0x3bc0328213018e 0xe7c12a88770026)) (q (w 0x20940a083350f02 0x2dfc08c869d11e6 0x147c289890b15f2 0x240447a813309e6) (w 0x67c74e89090812 0xed4721411991f6 0x3840318633151a 0x166c1c7848117c2)))) (q (q (q (w 0x49c07c82da81c3 0x23f42ad85a68267 0x1eea0cec5df0bc2 0x119c653836f0b2e) (w 0x206464d890a83a7 0x346457c869d184a 0x18d42338dc3194e 0x92a0f0c05111e6)) (q (w 0xe3c0e98479008a 0x30943488af916f2 0x37b457c421388ce 0x4143dd81d3004e) (w 0x119c2498b630b2e 0x784478402796f2 0x9c1cb87d308ee 0x124c27988b30962))) (q (q (w 0x9e5bc80e708ce 0x1f4c68c8ac711e1 0x9c23c8d3d02a6 0x124c5bc84f301ce) (w 0x23cc31a84671166 0x1eea013c90b00a2 0x3ec1dc8eb700d2 0x135c47d8b81109e)) (q (w 0x2a9c1f68e6109be 0xf0448481f90922 0x1a5448588ff0c16 0x9c34c81410c6a) (w 0x18fa0e9c05111e6 0x7e40e9849509e6 0x1a6434a814111fe 0x23cc31a890b004e))))))) (q (q (q (q (q (q (w 0x33ac109402780a2 0xea2013c02703a7 0x84473087a9081a 0x24043cb806f1212) (w 0x11407241e18982 0xe542e08dc3079e 0x15fc40381e111fa 0xae4021858103ca)) (q (w 0x202403288450f1a 0x1f64691882b0fc2 0x23cc1988c9b10d6 0x1acc27984670906) (w 0x1443458b7901ce 0x23fc0e9890b0c16 0xe8401389070006 0x1a2c0838b7883c3))) (q (q (w 0x192109c027120e 0x23c443581e11452 0x74c485860b0426 0x241c001868b11fe) (w 0x14447983a1004e 0x283440e41e188ce 0xcc441288190f1a 0x92e721869c8427)) (q (w 0x102447d83910d39 0x379c01389048517 0x92c0a9828b0756 0x215c68e85da804f) (w 0x166c0fc83d71b2e 0x23e424f88fb0d3a 0x241c1258395004e 0x23cc0778bee804f)))) (q (q (q (w 0xbfc168428b90de 0x4da150c0c714e2 0x23ca150c2a10306 0x256a150c2a100a2) (w 0xbfc19188f9020a 0x242c0638a7117c2 0xb3e150809911e6 0x1ae407782ff111d)) (q (w 0x2a3c6de42dd91e6 0xb741b6879514e2 0xcbc16788fb0316 0x31c150809911e6) (w 0x182c00188fe8543 0xb3e48589050e26 0x1ba217cc6871665 0x1daa18ac6251aae))) (q (q (w 0x3741cd432399ce 0x119c65383df0a72 0x65e75b819686df 0x13c2e280a71cd9) (w 0xfe41e583d3077e 0x329c240846b052e 0xedc47980031166 0xe36136838f07b6)) (q (w 0x24143c085e102ed 0x8e401c85c50526 0x92403c838d17c2 0x1ccc1b6837302a2) (w 0x23d43968b430f2a 0x23f41c782ff1202 0x132c1db88f302fe 0x1e647c84af10de))))) (q (q (q (q (w 0x17143ca830f1209 0xe341e983730b36 0x11ac14b840707f2 0x1e40638ca70902) (w 0x22cc0bf838f11fa 0x23e41db88f305fe 0x1f1c681876e80f3 0x374275839d194e)) (q (w 0x64c448886f109e 0x1e40c0818b0322 0x23cc48488b30b12 0xdbc1ef83db076e) (w 0x242c6c1890480f3 0x20dc5c48b050bc2 0xdcc12482930f02 0x644396879506da))) (q (q (w 0xe443788fd0996 0xb745f080dd02fe 0x242448088f514e2 0x54606383b711e6) (w 0x1484291804d1215 0x367c0828d7d15f2 0x136538846717c2 0x5de11e82bb15f1)) (q (w 0x54447c868b0099 0x1e41db88f31212 0x62c0bb8890809b 0x2be20a8c3b711e6) (w 0x1eea0bbcd730dd6 0xecc35a816b1176 0xe5c0e9855d15f2 0xc2338dc3184a)))) (q (q (q (w 0x1345b1868b00f2 0x8f62948af88473 0x2fc23842938962 0x369435987bb0506) (w 0xdbe34588b31bba 0x1943dd82ed0165 0xcdc4b3804515ca 0x35f4201842907a2)) (q (w 0xa4c57c82831122 0x24142e2836f0962 0xe5c47e855d046e 0x130411c890b1b86) (w 0x5442338b631506 0x22cc48084830d16 0x23cc00188ff1212 0x2ce0268079076e))) (q (q (w 0x166c2f08ca316ad 0x1b7c6c186a1120a 0x1a8c00188ff0ab2 0x14e4681853082a3) (w 0xe2c0a88684846f 0x1a1c23580bf08fa 0xa644a288f0817f 0x1a143c28065051a)) (q (w 0x11cc0a887c11a26 0x167402283cb0716 0x2fc44889050f76 0x8dc343852d1b06) (w 0x130447c83b711e6 0x119447e85590aba 0xc47f841f084a 0xe5c14b83ca808b)))))) (q (q (q (q (q (w 0x114005c00b082a 0x11620f84251166 0xf2a005c8b30015 0x2fe459847d0e9e) (w 0x22441bc8b3111e1 0x242c343852d02a2 0x1fb441e80650432 0x24143e08d130f0a)) (q (w 0x15c2cd85c503c6 0xedc479806307a2 0x15642ae842b09e6 0x107c212846511fa) (w 0x19210cc00311fe 0x1a142ce8d130536 0x1a1c6c18151120a 0x23fc2ac83b711e6))) (q (q (w 0xbfc6ff41518006 0x42439488f100ca 0x1eec0a8890b0a62 0x2fc1c584730432) (w 0x23f42ae80450016 0x23cc001890908ca 0x2cc47c804d076e 0x109429c84f10982)) (q (w 0x1e42588af9083e 0x9ac296890a8017 0xb3448288f10632 0x22cc14b83d10b8a) (w 0xedc479800311fe 0x11ec235841f084a 0x162423d846915f2 0x13403c89090016)))) (q (q (q (w 0x2dd2005c0b311f2 0xedc479858904d6 0x9cc1f28a78808b 0x1f9c1b9822f1066) (w 0xc3c63487950fda 0x108a05fc59d0bc2 0x2fc48284410b8a 0x2be41d788fd081a)) (q (w 0x1f1c3dd838b072a 0x23d46a68481024a 0x1e41db88f31202 0x1304026800311fe) (w 0x132c43784c70986 0xedc47988a71212 0x2d7405140bf9212 0x18f401782048213))) (q (q (w 0x4943dd80bb15f2 0xa8c13287f10902 0x6040c98589109e 0x1304265886f017e) (w 0x11403c83b711e6 0x13405988f90016 0xbc08440bf9212 0x2ec15187bb0c7a)) (q (w 0x6042c482650902 0x23e400580450fe2 0x64443789090166 0xedc4798193109e) (w 0x348405140bb809a 0x20c0aa823514d6 0x54675b8b4c8213 0x4240ac812f0f76))))) (q (q (q (q (w 0x21bc3f883e30106 0x11404880bb0322 0x60402689090016 0xedc4798193109e) (w 0x340a041c0b311f2 0x20c5b584e302a2 0x22cc17f8dff1216 0x23c404883e3017e)) (q (w 0x242405988f9008a 0x604166819110de 0xedc4798193109e 0x2be2041c69b146a) (w 0x21bc04180bb824a 0x1e41db88f30322 0x15ac6b94083809a 0x188c37d84410b8a))) (q (q (w 0x33d423581968213 0xe2c1b9847d04da 0x16741878d130f2a 0x42447e89050ab2) (w 0xbfc59e890b02fe 0x22cc16688f1146a 0x23cc00188ff0d36 0x2ec1f188f9076e)) (q (w 0x2cc47c804500f2 0x20c05f8909009a 0x1fcc4f583228177 0x89c3c986690d52) (w 0x2dac6f5871f11e2 0x1bec0bb832506b2 0x23fc45989010d0e 0x4261db88f30006)))) (q (q (q (w 0x242c416858b16e9 0x24142c482a30212 0x23e402283b711e6 0x283c564410990de) (w 0x4be485882d168a 0x2e242f0817f11f9 0x5461db88f313de 0x66c03983c308ad)) (q (w 0xc941368cf50862 0x1f5c1b683730a86 0x14e447981510f2a 0x1a1c31a88f9008a) (w 0xedc0778109025e 0x13400580bf0106 0x2cc05d886f00f2 0x546484800311fe))) (q (q (w 0x1dac06580c91aa1 0xc9c6de80e7056e 0xf0c4788dc5051e 0x1e7c31a8539059a) (w 0x23fc437812f0d0e 0x92419287850006 0xc7c41b878106da 0x24040a884fb09ea)) (q (w 0x23e4022819b11ea 0x4243ca837319ea 0x2fc04180bb01de 0x1e402680b30016) (w 0x2e1db88f31212 0x179c0e6875d0915 0x1fdc5c480cb0bc2 0x54400589ef0e5a))))))))) (q (q (q (q (q (q (q (q (w 0x23cc48088f50f3e 0x3bc084886f11f2 0x2fc04180bb076e 0x162448480790166) (w 0x6443348b108017 0x1e9a022c2fd0e3e 0x13617680ef0bee 0x1e61468dbf1169)) (q (w 0x113c292812310ed 0x1345ef890b0dfe 0xac4e1404d86ca 0x2ee0828ae88107) (w 0x19205fc2af00c9 0x76c03241098622 0x54615182da825f 0xc820aac2a303b9))) (q (q (w 0xa8c06041598546 0x5de5ce80648183 0x1920bfcba500c9 0x286403240d381a6) (w 0x3960728064832f 0x1920edc2a307a9 0xb9c03241dd997e 0x8661518436840b)) (q (w 0x23aa113c35b00c9 0xa8c161422f8546 0x8de15182de846b 0xdf2081c10300c9) (w 0xa8c6a042398546 0x99615182f48493 0x21a135c2a307f9 0xa8c20540878546)))) (q (q (q (w 0xa361518a2e84e7 0x80a149c80b00c9 0x35c03242038546 0x19612a806481af) (w 0x4ca12ac2a30ca5 0x3c410341338546 0x156430581c2840f 0xa6e45b885e8533)) (q (w 0x1ef2151c7950069 0x98437842af887e 0x358431485bb0b32 0x124c33f867b092a) (w 0x2b22130c3b10d2a 0x39ea15bc4cb13e2 0x27bc32142c39a9a 0x158c43642db951e))) (q (q (w 0x1a94198828f162e 0x1ea414c42df85fe 0x178c40c87670fd6 0x141c433869d0b9e) (w 0x178443342e78a1a 0x2eb400a42f593aa 0xe0c08283b3142a 0x1634068800d08f2)) (q (w 0x119c23d8d5b08ce 0x17844d388ec8623 0x26d44dc89a31366 0xbd44e7431f936e) (w 0x21c41f842f5935a 0x2504499893b127e 0x6407d8a148643 0xc8e18884dd09a2))))) (q (q (q (q (w 0xa6400b806f0f55 0x1fac50687e5101a 0x183441588311066 0x182c2ac859d0f2e) (w 0x23241e340178d4a 0x26a41ca8d690796 0x272c4e989d1002e 0x119c24189bf127a)) (q (w 0x5e460840d001a 0x1be1e588c90b49 0xa6623383951ad2 0x2282037c47700dd) (w 0x254a1acc9ab105e 0x84c2f083418682 0x18fa1adc69d10ce 0x22b44e6834305ce))) (q (q (w 0xc8417a835906b6 0x23042418017134e 0xe2c006829901b6 0x182418f846708fa) (w 0x1a4c52b804b085e 0xa64037847d072e 0x235c36a80e70d32 0x86c4608a150a2a)) (q (w 0x3407f82af0506 0x134426f84c108ce 0x5e191831109ba 0x119c0378a1707c1) (w 0x14541dc800d0756 0x5c22a83230622 0x1b04185817e8097 0x1a9434e881b13de)))) (q (q (q (w 0x6f41e48c310b36 0x28dc37383850706 0x7c400a833b001e 0x5c22a87010096) (w 0x134426e84e10646 0x119c18884c109be 0x1a743fb881a802f 0x1b457e404b8616)) (q (w 0x36406783dc80df 0xa3c17e8d8e81b3 0xc411f815481b7 0x19d46fa857108fa) (w 0x2544c740318ce6 0xf4a04ac2ff05fa 0x298c5a941558552 0xb644c641bd93b2))) (q (q (w 0xa660c282b68437 0x23e215bc2ff1585 0x20443d421b8436 0x1812173c0c701ba) (w 0x111c05242f58d8e 0x3746b4431187b6 0xc861bb8150863f 0xc845dd834d02a1)) (q (w 0x15dc12280368643 0x1324190403783b2 0x1420ecc3550de2 0xf4c2e081511d8a) (w 0x215c14b8ec5072a 0xbfc3ad4245801a 0x23e4479890b0a8e 0x25604a89468643)))))) (q (q (q (q (q (w 0xbfc46184e1133d 0x12e02588748647 0x166c48384c10641 0x19fc01b81d90276) (w 0xebc21283c7070a 0xf4c2e085ad084e 0xa5c76283950796 0x19d433d846710ae)) (q (w 0x76612282c9001a 0x4bc08182f5017d 0xe1409d803703b2 0x1a0c1ed83af078e) (w 0xf4c2df83cb0cfe 0xe5442b800d052e 0x40e10a8906806f 0x2c42e08ec500ca))) (q (q (w 0xf4c233803708d2 0x215c0068297072a 0x4be028815080cb 0xb244aa804b12ad) (w 0x12e0e384c1025e 0x1e543fb8805131d 0x544162832506da 0x71c02583651186)) (q (w 0x101409385770302 0x11d427584e909ba 0x166c34186750982 0xefc029849d0b82) (w 0xf2c1e985ad08ce 0x1940068297072a 0x215c23480370162 0x267a025cec50cfe)))) (q (q (q (w 0x1a740c4881b05b6 0x1f3448388c3154a 0xd4412f85370e26 0xb140918325069e) (w 0xd9406383bf00a6 0x225a0a8c36502a2 0x25644a3895717ae 0xd241648325069e)) (q (w 0x2064506812f058a 0x119c34186750d3a 0x18042fe8151120e 0x4ec1398c330bbe) (w 0x14c032826b0096 0xdc05883bf093a 0x166c2e085bf0b5a 0xe5476283d30796))) (q (q (w 0x11a433f86830cea 0x215c006829708ce 0x12e1fc84f0806f 0x954032c5c1120d) (w 0x11a401b809b0096 0x1812097c00d10ae 0x28fc0e88cad07f6 0x19fc1ca8ecd05b2)) (q (w 0x241a09dc03708d2 0x3409780dd05a6 0x3a097c13b08ce 0x119c10a413b883a) (w 0x11a400680370136 0x1cb2097c12f10ae 0x2c20a8c30b0996 0x28fc1e783fb083a))))) (q (q (q (q (w 0x11a433f83950b86 0xdc42b800d052e 0x76c57f813a8313 0x23e209dc67f079e) (w 0x119c48381d98056 0xe54097813b0b82 0x11a40068037052e 0x40a097c18910ae)) (q (w 0x62409781bf05a6 0x11a423380370136 0xfca01bc857001a 0x26e1fc845d03b2) (w 0x260443d8151131d 0x4be1008ead0207 0x206c04d83cb075e 0x307c07f409b8d3a))) (q (q (w 0xe541d284dd05ca 0x215c34980631a5a 0x307a09dc03703aa 0x206c09781898886) (w 0x18c063809b0d3a 0x4be2d68dd48137 0xf2c10084b10095 0x4141d981a7092a)) (q (w 0x7e404d41a780c6 0x744044409b834e 0xbac13c820d0146 0x1d4091817906c2) (w 0x1a0416a871b02b2 0x24e425884b50966 0x154027845d0cc6 0xfcc1fc804b00a6)))) (q (q (q (w 0xb2c1638ec5079e 0x3434d809b0b86 0x18c0978d6902ee 0x215c349813b034e) (w 0xdc18f8d2d03aa 0xc644e94055872a 0x272c4da89d100ea 0xb644aa871b1526)) (q (w 0x12c33184b105aa 0x170c1638ec507f2 0x69c031812f02ee 0x75442b86930276) (w 0xe5401b831f1a5a 0x213414c404b80aa 0x221c4e888ab13a6 0x2266cc8075133a))) (q (q (w 0x5440c284ff1491 0x267444389d11156 0x600088f28137 0x5e4044809b05ae) (w 0x12d410d80c70246 0x80407f86630962 0xf1420e8053009e 0x4bc2608d6902ee)) (q (w 0x1a4c09d81a700c6 0xe5418f81d510ae 0xfe4218804b00aa 0xf3a027c0371a5a) (w 0x154031804f00ca 0xdc0ea88570d26 0xf4a027c04b072a 0x154025804f00ca))))))) (q (q (q (q (q (q (w 0xe5442b869300c6 0xe12025c03703aa 0x13e1e983c900c6 0xe241e780770471) (w 0x215c006838512ee 0xdc0ea839502ee 0x2029c04b0b7e 0xc435081230566)) (q (w 0xc7c0bb82d705b2 0x12d4258812f1ad2 0x11041fc801509ae 0x3442b81d5009e) (w 0xf3c1d980371a5a 0xe5402585bf00c6 0x48c159809a8003 0xecc000821b018e))) (q (q (w 0xf3c25884b509ae 0x14c0318015025e 0x13046b4831f02ee 0x115469683f90862) (w 0x7542df804f0882 0x341ca8857006e 0x48c15940018096 0x24c40c682068063)) (q (w 0x21f442e8949113e 0x2762029c9810876 0x40c04a889d0f2a 0x127c4ed89dd10f6) (w 0xb2c16a803100a6 0x31c18f81770abe 0x12c422c84551ad2 0xfe400a84d7096a)))) (q (q (q (w 0x215c0ea804f0882 0xecc01b8d2d001a 0x4bc02585bf079e 0x854000839500c6) (w 0x115403183cf0766 0x215c0ea85bf009e 0xdc000804b001a 0x1dc1174001872a)) (q (w 0xf9c1c483cf09e2 0xfe422a8001070a 0x75402585bf009e 0xdc0bb831f1a5a) (w 0x61ca800d10ae 0x2c2018c4df0b99 0x322201bc46b08d2 0x207a025c52d0ce6))) (q (q (w 0x17c0c4404f80be 0x29c06b801a80a7 0x89c714823f009e 0xbb417e826d1972) (w 0xdb41b88421109e 0x333c1a98b6b1702 0x59c6958d85064a 0x23cc0c880031166)) (q (w 0x18d40158907076e 0xdb417e8a348037 0x23cc0c8801b0282 0x6e0158907076e) (w 0x34ac19288550555 0x242c4b082aa809f 0x241c1db88f3009e 0xe9c045404f8056))))) (q (q (q (q (w 0x211424687570746 0x182c330872f02de 0x180a02ac32f01e2 0x32e429d835d1b32) (w 0x242c3438d2b0de6 0x9bc3b6873b00aa 0xbb4178830104ea 0x13c47889d91b46)) (q (w 0x23fc480889109fe 0xedc47981910006 0x13e31a802b120e 0x29202ac0011c85) (w 0x37406f805b011e 0xf6c45983c7035a 0x195c2aa405b888e 0x3abc21283ad0b96))) (q (q (w 0x2ac744800100d2 0x6b4223869b0622 0x2e1c04c828a80bf 0x340c478889100c7) (w 0x1a7440c8a0d01f2 0x283403140658a8e 0x18e2a3869d1032 0x132202fc07300bd)) (q (w 0x4f4190821705d2 0xa7c16480c51516 0x22cc1f0806508d6 0x224403188f107c6) (w 0x1b02034c8f90056 0xb2417e832118f6 0xb0415e8a411516 0x23c40348067024e)))) (q (q (q (w 0x154444884c100c6 0x10ac2168091011e 0x27bc015886f00be 0x23e42a3869d1036) (w 0x6b402d8447002e 0x2e1c1a388f280b7 0x224448586a516ce 0x1384133864d0a36)) (q (w 0x206450681ad00b6 0x5c47c85470d3a 0x1bfc6b3405b888e 0x13342628e3480bf) (w 0xc9402f890b0eb6 0xd41b6890504e2 0x23cc07788b7031a 0x21bc20688f51202))) (q (q (w 0x20943ce802b00a2 0x5c47c85470d3a 0x1eda01ac05b109e 0x2d9c448851d0332) (w 0x16e47986d30d4a 0x6e40d482af0aa1 0x14402d890b0a36 0x2064506803509c2)) (q (w 0x151c015869b0d3a 0xd61f1801711f2 0x146c0dc85a90aa1 0x237c17f8a8a80bf) (w 0xcdc0c381e306da 0x224429a879d0f1a 0x10a42128055108a 0x242c3db805b0a3a)))))) (q (q (q (q (q (w 0x151c34d81a900be 0x166c00b88f90056 0x16e47984e1006a 0x237c47880f915a1) (w 0x1e3406e8b4d03c6 0x2f3c02a88450a6a 0x10a421584251216 0x19342a8805f1122)) (q (w 0x16c42784470356 0x23e42a3869b11e6 0x50c01a859b002e 0x197202dc05109c2) (w 0x17e0fa833704da 0x60402f819f1121 0x60c02f40638a8e 0x18c2a8851d1122))) (q (q (w 0x242c02888f301de 0xac2a384450372 0x16c437801711f2 0x34642d4810c80c7) (w 0xd42cd869b00c6 0x16a41ca804880c7 0xac34d80291a32 0xa62cd801711f2)) (q (w 0x224404b801303f5 0x242c2a28a110e16 0x3bc2c386bf008e 0x12f45e285ff11e6) (w 0xac0288001075a 0x166c00b88f90a8e 0x111403184c100b6 0xd401480550c42)))) (q (q (q (w 0x9040398086806b 0xa4c0ad815d0266 0x15441cf85370972 0x1ff406e81c50352) (w 0x23e4015869b08aa 0x14401a8409002e 0x115402f40478da6 0x5c47c85470306)) (q (w 0x17d4448404990de 0x23e401580ef0092 0x1444798047002e 0x2be4070811880b7) (w 0xd4204853900b6 0xac07780491122 0x23cc023801711f2 0x132023c45500a2))) (q (q (w 0x2be443b80dd01c2 0x209c28f85111122 0x242c37f81110302 0x102402888f3008e) (w 0x128c67a4047806a 0x3fc43b82dd1076 0x23e42a385110a92 0x241401a8409002e)) (q (w 0x14447980470052 0x1de442740498302 0x1240d48d5310de 0x23cc412879d0812) (w 0x2414014869d00a2 0x23e42a38035008e 0x1e43a04049802e 0x2f840df8065093a))))) (q (q (q (q (w 0xe3c47881c50b1a 0x144444880ff0542 0x155c2a886e50a3e 0x1e04204802b0092) (w 0x1a740dd82dd104a 0x14401a80470052 0x12600b88f90a8e 0x6742798b4511fd)) (q (w 0x242c38981130a9e 0x1024015869b0092 0x6ec16e8819141a 0x11c48280290d3a) (w 0x23e42a38051006a 0x96c09b4049802e 0x14447981bb0092 0x1a74412879d006a))) (q (q (w 0x23e42a380470052 0xe45df4029802e 0x11e0148eac806b 0x12639381ed0ed9) (w 0x17ac2a1854d04ed 0xdec0e684f30bc2 0xca4478875d0ee6 0xdcc4ec83330e8a)) (q (w 0x208c3ce87db1bd6 0x23e447a8901104a 0x23ec0c884cb008e 0x447e404d8052) (w 0x13434e856300b7 0x5443fb8d810196 0xa447d84cb05fe 0x41c5748054809b)))) (q (q (q (w 0x206c4ec869d11e2 0x282c448804d0f2a 0x312c36086690d4e 0xa447d84cb1712) (w 0xbfc485804711f2 0xf9a026c09911e6 0x148435a8abf1b16 0x12bc25f8af909b2)) (q (w 0x1a4423388b3184a 0x21bc02ac04711f2 0x8f2026c90b009a 0x140c19e405f8a46) (w 0x17c1bd824880c7 0x259c4488a890202 0x374257805111e6 0x1a6c0268ac910de))) (q (q (w 0x11c47c802911f6 0xfbc0698c74809b 0x29644f684f31122 0xbb440c80bf141a) (w 0x242c3528b05004e 0x19633b86950d22 0x41407d81970f75 0x19e02388f908ce)) (q (w 0x2a240138a2513d9 0x1a5434880651216 0x14cc47880671afa 0x1a6c0a1812515f2) (w 0xa447d857502fe 0x23e423381bf194e 0x9e479804d008e 0x282447882331121)))))))) (q (q (q (q (w 0x19a4485837b1416 0x31fc3608b050962 0x23cc013886f01de 0x15d40df82050d72) (w 0x119c01488fb009a 0x9e028804711f2 0x11c47c8c530495 0xb84224404d8002)) (q (w 0x10c434e824b1a32 0x64402684f30a86 0x132c028800111e6 0x11c47c802911f6) (w 0x20d43ed88311546 0xcdc4484065804e 0x1444ef805f11e6 0x13448584f3095e))) (q (q (w 0x283402388f900aa 0x9c4188aa31056 0x3982013c06510de 0x23e401389090576) (w 0x13bc2a1404d808e 0x20a450687db09ee 0xe2c43388191046 0x5fc47f824b1c86)) (q (w 0xcdc28181dd0892 0x23f4026889112c2 0x23040c8890b0002 0x13b4730886f081a) (w 0xa447d88f50982 0x9c484804711f2 0x812026c05111e6 0x23cc01488fb12c2)))) (q (w 0x11c47c804d00a2 0xa0c29081b48053 0x309c45981d30766 0x119c013890900a3) (w 0x21ba02ac04711f2 0x9c48480291b96 0x154485804711f2 0x53)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,2040039),(2,1044958823239434373),(3,140752589529248),(5,138555176583265),(6,163),(7,119860593524869),(8,8191286701821508419719),(9,1040432129907859521),(10,119860593524871),(11,1843415),(12,119860593524883),(13,53174251830726748555092991984527925277),(19,11275313273),(20,11275280415),(21,16979533911),(22,139654150996065),(24,1139532216121892960),(26,40805157581136411987640359),(27,14161658060),(30,4685909879624235917343),(32,886458763716739102561779728391),(34,37782510824075525559132180),(35,11275280471),(36,519972560299795228375286837202176205438980),(37,9408911459111648346271),(38,14832435321),(39,6490997537929994744333775015698461),(40,1148557007630516392),(41,113812608000135),(45,1376356),(46,29318849481636657039179805),(47,1004420928095191199),(49,1720444883153936415),(55,15570878597),(58,77380661402831324217852123),(64,11363757329598631878676),(65,68177841971287),(73,126113435359428612),(84,11601929382714265939000422430406207455094871834653),(89,1135044009724805217),(90,262472003489930288054682533909),(91,15827698258648691277843),(92,1153054010859167904),(93,15503908999),(96,100067571884085),(97,116010960257179),(106,1080985970789310621),(108,923326994590113926),(109,19647332212729982784610326),(113,92369514045574),(114,92368977051700),(119,1135012670489198653),(122,51509329287318229683920250671667920900),(127,131956026753228),(132,139100906020916),(133,999917328065093779),(135,999917328669073543),(136,9445881516150521921696),(137,4686036011203349512252),(143,38388006954214600514904086),(144,68009789011172395167416465),(146,14698127508),(149,1753254225954763819422961832527388271059811970501207703556),(152,9224385467181551575197),(154,108202919607636519910367311),(156,1711436586065436741),(157,16108003553),(159,14905469169393964777511),(160,1144014372185055295),(162,32038674285319895036256262),(163,7708078258839841491549495354630173),(164,36573843384974869593858077),(169,15369732311),(170,8892375598501475713157),(179,1148557009912447198),(180,114859759342613973703311405),(181,140202431144086),(182,62870636590030026458628232),(199,1148557009375387855),(209,9408852910117939150934),(216,1148541613997547677),(218,76472749431397802812129414),(219,1148557009375518910),(220,1148550411231920335),(222,19647258425753688349073437),(223,1220660),(224,8560329699926749085863),(225,886463599641382996314285588558),(226,15101100189),(231,96718751479049958212427805),(234,1720453),(235,10801235123717297160016109384839168021),(239,2150187977402386592745276683116550),(240,118208775200839),(244,1008926177124515936),(245,589386673847065438610858665177499052711982),(246,1720444882952609847),(248,1117016417478754424),(251,127008023134391),(254,8080394567646874599564),(255,9371891814639795150901),(257,614076294640225619794312962101),(259,37782141889190203077427231),(260,314474552821352054828417941533),(263,9076843046387410665607),(264,1769972931565568044),(265,13909417049207180025878),(268,864795044049289269),(269,14362280022),(270,139103053660256),(271,14647106643980540108804),(272,1139537164662710374),(273,38388006967746293205286972),(274,102266259734690),(278,140204712927451),(280,77380661434359819607441570),(282,76473745681695617137836085),(283,7084410015748688412725),(285,1384500),(292,74960485185574416478797877),(294,933445177628094913627862581301),(295,421967749342159459622661977496996930535428),(296,1052364497245899770231578312751),(299,1085495067438268552),(300,631415919036265032420110344324),(302,990895282651799685),(304,1148544913472413903),(305,1139547610023706843),(306,14020390255875379257397),(308,5172631012590173320292931610271797),(318,8412728730136951906404),(319,9408979024647776305248),(321,981902929958592674),(323,7932996257091933094033),(324,2150098845719558045365482201071620),(326,3164365419753325190078576009142301),(328,1387141674538803220),(331,116009349562505),(333,792350539227586715109288321053),(334,15100780691),(337,15348254055017117622289),(340,132505782591621),(342,77380587629366377950445736),(343,131956496613585),(347,37781330218940160975093792),(349,14430101663),(351,13154099221),(353,9150575938799622209656),(359,77682855991268429306069103),(360,38385793119740276307656724),(365,126035128867268016761905172),(366,864783497432113213),(367,314474552784620701765276704800),(368,1085494518219407493),(371,93095183987895063867220021),(377,4611978784842451255318),(380,140754603155697),(385,1139547611030364308),(387,6247244621162348395399592877989894),(388,114859316620751259287593005),(390,1013423726283423879),(391,126035977494082992298827836),(393,1139514621251829917),(394,633902378359595188228338614447),(395,37782916774043986040168465),(396,38388006967746290789048373),(397,1842008532686258180),(398,1153045214363123871),(401,9298154361448183603253),(416,16107044928),(418,118479379190005248588890142),(421,1720444882952806462),(427,67),(431,9408956492909435781240),(433,314470925933374897526839713823),(435,1121523861839396960),(436,933438225492970886117168898080),(442,1085498367583903910),(448,765085332285368784425711026229),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(457,9408961005855582781600),(460,8560325195772399239301),(468,1468220762757849094),(475,2040001),(477,140202430685341),(478,8523395679379461947524),(491,1085495068646211720),(492,15053020595190753755202),(500,1153060608935755995),(504,13134644792563942072388),(505,1135030266232430748),(516,123709890871464),(519,9445881522746920943823),(521,77078356160951921304895650),(525,262472305979671133941301526556),(529,127557309087879),(561,4686036004055584063548),(575,106389051208812818512216095),(579,13825712261),(581,119687567288493311217205314),(583,8620910540316525224013882622099503),(586,122060220711062),(589,140202162249863),(596,8486529181490973843486),(597,37781330218940160975044630),(598,9335137989766461898914),(599,1679517),(615,19647258425752038611853334),(617,1148540514217558175),(618,3456759802611396243640586916833859183545827332),(626,140204713058509),(627,38387453448309597328900127),(635,1720444883154198590),(640,132506654629974),(663,139104395993298),(664,1144037465621446814),(666,1071984270166769830),(672,314474552489409746191610511415),(686,15436906723),(690,8195039304452853096163089016373292),(695,9408920465212465315952),(700,140754603155685),(707,77078319244940828349309135),(708,2039860),(710,1802373),(713,123705595445384),(714,9372026984762030350542),(727,1139537163924217958),(742,1139533865389334624),(747,1148550411634393254),(748,9482761497892474323009),(750,14093884491595489198127),(756,980563363679048018061489979436),(759,557139516642199178836859674678),(760,59847953106111429574983815),(762,123709756670111),(764,77380661380295180246335647),(765,633898146676441616215547707565),(767,132506654990502),(771,633901471333153050184327495884),(775,108203030288100962167349295),(776,279807698323392388059114111008),(780,9298194966416557285481),(781,2535600816101920712779843645120541),(782,2251609940124150302693580440264748),(787,87971467542661),(789,1153045214430625941),(791,633902378470275652120437309614),(792,918838238302544004),(795,8523125425466923597956),(796,9371954918371362455710),(797,132506722082952),(799,38387859393794253418905662),(802,111225344864159682556985361),(804,139104395993293),(815,7084369465202650300469),(823,1878068121400131634),(828,1148550411634614491),(830,9408979020254294057170),(841,131951194325124),(847,314473343821745462803484106781),(859,9408947493956987871391),(862,1139548160517578940),(872,626472622134718654160500687036),(883,981897982155915292),(886,1153061708313116862),(910,1751936540138848260),(911,4612235510912603635741),(912,1787965337157812228),(913,1148550411231420573),(914,8264852992934283845665),(915,1823994134176776196),(918,15385147558008749203476),(919,12655038443398636167190),(920,124826276857169123924820030),(921,3514653),(922,11843318661460032880688),(923,3137845),(926,3481873),(928,9408695262138332397718),(929,3219733),(931,38385793119740276307787796),(933,3318043),(936,3547421),(937,1148554809277931677),(938,232751467765222564116929134614),(939,3547423),(941,4686036011203080978492),(943,1148550411231821983),(946,673467491848248150193405566990),(949,1783483730447679532),(950,1819512527466643500),(952,14942340130748496445506),(957,262463237744553761983627837444),(960,3547445),(961,38388006895667805359087654),(965,16711868551),(966,3547447),(967,4685968444011913281567),(968,88517128732700),(974,3547457),(975,4612194975767178092576),(976,1008924524165496928),(977,11363649242107862032389),(978,127008962699430),(979,1139543212715417788),(982,3318087),(983,122060220711071),(985,628947897159989211547749826710),(986,3318105),(988,5172638446277990141194655717916862),(991,15237433991083321770006),(993,11437553318590417379366),(1000,9150233644881338966047),(1002,1143994578694602878),(1005,3514721),(1006,19647332235249081842401300),(1009,3416421),(1012,123709957578897),(1013,3383655),(1015,11363757335096324431892),(1018,4828255632155160073100154185134072239816581159),(1020,1026940575633997924),(1022,15100780677),(1023,139104933036273),(1025,5497674726698989838389),(1030,3481969),(1033,1860053722890649650),(1035,9445872513350320750740),(1043,1148550411231936732),(1046,1144031964371361887),(1053,4464580475937112850464),(1055,115463853326531619520241686),(1056,1108005919286091926),(1057,8782545832198088765692615363829798),(1060,1157565308946088000),(1061,15385147566806989807669),(1064,26296534923593984359268383),(1066,11806208975238309601309),(1068,132506655137927),(1075,544994935452770372),(1078,37781330218939061262123040),(1083,15101173908),(1084,14094442994028134785086),(1089,140203907621023),(1100,15101173893),(1101,122105418783589787157012497),(1112,1008889338518044702),(1115,11806479219254303629329),(1116,13577312602188096593959),(1119,1139533865456238620),(1120,17114521807),(1121,1134992872366907445),(1122,14093884496544365289527),(1128,38388007003775639509983263),(1132,127008694296791),(1133,123709756686484),(1134,1396163717401862163),(1136,1144046262788145295),(1139,2576128491667288936085707345477676),(1140,8191336271656999207062),(1147,1117012568181407864),(1174,13208765033582005379170),(1186,11437373174605322534943),(1192,633902378027486230457500319903),(1198,1445725307562344510),(1200,4685909879623765975069),(1201,130302598029444),(1203,4686035998006323879967),(1204,4686035992508094652447),(1205,1148557009039925468),(1207,1148541615004549255),(1208,140204713017569),(1209,1153061709319733421),(1211,1116972980930379896),(1215,77380587588826833874034836),(1228,15237582609869884022815),(1235,1080990369707925609),(1240,77380587633858430155210914),(1250,14905446628856175190060),(1260,11806208974138932191261),(1263,1720444885033271358),(1265,140752589545631),(1269,3383607),(1270,14093884498192760234015),(1271,3416445),(1274,1071984270166614182),(1276,9445872508401713160340),(1279,16846127252),(1281,1396149973036736534),(1282,11437373172956055117855),(1285,17114521759),(1286,3383679),(1289,83021986971678),(1295,983104),(1299,1148557007965921468),(1301,3121473),(1302,1153054010859307228),(1304,1148557009912299708),(1306,983092),(1308,140204713124072),(1312,524342),(1317,127008023134358),(1320,15101214925),(1326,1148557008301686972),(1327,8486529217774857560160),(1328,88521222651934),(1332,10603724830),(1334,1153054010859290784),(1335,1387138925356941332),(1340,262470492037476332793191841836),(1341,968383332164452484),(1344,4464580473187998277652),(1345,14765711508),(1347,77078356174462170967818414),(1350,127557107761288),(1351,3416373),(1352,876598),(1354,9445872508949925167261),(1355,11806479192865823432736),(1356,13758603411),(1358,19647258416744840498020384),(1360,88521222914078),(1362,4464580475937247166496),(1366,314470321470415540720478142508),(1369,9335052421375286984858),(1370,140204712927420),(1372,15033368672),(1376,118207634505758),(1378,37783433305389451108974621),(1380,14020097521897922011165),(1382,13758603412),(1383,1445688469291941908),(1385,3456759802610970310560007358970267057571020804),(1392,1139537163991171100),(1393,38385793119740276106379296),(1396,15503909014),(1399,38387896201690914952200230),(1405,1387141674270367780),(1408,1396149973036736550),(1411,38388006895662307465281567),(1412,27918278760),(1413,8855464076159572877366),(1415,4686036011203483729982),(1416,19647332235247982129446932),(1417,9445818464106941382829),(1424,130857387729111),(1430,1720444882952634419),(1431,9408947493956786569375),(1434,9445881516150320652447),(1435,1396146124611698710),(1439,1711436585125765173),(1440,8117414157133750182035),(1444,7084252354570109820981),(1445,1387176309222187028),(1446,936835043887792261),(1448,16913473660),(1449,11437274089915827929119),(1456,14765162565),(1460,8486529194685113376822),(1466,16711483446),(1468,135254360244374),(1470,9150553435095270719608),(1471,4686036011203080994878),(1472,11806425167262682431505),(1476,14020088505352482988085),(1478,1153060607928934560),(1479,14020088513050473963580),(1480,9372081014208897974367),(1491,633901773896658352168423358624),(1495,8855256897381701705751),(1503,32040297616812779986280454),(1506,1085494518890414216),(1509,1720444885033402430),(1510,1085494518889906311),(1511,14093884498192089227295),(1512,9297978755151536250903),(1514,435612606965043340591911241923478046261254),(1516,11437553330685045284895),(1518,36573843258872980180303901),(1520,11275509894),(1522,74357719601440902302277839),(1525,11437373174605322559519),(1526,767595366621231942009599991839),(1527,36573843258876828940754973),(1529,9372026978707803414633),(1530,8855464076159304409142),(1531,9298240002412830990441),(1532,1153060608063275196),(1545,1008892638194090080),(1546,1085469776657326242),(1550,14093884489946423025695),(1554,140202162667727),(1555,16980263117),(1556,9150589481488032718968),(1559,123705863176220),(1561,14765555869),(1562,8302034753244129132560),(1563,7637744768020833730696),(1565,122060220391559),(1570,1108003719927292039),(1572,1711436584052031547),(1574,9150553421901131186296),(1577,15503966423),(1579,9445818464106471358633),(1581,11363649248705133297709),(1582,1711436584052072507),(1583,8228216236355917185054),(1590,1720444882952659003),(1592,8228216230858358964254),(1596,118207567093831),(1598,1720444884026376251),(1599,9298167939327006572692),(1601,1148557009375428796),(1603,981902380337037398),(1607,9408956502805039865976),(1610,9335169515514481582200),(1612,74961333834901890245099640),(1613,15237582613718174720022),(1614,1153060607593316540),(1615,1139547059999326328),(1618,8892402622299001897102),(1619,14094540948),(1620,1044962121573073032),(1621,1085494518219407496),(1622,1117025213370474616),(1623,1116980128896811128),(1624,633902378211985201893505482950),(1626,38387195225417763256680495),(1627,8228216242957416915008),(1629,9150598490336890331256),(1630,9150598493085333971064),(1634,1108003719927685279),(1638,127557309087877),(1640,9408956492908697215096),(1641,1720444885033402462),(1643,886453928013460644046087569414),(1645,87421308928054),(1649,711647912471830561),(1651,11437445232199360462895),(1653,140202431144134),(1654,9408947495606859612358),(1656,14020088513050138124341),(1657,206716307038309),(1658,756683909819277361),(1662,15975452360722967076886),(1663,1035950524204638342),(1674,13135149190774271000644),(1681,14093884491596093440062),(1685,1148557009912316094),(1691,1153045214430617793),(1694,14765670533),(1700,631425893485965129096285642909),(1701,16979828869),(1702,14765236357),(1705,123709958094993),(1708,716158662347915399),(1710,14020088513049064284205),(1711,1108018014988288207),(1712,1148545463832297679),(1716,15369650324),(1719,11437553318590417354774),(1720,11437553318590417379350),(1721,9445881516149314142367),(1724,8855464099249048592480),(1727,87421241950353),(1728,15385147558008279416877),(1729,17114800369),(1731,139102650605716),(1734,435580207154399965940830382033066233430045),(1735,19647332235249081641074710),(1736,14093884498192558989367),(1743,1108007568553951367),(1745,11806353092075787255839),(1747,9408956494009484279928),(1754,8560325195776425787526),(1758,1387141674270367764),(1760,11363487112521276694548),(1763,16980304077),(1764,16980263069),(1765,16980304029),(1766,1085495067438252168),(1768,14698111124),(1769,1013430876330262687),(1771,11806488200064943972400),(1773,1153061706366836926),(1775,15503909011),(1776,1396198901773951026),(1781,11806353092076257116189),(1785,71946493676246669305866396131615981574),(1790,74962293160180313788874872),(1792,8892344050210917433480),(1794,20871848040),(1800,7637744768021773295752),(1806,1076474674043977864),(1811,990880989202079892),(1812,131957302001805),(1814,38386863053417298511839264),(1817,1044962120431427623),(1821,314470925933311831188131192863),(1828,9371981942711529709673),(1832,8855464061865653248028),(1835,11437661439067005837365),(1840,139103053660328),(1841,16979828883),(1854,96725429056282854917668884),(1863,122406174444905658178387972),(1865,123155302629472),(1870,139104395993248),(1879,127557309071505),(1881,1000352269977598010409483690016),(1885,139099093852317),(1891,1044962121035686024),(1895,8486529200182671515712),(1898,8855464081656862548032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570405 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224402f8c3b17c1 0x309c0268a830052 0x23e423380271212 0x6d42494027808e) (w 0x3314622805f01fe 0x119c45987ff184e 0xa601389070d16 0x38c072896110dd)) (q (w 0x9c48383b711e6 0x1362338050808f 0x11c1b18d6911f9 0x784026890b0a06) (w 0x1ffc00b890511f6 0xedc479800311fe 0x9c483868b08ce 0x3982023c0291122))) (q (q (w 0x33d40a9839500a6 0x182c1b1878f11fa 0x241447d890b03c2 0x23fc3ff8017009a) (w 0x22441db88f30006 0x11c6cf84f30052 0x119c01389070d16 0x2cc00b88fa8053)) (q (w 0xa601389070052 0xb3447883191469 0xedc479800311fe 0x23f2023c027120e) (w 0xb34483404d8b82 0x1c3c5164051804e 0x1552029c027120e 0x10242228055833e)))) (q (q (q (w 0x11c482870f00a6 0xaba023c027120e 0xc029854f00ea 0x11c48586fd0d0e) (w 0x13202fc027120e 0x23cc67a83170bc2 0x213c0138907076e 0x13417c8904809b)) (q (w 0x14e41b386fd0342 0x241c485875310de 0x4441c9404d804e 0x1bf402f84c1009a) (w 0x9c48380471216 0x14c157854e808f 0x2d4438384df04c6 0x11e0138907008e))) (q (q (w 0x13619780f101b5 0x16240d4886f16ea 0x23e41db88f30302 0x224401389070052) (w 0x11440904053808e 0xdb467a82dd01de 0x21143ce833709ce 0x242401488f9179e)) (q (w 0x9c48383b711e6 0x17c0c38c3480bf 0x1c3c167890b120a 0x15442a987070dfa) (w 0x241c1db88f300a6 0x14e0238891004e 0x1624166820711e1 0xa447c83b711e6))))) (q (q (q (q (w 0x23cc0c18027120e 0x24240138907076e 0x14c26f84e110de 0x1572023c0471122) (w 0x2f84342847d0ada 0x5e400880c30182 0x398421686af0006 0x1bcc45986870462)) (q (w 0x28d41668a3902ce 0x23ec0058d2b06a6 0x460138907008e 0x66c4278cf50c89) (w 0x22443cc880d0022 0x36c0268deb01ce 0xb3451a88f105fa 0xa447c8a390b36))) (q (q (w 0xedc47981910286 0x24143048d2b064a 0x1a1c1188e610c46 0x2c0b386f31166) (w 0x9c483804711f6 0x1e7400d804e8023 0xc47f8d23108a 0x20b4485800b11f2)) (q (w 0x50402388fb0052 0xedc479801100a2 0x12200dc027120e 0x17450680cb0392) (w 0x3cc65a879305a2 0xa3c47e8deb01d6 0x162411a82fd01b6 0x50400d89050ffe)))) (q (q (q (w 0x242c416805111e2 0x23d448081910022 0xa447c83b711e6 0x23ec005800311fe) (w 0x460138907008e 0x6e3ff86751b91 0x242c71d8ebb1121 0x3742c488170de6)) (q (w 0x23cc00188ff1166 0x6c48288f109da 0x23ec005801110de 0xedc01488f9008e) (w 0x241c1668027120e 0xabc3154011804e 0x1c1c26f830307d2 0x401389070c6a))) (q (q (w 0x37ac17e8588808f 0x211475d879d10de 0x1b4c19885311a46 0x23cc00188ff1166) (w 0x442798029076e 0x23ec4788027120e 0x16244834049808e 0x134448404f804e)) (q (w 0x13a443784d30322 0x23e41db88f309da 0x4401389070052 0x86411b8a8680a7) (w 0x28c44b9881701ba 0x242c379804f00a6 0x23c402388fb0092 0x241c31a83b70006)))))) (q (q (q (q (q (w 0x1962023c051004e 0xab4730841f0852 0x1c1400885bd0be6 0x9c4838047120a) (w 0x87c0f6876a8093 0x1e4c01081c9141a 0x37ac02e80db1622 0x13e14782fd0322)) (q (w 0x32d4027852f11f5 0x6c4378589051e 0x1a34485814111e2 0x23f43ff8d830cea) (w 0x240402389050092 0x23e41db88f311ea 0x241c00188ff0052 0x6e00884f3004e))) (q (q (w 0x1e3433784851ae1 0x1a944ef8845107a 0xa447c890b0282 0x23fc2ac801109e6) (w 0x241c1db88f30006 0xa3c00d8909004e 0x9a4482404791e2 0x1624478804705f2)) (q (w 0xedc4798003059a 0x9c483801b0016 0x23746f9404791fa 0x2bbc42281e70f1a) (w 0x50417f828f1b22 0x1a94166858911e2 0xc47f88f51216 0x9c48383b711e6)))) (q (q (q (w 0x44279802911f2 0x11c2af801b1212 0x9c48380470af2 0xfc416e8b608053) (w 0x1f8c48285450446 0xedc1678cd3107a 0xa437e890b0e1e 0x44279800b11f6)) (q (w 0xc47f801b1212 0x2e02d8027120e 0x1772008c0430289 0x8a457d401b866a) (w 0x19943d481c2804f 0xa663e86d70422 0x10e580803f1405 0xc4a023c6691b01))) (q (q (w 0x112c2fb8a95062a 0x199468a86ce8093 0xfa407f404f8d46 0x137c0008d371d3a) (w 0x14638681af171a 0x2f92029c2d50015 0x67c74e405b8842 0x258c35886ce80bf)) (q (w 0x28c2288cbb0c62 0x60c02640658156 0x18bc10c86cc809b 0xce450240678d5e) (w 0x1ce198824c80d3 0x137c27281a3104d 0x305462d810880eb 0x18241298c57177e))))) (q (q (q (q (w 0x31b459686db007e 0x23e45068c9b151e 0x38b43c987950b3e 0x261c176836d154a) (w 0x251c19887091196 0x16ba03cc98300a2 0xe2c64388671abe 0x32742ef86710d62)) (q (w 0x1e43d38bf90d9a 0x1924516818109e6 0x1c2426f898314da 0x449780751322) (w 0x1e6165800a80eb 0x33cc2d74087925e 0x23e416580748113 0xaa41e5408b8436))) (q (q (w 0x18dc2808692811f 0x3ec0828976812b 0x2660468976812f 0x2a04dc0011351) (w 0x4499406180c2 0x29616c800a8147 0x29e18584cb0d85 0x2562418ddf0129)) (q (w 0x2c63c687f51601 0x2652059c00114bd 0x266c2d08d790f4a 0x357c54681e8817f) (w 0x233c33f84b7052e 0x148c0f440c18b66 0x6d414140c38a52 0x34e1d984671b8e)))) (q (q (q (w 0x21a2049c0210125 0x1c9206bc1910316 0xac43d40e199c6 0x119c069849281c7) (w 0x3be00b89a081cb 0x3fa07cc02b125d 0xe0a081c5210a4e 0x171c0054105801a)) (q (w 0x43622a82ae8213 0x43a088c5170345 0x1464061410f8a52 0x4662ea82648187) (w 0x1ee2090c52704c1 0xdfc05a41238006 0x4be0a1828c816b 0x1a7a099c5d10c39))) (q (q (w 0xbfc16d41378306 0x506140800a827b 0x2a0a2c5c90015 0x16ec00541518b6a) (w 0x566142800a82a7 0x2a0adc27b0015 0x1c400541678416 0x1de03b800a80e3)) (q (w 0x2a035c06b0015 0x7cc005416f83de 0x5e611d800a82ef 0xf3a005c20d0015) (w 0x44a5417f80ee 0x1dc08483ce8307 0x65e3478cec8313 0x1a4c00683850311))))))) (q (q (q (q (q (q (w 0xd0c5014105820a 0x341c2858e8313 0x1f541c486930c3e 0x6ca0cec69302a2) (w 0x115465441a182b2 0x5040ad82248347 0xf6c47288e88283 0x10cc23f415b87c6)) (q (w 0x6ae5678eb2834f 0xf420d6c0090731 0x4120d9c0770212 0x24b424a406180c2) (w 0x1b5c07384f30cca 0x1e341a18a030c7e 0x206450687eb104a 0x33320dac60b0d3a))) (q (q (w 0x2541d885950842 0x1dc4ca8b2102ee 0x166c2d08d79017e 0x62449840bf8c6a) (w 0x38140c4c0e7020e 0x1b4c4cd80bf15d2 0x21f4189815e817f 0x5bc256894910aa)) (q (w 0x267c36d860906ea 0x1e4c42286d90d4a 0x13cc31c84b90686 0x124c49889eb0f1a) (w 0xcc01781070312 0xaa41e787b308da 0x1b4c170806d0882 0xec434a88cf02c6)))) (q (q (q (w 0xef2019c0bf0b66 0xcc3d08a4b0182 0x1a541d88ddf017e 0x1e845bc4033919e) (w 0x3060298948817f 0x267c6e5887d026e 0x13cc0198a5f11a2 0x2fe05f86991262)) (q (w 0x5be566812503d1 0x121c67584d904b1 0x23040f441899182 0x5ba0ddc8cf0312) (w 0x81c550416f81ba 0x3b1c52f41c38302 0x38440c869d0b36 0x58c5f5820713d6))) (q (q (w 0x3f407b810481c3 0x49c07088b081fb 0x30403c89310386 0x37346bc40e180ee) (w 0xeb46da41c38b36 0xc3c4cd808f0212 0xe5c0e1869d1036 0x30417f80e10012)) (q (w 0x44c980dd00ee 0xf8c2e6899f1302 0x5bc06e8acd0376 0xcbc55240e182f2) (w 0x6ee19787dc82df 0x11bc030c06b00c1 0x2ae20e1c499151a 0x17644a440e181c2))))) (q (q (q (q (w 0x73616b8a390d42 0x2124513840f0439 0xc2c17e899f1292 0x7320e8c46705da) (w 0x2d2c0df41cd8d0e 0x27bc1878b8f018e 0x76603c893083a7 0x9b400541db9502)) (q (w 0x13540f181c706d6 0xa3c4218afb18b6 0x76c06580c903b2 0x1e343ce899712be) (w 0x1e040e9899b0212 0x260434e881b104a 0x267c0008993060a 0x5e403b8a0b0b9a))) (q (q (w 0x227c070887d133a 0x5160a281cc83b7 0x2ca0e6c0e103b6 0x7360e68ab90af6) (w 0x76e1da81770a69 0x37440ce80f70189 0x27d433f8c7f03aa 0x76c34786d30b22)) (q (w 0x112c01b40c58c3e 0xe5c0ea83f307a6 0x3dc08e819d1c4e 0xe5c0aa411d80ee) (w 0x2cbc63f846b033a 0x49c0c082b7064a 0x1a3c3698179023a 0x78c30f81db00ee)))) (q (q (q (w 0x4760ed8e93018a 0x17344cf80131262 0x233c6bc861f1416 0x26742cd889f01c2) (w 0x5560e689950006 0x74c4cd861f0239 0x24c4412881b0f02 0x54c18280130d3a)) (q (w 0x17344c98155133e 0xc4ce8a0b0002 0x233c44f81cd132a 0x762001c0e110fa) (w 0x260443e8179009a 0x7445f789308027 0x452f817900f2 0xec403787a0823b))) (q (q (w 0x4c08e815315d2 0x5144ce401390fa 0xe07080030026 0x1a74063830f1035) (w 0xc06040139502 0x1e4417e8aa48007 0x370443e406f8302 0x7a4141825681c3)) (q (w 0x31e4398411d919e 0x5e20a2ca0d1a46 0x292c080889f0066 0x32ac225811d08da) (w 0x26842cd8d7914be 0xae2019c0010006 0x1e3419882131c66 0x107c0f4411d904a)))))) (q (q (q (q (q (w 0x39c525849508da 0x268454683d1023a 0x54c1d880c10006 0x1e449880330d3a) (w 0x31c60980e0823b 0x2a94074828881c3 0x384093818100de 0x35c4021848f01ce)) (q (w 0xcc44cb895f051e 0x20943c0878d1042 0x24c434e88190fd6 0xc4d080c100f2) (w 0x7408e899502f2 0x1252004c0330012 0x1e84000889f017e 0xecc00189a10012))) (q (q (w 0x2fe45f899e803b 0x49c06387ef1b82 0xcc400e816300de 0xcc34e88250f02) (w 0x1e8400189a10182 0x1e4498828f0012 0x2a5c09b80be803b 0x384093818100de)) (q (w 0x1e74198828f003a 0xcc34e88250f02 0x268406080791262 0x5e400487a10006) (w 0x17ac09c85668013 0x19ac14a825311ce 0x27bc6b782b902d2 0x12243ce878d0fc6)))) (q (q (q (w 0x2dfc58788251036 0x7635283310d3a 0x33c40738cfd106d 0x6040638563024e) (w 0xb7c17f87ef15f6 0x742cf81790702 0x26042e6899f0d4a 0xcc400089930012)) (q (w 0x265c4af80791262 0x2ae406080031342 0x2c45ea400980ee 0x10c1b588dd19ce) (w 0x1e343ce832d051e 0x8c537401d8f02 0x8441a24023804a 0xce17b8290804b))) (q (q (w 0x1be2f681c90ad1 0x1a4429084db0461 0x42430f81da8163 0x3060008618817f) (w 0x3c00c80150209 0x5618e851d001f 0x15542a984d10219 0x386288800e8033)) (q (w 0x47600380190a36 0x3a08cc1191385 0x1bd40c780b10092 0x36407f40498d5e) (w 0x126c080824902d6 0x122058c00d0576 0x39c12740498d22 0x1e8c74789c481b3))))) (q (q (q (q (w 0x4e617e8deb1b82 0xdb4021822b03bd 0x62c1978da3048e 0x2a3407f415596a6) (w 0x54c03b8ceb0242 0x1a3c65840ff8762 0x4840a085fa8243 0x1a3c28f86b712a2)) (q (w 0x1bfc33c81510c3e 0x2c60ca80b08243 0x2e3408681110aa9 0x31220a0c6f7045a) (w 0xbf45f7416985ee 0x1af20cec8a9110a 0x31c2008dbd05da 0x7362748ca708f2))) (q (q (w 0x1a446e3810301c9 0xbfc0e940e5801a 0x24ec49480a3127e 0x74626b800e8207) (w 0x125c07d81d50209 0x3ee34884671b3e 0x62453d8a990505 0x76600688c1090e)) (q (w 0x22b444488c317dd 0x5ba0eec93f12ae 0x21cc43482ff01ae 0x37c08240d790ea) (w 0x6fe0df8ca682df 0x6144ab8dcb10e9 0x1e40ee41858316 0x3c29584af1b8e)))) (q (q (q (w 0x77607d85270a42 0x149c29084af001d 0x1e0408141df81f6 0x1a7409788251036) (w 0x3ec295807901ae 0x186c49440d78d72 0x3fc03c84cb129a 0x77c06b895310ea)) (q (w 0x269a06bc35703ba 0x35c097c0ff0002 0x2284461801281af 0x12bc09781dd18e2) (w 0x22a46e380790002 0x14ac36980d718be 0x3ec2938521001e 0x42403b863a81af))) (q (q (w 0x1e542b1884a825f 0x77e097800e83bb 0x1484007812f01ad 0x35e02980fb0a4e) (w 0x6fa0f0c2ff1691 0x1484007846701ae 0x145c00180fb0a4e 0x2314548400381f6)) (q (w 0x39f206bc5d50ba2 0xd7a07dc79d0f02 0x34348841309ca 0x7a607289d2837f) (w 0x34f461480d31931 0x274c4b088ab1b8e 0x342338887037e 0x32620f4c1e903df)))))))) (q (q (q (q (q (q (q (w 0x46e383e90506 0x258438c88ab1a7a 0xd940f781e90da6 0x3423388870a72) (w 0x26d42ce809a83d3 0x372c26081e88137 0x7be17e82d083d3 0x21b20f4c0a503d1)) (q (w 0x75e0dd832f03ae 0x6241618acd11ed 0x342338c8f184a 0x132c44384c113a6) (w 0x9220f9c1e913a2 0x313406e819500f2 0x7cc4b388ab1a9a 0x132c44383650982))) (q (q (w 0x24f20f9c1e913a2 0x2b345be80c70376 0x7640c488f716f2 0x62c4e98691184a) (w 0xf60068467007a 0x2ba44e982231369 0x35462684f30a56 0x35344d4803d1156)) (q (w 0x221c0f989cb0002 0x13044e884cb05fe 0x220201ec0a503d2 0x3402440d581ba) (w 0x3443c581048093 0x13042338d3d1506 0x76600089aa8313 0x220f4c2211329)))) (q (q (q (w 0xf601e81f3802e 0xcc44f58e570289 0x7d64ae836c828b 0x62401e805312a9) (w 0xf8c1d5808e807b 0x1ae243806b072e 0x23e0c78c9f037d 0x8920c4c54b07a5)) (q (w 0x341c3418f801a 0x7e60068282837f 0x3aea0fdc00d1361 0x347134201801a) (w 0x82e0068296840b 0xa1a106c00d0825 0x3453d4213801a 0x85e0068d48842b))) (q (q (w 0x34a10cc00d0bf1 0x3409040d3801a 0x5143c981ce801b 0x28ac5c4412185fa) (w 0x274445585e113b2 0x4844e980e51416 0xf4000809b1352 0x26e4da82fd1396)) (q (w 0x24f2072c52702b5 0x287c04d812180f2 0x1eba04dc887133a 0x274c4b088ab1852) (w 0x1dc0a980ff151a 0x267450f809b0762 0x7ba04dc017110e 0x32c07a41458322))))) (q (q (q (q (w 0x51407ac28f0192 0x2b8c3c981e713d6 0x274c4b08331039e 0x26c4ba8483011e) (w 0x221c0c8828f05fa 0x1aa46c0877a811f 0x3a40f287950196 0x27640dd871f01da)) (q (w 0x22ac19784cf037a 0xf410489d31416 0xa3c17e8975137e 0x23c4e8409b8322) (w 0x26d409088870136 0x32aa047c99d143e 0x21045258cad0416 0x26e6ef86950202))) (q (q (w 0x2ec23381d512ed 0x357a047c08f1bbe 0x41c0fb87b30cfe 0x702083c3b10d2a) (w 0x175c675867f195a 0x5c0474145832e 0x56e6e589d0811f 0x23c03c893d0632)) (q (w 0x65e4e589d3143e 0x2741ec801f0635 0x3a40b284f9013e 0xad40d3854303ce) (w 0x27ac39e87db16a6 0x10f43c987990f36 0x62c14782751702 0x59c056401f865e)))) (q (q (q (w 0x84c22680850386 0xfac00f8865034a 0xf4072816b11ee 0x1dc34889bf12ea) (w 0x23c03c893d143e 0x325425589d0803f 0x69403f825d186e 0x368c5c0826d10ca)) (q (w 0x363c4f582ed0f26 0x7c0738097056a 0x2c4455818b065e 0x287c49e8365051e) (w 0x272c047807700f2 0x7e4ce89b5032e 0x33c10a8a8d1931 0x65408082490c4e))) (q (q (w 0xeac0d9407f811e 0x3a439040858882 0x259c0ad409781da 0x1e403f88ab013b) (w 0xd940848077011e 0x17a204fc99d13a6 0x1e5404b89ef1b02 0x2a5c588802103ca)) (q (w 0xbfc43682b70956 0x27c197804913a2 0xa3c03f88ab0316 0x42403b8079127a) (w 0x23c4df8975007a 0x26d400f8365133a 0x23a00fc017143e 0x2364086403d813a)))))) (q (q (q (q (q (w 0x1fc455803d133a 0x287c1e889d306ca 0x54c03b80ff00f2 0x1eca01ec01f0762) (w 0x21142ff878d1bc2 0x1a5458389ed03c6 0xa3c0ad83430762 0x23c4e98107127a)) (q (w 0x7c01e809b1156 0xec40a24049933a 0x144bb407f8b66 0x1fc02488d910b2) (w 0x377c1d8803d0b66 0x13740074005803e 0xf617e81ce803f 0x12024c0171335))) (q (q (w 0x4340d84005814a 0x23e39a837280ff 0x209a04dccd1042d 0x37c04c409d89c2) (w 0x2666bf817d01a2 0x2442218b4d195d 0xcc414780a8813f 0x13b406e897e8153)) (q (w 0x44d480a9110e 0x26fc4ba89cb0e32 0x13f450f83650a72 0x144c689d113a6) (w 0x1c9c09f86da8153 0x32401f86ad141a 0x7d43c981cb0392 0x1740f78e2d01b6)))) (q (q (q (w 0xa3c0c882fd007a 0xebc21140ad8662 0x2c6084812f006e 0x398c0928977195a) (w 0x221c06e8d4b1b92 0x2a400089a9015a 0x287c4df897513a2 0x144c689d309fa)) (q (w 0x2a417f85408153 0x26344e98a1f0662 0x3440b740a9800a 0x482068c08d015b) (w 0xb8c55940a98152 0x19d46b9818f11ee 0x320c10681fb12e6 0x1bd459a84e50d5e))) (q (q (w 0x36c62d89c481bf 0x1dc43ca821f151e 0xa3c0c88d8d0916 0x22aa072c4fb09ea) (w 0x320c176809b10a2 0x26e4c684ed09ca 0xbfc54b889b06e5 0x1dc406581aa81db)) (q (w 0x13d417e828f01ca 0x54c4da40cb89f6 0x71c064800b09aa 0x7242ce813281cb) (w 0xa3c54e808f0c22 0xdc0ea408f864e 0x66c04c8caf1c22 0x23c136827510ca))))) (q (q (q (q (w 0xfac2f180db064a 0x13ec06584890a7a 0x26344df897509e6 0x44d48005127a) (w 0x23e50f82fd1396 0xec38e873900b1 0x3243b2814b0142 0x1cf43ed82a70a86)) (q (w 0x1e643cd81cb151e 0x10f41b98a9d0f2a 0xee17e828f04ea 0x2ac0be844d19a1) (w 0x2b4588808d064a 0x16341028caf018e 0xa3c0548e11193e 0x6b202cc19b143e))) (q (q (w 0x32bc0b38c9f1d8e 0xa9c0638d7f040a 0x9b41b98795151e 0x287c147800500b2) (w 0x166432819b00ee 0x1e8c0f1826d01c9 0x37ac1b98afb054e 0x1e743c687811086)) (q (w 0x17843cf80a7106e 0xec02c89d10996 0x26fc4ba82fd011e 0x24f41478005131a) (w 0x272c00089a9143e 0x376c70e403b80ee 0x12ac1cb83250dda 0x334447b80e7195e)))) (q (q (q (w 0xeec12489d10e36 0x37410084af032a 0x14e403b803b110e 0x24f450f80a906ca) (w 0x1b44714815e8077 0x374176812909da 0x221c6c7875513a2 0x13419780f1040e)) (q (w 0x14e401d88ab09fe 0xa3c002898d06ca 0xee0008a1f127a 0x188c2208b130431) (w 0x16637a80df193e 0x29e44e286a90e3d 0x324096408f8ee2 0x1e043a882a7029e))) (q (q (w 0x1f43a580a7106e 0xa3c04789c50bd6 0x1f619684cb05fa 0x23e6c082710545) (w 0x1f6265828f00fa 0x5b4757802f195d 0x66c0ac84590132 0xc9403e809990ca)) (q (w 0x13ec24480db05e6 0x26344df897509ea 0x26a450f893d000a 0x274403b81630002) (w 0x4240978cd100b2 0x26d2050c0a90076 0x27ac062876d19ce 0x72c06386a90e4e))))))) (q (q (q (q (q (q (w 0x3cc3c981e30392 0x21b4022871f01d6 0x25d406d8deb056e 0x144c68539137e) (w 0x44d4893d051e 0x274450f888705fa 0x4240978cd100b2 0x1efa022c0a90076)) (q (w 0x72c41583a1043e 0x32b456286c10366 0x25d425386a708c2 0x24f41478005131a) (w 0x287c17e80011352 0x32426a40a78996 0x1e0439689b50f46 0x1f7c3eb81230f1a))) (q (q (w 0x10d447b85430d6a 0x1dac053807d081a 0xd9429c89bf12ea 0xa3c002898d0152) (w 0x4bc17e80011352 0xc944e884cb0076 0x287c49e8327065a 0x287c49e828f011e)) (q (w 0xc9404c89d10996 0x334402c80a1008a 0x2a403b812f0212 0x11644381630076) (w 0x1b41cb810907a5 0xeec1248cad195e 0xd9402280dd032a 0x11601d80a9143e)))) (q (q (q (w 0x81c443809b13a1 0xec02288ab009a 0xa3c002898d0152 0x23da01dca1f127a) (w 0x12bc1dd8249013e 0x219444388ab01ba 0x6040c981910316 0x2a450f83650076)) (q (w 0x1c0c08e403b80f2 0x278c00388f6808b 0x19202cc19f063a 0x9b413a8865011a) (w 0x163406380ad0e8e 0x16438984df040a 0x22ac0cf82fd1396 0xd944c68887009a))) (q (q (w 0x274c01d899d000a 0x16649e8a1f00ee 0x22dc063813d0f29 0x354c65788650492) (w 0x134455819f0b1a 0x141b2898d127a 0x267409d89a90bc2 0xf4a032c9cb0076)) (q (w 0x21941cb8e1102ce 0x1e7412488b7195e 0x2e241868837015a 0x19426081f10a96) (w 0x47409d89a90bc2 0x274403b851f1396 0x134455819f04fe 0xd944c6893d110e))))) (q (q (q (q (w 0x1644ce8005143e 0xfdc6d340598076 0x81a032c5530aae 0x369c4e887e90fa2) (w 0x6a4002898d04fe 0x1b601d899d095e 0x12940f687b50ac9 0x316c03689d30a16)) (q (w 0x1e143c68a8f108a 0x26a465788ab17d6 0x26fc09d87fd0b26 0xa3c01d899d131a) (w 0x16403b80051396 0x80a02cc93d143e 0x5640388e0101a2 0xc746fe406d833e))) (q (q (w 0x67c37f875f0172 0x2440f8855080fb 0x1c4700806d02e6 0x634432845b02b2) (w 0x274403e89d30412 0x24f44df819f00be 0x267402c8a1f06ca 0x134455405f8076)) (q (w 0x287c002898d00be 0x37f42a8405f927a 0x22640178cbd03fa 0x3740e284e10352) (w 0x164c14e806080db 0xec4ce806d195e 0x274c37f806480db 0x2fac3c68845179e)))) (q (q (q (w 0x3a744e8806d1156 0x221c0d484e1038a 0x2674002898d00be 0x16450f893d0076) (w 0x6bc022400580f2 0x1605280048077 0x26da02cc0011345 0x38c444405f8b5e)) (q (w 0xcc15f816880cb 0x206c4f788250f02 0x1b602889468067 0x462c180110b09) (w 0x2502036c06d131d 0x2612038c92f0006 0x263a03ec9b90006 0x22ba046c9d50006))) (q (q (w 0x251a047c89d0006 0x24fa048c9590006 0x9c6eb409981f2 0x10c049402785f6) (w 0x35c40a387ef15f6 0x74204dc2ff0662 0x7a4440409f89d2 0x158433740a1936e)) (q (w 0x20943c0881b054a 0x1b60368980814b 0x29e4c88d871115 0x2364054c10d1951) (w 0x26b400189828157 0x262c00189ce8173 0x3584314804a8197 0x1fe1dd807e8097)))))) (q (q (q (q (q (w 0x4d2068c083130d 0x231401486db0cca 0xea2014c33101ae 0x1eb40088cd70c2a) (w 0x4610887610eda 0x19a06fc00301dd 0x29440ab8675046e 0x153c08884e510ee)) (q (w 0x1bdc0a08243021a 0x26444b58a5d045a 0x37c2e6802b0062 0x1c00a4067800a) (w 0xc43d40078032 0xeec00740159116 0x11c6ae40198096 0x4c4007404793de))) (q (q (w 0x21dc6e989ff006e 0x2212071c19909c2 0x222c4408869001a 0x22a40718884801b) (w 0x2740dc80e081cb 0x21dc27080e3115e 0x3c2688826813b 0x222c43485870a3e)) (q (w 0x3940848001013a 0x134400f409d90ee 0x42400088270b0e 0x2284071887e803f) (w 0x25e04b876a81c7 0x14a4087810b0209 0x135c04f839703f2 0x3962338a8308fa)))) (q (q (q (w 0xf5c5e683970209 0x4f2075c10900c2 0xbfc2f0830f018e 0x265400b898481df) (w 0x1d0c26780cc81e7 0x1f240e580e71426 0x128415282a7024e 0xcc416f83810302)) (q (w 0xbfc00786791322 0x251c1cb83ad015e 0x2f14075828f015a 0x24bc42c805307ae) (w 0x166c00280091306 0x2be097807700f2 0x25406186390b19 0x2ec62981a3010a))) (q (q (w 0x21603b80050006 0x2403a80af131d 0x166c002812f010a 0x22c4c7407580f2) (w 0x1244c540858012 0x12600080f300ea 0x35e44c180770155 0x142d186350b36)) (q (w 0xeb421f83d080eb 0x76c47080568117 0x9240678105076a 0x35c40f180e70c4e) (w 0x1dc002869b0f86 0x124000807480af 0x1242d1805880eb 0x77a024c075000a))))) (q (q (q (q (w 0x1a7403989910cf2 0x22c4a38079125e 0xd5c002807700a6 0x2144c5898502a2) (w 0x16602480091316 0xd5c09b80f51b81 0xcc4021828f0f02 0x1434e88250f1a)) (q (w 0x1dc0a980a880eb 0x16600b8058810b 0x24d404d80750141 0x1e343c089ef00f2) (w 0x12434e88251036 0x286002807d135e 0x251a02cc0590011 0x178467880a980a6))) (q (q (w 0x22c02b40ab8d4a 0x21ec03b81530352 0x14403c892f00ea 0x27bc055898f00da) (w 0x1a74412881b0f1a 0x1400486350da6 0x3bc58440519306 0x1c2036c00500af)) (q (w 0x8dc0bb81170e82 0x3740568ba71502 0x1a0c1768243018e 0x19f455a89f90062) (w 0x263c4b886f70d5e 0x260c31a836500da 0x2400280511322 0x16402489850152)))) (q (q (q (w 0x12646c80848063 0xc2028c0310142 0x14c4a640318092 0x2402880310093) (w 0x236c00740318002 0x3ac05683ad08d6 0x1dc42c8bc5025e 0x1e449d40518012)) (q (w 0x7aa036c05100b3 0x158c6788837003a 0xbfc1ab88a1114a 0x3ac07b8248803b) (w 0x2160cf80050d36 0x36f457d80c7003a 0xbfc4b483810d3a 0x241ab86a500e6))) (q (q (w 0xd9400282b10062 0x21141a5408b8662 0x35c4397848d0f1a 0xe840428bd11722) (w 0x1dc42c8bc5015a 0xac15886d30906 0x22c1988365000a 0x225a045c0310012)) (q (w 0x216402980ad010a 0x22c029895712d2 0xac03682b10012 0x1a042c0050062) (w 0x1a6c1b2808b8e26 0x2860cf80050da6 0x27344b488a90682 0xc4004802b010a))))))))) (q (q (q (q (q (q (q (w 0x2fd2036c00500da 0x216002863500f2 0x21408980791615 0x216002863505fe) (w 0xac0428079127d 0x2bea042c0050062 0x2841c0869d003a 0x1a944b4807305fe)) (q (w 0xc4015800906ae 0x15200ec331000a 0x6c456843109e6 0x266440687c31172) (w 0x20843c681eb141a 0x20c34e88251032 0xcc400e8bf71356 0x1a6c1b28713010a))) (q (q (w 0xac31a86d306ae 0x6e0188009000a 0x18d4369869b0115 0xac029819f000a) (w 0x29a40188009000a 0x2fdc702401d8036 0x290400e896917b2 0x14018802b0036)) (q (w 0x181a00dc06d0c6a 0x1bfc30f8455025e 0x1640a880791282 0x3b403d8726803b) (w 0x4a40c680b7029a 0x1ccc3ca817b10c6 0x1dfc54786e30be2 0xe40bb81db076a)))) (q (q (q (w 0x31c056811b1b7a 0x273417f89bb06ae 0x15603b80050056 0x1662c683970311) (w 0x16407e8055024d 0x147c03f8007001a 0xc40048163033e 0x354a006c077139e)) (q (w 0x138425788630ade 0x133c1038e51030e 0x166c0068baf1152 0x273c00e828f0562) (w 0xac02889cd05fe 0x1401880090036 0x22a40a9800c80ab 0x1a74412878d17da))) (q (q (w 0x74158805100aa 0xc4004801b0056 0x2fd402b400d800a 0x1424180991266) (w 0x1e5414d401d8c6a 0x5dc1da8a8f0be2 0x49c06380ad1b7a 0x1c728805901fa)) (q (w 0x168c2cd819f00fe 0x1431a807705fe 0x354c76380e080a3 0x61c27084af10be) (w 0x228402682071ca2 0x168c5f9807700a2 0x18d4015859b17ee 0x1360028079003a))))) (q (q (q (q (w 0x3f44618803024d 0x1c389805900fe 0x1434d807702a6 0x2a02028c19f06ca) (w 0x1406380dd1186 0x13431a805080ab 0xac0068079003a 0x1401880090036)) (q (w 0x228407788ac80a3 0x206c3c6894500a2 0xa3c026869d104a 0xac0068079003a) (w 0xc400480050036 0x3a026ca41001b 0x4bc4ac83ad0cf2 0x14603b8053178a))) (q (q (w 0x145f9803b1da9 0x1b6029895880af 0x2cdc19f80350229 0x5740738a05017a) (w 0x138406e8593112e 0xc2c0f08c2f00fe 0x4c1848b3f05da 0x252c4a789570bc2)) (q (w 0xac4004802b0906 0x27bc41287810f1a 0x14018869d1036 0x241a0803b00ee) (w 0x134028805700da 0x36004801b001a 0x31c06e808110e9 0x36000800c8037)))) (q (q (q (w 0x3f43f780c70491 0xcc44518381033e 0x1402f869b12d2 0xd649a83650906) (w 0x26e400f896f19fd 0x4bc1e881ad006a 0x342d784550212 0xc40048483000a)) (q (w 0x269c009403580ee 0x1e449a80351366 0xc4241805f05fe 0x400689a3000a) (w 0x252006c00d0092 0xec405d817f072e 0x21c018c15300ee 0x214c0cd8202806b))) (q (q (w 0x65466d82488077 0x3424f80348093 0x3201ac0050af6 0x146002804d893e) (w 0x136002857b0099 0xa9a02bc1550019 0x118a02fc2a50126 0x1ce16f85630a7e)) (q (w 0x9d40638d7f10b5 0x168c5098bdd1502 0x6dc04f80cb0b1a 0x260c4c880050096) (w 0x1ee0b182fd0002 0x1e4c4f5804301e9 0x1ec1928deb1622 0x644147835702c6)))))) (q (q (q (q (q (w 0x684124407b85fa 0x31c0e380cb0016 0x1742d181e301ce 0x2fbc0de84cf0376) (w 0xbf403d808f065e 0x14e434d81430322 0xac41b2857b001a 0x1dc0028035051e)) (q (w 0xc4000898302a6 0x19fc6b0803680f7 0x1ec00a84af1b92 0xc44c88153000a) (w 0x4e2d1801280f7 0xc940258b2f001d 0x14e406281e3056e 0x4bc3478153006a))) (q (q (w 0x50c05f80ad0c3e 0x3e2bd800d0322 0x21545f781dd00b9 0x132c007808f065e) (w 0x2644147857b001a 0x263c17f80130196 0xc4000898300f6 0x3292007c005006a)) (q (w 0x321c0b88175075a 0x640ca83bb0492 0x6630f80050d36 0x64047818b03ad) (w 0x4bc056800f002a 0xbfc00980cb017e 0x26444c1807b131e 0xac41b2857b001a)))) (q (q (q (w 0x40028035051e 0x3424f81530062 0x3d2007c0050af6 0xb443c9803f13d6) (w 0x258401e80db15c6 0xa3c1ab819105fa 0x16c10740158662 0x19d433f8037037e)) (q (w 0x12bc6e48e631a96 0x66002898f00ca 0xe0415280730d39 0x5400c82ff049a) (w 0x15ec00683571306 0xc40008005051e 0xd4007833102a6 0x15ec0068005093e))) (q (q (w 0x6624f8004801f 0x1340078031128d 0x3564349400f80a6 0x1204391802f00c2) (w 0xc8c46181611682 0x92017c19f05da 0x3f450183970066 0x225c530824901ce)) (q (w 0x1e3400282b10d36 0x9641287810036 0x220c0f0801312a5 0x253c0028897004a) (w 0x254a009c18312b2 0x225c00988830c1e 0x1bc40c87eb12b2 0x1434e881b0fc6))))) (q (q (q (q (w 0x254a009c1830ab2 0x71437f838b07e2 0x60c6178875023a 0x1e8c064824e804b) (w 0x1a407880250102 0x1e043f1806f0026 0x1564412881b0f1a 0x256476781830d3a)) (q (w 0xa3c0028357129e 0x74c07140138002 0x362012c001013a 0x524124804718ba) (w 0xac41ab869b0302 0x1454080c913de 0x8a426a403185fe 0x324018883b152e))) (q (q (w 0x2bec08c8021004a 0x1e343c089ef17d6 0x2a04412881b0f3a 0xa3c1ab869d00aa) (w 0xac028801305fe 0x1fe2009c00f000a 0x7c09785870a22 0x166c724859f134e)) (q (w 0x3c00c80090026 0x1401580510002 0x32426a8a028027 0x222454080e70f46) (w 0x67c03f802f0492 0x316c45680190012 0x20943c6878117d6 0x27540ec869d00aa)))) (q (q (q (w 0x4c06080d112ae 0x3c1ab869b00a2 0x14015828f0562 0x6bc022806c8027) (w 0x127c00983650012 0x284c1244013800a 0xdcc1b58181065e 0x6b40f1800b04da)) (q (w 0x71c010810915a6 0x3bc3f78afb0196 0xd5c34d82e705fe 0x206c4c380770562) (w 0x15643c680410f3a 0x251c62d88190fd6 0x1a744128781051e 0x1f400080b90b3e))) (q (q (w 0x2e002800f0026 0xa3c62d83570271 0x2a94176804e8043 0xe2c0c5832f1026) (w 0x3724619889d08be 0x8403284ed0402 0x251c005898f00ce 0x1f8c3c0879d130e)) (q (w 0x20943c680411036 0x1a7440c87eb0ab2 0xa3c00080b90b3e 0x14007801300fa) (w 0x4e520800b80a6 0x96002869b0091 0x11544b78cff07a1 0x4bc00c8009003e))))))) (q (q (q (q (q (q (w 0x250400e893b0212 0x14015800b001e 0x1e400980770002 0x7e03c80988027) (w 0x2e0058013010d 0x142428281490835 0x2dfc55285cf07ea 0xd5c00281130eb6)) (q (w 0x162009c33105fe 0x1c07e87130212 0x1e040cf801b0492 0x1a740098825112e) (w 0x1dc01586d30d36 0x1e00289690032 0x3f42a884770491 0x4bc22a827d033e))) (q (q (w 0x12a42cf81ad07ae 0x25a4003859b134e 0x2400680770d36 0x3c00580010032) (w 0x17d42f74007800a 0x28345e78895033e 0x4bc22a88190982 0xbfc49d869d0eb6)) (q (w 0x1c494801d16d2 0x1400780190012 0x1e02980010016 0x39c004819f0491) (w 0x255c02a8d710032 0x1e345ec88ad0d36 0xac04c869d104a 0x1c0608053000a)))) (q (q (q (w 0x14015800b001e 0x106405a400780f2 0x2dfc58785eb014a 0x167c34e81131502) (w 0xa3c19880011306 0xbfc00286a5130e 0x1c4c2800b010e 0x2600380a9001e)) (q (w 0x41464384410161 0x398c6e481251316 0x182c06e8d4b159a 0x1d4013802900ca) (w 0x1fac3c0879d0b3e 0x2834412878d04a2 0x2614005828f1032 0x44c180891042))) (q (q (w 0x140038009131e 0x7c00380a9001e 0x29a003c0050012 0x3bc020808d0042) (w 0x32c00080b90ab2 0xa3c4e38483005a 0xc0ff8dbd018e 0x24406f800508ce)) (q (w 0x206c24189b900e2 0x20943c0878d0f3a 0xc34e88190fd6 0x260038005001e) (w 0x2e65b80d30929 0x22b444481950491 0x120c03a869b00aa 0x20943c68d7101ce))))) (q (q (q (q (w 0x2400280070d3a 0x9c4063803a801b 0x4e002869b01f6 0x4605680390021) (w 0x225c53081010491 0x6c56489ed10ea 0x20943c080050d36 0x2064506881b13de)) (q (w 0x2b0400540199252 0x119c0ea8c27112e 0x18c04b883e8017 0xc1c0e4800b0a06) (w 0x255c6e588750f46 0x9442ac80410032 0x253c4948183051e 0x1e344108357129a))) (q (q (w 0x28343f588250f02 0x3c003869d1032 0x92005c0050012 0x21cc44a806b01ba) (w 0x26c56489670206 0x20943c0878d0d72 0x2c06b881b13de 0x2434e8819141a)) (q (w 0x30ea00cc005000e 0x39437380ad0a46 0x372c0e688690576 0x642338781001a) (w 0x39c43c848300ea 0xcc4412878d1ae2 0x206450680090016 0x3600380050d3a)))) (q (q (q (w 0x1b3c0ce85f310fd 0xfd443381d91b96 0x9dc21c85430982 0x2ab410880230eea) (w 0x307407482510256 0x15c0da8da30a06 0xbbc0068163030a 0x39c02f887905da)) (q (w 0x9c6b8804309ee 0xd5c147833100ea 0x1d5c3c6879d1042 0x208c3ed88250f02) (w 0x2064506800b01ae 0x1c24180090d3a 0x392006c019000a 0x2b0419580130022))) (q (q (w 0x37ac1b48373112a 0x21cc32f819112c2 0x372c61381d50ab2 0x3449a893f0146) (w 0x120c00580d70032 0x28343f588250f3a 0x14007869d1032 0x7cc004800708ce)) (q (w 0x372443f4009800e 0x1423380c10002 0x142cf8007001e 0x3657089b68017) (w 0x1c24180150015 0x120c0078015001a 0x2ca005c009000e 0x1c00b8005001e)))))) (q (q (q (w 0x2e004800b001b 0x24008c00116d1 0x2e005800f000a 0x4e4a6859f0305) (w 0x240058005001e 0x2f2c39b805e8017 0xbfc0f3857d023e 0x92200bc331051e)) (q (w 0x4040ca80050d36 0x5c451888101aa 0x120c3c18967002a 0x2c004800f000e) (w 0x3c0088009001a 0x140098009000a 0x3922005c009001e 0x3c004800b0002))) (w 0x14c00280070006 0x17900f2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h76 h92 h100 h106 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570405 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3820,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1018,(R u101 Z1937 101),Z2798⟩,⟨⟨Z286,Z3954,Z286,Z286⟩,Z1221,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z545 76),(R Z4028 u20 20),(R u76 Z545 76),(R u76 Z545 76)⟩,Z1514,Z2391,Z3299⟩,⟨⟨Z777,Z4124,Z777,Z777⟩,(R u37 (R u1 Z1678 1) 37),Z2610,Z3570⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1069 85),(R u101 Z1987 101),Z2838⟩,⟨⟨Z379,Z3973,Z379,Z379⟩,Z1282,(R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R u76 Z602 76),Z4046,(R u76 Z602 76),(R u76 Z602 76)⟩,Z1549,Z2420,Z3321⟩,⟨⟨Z812,Z4140,Z812,Z812⟩,Z1765,Z2652,Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3884,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1110 85),(R u100 Z2043 100),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z449 65),Z3989,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1377 92),Z2329,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z670 u69 69),Z4064,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1571,(R u44 Z2448 44),Z3412⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4157,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u100 Z1845 100),(R u100 Z2687 100),Z3719⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3913,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1166 85),(R u57 Z2076 57),Z2910⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4010,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,(R u85 Z1478 85),(R u106 Z2368 106),Z3245⟩,⟨⟨Z723,Z4086,Z723,Z723⟩,Z1602,Z2548,Z3500⟩,⟨Z934,(R u101 Z1894 101),Z2764,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1030 92),(R u101 Z1941 101),Z2806⟩,⟨⟨(R Z298 u69 69),Z3959,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1230,(R u44 Z2177 44),(R u121 Z3027 121)⟩,⟨⟨Z550,(R Z4032 u20 20),Z550,Z550⟩,Z1518,Z2399,Z3304⟩,⟨⟨Z786,Z4128,Z786,Z786⟩,(R u101 (R u65 Z1704 65) 101),(R Z2620 u59 59),Z3577⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),(R u101 Z1998 101),Z2849⟩,⟨⟨Z403,Z3977,Z403,Z403⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2278 37),(R u57 Z3112 57)⟩,⟨⟨Z618,Z4050,Z618,Z618⟩,Z1556,Z2426,Z3327⟩,⟨⟨(R u76 Z816 76),Z4145,(R u76 Z816 76),(R u76 Z816 76)⟩,(R Z1787 u36 36),Z2674,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3897,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1131 21),(R u100 Z2048 100),Z2886⟩,⟨⟨Z465,Z3997,Z465,Z465⟩,(R u92 (R u76 Z1426 76) 92),Z2344,(R Z3205 u122 122)⟩,⟨⟨Z687,Z4070,Z687,Z687⟩,Z1586,Z2471,Z3445⟩,⟨⟨Z901,Z4161,Z901,Z901⟩,(R (R u100 Z1865 100) u108 108),(R u100 Z2693 100),Z3726⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3940,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1171 85),(R u121 (R u106 Z2096 106) 121),(R u57 Z2925 57)⟩,⟨⟨Z524,Z4014,Z524,Z524⟩,(R u85 Z1493 85),(R u106 Z2372 106),Z3259⟩,⟨⟨Z748,Z4090,Z748,Z748⟩,(R Z1627 u28 28),(R Z2563 u58 58),Z3519⟩,⟨(R Z957 u20 20),(R u101 (R Z1904 u69 69) 101),Z2768,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),Z2814⟩,⟨⟨Z335,(R Z3963 u20 20),Z335,Z335⟩,(R u57 Z1242 57),Z2215,(R u121 Z3037 121)⟩,⟨⟨Z557,Z4036,Z557,Z557⟩,Z1533,Z2411,Z3310⟩,⟨⟨Z793,Z4132,Z793,Z793⟩,(R u100 Z1750 100),Z2642,Z3608⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1085 21),Z2011,Z2856⟩,⟨⟨(R u1 Z408 1),(R Z3981 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1341,(R u101 Z2304 101),(R u121 Z3137 121)⟩,⟨⟨Z648,Z4056,Z648,Z648⟩,Z1560,Z2431,Z3335⟩,⟨⟨Z823,Z4149,Z823,Z823⟩,(R u100 Z1799 100),Z2678,Z3663⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3901,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1141 21),Z2052,Z2894⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4001,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R u92 (R u76 Z1434 76) 92),(R u106 Z2356 106),(R Z3210 u122 122)⟩,⟨⟨Z697,Z4074,Z697,Z697⟩,Z1592,(R Z2483 u108 108),Z3458⟩,⟨⟨Z922,Z4165,Z922,Z922⟩,(R (R u100 Z1869 100) u108 108),(R u37 (R u21 Z2716 21) 37),Z3742⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3944,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1196,(R u121 Z2109 121),(R u121 Z2935 121)⟩,⟨⟨Z531,(R Z4018 u20 20),Z531,Z531⟩,Z1503,Z2379,Z3263⟩,⟨⟨Z767,Z4095,Z767,Z767⟩,(R (R Z1631 u28 28) u64 64),(R Z2588 u122 122),Z3540⟩,⟨Z971,(R u37 Z1910 37),Z2777,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1064 85),(R u37 Z1972 37),Z2829⟩,⟨⟨(R Z349 u69 69),Z3967,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1265 121),(R Z2220 u108 108),(R u121 Z3041 121)⟩,⟨⟨(R u76 Z593 76),Z4042,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1544,Z2415,Z3315⟩,⟨⟨Z807,Z4136,Z807,Z807⟩,(R u100 Z1754 100),Z2646,Z3617⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,(R u85 Z1106 85),Z2026,Z2865⟩,⟨⟨(R u65 Z434 65),Z3985,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2317 101),Z3158⟩,⟨⟨(R Z665 u69 69),Z4060,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1565,Z2435,Z3351⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4153,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1809,Z2682,Z3670⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3905,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,Z1154,(R u100 Z2056 100),Z2906⟩,⟨⟨(R u76 Z496 76),Z4006,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u92 (R u76 Z1440 76) 92),(R u106 Z2362 106),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z718,Z4078,Z718,Z718⟩,Z1598,(R u57 Z2490 57),Z3488⟩,⟨Z928,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101),Z3761⟩⟩,⟨⟨⟨Z247,Z3948,Z247,Z247⟩,Z1214,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z2939 121)⟩,⟨⟨(R u76 Z541 76),(R Z4024 u20 20),(R u76 Z541 76),(R u76 Z541 76)⟩,Z1510,Z2386,Z3294⟩,⟨⟨Z772,Z4099,Z772,Z772⟩,Z1659,(R Z2593 u122 122),Z3564⟩,⟨Z982,(R u101 Z1933 101),Z2794,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3821,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u92 Z1020 92),(R u101 Z1938 101),Z2802⟩,⟨⟨Z287,Z3956,Z287,Z287⟩,Z1223,Z2170,(R u121 Z2944 121)⟩,⟨⟨(R u76 Z546 76),(R Z4029 u20 20),(R u76 Z546 76),(R u76 Z546 76)⟩,Z1515,Z2392,Z3300⟩,⟨⟨Z780,Z4125,Z780,Z780⟩,(R u101 (R u65 Z1692 65) 101),(R Z2615 u59 59),Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1073 85),(R u101 Z1988 101),Z2840⟩,⟨⟨Z400,Z3974,Z400,Z400⟩,Z1288,(R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44),Z3105⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4047,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z1552,Z2421,Z3322⟩,⟨⟨Z813,Z4141,Z813,Z813⟩,Z1782,Z2658,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1111 85),(R u100 Z2044 100),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z450 65),Z3990,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1384,Z2332,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z671,Z4065,Z671,Z671⟩,Z1572,(R Z2459 u64 64),Z3413⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4158,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u100 Z1848 100),(R u100 Z2689 100),Z3722⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3914,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1168 85),(R u57 Z2080 57),Z2911⟩,⟨⟨(R u106 Z503 106),Z4011,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u85 Z1481 85),Z2369,Z3246⟩,⟨⟨Z724,Z4087,Z724,Z724⟩,Z1604,Z2554,Z3501⟩,⟨Z936,(R u101 Z1895 101),Z2765,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z1033 92),Z1957,Z2811⟩,⟨⟨(R Z323 u5 5),Z3960,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1232,(R u44 Z2179 44),(R u121 Z3028 121)⟩,⟨⟨Z551,(R Z4033 u20 20),Z551,Z551⟩,Z1519,Z2401,Z3305⟩,⟨⟨Z787,Z4129,Z787,Z787⟩,Z1712,Z2630,Z3578⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1078 21),(R u101 Z1999 101),Z2851⟩,⟨⟨Z404,Z3978,Z404,Z404⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2281 37),(R u57 Z3117 57)⟩,⟨⟨(R Z643 u5 5),Z4051,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1557,Z2427,Z3328⟩,⟨⟨Z818,Z4146,Z818,Z818⟩,(R u100 Z1796 100),Z2675,Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3898,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1132 21),(R u100 Z2049 100),Z2887⟩,⟨⟨Z476,Z3998,Z476,Z476⟩,(R u92 (R u76 Z1428 76) 92),Z2345,(R Z3206 u122 122)⟩,⟨⟨Z689,Z4071,Z689,Z689⟩,Z1588,Z2475,Z3447⟩,⟨⟨Z903,Z4162,Z903,Z903⟩,(R (R u100 Z1866 100) u108 108),Z2695,Z3727⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3941,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1180,(R u121 (R u106 Z2100 106) 121),(R u57 Z2927 57)⟩,⟨⟨Z528,Z4015,Z528,Z528⟩,Z1496,(R u106 Z2373 106),Z3260⟩,⟨⟨Z749,Z4091,Z749,Z749⟩,(R (R Z1628 u28 28) u64 64),(R Z2565 u58 58),Z3521⟩,⟨(R Z959 u20 20),Z1905,Z2770,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1060 85),(R u37 Z1961 37),Z2815⟩,⟨⟨Z343,Z3964,Z343,Z343⟩,(R u57 Z1245 57),(R Z2217 u108 108),(R u121 Z3038 121)⟩,⟨⟨Z558,Z4037,Z558,Z558⟩,Z1536,Z2412,Z3312⟩,⟨⟨Z797,Z4133,Z797,Z797⟩,(R u100 Z1751 100),Z2643,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),Z2019,Z2858⟩,⟨⟨(R u1 Z411 1),(R Z3982 u20 20),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2310 101),(R u121 Z3138 121)⟩,⟨⟨Z651,Z4057,Z651,Z651⟩,Z1561,Z2432,Z3337⟩,⟨⟨Z827,Z4150,Z827,Z827⟩,(R u100 Z1800 100),(R u100 Z2679 100),Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3902,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1142 21),Z2053,Z2898⟩,⟨⟨Z491,Z4002,Z491,Z491⟩,(R u92 (R u76 Z1436 76) 92),Z2358,Z3211⟩,⟨⟨Z701,Z4075,Z701,Z701⟩,Z1595,(R Z2484 u108 108),Z3460⟩,⟨⟨Z923,Z4166,Z923,Z923⟩,(R (R u100 Z1870 100) u108 108),(R u37 (R u21 Z2719 21) 37),Z3745⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3945,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1197,(R u106 Z2148 106),(R u121 Z2936 121)⟩,⟨⟨Z532,(R Z4019 u20 20),Z532,Z532⟩,Z1504,Z2382,Z3291⟩,⟨⟨Z768,Z4096,Z768,Z768⟩,(R (R Z1632 u28 28) u64 64),(R Z2589 u122 122),Z3545⟩,⟨Z972,(R u37 Z1911 37),Z2790,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3859,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1065 85),(R u37 Z1974 37),Z2830⟩,⟨⟨(R Z352 u69 69),Z3968,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1271 121),(R Z2221 u108 108),Z3052⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4043,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1546,Z2416,Z3316⟩,⟨⟨(R u76 Z808 76),Z4137,(R u76 Z808 76),(R u76 Z808 76)⟩,(R u106 Z1755 106),Z2647,Z3618⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1107 85),Z2027,Z2866⟩,⟨⟨(R u65 Z437 65),Z3986,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1372 92),(R u101 Z2320 101),Z3166⟩,⟨⟨(R Z666 u69 69),Z4061,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1566,(R u44 Z2436 44),Z3388⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4154,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1810,(R u100 Z2683 100),Z3701⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3908,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1156 85),Z2057,Z2907⟩,⟨⟨(R u76 Z497 76),Z4007,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u92 Z1442 92),Z2365,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z719,Z4083,Z719,Z719⟩,Z1599,(R u121 Z2516 121),Z3489⟩,⟨Z929,(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101),Z3762⟩⟩,⟨⟨⟨Z258,Z3951,Z258,Z258⟩,Z1215,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z2940 121)⟩,⟨⟨(R u76 Z542 76),(R Z4025 u20 20),(R u76 Z542 76),(R u76 Z542 76)⟩,Z1511,Z2387,Z3295⟩,⟨⟨Z773,Z4100,Z773,Z773⟩,(R u37 (R u1 Z1666 1) 37),Z2594,Z3566⟩,⟨Z983,(R u101 Z1934 101),Z2795,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u92 Z1026 92),(R u101 Z1939 101),Z2803⟩,⟨⟨Z288,Z3957,Z288,Z288⟩,Z1227,(R u44 Z2174 44),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u76 Z547 76),(R Z4030 u20 20),(R u76 Z547 76),(R u76 Z547 76)⟩,Z1516,Z2394,Z3301⟩,⟨⟨Z781,Z4126,Z781,Z781⟩,(R u101 (R u65 Z1698 65) 101),(R Z2616 u59 59),Z3574⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),Z2841⟩,⟨⟨Z401,Z3975,Z401,Z401⟩,(R (R Z1310 u28 28) u58 58),(R u44 (R (R (R Z2249 u12 12) u36 36) u42 42) 44),(R u57 Z3106 57)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4048,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1553,Z2424,Z3323⟩,⟨⟨(R u76 Z814 76),Z4143,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1784,(R (R Z2672 u20 20) u36 36),Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1112 85),Z2045,(R Z2884 u64 64)⟩,⟨⟨Z455,Z3991,Z455,Z455⟩,Z1393,Z2339,Z3198⟩,⟨⟨Z678,Z4066,Z678,Z678⟩,Z1577,Z2464,Z3427⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4159,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u100 Z1850 100),(R u100 Z2690 100),Z3724⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3915,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1169 85),(R Z2086 u42 42),(R u57 Z2923 57)⟩,⟨⟨(R u106 Z505 106),Z4012,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u85 Z1487 85),Z2370,Z3247⟩,⟨⟨Z742,Z4088,Z742,Z742⟩,Z1606,Z2560,Z3505⟩,⟨Z954,(R u101 Z1896 101),Z2766,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1038,Z1958,Z2812⟩,⟨⟨Z331,Z3961,Z331,Z331⟩,Z1235,(R Z2196 u59 59),(R u121 Z3029 121)⟩,⟨⟨Z554,Z4034,Z554,Z554⟩,Z1520,Z2402,Z3306⟩,⟨⟨Z791,Z4130,Z791,Z791⟩,(R (R Z1734 u36 36) u42 42),Z2639,Z3579⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1080 21),(R u101 Z2000 101),Z2853⟩,⟨⟨Z405,Z3979,Z405,Z405⟩,(R u92 Z1325 92),(R u37 Z2287 37),(R u57 Z3118 57)⟩,⟨⟨(R Z644 u5 5),Z4052,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1558,Z2428,Z3331⟩,⟨⟨(R u76 Z821 76),Z4147,(R u76 Z821 76),(R u76 Z821 76)⟩,(R u100 Z1797 100),(R u100 Z2676 100),Z3649⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3899,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),(R u100 Z2050 100),Z2888⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3999,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R u92 (R u76 Z1430 76) 92),Z2349,(R Z3207 u122 122)⟩,⟨⟨Z692,Z4072,Z692,Z692⟩,Z1589,Z2477,Z3452⟩,⟨⟨(R Z906 u20 20),Z4163,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u100 Z1867 100),Z2700,Z3729⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3942,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1182,(R u121 Z2102 121),(R u57 Z2928 57)⟩,⟨⟨Z529,Z4016,Z529,Z529⟩,Z1500,(R u106 Z2374 106),Z3261⟩,⟨⟨Z755,Z4092,Z755,Z755⟩,(R (R Z1629 u28 28) u64 64),Z2570,Z3524⟩,⟨Z968,(R u37 Z1906 37),Z2771,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3835,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1061 85),(R u37 Z1969 37),Z2823⟩,⟨⟨Z344,Z3965,Z344,Z344⟩,(R u57 Z1248 57),(R Z2218 u108 108),(R u121 Z3039 121)⟩,⟨⟨Z564,Z4040,Z564,Z564⟩,Z1539,Z2413,Z3313⟩,⟨⟨(R u76 Z804 76),Z4134,(R u76 Z804 76),(R u76 Z804 76)⟩,(R u106 (R u100 Z1752 100) 106),Z2644,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),Z2020,Z2859⟩,⟨⟨(R u1 Z415 1),Z3983,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2311 101),(R u121 Z3143 121)⟩,⟨⟨Z656,Z4058,Z656,Z656⟩,Z1562,Z2433,Z3339⟩,⟨⟨Z830,Z4151,Z830,Z830⟩,(R u100 Z1801 100),Z2680,Z3666⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3903,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1143 21),(R u100 Z2054 100),Z2899⟩,⟨⟨(R u106 Z492 106),Z4003,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u92 (R u76 Z1437 76) 92),Z2359,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z707,Z4076,Z707,Z707⟩,Z1596,(R Z2486 u108 108),Z3465⟩,⟨⟨Z924,Z4167,Z924,Z924⟩,(R u37 Z1874 37),(R u37 (R u21 Z2720 21) 37),Z3756⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3946,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1202,(R u106 Z2150 106),(R u121 Z2937 121)⟩,⟨⟨(R Z534 u12 12),(R Z4020 u20 20),(R Z534 u12 12),(R Z534 u12 12)⟩,Z1506,Z2383,Z3292⟩,⟨⟨Z769,Z4097,Z769,Z769⟩,(R u92 Z1639 92),(R Z2591 u122 122),Z3546⟩,⟨Z980,(R u37 Z1913 37),Z2791,Z3793⟩⟩⟩,⟨⟨⟨⟨Z35,Z3860,Z35,Z35⟩,(R u85 Z1066 85),(R u101 Z1985 101),Z2832⟩,⟨⟨Z377,Z3971,Z377,Z377⟩,(R u121 Z1274 121),Z2222,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4044,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1547,Z2417,Z3317⟩,⟨⟨(R u76 Z809 76),Z4138,(R u76 Z809 76),(R u76 Z809 76)⟩,(R u106 Z1756 106),Z2648,Z3619⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3882,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1108 85),Z2031,Z2875⟩,⟨⟨(R u65 Z443 65),Z3987,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1373 92),(R u101 Z2322 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z668 u69 69),Z4062,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1569,(R u44 Z2440 44),Z3395⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4155,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1811,Z2684,Z3703⟩⟩,⟨⟨⟨Z173,Z3909,Z173,Z173⟩,(R u85 Z1157 85),Z2061,Z2908⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4008,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,Z1470,(R u106 Z2366 106),Z3239⟩,⟨⟨Z720,Z4084,Z720,Z720⟩,Z1600,Z2537,Z3491⟩,⟨Z930,(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101),Z3763⟩⟩,⟨⟨⟨Z262,Z3952,Z262,Z262⟩,Z1217,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z2941 121)⟩,⟨⟨(R u76 Z543 76),(R Z4026 u20 20),(R u76 Z543 76),(R u76 Z543 76)⟩,Z1512,Z2388,Z3296⟩,⟨⟨Z775,Z4101,Z775,Z775⟩,(R u37 (R u1 Z1672 1) 37),Z2601,Z3568⟩,⟨Z985,(R u101 Z1935 101),Z2796,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3825,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 Z1029 92),(R u101 Z1940 101),Z2804⟩,⟨⟨(R Z296 u69 69),Z3958,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1229,(R u44 Z2175 44),(R u121 Z3026 121)⟩,⟨⟨(R u76 Z548 76),(R Z4031 u20 20),(R u76 Z548 76),(R u76 Z548 76)⟩,Z1517,Z2398,Z3302⟩,⟨⟨Z785,Z4127,Z785,Z785⟩,(R u101 (R u65 Z1703 65) 101),(R Z2618 u59 59),Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1076,(R u101 Z1996 101),Z2842⟩,⟨⟨Z402,Z3976,Z402,Z402⟩,(R (R Z1311 u28 28) u58 58),Z2276,(R u57 Z3111 57)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4049,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1554,Z2425,Z3325⟩,⟨⟨(R u76 Z815 76),Z4144,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1785,(R (R Z2673 u20 20) u36 36),Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3896,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1130 21),Z2046,(R Z2885 u64 64)⟩,⟨⟨Z459,Z3992,Z459,Z459⟩,(R u92 (R u76 Z1423 76) 92),Z2343,Z3204⟩,⟨⟨Z684,Z4069,Z684,Z684⟩,Z1583,Z2470,Z3441⟩,⟨⟨Z883,Z4160,Z883,Z883⟩,(R u100 Z1860 100),(R u100 Z2692 100),Z3725⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3917,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1170 85),(R u121 (R u106 Z2093 106) 121),(R u57 Z2924 57)⟩,⟨⟨Z512,Z4013,Z512,Z512⟩,(R u85 Z1490 85),Z2371,Z3258⟩,⟨⟨Z747,Z4089,Z747,Z747⟩,Z1608,(R Z2562 u58 58),Z3517⟩,⟨Z956,(R u101 Z1898 101),Z2767,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1044 21),(R u37 Z1959 37),Z2813⟩,⟨⟨Z333,Z3962,Z333,Z333⟩,(R u57 Z1239 57),Z2213,(R u121 Z3036 121)⟩,⟨⟨Z556,Z4035,Z556,Z556⟩,Z1530,Z2409,Z3307⟩,⟨⟨Z792,Z4131,Z792,Z792⟩,(R u106 (R u100 Z1749 100) 106),Z2641,Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1083 21),Z2009,Z2855⟩,⟨⟨Z406,Z3980,Z406,Z406⟩,(R Z1339 u122 122),(R u37 Z2291 37),(R u121 Z3132 121)⟩,⟨⟨Z645,Z4055,Z645,Z645⟩,Z1559,Z2430,Z3333⟩,⟨⟨(R u76 Z822 76),Z4148,(R u76 Z822 76),(R u76 Z822 76)⟩,(R u100 Z1798 100),Z2677,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3900 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1140 21),Z2051,Z2893⟩,⟨⟨(R u76 Z486 76),Z4000,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u92 (R u76 Z1432 76) 92),(R Z2351 u42 42),(R Z3209 u122 122)⟩,⟨⟨Z695,Z4073,Z695,Z695⟩,Z1591,(R Z2482 u108 108),Z3456⟩,⟨⟨Z921,Z4164,Z921,Z921⟩,(R (R u100 Z1868 100) u108 108),(R u37 (R u21 Z2710 21) 37),Z3730⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z3943 u20 20),(R u100 Z183 100),(R u100 Z183 100)⟩,Z1191,(R u121 Z2106 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z530,(R Z4017 u20 20),Z530,Z530⟩,Z1501,Z2375,Z3262⟩,⟨⟨Z765,Z4094,Z765,Z765⟩,(R Z1630 u64 64),Z2579,Z3525⟩,⟨Z969,(R u37 Z1908 37),Z2776,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1062 85),(R u37 Z1970 37),Z2824⟩,⟨⟨Z346,Z3966,Z346,Z346⟩,(R u57 Z1251 57),(R Z2219 u108 108),(R u121 Z3040 121)⟩,⟨⟨(R u76 Z592 76),Z4041,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1541,Z2414,Z3314⟩,⟨⟨Z805,Z4135,Z805,Z805⟩,(R u106 (R u100 Z1753 100) 106),Z2645,Z3616⟩⟩,⟨⟨⟨Z87,Z3879,Z87,Z87⟩,(R u85 Z1105 85),Z2025,Z2863⟩,⟨⟨Z429,Z3984,Z429,Z429⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2313 101),(R u121 Z3144 121)⟩,⟨⟨Z657,Z4059,Z657,Z657⟩,Z1563,Z2434,Z3341⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4152,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1808,(R u100 Z2681 100),Z3668⟩⟩,⟨⟨⟨Z139,Z3904,Z139,Z139⟩,(R u21 Z1144 21),(R u100 Z2055 100),Z2903⟩,⟨⟨(R u106 Z495 106),Z4004,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u92 (R u76 Z1439 76) 92),(R u106 Z2361 106),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z709,Z4077,Z709,Z709⟩,Z1597,(R Z2487 u108 108),Z3467⟩,⟨Z925,(R u37 Z1878 37),(R u101 (R u85 Z2736 85) 101),Z3759⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3947,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R Z1205 u20 20),(R u106 Z2161 106),(R u121 Z2938 121)⟩,⟨⟨(R u76 Z539 76),(R Z4021 u20 20),(R u76 Z539 76),(R u76 Z539 76)⟩,Z1507,Z2385,Z3293⟩,⟨⟨Z771,Z4098,Z771,Z771⟩,(R u92 Z1651 92),(R Z2592 u122 122),Z3563⟩,⟨Z981,(R u101 Z1932 101),Z2793,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1068 85),(R u101 Z1986 101),Z2837⟩,⟨⟨Z378,Z3972,Z378,Z378⟩,(R u121 Z1277 121),(R u44 Z2229 44),(R u92 Z3096 92)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4045,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1548,Z2418,Z3318⟩,⟨⟨(R u76 Z810 76),Z4139,(R u76 Z810 76),(R u76 Z810 76)⟩,(R u106 Z1758 106),Z2649,Z3620⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R u100 Z2042 100),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z446 65),Z3988,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 Z1375 92),Z2325,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z669 u69 69),Z4063,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1570,(R u44 Z2442 44),Z3408⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4156,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1817,(R u100 Z2685 100),Z3716⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3910,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1158 85),Z2064,Z2909⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4009,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R u85 Z1475 85),(R u106 Z2367 106),Z3240⟩,⟨⟨Z722,Z4085,Z722,Z722⟩,Z1601,Z2541,Z3495⟩,⟨Z932,(R u101 Z1891 101),Z2753,Z3764⟩⟩,⟨⟨⟨Z284,Z3953,Z284,Z284⟩,Z1220,(R (R u106 Z2168 106) u122 122),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z544 76),(R Z4027 u20 20),(R u76 Z544 76),(R u76 Z544 76)⟩,Z1513,Z2389,Z3298⟩,⟨⟨Z776,Z4102,Z776,Z776⟩,(R u37 (R u1 Z1677 1) 37),Z2604,Z3569⟩,⟨(R u92 Z1017 92),(R u101 Z1936 101),Z2797,Z3818⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

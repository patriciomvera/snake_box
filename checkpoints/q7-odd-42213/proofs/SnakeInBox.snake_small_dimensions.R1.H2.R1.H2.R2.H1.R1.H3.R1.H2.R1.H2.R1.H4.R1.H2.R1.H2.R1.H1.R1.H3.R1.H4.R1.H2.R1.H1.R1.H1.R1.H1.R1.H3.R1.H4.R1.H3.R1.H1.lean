import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2516497 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16107044899) (lf 155653) (lf 155653)) (lf 7315234853) (lf 761877) (lf 16712130775)) (node (node (lf 918828891648401540) (lf 15033983072) (lf 918828891648401540) (lf 918828891648401540)) (lf 16711688375) (lf 6510338127) (lf 3293463)) (node (lf 1237141) (lf 680003) (lf 8781695141208057757862) (lf 3375457)) (node (lf 15100813471) (lf 14027432077) (lf 1957999) (lf 125353990062096))) (node (node (node (lf 4630814725) (lf 1376363) (lf 4630814725) (lf 4630814725)) (lf 11879702671) (lf 9076798001593970114710) (lf 16980599003)) (node (node (lf 1187857) (lf 126457259802696) (lf 1187857) (lf 1187857)) (lf 16845873339) (lf 1004422578034032798) (lf 3244331)) (node (lf 120407194820755) (lf 918844288368394372) (lf 132506789404901) (lf 3342697)) (node (lf 1368227) (lf 14027448463) (lf 62129856946225) (lf 123155772080156))) (node (node (node (lf 9597689991) (lf 131953475846196) (lf 9597689991) (lf 9597689991)) (lf 132503030849681) (lf 14967087323) (lf 9445872510601273245884)) (node (node (lf 1220629) (lf 15033262176) (lf 1220629) (lf 1220629)) (lf 68723570810909) (lf 1013431976714698912) (lf 3522871)) (node (lf 121506572230805) (lf 7896134315035445444742) (lf 136905372803241) (lf 3375481)) (node (lf 100617059377319) (lf 62127843385361) (lf 9445818464106941382832) (lf 117658348077086))) (node (node (node (lf 9731907717) (lf 13087801408) (lf 9731907717) (lf 9731907717)) (lf 6863008549520194945170) (lf 8389369885) (lf 3227907)) (node (node (lf 47832446984211) (lf 16108052592) (lf 47832446984211) (lf 47832446984211)) (lf 864796144299327646) (lf 130307497435301) (lf 3195211)) (node (lf 122606218076303) (lf 1695949) (lf 62129722662957) (lf 3408255)) (node (lf 385069) (lf 123709085524113) (lf 2023635) (lf 1597475)))) (node (node (node (node (lf 1106053) (lf 16912449571) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 6376054855) (lf 16577650871)) (node (node (lf 43432789811215) (lf 15436636262) (lf 43432789811215) (lf 43432789811215)) (lf 16711688373) (lf 6376054863) (lf 3359007)) (node (lf 1220745) (lf 1728707) (lf 1908841) (lf 3375461)) (node (lf 12953329821) (lf 15906611405) (lf 7584210991) (lf 136349106503696))) (node (node (node (lf 10000375941) (lf 16912810108) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 6510272585) (lf 1711436586065690684)) (node (node (lf 7674638256168252850316) (lf 136352864600136) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1548349) (lf 6510321745) (lf 3457327)) (node (lf 981886983952629915) (lf 56630687948871) (lf 136905372803303) (lf 3211631)) (node (lf 55528894341157) (lf 16040845519) (lf 13577312605488510992432) (lf 131951865233436))) (node (node (node (lf 11208351879) (lf 12214362166) (lf 11208351879) (lf 11208351879)) (lf 132503030833297) (lf 14967070875) (lf 25636487262)) (node (node (lf 3557007381) (lf 138553498501216) (lf 3557007381) (lf 3557007381)) (lf 139100906021045) (lf 1153045214430625952) (lf 3277117)) (node (lf 8117414157133615939724) (lf 114912455614661) (lf 8855486620552901755048) (lf 3473785)) (node (lf 127004935774343) (lf 132505178595529) (lf 1007667) (lf 131951999451166))) (node (node (node (lf 13490004101) (lf 125357211287616) (lf 13490004101) (lf 13490004101)) (lf 1387137825643986964) (lf 123709890977949) (lf 3318163)) (node (node (lf 10671546515) (lf 16913358972) (lf 10671546515) (lf 10671546515)) (lf 35738221944865) (lf 8707908163813707907236) (lf 3342667)) (node (lf 1318945) (lf 1695939) (lf 110016382146554406048989228) (lf 3539327)) (node (lf 1532077) (lf 8855446076609906966672) (lf 2056371) (lf 13423108168)))) (node (node (node (node (lf 1204359) (lf 12886278208) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 122609976631495) (lf 17249018089)) (node (node (lf 96217938927759) (lf 16107724912) (lf 96217938927759) (lf 96217938927759)) (lf 16711688361) (lf 123710025195735) (lf 3227941)) (node (lf 32437673631771) (lf 6778593349) (lf 62129454243913) (lf 3506533)) (node (lf 15101075617) (lf 6376005711) (lf 110620845065368920025317422) (lf 11275567132))) (node (node (node (lf 13221666949) (lf 13087703092) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 991329) (lf 141304224653501)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 68723570860061) (lf 123710025212065) (lf 3473717)) (node (lf 51129505521685) (lf 113812943986823) (lf 136904835915945) (lf 3408241)) (node (lf 125906229469349) (lf 62127843434569) (lf 141303419363565) (lf 10940039198))) (node (node (node (lf 13356032135) (lf 123157516910646) (lf 13356032135) (lf 13356032135)) (lf 8855301943827497320592) (lf 1810525) (lf 141304224686305)) (node (node (lf 12147925139) (lf 136354743648356) (lf 12147925139) (lf 12147925139)) (lf 139100905971885) (lf 57731139264549) (lf 3440961)) (node (lf 18144022454295) (lf 936859236700815496) (lf 1007723) (lf 3375485)) (node (lf 8486322024707295297670) (lf 132505178595473) (lf 1666398938913718322) (lf 1376419))) (node (node (node (lf 110512261177481) (lf 131954281152576) (lf 110512261177481) (lf 110512261177481)) (lf 1499191) (lf 139103322218653) (lf 3449251)) (node (lf 14429642887) (lf 1441187618913386528) (lf 57731273482279) (lf 3490133)) (node (lf 53330676293663) (lf 1053962173398220994) (lf 132507057823949) (lf 11275468816)) (node (lf 1925295) (lf 679955) (lf 9224480056518695862450) (lf 15033720928)))) (node (node (node (node (lf 1597587) (lf 14362673238) (lf 1597587) (lf 1597587)) (lf 3154436111) (lf 999917328870719638) (lf 8389615707)) (node (node (lf 927828394321764486) (lf 16913031292) (lf 927828394321764486) (lf 927828394321764486)) (lf 4094124083) (lf 123710025097375) (lf 3227943)) (node (lf 120407194837147) (lf 112713432342661) (lf 66527500738633) (lf 3457383)) (node (lf 319523) (lf 7449862223) (lf 1080995317913796814) (lf 10469531676))) (node (node (node (lf 1543626759) (lf 125356405981236) (lf 1543626759) (lf 1543626759)) (lf 62126769446929) (lf 6376104027) (lf 9445872513900345131196)) (node (node (lf 10403111059) (lf 136353804124246) (lf 10403111059) (lf 10403111059)) (lf 35738221912093) (lf 141302345474257) (lf 3408183)) (node (lf 103914654638235) (lf 127008023109831) (lf 132506789388457) (lf 3359091)) (node (lf 56628540203047) (lf 62127843418185) (lf 9445818464107210014928) (lf 105563719991326))) (node (node (node (lf 110510650499207) (lf 131953610063926) (lf 110510650499207) (lf 110510650499207)) (lf 3959873587) (lf 6510321741) (lf 141303419248833)) (node (node (lf 12147925125) (lf 131956831289446) (lf 12147925125) (lf 12147925125)) (lf 9298023808194401697964) (lf 13134550210374361710628) (lf 3547567)) (node (lf 10551960966121102983190) (lf 647245) (lf 2056427) (lf 3506557)) (node (lf 11342749833) (lf 132506252353741) (lf 2007251) (lf 12215148598))) (node (node (node (lf 86321394720901) (lf 13423370312) (lf 86321394720901) (lf 86321394720901)) (lf 170427993604118) (lf 1135028616763637916) (lf 3383707)) (node (lf 118208171532423) (lf 17248559293) (lf 13208364209916567371814) (lf 3277149)) (node (lf 10805829789) (lf 7315628109) (lf 139104127590573) (lf 13087408144)) (node (lf 3288703013) (lf 981902380672499858) (lf 16980549861) (lf 15436374118))))) (node (node (node (node (node (lf 548869) (lf 16107462768) (lf 548869) (lf 548869)) (lf 7315365933) (lf 565269) (lf 16712130743)) (node (node (lf 918828892453732493) (lf 15301640259) (lf 918828892453732493) (lf 918828892453732493)) (lf 1499305) (lf 6510338079) (lf 3277083)) (node (lf 10805764233) (lf 811075) (lf 9076843046387410583718) (lf 3490145)) (node (lf 123705863954577) (lf 14832738501) (lf 7584211047) (lf 126453501706256))) (node (node (node (lf 9463472261) (lf 1925288) (lf 9463472261) (lf 9463472261)) (lf 16040468655) (lf 794711) (lf 16980598971)) (node (node (lf 6493974569610265067656) (lf 13422649416) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819325083) (lf 1843297) (lf 3260715)) (node (lf 120409073868947) (lf 1026930679425286276) (lf 136904835916005) (lf 3178861)) (node (lf 1466531) (lf 14966972615) (lf 62129856913457) (lf 125354795368476))) (node (node (node (lf 10134560903) (lf 136351522422836) (lf 10134560903) (lf 10134560903)) (lf 97318390276241) (lf 14832853203) (lf 210014909087838)) (node (node (lf 29139004465171) (lf 15772418144) (lf 29139004465171) (lf 29139004465171)) (lf 68723570745373) (lf 1153045214564941984) (lf 3359035)) (node (lf 121508719763613) (lf 8486430125394151096454) (lf 132506789159081) (lf 3408249)) (node (lf 96218610196615) (lf 62128917192721) (lf 9445818463007429755056) (lf 123155906297886))) (node (node (node (lf 92918464454789) (lf 109964048269376) (lf 92918464454789) (lf 92918464454789)) (lf 1482805) (lf 68725718491165) (lf 3252619)) (node (node (lf 30238650327047) (lf 16643981419) (lf 30238650327047) (lf 30238650327047)) (lf 864796144299262110) (lf 134705543946405) (lf 3244363)) (node (lf 8191075032088930599054) (lf 1679555) (lf 68727060930637) (lf 3441023)) (node (lf 10994736881380318609442) (lf 132505178546321) (lf 2023603) (lf 1335363)))) (node (node (node (node (lf 1204357) (lf 16912769148) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 6376054807) (lf 2039929)) (node (node (lf 87420906365063) (lf 876611) (lf 87420906365063) (lf 87420906365063)) (lf 1482921) (lf 6376054815) (lf 3490079)) (node (lf 1319049) (lf 1859779) (lf 62129454243941) (lf 3391845)) (node (lf 15100813469) (lf 15906480269) (lf 7449927759) (lf 86871887822876))) (node (node (node (lf 11074117765) (lf 100067638165556) (lf 11074117765) (lf 11074117765)) (lf 12819226767) (lf 8120967255) (lf 1711436586065559612)) (node (node (lf 7674638256168252850312) (lf 138551887888456) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35738222026805) (lf 6510321697) (lf 3375413)) (node (lf 981886983818403986) (lf 98530627489893313900199942) (lf 132506789404873) (lf 3285391)) (node (lf 55528894275589) (lf 16040714383) (lf 13577312605488510795824) (lf 136349911810076))) (node (node (node (lf 13355835527) (lf 13087719478) (lf 13355835527) (lf 13355835527)) (lf 132503030800529) (lf 14698569883) (lf 210014909087838)) (node (node (lf 3556941829) (lf 126459138850916) (lf 3556941829) (lf 3556941829)) (lf 139100906021021) (lf 6913040483) (lf 3350935)) (node (lf 8117414155484147122316) (lf 128107132035271) (lf 1925227) (lf 3539321)) (node (lf 127005875364007) (lf 114912858284177) (lf 811091) (lf 136350046027806))) (node (node (node (lf 110512261111941) (lf 126456722931776) (lf 110512261111941) (lf 110512261111941)) (lf 1387141674136010772) (lf 139103053766813) (lf 3326211)) (node (node (lf 14429642899) (lf 136355548954736) (lf 14429642899) (lf 14429642899)) (lf 1441187618913386528) (lf 9003056068993060733092) (lf 3211601)) (node (lf 18144022470673) (lf 1794255) (lf 110016824881924623630434348) (lf 86871082516496)) (node (lf 1925293) (lf 1728595) (lf 1859795) (lf 14362001443)))) (node (node (node (node (lf 1335431) (lf 1376323) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 135804653068487) (lf 1153058410315284712)) (node (node (lf 113810124972175) (lf 16643981379) (lf 113810124972175) (lf 113810124972175)) (lf 2040001) (lf 123710025195679) (lf 3260709)) (node (lf 50029859676187) (lf 6778626117) (lf 66527500755017) (lf 3539301)) (node (lf 8265006124671624773776) (lf 7449747535) (lf 132507192058063) (lf 98966515908636))) (node (node (node (lf 13221798021) (lf 109963242962996) (lf 13221798021) (lf 13221798021)) (lf 35737416622097) (lf 991305) (lf 141304224522429)) (node (node (lf 1812111379) (lf 14362173526) (lf 1812111379) (lf 1812111379)) (lf 35738221977645) (lf 141302345490641) (lf 3506485)) (node (lf 85837127663781805736280084) (lf 127008023060679) (lf 128108608430249) (lf 3457393)) (node (lf 125905424130181) (lf 62128917192783) (lf 132507192107217) (lf 11275583518))) (node (node (node (lf 7305658333200028598407) (lf 125356540198966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3691421747) (lf 6510321755) (lf 141304224686273)) (node (node (lf 99516339626131) (lf 138553766936676) (lf 99516339626131) (lf 99516339626131)) (lf 139100905971869) (lf 59930430971941) (lf 3473729)) (node (lf 52229017165851) (lf 1044945627757707400) (lf 1941739) (lf 3391869)) (node (lf 11879653543) (lf 123709085556937) (lf 2023669) (lf 12080021539))) (node (node (node (lf 13490266249) (lf 136352327729216) (lf 13490266249) (lf 13490266249)) (lf 170427993702438) (lf 139103053652125) (lf 3482023)) (node (lf 14429905047) (lf 175926222913568) (lf 61029942616103) (lf 3424599)) (node (lf 35736342732817) (lf 1679437) (lf 139104396091597) (lf 98965710602256)) (node (lf 1532067) (lf 14698602707) (lf 16980582645) (lf 15301640227)))) (node (node (node (node (lf 873787397950718084) (lf 15033761888) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 1108007568553951382) (lf 8389615675)) (node (node (lf 927837190414786694) (lf 117661166649416) (lf 927837190414786694) (lf 927837190414786694)) (lf 11585104750433446281242) (lf 122610245099679) (lf 3309863)) (node (lf 102814874558611) (lf 125907571875973) (lf 66528037642313) (lf 3539303)) (node (lf 417827) (lf 14027448519) (lf 1080995317913600174) (lf 13087506460))) (node (node (node (lf 2617434119) (lf 126455917625396) (lf 2617434119) (lf 2617434119)) (lf 97318524493969) (lf 8255168603) (lf 9445872513900345000124)) (node (node (lf 12013756563) (lf 138552827412566) (lf 12013756563) (lf 12013756563)) (lf 68723839311917) (lf 123709890896033) (lf 3424567)) (node (lf 121506840682651) (lf 118211393151111) (lf 136904835899593) (lf 3391859)) (node (lf 56628540137479) (lf 62128917192781) (lf 9445818464107210014896) (lf 10603749406))) (node (node (node (lf 11342520455) (lf 136351656640566) (lf 11342520455) (lf 11342520455)) (lf 3691405331) (lf 8389402717) (lf 1157563659344281792)) (node (node (lf 810733704834072708) (lf 136354877866086) (lf 810733704834072708) (lf 810733704834072708)) (lf 105015642808479) (lf 13134568224772871192612) (lf 3211591)) (node (lf 10551960966121102983182) (lf 745549) (lf 1941613) (lf 3539325)) (node (lf 11879653513) (lf 123709085556881) (lf 2007219) (lf 12885426211))) (node (node (node (lf 112710479126669) (lf 14362001475) (lf 112710479126669) (lf 112710479126669)) (lf 9076653868811560468630) (lf 1135030266232406172) (lf 3490067)) (node (lf 118209782145159) (lf 1597507) (lf 13208337187768711561254) (lf 3293533)) (node (lf 88521357631633) (lf 14027432133) (lf 8855504637150434525356) (lf 109960827043856)) (node (lf 4094042157) (lf 761939) (lf 16980549813) (lf 1925155))))) (node (node (node (node (node (lf 548883) (lf 16643981347) (lf 548883) (lf 548883)) (lf 11879686309) (lf 1531274456344330260) (lf 16577781975)) (node (node (lf 918828892453707908) (lf 15302418532) (lf 918828892453707908) (lf 918828892453707908)) (lf 2039991) (lf 6376087639) (lf 3326235)) (node (lf 1319063) (lf 1614019) (lf 9076870068535266164902) (lf 3514795)) (node (lf 123708011454623) (lf 15906480325) (lf 62129856897103) (lf 15771762704))) (node (node (node (lf 11074084997) (lf 16107503728) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 712777) (lf 2072701)) (node (node (lf 7674566190327676371080) (lf 15772221512) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550824091) (lf 6510338141) (lf 3309867)) (node (lf 837756402579759250) (lf 1026932878448541828) (lf 128108608659657) (lf 3309933)) (node (lf 1859747) (lf 16040714439) (lf 62129722499121) (lf 126454307012636))) (node (node (node (lf 11208302727) (lf 138550545711156) (lf 11208302727) (lf 11208302727)) (lf 132503030833321) (lf 14832853147) (lf 25636585582)) (node (node (lf 3556941843) (lf 131956428636256) (lf 3556941843) (lf 3556941843)) (lf 95509714816837451367415836) (lf 9445746397716005126304) (lf 3391803)) (node (lf 8117288054694580748428) (lf 8486466157489704943750) (lf 136904835670185) (lf 3424633)) (node (lf 127005338443943) (lf 101553310987325458780586000) (lf 1007715) (lf 125354929586206))) (node (node (node (lf 110510650499205) (lf 117660629778496) (lf 110510650499205) (lf 110510650499205)) (lf 1387141674136125476) (lf 105181121531399715726917660) (lf 3260675)) (node (node (lf 47832447049751) (lf 16644923512) (lf 47832447049751) (lf 47832447049751)) (lf 864796144030826654) (lf 9003074085041039229124) (lf 3260747)) (node (lf 8191210140627843104918) (lf 1794253) (lf 68727060930605) (lf 3473791)) (node (lf 1433773) (lf 132506252353681) (lf 2056419) (lf 1597603)))) (node (node (node (node (lf 1335429) (lf 12080971828) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 5839052823) (lf 25233924200)) (node (node (lf 96216999387271) (lf 1925187) (lf 96216999387271) (lf 96216999387271)) (lf 2039989) (lf 6375989279) (lf 3522847)) (node (lf 87970997764232) (lf 1613893) (lf 66527500755045) (lf 3424613)) (node (lf 123705863938193) (lf 8707854109071898083468) (lf 7449927727) (lf 10469269532))) (node (node (node (lf 13221601413) (lf 105565196386356) (lf 13221601413) (lf 13221601413)) (lf 16040452239) (lf 8120885321) (lf 14020088513050138345532)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723839311931) (lf 12986944728738600452128) (lf 3391797)) (node (lf 981886983952621714) (lf 118211393167559) (lf 132506789404841) (lf 3342703)) (node (lf 10773348923200854310916) (lf 8781650092566125265038) (lf 13577312605488242360368) (lf 138548935098396))) (node (node (node (lf 11208417415) (lf 109963377180726) (lf 11208417415) (lf 11208417415)) (lf 7084346957107568115856) (lf 16846119067) (lf 141304224751857)) (node (node (lf 10182836931262867980292) (lf 15772450916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 139101174472877) (lf 15504023779) (lf 3375425)) (node (lf 8117414157133615890572) (lf 114912455614601) (lf 893035) (lf 3187075)) (node (lf 127005875298439) (lf 132506252353743) (lf 811059) (lf 138549069316126))) (node (node (node (lf 11342585993) (lf 12885778496) (lf 11342585993) (lf 11342585993)) (lf 12685058213) (lf 139103322218701) (lf 3350935)) (node (node (lf 10671546503) (lf 138554572243056) (lf 10671546503) (lf 10671546503)) (lf 175926223011888) (lf 9003074085041038983332) (lf 3391829)) (node (lf 35736342749213) (lf 1794243) (lf 110016824868412175078228012) (lf 9663963152)) (node (lf 1433763) (lf 712787) (lf 1859763) (lf 14362632278)))) (node (node (node (node (lf 1597575) (lf 1597608) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 122609976533143) (lf 2056315)) (node (node (lf 96217938911367) (lf 16644595832) (lf 96217938911367) (lf 96217938911367)) (lf 2039977) (lf 123710025162959) (lf 3309861)) (node (lf 10404369013426366930962) (lf 6778560517) (lf 66528037642341) (lf 3359079)) (node (lf 1335331) (lf 6375989319) (lf 132507192058031) (lf 100066027552796))) (node (node (node (lf 7231862348606289805445) (lf 117659824472116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62126769446959) (lf 8120967241) (lf 139104127525053)) (node (node (lf 82814444134824463330082835) (lf 15772336214) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35738221977629) (lf 123710025113761) (lf 3522869)) (node (lf 85837127663781805736230924) (lf 118210990497927) (lf 136905372803301) (lf 3482023)) (node (lf 6641602578041397330052) (lf 53331750412305) (lf 141303419363537) (lf 98966650126366))) (node (node (node (lf 9731907719) (lf 126456051843126) (lf 9731907719) (lf 9731907719)) (lf 3959857203) (lf 8389369947) (lf 141304224555201)) (node (node (lf 10537312389) (lf 15435915366) (lf 10537312389) (lf 10537312389)) (lf 139100905906333) (lf 13134568226422340206660) (lf 3506497)) (node (lf 52229017165847) (lf 1044949476249747592) (lf 1958123) (lf 3416479)) (node (lf 11342766217) (lf 132505178579145) (lf 2056437) (lf 12080930868))) (node (node (node (lf 24740957921293) (lf 138551351017536) (lf 24740957921293) (lf 24740957921293)) (lf 170427993702422) (lf 1135030266232520908) (lf 3514795)) (node (lf 118208171532435) (lf 1441187618913386528) (lf 61029808365607) (lf 3490135)) (node (lf 53330676293661) (lf 6241787981) (lf 139104396091565) (lf 100065222246416)) (node (lf 1053944579064430754) (lf 14430134419) (lf 16712114405) (lf 15302156388)))) (node (node (node (node (lf 1089541) (lf 15302197348) (lf 1089541) (lf 1089541)) (lf 11142328842871013425166) (lf 1108003719927611542) (lf 1007707)) (node (node (lf 927837191354318991) (lf 123158724870216) (lf 927837191354318991) (lf 927837191354318991)) (lf 12819341499) (lf 122609976598687) (lf 3162411)) (node (lf 120407060603027) (lf 125907840311429) (lf 13282196226605860044872) (lf 3260777)) (node (lf 811043) (lf 14966989007) (lf 1076488969238724782) (lf 109961632350236))) (node (node (node (lf 4764917767) (lf 12080472116) (lf 4764917767) (lf 4764917767)) (lf 132503030849705) (lf 6376087579) (lf 9445872513899808129212)) (node (node (lf 14161240211) (lf 125359358771296) (lf 14161240211) (lf 14161240211)) (lf 68723839311901) (lf 141302345474209) (lf 3473719)) (node (lf 86322065875085) (lf 127007486173319) (lf 128108474212521) (lf 3424627)) (node (lf 10846928735012479320070) (lf 53331750395921) (lf 8892402629997261095088) (lf 13087522846))) (node (node (node (lf 13490004103) (lf 138550679928886) (lf 13490004103) (lf 13490004103)) (lf 12148170899) (lf 6510321693) (lf 1157563658807279808)) (node (node (lf 1237015) (lf 138553901154406) (lf 1237015) (lf 1237015)) (lf 7084410014100092207262) (lf 130307766132963) (lf 3227975)) (node (lf 88521357615255) (lf 745551) (lf 68727060930661) (lf 3359103)) (node (lf 15637815465) (lf 132505178579089) (lf 2056439) (lf 12886237248))) (node (node (node (lf 112710479093893) (lf 14362894422) (lf 112710479093893) (lf 112710479093893)) (lf 1499317) (lf 1826911) (lf 3178773)) (node (lf 7896026205551422750854) (lf 565315) (lf 9076870068535266394310) (lf 3211615)) (node (lf 123705863954589) (lf 14832771277) (lf 9298240007368015970476) (lf 117657408552976)) (node (lf 7315267629) (lf 679957) (lf 16443547829) (lf 1335403))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644333688) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 1761367) (lf 16577781943)) (node (node (lf 17043571204103) (lf 15435874371) (lf 17043571204103) (lf 17043571204103)) (lf 1581237) (lf 6376087583) (lf 3490077)) (node (lf 1237129) (lf 1630403) (lf 9076870067985174806694) (lf 3539297)) (node (lf 10805813393) (lf 13758931085) (lf 7584211023) (lf 131951059927056))) (node (node (node (lf 13221568645) (lf 16644374648) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 991319) (lf 1711436586065690716)) (node (node (lf 7674638247921714299016) (lf 131954818023496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16845856923) (lf 53332690051153) (lf 3326251)) (node (lf 981871590655615122) (lf 1630279) (lf 128108608659625) (lf 3342701)) (node (lf 1351717) (lf 13893165199) (lf 13577312605488510992464) (lf 15771861020))) (node (node (node (lf 13355786375) (lf 105565330604086) (lf 13355786375) (lf 13355786375)) (lf 132504104607917) (lf 14967070931) (lf 25636585566)) (node (node (lf 29139004465157) (lf 136354475212896) (lf 29139004465157) (lf 29139004465157)) (lf 139101174472891) (lf 1153045214564843680) (lf 3522875)) (node (lf 8117414157133615939732) (lf 1646665) (lf 9150666052579048063144) (lf 3449251)) (node (lf 127005875314855) (lf 123709085573321) (lf 1007699) (lf 126454441230366))) (node (node (node (lf 11342520453) (lf 123158187999296) (lf 11342520453) (lf 11342520453)) (lf 1387141674136125460) (lf 139103322218715) (lf 3293443)) (node (node (lf 10256777031044682629126) (lf 16912449643) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1581121) (lf 9003074085041039229092) (lf 3293515)) (node (lf 8191210140627843072142) (lf 1925325) (lf 68726792429613) (lf 3506559)) (node (lf 1417379) (lf 8855378520966094717072) (lf 2056403) (lf 13422362659)))) (node (node (node (node (lf 1597573) (lf 12215189558) (lf 1597573) (lf 1597573)) (lf 15906349229) (lf 12617996332616565440534) (lf 17249018101)) (node (node (lf 113809185431687) (lf 16107044931) (lf 113809185431687) (lf 113809185431687)) (lf 1581225) (lf 105784551419033653416149022) (lf 3178789)) (node (lf 1269787) (lf 55530505183301) (lf 66528037642343) (lf 3457381)) (node (lf 15100813457) (lf 1695823) (lf 7449731119) (lf 10940022812))) (node (node (node (lf 11074183301) (lf 12080144436) (lf 11074183301) (lf 11074183301)) (lf 8781505959783715618958) (lf 794697) (lf 14020088513050138345532)) (node (node (lf 1204243) (lf 125358687682646) (lf 1204243) (lf 1204243)) (lf 68723570860085) (lf 141302345490653) (lf 3424565)) (node (lf 1286173) (lf 127007486189767) (lf 136904835915977) (lf 3375473)) (node (lf 125905692598437) (lf 1712209) (lf 13577312604388730732592) (lf 10603487262))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (lf 8855301943827497320616) (lf 9224371956933029675162) (lf 141304224751841)) (node (node (lf 10537312403) (lf 131956697071716) (lf 10537312403) (lf 10537312403)) (lf 139101174472861) (lf 1876069) (lf 3408193)) (node (lf 1302559) (lf 1044949476249747652) (lf 909419) (lf 3219847)) (node (lf 6715398561535624495238) (lf 123709085573265) (lf 679987) (lf 1376291))) (node (node (node (lf 13490069641) (lf 15772155968) (lf 13490069641) (lf 13490069641)) (lf 9002857884217955877012) (lf 123709890863261) (lf 3416479)) (node (node (lf 14429708439) (lf 138555109113976) (lf 14429708439) (lf 14429708439)) (lf 175926223011872) (lf 1892455) (lf 3424597)) (node (lf 35736342749201) (lf 1925339) (lf 139104396091621) (lf 10939924496)) (node (lf 1532079) (lf 745555) (lf 1728691) (lf 15033172003)))) (node (node (node (node (lf 1335443) (lf 13423149128) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 1108007568553951430) (lf 1024123)) (node (node (lf 783713206245908614) (lf 16912449603) (lf 783713206245908614) (lf 783713206245908614)) (lf 1116998272919437480) (lf 123710025162911) (lf 3211559)) (node (lf 87421711769747) (lf 125907840344261) (lf 62129454227529) (lf 3424615)) (node (lf 303139) (lf 7449731143) (lf 132507191861423) (lf 105563585773596))) (node (node (node (lf 1105927) (lf 123157382692916) (lf 1105927) (lf 1105927)) (lf 62126769446957) (lf 1794139) (lf 9445872513900345131228)) (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (lf 68723839311925) (lf 141302345490593) (lf 3359031)) (node (lf 88521223397525) (lf 127007083520135) (lf 132506789388489) (lf 3539313)) (node (lf 1368103) (lf 53331750395977) (lf 132507057856721) (lf 100066161770526))) (node (node (node (lf 92918464454791) (lf 15772074038) (lf 92918464454791) (lf 92918464454791)) (lf 3557187603) (lf 68725718605853) (lf 141303956250849)) (node (node (lf 12147990677) (lf 15772467302) (lf 12147990677) (lf 12147990677)) (lf 7084401006900703232156) (lf 13134568226422340206628) (lf 3522881)) (node (lf 10551681742394114621454) (lf 1044949476249731208) (lf 1925347) (lf 3441021)) (node (lf 15637749927) (lf 114912724066449) (lf 2007267) (lf 12214255651))) (node (node (node (lf 42333143965709) (lf 13422362691) (lf 42333143965709) (lf 42333143965709)) (lf 1396146124410372118) (lf 1135030266232520860) (lf 3547567)) (node (lf 118209782145171) (lf 12953559201) (lf 13208364209916567371846) (lf 3391835)) (node (lf 53330676293649) (lf 7315529805) (lf 139104127590605) (lf 9664225296)) (node (lf 1417261) (lf 14698569875) (lf 16712114357) (lf 15435874339)))) (node (node (node (node (lf 2483200005) (lf 15436415078) (lf 2483200005) (lf 2483200005)) (lf 12819243183) (lf 1108007568553853078) (lf 1007675)) (node (node (lf 927837191354310790) (lf 125357748158536) (lf 927837191354310790) (lf 927837191354310790)) (lf 12685107355) (lf 1008928926708908190) (lf 3195179)) (node (lf 120409073885339) (lf 1026932878649893058) (lf 13282196226605860028488) (lf 3309929)) (node (lf 1351843) (lf 16040730831) (lf 1974385) (lf 117658213859356))) (node (node (node (lf 4765048839) (lf 15772057652) (lf 4765048839) (lf 4765048839)) (lf 132504104607919) (lf 104576584825608357357961242) (lf 9335178535360133824700)) (node (node (lf 7748434236364146507923) (lf 126458870415456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570810925) (lf 1153045214564942032) (lf 3506487)) (node (lf 103914386186389) (lf 127008023044231) (lf 136905372803273) (lf 3252619)) (node (lf 10847144907794593103878) (lf 62128917192777) (lf 9445818464107209818288) (lf 109961766567966))) (node (node (node (lf 110512261111943) (lf 12885450816) (lf 110512261111943) (lf 110512261111943)) (lf 12550824083) (lf 8389369933) (lf 1157561459784024256)) (node (node (lf 30238650327059) (lf 16107044971) (lf 30238650327059) (lf 30238650327059)) (lf 864796144299327662) (lf 130307497681093) (lf 3293511)) (node (lf 87421577519247) (lf 12175328519692063703106) (lf 62129722662989) (lf 3383707)) (node (lf 8560081976655523119240) (lf 132506252353737) (lf 2023651) (lf 548899))) (node (node (node (lf 112711552966797) (lf 15033172035) (lf 112711552966797) (lf 112711552966797)) (lf 1581239) (lf 6510338139) (lf 3277079)) (node (lf 10805764245) (lf 581699) (lf 9076870068535266394278) (lf 3318163)) (node (lf 10805829777) (lf 15906513101) (lf 9298226494919463764140) (lf 123154966773776)) (node (lf 4094009381) (lf 761925) (lf 16712130791) (lf 1925283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2162478c16d05dd 0x22b2479c8550a1e 0x191a47ac431084e 0x171c32348f78c2e) (w 0x1c2e3aa870a91f3 0xe1c04048fb8e62 0x19042ea863c91fb 0x18f63af86b68bab)) (q (w 0x1d4a320c48311ed 0xe0c0a548ff8eaa 0x175c2764901870e 0x160c32244e989d2) (w 0x4dc05b812489db 0x53414f812c826f 0x172413a4903828a 0x1d8c35f89058c8e))) (q (q (w 0x1bcc37a86710cea 0x241e12982748de7 0x1d7c3ae490981ca 0x6a486c7511217) (w 0x107a487c0e901da 0xcb420cc4190bc2 0x23fc398441f892a 0x192a398c5a70c4e)) (q (w 0xa54408464b8b8a 0x1d74324491190e6 0x177431b49138cf2 0x245e26584f6922b) (w 0x24663ae875f0e81 0x210c48dc2951019 0xbac48986cc923b 0x192e32584f6923f)))) (q (q (q (w 0x2442490c7550d9d 0x1d3c37049238526 0x248c1478826924b 0xf7c25f49119222) (w 0x19e439c85d0924f 0x24a62f986128e73 0x24ae145828d104d 0x1b3433c875d0c8d)) (q (w 0x24be3a386ae925b 0x1aaa498c50f0b59 0x1d5437649338c7a 0x24d62b784e48ddb) (w 0x1c0a49bc3330a05 0x248435647038e0a 0x12b2175c2eb1273 0x107249dc7670e06))) (q (q (w 0x185c321493d8666 0x1bbe3a386ee927f 0x19124a0c4970835 0x24ac48e49438c2e) (w 0x251619a84189257 0x22f24a3c75f0d99 0x1b3417949498a1a 0x1b3233cc75d0cf2)) (q (w 0xa543c8494b8c7a 0x864139494d8f56 0x253e1ef84c88433 0x1cba4a8c25304d1) (w 0x172432249538ebe 0x255e2b785d492ab 0x1a1a334c6690d01 0x160c49846758cea))))) (q (q (q (q (w 0x1a9437f86e68d03 0x6a343c1e306be 0x19b43534959866a 0x23e420246a783c6) (w 0x256e2ec841c91f3 0x257635687550e85 0x1eca4afc5830c91 0xa0c415496182f2)) (q (w 0x9f44074963901a 0xd5213ec9630516 0x1ab24b1c35306f6 0x225400d49658eaa) (w 0xa5442d4895900e 0x15cc2ea49678506 0x22a24b5c47312d3 0x1aca4b6c817052a))) (q (q (w 0x1d724b7c6f10e0a 0x19e43244947928e 0x1bc638286f08cf3 0x25c641b81911059) (w 0x21924acc30712b1 0xd524b9c8ad0322 0x219a4bac419096a 0x18ea4bbc18b0312)) (q (w 0x5e43e14979896e 0x1d1c3a2497b8316 0x18344bfc6d112fb 0x25124c1c2f31303) (w 0x125c20c49858922 0x1c563af8714930f 0x16e24c4c61d0c8d 0x19441ef898b8ade)))) (q (q (q (w 0x263e2e48646931b 0x18ea4c8c621089d 0x11b425f499388da 0x1a9635281e2932b) (w 0x231a4cbc0cf0219 0x1d724ccc81b052a 0x14cc4ba475d92a6 0x111426149538666)) (q (w 0x1834339874892eb 0xe942ce46738e66 0x11041c183709337 0x267626384c90746) (w 0x113a2edc5db0c6d 0x19221fbc3f7023a 0x19bc35c499f8b02 0x254412986ad04ea))) (q (q (w 0x1ec43de801a9343 0x3bc07880eb0f63 0x21f448787c08f7b 0x226a487c7bd0fda) (w 0x9824d1c339065e 0xa4414481cf03de 0x252c17742918342 0x269e4978756934b)) (q (w 0x18aa4d4c7470ead 0x1b3c17749a7934e 0x99c356c6ad0cde 0x4324d6c2531357) (w 0xa5440c49af80de 0x18aa4d9c3331363 0x1abc33886170eae 0x1abe30b862a8ce3)))))) (q (q (q (q (q (w 0x26d6118816905e9 0x18a24dbc6170c51 0x18f43a849b9921a 0xbbc255862a9377) (w 0x1adc3af86cd0ea2 0x12ae15b861704e6 0x185c31589bb04e5 0x26964d282728d6f)) (q (w 0x25b6305842f12d9 0x1d4a4dec42f102d 0x26cc4b649219242 0x269c13249b38846) (w 0xd7c4928728937f 0x5c417949c18b22 0x1d8c3a386ba9387 0x271632382730d77))) (q (q (w 0x1c350873f0cc1 0x13ac106857c938f 0xb440fa49c989ca 0x94c13249cb8592) (w 0x464235844e939b 0x27462bb84e4939f 0x17c24e9c57709cd 0x9ca4eac25f0c46)) (q (w 0x94c13949d78b9a 0xb2c16a81f493b3 0x58c15182de85ab 0x19b433542df82ce) (w 0x19b638286f48cd7 0x17c237ac6170c4d 0x120c4e249db8c42 0x1d4431549dd8c2e)))) (q (q (q (w 0x170410385b893bf 0x18a2103c5b90afe 0x159431449219242 0x278e2d0862893c3) (w 0x1a377c6ef0ead 0x1392330c6630cc2 0x19dc36046638bea 0x7d24f2c2730d83)) (q (w 0x19dc35a49e7838a 0x1ad64e381e28cef 0x2132350c6a103c5 0x13524e3c817038e) (w 0x1b8c1af49e98b8a 0x1cce39a87328dc7 0xa424eac3f513a9 0x982148c5f10502))) (q (q (w 0x15e427349eb8176 0x19bc3a986ae93db 0x1d4e17786cf0cdf 0x27be06e847d0835) (w 0x27c613385c90c55 0x27c2316c6170c59 0x51a3acc7590d66 0x1ab413249f38232)) (q (w 0x27d62ae86268d5b 0x27de2b282bf0c51 0x24961af89250df9 0x58a16cc29f05b1) (w 0x1d742d449f9822e 0x24cc13349fb8c86 0x27f624b84c09267 0xbba4ffc39b0981))))) (q (q (q (q (w 0x122c3234a0182d2 0x17041bf85ba9407 0x281e113809e940b 0x190a048c0910155) (w 0x44c3434a098b06 0x1d742d641118222 0xd4c1ef85468227 0x1d1c3b14a0b86a2)) (q (w 0x7940f482e2941b 0x148c266850285c7 0x26a43864a0f8bfe 0x284e24a84169423) (w 0x28561f98491082d 0x182407b83f50839 0x286629d8354942f 0x1a1a50dc3a50b35))) (q (q (w 0x1aba50ec58b0b1a 0x1cbc2d64a1f88c2 0x288e24588f69443 0x13da47dc8fb0b51) (w 0x160c2d44a258b06 0x28a62e284f6944f 0x28ae23683d30991 0x1bbe20286ef0c5d)) (q (w 0x18e2386c7470e19 0x283438b4a2d8ab6 0x1c6639a8718941b 0x131a517c497098d) (w 0x1322518c3cd092a 0x130a519c3d908de 0x18a251ac49108d2 0x25bc2024a378aba)))) (q (q (q (w 0x1c3e39a870e92df 0x13f23a2c9a90e89 0x15bc31c49a98b02 0x28ee2c184f89473) (w 0x132251ec0470a05 0xe2c0424a3f86fe 0x19ae33580069483 0x4cc09a80750221)) (q (w 0x124420c407582d6 0x4ce21388b48223 0x13e248fc583123d 0xcdc1aa4a438996) (w 0x2c00480fc948b 0x1d9c336840e81fb 0x1b5e36c86d6948f 0x13ea524c3e50159))) (q (q (w 0x14ac1aa4a4b8996 0x28343244a4d87be 0x1c5e3a38716941b 0xb1e16682c703e9) (w 0x13f2166c3271351 0xc341a749a9899a 0x1a3636c868c949f 0x29324dcc9b911ed)) (q (w 0xb447e4a51866e 0x1260248a0691fb 0x1672130c1a304c1 0x15542cc459d8aaa) (w 0xd1618383448b33 0xd021a1c3070685 0xc1418f4341860e 0xfe618483f8863f))))))) (q (q (q (q (q (q (w 0xc82192c3050649 0xc141914321860a 0x73e0d081ce8647 0x166a0e8c1a103a1) (w 0x154c2bd459b8aaa 0x15f62a9857c8af7 0x6d22bfc5530afd 0x15544cd41b5833e)) (q (w 0x27ae15289ea9337 0x15b2503c5551435 0x15342b5456d8a9a 0x15a62a685688ad7) (w 0x6fa0dec1990379 0xbfc19541bf8332 0x16462a785908657 0x274a0d6c1970359))) (q (q (w 0x17e44f649d38bf2 0x248e305892293db 0x28724cec3051339 0x199c0034a1b8a9e) (w 0x1e33280068ccf 0x78a05ac67b0169 0x1a7c0f146658d3a 0x78e35181e28cf7)) (q (w 0xa6a10ec6a90439 0x1b1414d469d8d86 0xa6e363829a8d3f 0xd7a351c6e106bd) (w 0x1b9c1af46a98dca 0xd7e374835e8d87 0x174221fc6f7087d 0x1cf42e846c58e76)))) (q (q (q (w 0x1a263af86888ba3 0x1a7a34ec75f0d39 0x1d5421f469f8eaa 0x1b163aa86c4887f) (w 0x174210ec7350439 0x1c1434545d18e8e 0x2d638280b48d17 0x199214dc6d90535)) (q (w 0x1d3c33d46658e9a 0x1a8e3a786a28cf7 0x1a62348c73f0d21 0x1cfc36e46998e7e) (w 0x1a4e39586928d8f 0x1a36cc72b0e39 0x1cac0f140078e56 0x1aa639586a883c7))) (q (q (w 0x1bea36ec6ff0dbd 0x1bfc33346df8dfe 0x1b0e37f86c28ccf 0x6a342c6cb0d09) (w 0xc2400d436986d2 0xc16182801a8613 0x6a365c7e10035 0xc1c00d42fb85f6)) (q (w 0xc2e185801a860f 0x6a1b1c3630035 0x205400d436d86da 0x1b96442801a8dc3) (w 0x6a373c8790035 0x226400d46e990c2 0x1bee448801a8def 0x6a37fc87d0035))))) (q (q (q (q (w 0x222400d47059096 0x1cae440801a8e3b 0x6a39ac8310035 0x1e6c00d473b8ef2) (w 0x6600c83708037 0xdc239ec7e506e1 0x541b8400f801e 0xdc63ff873c802b)) (q (w 0x1b2a0d1c1a313d5 0x1f8c17d4195832a 0xc2e0d2830a85f7 0x1b92365c7d10dc1) (w 0x1fa437346e18fea 0x1b9e3ee86e88dcb 0x1bea374c80b0ded 0x1fb437f46f79006))) (q (q (w 0x1bfe3ec87048df7 0x1caa382c7f90e39 0x1f5439a471d8fe2 0x1cd63b7873a8e57) (w 0xbd200dc78f0035 0x174528473b9302 0xad415b87ac8e7b 0x95c12a86b48e7f)) (q (w 0x5400c889484af 0xd5a35ac8e5001e 0x1d1e29b83df0636 0x140a3a6c0e504e9) (w 0x9d23a7c1c70c0e 0x94c51187690d82 0x91416b475581ca 0x175431b85c30c46)))) (q (q (q (w 0x1d7e29c85f90ade 0x83e2bd820f0c75 0x94c306895d04cd 0x1de64bf82ee8edf) (w 0x18323cdc2b50e75 0x150c1aa47798ef2 0x160c41d47d987be 0x8e44c147e19082)) (q (w 0x20564c088f08fcb 0x20c642085151071 0x212e3e285190f7d 0x218628a851b113d) (w 0x21e642985191099 0x21f6286851511b1 0x220615b82bd0f25 0x12fa107c20f0c6d))) (q (q (w 0x146441c4885879a 0x146445548899066 0x24cc484489191a6 0x1604322489984a6) (w 0x25761d780ac9267 0x169a4bfc47f1311 0x179c20e49818abe 0x126c1f989ce9313)) (q (w 0x3d405f49cf8c42 0x45c12e89eb87ea 0x1c942b640d381a6 0x96c13a4a1d8d86) (w 0x294e311863a94a3 0xb1616281e30d91 0x191a364c3870109 0x295620d861508fa)))))) (q (q (q (q (q (w 0x241252bc4830c91 0x105c20e847d01ba 0x127424d86b494b3 0x28962658a2494b7) (w 0x3c00a80190dcd 0x297e2e4827294bb 0x298603c80650159 0x19400783cb0159)) (q (w 0x135c3f9406580f2 0x2512531c197033a 0x242c4824a6581f2 0x1c1c38086c1120b) (w 0x1352383c4ad0e03 0x220c44b8a678aba 0x239a534c2fd0606 0x239e2a685510c52))) (q (q (w 0x1062535c617146d 0x186c3154a6d893a 0x29c62ae86f494df 0x29ce07a80f91129) (w 0x297c53ac2170c89 0xccc20b4a5f842a 0xab45374a778c0a 0xf601e84fa94df)) (q (w 0x290e10b82151485 0xf253cc70f0e91 0x132c26a403d8076 0x15442a7864294f7) (w 0x29fe30f864694fb 0xf2540c33309f9 0xcc182403d8996 0x6400a86e09507)))) (q (q (q (w 0x67c5414a85801e 0x2a1e06e84189507 0x2972544c47d0831 0xc9c5444a5d90de) (w 0x2a2e30f86449513 0x15a2546c019060d 0x1642392c6c30e4a 0x1b1c371472d8e5a)) (q (w 0x2a4615682ee951f 0x6400780150df5 0x1b5c5484a93916a 0x2a5636b82ee9523) (w 0x1a1a496c92d05dd 0x1b441774a9794fe 0x11cc23586b49533 0x2a76311863e9537))) (q (q (w 0x296e5398a5b0831 0x1ad2482c63d1209 0xccc1aa4a738c42 0x2a861938418953f) (w 0x1ad2551c52b153d 0x18e2552c3c907aa 0x545414aa78c46 0x1c6e360871a9553)) (q (w 0x1b0a490c92105dd 0x1b8a555c48108fe 0x192223fc48108fe 0x8fc0fa4aad8ed2) (w 0x17ac2814247848e 0xcd45464aaf8842 0x5437b4a8d865a 0x9d2558c8e10032))))) (q (q (q (q (w 0x1062559c6cd0c7a 0xc941a94ab58666 0x8a40e74ab792c6 0xfa20e7c50309fa) (w 0xd5255cc35512c6 0xd3a55ccab9073a 0xd3a013c355004e 0x120c33c4abb864a)) (q (w 0xcd407d8418957b 0x2b061fa8308957f 0x166a561c32506a1 0x8cc1794ac5873e) (w 0x290e52182f2958f 0x9ca195c03f0655 0xadc3144ac98372 0xe8c20a83409597))) (q (q (w 0xd9423b4acd809e 0xf1c263447788f6 0x1cc2567c49908f7 0x26a398c5830c2e) (w 0x26e0b281630456 0x1d82115c36b0926 0x185c4fd4ad18d8a 0x7bc17249fb8b06)) (q (w 0x17436542e185c2 0x12c6258897885cb 0x18da4bcc6510c6d 0x172c3774ad38ade) (w 0x1bc420245cb8b8a 0x18bc26a85c70e22 0x3bc4a045cb8b96 0x1bbe0228a3c8c5f)))) (q (q (q (w 0x106a388c0f3101d 0x1454412494181e6 0x8e41784a3d903a 0x2b5e02e830895ab) (w 0x107420d83a30685 0x257a56cc60107ea 0x144c40f4adb8906 0x3543654add902e)) (q (w 0x26cc27e4adf819e 0x2b8626684e69367 0x2b8e29184cd0cc5 0x17fc29184cd1365) (w 0x299e2658a6695cb 0x170a3aec75d0b4d 0x142c26b4ae787be 0xf7c2634ae98996))) (q (q (w 0x6640cd827295d7 0x195430b889695db 0x18f43a04aef8986 0x1e6408c87ba95e3) (w 0x2bd614a881295e7 0x1d4417689e30c89 0x1b1439c86cf0ec2 0xc0c1808253056e)) (q (w 0x122c52349e38c2e 0xc0417f80e51446 0x2bde0c084c2948f 0x18342878a77110d) (w 0x20bc12987390e82 0x109c43b887b050e 0x223c18183010866 0x6442618aef0cb2)))))))) (q (q (q (q (q (q (q (w 0x1124225843110fe 0x212457a8893088a 0x2be60ba82ee95df 0x21da57dca7909a9) (w 0x12fc1ef8afd8866 0x11142248aff8ca2 0x2bee57d860c9603 0x2c0e18182fd0a2a)) (q (w 0x6cc41780d904dd 0x48c3cc82fb056a 0x9ba08fc2a5023e 0x20bc05b80bb0362) (w 0x2ee09782b5024a 0x48e03c80d50299 0x111408e818d05f6 0x13041f08afc854b))) (q (q (w 0x1e6405d8183160b 0x1ddc409811f054a 0x111422482ef0fca 0x10c443f8b01111e) (w 0xbba05dc6d7112e 0x2c0c44180bb0552 0x21fc580888f0ab6 0x2ee36b88970862)) (q (w 0x21dc2138a7710f5 0x47e287851b110e 0x47c30680bb0e95 0x21fc44b8b01111e) (w 0x2ee22584490862 0x1b444be811f0c19 0x2ec31f82a905de 0x1114224844b089a)))) (q (q (q (w 0x10c443f8b01111e 0x5cc57940bb912e 0x1124582411f82de 0x5a408f8777088a) (w 0x2ee218887f0176 0x106c08fc0dd04e9 0x1d2c360842710f6 0x112422585150c1a)) (q (w 0x2bfc44742a584a6 0x17ec441882f054a 0x21fc05d85d30bf2 0x112442488970862) (w 0x217c57a8893088a 0x157458140bb95de 0x113628787e4854b 0xaf453bc4610ea5))) (q (q (w 0x2bce0b4818b0f32 0x130c26083df0cb5 0x1124219887715e6 0x224c312885f088a) (w 0x2ee57a8aef0176 0x21fa577c2bd0d5d 0x224c05d8aff8862 0xcbc27e40bb95ea)) (q (w 0x2c1614588129603 0x94c15b873913bd 0x27fa4efc3030602 0x1f448149ff892a) (w 0xbec093800f160f 0x6040934b09911a 0xf4c0074b0b8316 0x3bc24b841f0982))))) (q (q (q (q (w 0x12541e384c0961b 0x49c06a8b08961f 0x2c3c44682fb161a 0x2c363028a809613) (w 0x434588c0731025 0x2bf458480b70172 0x220c581888e9613 0x17542fc855b0ae6)) (q (w 0x221a258c4b70962 0x1944302888f089a 0x225c25884bf0836 0x107c00c8af307a6) (w 0x2f405c829f054e 0x60458581290eee 0x2c240b4818b031e 0x21da094c88d15fa))) (q (q (w 0x1cc14b442d885a 0x109c43d444d821a 0x217c05d8129096f 0x3c17d412995fe) (w 0xdf41e68af38032 0x25bc1334b09911a 0x94c06482b512df 0x20ba589c2fd0602)) (q (w 0x2c563cc8b13160a 0x21ec43b832d004d 0x183421384330a12 0x2c663858743162f) (w 0x1994526858d110d 0x21dc33e832d00d2 0x10cc06682bb10f6 0x29bc3158645084e)))) (q (q (q (w 0x1bb447f890b080a 0x277c58b87430e82 0x11bc44b800f0c2e 0xbec58a812f08e2) (w 0x222c3ef8301111a 0x114417e80050006 0x2bbc3cc40039612 0x64236846f112e)) (q (w 0x10cc43d8877083e 0x114444688ff084e 0x1d4c0b98776800b 0x1e641ab82bd00de) (w 0x11b42378383112e 0x21ec43b841f0032 0x183421384330a12 0xc05c80050e86))) (q (q (w 0x4a4228888d1612 0x2ec424885f15fe 0x1cc4a9810c8007 0x21ec43b8813110e) (w 0x183421384330a1e 0x3340028742819b 0xc6c1a840058172 0xf1c1968883019b)) (q (w 0x11bc44b800f054a 0x434077812708e2 0x10cc43d887700d2 0xbec585888d084e) (w 0x19bc3a14005800a 0x1409442a58c1a 0x223c05d885f15fe 0x2c4c41740038006)))))) (q (q (q (q (q (w 0x50417d879901b2 0x4a42288003016e 0x131a001c84910be 0xa3c4094005879e) (w 0x21ec20f88768177 0x99a06cc4270866 0x2ec00141298192 0x2ee302841c8007)) (q (w 0x24f2337c7430c19 0xccc1a9467d8c0a 0x1f7e0138aba8eef 0x222e57383df0ae6) (w 0xc0c18086150e71 0x534011810c927b 0x2bd4449402381aa 0x1c4a001c00312a7))) (q (q (w 0x5fc4d74a4d8cee 0x1ce435582669577 0x2c26360890895df 0x14bc58ac5ff0c25) (w 0xc04064896e962f 0x185c4ef42fd85fa 0x277e12580ac92df 0x258a58dcab305dd)) (q (w 0x23da58ec3330a5e 0x11f4568c61715a2 0x2c7e12983030602 0x2c862ff85290c25) (w 0x106a591c5231629 0x1062027c417009e 0x2c9607c833b8676 0x10641ce83f30029)))) (q (q (q (w 0x18041aa8963083a 0x184a593c045009a 0x139a594c6010cae 0x62c2614b2b8ade) (w 0x2cbe0be84c2965b 0x1b12598c26d09cd 0xf6400a4b338c2a 0x130c2648449073a)) (q (w 0x2cde1298266966b 0x220a59cc2b504cd 0x224a59dc8870a1a 0x23da59ecaf50862) (w 0xcdc1a94b3f88fa 0x2b4e2fc8ad29683 0x2d0e57a84271125 0x49e2248497024d))) (q (q (w 0x220e2bb8b031105 0x2c0e2ee85e7009d 0x175259ac6511669 0x156c4414a3f947e) (w 0x2d1619a8afc9107 0x18fc2e985d9083a 0x2cd444780f11106 0x54238829f054e)) (q (w 0x12540938b0b025a 0x444468449092e 0x19540c884c2825b 0x4b45a28418854f) (w 0xc5a1887b01e2 0x2cf443f8af51126 0x220e12986c4825b 0x2cd60788b450221))))) (q (q (q (q (w 0x130432d83df0859 0x291c3dd81810986 0x1124449889705ce 0x224c59a887b088a) (w 0x49c06b882e885b 0xcd40868419163e 0x12dc02e801101e2 0x4444988971616)) (q (w 0x2cf443f812d085a 0x2bf4424800315ea 0x25d2093caf51126 0x44400a442d8892) (w 0x3c419a841f12c6 0x109c306887b0a12 0x94c30b86c50e86 0xc044468287105e))) (q (q (w 0x10cc43b805d0606 0x4b444b812710be 0x224c0018b3d10fe 0x1302001c84915ea) (w 0xc5c1a8412787a6 0x2c441ab412d87a6 0x12de3a0860c888b 0x242c47b47bb8e2a)) (q (w 0x9741fa80be92eb 0x52523c0eb01a2 0x2bca4c2c41f130a 0x15bc5534af3802a) (w 0x2bce4468af2954f 0x125419dc0f10675 0x2c2e034874695fb 0x3c419a812d1309)))) (q (q (q (w 0x8442be412d80ba 0x2616233844e8afb 0x264258fc4cd09d5 0x17e451c49918922) (w 0x124424a8af29473 0x1e64589885e966b 0x225a59ec18b0322 0x1964328885f12de)) (q (w 0xbf616082fc92df 0x11b423788970f32 0xc6c5344b4388a2 0x1a4447850906a2) (w 0xbec4b78b19004e 0xcb407880eb098e 0x11a457980d9092a 0x21dc44b82fd0f32))) (q (q (w 0x2cf4213887b0866 0xbee1298b4308a2 0x125442f8655098d 0x119c3cc8af31626) (w 0x2cf45a182fb08e2 0x1144129842710f6 0x10cc1e3887685f7 0x25be1be846715e6)) (q (w 0x1e641e3846915e5 0x114421982fd10ee 0xbec4b7889706fa 0xc0456842fb84a6) (w 0x1ae413a42fd8606 0x185420d86c501ba 0xc041f9844f0bba 0xbec12980030606))))))) (q (q (q (q (q (q (w 0x21ec4248b05105e 0x14243b74003884e 0x217c3cc8355056a 0x6440c581030802) (w 0xf1c1968b0f167a 0xbec0018af301b2 0x21dc4248b05105e 0x2cd4213887b0866)) (q (w 0xd42001c42710f6 0xaa43b740d980d2 0x24f459e84b10802 0xbf444b860d0e82) (w 0x1412258c25308fa 0x14cc49ec6050666 0xa5c4478583110e 0x12c426486550ca2))) (q (q (w 0x276432481b70b02 0x1d2c3a086c11216 0xbf444b860b0c1a 0x109c43d825308fa) (w 0x10cc43b800307a6 0x2124582882f05f6 0xc5c1998b3a85fb 0xbf4284844506aa)) (q (w 0xc1e9842710f6 0x21dc588843310ee 0xad44d542fd8866 0x62c200885f0f32) (w 0x13040b48b3d0322 0x21dc00183d305fa 0x20bc12982fb0866 0x1282001c849160a)))) (q (q (q (w 0xaec4f042fb8302 0xe001895285fb 0x16b2222c50b1449 0x16aa258c2390782) (w 0xadc13247998e66 0x21263608aac905f 0x140a42fc3f50cf9 0xccc30081cf164e)) (q (w 0x223e26688778a5e 0xf7444bc07b0159 0x25be2cb85ba92a7 0xd424f0c32f06a9) (w 0x3c420c805d073a 0x29a602e810c944b 0x2bfa556c343082d 0xe57a88930006))) (q (q (w 0x106a568c16f1305 0xf7c1ab4af387e6 0x2bfe328895695eb 0x127a582c60904f5) (w 0x1cc1ab4b118882 0x2c6615a87789627 0x2c9e00182831025 0x6d259ac365093d)) (q (w 0xcfc5604b3b8416 0x2b0630284190836 0xd0259ec2230b35 0xd0627f85010c0a) (w 0x2d0e1bc843906bd 0x8245a2c0330369 0x18dc2f284e70cc6 0x2d1e326856f12ae))))) (q (q (q (q (w 0x1daa3a7c4cd0e9d 0x17523b5c17702e2 0x2a725a4c2cf0ca6 0x19aa54ec1f505aa) (w 0x26425a5c0c50196 0x4aa4c8c46707e6 0xf4c00a412b8546 0x146c46c42a3878e)) (q (w 0x3c5584b4d8a26 0x19ac5a14ab191c2 0x18ac1338629003e 0x95c1334b4f84ca) (w 0x4ae095816284af 0x1d3a5a8c0f30831 0x66c417474f8a4e 0xa543e7482f832e))) (q (q (w 0x2d5618884d896a7 0x6525abc7790fb5 0x65c5aa4b5980ba 0x10c44024b55833a) (w 0x2d762ad8a6296b7 0x16f25afc4271009 0x10c43f74b6187be 0xccc52587f696c7)) (q (w 0x1f9a525c199064e 0x18f425b4b658866 0x5400c819496cf 0x1f3a5b5c00f16d3) (w 0x13345404b6d8516 0x283650684f89503 0x1f5a5b7c6bb0c89 0xfb43624b7195da)))) (q (q (q (w 0x2dce30b819d0336 0x28ee0ce81991475 0x298a5bac3a90029 0x298a53cc60d14f2) (w 0xd02531c7f30aba 0x28ea1a0c5010736 0x28ee30687410e2a 0x20be5b6882f0fa5)) (q (w 0x298e3f9851514c5 0xd5a5bbc2770fad 0xdfc2724b7986fe 0x2bb45b986b896f7) (w 0x109c142880495db 0x15ea576caed0fae 0x27625b9c38b0422 0x66430a86c50d72))) (q (q (w 0x2db43e9819d0336 0x2df631e89d88d8b 0x1e345bfc4710c75 0x9a413280c90552) (w 0x2db43e981970336 0x2e045be86aa9703 0x193c14287d70d8a 0xfb40cc84230fde)) (q (w 0x2d7c2f98b6d0fa6 0x242362caed1012 0x1cc08640918476 0x2d7e1ce84c895db) (w 0x26d657389b50991 0x2dc25bec6c113b1 0x1d2c3e786c10506 0x2dc65a988050c1a)))))) (q (q (q (q (q (w 0x6643068af113b1 0x2db43e98b53100a 0x201428a8b709707 0xf7c3f74b7196a6) (w 0x1f9c3fb84311546 0x1f3c28c850d00ce 0x3c407581951706 0x20143eb86c50fd6)) (q (w 0x19f43fb4b8596a6 0x2e0c28c850d0fce 0x201436287eb170a 0x2da25c2c7d716a6) (w 0x11c40c584910046 0x8e36287eb0ff6 0x106c20e83a316c6 0x20044b58b8501e6))) (q (q (w 0x174c36287eb16e2 0xaa42fc87f30bb2 0x9a4064878d04ca 0x65c0cd8b53100a) (w 0x2daa5b4cb6d0fa6 0x14645aa4b6b8ff6 0x2d6a5aacb53100a 0x3cc5bb4b5b96a6)) (q (w 0x66433e8b7181ba 0x176436287eb0336 0x13645258a4e96ef 0xf7c5bb87f70a1a) (w 0x1b143f5819d032e 0x2daa527cb53100a 0xd3c24a849107a6 0x1364525830d082e)))) (q (q (q (w 0x1fbc52788010a2a 0x1c3c5aa87e716b6 0x1aac358863d0e2a 0x1fac0ce819716d2) (w 0x174c5a988050d8a 0x292e2fc87f30bb2 0x293e18d806906a5 0x2dd242fc0eb10bd)) (q (w 0x19f420c896307e6 0x217c0ca80f10dde 0x133419984fd149e 0x1b143f587fb0c0a) (w 0x20142878a3a832b 0x6543fb87fb96a6 0x293e03987ce9477 0x1fac0cd819916e1))) (q (q (w 0xe745b54b558d8a 0x2d5433e841907e6 0x1b04527835512c6 0x293e36287eb0666) (w 0xc341a9806916b1 0x217c527871309b2 0x14543fd87f70666 0x6740cb8a3b0fe6)) (q (w 0x2d4c40286c50fd6 0x2d4c30688048e27 0x2d4c402851b0e96 0x125451f80229477) (w 0x1e3420d84710316 0x2e0406485dd0bce 0xaa413486c50fd6 0x2db43e9819704ca))))) (q (q (q (q (w 0x10d43f740238336 0x1b0433b8b550046 0x10d65a988051476 0x292c40087130fce) (w 0x293e14787ce8e27 0x2d4c402802316c5 0x1ebc1f28a2e8047 0x5a40b9816d0eda)) (q (w 0x2db43e982b505de 0x2d923b6c6c50fd6 0x1e34238818b129e 0x1b3c5ad87ef0eda) (w 0x2d4c402802312ca 0x292c3898a4f0fb6 0xff45998b808047 0x65c4b28269033a))) (q (q (w 0x2d8c0cd8b6d0fa6 0x1ae4389cb53100a 0x8e525802316aa 0x2012019c0330641) (w 0x170a3b6cb5314f2 0x1f3a3d7c57307b2 0x8c51d87e70a66 0x179c5164a3b8cee)) (q (w 0x1f9c292867d0eda 0x9945b482a9086a 0x1b143f581970336 0x8c2848b6d0fa6) (w 0x1c4a21ac8011476 0x2d5435c896516d2 0x1fec4004435886a 0x28fa21ac4350fee)))) (q (q (q (w 0x2d7431c471388da 0x106c15485e71472 0x1c2c5aa826516d2 0x1d2c3a186c10cee) (w 0x1b143f581970336 0x8c2848b6d0fa6 0x2d4c402860d086a 0x13ea31cc0230a12)) (q (w 0x1b0438a8b551542 0x1fdc306874b0e82 0x6740cc86390c0a 0x2d4c40286c50fd6) (w 0x131a27dc0230a12 0x1f3a31cc18f07ca 0x8c21787e70a86 0x25aa3b6c809086a))) (q (q (w 0xaa45ab4a2d859e 0x13242ea81690322 0x2dac236857307b2 0x1db43f784950922) (w 0x8c284843509f6 0x201436287eb1012 0xfec39c402396a6 0x6740cd86170d5e)) (q (w 0x1aac5b687d3056e 0x8c41786770eb6 0x12441ec8b6a833b 0x1fac51884c30992) (w 0xb044df44358d8a 0x12445b5846f0f1a 0x114421987e715d6 0x66c5188617086a))))))))) (q (q (q (q (q (q (q (q (w 0x201436287eb032e 0x8c5b687d316a6 0x1fbc0c88b5b0fde 0x6760ce87db16b6) (w 0x1fda21ac50f0c19 0x1834284850f032a 0x2594387874314c6 0x293c3ed882f0d62)) (q (w 0x67440084330fce 0x8e5a988050046 0x14543fb81950fe5 0x10cc40087e70ff6) (w 0x20245ad87ef0ca2 0x25945c1882f0a12 0x2d5407986b90fae 0x201401186c50fd6))) (q (q (w 0x62c576402396a6 0x10cc3f787e7032b 0x99415a878d0862 0x1f4c0cb819b0d56) (w 0x8c5a9880516da 0x1f5a011c28f0fb6 0x67631e82730506 0x3040cd81990046)) (q (w 0x9a40ce86aa8047 0x65c0cd81990046 0x8e3e78b6d0fa6 0x28b20cbc38b0af9) (w 0x143401e41998ca6 0x66e2ff89b2807b 0x2d0a0cec5f9154d 0x4456c44fb8a9a)))) (q (q (q (w 0x1b160b78ac68afb 0x2af2387c54d1439 0x17d45a3476d82e2 0x1f3e328888a8f1b) (w 0x140628085df0a09 0x2ada282c5350f19 0x1e223c6c3530062 0x1e0a3e9c82700e2)) (q (w 0x2aa23c0c7810a1a 0x6ac13447d78032 0x1f9e32689288fb7 0x13623f5c3830065) (w 0x13e226cc269149a 0x1fce10b87ef93ae 0x17523fbc8cd1509 0x9d2168c57505a2))) (q (q (w 0x2406d47fb95e2 0x146445340db8022 0x8ba400c861119e 0x94c25548058b02) (w 0x20265af84c28957 0x1312417c4710c7d 0x16b2445c3d908de 0xbb2494c2150436)) (q (w 0x39a4d9c2531566 0x275e13a82730076 0x10e02180470831 0x23dc023c9190c19) (w 0x125c07a8ac09233 0x192250ec0170016 0xccc50a41138226 0x1645614a2d8c0a))))) (q (q (q (q (w 0x15e431b4a3b8012 0x18043f34a3f841e 0x1d601180748fcf 0x1a50dc0231435) (w 0x8c33540078046 0x198601186608cd7 0x1a92333c0230ccd 0x8c35346a58046)) (q (w 0x1a8601186a08d4f 0x19ea332c0230cc9 0x8c0f1467b8046 0x292e0118a9683c7) (w 0xb12343c0230d0d 0x8c12b42c58046 0x29360118b4e84af 0x2b6a011c0231695))) (q (q (w 0x162c46c4a4f8ed2 0xde43434a638b0e 0xefc0d484ad0b5e 0x14cc29388a911a2) (w 0x247c2c4858711b6 0x1b4c39985090a9e 0x247e17886d50e06 0xedc26a83790959)) (q (w 0x16340d48687061e 0x236c45488d10b16 0x23ac29685430a72 0x1b543858703123e) (w 0x14242a782f10d9e 0x33c06a889485e3 0x263c0b889aa861f 0x10bc45443b78906)))) (q (q (q (w 0x2a7253cc073123f 0x434256819308a2 0x1e2427383bd034a 0xd7c125823d0ade) (w 0x162c0ef85f911d6 0x6fc17888d10b06 0x1a6c0fb81f90352 0x1984333866b0d42)) (q (w 0x2c407181b70436 0x259c48289d901ba 0xb9c47288ef14f2 0x19242a784a3029e) (w 0x187c2e2897f11ee 0x69c06084830c8e 0x1c0c366863d003e 0x5c41db82ef0daa))) (q (q (w 0x1a6c0df4193964e 0x143442a41f78cce 0x10c40c942f190a6 0x56401c815a8327) (w 0x19ae01181150073 0x263c0c9892f04c9 0x64e0b88a990906 0x2a0234dc431104d)) (q (w 0x64c34d48538a4a 0x24be14a88288327 0x26f4412853b0fcd 0x29e614a881d1032) (w 0x2ce05880b302b1 0x16340d6851d09a9 0x6a453c415983c2 0x1b640ac81e283c3)))))) (q (q (q (q (q (w 0xe408a86830d26 0x1c7c0ac40398a9e 0x198433386a10d2a 0xeec1bb81e10072) (w 0xe6305854f0906 0xe41af86850cd5 0x100c06484ad0726 0x24bc21784230802)) (q (w 0x187c00f85c50a9e 0x192447b897f0c8e 0x120c0b886890166 0x1b543858703164e) (w 0x5c417786cd0d9e 0x5c43568193076e 0x13fa01cc483131e 0x2ce26681c70a4e))) (q (q (w 0x5c401c8a950ed1 0x83410285bc8073 0x6b43338694822b 0x1a8434c81bc82b3) (w 0x6f61df85ac8327 0x6400780150e39 0xf542dc41c79186 0x2dbc4ec41e18ae6)) (q (w 0x106a0f1c1b90b1a 0xe4e1fa860901ee 0x13221dbc5e90bb5 0x6844f344038322) (w 0x4322f4c5010bb7 0x562335c0f10086 0x5661328267003e 0x161c32183910b4d)))) (q (q (q (w 0x1d2439987411216 0x7940f782d68c87 0x72419f85028d07 0x3244f846858c0a) (w 0x1a2647f896508c2 0x1a4e1c4837f0981 0x4a2041c2110105 0x10cc44d4695856a)) (q (w 0x229236ac4270d33 0xf7c2dc46d98866 0x71a4f3c5530aaa 0x109c47249f18862) (w 0x2a0630b84ec94f3 0x286a542c97d0c19 0x2a5632288f7090e 0x208a2b2c5650d0d))) (q (q (w 0x69c2734a97851e 0x139c5a284e49533 0x14ac299824e9543 0x10cc45a88a5161a) (w 0x7c42aa81eb084e 0x260a553ca970aae 0x2a9c4724aa982da 0x14c40e984fe954f)) (q (w 0x2a9c2ff85570aaa 0x195c1f285b88a63 0x93c294819b1186 0x7ac5538531049a) (w 0x155c2a981f10aaa 0x33c183419b952e 0x9360c3810d01aa 0x9ca127c23105d9))))) (q (q (q (q (w 0x1d04360890b131e 0x1c41ab45318e96 0x1754328825107c2 0x154c0f881eb08e2) (w 0x80c26b4071952e 0x93c43741eb83fe 0xc448141f1952e 0x18bc192800b005a)) (q (w 0x11c42e985d90bf2 0x23a40c58071105e 0xaa415a82b70f4e 0x154c1b783670ab2) (w 0x265a038ca9710de 0x1abc23087a70316 0xcd418388e901d6 0x279c3ec87470ca2))) (q (q (w 0x143c28688e1119a 0x1b4447f897d0c1a 0x1cc03881f10d9e 0x10cc21888a51186) (w 0x1ffc145883f0266 0x1a9a038c19b11ae 0x51a099c2ab0566 0xbb20cdc1490052)) (q (w 0x8c27d41f19272 0x1abc0dd858b03ff 0x191432382670c52 0x242c4b288ff13b2) (w 0xbb436686cf0c7a 0x94615b861704a6 0x1c6038829511c9 0x208a1b3c06f06a9)))) (q (q (q (w 0x13c556407180e2 0x186422a862686df 0x1c40ee882289af 0x189e077841880e3) (w 0x208a028c0510685 0x2c40ac47ff852a 0x6ec129826704ea 0xadc4ec82fd146e)) (q (w 0x1da433b86c10c2e 0xbf6540876111fe 0x185c38c876509d9 0x279e0368784932f) (w 0x157e2b0855f0d0d 0x1c8a553c04b0685 0xb4c41747238cca 0x2ab62a985590bf6))) (q (q (w 0x20fa559c3e10981 0x18a2556c7a7155a 0x2ab230dc61b055e 0x282215cc2b30572) (w 0x8dc1764aad8c2e 0x2b0e11a8686957b 0x6fe0df867b0d2d 0x28a427646978b12)) (q (w 0x29e63ff8a789453 0x1e12563c28b1045 0x23940b4818f0fca 0x279c08647858ffe) (w 0x1dbc17680c10472 0x1b0413a80dd0dae 0x1ffc472860d0e96 0xa0c41149e784a6))))))) (q (q (q (q (q (q (w 0x16fc1ef86d89047 0x192256cc8e10ca2 0xc9c23e84450d2e 0x17e452c841b119a) (w 0x1e9c41785d30bb2 0xaa415c82b50556 0x154c2a5855913ce 0x3743a0890b0e2a)) (q (w 0x276412982750076 0x2394306874b0d82 0x1e14563883f0ffe 0x215c3ff886f052e) (w 0x22d456c8ac71046 0x154c2aa88e914f2 0x1ffc47288c300e2 0x13ec01d80228573))) (q (q (w 0x1dbc13a86450732 0x215c12989d911ee 0xadc31486af1046 0x23fc48582b90c2e) (w 0x1d2c3a187410d82 0x20fc446886f0c1a 0x2a5c3ff88e5158e 0x23845b088a48047)) (q (w 0x154c2aa850f0a26 0x230c3ff88e500e2 0x1b62038c0230a12 0x155453c88b5161a) (w 0x142403888d70aae 0x8e3ff88e50046 0x8a038c5c509f1 0x8e3ff88e50862)))) (q (q (q (w 0x1e4eb80070cfd 0xae636283b50d0d 0x19821dac5f909cd 0x1be423244fb8196) (w 0xd74232454b8d52 0x11a42378a5c86bb 0xacc0d4826a88cb 0x1556328894e8aa7)) (q (w 0x155e29583df069d 0x15662b785370b85 0x140a33fc99f0a01 0x18741af41cd839a) (w 0xe5e3248647072e 0x253a34bc5890c91 0xde42b646a98316 0x117c22a86e28db3))) (q (q (w 0x2274238879c8dc7 0x15bc29b84e88df3 0xd761ac835c8f0b 0x1aa20a8c1510d39) (w 0x6043c547a788e2 0x194432988668fff 0xae0158b3a9047 0x210241fc2550e71)) (q (w 0x216242bc8370ca2 0x1392437c8510ca2 0x384528488d8a42 0x22962bc81b481c3) (w 0x7d2446c4cd1119 0x8c4ce41f58046 0xb5601182d4916b 0x81a461c0231391))))) (q (q (q (q (w 0x8c16342078046 0x233601189ca858f 0x52007c023001d 0x8c00c40158046) (w 0x19601180648033 0x2a32123c023048d 0x8c09648d78046 0x21de0118876825b)) (q (w 0xa8a447c023111d 0x8c54e42a38046 0x1f5e01187d691c3 0x176a2f4c0230bd1) (w 0x3c39540238046 0x3c00c86fe8bb7 0x23a600c86e891cb 0x3c00c80150e09))) (q (q (w 0x1cc2a18af4933b 0x6400a85da933f 0x3c00c86ca8bb7 0x4ae09581669393) (w 0x2c7a4e5c0790069 0x5447449d78a4e 0x7e417648e9801e 0x1a924f3c26502b2)) (q (w 0x1e42528c2ab0566 0x1cc3ec4a59857a 0x63c1f289de8fb3 0x25ec3ff87a093bf) (w 0x25ee2a18ae68fff 0x28a4b0c9610f21 0x5340af82d50476 0x1c720afc079028a)))) (q (q (q (w 0x7d253cc0cf01aa 0x1e5a546c23d048a 0x205a54bc1910316 0x14a54ec7711566) (w 0x6a04ac1c3012a 0x6e0078019002a 0x9920e1c619087d 0x1a9221fc2b30352)) (q (w 0x2722563c1590556 0x2b6651589c9802a 0x1912472c01511c9 0x281c0594b1f8b12) (w 0x992059c6070e9e 0xf34262474f8402 0x194443a44c58ca2 0x29d41764b338cb2))) (q (q (w 0x2d0e2c485a89677 0xd2503ca0709fd 0x2dfa0cbc4e9032e 0x743334b458c9e) (w 0x27b60d789ec968f 0x3a607480ed1129 0x1ad2076c4690d69 0x13225a5c3cf07b6)) (q (w 0x13125a7c65107ca 0x4841154b538932 0x2d563288ad28457 0x1e3210fc21f02cd) (w 0x27d25abc533066e 0xbec25f49e993d2 0xd841b2837f0992 0x1cda17dc20f0c6e)))))) (q (q (q (q (q (w 0x160427f4b598dae 0x29d45a14b5b8c8a 0x2d7e2c481f696bb 0x13025b0c95504e9) (w 0x158c2b24b638546 0x11a423780188ac7 0x2d960d983208acb 0x24aa597c471165d)) (q (w 0x11bc0764b69884e 0x15c418b84e881db 0x119c23685da96d7 0x2d0e11a8b4296db) (w 0x14f40d9831b09d1 0x2dd61e986b496e3 0x279e36b867713cd 0x30406481950f55))) (q (q (w 0x4645b1889496ef 0x2dc0c080d50282 0x174c2ef84ea816f 0x1a1a5b1c31b0283) (w 0x15a25bfc45f08aa 0x22d44cf45698e46 0x9ea391c3df0fb2 0xf64264427b85b6)) (q (w 0x2e0e1ea85c29703 0x2e1635c89650d29 0xf0e39783c30b59 0x8c411c8a610f11) (w 0x57c235806494c3 0x8e4530878907ae 0xbca0afc8070462 0x2e1e0bb8a618472)))) (q (q (q (w 0xf4c15489f3001d 0x57c26089b3078e 0x1eac06e80e908e2 0x1cc06080c916ee) (w 0x11b435a49f38302 0x119c35a4b8988ce 0x22a451584c3159e 0x231c51588a89717)) (q (w 0x2b3c24986b4971b 0x231c0c08b8a971f 0x2e2c5c68b8e9717 0x2e2e46381811152) (w 0x152a325ca1b0c95 0x178c05f43b98772 0x2e460b48ace971f 0x184a5c9c4671391))) (q (q (w 0x10b44c24b958a76 0x164c280442d8926 0x6160c287b2930b 0x13aa5cbc5930b81) (w 0x22962fc84e5114a 0x170a026c04d0a05 0x91c18b87d70792 0x1f5e27384e50c42)) (q (w 0x1f5a595c5f91655 0x17e451c819d0bca 0x11cc4e447d78ade 0x145445e4b9988d6) (w 0x6cc4eb4b9b918a 0x1dc03a4b9d8636 0x281c2814075826a 0x4d61e386b480ef))))) (q (q (q (q (w 0x1f5a503c5f911a1 0xf7c2ac47d78a6e 0x3c00a86e48ab3 0x143c4654b9f8032) (w 0x16541634ba1919e 0x67412345958b76 0x91e1978984833b 0x2e5a2ddc31713a1)) (q (w 0x17c5ab49858792 0x15d62ba81f480bf 0x16e24e8c5931601 0x251c4c745978b2e) (w 0x2a8410284e6928f 0x2d5e44c87ca9603 0x2e5e310846b0c7d 0x14025c9ca2b1725))) (q (q (w 0x2b825d1c581036e 0x23ec5744ae18a42 0x202424989c891f7 0x11c40be8b2f1456) (w 0xf1c24c84be965f 0x2e963338a508933 0x2e9e2bb84730c6d 0x83a5d4c3770e1d)) (q (w 0x62c264420f86fe 0xa7614e82d69757 0x9ea107c20f0c6d 0xc8445241cb8396) (w 0x1a525d6c00b04f7 0x8d45284baf84a6 0xf5c03d838c9763 0x2ece2bb831708e6)))) (q (q (q (w 0x13aa5dac30f0219 0x1a418d810d005e 0x18ec4048a72805f 0x231c0c58471171a) (w 0x251e4a389aa94e7 0xfe20e5c6070395 0x99a05ec0bd0896 0x1b3c4858965131e)) (q (w 0x99a1fcc2ed0d9a 0x1b220f8c25303e2 0xe2c04146c9805a 0xe2e30288528107) (w 0x91a429c53716d5 0x17d459142478a56 0x1ebe32887ae9647 0x2aca3d3c6510f4d))) (q (q (w 0x17cc5a24b6b831e 0x277e03689de968b 0x15625c6c5f51729 0x14ac4e845598ca2) (w 0x2e562fc8ba693a3 0x2aba513c50f144d 0x441154aaf8c0a 0x158e2a685628457)) (q (w 0x1f3a2afc54d0abd 0x6e43f947cf8ab2 0x23ee28588fa8fe7 0x1a2217fc2ff072d) (w 0x29f417f43978582 0x17cc3278b1685ff 0x124c23384be8d13 0x2e9e0c08ace94fb)))))))) (q (q (q (q (q (q (q (w 0x28343b485cd13c9 0x206a2e6c58312be 0xe6c27e49e58846 0x2ede1e789c8941b) (w 0x18ec2ea86230ae9 0x2ee6245895e8aeb 0x203a5ddc689103d 0x2b3c56c4bbd850a)) (q (w 0x1ecc0c08a7d159f 0xf7c4a682b51132 0x2e443d94a7d8f4e 0x272415a88991356) (w 0x11c4233846d129a 0x2ef41298a7d05f6 0x184c2ee84cf080e 0x279440685f30c9e))) (q (q (w 0x188423382fa94fb 0x2b3e0c08ace85f7 0x2b6648486bb1771 0x203c4128acf0f66) (w 0x193c26782fb050a 0x2eec40684070be6 0x205c4f28a7d0a7e 0x2d143c84a7d884a)) (q (w 0x2b3a5a2c2a9056a 0x26ac3d98169085a 0x203c1298b451132 0x184c2f085dd050a) (w 0x20342f989e50c9e 0x10b429d881c885b 0x248c212881714fa 0x522216c295051a)))) (q (q (q (w 0xe842cd4a7d8102 0x14c04a83550a02 0x24d204ac3370392 0xf1c00749358a6e) (w 0x10b44134b4587a6 0xad453987aa9723 0x251c1774a738552 0x175c1668648928f)) (q (w 0x1da420785330ba6 0x1b0437988db14e6 0x22a44838ad91132 0x2e2c3e580e50916) (w 0x23ac141885b1222 0x2e4446383ed0e46 0x109421188431152 0x22644b342cd885a))) (q (q (w 0x1c8e3d58873056a 0x1f2c166818b0322 0x2e4421188c71716 0xb362168843084a) (w 0x46403e813506ad 0x5340a380e9005a 0xc3a03ec07315da 0x17e299807d00be)) (q (w 0x1c5c483840d0889 0x4d63b487630d82 0x102c27b871b120d 0x142c09a895f0812) (w 0x2bb209ac4cb0b06 0xc9c3c68ab701fa 0x122c07286f3081e 0x1cc1f684070f96))))) (q (q (q (q (w 0x11c402f40fd90b6 0x17e15482b50f56 0x2b41c3802d0649 0x1e241f08357070f) (w 0x17c0f882310472 0x1cc21188c701fa 0x22a45c8853310b6 0x1eaa205c42d084a)) (q (w 0x5a40c589ab056a 0x94c09a88db0816 0x23ac439828310b6 0x133c16686510caa) (w 0x210c5c88423118e 0x29cc5ab4135885a 0x25418742cd9716 0x256039807d01d2))) (q (q (w 0x1ad40e483f706d9 0x16041e384b30a02 0x280c32483550c2a 0x1b042078769064e) (w 0x122c072874d0de6 0x13342dd80950f96 0x17e40398807173a 0x1944141885b0a7a)) (q (w 0x1874343409588e2 0x16ac27883751106 0x101436c835d0b52 0x1b7c01087270462) (w 0x199c35381a703be 0x2b2413481b7158e 0x1bb439989d901c2 0x1d843b286c10cee)))) (q (q (q (w 0x160c12983ed0ed2 0x15dc2bc8a7c8043 0x11f44178b6b016e 0x84276895f0c2a) (w 0x1f418780d5006e 0x25446d8ad90f96 0xacc15a87ab08e2 0xfb431282a90556)) (q (w 0x14f4039889311c6 0xb3432888eb04a6 0x22a45c8828310b6 0x210c09a88d10bf2) (w 0x10b421188c7084a 0x21410581de8043 0x37418d8317049a 0xd54056808b036e))) (q (q (w 0x2ac4ec890706ae 0x1aac3c4863d07c2 0x99c3e582310472 0x23ac010889903e2) (w 0x1cc40382cd0ca2 0x216c129853d0bf2 0x2e4409a88d10506 0x108c46384251152)) (q (w 0x86488842d1086 0x62c0c887230f95 0x231c42180210302 0x862168b910846) (w 0x86010826316d1 0x1f618d853b06a5 0x43204ac4251139 0xbec25040b780c2)))))) (q (q (q (q (q (w 0x202440b894f165e 0x101c238818b0986 0x39621285f30c9e 0x4d63ce80c91065) (w 0x2472166c0c90f49 0x39417dc7910192 0x39614689e50042 0x20921aec4490289)) (q (w 0x247459787b315b2 0x193c591880f103e 0x205c14284710a0a 0x394010842505f6) (w 0x19e2072c28d13ca 0x87c16f42fb8b12 0xb7e2af84d4843f 0x209a1bac07109d9))) (q (q (w 0x212456440e581ca 0x1934590440b8b1a 0x10b614a80e4881b 0x26ca26ac47d13e5) (w 0x3f4074805f02be 0x37414180730182 0x3243d587a711d6 0x231c4958b77020a)) (q (w 0x108c21288a90042 0x10b407289671222 0x257c26a87ca80bf 0x1eac3d388eb15b2) (w 0x241c36087690192 0x231c5bb80dd12ce 0x109445480210846 0x394216892b1222)))) (q (q (q (w 0xb2c47e814c81fb 0xd4c1aa85e907c2 0x103c32483270b02 0x3a44f687cb0916) (w 0x17c2fc8b9d099a 0x1da407e88db0a66 0x241c35f86c10cda 0x1eac06e810508e2)) (q (w 0x259c49580c916ee 0x231c01080c107da 0x109445480730846 0x207a010c0e5085a) (w 0x209202fc81d0a1a 0x146440e40e58a1e 0xdec19040fd902e 0x109c010415f8692))) (q (q (w 0x20e4286883a8643 0x103e4a488be87db 0x7d2216c0cb1749 0x13562fd88cd14a6) (w 0x17a63fa850d0ff1 0x19b628c850d1141 0x19b444f85131195 0x1b7e43e8ba08cdb)) (q (w 0x1bce2f285d70c75 0x1c6e420850f1075 0x2282391c0dd120d 0x1a923a6c8a70a1e) (w 0xbee15582b305f6 0x154c13581ab04ad 0xbee5d882fa84af 0x7c22a9c25504cd))))) (q (q (q (q (w 0x1eba352c2b3046e 0xfdc00c47f5951a 0x212611c877087ef 0xcf428383ab00a5) (w 0x22e04580a4867b 0xeae1bd839f0029 0x1cb243ec3d911c9 0x17e4570472d8d4e)) (q (w 0x23f614787d09133 0xf3426283a90b7d 0x15d616385749293 0x7d24b3c3c906a9) (w 0x188c4f68a8d12de 0x25be29c856f0bca 0x13f23a6cb4d0e99 0x179459849f3873e))) (q (q (w 0x15bc56989570a0a 0x144440f4a038a6a 0x1352529c825102e 0x14ac4c242d185a2) (w 0x90612081f489ab 0xca62c28329122d 0x16161eb83cb1391 0xbba1e5c3cb13c1)) (q (w 0x21324c2c6c314a2 0x13924f0c8590a36 0x21a21bdc37f06f6 0x218a539c86b0a1a) (w 0x1e8a53ec8690a32 0x146c3d44ac78a32 0x144c4314ad98f3a 0x144c4194ae190d6)))) (q (q (q (w 0x143c4354aed9076 0x16343224b2f90e2 0x6160c288109663 0x1f225a6c18f0981) (w 0x23c224ccab10932 0x10244af4b57856a 0x8dc5134b69888a 0x1c544858b6896ef)) (q (w 0xf241ea800e96d3 0x2ace0c68ab29717 0xb425c8c2a90ef1 0x19f2168c1f303de) (w 0x14cc2814ba181e6 0xadc4904bb18666 0x2eee3a2860c9773 0x20f641e8acb10d9))) (q (q (w 0x105a436c5931351 0x167408a49a98bb2 0x4560f2836107aa 0x2b2a5dfc28d1235) (w 0x160433c4bc18ab6 0x2c9c33086e29787 0x19142d08aca8dc7 0x1aac33b890b0eb6)) (q (w 0x185c129826703e2 0x1ab42668a98978b 0x28dc098855b103a 0x4c630b86af1596) (w 0x276458f803b03ed 0x1d44360890b120e 0x30c06381310eb6 0x185c17e881f178a))))))) (q (q (q (q (q (q (w 0x1e4440d8657104a 0x183c14a8b271052 0x2efc129873f0c22 0x4c61428295101e) (w 0x2e414f81390249 0x4dc01a413982ba 0xc1c0f48211041a 0x13c2bd8349069a)) (q (w 0x17542e985f9082e 0x2e40ae81390c76 0xbcc5ac85aa826f 0x1df445885830472) (w 0x2e343008865116e 0xebc58b83df041e 0x5762f986370ab6 0xd0c117801303e9))) (q (q (w 0x2bcc20c860500a2 0x119c57b405186d6 0x4dc0f9812483d3 0x9b416b41378172) (w 0x83c51f829f09d6 0x177c1a4834b0c76 0x4dc20d84190ba6 0x18841b283f31322)) (q (w 0x62c25f83df03d2 0x206209bc4670986 0xa7c106c2d70516 0xb9c2e9863b147e) (w 0xd140858352845f 0x17c426684dd09be 0x18841b58637041e 0x20d428a879a8217)))) (q (q (q (w 0xc842fc85fb115e 0x974008810a84db 0x28fc14f82d7024a 0x112c31083650c76) (w 0x18841b2822f04da 0x1e7c173816908ce 0xf7c19088b70316 0x22c405988188217)) (q (w 0x7c44c1884f0a1e 0x7bc16488350192 0x8341548321116e 0x176431d820f147e) (w 0x22dc11c810b089e 0xb9c0c581370f3e 0x130c0b4862106ca 0x12fc1ef832103d2))) (q (q (w 0x4dc4b940b388ce 0x119c26184a3054e 0x4da059c3210166 0xf84059877d054e) (w 0x2ce1908467097e 0x49420c80110685 0xd0a085c29f0272 0x174c1b7420d809e)) (q (w 0x20ca085c10b0c76 0x10cc4e381351342 0xdb41a08035034e 0xb4404185b70b66) (w 0x49437985d503e6 0x2e409c80ff0206 0x1814579804f01ba 0x7a41f989910216))))) (q (q (q (q (w 0xf9c5aa831f0316 0xdac25f84c3031e 0x2cc1b284670c42 0x18ea01ac0b30daa) (w 0x5a42f9815d05ee 0x4dc45c408387c2 0x12fc26186210106 0x119c15380350642)) (q (w 0x2ce4d888b88107 0x216c1298b85120d 0x18140828af281ff 0x2cc1f989910216) (w 0xc8401a818b0106 0x119c261862106d6 0x20e248803583d2 0x22e2081c3211069))) (q (q (w 0xcb420b40218042 0x496284866e8217 0x42a09ac31114f5 0x9c184410b892a) (w 0xcb40858abf0726 0x4de24a8609078e 0x155a09cc49508f5 0x2ac44ce830511ae)) (q (w 0x57600a8019001e 0x141a0f4c3211525 0x83e30284170bd6 0x105a117c433102d) (w 0x13ac0a0825d8bd6 0x541a1426d8bf2 0x8bc488429f8736 0x10cc42642a785ce)))) (q (q (q (w 0xb5e21988328593 0x1217bc3db1391 0x174c48a4005892a 0x94c3fd860c8683) (w 0xd2e2e989a8868b 0x1072153c28f054d 0xa3c4e4436f823e 0xa9c09c80831456)) (q (w 0x2622153c6550322 0x256c31b444b8bba 0x127a1a0c44b0682 0x11ee20c841d088e) (w 0x137624085870c91 0x137e07d80f70609 0x15ee3b9806f1065 0x16de2ee85e714a9))) (q (q (w 0x178c307c5ef082d 0xc1c18484168cdf 0x1e6e14a86ca8e7f 0x15b23fdc321109d) (w 0x26022b6c6a70e4e 0xad401c49158776 0x25ce15b803892b7 0x140a4c0c2b705d9)) (q (w 0x181419981a1034a 0x195c59041a58fda 0x268623483709313 0xec058801f03ed) (w 0x4c3cd88068163 0x22620fbc017001a 0x10cc37248078ade 0x4c00b800d1133)))))) (q (q (q (q (q (w 0x268623789a09353 0x271e30b80470c89 0x1302492c925091d 0x14cc3654a3f87b6) (w 0x2956009800d002e 0x1fe452a84270349 0x109c0fb49a99352 0x2a6621887f094ab)) (q (w 0x343ea828b0d95 0x1b2a558c0170026 0x5c009800d0506 0x49e2378126957f) (w 0x94c06280cb000d 0x1fa442986f695ef 0x5c289850f0bd2 0x13bc0cf8013001a))) (q (q (w 0xbfc4bf864a8bd3 0x25ac32887f11556 0xbfe1b987fd0fc6 0x187427b83950d0d) (w 0x13b42c1895f0b8a 0xbfc40187fd0fc6 0x202c3c78a510d4e 0xadc15a82ab0566)) (q (w 0xdcc3fe876f0552 0x2b243a0890b0e2a 0x17a4306874b0d82 0x4c00686ff04a6) (w 0x6ec4ec42ff802e 0x1ff43f18a510cce 0x6ec01e82768c97 0x1a843488661035a)))) (q (q (q (w 0x54201ec7fd0fc6 0x7e457b803d0c3e 0x276417682ef0376 0x273436b87e3120e) (w 0xbfc06280cb0c96 0x1d0438a82531592 0x18343a586770d82 0x1bfc37389a90bd2)) (q (w 0x7dc52a8ab1157e 0xf600b8013001a 0x14243e8807303bd 0x1fa422680c10ede) (w 0x243c17781690866 0x98c30581a1033e 0x2afc37f82ed0462 0x1b9c0fb8a551562))) (q (q (w 0x546009800d002e 0xd44192853d052d 0x2ac04f83a706ce 0x4c00683e100de) (w 0x1cd444c819f83da 0x5a40b8816f0fe2 0x8c40a8814f05de 0x98c373860b05da)) (q (w 0x4c00681f7157e 0x54601e8ab1002e 0x1f443f8811f0329 0x30428984310fd2) (w 0x1a5459b860d0f1e 0x1b4431e896512fa 0x26a40a886cd0d9e 0x2afc37f82530dce))))) (q (q (q (q (w 0x5c009800d03ee 0x67c39a41519562 0x374118823900a2 0x1b0439982751262) (w 0x143c306874b0e92 0xebc2ce88030b06 0xb7404f84c10ca2 0xdc44e784910106)) (q (w 0x182c0f981ed03ce 0x1bfc37389a909de 0x11c400b8013001a 0x3741a240518316) (w 0x13144ff874d0832 0x62c0288b0f092a 0x98c4d484ef08e2 0x4c00686ff04a6))) (q (q (w 0xad43c78a99002e 0x54455f82b71016 0x7dc52a86fb007a 0x4c00680170dce) (w 0x31427d400d9562 0x5e47e800c8027 0x1caa01ec39b0685 0x10c444a4051920e)) (q (w 0x67e2c1876c82a3 0x68627c832b09ed 0x24620f3c37d0985 0xf844fe41ed88fa) (w 0x7de300841683e7 0x225213bc0ef130d 0xc1c0fb8b6b1132 0xb7623880170612)))) (q (q (q (w 0x146c5cf83e1069d 0x24143a0860d0a12 0xd163cd86b485ff 0x37407986ff05fe) (w 0xd8c1b4830706da 0x13e623e8017060a 0x143c27dc04712bd 0x181444a87050bd3)) (q (w 0x13e420e864b8c02 0x6c39a82dd08fa 0x9dc3d8816d02de 0xd8c1b4830706da) (w 0x1c1216ec0170612 0x160c4e344f98c0a 0x1c14373c50f0da3 0x7dc44a84170c0a))) (q (q (w 0x1ba400b8309060e 0x143c54246fb85ba 0x23dc44a87050ec6 0x1ad23b6c6010c0a) (w 0x241c39582ff051a 0x1bfc47b87690d82 0x1db420e80dd01e6 0x125c3d8816f0e6a)) (q (w 0xb7437486fb08fa 0xda4183830506da 0xb7600b830906c6 0x5c18483070839) (w 0x1bec30081508df7 0xb740e38171121e 0x5c1b1836906da 0x11543154151880e)))))))))) (q (q (q (w 0x94c15b8b1a85bb 0x1db623e873e8df7 0xbcc11c82ff0e69 0xc141b689050d9a) (w 0x5c1b18369060e 0x127c37f834502a2 0x107406e80ef01e6 0xda41b18309060e)) (q (w 0x192c23e801706da 0x2a1c13a415188fa 0x1d2c2e486c105ff 0x143c023843509da) (w 0xd160a88017060e 0x1c141a286010d69 0x1cfc30486050dfe 0xdb41b4836302a2))) (w 0x8a42cd4151802e 0x29721a2c50309fa 0xd8c1b681510502 0x140c01706d2)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,9445746393866841620625),(3,6287759922768080307516895232311300),(6,1573027),(7,119860593524869),(9,1787965339506745350),(10,119860593524871),(11,163),(12,119860593524883),(13,981897982155915292),(16,139104865665144),(17,1040433780048076967),(19,1044949476249747589),(21,98967322140813),(23,604184865318429932429323190405),(25,112163609419941),(26,1153060607929073883),(28,436884902009806879),(30,1035942826683719814),(33,122060220211335),(35,25703686248),(36,113260906135695),(38,74357498236005667501695111),(39,1108007568553951367),(40,93698392505599518212284438),(47,1035953269896061033),(50,539803519761609985081052635269),(56,13208422760010325221414),(58,3166850113202627106908418604445470220431294481),(59,74357793388417197140197542),(62,9187509983536231809157),(65,1153060607929049303),(69,62870046294216368882516103),(72,62870599741582824055120008),(74,123158724870231),(77,549707643026093256057979797638),(88,30830043577577799434821653),(89,14362280022),(90,129660319644891343849947155),(91,720658413684662405),(93,1040449725517054102),(94,14363025563),(102,8449545644995674964101),(105,968373436358566035),(108,936859236700815493),(109,98966516703367),(112,170430141227027),(114,1080956277666685031),(116,1116980128896811128),(118,9150598491985956544632),(126,1026930677478531177),(127,74960115971417532077940758),(129,139102583685172),(133,9076811512392852299977),(136,1013430327111630998),(137,4169459613798282952752),(138,72846340956972236735357093),(143,170434436194354),(145,8117414157133615865989),(146,27919196281),(147,8302034745000006516893),(148,1387141674136125469),(149,549711269803552101045015560334),(150,1031448024156020871),(152,9482761497892474323009),(153,15089914069593136472110),(154,13134568226422474448969),(155,70125999540869394259697826),(156,9445746393866841956512),(160,1112516666678870180),(168,7932757550916841644097),(172,6247229765882061438279230744051718),(174,4564081967666118052877509807964262),(175,114912321380484),(194,1013402285940146206),(201,32038674285319895036256262),(202,8301940149613669564564),(203,5111761501465224958596606862622853),(204,1139543210634780829),(205,8117414157133615939717),(206,633901773564567400001813487778),(207,4169428084750654242847),(208,7261909808262209505806627541467208),(209,100067639189659),(210,1044962120633180246),(214,1315106069726666756),(218,810742502202318980),(222,111225344864159682557190192),(223,32040297616812779986280454),(225,126035128804232467466305562),(227,1008926177124515936),(229,8523220018653901873302),(230,74357498236005667501957255),(231,609136625549358428175966994566),(232,1035927981531652230),(240,77380587593335931865243849),(241,549495783079452719),(243,9445746397715266904224),(244,1139530566855147724),(245,13134550210374361653293),(246,122603936096360),(248,2398346975800010866708),(249,68010194889099754821902481),(250,102266259734690),(251,1121518367436062918),(255,269899643983874462139260510214),(259,633901471333153050184327495884),(262,609136020754357694537387278535),(263,8781690632659889864870),(268,1396146124410445839),(270,15680227885003563122702),(271,549703412597462412191520178318),(277,68010157747890537482051728),(279,13423149177),(288,8892168410377017901201),(291,1085494517682479270),(294,60150036978055297937506438),(295,175933739245628),(296,37782732189509659102978096),(299,51177428023221085793878941840464576518),(302,1108010317802823878),(304,837769598330101906),(310,626467786025548770678129852580),(315,123709488152735),(317,5132024103121443053809331965591684),(318,442420),(320,75263565195201366383951985),(328,41543425797410182436457304481902772358),(333,15975429839976319565850),(334,7084410015749225414812),(335,8486484173537817460935),(337,1013429776953188487),(338,563016480854868028),(339,139103322169537),(348,3568263527607189246879915393821370851401130001),(354,307041168527758110209454997532),(355,1139516821281816738),(356,109963377582134),(358,1035913683047718933),(360,9445872508950931792053),(362,1139514621251829917),(363,109963243364404),(364,9298023808193998979227),(366,1711436586065551420),(367,484580867950477526198262923973449409314862),(368,105565935550622),(369,105565935476894),(370,905315893877219460),(373,1391648023012311072),(376,8486529194685113376822),(379,8302016732800855900305),(381,1000289707808124493122297569312),(382,37783101291024869933637685),(383,11437981243027986243634),(386,887298196832829572),(387,896305396087570564),(388,950348591616016516),(389,124804368744580),(391,1116979029250982008),(399,125358017413317),(400,2072663),(401,125357748953220),(402,125358017388676),(404,108203030288100962368938063),(405,12027664488512367419431),(413,122060220784775),(414,609136323133350497794323972231),(416,77380587570808036982833302),(417,1035941177416278150),(418,74357793388417197140459718),(421,134705074331846),(430,67405731997284298554245260),(431,15053020595190753755202),(433,923326993851793540),(435,1044949476249747601),(436,932334193106534532),(438,986377388634980484),(439,93700827786607408032702514),(440,119860593524899),(442,115465624150921100235956262),(445,9003056068993060839629),(451,68916446450874420485562504),(453,1071983720276877513),(457,122060220588179),(459,229256563433501),(469,1076480171736342663),(474,9335115478367811158180),(475,1153060608667254963),(476,168798831488399070400004514319924462108700),(481,124523528879920603478753297),(485,8560329695528098078856),(502,8486529193585601749044),(507,75566055071188231870718099),(508,3468280652822080782356),(513,1153045214430625985),(517,463922442357063727),(518,1139547611298930919),(519,8486529217774857560160),(524,122060220711062),(527,1013428127551529110),(534,2150098845719558045365482402496518),(538,206716307120231),(543,11363649248705133297709),(546,1612350795918647366),(549,138003139313814),(550,614079015092353729869428998292),(562,8302030241949530955840),(571,138553499295900),(573,74357203016031898994720918),(575,14610298741271156064322),(588,5192891137763879513674653631381534),(597,4612122903329062166566),(600,111225344864159680946511889),(603,27649843304),(610,76473450434700800018735264),(618,9445818460256972906672),(619,208915598770267),(620,257522057164172478927826354196),(622,210014305001551),(623,7932987261437885997188),(628,1062977070777794724),(636,9113659926605745651814),(637,544997684298965086),(640,1071984270166769830),(642,76473745654667421699965096),(664,207264250519590),(677,2515281263158786803703400460992540),(681,1387141674538803220),(682,9335137992517053128864),(683,8892371098750475092164),(684,9335137994716411928752),(687,279807395833728110513388732462),(689,309519165997544756919495245870),(690,1013431426018943123),(692,277331515939669825596911108140),(693,13429788193594314162220),(694,307042076882518952194490089516),(698,633901773675301922483341738146),(701,810723254305456144),(702,9187514494832574906515),(703,1135037413527748780),(706,981899631222128785),(712,13503521126143398363182),(714,42540427911505465924779328036943560866),(715,77380144848956864553672879),(716,131957436235982),(717,131957436039342),(718,131407076245678),(731,210023566991510),(733,76473561146694288360972489),(741,7707625167042290613445144036737044),(742,4169432591650762711078),(744,1896082519909613618),(746,1153060608667254972),(749,981897982156111924),(756,66528037625950),(775,1108007568553853107),(781,1711436585125765173),(787,122060220711071),(790,1711436585126035516),(791,1108009217821393055),(796,1153054010859307153),(798,3383607),(800,210015110307871),(801,13909394532861196697679),(816,1787965337157812228),(817,9187541525778134745284),(818,1751958533056086060),(819,1823994134176776196),(820,3318039),(821,999917325514866823),(822,1035953272043544681),(823,122060220711091),(824,169882935853116),(825,24764162152),(826,3514653),(827,3547445),(828,495447640419729440),(829,1769972931565568044),(830,1040449725517078678),(831,14094357434434529312862),(832,13577348635934461657136),(833,864795044384989340),(834,8560329705974398263431),(835,262470492037476332793191841836),(836,1139547610426384585),(837,3514655),(838,3547423),(840,3252517),(841,1067476821644779680),(842,1387144422915194909),(843,210014304976943),(844,117661166936150),(845,16644374625),(846,15237560077027937501210),(847,15385134029617613914138),(848,1783483730447679532),(849,14499618272979467206722),(850,4169256924874264649748),(851,1842030525603495980),(852,9445818456959310438557),(854,2398346974700297814048),(855,208915598639164),(858,1117012568181407864),(859,4612100382582146220070),(861,3137847),(864,3547447),(865,14942340130748496445506),(866,1441187618040832017),(867,3252551),(868,108313439338637),(869,92368775725188),(872,563016481458946151),(874,14362935417),(875,3547457),(876,13429788191944442880044),(878,3318087),(879,1080990369707925609),(880,1026900988382969956),(881,37782842991578435641458692),(882,900800198816596040),(883,68727597834343),(884,1134987379439861884),(886,3416405),(887,9076843046387410083975),(888,3514709),(889,1153060608063275196),(890,208915598770268),(891,1080944183911415920),(892,9335047906772287815708),(893,4611978782643293782038),(895,819735405523927094),(896,194070110986262),(897,3514721),(898,1035908187637710950),(899,29319919527915764756774934),(901,3416421),(902,3449189),(903,307042076661112988414421516332),(904,118208775512118),(905,9445872500153832145056),(906,3383655),(907,3449191),(908,3481959),(909,8855473082259047522356),(910,1008886589873487968),(913,170434436194357),(914,2271899778577775274351287710793772),(917,810728206269186100),(918,277332120402588641210264829996),(920,37783101313563761341857872),(921,3481969),(924,1860053722890649650),(925,4464580475937112850464),(926,1085494518890438791),(927,74357129229031411410845828),(930,3121529),(931,8892362091551219843205),(934,1080990367828877417),(935,11363685274753373192237),(937,563000535318757408),(938,562997785868541983),(940,15790975927630359339028),(942,14130714927699797540944),(943,42540427911503349861769561325069213852),(949,711647912471830561),(950,74356870735914802328141919),(951,4464580473187998277652),(955,8560329699926145007752),(956,544992733879042080),(960,8486529173794392449040),(962,9335137994714801275044),(966,8560316181430479790216),(972,15680241429891399680048),(979,1139543211977023645),(983,9335137996365679403184),(989,24093073512),(990,118207634505758),(999,76473450466227645402628272),(1001,1117003217701371920),(1003,633901773564567404400195633314),(1004,1085491218744918185),(1005,11363649242107861958661),(1007,8560316185279173566662),(1008,1080990366486618164),(1010,4464621029774571339793),(1011,1139547611097530583),(1013,121509458256037),(1015,108210298332288151586267174),(1017,108210298305266000844955695),(1018,626470506219336873336548696226),(1019,1026940575633997924),(1021,139102583701558),(1023,88517128732700),(1024,1080989268317249641),(1026,7010555477762455486575),(1027,1139543212379906212),(1028,1153045214430617760),(1034,4464580475937112711197),(1041,1157564208629153856),(1047,76473782561670216627486877),(1048,8855464075059792781364),(1054,114855037223830736656498795),(1055,15237560097920202006581),(1060,756683909819277361),(1061,8412616104406569263134),(1065,1085493418036633764),(1067,9482765963555997745204),(1071,127008023060627),(1072,1026930674324349033),(1078,74357830281905344760897734),(1079,9482765964655509372982),(1083,75264155684704446714396840),(1084,8412616117600708796470),(1086,72846082648514208632062006),(1088,810733703222796349),(1089,15385134050509878386741),(1090,9445818456959444811983),(1092,8412616116501197168692),(1093,77380144799411770892746909),(1094,9003096605238333579460),(1095,75264155698215245596508328),(1096,9298185943824139755625),(1098,1116972980930379896),(1099,62871706577752443885592712),(1106,626467786025566774630070681732),(1114,9445746390018014355616),(1121,623995533130310267332200071364),(1126,1139514621721690274),(1131,65894390187793823386845316),(1136,626471413061253001856599474333),(1138,981897982156128310),(1139,208924121587772),(1140,1135026966690889852),(1144,1441187618913247261),(1145,8855473083358559150134),(1146,15034138745),(1147,25636610142),(1148,14094843747870624481300),(1149,34156213174254881670037540),(1151,3416445),(1152,7564052382712138514580),(1153,544759509646406076895413289100),(1154,227055459819542),(1155,170427993726998),(1156,1396163716932083743),(1157,3383679),(1158,3137917),(1159,83021986971678),(1160,983104),(1161,27716862046),(1162,111225344864159682825822285),(1163,13208364209916567396422),(1164,68727597760606),(1165,16711581748),(1166,12080578612),(1167,136352864600161),(1168,4612235516959917572128),(1169,2039872),(1170,2150173131189928875084353894891550),(1171,9445818456959444811977),(1172,13577312602188096593959),(1173,983092),(1174,549490835948273696),(1175,16913473660),(1176,111225640025578959729721392),(1177,25637544058),(1178,76473561187226685007274180),(1179,74357498236005668642955430),(1180,2629941),(1181,14130642861308592652320),(1182,8781695141207319584934),(1183,210015110414430),(1184,1108007568553951415),(1185,25636610158),(1186,999917328266346631),(1187,3468280652822080651284),(1188,5192923329041194539364670300881056),(1189,2629943),(1190,10469965852),(1191,9445818456959310438560),(1192,1387138925356941332),(1193,72845344589573134576918664),(1194,25636487219),(1195,9445872508951536042172),(1196,7933005284632488460420),(1197,436884901539864605),(1198,6493974569610130817105),(1199,210014305050718),(1200,92369781506076),(1201,1044947826982305928),(1202,3416373),(1203,8892375592454497812616),(1204,9445872508950931939516),(1206,16711745633),(1207,633901773933556344464017268898),(1208,810736450055700532),(1209,563003284097769503),(1210,27716984926),(1211,88521222914112),(1212,76473782561672966145056988),(1213,77380144848953015792959657),(1214,3449209),(1215,25636380763),(1216,1441220604597805104),(1217,544992733878943776),(1218,53171269989667405922270528087542579232),(1220,1121530463808970977),(1221,77380587593335931865440464),(1222,76473450493253093336817865),(1223,25636356147),(1224,1139534415481462938),(1225,77380587633871626576699580),(1226,9445872500154973159629),(1227,197370726719591),(1228,15033368672),(1229,131407076188334),(1230,1035947774888738918),(1231,1085491218744901801),(1232,1013431426018992285),(1233,1040445326731427912),(1234,2398346975799809458208),(1235,1391681012522254396),(1237,2398346974700297781268),(1238,2398346975800010735636),(1239,905311496099233937),(1240,16711860310),(1241,2398346975800010866710),(1242,435603969843311442845647254387574379651132),(1243,208915598770236),(1244,563017030879133756),(1245,3121463),(1246,13423149153),(1247,37783433282875301464260644),(1248,2271904730338006202848682145497134),(1249,1441205211434975263),(1250,549490835277103142),(1251,68727597809768),(1252,119860593524904),(1253,59243416400319521383055493),(1254,1387141674270367780),(1255,1139531116677685405),(1256,9076883578784056991945),(1257,9335097462319832735908),(1258,76473634987712128721838227),(1259,9003051565391419875492),(1260,170427993727014),(1261,76473634987712128990462130),(1262,4612122897831168360479),(1263,1085491216597000332),(1264,8855337975369738035254),(1265,4612194962023282827317),(1266,15033761879),(1267,8782530966338704740240221312008198),(1268,7708197100478707265419444872773700),(1269,7932901679850289528979),(1270,9335097462319832473769),(1271,1108003719926767639),(1272,1008926177124515961),(1273,74357498236005668240351430),(1274,14020088513050473963612),(1275,14020088513050473570349),(1276,67101286662874168734933134),(1277,37783101313563761341874224),(1278,8302025743298779676831),(1279,8302025743298712887456),(1280,175932665503804),(1281,633901773859782885566607753384),(1282,9445818464106941358256),(1283,1139547061609234532),(1284,1720442135448969310),(1285,5030607103040759198264794079887496),(1286,74357719601440902302277839),(1287,1121523316177813670),(1288,3121509),(1289,9076811512392852299974),(1290,1108009218089869510),(1291,118210789040275),(1292,9187509987384724340872),(1293,33551491928950896100589612),(1294,1040455223410417811),(1295,208915598376989),(1296,15200626083974682902576),(1297,210015110225951),(1298,7933032307332180639879),(1299,13577348635934797389872),(1300,115465624150921100235956294),(1301,9445872500153832251552),(1302,1040455223679312073),(1303,9445746393866908729503),(1304,9445818456958974943392),(1305,9445818456958303469725),(1306,9445746396066401747101),(1307,14020088513050473963580),(1308,9445872513900143747260),(1309,68916446482413364322640007),(1310,1080989266169765993),(1311,8302034753246612160657),(1312,1067447680156934276),(1313,886461786031288140784654999584),(1314,8560329696077853819015),(1315,118209647952019),(1316,72846082459336082153635976),(1317,7748142940296344128765738736795692),(1318,34714098371530974360876913147404806476809793323014),(1319,1945617168344031263),(1320,14905446628856040955950),(1321,1080990367829262441),(1323,210014103674911),(1324,756690507694350397),(1325,74961333834901890245099640),(1326,981897982156210240),(1327,1720545485649223727),(1328,1441214007527866385),(1329,131956831281231),(1330,999917328266420359),(1331,107599010140684363347304516),(1332,905311496099233927),(1333,1711436585461653564),(1334,968387732626989206),(1335,1711436584052072507),(1336,1711436585461653596),(1337,8486529200182671515712),(1338,210014908588079),(1339,562985691576008733),(1340,1008892638194090080),(1341,13134568226422474448964),(1342,8412616123098266935360),(1343,25636356155),(1344,210015110439015),(1345,108312969494662),(1348,118207567093831),(1349,25636487227),(1350,1085469776657326242),(1351,12064648055249806393410),(1352,1950127362490720288),(1353,981902380337037398),(1354,7748189990480797316851808225034271),(1355,123705863176220),(1357,9335169515514481582200),(1358,68010268698575905854390288),(1359,8560329699926614810760),(1360,604186074354943536044875022504),(1361,8892371093253386739848),(1362,9150670547930928717944),(1363,1035941177416278159),(1364,4464580475936307404829),(1365,14942340134597927993410),(1366,1720443784716410974),(1367,70126220933327874010955926),(1369,8302034753246343700625),(1370,1040453574143320214),(1371,8560316181430479683716),(1372,594281344819665938696702656648),(1373,905310946343420049),(1374,1441214007528095789),(1376,8523395679379461947524),(1377,18777495598732707710884520403124232236),(1378,131957436063918),(1379,8412417925680925843484),(1380,1396172513025081391),(1381,14020088513050138124341),(1382,122608969900183),(1383,77380587521267340630360223),(1384,4464580475936307404817),(1385,9445872513900143747292),(1386,11806425149670160597009),(1387,7785431311700773118084),(1388,8855337961076086874140),(1389,1720437186975506463),(1390,1035937876733272169),(1391,92369514045574),(1392,8486403099393105141824),(1393,1121526065091354820),(1394,1121527164602982497),(1395,77380144848956865694474416),(1396,13134590746619634556964),(1397,9445818456959444656288),(1398,8486403092796035375156),(1399,36875853429412795251048468),(1400,3088695),(1401,1108007568822427798),(1402,8892375602350102446216),(1403,767548818697275429812950966278),(1404,1441205211435073565),(1405,4464598511778850947140),(1406,123709488226439),(1407,9335137994716412084412),(1408,604186074354943536044875063464),(1409,138003609215111),(1410,7932955736241568268438),(1411,4462669916623847844076646281920645),(1412,1950106471098654751),(1413,1085493419378811013),(1414,8781695141208057897161),(1415,8302025743298712903840),(1416,1008928926910234782),(1417,1044949476249731241),(1418,1153058410180968679),(1420,4464580475936642957341),(1421,2398346975799809409046),(1422,9187518998432538239112),(1423,210014909112367),(1425,140754200355045),(1426,999917328669073543),(1427,67),(1428,9187577559523157352663),(1429,9335137996365948010660),(1430,1153045214564941981),(1431,8855473088856117289024),(1432,210014909030447),(1433,1157557610485874752),(1434,1008928925903593630),(1435,1387141674270367764),(1436,11363487112521276694548),(1437,14094753691269427855407),(1438,131957436039345),(1439,25637412989),(1440,8560329692229227577479),(1441,13577312604388730609711),(1442,1013429776953188485),(1443,1824030971037630470),(1444,9335137998564367016093),(1445,9150598490336890331256),(1446,1013431976714698897),(1447,9335137992517052792977),(1448,122060220711095),(1449,76473450434699699634307231),(1450,9335178533710396661980),(1451,1441187618443485213),(1453,115461492616243473594761338),(1454,115465993126336620609208367),(1455,279808000333423298140639903748),(1456,1720545489340260374),(1457,9113736533433640059013),(1458,8449527630047342829733),(1459,20871848040),(1460,1860048775424024663),(1461,1013431976714641553),(1462,9335065932723052249140),(1463,20871856238),(1464,1062975419631083653),(1465,131957302001805),(1466,74961702832839809687953528),(1467,111225640025577860217970733),(1468,8744801638765309755528),(1469,73753035317191154398240964),(1470,238047958835238),(1471,309517049787010571166598676524),(1472,9445818456959310471328),(1473,77380144848956864352297136),(1475,1441214009675620369),(1476,9335169517714511872120),(1477,1085487370991116421),(1478,1153058410315161801),(1479,9113637413006729183379),(1480,851246857006358560),(1481,633901772974235567993786794144),(1482,9445872513899338244253),(1483,9335151509363181977757),(1484,1139532215585407133),(1485,8855464099249048592480),(1486,9003051565391755419781),(1487,981897982156275784),(1488,1040449725517078711),(1489,1044962120431427623),(1490,2150098845719558045365482201071620),(1491,1153045213558153375),(1492,307042076661112990063823175724),(1493,1153045214430625949),(1494,5132024103121443053809331965591699),(1495,1387144423049437213),(1496,74357461319993474833260710),(1497,9335083938325132976273),(1498,74959304481358209885454456),(1499,8302016732800721682577),(1500,4612235516959917514784),(1501,25569468520),(1502,16711483446),(1503,2039860),(1504,14020592917858610585653),(1505,1076411992350523424),(1506,37783101119884784887570452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2516497,get4 s2516497 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2516497 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa42276c6c70341 0x1ba430a85070be6 0x23dc32387050b02 0xc1c185895f0c92) (w 0x142148c0170612 0xa443b486c10512 0xc24183841d01ba 0x1bfc300815114ba)) (q (w 0xdb41b183690502 0x5c300876d002e 0x11f428a891880a3 0xc1c2fe834b0dc2) (w 0xa0600b8051112a 0x142428a88c30fed 0x1b4438242898b3e 0x246423e84170c0a))) (q (q (w 0xc1418582810512 0xdb41b48309060e 0x14444a801706c6 0xa9c52e42818dd2) (w 0xd8c1b6836902a2 0x22544f88281002e 0xdb41b4836300a2 0xd143824281802e)) (q (w 0xc2c2cf85090a1e 0x13e400b8369060e 0xa2602888950a1e 0x191423e85c905fd) (w 0x1d04360890b12be 0x1c142c1860d0e96 0xc1c30486050dfe 0xa240288895002e)))) (q (q (q (w 0xbfe129836e8523 0xc1c17f827f0dfd 0xda40a88a5d0612 0xa4400b836306da) (w 0xa04395874b0d82 0x14444a82890c1a 0xa0629781ce80a3 0xda402884271525)) (q (w 0xa2600b836d06c6 0x1ad42a2807306a5 0xc1c18286cb0512 0xd8c1b4836d173e) (w 0x17fc1404289802e 0x1442128a928503 0x5c1b6836306d2 0x2d7434340518512))) (q (q (w 0x118c22b82b10586 0x13e248804e8513 0xa461a78b7b1185 0x1bd43218289146d) (w 0x1d0c47f855d0c2e 0x1d2439987411216 0x16602c808a8513 0x21b2158c32f0fbd)) (q (w 0xe8405142c38672 0x126c57942ff815a 0xcbe15b86ac8617 0x10621b4c1e50b35) (w 0x73a1b7c3a50752 0xce4509404d809a 0x8b42cd43a18c0a 0x82e10586c888af))))) (q (q (q (q (w 0xb660a282d90299 0xbd615e817305e9 0x17e44038b651119 0xec61d883b888c7) (w 0x155a1dcc49115e5 0x14fc3f344f98666 0x155e2f98a068a8b 0x1b8c47b83990c89)) (q (w 0x7c061803b1216 0xcbc4d58b1b0d9a 0x94c4d2875305de 0x107200fc2bd0c2e) (w 0xcb400742bd81d6 0x275401145c991ae 0x18144f68bb10e56 0x17e42668b9d0d0a))) (q (q (w 0x1424418880d0e36 0x167c081892b0047 0xe741be85da8bfb 0xe6c20c464b8882) (w 0x125440484bf020a 0xd942378b068dc3 0x1bfe06a810c8dc7 0x1c1609c8105083d)) (q (w 0x27d239ac0290159 0x1db630b88f7121a 0x1e3e07880eb0e55 0x28223cdc9970889) (w 0x1b1c351847f0c3a 0x13b4350447f8db6 0x3e407a873e89db 0x1c5c3f740f59582)))) (q (q (q (w 0x2e042ed40f98d82 0x1b1e0418a3116da 0x1cfe1e683d90bb5 0x1cfa3d8c18d0991) (w 0x1cfe26184c90922 0x1f8e2dc823f0b39 0x158451381f915d1 0xccc222883a8fd3)) (q (w 0x1f8c2e147ef864e 0x1da407c87628fc7 0x11fc0d040f98c8a 0x8fc163819c88ff) (w 0x8fe12f80be833b 0xb0a12fcad10f69 0x15c444642c38c0a 0x2bb41ef871a858f))) (q (q (w 0x20cc28d88408ffb 0x202e21888369007 0x250244cc2d7078e 0x118c40648c38c12) (w 0x118e57688890ade 0x226644c8b6d1015 0x176a46bc4271069 0xb5c47ec3c7145a)) (q (w 0xdf440587fd11ae 0xccc22184168ffb 0x226423a86050c96 0xdf4213883511fa) (w 0x220440a437d85ae 0x2bac3f089c68887 0x12e425d84331066 0x21143258431106e)))))) (q (q (q (q (q (w 0x24741be87fd1132 0x18040778af286fb 0x12e633985ae88eb 0x160c38a890b1451) (w 0x20343ec880a8b5f 0xfb408180230666 0x18ea1f6c91b1086 0x202a325c63f0b62)) (q (w 0x8c1f687fd8ab2 0x205648d88430206 0x40c41b88570105 0x246c21888429133) (w 0x1f542e487d8923b 0x20dc44c8b5508da 0x203454686230bfa 0x40c01187d507da))) (q (q (w 0x10c440a891b1086 0x2db2011c91b1086 0xfb60818b55083e 0xfb42fec91d106d) (w 0x2a343c7862307db 0x15bc08187d516e2 0x1e3c585880a902b 0x246c421810307da)) (q (w 0x676329819c87db 0x205458085e507d9 0x1ff429b856f0bf2 0x1f821f6c91b1086) (w 0x20da3fec5810716 0x20b4081891d054e 0x25060778aba902b 0x25ae1f687fd0205)))) (q (q (q (w 0x1ed24c3c32709ed 0x210c0818ad104ee 0x40c011832d1236 0x20541f688410472) (w 0x149411485029353 0x166c3028333099a 0x15ec06645038b32 0xf1c20f89a90f1e)) (q (w 0x3360818347065a 0x1dcc5b5847d09f5 0x20ec5b688410046 0x40c1f685030716) (w 0x27f22bdc91b1086 0x8c12f85998302 0x2db448d88430206 0xfb4420857b0472))) (q (q (w 0x19cc2d6425f902a 0x15ec11c825f075e 0x210440a8023019a 0x246c421896b07da) (w 0x97e02e8350819b 0x246c42180cd1015 0xfb65a88102819b 0x242c1f68b611055)) (q (w 0x40c20c80dd0c7a 0x246c4218023096e 0x1eec3f743ed88fa 0x20e4011810307da) (w 0xfb648d8843019a 0x8c30689130e81 0xfb648d884307da 0x6dc28085331019))))) (q (q (q (q (w 0x1f8419985810a62 0x1834415810307da 0x246c421859f0046 0xfb455a87e0896f) (w 0x12dc23e859f0206 0x9e40db820e8a63 0x12dc23e853101ba 0x20ac306874b0d82)) (q (w 0x1f8419985810046 0x210c081859f07da 0xa0c40643ed9236 0x1a456b43ed87da) (w 0x14c61538102896f 0x20b22bdc3611669 0x14c4339c5d51722 0x13242e481690ae6))) (q (q (w 0x215c44c83df16da 0x8c3ea891d106e 0x40c19683ed1082 0x19ca3c7c91b1086) (w 0x8c2b9853108da 0x210442b86c702d2 0x210c081883707da 0x150c40640239236)) (q (w 0x1e3c06680230fbe 0x20dc1f6884107be 0x14841614023923a 0x15602a808a819b) (w 0x22e263837d0985 0x176a05dc33f0175 0x212161c491092a 0x21605380ab030e)))) (q (q (q (w 0x62c00580d50dc5 0xfb60788a68814f 0x22e202cc3d700b1 0x14437b43d78846) (w 0x181c19f81cc80a3 0x14c621988a6839b 0x218a2edc3f313b5 0xc8440c46078866)) (q (w 0x1dfc0b787c28ce7 0x1dfe46b88428def 0x70e1f784550385 0x19ec1808303107d) (w 0x7f42c887290d46 0x10e410b85a306f2 0x1abc56588e70732 0x191c32282ed0c1a))) (q (q (w 0x242c36787430eb6 0x189435589650cee 0x2702180c2b70c2e 0x85c2d083990872) (w 0x1b5c17686470c8a 0x239c3a0890b0e96 0x185c56583790c4a 0x1d0c47f82b70d5e)) (q (w 0x1442958352842f 0xd5a181c307060a 0x1fac403459187aa 0x9e22d0c56f111a) (w 0x1caa394c60d15e2 0x7f4314478f87ea 0x27123f5c2bb05da 0x39440f47ef84a6))))))) (q (q (q (q (q (q (w 0x10362f9840c81cb 0x48a23ac49b08e9 0x17e42dd4123830e 0x201e290886c8b77) (w 0x7ca027c3f3009d 0xfd415e41f38306 0xbf64f182fc857b 0x25ba3ebc6530fad)) (q (w 0x194c2ba480b802e 0x20562fa8a028aeb 0x1b8a2b6c54d0ad9 0x181407a400b8016) (w 0x1b8e1e988fc81eb 0x2522396c54f0e59 0xdc40ae48378ca2 0xa2628a828882bb))) (q (q (w 0x2bda03ac16b00e9 0x88404f416b964e 0x219204fc0ad014a 0x14343e2422185da) (w 0x143446947c58f8e 0x144c42a483991ba 0x143c46e483f909a 0xb64104814c9083)) (q (w 0x2104476402b8056 0xb662a6883c8413 0x130241ec317058d 0x1ce2420c4a30ffe) (w 0xf341d6485789a2 0x1e7428987a4875b 0x1efc28d87c890db 0x22660078050911b)))) (q (q (q (w 0xafc4db82011399 0x1d0c47f874b0cee 0x28b418b815c91cf 0x167c27784f9019a) (w 0x149418d84ea819b 0x3ac078871c82bb 0xa6614c827491fb 0x18142668525126d)) (q (w 0x16603d80589227 0x156c48589330b79 0x1de449086cd0a12 0x2ca248ec61705de) (w 0x79c51745358a6a 0xf6c4ce41e7892e 0x228621988a09267 0x130432783e111b6))) (q (q (w 0x22c42388491146a 0x24ca49bc18d0642 0xf1425c4933879e 0x1a1c2af86eb046e) (w 0x18742c48a630d46 0x221c53f86470c92 0x236405084a311aa 0x232c36f8047068e)) (q (w 0x193c46d88a11766 0x26741b9865510d6 0x1304264847d092a 0x11c45a789371266) (w 0x11e19088b1031a 0x2861e784950981 0xfe21e2c3211161 0x2364435883b0472))))) (q (q (q (q (w 0xf6415482cf05a6 0x130c4ce847d0e26 0x3040c584c91012 0x20c023878308e2) (w 0x15f2169c3c50c9e 0x12d448181450172 0xd0c0fb40b9892e 0x18dc2f380b91606)) (q (w 0x11c41bf838107a6 0xd8432780830be6 0x193c2388baa8173 0x2e4370899c83ef) (w 0x193c041847103ee 0x1c4a05cc2d3078a 0xf4c1a141f78316 0xd8425f8b03082e))) (q (q (w 0x24b2169c5e70bba 0xb3c435838182de 0x125c3e381f70552 0x11c430a82d308fa) (w 0xb4e1e280470f06 0x142436f87f500bd 0xb2c435816f0ef2 0x1f1c0fb82a9059e)) (q (w 0x11c3c187f9092e 0x2e446d8b95078a 0x7de2388b2d05a6 0x7dc4ce818b1011) (w 0x7de1e284710106 0x236c1e3874d15a1 0x194446c82390172 0x195443580470f06)))) (q (q (q (w 0x3740ca42cb83ee 0xdb441d890701aa 0x1b34096828b0c7a 0x260c17986df01ca) (w 0x236c3fc88c310aa 0x194446c82390172 0x1e0c32a886b02de 0xfcc4c8811d008e)) (q (w 0xb2c4ce83e7078a 0x1944238818b0982 0x9da0cac04703ee 0x273c260899d0736) (w 0x11c40ca87c702fa 0x12444ce4195878a 0x6561e28195092a 0x1d3407283171625))) (q (q (w 0x5bc4c185090dbe 0xf1425984970f8e 0x236411c80b911b6 0x7dc32a886b0ca2) (w 0xb2e0ca80470f06 0x62c093874d1305 0x8e405c88db02de 0x1954435865111b2)) (q (w 0x654023878303ee 0x49c45040478596 0xb2c02387c702fa 0x11e05c88db032a) (w 0xc1c08e80eb017d 0x2ca205cc5c9066a 0x8341a541958a7e 0x83603486fe83ef)))))) (q (q (q (q (q (w 0x1f7a165c0cf028d 0x2bd2169c34f0706 0x49c2e4436d916a 0x464234844e8737) (w 0x12e621988aa8233 0x157e497842711dd 0x18de18b83d5069d 0x1a8e07880eb0dd1)) (q (w 0xd52370c1690e75 0x2a2c27646e98662 0x14342658afa89db 0x159c0f589b68dd7) (w 0xbd20f5c8ff0e16 0x8c16b42f58472 0x246c4218567908a 0x90612482408e77))) (q (q (w 0x7da124c5f50a69 0x1ac1ab41f78bb2 0xdfc27445358636 0x1f1e193879a8f07) (w 0x1fd619a806f0499 0x292c3438a910ed1 0x2f40d185f08ff3 0x246c2198842817b)) (q (w 0x20ee19982d68be3 0x9f2395c0cf0e55 0x267c0da427d84e2 0x214c18b8b0b022a) (w 0xc9c2d741158a6e 0x2de06a80b6910f 0x159a108c2111481 0x246c42187930886)))) (q (q (q (w 0xf64236875e8887 0x8c32884631112 0x118e2fe891b1086 0x110a2b3c88114ed) (w 0x20b42b3884508c6 0x1e4c0c087b502d2 0x1e4a221c5fd0316 0x266c2de44638ace)) (q (w 0x20cc0148aa30422 0x3bc2848433021a 0x118441a82a504ee 0x1b41258091084e) (w 0x1ed43b983e513be 0x2204231816d02e6 0x1e4c48d88430bfa 0x40c32886c68053))) (q (q (w 0xe6c3ec40918bfa 0x11bc23482c305ae 0x246c42185fd0faa 0x40e04888450052) (w 0xcd4086820d0e55 0x1f6403984c1082a 0x40c2f8883307be 0x24442280290bfa)) (q (w 0x110c48d884311ae 0x246c13e8297105a 0x1f8c27c82d68053 0xe241c189190a12) (w 0x1cfc51882c306fa 0x22c23e8427106a 0x210c04888450cb2 0xa417389711236))))) (q (q (q (q (w 0x1f92014c5fd0946 0x19c37f408b82de 0x24607780f5052e 0x10640db80dd0e51) (w 0x20ac48d8843041e 0x20c207ac58104fa 0x246c42188030ffa 0x11f44ba41038052)) (q (w 0x40c30680f50e82 0x235c48d88430e76 0x42a07ac91b1086 0x1b8c1a285350f1e) (w 0x109c41a86050d0a 0x20344018831099a 0x17f448d88430a12 0x3d439d89c70052))) (q (q (w 0x271a07ac91b1086 0xa407a87e10e36 0x3d639d891b1086 0x3d441d891b0efd) (w 0x211207ac91b1086 0x17c44198023138e 0xa407a871b0fc2 0x2a9a011c91b1086)) (q (w 0x19444c54029874e 0x3241608b3681eb 0x42e1ca84f68207 0x94c15a82eb04cd) (w 0x11b454942118192 0x96434f42c388ce 0x19444ca42598c3e 0x434036829685af)))) (q (q (q (w 0xdf61ce87f685d7 0x22ea1d3c0f10175 0x185c4dc44438abe 0x74611281d088c7) (w 0x87208cc4930231 0x8642c681b90fe6 0xccc12f80508433 0x11844d3421d90be)) (q (w 0x97e08182258582 0x97a27bc0cf00a1 0xa1c01145358c2e 0x3ec07b8050850f) (w 0x17c65dd89b68acf 0x17f62958333004d 0x187e26384410991 0x3dc26f8307069d))) (q (q (w 0xc141a740fb81f6 0xee42e480150032 0x3ee304813701f6 0x3dc50b83b90b91) (w 0x14ac0d240f78c12 0x69630d8686826f 0xafc4db820104d5 0x9ae2e484208403)) (q (w 0x2a82210c295101d 0x108226fc59b03ca 0x193c0414421850a 0x1a161ed84c88c37) (w 0x105c20e81071571 0x17fc43b83330bd6 0x1b1e4ad87b28d3f 0x19f2371c4231031)))))))) (q (q (q (q (q (q (q (w 0x11a400746ff8bd6 0xf7c1b6471b88de 0x11442ad89b486db 0x1b3c3ad86af1596) (w 0x185c1ef89650cee 0xce42804729856e 0x16d4562472b8b26 0xa04114804506aa)) (q (w 0x13342108271141e 0x17cc3278b14808b 0xa0623887b08453 0x157438588ff13d1) (w 0x6dc4858b5a8b6b 0x185c35786b70ea2 0x6964fb81a48e77 0x5aa39fc4510e75))) (q (q (w 0x2764134816b8076 0x94c3608677120e 0x192435d89068ebf 0x105c20e847d01ba) (w 0x1dce3af87688d77 0x1d6c360816b120d 0xadc25580390d5e 0x9d40b582728eff)) (q (w 0xbbc0b8816b84a6 0x10b23c7c6d70d82 0x241c132826901c6 0xc36086770ebe) (w 0x2aba216c25304e2 0x241c4ec80dd036e 0x1ec607880508f27 0xb7a3dac4251031)))) (q (q (q (w 0x171430e85890b0e 0xc323864914fe 0x1c2c366890b04e2 0xa5440d42df8d9e) (w 0x1f664838bbe8fab 0x1b3c4b286950f21 0x63c0c5884905e6 0x27223f0c25302d2)) (q (w 0x5b400287b303ce 0x7c44d5861b1092 0x94c32780c90ce6 0x212417647e5856a) (w 0x1c4c1ed82df0552 0x202426189c908fa 0x186c4a684711756 0x207433983110fca))) (q (q (w 0x1f84327860b102e 0x2c8c2068689104a 0x193c5df82290a12 0x5440f442298842) (w 0x11b400780150032 0x270421e869c82a3 0x1eca16fc3990e5a 0x124c3b488191612)) (q (w 0x11f44e488f70922 0x2eac40484c307b2 0x1184228894d0316 0x195c4c485d70e76) (w 0x94c15b88250a52 0x24bc21085ff0c16 0x10f614a87d50452 0x2efa344c7b11581))))) (q (q (q (q (w 0x62c015443d887a 0x148c59184e70262 0x114440e85f5099a 0x2b2c3158a6b0ab6) (w 0xa3401182b70c2e 0x2c7c058402b925e 0x242c48389d904ca 0x1d6c3a886c10cee)) (q (w 0xadc5e280c10056 0x185c146802304a6 0x1084138800309de 0x1f54114892f087a) (w 0xa4c40882950526 0x1bc3bb402b852a 0x1084138852f0d3e 0x2c601584a3052a))) (q (q (w 0x8a634480eb1581 0x1072149c4230055 0xccc58e85eb020e 0x108413885ff10ee) (w 0x10f6217802a820f 0x29b2344c42f113d 0x3c13d469d81de 0x1560bf805484f7)) (q (w 0x20620bfc6ef1489 0x1eca389c2950526 0x157440e472d852a 0x19742318b230eef) (w 0xac251822908fa 0x189414a82e7001a 0x118e3898923056e 0x5a414a80b70f21)))) (q (q (q (w 0x1dc4015892302ea 0x1c4c14a80ef08c6 0x8c491802b02ee 0xa543968825051a) (w 0x1cb614a882488c7 0x185c59187771241 0x8c39682b70cba 0xa5417384a3051a)) (q (w 0x118c491802b0c4a 0xac4b9802288c7 0x118e146892308c6 0x108413886ff10ed) (w 0x5142f6873e8dff 0xd8c0b080cf13d6 0x1ec56080550152 0x3bc4e480b707ba))) (q (q (w 0x1dc43c8872b08ea 0x17fc25581b70f66 0x14a438982e7001a 0x5c40b48af904a6) (w 0xbb411882ef02ee 0xa3401182b70056 0x108414a892308c6 0xdcc10d82de82c3)) (q (w 0x272447b8645087e 0x1cac23a890b12ca 0x20843d986cd0d9e 0xe42558161036e) (w 0x8c12982b70c2e 0x9c400184ef051a 0x248c0158421052a 0x118c294859f0e26)))))) (q (q (q (q (q (w 0x133422d873a82c3 0x8c12982b7103a 0x108414a85ff051a 0x118c29489230056) (w 0x106440c416182c2 0x1334291804d0852 0x9c42ff881d102e 0xea40158421052a)) (q (w 0x2b94344421b874a 0x227a10dc02b0436 0x103426f42df887a 0x148c26685f5051a) (w 0x2a8428283688853 0x2b8c1c1828d0bea 0xa5422181e90aee 0x148c266821b02c2))) (q (q (w 0xda601582df15ca 0x1dca214c5770851 0x11f42bd8649029e 0x139c35181a71582) (w 0x197416385b1063a 0x3425182950852 0x248c210816105ce 0x2b942c084cd0bea)) (q (w 0x8c59184070056 0x23a2163c523051a 0xda414682c704f6 0x86c16f84cd0a46) (w 0x23a210dc161052a 0x20f432e41e983d2 0x1141d281e90b76 0x1334572888f1646)))) (q (q (q (w 0xa5421082710bea 0x248c173802b0946 0x105a022c52f02c2 0x1a7c2f5836706fa) (w 0x22bc43b8333020e 0x114469840d0526 0x9c42ff821b0a5e 0xac25182950842)) (q (w 0xa5440e404582c2 0x7bc5d6826083d3 0x17fc20685db0b36 0x17d4022836506d6) (w 0x223c0158ae5099a 0xa3414a842104e2 0x7be0f487130a46 0x16c4273803315c5))) (q (q (w 0x223c59181ef0cba 0x13342918ae50e26 0x1141b281e90bea 0x128c14a842104e2) (w 0x11649182e70056 0x205a0f4c4731205 0x25b401541ef8622 0x5860b0892e8437)) (q (w 0xac251869f0ce5 0xa542108271081a 0x9860b0821b0a5e 0x4043c683370499) (w 0x11ac1ae424d80de 0x2adc4e4802d082e 0xccc08380b10bd6 0x61c126867310ee))))) (q (q (q (q (w 0x103402284cf001a 0x584130806f0796 0xa5421082710bfe 0x86c297892305ce) (w 0x1bfc07786c6801b 0xa5401586730f22 0x340b0821b1246 0x1594183400d977e)) (q (w 0x2d14013402b8e36 0x166c11680a8808b 0x1bbc1a940b1967a 0x29644144107866e) (w 0x226210dc81102c3 0x1a12126c019002a 0x141264261831a 0x160c68261146a))) (q (q (w 0x13612e804d0831 0x97623584730499 0x1da130c2ab1355 0x13bc0db81bf0426) (w 0x185c5b7890680ef 0xa361e9824c84f7 0x18a2149c2b71789 0x29aa163c2bf0e9e)) (q (w 0x8a16fcaad121a 0x88c4cd428b8516 0x7942bf8ae68623 0x1f7c103899b0446) (w 0x242c54041e587be 0x184a103ca710ea2 0x1ba2111c5f30c9e 0x23ea18ec24d0546)))) (q (q (q (w 0x6a611b85610352 0x1ccc26e891508fd 0x1aac35887151216 0xd7628584cb0b06) (w 0x1a8436087691515 0x1aea1b4c01302d6 0x20921bec60107e6 0xf841ef877105ea)) (q (w 0xf2e3008a14874b 0x130c1e984911391 0x1f62206c1390992 0x1ecc52b87690d82) (w 0x160c07980ef101e 0x193432788251036 0x374006881f1052 0x10a6218881a8843))) (q (q (w 0x142c533443d8922 0x11fe4868a7088c7 0x1362255c2e71245 0x209a0d5c3150356) (w 0x109c40c442b8856 0x12ac26fc82709b3 0x13e428487e28a0b 0x20a41c483831232)) (q (w 0x13245c9847d1392 0x19641ef84c70c3e 0x64425588270a0a 0x13e40c88a3089f3) (w 0x209c21485050cb2 0xcb434e44f98956 0x14a6295893c8a47 0x132297c32d1449))))))) (q (q (q (q (q (q (w 0xea430283330a12 0x28f4072838b0a06 0x13627c84ab104e 0x159c13583f50d95) (w 0x1340e680270fa2 0xea41cf836106d6 0x18141c584cd0a06 0x142451e80e50666)) (q (w 0x136255882709f2 0x73640f800d104d 0x1d04360890b16c1 0x17c306426b8e96) (w 0x86c0b987528ac3 0x1f44228802b0f22 0x29da2b2c6251022 0x189440887910436))) (q (q (w 0x1fac04487f88acf 0x1a3447f86c502b6 0x1d841b981c30dae 0x23dc4e4810f0ed2) (w 0x11f421e87b3148e 0x33c26089fd089a 0x208440985670316 0x107c408882704e2)) (q (w 0x1eca044c61701d6 0x2240b4816f13fa 0x3ac20f88110aca 0x26bc06882968113) (w 0x3d2068c0eb031e 0x22441485590622 0x1b2c068877107be 0x9c427c8b0b025a)))) (q (q (q (w 0x18dc08889c88113 0x1b2c075841f0112 0x206c40c812d1616 0x14240728431084e) (w 0x8bc41385610c1a 0x5b42b34089904e 0x207a068c8110f22 0x209432d8583001a)) (q (w 0x27242368b8082b7 0xf6416b41c39462 0x1b2c4d7857c84e3 0xf7403d805515be) (w 0x5dc3c88771016e 0x2044006816902ea 0x116c3a980ef0956 0x20444b982b70f66))) (q (q (w 0x1565df88290956 0x24ac16bc2fd101d 0x20a421ec2850623 0x3440f85598c16) (w 0x15441284ab1022 0x35e06b802280ab 0x272202ac0550dc5 0x2efa2b0c4750a46)) (q (w 0x1ecc255881112e6 0x20a402a89bd0ac2 0x1d4a2b2c6e300ab 0x29d42d64567856e) (w 0xc1c20c457f8b12 0x5400780190f7a 0x9be13780228b63 0x8a2fbc5f70045))))) (q (q (q (q (w 0x6c401145fb8bf6 0xa5e13182968363 0x68a0dac2630369 0x233401141a384c6) (w 0x34e06980228bff 0x36a309ca470045 0x98c34140db84c6 0x18a613188a48c3f)) (q (w 0x8a14ec2630539 0x98c226402385a2 0xb6613182d885a3 0x2f208ac2630229) (w 0x98c04840bd84c6 0x98e13182ea8123 0x4a2175c3dd0159 0xa3c40c412984a6))) (q (q (w 0x576266815c87bb 0x275c26685250c52 0x132c2c181a0889b 0x135c5ae81a48c53) (w 0x23fc30b855d0c86 0x1ccc3a0890b0e86 0xe6449241a58e92 0xe6630b864511ee)) (q (w 0x99a31bc0d51395 0x102448b465d8182 0x1f0216fc2df0b06 0xf1c14646838642) (w 0x9be154826e851b 0x2dfc34383130b69 0x135e2ae88ff09ae 0x3b451a8b750991)))) (q (q (q (w 0x36410e46858272 0x28442e5421d8666 0x1eec22245cb94f6 0x107c08880148d13) (w 0x185c54a468d866a 0x5041dc800e8d3b 0x1d1c18d802510a6 0x119c23685c88d3f)) (q (w 0x1ac60be888a8d47 0x157a0cac5f70329 0xd4126455f8642 0x24201ac1391456) (w 0x2972048c00d092e 0x17de3ee85c912ce 0x1b1e5188b890991 0xc5c2b8853709c9))) (q (q (w 0x35406783628ae3 0x241c14c82c486c7 0xa6636b86c105de 0xb1629b8b8b06ad) (w 0x3e4371c71900e1 0x3e64ec85830d7a 0x1ba6478894b13b1 0xadc3bf867104cd)) (q (w 0x1af2377c45b04a6 0xf7443246bd8dc6 0x1bfe2928b408dc7 0xd4a389c6cf11e1) (w 0x17fa38cc3350086 0x10aa2cbc6330b2e 0x10ae40c881b0aca 0x257a0fbc5d303ed)))))) (q (q (q (q (q (w 0x3844f345ff9276 0x27143b481bb0d82 0x38615b825311ee 0x2efc319c2fd1779) (w 0x204421a88270e37 0x1cb6556876312fa 0x1cb42558435104d 0x10d6556876312fa)) (q (w 0x209c396c2a70851 0x209a39dc8190956 0x64a39fc5e9050a 0x26f440d403f807e) (w 0x154e15585528327 0x8dc2d4820305d9 0x14ec2dd85608e8f 0x6f44e188170f66))) (q (q (w 0x1c9c0998bbe8ac3 0xba42d284ad0db2 0x193c2f2881b0ac2 0x20842ad85d50c7e) (w 0x17e42af8819099e 0x158615487471052 0xcb418b84371391 0x2efc1b38357130a)) (q (w 0xecc40b853b00de 0x204c41083bb077e 0x63c26443bb875e 0xba41dd881b0c9e) (w 0x169c2d483af1092 0x157c40c88290ac2 0x145d7879085d3 0x2cda1ddc64f177e)))) (q (q (q (w 0xeec40d8bbf0f1e 0x167c17482ed1092 0x19dc2af88191052 0x203c2e681b90dae) (w 0x1d9c39987030e7e 0x160c4af87690eca 0x1cec40885e9104e 0xba621a855f1052)) (q (w 0x1fd41be858506cd 0x2ebc3b880dd0f22 0x1b0433b8b87120e 0x203c4af87690dae) (w 0x88c40d8285177e 0x1804174850914a6 0x1cec40885e9104e 0x10d42af88291032))) (q (q (w 0x13bc3e8859f0b06 0xdf6326881485d3 0x20645df80e1101d 0x185c40d8249050a) (w 0x204c1be88290aca 0x3861748825099e 0x203c13e811501f5 0xf7c585897d0112)) (q (w 0x23dc2848add0ec6 0x109c40c87d11232 0x3ee4138429104e 0x18540e181691259) (w 0x2bfc4bc80830552 0x15bc218881b0ca2 0x157c41488190bf2 0x13bc070882701f6))))) (q (q (q (q (w 0x206a070c2e9104a 0x209a02ac24900aa 0x12ac27c80fb845e 0x209407083bb9022) (w 0xa9c41440e185d2 0x7e44e642e98c2e 0x10d613b87b283f3 0x38440f800d01f5)) (q (w 0x137e00684de81f7 0x217c51680450d95 0x209c218881b025a 0x15861998525001a) (w 0x1b2c0e7831701ed 0xa34022817f069e 0x13343e88a2d019a 0x33619986050a4a))) (q (q (w 0x18140088a17039d 0x943c183e881ef 0xd4c2c2839f1716 0x5fa0e7c31b004e) (w 0x73c36581070756 0x181429284cd01ee 0x3de06683330716 0x207c07d856109bd)) (q (w 0x158411740e181c2 0x209a07dc00d104e 0x13c1a141078866 0x28fa027c6010796) (w 0x1cbc25887710306 0x1ecc02789c90b5e 0x11f41c78395091a 0x207c2c18511068e)))) (q (q (q (w 0xbda0e7c4ab1022 0x60c21b84c10142 0x101c23e87b3091e 0x2edc25f41839036) (w 0x20a41b9864f0c36 0x60c24385630d0e 0x1dc40fe867b0dfa 0x208425885ad0b4e)) (q (w 0x204440d847d1026 0xaa450041838956 0x1854327863b0986 0x160c54086451052) (w 0x1cdc36b84ab1022 0x2d3217bc72f1216 0x12c40c18771075e 0x17d440881cf05ee))) (q (q (w 0x10bc40d81070956 0x160c28880e108fa 0xbba0c1c0fb103e 0x5a40c6864f0436) (w 0x12ac40884c1097e 0xf3c02789c8839f 0x12c43b881cf07b6 0x10cc41384ab1022)) (q (w 0x1da43b286d70e66 0x160c28883471516 0x10bc40d41cf903e 0x73e23e81cf0687) (w 0x1cbc2d783270c4d 0x12ac4088235037a 0x1c20dec5830a22 0x1a6a1a7c57f1252))))))))) (q (q (q (q (q (q (q (q (w 0x11f424187b3037a 0x160c1a741bd903e 0x1ccc3a0890b0e2a 0x2d343b8434f8e92) (w 0x206c23e83af0782 0x3ec0e78183037a 0x8d42d643ab81c2 0x12ac2fa881105ee)) (q (w 0x206c1d58433104e 0x160c0e78183037a 0x207c070847d0a22 0xdf402a418381f6) (w 0x60c412810700ab 0xf7c0c584c08307 0x1e4422d881b08fa 0x1b4441241bd88c2))) (q (q (w 0x60c40b80e1037a 0xd7a0dec0fb103e 0x2b420e7c487091a 0x2acc2de87710462) (w 0x206c4e383df0b02 0x13e4408847d0906 0x1bf4218848e85ef 0x15a433d835906b6)) (q (w 0x204453784071042 0x1d0c47f882509f2 0x13e410d82f71662 0x156c36888250a6e) (w 0x6f431586f50406 0x38426786250c2e 0x1d0c47f8183102e 0x207c30687411216)))) (q (q (q (w 0x2bfc21441bd81f6 0x105a101c1bd1052 0x18fc2ee85e7110e 0xcac03842f7904a) (w 0x19ec32285af0db6 0x169c5a18b770722 0x208454582f70ab6 0x242c38a840708fa)) (q (w 0x18343a487330e82 0xbde41285830552 0x19ec2e286db0341 0x1c2195ca8b0c8a) (w 0xcac038ca75042a 0x289c2d381fb0722 0x242c38a84071042 0x18343a487330e82))) (q (q (w 0x195421441fb8b06 0x20440fd855b0baa 0xaa4101882505ee 0x3ec40f818301c2) (w 0x7ee0de88290bf2 0x80e3a0890b1515 0xcaa0c2c18513f9 0x242c38a84071042)) (q (w 0xbde2c1860d0e82 0xe442d382030ad9 0x1d2439982f706b2 0x1eca101c5830c1a) (w 0x27f43708185830a 0x24c41d784311036 0x1ccc2c187b303fa 0x10a20fec60d0e92))))) (q (q (q (q (w 0x169c5bb83af030a 0x18343a4873303fa 0x10ec32241858b06 0xe4451383770e1e) (w 0x614101834f00e2 0x242c38a88130b06 0x18343a487330e82 0x616328892680e3)) (q (w 0x7ec03888250852 0x207c070847d099e 0x20a40c1881701f6 0x2ea45a14071837a) (w 0x1b5c3a3832b069e 0x1d0448587150e96 0x7ee2c187490e66 0x7ec40882e90c89))) (q (q (w 0x206c0c288250b06 0x1c42418487091a 0x1d0448581bd1052 0x133c40988210c1a) (w 0x207c20380e108fa 0x1c60c1881701f6 0x1e420dec18b0435 0x6f43a984610316)) (q (w 0xf7c41484c102d2 0x11f4241881b030a 0x204407d80e501c2 0x60c40b8071009a) (w 0x10a41ef8598830b 0x1c407281850f66 0x1c60c1881701f6 0x61630084210835)))) (q (q (q (w 0x24ac25586331021 0x11f42f581bd830a 0x209407d881f01c2 0x60c40b8b8d00aa) (w 0x7ee03888270c02 0x207c070847d0379 0x2e3402a882501f6 0x209c3008183102e)) (q (w 0x120c40d40fb80e2 0x10c18b87b3063a 0x10e23e871914ca 0x1f4148802504d9) (w 0x6f618d853b0bea 0x13ac2e4802516f1 0xc2418d8663037a 0x3ec1fa83f30086))) (q (q (w 0x17d402a853b03f6 0x60c40b8071104e 0x96070847d0fa2 0xc44412404389b2) (w 0x5f42618657050a 0x3440f855f08fa 0x159440d84ab1022 0x1ecc3398043104e)) (q (w 0x38401288190916 0x1cc4545856280ab 0xe944128a5302b6 0x130c2608657075e) (w 0x1b5c4858b3b0302 0x1184315875b0ea2 0x1ecc02a87910436 0x122c24284890c2e)))))) (q (q (q (q (q (w 0x159440f88111036 0x10c413800d0956 0x9440c86730abe 0x9640980e108fa) (w 0x9dc1fa80290255 0x180423a862f01de 0x3440b84251032 0x20a43f28bbe8087)) (q (w 0x1e44142880f01a2 0x10c3d984ab1022 0x15612487b48087 0x205c02a80431049) (w 0x341b5804e8087 0x20a410d8752809f 0x12543d9815102da 0x15441287b5092e))) (q (q (w 0x1e4401284510882 0x26b202ac4ab1022 0x3460648071856a 0x3861428bbf101e) (w 0x1e4407dc4ab1022 0x205c02a804302d2 0x2092021c817020e 0x34124881f0e36)) (q (w 0x20a440b8433104e 0x2064021802508e2 0x241a021c817084a 0x41a02ac9d90076) (w 0x205c02188110956 0xa1434d40438326 0x34c1f686ca820f 0x3bc0bc820d01ae)))) (q (q (q (w 0x1bbc5cc882881a7 0x2064012852301a6 0x10c083880f0846 0x1a403e829681a7) (w 0x3ac30082d08257 0x10c09586cb057a 0xaf40758b8e8257 0x17a4413415187ea)) (q (w 0x1a4162807d104a 0x10c07b881f0636 0xe7450c829680fb 0x54207bc05d0676) (w 0x3dc09586cb0276 0x2b7a095c043004a 0x1f4021812b01ee 0x11ac239825d0b92))) (q (q (w 0x209c2b28545177e 0x34c3d984830862 0x1f4408384231032 0x1f61738043004a) (w 0x1e440ba80e10d35 0x12ac34d407d80fa 0x1f603e80d39022 0x3440f843d0abd)) (q (w 0x109c41384ab1022 0x3140dd89e681c3 0x1abc59b86b70eb6 0x24ac15b82530e52) (w 0x195c5c68603101e 0x207c40880e1104a 0x209c00684ab0a76 0x133c409855f084e))))) (q (q (q (q (w 0x206c021802508a2 0x180411140e180fa 0x11a44e440f78a76 0x1f440d802508de) (w 0x2e340988810820f 0x2064255860101ee 0x1f440d804301c2 0x1abc3a2808881ef)) (q (w 0x2064066802508a2 0x10c03e881b01c2 0x20a407b880f0257 0x49401741318436) (w 0x17642f58309072e 0x230c079839304fa 0x1f4425784bd0262 0x209c3c8812d004a))) (q (q (w 0x206c070881901ee 0xbe414804300fa 0x2b9c34f82050369 0x183428480e509d2) (w 0x11e43a183890706 0x3cc13e83b9072e 0x3dc4138791004a 0x206c3828829019a)) (q (w 0x10c070881900fa 0x20a407b812a819b 0x182406640e58436 0x206401780e5101e) (w 0xc6c06c402f81c2 0xf1c20f80eb0d96 0x119c35189c9019b 0x4b401287d108da)))) (q (q (q (w 0x38440c807d1036 0xe5c3a140d98086 0xbc02682870c1a 0x20643c880f7104e) (w 0x364414804301c2 0x41c2e480cc805f 0x4b4017846f08d2 0x1f440d80e11032)) (q (w 0x963e880250086 0x13e414b826f0549 0x18343a185b5104a 0x18441868a83104e) (w 0x1424365806906a2 0x3ac079866f15be 0xcec09c834b05a6 0x17241e3841f092a))) (q (q (w 0x11bc23488291392 0x20743e8845108e2 0x2042017c18b004a 0xf2c17c88270116) (w 0x10340168349029a 0x13041ef88250a16 0x2074516881f0922 0xf2c5054043804a)) (q (w 0x142c344404d945a 0x61203ec025103a 0x209c495891105fa 0x10c026832700fa) (w 0x130440f83df104a 0x124451683f3153a 0x203c034800b1392 0x3ac07987b30d96))))))) (q (q (q (q (q (q (w 0x2c3c1a3802501de 0x2b7c0c5802f081a 0x209416b88288087 0x195c32782851222) (w 0x13640f860b177e 0x194441481eb0d39 0x242c2228a7f104a 0x18343a187410e2a)) (q (w 0xdcc026882700be 0x11f424887b31392 0xc9c1a684c113fa 0x132c2068b0f1026) (w 0x13640f8025103a 0x20a44af85551049 0x17c3a089191216 0x180440788270112))) (q (q (w 0x106420e8a1708fa 0xfd442f881f009a 0x10c106810d0d96 0xbc0c5802515be) (w 0x194447b88288087 0xaa434b8256809b 0x176432a863f1022 0x151c0d2867d1052)) (q (w 0x19dc485804d104a 0xe14306874b0e82 0x11f41b98351104e 0x35c15185090c22) (w 0x1064225868d0182 0x1741f68111156e 0x2401b833501e2 0x62c017840d0086)))) (q (q (q (w 0x9440e88131042 0xde4138429005f 0x9415e82e5156d 0x6ec1b482668087) (w 0x203c12980f906ba 0xb5401c82850426 0x204c3e888210552 0x160c0d4850b0aca)) (q (w 0x12ac408800d103e 0x18ea026c025103a 0x3c4021844b0c22 0x53456f80d5066a) (w 0x101c0128b73009a 0x20942f98601068e 0x206c01b85650a8a 0x1aec388404d805e))) (q (q (w 0x1c5c2228327083a 0x61423e8a090ec6 0x18fc2ea85e70c2a 0x18943008025103a) (w 0x3440f85830be6 0x1804308804280bb 0x212438a83c280fb 0xc9c3fa84450ee2)) (q (w 0x142c017881b0fa2 0x2262c18025103a 0x834044807d0681 0xaa401c87b301de) (w 0x3440f804d00ba 0x151441284ab1022 0xbc40d80370aca 0xde01b860b1256))))) (q (q (q (q (w 0x15144128849033d 0x1a6c0068565103e 0x6240c389611022 0x206c0978037009b) (w 0x15142b24037805e 0x1f6218882700bb 0xbc40d812f0099 0x19451d86ca809b)) (q (w 0x67c11888490b0a 0x11ac239832d057a 0x1594300881f04ba 0xbc40d8025001a) (w 0x1a6c412804d006e 0x1a6a026c02f1036 0x1ecc291825d0aca 0xdc017881b009a))) (q (q (w 0x1f4017881b01a6 0x732017c02f1036 0x9440e8a3d0a16 0xefc1d84037904a) (w 0x196017822e809b 0x207c30082230ab1 0x942cf800d0a92 0x209c2558811005e)) (q (w 0xbc40b834300ca 0x1f601789bc80cb 0x2722044c0830385 0x209432b8a311466) (w 0x206c017804f00ca 0x10cc413818b00fa 0xbc40b807d1036 0x195c29f81e4805f)))) (q (q (q (w 0x2da4384404f801a 0x1bc424406588c6 0x1024186835113f6 0x1e6c0328037064e) (w 0xf1c02788250aba 0x19cc012881d1392 0x2044006881f0abe 0x205c21388270956)) (q (w 0x13e0178819084a 0x19449f83ff08fd 0x11f432b815b104a 0x11bc1e981270992) (w 0x157c3398025103a 0x209c006881f0956 0x62c2128817084e 0x27ea03ec02f1032))) (q (q (w 0xc4c15d82ad1586 0x19416f83290812 0xdc2ae89970f36 0x20744098821104a) (w 0x12ac408855f004a 0x109c413800d103e 0x13c21b802f1032 0x195c354406580fa)) (q (w 0x1f4027846900ca 0x109c4138425102e 0x20644f2802f1032 0x1ca4094402f805e) (w 0x109440b853f177e 0x109c413865702c2 0x157c19084070856 0x209c5de802f0f22)))))) (q (q (q (q (q (w 0x1414408404f884e 0xd42027c407009e 0x7bc03783e10f8e 0xbd42318771061a) (w 0x1d6c3ab86d70e1a 0x2044215821b0c5a 0x209c00684ab103e 0x13c412855d09b2)) (q (w 0x101c190855f08c2 0xbc3c88025103a 0x20741038828809f 0x196006881f004a) (w 0x4a43d989650e25 0x186c5df8acf056a 0x204401787910c9e 0x1f602788190956))) (q (q (w 0x1f4414846100c9 0x20945de802f0f22 0xd745d78bbe80cb 0xd1c40d880f1026) (w 0x3440f84ab1022 0x20740178791009e 0x1944128821004a 0x3245df4065850a)) (q (w 0x336017879100fb 0x86c230855d0b95 0x10bc40d82231052 0x205c0f78549019a) (w 0x2074412803700ca 0x18040178791004a 0x3440f804f1032 0x89434a40658956)))) (q (q (q (w 0x1bc420285cf0b8e 0x86c5df80cd8eb2 0x204401787911052 0x9440e81ef0956) (w 0x2240b480fa81a7 0x2064017879101a6 0x34e0328657009e 0xa145df8071101d)) (q (w 0x12ac408802f0f22 0x19432b808902d2 0x1184414804f1032 0x1f4017879101a6) (w 0x205c1a1802f0f22 0x1ca45d78bbc80e3 0x206c41481950cae 0x1c402e853f0a8a))) (q (q (w 0x1e44255881100ca 0x1760278819005e 0x107c2db89931391 0x41402788190106) (w 0x1d0415485fb1216 0x1e4430687791632 0x5a402e8827005e 0xccc2fe804280cb)) (q (w 0x94284805f0c0a 0x174413804f1032 0x204403280888087 0x20641ef804309f2) (w 0x86c50f405f809e 0x1d0c47f805f1052 0xbc3c880430c1a 0x13e41ef805d104e))))) (q (q (q (q (w 0x17e02e8827045e 0x10a2032c05d0d35 0x17e02e882700be 0xa9407e83df0085) (w 0x1944414816108c2 0x209c0178791004a 0x10e1dd805f00ba 0x10e02180651035)) (q (w 0x11142c1839509d9 0x132c2f487e91486 0x13c012881d1042 0x1b5c0218037104a) (w 0x1c543a1870b0e96 0x1d2439987411216 0xe1a02fc05d104e 0x8c4424818f00de))) (q (q (w 0x9dc10e87b31552 0x945168333051a 0xdc412802f0f22 0x2064032881b0086) (w 0x1be02e8827009e 0x17c193816d0869 0x1c54037881f088a 0x9440e860d0e82)) (q (w 0x13c40c802f0f22 0x206c0218037104a 0x174413834700ca 0x17e02e8827045e) (w 0x20a4027872d1031 0x207401b860d0512 0x20444108813004a 0x209402e882700be)))) (q (q (q (w 0x9601787910086 0xf72017c46d12d1 0x9201bc2a70642 0x68c2ed4043851e) (w 0x124435a404f9322 0x17e1cf8a0c80bb 0x1b52032c3210165 0x22a2032c065068e)) (q (w 0x2252037c0f1128a 0x28c012806300ae 0x3bc01040718462 0xdac1b283e68043) (w 0x1c54485837480fb 0x186416e40898b06 0x34e190877c8147 0x1fb431a85970585))) (q (q (w 0x26c421988b881af 0x33606480cc81b3 0x142407a83a9098d 0x22e401b88650ef2) (w 0xf3415486511362 0x194440440e18586 0x3de2b886d481cb 0x179431080e51526)) (q (w 0x19442fc80e115a6 0x3da070c9b11172 0x17944d888b90bf2 0x1df2072c65115a6) (w 0x2d4c12087c102de 0x188c0728a93106e 0x19443f68ad30c42 0x3842b7803710ca)))))))) (q (q (q (q (q (q (w 0x1f045d386d481cb 0x11c4161879f02da 0xdc43280e101ca 0x3864d888b90ca2) (w 0x160406489551355 0x1b3407a80d71216 0x1e7c3bc82ef0a12 0xdc43281430976)) (q (w 0x5a415489b11172 0x263436a40d781c2 0x19142c087790a12 0xaa417786cd1216) (w 0xdc43280e102d2 0x194406b8ad30c2a 0x9206bc9b11172 0x2bfc51c82c31016))) (q (q (w 0x226a06bc65101ae 0x1e7c3d380d981b2 0x219411888b91552 0xf12070c9b1006e) (w 0x1464286889b0562 0x35c45780e10a12 0xf341b089b11172 0x17042c983c481c3)) (q (w 0x1a62072c5090a1a 0x22e432880e109aa 0x150c01240f59362 0x156c09a889b01ef) (w 0x39430687430e16 0xf1432883cd01c2 0x22bc4d888b901ea 0x25ec01240fb81ae)))) (q (q (q (w 0x194407080fb0daa 0x2a3a07dc9b11172 0x1bac30e81a10626 0x16042ad8645026a) (w 0x132c07d85c10b86 0x1c5448580f5078a 0x18343a187410e16 0x21ec45980e101ca)) (q (w 0x22bc4d888b90ca2 0x3861e6838f01ae 0x1e9c3cf82b505dd 0x143430640e582d2) (w 0xa2c40c40f5878a 0xb0a072c6cf01ca 0x253c51587df0746 0xf7c29580e515d6))) (q (q (w 0x22bc3a180f50ca2 0x1832072c0b301ae 0x1d0c072889b0a32 0x35e05980d7115e) (w 0x19445d380e10f81 0x1a5401140e181b2 0x19242c085c1151a 0x142440c890b131e)) (q (w 0x1fb417787790d9a 0x1e7c06b89650166 0x12fc23e81690f4e 0x3642aa83df0ca2) (w 0xad42fd863a8047 0x128431080230552 0xb0c2aa84bf0302 0x1e9c3cf83df0ca2))))) (q (q (q (q (w 0x2272011c0e101b2 0x14dc19240b38866 0x2ca06bc52f06aa 0xdfc1a840d9866a) (w 0x17ac19e40e1870a 0x141c116809c81cb 0x9204ec053067a 0x4dc02840f58362)) (q (w 0x2b1c3ce40fb8606 0x3ac078889481fb 0x16e02d802481e3 0x41623783d90805) (w 0x3600680eb0af9 0x3ee203885f01f5 0x41e45e85191139 0x2e6c45f89131139))) (q (q (w 0x496462850f0a36 0x12dc4e88963038d 0x14ac3f885eb088e 0x127424d81c68257) (w 0x144428d88da8263 0x4de3b586f6826b 0x2da017c651005d 0xd940f440b7830e)) (q (w 0x4ee2fc89348273 0xa320a1c0170609 0x1274592415187be 0x4c624b813082b7) (w 0xb620b0c0170fad 0x5ec02c41838aa2 0xae4d0802a80b3 0x1682030c0610c6d)))) (q (q (q (w 0x5c11441858bf2 0xd657580348313 0x1c920c7c5f90899 0xdc42d841938a9a) (w 0x67e06581aa832b 0x2b520d0c16d1631 0x142c31441a382de 0x33616080cc834b)) (q (w 0x920d4c2950049 0x90c01241ab8a82 0x6d612280248363 0x920dec5390049) (w 0x14f401241c38a4e 0x7962968024839b 0x920f4c5330049 0x76c01241eb8496))) (q (q (w 0x7be11e802483b7 0x920fdc23b0049 0x74c01241dd83ba 0x1b6036802483a7) (w 0x92039c0730049 0x18c012406780ce 0x15e02b802480c7 0x920fec2830049)) (q (w 0x70401241d783ae 0x7160e280248383 0x920e4c1c90049 0x6cc01241af835e) (w 0x1ae03580248367 0x920eac1d50049 0xa2c01241d983b2 0x960ef80248407)))))) (q (q (q (q (w 0x3dc0efc07306a5 0xc1c3728051040b 0x50e00b84330286 0x50e0a181a91129) (w 0x1e40f5818d1491 0x6d40d78024840f 0x8761ef8a9e8437 0x596090849302c9)) (q (w 0x7d2111c1eb05d5 0xc7a0dac1b503de 0x3ac03c80610272 0x4e60c3802101e2) (w 0x39c34780010359 0xaac15986690cca 0x6ec133826914a2 0x94c139816b04ea))) (q (q (w 0x9a2000c6770d82 0x9435081a70026 0x8dc15581b70376 0xbbc56489d90462) (w 0x1b5c36086771386 0x734527825302e2 0x39e44988e300e6 0x65a114c2b7166d)) (q (w 0xd520cbc1b30636 0x172116c07301ee 0x104054405d892a 0x27bc48c4041815a) (w 0x2a642888c9120e 0x11f42e289870831 0x241c27d864501ba 0x242c38a874b0d82)))) (q (q (q (w 0x8be2c1860d0e82 0x2af211dc4330f39 0x27cc260423d8566 0x140c1cf80268483) (w 0xe2c0e480fb0666 0x2e6c0928073117e 0x4962cf85090a1e 0xe7c0bf80270285)) (q (w 0xe2c29284cd0a06 0x2142013c3330c0a 0x5fe06e80f3120e 0x7a4586424396ce) (w 0x19f423d836f0bd6 0x53c46281250486 0x52a122c3330c0a 0x219c5ab87a105aa))) (q (q (w 0x13f40e285d70aea 0x232432485810a52 0x1b343b486470c2e 0x1b0423e8b110892) (w 0xb40bf84170c7a 0xd4c23d83f30062 0x17f403483c91716 0xccc30287f1029e)) (w 0x18c2450a56 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,71946615462322433109394942798846083102),(1,1491011),(2,77380107905922524633079953),(3,6287759922768080307516895232311300),(5,68009641239055924328562821),(6,136903627702419),(7,119860593524869),(9,1787965339506745350),(10,119860593524871),(11,163),(12,119860593524883),(13,981897982155915292),(15,37782842865465004040388637),(16,1139547055838126200),(17,9335137992516649533505),(18,1044931881714614408),(19,8855477612803018793106),(20,126457260597391),(21,8302030241950000717958),(23,1139543211977056444),(24,4685791280568314712744196571570207),(25,112163609419941),(26,77380587521269540593410208),(27,16980385985),(28,436884902009806879),(30,1035942826683719814),(31,32039153918684608174850087),(32,7674638256168252833927),(33,193),(34,8560302679977648242821),(35,1139537164662710374),(36,113260906135695),(38,2515298597341651348065471051612188),(39,5132058769976014962597928430387253),(40,131951194325124),(42,170427993726983),(43,9731907719),(44,7564070381167729320071),(45,1122439),(46,9150598493086072537208),(47,9076843046387410673871),(48,882795697455374469),(49,9731907717),(50,16980295753),(51,1122437),(53,13490004101),(54,1187977),(55,9150584977883774517320),(56,614066621905435571060833452081),(57,1646729),(58,386578382959305066761281567924922548912145),(59,40878629223165041525598741597971079174),(62,1080984321119551632),(65,1153060607929049303),(66,515044718053547153251739172996),(68,1860048775491149862),(69,4464621029774571331601),(72,38386022452822519503342351345656242229),(74,123158724870231),(77,549707643026093256057979797638),(78,40878446666613352337753491002952319111),(79,515045321926098099812703469702),(80,8302025743298712567953),(81,208915598630972),(83,1013422626704695429),(84,421992010653858344168003014310905804226613),(88,72544367657406966577373324),(89,123158725075040),(90,129660319644891343849947155),(91,86321730297989),(92,35727262197876672828555502083728638084),(93,1040449725516660871),(94,619044377583625476289812717621),(102,4612100386980863844381),(104,292764215905878045),(105,139102583390224),(107,40047354606131001561428502227176185988),(108,8265109728352231432288),(109,85771907293237),(112,1067465825119158408),(114,609136322579948175583037423751),(115,337598161214011769071898598806147916275743),(116,1116980128896811128),(118,9150598491985956544632),(120,1117010915222388856),(122,15369281588),(123,16175145161),(124,4169432591648145448998),(125,8523364146483743998084),(126,8412616103307057635356),(127,74960115971417532077940758),(129,1387177408398270493),(130,9445818456958303740061),(131,8412724213887370338400),(133,108202919607636519910367311),(136,1013430327111630998),(137,4169459613798282952752),(138,72846267165503337654722613),(140,9224385467181551575197),(143,170434436194354),(145,990895282651799685),(146,67707778903660982029852768),(147,8302034745000006516893),(148,1387141674270367773),(149,40878649503096649368306571538402000992),(150,1031448024156020871),(152,1004420928095117408),(153,15089914069593136472110),(154,1117019159009239113),(155,1008893187613794337),(156,344406966016780821718810910853798063906936),(157,9335137994716479037636),(160,1112516666678870180),(161,9798992004),(168,123709689569481),(172,6247229765882061438279230744051718),(173,118211392823431),(174,9003051565391755378821),(175,114912321380484),(176,9335137994714801250492),(178,68010157882999076662984851),(181,11437368665508002643989),(193,1711473419906539573),(194,9335137995816192155848),(196,1080990919061856388),(199,76473081517822177854128181),(201,277331515718263861816842534956),(202,8191336271657133768734),(203,623994323909329221326392590469),(204,1139543210634780829),(205,8117414157133615939717),(206,9335137994714264248482),(207,3837377684773578096645),(208,4464580475936642949149),(209,11806425149670160588817),(210,886463599752058956056598528072),(212,249),(213,16712081641),(214,1315106069726666756),(215,15369347237),(216,11879686289),(217,15369281669),(218,132503634845858),(222,16175145189),(223,32040297616812779986280454),(224,12282355879),(225,15638257893),(227,1008926177124515936),(228,15503515783),(229,8523220018653901873302),(230,15638241481),(231,15053020597939398524959),(232,1035932929870848134),(233,1450151),(234,1368201),(235,1908903),(236,1351817),(237,1450121),(238,1908913),(239,127556839325892),(240,77380587593335931865243849),(241,549495783079452719),(242,16175145191),(243,9445746393866707402911),(244,15638257865),(245,16174686353),(246,122603936096360),(247,16174686383),(248,2398346975800010866708),(249,8302025743298309906577),(250,102266259734690),(251,9039940546092196282568),(252,11363464595622852960301),(253,11879702673),(254,183),(255,269899643983874462139260510214),(256,14020912673427523215380),(257,52),(258,132504641650884),(259,8892344039765556920453),(260,9298240003512342618217),(261,108312969576589),(262,905311496569012357),(263,8781690632659889864870),(264,2398324456702026711069),(267,13909408037609945964597),(268,1052357243690878499665100554287),(269,8892375604547246407816),(270,72846340961486832418758792),(271,549703412597462412191520178318),(272,11806880083053258440752),(273,8892253969422276984968),(274,1391681012521934877),(276,11363757335096324431892),(277,68010157747890537482051728),(278,132505111437510),(279,64984227425316095262122037),(285,109961632751644),(286,1441214007528038445),(287,7748474768760792842387),(288,40878466961410821040019089664431931552),(289,67707778678481000057274421),(290,4868350300882329651095324592611359),(291,1085494517682479270),(294,131956026753228),(295,175933739245628),(296,37782732189509659102978096),(300,1878034033922203674),(303,563017027322028061),(304,2398342471100670410772),(305,614076294640225619794312962101),(309,207265324261398),(312,1139543211977195725),(315,123709488152735),(317,563010430252261398),(320,9445872500154033217681),(329,4612194960923100094484),(332,71946980553112359830469520481849671702),(333,15975429839976319565850),(334,7084410015748688412725),(335,8486484173537817460935),(338,563016480854868028),(339,139103322169537),(348,3568263527607189246879915393821370851401130001),(350,135254360244371),(355,114859316620756203868667949),(356,109963377582134),(357,8117414157133615939731),(358,1035913683047718933),(360,614079015092353718873641615413),(362,1139514621251829917),(368,105565935550622),(369,105565935476894),(376,8486529194685113376822),(381,1000289707808124493122297569312),(382,4612194981814492127285),(383,7637744768020833730696),(384,11400650854033223327797),(389,1108005919286091926),(391,1116979029250982008),(400,2072663),(401,125357748953220),(402,125358017388676),(405,520010941839332878283232819386162077876268),(407,4611978781543580860448),(413,122060220784775),(416,77380587570808036982833302),(418,74357793388417197140459718),(423,13909353995516412297263),(433,923326994590113926),(435,1044949476249747601),(438,633898146455049152787792527496),(445,9003056068993060839629),(448,4501428928088258109457),(459,229256563433501),(460,7748189985644835847037650700091422),(461,4564091872093458728512109260570781),(464,1040455223410835663),(467,127008023134343),(470,72846562295392469364818062),(474,9335115478367811158180),(475,1153060608667254963),(476,1108009218089869462),(482,139103657705574),(491,136353804124257),(494,14362878038),(507,75566055071188231870718099),(508,3468280652822080782356),(517,463922442357063727),(519,8486529217774857560160),(524,122060220711062),(527,1013428127551529110),(534,8782545827663805240358667569889298),(543,11363649248705133297709),(545,16913186940),(549,138003139313814),(555,131957436039311),(562,8302030241949530955840),(571,138553499295900),(573,74357203016031898994720918),(588,5192891137763879513674653631381534),(600,111225344864159680946511889),(603,950370033166598281),(604,138551887888505),(610,76473450434700800018735264),(619,567611759503734256304188129306130849841196),(622,210014305001551),(628,1062977070777794724),(635,1080950232232018052),(640,1071984270166769830),(657,118211393167519),(664,131954818097264),(666,68723168157725),(677,2515281263158786803703400460992540),(681,1387144423317872660),(683,139104663568484),(687,1015895),(691,563000535318700064),(693,13429788193594314162220),(694,37480722248663321169739820),(701,123160269267102),(712,8892375591354986168456),(714,42540427911505465924779328036943560866),(717,131957436039342),(718,131407076245678),(727,1860048775491149894),(733,9335097462319832735945),(740,8043748802220925706402),(744,1896082519909613618),(746,1153060608667254972),(760,563016481123401788),(763,4888635184552671176412663670440000),(766,8892371093253386739845),(767,34155954870293305429196832),(771,109964048670784),(775,1108007568553853107),(777,118207835955252),(783,864795044049289269),(787,122060220711071),(796,1153054010859307153),(798,3383607),(800,210015110307871),(801,13909394532861196697679),(805,76473782561672966346342588),(814,1387190602873348146),(816,1787965337157812228),(819,1823994134176776196),(821,999917325514866823),(822,1035953272043544681),(824,169882935853116),(826,3514653),(827,3547445),(828,495447640419729440),(830,1040449725517078678),(831,14094357434434529312862),(832,13577348635934461657136),(833,139102583504926),(834,633900261816934025358023565432),(835,262470492037476332793191841836),(837,3514655),(838,8302003219252859027591),(840,3252517),(841,1067476821644779680),(843,210014304976943),(848,1783483730447679532),(849,76472860120872193237770402),(850,4169256924874264649748),(851,1842030525603495980),(854,2398346974700297814048),(855,208915598639164),(856,77380144799411770892738717),(858,1117012568181407864),(859,4612100382582146220070),(862,11474428817081627369510),(864,3547447),(865,14942340130748496445506),(866,1441187618040832017),(867,5192923331156999191128259740041336),(868,108313439338637),(874,14362935417),(875,3547457),(878,3318087),(879,1080990369707925609),(881,14362001472),(883,68727597834343),(884,19647258425753688349073437),(885,544994935452770372),(886,3416405),(887,4612122914874605363253),(888,3514709),(889,1153060608063275196),(890,208915598770268),(892,9335047906772287815708),(893,4611978782643293782038),(895,8523427196882553733255),(896,194070110986262),(899,29319919527915764756774934),(901,3416421),(906,3383655),(907,3449191),(910,1008886589873487968),(913,170434436194357),(917,8892375605649576943782),(921,3481969),(922,62870636594532526574338181),(924,1860053722890649650),(926,1085494518890438791),(934,1080990367828877417),(937,563000535318757408),(938,562997785868541983),(942,14130714927699797540944),(943,15975267707640552390686),(950,563012082607046748),(951,4464580473187998277652),(956,544992733879042080),(960,8486529173794392449040),(962,9335137994714801275044),(966,8560316181430479790216),(969,767592950577869098311467065397),(972,15680241429891399680048),(979,1139543211977023645),(983,9335137996365679403184),(994,8486529181490973843486),(999,76473450466227645402628272),(1001,1117003217701371920),(1005,11363649242107861958661),(1007,8560316185279173566662),(1011,1139547611097530583),(1013,14020966716627682336813),(1015,549490835277127718),(1017,108210298305266000844955695),(1018,64987179291709346206105745),(1021,139102583701558),(1023,88517128732700),(1024,1080989268317249641),(1026,7010555477762455486575),(1027,9076883578784258318534),(1041,1157564208629153856),(1047,76473782561670216627486877),(1052,9298194966416557285481),(1055,8486403093895547002934),(1056,8302034753246812422172),(1061,8412616104406569263134),(1067,124826092353697939133448229),(1071,127008023060627),(1072,1026930674324349033),(1078,8486403079601895841820),(1079,9482765964655509372982),(1084,8412616117600708796470),(1086,72846082648514208632062006),(1089,15385134050509878386741),(1090,9445818456959444811983),(1094,8855337962175598501918),(1096,9298185943824139755625),(1098,1116972980930379896),(1099,62871706577752443885592712),(1104,126457259958374),(1121,122060220809399),(1136,626471413061253001856599474333),(1138,981897982156128310),(1139,1697925782686834733),(1144,1441187618913247261),(1145,8855473083358559150134),(1146,15034138745),(1147,25636610142),(1148,14094843747870624481300),(1150,1008924524165496928),(1151,3416445),(1152,7564052382712138514580),(1154,227055459819542),(1155,170427993726998),(1156,1396163716932083743),(1157,3383679),(1159,83021986971678),(1160,983104),(1161,1040457422434017446),(1164,68727597760606),(1166,596749969571990183642462126112),(1167,136352864600161),(1168,4612235516959917572128),(1174,549490835948273696),(1175,16913473660),(1180,2629941),(1184,968384431474770065),(1185,25636610158),(1187,3468280652822080651284),(1189,2629943),(1192,1387138925356941332),(1193,72845344589573134576918664),(1195,9445872508951536042172),(1196,7933005284632488460420),(1198,6493974569610130817105),(1199,210014305050718),(1201,1044947826982305928),(1202,3416373),(1203,8892375592454497812616),(1209,563003284097769503),(1211,88521222914112),(1215,25636380763),(1216,1441220604597805104),(1217,544992733878943776),(1224,1139534415481462938),(1228,15033368672),(1233,1040445326731427912),(1234,2398346975799809458208),(1238,2398346975800010735636),(1239,905311496099233937),(1241,2398346975800010866710),(1243,208915598770236),(1245,3121463),(1247,37783433282875301464260644),(1250,549490835277103142),(1251,68727597809768),(1254,1387141674270367780),(1255,1139531116677685405),(1256,9076883578784056991945),(1257,9335097462319832735908),(1260,170427993727014),(1262,4612122897831168360479),(1264,8855337975369738035254),(1267,8782530966338704740240221312008198),(1271,1108003719926767639),(1276,67101286662874168734933134),(1278,8302025743298779676831),(1279,8302025743298712887456),(1282,9445818464106941358256),(1291,118210789040275),(1293,33551491928950896100589612),(1294,1040455223410417811),(1296,15200626083974682902576),(1297,210015110225951),(1302,1040455223679312073),(1303,9445746393866908729503),(1304,9445818456958974943392),(1306,9445746396066401747101),(1318,34714098371530974360876913147404806476809793323014),(1320,14905446628856040955950),(1325,74961333834901890245099640),(1327,1720545485649223727),(1328,1441214007527866385),(1330,999917328266420359),(1333,1711436585461653564),(1337,8486529200182671515712),(1340,1008892638194090080),(1342,8412616123098266935360),(1343,25636356155),(1348,118207567093831),(1349,25636487227),(1355,123705863176220),(1357,9335169515514481582200),(1359,8560329699926614810760),(1361,8892371093253386739848),(1362,9150670547930928717944),(1365,14942340134597927993410),(1369,8302034753246343700625),(1370,1040453574143320214),(1371,8560316181430479683716),(1376,8523395679379461947524),(1380,1396172513025081391),(1381,14020088513050138124341),(1382,122608969900183),(1385,9445872513900143747292),(1388,8855337961076086874140),(1389,1720437186975506463),(1392,8486403099393105141824),(1399,36875853429412795251048468),(1402,8892375602350102446216),(1406,123709488226439),(1409,138003609215111),(1410,7932955736241568268438),(1413,1085493419378811013),(1414,8781695141208057897161),(1415,8302025743298712903840),(1416,1008928926910234782),(1420,4464580475936642957341),(1427,67),(1429,9335137996365948010660),(1431,8855473088856117289024),(1433,1157557610485874752),(1436,11363487112521276694548),(1438,131957436039345),(1439,25637412989),(1443,1824030971037630470),(1444,9335137998564367016093),(1445,9150598490336890331256),(1446,1013431976714698897),(1451,1441187618443485213),(1455,279808000333423298140639903748),(1457,9113736533433640059013),(1461,1013431976714641553),(1470,238047958835238),(1471,309517049787010571166598676524),(1473,77380144848956864352297136),(1476,9335169517714511872120),(1483,9335151509363181977757),(1485,8855464099249048592480),(1488,1040449725517078711),(1489,1044962120431427623),(1490,2150098845719558045365482201071620),(1495,1387144423049437213),(1498,74959304481358209885454456),(1500,4612235516959917514784),(1504,14020592917858610585653),(1505,1076411992350523424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2516497 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f433e812b1581 0xccc42f82450062 0x35a018c7f10c0a 0x11ec38e84b70792) (w 0x23f43f882bd083a 0x15ec192820480d3 0x4dc35640d7829e 0x18fc0d388230552)) (q (w 0x4ae2b78b2b15a6 0x8a415489770291 0xb1c04083fd02b2 0x19dc47f821b07e2) (w 0x1d840db81bb1106 0x1fbc27887a10ed2 0x185c48c825f11ee 0x2c44224812b1192))) (q (q (w 0x112c2e985df08fa 0x71c47e80690832 0x258c1e483e30636 0x53c039822d040a) (w 0x133c01888bf10fe 0x259a034c2530a6e 0x285c20e847b096e 0x1a4428860901e6)) (q (w 0x1a63f8814f0a6e 0xaa415b8977028d 0x52608d823e8257 0x80a0acc3c90459) (w 0x724280417f8df6 0x10c43341c5866e 0xc5c29b8590847f 0x5a458c87fe848b)))) (q (q (q (w 0x92e59c87a08493 0x5a411880ad0135 0x57c10589ad03e2 0x1e8409d8b2b056a) (w 0x113c0608a7908ee 0x25640908613017e 0x7f4428823f0fe2 0xfcc53284190a12)) (q (w 0xc2c2f185df0bba 0x4c40a78523032a 0x227409288c5048a 0x2d8a04dc8f50866) (w 0x654185809b0366 0x14240a785230262 0x23d409288c5048a 0x80a04dc433113a))) (q (q (w 0x156c46486171772 0x4dc0d984e90f0a 0x8fc18d835707c6 0x23d409288c50a12) (w 0x2fe04d8433113a 0x112430b8bb90c25 0x1e1420d855b1192 0xfcc11f814109d2)) (q (w 0x6565cb87a08277 0xaa415a85f90ade 0x94c19786ad1192 0x4dc09d81a701ea) (w 0xd4c1ab895907c6 0x8fc0fe88510fe2 0x26c09288c50a12 0x10cc44e88f5017e))))) (q (q (q (q (w 0xaa415a81948277 0x65619786ad1192 0x5b409b87f50f41 0x94c03481950417) (w 0x69c07a84e109c6 0x1f0c47a823f0fe2 0x1f0c3f8820a832b 0x2324095891c8417)) (q (w 0x6d420d8b2b0882 0x2e40a485e30bda 0xfcc11f8a79023a 0x23d43f88959066a) (w 0x2e406887a08173 0x8fc034815f0416 0x22740ca87c311ea 0x4ec034c2030866))) (q (q (w 0x91428481fd10a2 0x227447a8125118a 0x26e05f809b0866 0x26c0e385c902b1) (w 0x1fc409288c5048a 0x26e219889d11ea 0x1fc40e385c912cd 0x23240ca8b2a8173)) (q (w 0x10740f681310bbe 0x214404d841906a6 0x91405c83f303fa 0x10cc44e88f50a6e) (w 0x2e418d8068817f 0x10cc44e8537048a 0x1a60fe885111ea 0x5043c280a90405)))) (q (q (q (w 0x2e41f9874b0d82 0x22743068537048a 0x26c0fe88f50866 0x314216406980d2) (w 0x1a40d380f512a2 0x230410589830fe6 0x1d2c33b86c1080e 0x22fc05f87410e2a)) (q (w 0x91405c83f30cfa 0x10cc44e88f50a6e 0x214411f809b0c1a 0x1d7c07a406983fa) (w 0x2b2c30940a9834e 0x156c4ac86170242 0x2cac273831b1192 0x174c2ef80a90282))) (q (q (w 0x2fc034814f0616 0x1fc429b82450172 0x10cc44e88f5080e 0x18343a188ff0e96) (w 0x8fc0fe88510136 0x257c54485ae80d3 0x217c01340a99216 0x1a446280a9117e)) (q (w 0x227404d860d0e82 0x80a013c8f50866 0x2322034c8f50486 0x4dc0d9878502fe) (w 0x4941ab88c507c6 0x23f406e823f0636 0x1a428488f501de 0x2cc0fe8851004e)))))) (q (q (q (q (q (w 0x1f0c0188202804f 0x2e41f9867d01de 0x103c44e8aa307aa 0x22f428485191736) (w 0x2e8c13c4031804e 0x1a63a586c104d6 0x10641f9839d038d 0xd5403480dd0cfa)) (q (w 0x18340f4833312c6 0x2cc0fe88510062 0x30453c824a80d3 0x1de406f8ba48137) (w 0x26c08681690492 0x241c02a821901ba 0x1d24460887f04a6 0x1c543a586770d82))) (q (q (w 0x7f4428860d0e82 0x22fc10180bf847e 0xc4004801d00d2 0xcfc072847a8013) (w 0x2ca034c605074e 0x23143e1841901ae 0x6dc03488bf0152 0x1d043a586c113b2)) (q (w 0x23f401880270c1a 0x3640fe88510012 0xd0407b865e80d3 0x22744ac8ab701c2) (w 0x273c0e3843308e6 0x8a459c88c90f42 0x56c124810d0182 0x1fc40088069029e)))) (q (q (q (w 0x1d2c33b860b05ce 0x8fc01380310c1a 0x2144129800911fa 0x32c3ed401183fa) (w 0xaac52f81bf017e 0x4340b4877905e6 0x15421f80110136 0x1b5c460825313b2)) (q (w 0x242c3a586770d82 0x2144018860d0e82 0x8fc01388bd03fa 0x23d4101800911fa) (w 0x69c01240099332 0x16c0044011836e 0xc60338142804f 0x227421988c7001a))) (q (q (w 0x22006c0270012 0x36006802780e6 0x22b400480730129 0x5543bc4009801a) (w 0x19e2c68942801b 0x16544ab81610309 0x1a60ce85210ade 0x50a04ac0f71705)) (q (w 0x5600780150032 0xca00cc46d08ce 0x6d42728b2b0f5e 0x255c56982a10bca) (w 0x6f42fc856f002e 0x26e24a88848067 0x9dc1078227012d 0xce41d686390676))))) (q (q (q (q (w 0x7bc2ce4097892a 0x25607b80950b72 0x2ce585812d0285 0x28c451a81050029) (w 0x6bc27340bf8322 0xc2068c5f90af2 0x11c3d2403180b6 0x1ec047824c81af)) (q (w 0x932020c0410156 0x10602083db079e 0x27f2047c0930029 0x7340cb409382a2) (w 0xf1428788b681b3 0xc6c07d40e58642 0xccc0f4807303be 0x57207ac9130392))) (q (q (w 0x258c12640fb8366 0x4860a884c8820b 0x2572092c3d90029 0x4ae2d485a70462) (w 0x4c626685250b75 0x4de12d83f10e71 0x1ea209dc2b7137d 0x1420a0c7c90342)) (q (w 0x88a028c05700c6 0x23c055405780f6 0x52031c17b12a6 0x7ac4a9806307a2) (w 0x15442a78644811f 0xa43078b048157 0x182416d8167044e 0x954130415981e6)))) (q (q (q (w 0x13742c3875c82bf 0xbec2ea86c30ab6 0x12a425289ad0552 0x116422984510802) (w 0x164187416191c6 0x273c29189410d6a 0x5dc0b887890f96 0x22a442d865f02c2)) (q (w 0xc25182e70352 0x23aa001c42f03fa 0x5aa001c0030352 0x16601c82ef1296) (w 0x2df20b0c1ab0fcd 0x192433c8769042a 0x78a0b3c4810b1e 0x286c56481b90d7a))) (q (q (w 0x273c047417b84a6 0x5c43c487cb00da 0x105a047c16902ee 0xb41f9814b0892) (w 0x81455b878d154a 0x181419980f51546 0x9a2016c07301ee 0x1b0433b89d90022)) (q (w 0x19e43b4814b8462 0x5ec5288aab0c92 0xacc01688db1436 0x238c4d6815f0552) (w 0x1cc07b82531126 0x23c21788a90802 0x114c22c800302c2 0xc0b0885b08a2))))))) (q (q (q (q (q (q (w 0x1f4c03187888007 0x273c55282310466 0xe0fe8002805b 0x1c2c26d801113b1) (w 0x1d8411884cb0d82 0x19e428f856b0ed2 0x286c39087270c92 0x26b40af82b30266)) (q (w 0x114c20083ff094a 0x224c471850908b2 0x18e45480730b3e 0x147202cc0591359) (w 0x238c099872100c6 0x18e20380590b3e 0x1b343e5802d05e5 0x2b24205863d0906))) (q (q (w 0x59c361871f0a3a 0x189442d825300c6 0x224c471845908a6 0x22a4001808f0b3e) (w 0x52a016c1fd085e 0x161c3b486790802 0x29443438aab09ba 0xacc129845908a6)) (q (w 0x129c3cc40638556 0x162417986790da6 0x1cc2ad8063046a 0x114402c82a90baa) (w 0x216a031c89311c6 0x197c031808f83fa 0x142425182e7080e 0x247c01688eb0006)))) (q (q (q (w 0x273c291810480c7 0x1e243e580210fea 0x18c0bb81710fa6 0xc284802d123e) (w 0x1eaa001c1a9002e 0xe0d4800308ba 0x75c0e9859d1409 0x23ba010cb050382)) (q (w 0x24ba016c00308b6 0xe016800308b6 0x22fa016c187135d 0x1c8c0544047808e) (w 0xde42a540638c7a 0x18c3558bae820b 0x1ac426280148267 0x52e328849702fa))) (q (q (w 0x1f4c3c4818d112d 0x19e40a882310472 0x57e23e849100ba 0xbfc02080790285) (w 0x5203cc051031a 0x2d2c03c80ad00f6 0x27f2028c051031a 0x242c4a1407987be)) (q (w 0xee42ee811882c3 0x72c0ac416787e6 0x17bc32d863f05aa 0x3bc46185e70bb2) (w 0x24e44c04159802e 0x4fc41788ef0452 0x19ac58181630182 0x216c01e802903ee))))) (q (q (q (q (w 0x23ac11c81590122 0x543c483d90d26 0x27fc0b381511696 0x9dc07784c30982) (w 0x5c0c582e7092e 0x5661c08788827f 0x1b1c26183d900b9 0x1b402b41778ca2)) (q (w 0x17430b815900af 0xadc3e5818b08fa 0xec24681fe82b3 0x269437d8921125a) (w 0x230c42d8253135a 0x1e2430b83f302de 0xf341ec83e50d6a 0x23bc15b81590982))) (q (q (w 0x1f2c0c5889302ee 0x114400188c7027e 0x132c441403b8352 0x4ac1f7861d0ada) (w 0x44c3b0872f009a 0x160c4af840b00c6 0xaac45488db026a 0x1a9412983670a02)) (q (w 0x7740e9804b07f2 0x27c060885b0462 0x4340fe80ad014a 0x196c058862500da) (w 0xb9c0028b4b00f6 0x62c097889311c6 0xdcc248849508fa 0x29c078803b11d6)))) (q (q (q (w 0x231c228813f00ba 0x152a026c1a90006 0x242c323861d11ee 0xbcc33c86cd0b0e) (w 0x1343c4816f0472 0x238c23e805d06e6 0x4fc3e5812f1126 0x23ac2288003118e)) (q (w 0x2882026c1a90076 0x160c031813d00e2 0x4d420c82630096 0x624078814311b6) (w 0x12e42d88eb05ce 0x1a4409c84cf0359 0x9644e686a1034e 0x84c35c823712ca))) (q (q (w 0xaa416a89071366 0x35405b812301ba 0x43c42d804b003a 0x18844c881fd07ee) (w 0x2845a583db1152 0xebc47588e31566 0x130c173865b0982 0x412025c0170316)) (q (w 0x257c2d58439091a 0x29c1f340718b06 0x1c446d8189156a 0x241c06e841913fe) (w 0x1b4c31e890b0e66 0x5bc11c82f30d9a 0x196c312804b0f12 0x4bc44988e305ce)))))) (q (q (q (q (q (w 0xec475813f0f96 0x13426083af0986 0x62c0fe885b08a2 0xee0d48003118e) (w 0x52026c2e30539 0x194413880830136 0x16fc118821080e3 0x86010859d10b6)) (q (w 0x170c1188211011d 0x15cc1db802103ca 0x37407980fe8043 0x187c0268021013f) (w 0x1740b484b5005e 0x5dc3288495092e 0x863d582e700e2 0x5b423e82b5128d))) (q (q (w 0x23a026c4970f96 0xf2052c2b5135a 0x230c302826301b6 0xf845a583f30772) (w 0x5a40b984c10f12 0x13404f8419014a 0x1eac17384510192 0xc0d488c70076)) (q (w 0xee13f885a8007 0x2fa001c0031221 0x59c049403d8cb2 0x247c463409381de) (w 0xabc15f86a0814b 0x107c0b386b48163 0x107c1dc8014817f 0x1ae03580d881b7)))) (q (q (q (w 0x172206cc01703e9 0x5c56040ff802e 0x4e600b88e0820b 0x1fd209ec017096d) (w 0x5c1cd4159802e 0x5f600b86a282f7 0x2420bfc01706c5 0x5c4ac4091802e)) (q (w 0x63600b81b4830f 0xca00bc01700d1 0x1f3a034c4710ca2 0x194404187af01fe) (w 0x120c31387ca8323 0x101c02c419588fa 0x244404782b502ea 0xea02cc7ab118e))) (q (q (w 0x18ac3ad86770206 0xa9c47782c10c2e 0x1eaa01dc00310e6 0x16401d88eb0266) (w 0x22a409a88db0f56 0x622081c08f11d6 0x1b41318b4b0e6a 0x5cc1188789009a)) (q (w 0x26b40f883b902d2 0xad417380c9013e 0x7f401d885b0c0a 0x40e3d580590206) (w 0x1345c48b6b0f11 0x26b4477841f02e6 0x32447582fd013e 0x164081803b056a))))) (q (q (q (q (w 0x23c43e5404d8f56 0x13446d833304ee 0xad45d789650d9e 0x1eac02c81030076) (w 0x894094403b811e 0x185c3d582c110b6 0x21cc05282a711de 0x1a026c87304fe)) (q (w 0x1e12980c3018e 0x6ec36086770452 0x1abc35b816d0eb6 0x23bc12982b5003e) (w 0x1e2403a87ca803f 0x125451886390302 0x19440108b89071e 0xec44988e30006))) (q (q (w 0x2b2400f87ab056a 0x1aac359863d0cea 0xc20380c9175e 0x94c3d5889311c6) (w 0x236c48f88c7009a 0x2e24010401f811e 0x6dc477872b0043 0x18f43ad82730d5e)) (q (w 0x94c5d786ab0cee 0x7c0fe81e510b6 0x13415a803b0006 0x25a00fc0a50f56) (w 0x4f4551404d8b26 0x3bc185867d154a 0x274203ac85f0c0a 0x3cc5d0847b0bd6)))) (q (q (q (w 0xea047c3330c0a 0x1eac04f841f0042 0x332010c01f00b2 0x3dc0398af5061a) (w 0x1643d5803b0006 0x21cc01088ef003e 0x120c2ff401f8086 0x3841a0402182e2)) (q (w 0x2a6c35a80cf030e 0x148c4e7810d041a 0x234201dc17901de 0x1b7438b80e7034a) (w 0x8417d87630766 0x5c4241803915b6 0xbf4477803b0f96 0x101c03981fd10b6))) (q (q (w 0xd1c00f88e30006 0x231c48882e70cbe 0x8605288db11d6 0x33c0c3896314b5) (w 0x5e407782d1041a 0x15bc5cb403b803e 0x2adc55285f900b3 0x33c06a8187045a)) (q (w 0x8b204bc07301ee 0x198204fc3c9065a 0xae2061c0e301be 0x241425686cd077a) (w 0x31e24181710e02 0x166468855700b1 0x1acc48586f111f1 0x1643ed83150d56)))))))) (q (q (q (q (q (q (q (w 0x31c07180c30026 0x94c4718893086e 0xaac15982a90906 0x1664b988ef0072) (w 0x16f42e985dd0c95 0x46c1fa818d0836 0x1bc18c8901112a 0x1ad424f83570ae6)) (q (w 0xb43c48059154a 0x25c42d83470006 0x27c54d80390552 0xec3e5897311de) (w 0x3dc039801f03fa 0xae2016c8c705ce 0x1da43c483bd12fe 0xa6409184ad0d9a))) (q (q (w 0x3740788701120a 0x23bc3508a9b005a 0x102c15482b30556 0xc241803912e6) (w 0x94c09788e31126 0xec3e5817110b6 0x3dc039801f03fa 0x8404f88c705ce)) (q (w 0x8648888db014a 0x4e41c685f90645 0x4ac0d881fb0ab6 0x12cc053807b015a) (w 0x1b4025800500ba 0x11c4258813f0f12 0xbf403188ef0e5e 0x7f442d89110b06)))) (q (q (q (w 0x144400f80210316 0x1645488db11d6 0x3b4086815b061d 0x7c0c5813f01de) (w 0xa44fc8030805b 0x3bc24b8277005a 0x84488801f0316 0xadc3388228805b)) (q (w 0x2bf4076817711de 0xc08680c1061e 0x5da02cc01f0316 0x3c402c407b88e2) (w 0x5bc3c4806d040e 0x7f442d80030ace 0x62c03d88ef1222 0x1ee3e58059803e))) (q (q (w 0x160108005005a 0x3bc24b8127017d 0x1043c4402d8316 0x258c0af81dd02de) (w 0x61c346806f0222 0x83416880cf061e 0x62c03982e7068e 0x1401687cb03fa)) (q (w 0x160c488801f0042 0x2982020c8db11d6 0x1b345b5878902de 0x9d4053863d00ba) (w 0x11c402080dd01e2 0x62c17386850cb6 0x1f2c0fe885b04a6 0x7c0108005005a))))) (q (q (q (q (w 0x1f2c02c88eb1222 0x7c0108005005a 0x862418706800b 0x902016c33901d9) (w 0x1063028339092a 0x274c07881d91769 0xd1435a833f014e 0x13340e1804f0082)) (q (w 0x7f430288d10aae 0x1400f84710316 0x279c071827480b3 0x94c357875b0d82) (w 0x224c001806f856e 0x7f404887cb10b6 0x7c0c5800505ce 0xb413b4097814a))) (q (q (w 0xb6002801f027e 0x1041cf81d7041d 0xce424a85eb0982 0x27205fc18b0742) (w 0x72411885eb00a2 0x4240f880bb067e 0xb406080cf061e 0x18141dc81fd10b6)) (q (w 0x2d7a028c01f000a 0x44c4d280cb01c6 0xf040b781f11366 0xc43c480af0472) (w 0x224c028810d04c6 0x216c12982e709de 0x145c3e5818b03fa 0x11f447588a900b2)))) (q (q (q (w 0xee435a80a7020a 0xb423880bf0c0a 0x14052801f1222 0x274046859a80a3) (w 0x72402985eb0a0e 0xc3c08480bb067e 0x2014089408d8c0a 0x52411c83c101b2)) (q (w 0x1e2404c807f07ea 0xc402d81db03aa 0x2340868263029a 0x41423e80510552) (w 0x18141dc86b5014e 0xb9c0c581fd05c2 0x23ac45480590a2e 0x24440168471017e))) (q (q (w 0x14600f8005014a 0x1ad4025807d0981 0x14407880a700ba 0x62c0028471017e) (w 0x294488802d003e 0x1db40aa89068097 0x3143ad80970d82 0xc14985670d5e)) (q (w 0x1f2c0fe885b11d6 0x23bc15b80a5005a 0x1ea025c9110096 0x12c01e8873005a) (w 0x2ada016c0a5003e 0xbec07180df168e 0x65401c81710042 0xebc47188930006)))))) (q (q (q (q (q (w 0xb4002833306aa 0x231c51681508073 0xb9c01d87cb0072 0x7f4488835510b6) (w 0xccc0f4807301ea 0xe64758005005a 0x2d2437985b31619 0x5c3ef8aa508d6)) (q (w 0xccc32982cf0332 0x47c23d40178a56 0x6dc3b482470d82 0xccc30289dd0c82) (w 0x201c1e487de8077 0x17f2025c52b06c2 0x3740788021075e 0x21cc0b8804b08f6))) (q (q (w 0x94c01d88ef002e 0x7c001808f10b6 0x1d43e583330c0a 0x231c01680050072) (w 0x1cf402288948007 0xe42958003145a 0x14016885f0666 0x79c14f40038352)) (q (w 0x160c08277145e 0xf5a00bc1590839 0x15e4040401f8006 0x109445c40218aee) (w 0x157a016c8a90006 0x216c00188b90a6a 0x35403540398f56 0xb4406082928077)))) (q (q (q (w 0xb9c01d80e90097 0x7c463818b11d6 0xe4016855f0642 0xc45c885b1222) (w 0x216c173804a80a3 0x12e00f88c70316 0x37453589bb04e9 0x94c02888d10096)) (q (w 0xb42af82b711d6 0xc45c885b0072 0x1d543e540399222 0xc45c855f0072) (w 0x1184066403990b6 0x242c59f88408097 0x8a419886ab01da 0x7c46380c1061e))) (q (q (w 0x2f042de40518f56 0x1ae4118858111fe 0x37413a89b304f6 0x185c025805105a2) (w 0xdb432888ef056e 0xb9c129814f0302 0xc34116885b1222 0x3dc03983df06ae)) (q (w 0x7c463802d0072 0x1da4511855e803f 0x7c3e589090d82 0x7f400188b910b6) (w 0x1540df40038352 0xb62188002803f 0x13c1bd805f0029 0xe62fc84cd0386))))) (q (q (q (q (w 0xa6a028c03710c9 0xabc12a8a7f02a6 0x185c3a0890b0e96 0x14602888ba80b3) (w 0x52a02dc4330005 0x614019405d939e 0x124400a40338ca2 0x1ae3fd885c80bf)) (q (w 0x241c323800d02d5 0x1d04485874b0d82 0xbb2006c0030c1a 0x8a203ac2b303f2) (w 0x1ee15b8617001a 0x11e46e80470f49 0x2762028c0511159 0x54454f401f803e))) (q (q (w 0xed203fca2d00fb 0x19fa040c1c3099a 0x27643c981b708fa 0x1d04485874b0d82) (w 0x19242e2810a811b 0x23e05586450656 0x1e7444f8069114d 0x2663738002812f)) (q (w 0x64a04ec3f10169 0x12344b288ff0402 0x1b3c1bc84550802 0xbbc4908753125a) (w 0x1d404740a58c2e 0x2d62138002814f 0x2ee44d8519115d 0xff42e88757136d)))) (q (q (q (w 0x99413384d109a6 0x94c30b82b70602 0x22bc42786e3017f 0x87400440c78006) (w 0x1cc28480c70197 0x8c02840c783fa 0x32c066c0091176 0x31e0398509018e)) (q (w 0xccc5168045156d 0x1cc06388b7118a 0x215c3a840458a12 0x1004062862b00de) (w 0xadc114826507fa 0x24453e884b0602 0x97c07e818b007a 0x94c4008b270c2e))) (q (q (w 0x2f0a01ec00310f2 0x13242dc823102d2 0xf642b987af08fa 0x13400c801500e2) (w 0xa9c3288a7d0106 0x2004284803d1122 0xc02280bb03fa 0xf60018045020e)) (q (w 0x7c2022c0bf0005 0x64406482b50462 0x21ac0228839008e 0x232c46c88550086) (w 0xf445f88b10cda 0xf60fe85090006 0x116086806f121d 0x99c32e818b0802))))))) (q (q (q (q (q (q (w 0x97c05783010f3e 0x94c30b82b70286 0x33439e8b0b0dc6 0x3d400488b7109e) (w 0x133c593800300e6 0x13436a8002809b 0x2132038c1fd007a 0xc4086405b80b6)) (q (w 0x2be0778181143a 0x1004062806f0f7d 0x99c06080af0866 0x94c59382b70602) (w 0xc02186070006 0x13400484cf00b6 0x1c60fe8071007a 0xce00180330971))) (q (q (w 0x1dc27f85811515 0x276402a8077836e 0xcc29840af80ea 0x13403880090006) (w 0xfda019c03d03fa 0x8c40c8402b8056 0xad402581f111ba 0x177401587a5059a)) (q (w 0x5418680db0922 0x2bd41aa886b01d6 0x4b4059809f048a 0x228403983df0086) (w 0x22fc45888d910aa 0x1424001803d0066 0x1cc03f403383fa 0x14244308b9b115e)))) (q (q (q (w 0xf600185150b3e 0x3140c5803b0089 0xa4c3cf80c10802 0x167c59386250a6a) (w 0x7a022c6e300e6 0x242c11a85a31516 0x1aac35281f10c7a 0x1365d780c9056a)) (q (w 0x276402a823d00ed 0x259431e890b0d9e 0xb2a038c59f0d56 0xcdc3108143017a) (w 0xd5203bc345002a 0xa0203fc9a3078e 0x57401083490c62 0x51c0a2818f0102))) (q (q (w 0x94c4e6865d034e 0x86238818b0bf2 0x84154819b00ed 0x167c0388345017a) (w 0x1b8c42788b3099a 0x1884238818b0bf2 0x14a010c131002a 0x50c19b81c508ae)) (q (w 0x37410682d1019e 0x182c4ec8907036e 0x212029c0730006 0x57401283e10092) (w 0x68c0d3823101a6 0x1cc42789cd0442 0x4c42fc86e307ba 0x12634184cd01a2))))) (q (q (q (q (w 0x1c6067811d028d 0x1bfc59e84e10049 0x50a012c1c9038a 0x2e5c038802501f6) (w 0x259436680490552 0x46402986b90c7a 0x5431080210bc2 0x1e7c0c5847100fe)) (q (w 0x22ec2fc8131009a 0x1cc1ee86e3008a 0x22cc004889b109e 0x14542cf81fd0a12) (w 0xcc01e80030a36 0x1004062806e8043 0x432012cb270526 0x2b344e9817f03b2))) (q (q (w 0x1041a28015067e 0x13c01c86f90982 0x223401288ab0bf2 0x13456c818b0122) (w 0x133428a850905ce 0x22744f088a30c0a 0xc28d80f50b3e 0xe402188628073)) (q (w 0x7f401e802101ea 0x8600180330a36 0x62c060890f05a1 0x1e9414980250076) (w 0xb9c026804701ae 0x215445f88d50c16 0x232c2cf874d03fa 0x8400180330a2a)))) (q (q (q (w 0x940218b2e804b 0xc019859f0042 0xc10b860c8043 0x22dc06686e3164e) (w 0x1cc10e40258042 0x2c9c10b403383ca 0x7f401982c88073 0x1c59c403b8006)) (q (w 0x94c33b8b270342 0x18343a586c100aa 0xaa412740078006 0x5425c802f0f5e) (w 0x23406e83390772 0x181401c803b120e 0x1b0436b803303ca 0x84001860d0e96))) (q (q (w 0x23dc4f78906805f 0xc02186068073 0xbe01780330077 0xce03981e900f9) (w 0x241c06e83b90a62 0x1d2c36081fd10b2 0xbc00186050c1a 0x11a012c0250042)) (q (w 0x7f442a807b000e 0x84306874b0cee 0x10c435402f8006 0x96012803d805e) (w 0x2b2c37140418012 0x14a022c6170aba 0x7a40c5804780fe 0x1c44d879f00e6)))))) (q (q (q (q (q (w 0xdc0fe884f00ca 0x23fc02288bb00a2 0x18343a587430d82 0x22bc00180090b3e) (w 0xde02080211162 0x16a019ca2d0065 0xdc017803303fa 0xc003823a808b)) (q (w 0x10cc3df40498042 0x1a5c00f404d8006 0x624060847d0aa6 0x167c30580b704c6) (w 0x241c06e800305ce 0x7c219877a803f 0x62c048804d0116 0xcc02280750092))) (q (q (w 0x19dc48580ab03fa 0x1d2c3a086d70d82 0x84173802f0c1a 0x7e00180370082) (w 0xea017c6070005 0xce01b801f0066 0xabc15f858909ad 0x17c44e387430c86)) (q (w 0x23540018b270c1a 0xa9c46e855d0c2e 0x7c01988cb10d6 0x2401b80410042) (w 0xd1c0398046803f 0x1e7c36a818b05ce 0x1d2c36081c3000e 0x213c01080030c1a)))) (q (q (q (w 0x942cf88b103fa 0x16a019c6e3003e 0x2ac05781fd01ea 0x1b5c36086771216) (w 0xc306874b0e82 0xde26686050386 0xcc01b80f5005d 0x8400f80250b3e)) (q (w 0x7e004803d0086 0x13bc2188003084e 0x343b740218006 0x4435b400d8006) (w 0xadc12986170276 0x11f427889c48023 0x10041fd84c115de 0x3dc006801108a2))) (q (q (w 0x62c36a807307be 0x94445688b70462 0x2c9c37782b705fa 0x97c3cf82531162) (w 0x2d400180210c2e 0x1a9a006c0b50dc6 0x1de40e780590fd6 0xadc0018617164e)) (q (w 0x1d0c47f874b0dae 0x340fe884e804b 0x242c053400d816a 0x1d0436b86770e2a) (w 0x3e430681b90e96 0x8c45b80e50b06 0x2d445888f50866 0xc00684430042))))) (q (q (q (q (w 0x8c0fe806a8047 0x3605a86e3001a 0x18ac1bc80251231 0xc30b8acb056e) (w 0x61a011c74311fe 0xb44106822d019e 0x1eb4476818b07be 0x9600680030c16)) (q (w 0x4b4333819f119d 0x33c3b7814314a2 0x1e9c168820d0182 0xc593860b0316) (w 0x78400d402f84a6 0x50432880f70106 0x160427a8025005e 0x2ac1a3841f011e))) (q (q (w 0x1b5c03a80071216 0x94c10c89d90cee 0x37402a87490e2a 0x1b0448380df029e) (w 0x1d0403180090e96 0xb400f80030c1a 0x132200dc00d080e 0x19445188083024a)) (q (w 0x12e42388433114e 0x18c00d823b0316 0xb400f87410012 0x343068407000e) (w 0xde4375401b8006 0x18743438313080a 0x67c33383f1026e 0x1dbc2a9800114a2)))) (q (q (q (w 0x23c060858b09ea 0x2c9c305834705a2 0x242c05587430dda 0x276433b86d700ea) (w 0x1c5400f82530432 0x37402a87490e82 0x18343a586c1120e 0x1c016801b0ffe)) (q (w 0xbe00684070006 0x1efa019c4b90005 0x18c23888a700ba 0xc004823b0866) (w 0x1c00d802f0066 0x18343a0802d003e 0x1e001800d080e 0xfc55986c50ee9))) (q (q (w 0x22411e8a8b08fa 0x21642c1895f0b5e 0x6843ca84710f4e 0x242c055874b0dae) (w 0x26001860d0e82 0x21bc1d782390d01 0x2dac01a84c10eea 0x9dc0c0849702fa)) (q (w 0x1d2439980090f6e 0x101c00f80030c1a 0x21f2004c00d10a2 0x21bc04184c90136) (w 0xd3a00dc85110b2 0x11f401f84c1075e 0x16bc044823d1516 0x62c00d858312be))))))))) (q (q (q (q (q (q (w 0x1b5c0d0879508e2 0x242c055801f0e96 0xc203860d0e82 0x1200dc00d10a2) (w 0x2a443780058106 0x2400d87b701de 0x1d04003885d10a2 0x7c00180210c1a)) (q (w 0x1e0068407005a 0xd5c2fb83850129 0x1cc1ef80f7013e 0x21c459980830c0e) (w 0x7c4338875045e 0xc010800d080e 0x1e0168007108e 0x28c01183790731))) (q (q (w 0xadc0338acb054a 0x242c3a188ff164e 0x7c001860d0e82 0x2630b800d080e) (w 0x21a40d381bd09cd 0x25442e985df0ab6 0x4c01c86f5033e 0x2c41f58b7f0186)) (q (w 0x13d45268883055e 0x250c246887101be 0x26413a89d900aa 0x19dc3608b271232) (w 0x60c3a0890b0e96 0x239c129874311fe 0xc0f1800d0c1a 0x5ec303401b8c2e)))) (q (q (q (w 0x9dc077849702ce 0x1e5c54b801b0f72 0x244238867072e 0x60c203802d003e) (w 0x18343a188ff000e 0x2ca003c003001a 0x20e4104802501d6 0x7c28780211192)) (q (w 0x342038003000e 0x83427b82d08013 0x27200dc0030c16 0x21c35086670026) (w 0xbbc0ab82ab14a2 0x1e1c08786c502de 0x3c03080751322 0x6cc4b2868b0d9a))) (q (q (w 0x18f400e800b0636 0x241c0a186b90d7e 0x6c06e80eb0202 0x2c3c46f86df025a) (w 0x2c9c238818b0f4e 0x1c001800d0042 0x8b2005c14f04a6 0xf7c122808301fe)) (q (w 0x2c3d487a30ca2 0x14340398009004e 0xc003801f0a1e 0x2e016800d080e) (w 0x2c45580971139 0x7c28785130a1a 0x1c0068407005a 0x3244d6400b8006))))) (q (q (q (q (w 0x2e00582b502da 0x1f0c12289cf0171 0x142420787a1118a 0x1e9c04987c8801f) (w 0x5f403c401388e2 0x4c3c587a904ee 0x840398009001e 0xc003801f0a1e)) (q (w 0x263ff800d080e 0x22ac3a680691139 0x84004866d10da 0x34203801f0a26) (w 0x1b22004c003000e 0x8c40e880ad0436 0x540f881650456 0x2bd406480ef0302))) (q (q (w 0x2cc09683df013e 0x20e410487cd022a 0xc28480211192 0x1cc15a812f001a) (w 0x107c00c81f2801f 0x64406e87c90f0e 0x18f40b98231120e 0x32435589ad03e2)) (q (w 0x14240078027175e 0x34203801f0a1e 0x12007c2b50006 0x1d3444e87bf0ca2) (w 0x2c004800f1156 0xc016801f0a26 0x1c00684070042 0x21444378082800b)))) (q (q (q (w 0x91404f88e5005a 0xbc4479850f00e6 0x1442a885d107e 0x1c00680210006) (w 0x219c4118082800b 0x27c1228015005a 0x29cc5708b2f00e6 0x34010800510ea)) (q (w 0x1bba002c0070006 0x26002800d080e 0x5c06d81150f01 0x1044209816f082a) (w 0xf7c116891d0982 0xadc001800d0042 0x28d4090400b8316 0x182c0c5800b0cb6))) (q (q (w 0x2e3128003001a 0x540b484910981 0x27c1ef8245014a 0x114400587a90f46) (w 0x9c12882310022 0xadc2848b2700e6 0xc00f850f0a1a 0x2d32005c00d080e)) (q (w 0x4422880a100be 0x1dec03683e500ae 0x94411880a502de 0x21b43a6889d0316) (w 0x14240108b270016 0x144c287850d056e 0x342038003003e 0x1b3427981608017)))))) (q (q (q (q (w 0xadc0058b570dd2 0x2e0068407003e 0x1f1424882450029 0xc1ef80791082) (w 0x3458780730042 0x126451a87a8801f 0x3c32d87c903ce 0x944118801108a2)) (q (w 0x1424593860b0ffe 0xc00f850f0c4a 0x9c039800d080e 0xe62007c61704be) (w 0x443b4845f08aa 0x2c9c08b80310002 0x58c4518407003e 0x60401082770052))) (q (q (w 0x1efc077889d092e 0x97c4364001801a 0x125c014821f0002 0x1efc13b80ef0302) (w 0x78c005800f113a 0x2400f850d0a26 0xc00684070042 0x1430b80070a12)) (q (w 0x177401587948003 0x8b4186841b0096 0xf7c57a849101d6 0xfcc42880b3025a) (w 0x91404f88e50862 0x20fc17888f300e6 0xc010800d0002 0x600280070a12)))) (q (w 0xf7c24884650981 0x1e5c016886712ee 0x27c122825f0bee 0x29cc5708b2f00e6) (w 0x1430b8001108e 0x142400680210006 0x80c0fe8043000e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  intro h20 h28 h31 h42 h44 h58 h59 h63 h64 h76 h92 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2516497 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4009,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1083 21),(R u44 (R u42 Z2130 42) 44),(R u121 Z3028 121)⟩,⟨⟨(R Z296 u69 69),Z4086,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 Z1427 92),(R u63 Z2390 63),Z3428⟩,⟨(R u92 (R u76 Z594 76) 92),(R u37 (R u1 Z1677 1) 37),Z2643,Z3758⟩,⟨(R u76 Z810 76),(R u101 Z1935 101),Z2806,Z3910⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4028 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1158 85),Z2222,(R u121 Z3137 121)⟩,⟨⟨Z353,Z4107,Z353,Z353⟩,(R u85 Z1482 85),(R Z2434 u127 127),Z3521⟩,⟨Z657,(R Z1760 u106 106),Z2674,Z3800⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1988 101),Z2863,Z3952⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4046,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1218,(R u101 Z2304 101),Z3210⟩,⟨⟨Z459,Z4135,Z459,Z459⟩,Z1519,(R Z2483 u108 108),Z3579⟩,⟨Z704,Z1813,Z2691,Z3858⟩,⟨Z967,Z2030,Z2910,Z3971⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4066,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1282,(R u42 Z2348 42),Z3321⟩,⟨⟨Z528,Z4155,Z528,Z528⟩,(R Z1602 u127 127),Z2586,Z3663⟩,⟨Z765,(R u101 Z1889 101),Z2766,Z3882⟩,⟨(R u21 Z1044 21),Z2055,(R u121 Z2937 121),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4013,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),(R u44 Z2175 44),(R u121 Z3041 121)⟩,⟨⟨Z309,Z4090,Z309,Z309⟩,(R u92 Z1433 92),(R u63 Z2399 63),Z3460⟩,⟨(R u92 (R u76 Z605 76) 92),(R u101 (R u65 Z1703 65) 101),Z2647,Z3775⟩,⟨(R u76 Z815 76),(R u101 Z1939 101),(R u63 Z2815 63),Z3915⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4032 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1168 85),(R u44 Z2228 44),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z403,Z4111,Z403,Z403⟩,Z1500,(R u44 Z2446 44),Z3540⟩,⟨(R Z668 u69 69),Z1782,Z2678,Z3820⟩,⟨Z901,(R u101 Z1998 101),(R Z2881 u64 64),Z3957⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4051,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1224,(R u101 Z2317 101),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R u42 Z478 42),Z4139,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1533,(R Z2487 u108 108),Z3602⟩,⟨Z721,Z1845,Z2696,Z3862⟩,⟨Z972,Z2043,(R u57 Z2925 57),Z3977⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4071,(R u76 Z182 76),(R u76 Z182 76)⟩,(R (R Z1312 u28 28) u58 58),Z2359,Z3326⟩,⟨⟨(R u76 Z539 76),Z4159,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1620,Z2590,Z3670⟩,⟨Z777,(R u101 Z1894 101),Z2776,Z3886⟩,⟨(R u85 Z1062 85),Z2061,(R u121 Z2941 121),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4019 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1112 85),Z2207,(R u92 Z3096 92)⟩,⟨⟨Z334,Z4096,Z334,Z334⟩,(R u92 Z1438 92),Z2409,Z3491⟩,⟨Z621,(R u42 Z1726 42),Z2653,Z3782⟩,⟨(R u76 Z822 76),(R u37 Z1960 37),Z2829,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4037,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,(R u44 (R u42 Z2235 42) 44),Z3199⟩,⟨⟨(R u1 Z408 1),Z4126,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1510,Z2465,Z3568⟩,⟨Z684,Z1798,Z2682,Z3827⟩,⟨Z924,Z2017,Z2887,Z3962⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4056,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1232,Z2329,Z3304⟩,⟨⟨(R u76 Z488 76),Z4145,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1544,Z2545,Z3616⟩,⟨Z725,(R Z1866 u108 108),(R u37 (R u21 Z2720 21) 37),Z3873⟩,⟨Z988,Z2047,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z186,Z4075,Z186,Z186⟩,Z1341,Z2371,Z3333⟩,⟨(R u76 Z547 76),(R (R Z1630 u31 31) u64 64),Z2598,Z3713⟩,⟨Z787,(R u101 (R Z1904 u69 69) 101),Z2791,(R Z3900 u20 20)⟩,⟨(R u85 Z1068 85),(R u57 (R u42 Z2074 42) 57),(R u121 Z2945 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4024 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1141 21),(R Z2218 u108 108),(R u57 Z3111 57)⟩,⟨⟨(R Z348 u69 69),Z4100,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1452 21),Z2417,Z3501⟩,⟨Z648,Z1751,Z2661,Z3789⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1972 37),(R Z2853 u127 127),Z3947⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4042,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1202,(R u37 Z2278 37),Z3206⟩,⟨⟨(R u65 Z443 65),Z4130,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1514,Z2475,Z3574⟩,⟨Z700,Z1808,Z2686,Z3833⟩,⟨Z954,Z2023,Z2906,Z3966⟩⟩,⟨⟨⟨Z174,Z4061,Z174,Z174⟩,(R u57 Z1248 57),(R u42 Z2340 42),Z3310⟩,⟨⟨(R u76 Z499 76),Z4150,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1548,(R Z2565 u58 58),Z3620⟩,⟨(R Z747 u31 31),(R u37 Z1873 37),(R u101 (R u85 Z2746 85) 101),Z3878⟩,⟨(R u92 Z1029 92),Z2051,(R u121 Z2933 121),Z3986⟩⟩,⟨⟨⟨Z284,Z4080,Z284,Z284⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2380 u106 106),Z3341⟩,⟨Z556,(R u92 Z1645 92),(R Z2616 u59 59),Z3746⟩,⟨(R u76 Z804 76),(R u37 Z1913 37),Z2797,Z3905⟩,⟨(R u21 Z1077 21),(R Z2112 u106 106),(R u121 Z2977 121),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4010,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1085 21),(R u44 (R u42 Z2132 42) 44),(R u121 Z3029 121)⟩,⟨⟨(R Z297 u69 69),Z4087,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u92 (R u76 Z1428 76) 92),(R u63 Z2392 63),Z3446⟩,⟨(R u76 Z596 76),(R u37 (R u1 Z1678 1) 37),Z2644,Z3762⟩,⟨Z812,(R u101 Z1936 101),(R u63 Z2811 63),Z3911⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4029 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1159 85),(R u44 (R u42 Z2224 42) 44),(R u121 Z3138 121)⟩,⟨⟨Z400,Z4108,Z400,Z400⟩,(R u85 Z1487 85),Z2435,Z3522⟩,⟨Z663,(R Z1762 u106 106),Z2675,Z3810⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1995 101),Z2866,Z3953⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4047,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1220,(R u101 Z2307 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z465,Z4136,Z465,Z465⟩,Z1520,(R Z2484 u108 108),Z3589⟩,⟨Z713,Z1814,Z2692,Z3859⟩,⟨Z968,Z2031,Z2911,Z3972⟩⟩,⟨⟨⟨Z179,Z4067,Z179,Z179⟩,Z1288,Z2349,Z3322⟩,⟨⟨Z529,Z4156,Z529,Z529⟩,(R Z1603 u127 127),Z2587,Z3665⟩,⟨Z772,(R u101 Z1890 101),Z2767,Z3883⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2056,(R u121 Z2938 121),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4014,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R u44 Z2177 44),Z3052⟩,⟨⟨Z331,Z4091,Z331,Z331⟩,(R u92 (R u76 Z1434 76) 92),(R u63 Z2401 63),Z3465⟩,⟨(R u92 (R u76 Z608 76) 92),(R u101 (R u65 Z1704 65) 101),Z2648,Z3776⟩,⟨(R u76 Z816 76),(R u101 Z1941 101),(R u63 Z2823 63),Z3940⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4034,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1169 85),(R u44 Z2229 44),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z404,Z4112,Z404,Z404⟩,Z1501,(R u44 Z2448 44),Z3563⟩,⟨(R Z669 u69 69),Z1787,Z2679,Z3823⟩,⟨Z903,(R u101 Z2000 101),(R Z2883 u64 64),Z3958⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4052,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1227,(R u101 Z2320 101),(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨⟨(R u42 Z479 42),Z4141,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1536,(R u57 Z2490 57),Z3613⟩,⟨Z722,Z1850,Z2700,Z3864⟩,⟨Z980,Z2044,(R u57 Z2926 57),Z3978⟩⟩,⟨⟨⟨Z183,Z4072,Z183,Z183⟩,(R (R Z1314 u28 28) u58 58),Z2365,Z3327⟩,⟨⟨(R u76 Z542 76),Z4162,(R u76 Z542 76),(R u76 Z542 76)⟩,(R (R Z1627 u28 28) u31 31),Z2591,Z3690⟩,⟨Z779,(R u101 Z1895 101),Z2777,Z3897⟩,⟨(R u85 Z1064 85),Z2064,(R u121 Z2942 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4020 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,Z2213,(R Z3099 u108 108)⟩,⟨⟨Z335,Z4097,Z335,Z335⟩,(R u92 (R u76 Z1439 76) 92),Z2412,Z3493⟩,⟨Z622,(R u42 Z1729 42),Z2655,Z3783⟩,⟨Z827,(R u37 Z1961 37),Z2838,Z3944⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4038,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1190,(R u44 (R u42 Z2237 42) 44),Z3200⟩,⟨⟨(R u1 Z411 1),Z4127,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1511,Z2469,Z3569⟩,⟨Z694,Z1799,Z2683,Z3829⟩,⟨Z925,Z2019,Z2888,(R Z3963 u20 20)⟩⟩,⟨⟨⟨Z139,Z4057,Z139,Z139⟩,(R u57 Z1239 57),(R u42 Z2330 42),Z3305⟩,⟨⟨Z491,Z4146,Z491,Z491⟩,Z1545,Z2554,Z3617⟩,⟨Z728,(R Z1868 u108 108),(R u101 (R u85 Z2736 85) 101),Z3874⟩,⟨(R u92 Z1020 92),Z2048,(R u121 Z2930 121),Z3983⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4076,(R u76 Z187 76),(R u76 Z187 76)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2375,Z3335⟩,⟨(R u76 Z548 76),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2601,Z3719⟩,⟨Z791,Z1905,Z2793,Z3901⟩,⟨(R u85 Z1069 85),(R u121 Z2102 121),(R u121 Z2973 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4025 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1142 21),(R Z2219 u108 108),(R u57 Z3112 57)⟩,⟨⟨(R Z349 u69 69),Z4104,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1470 u31 31),Z2421,Z3505⟩,⟨Z650,Z1754,Z2664,Z3792⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1985 101),(R Z2856 u127 127),Z3948⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1214,(R u37 Z2290 37),Z3207⟩,⟨⟨(R u65 Z449 65),Z4131,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1515,Z2476,Z3575⟩,⟨Z701,Z1809,Z2687,Z3835⟩,⟨Z956,Z2025,Z2907,Z3967⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4062,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u57 Z1251 57),(R u42 Z2341 42),(R Z3312 u127 127)⟩,⟨⟨(R Z510 u106 106),Z4151,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1596,(R Z2566 u58 58),Z3644⟩,⟨(R Z748 u31 31),(R u37 Z1875 37),Z2753,Z3879⟩,⟨(R u92 Z1032 92),Z2052,(R u121 Z2934 121),Z3987⟩⟩,⟨⟨⟨Z288,Z4083,Z288,Z288⟩,Z1393,(R Z2381 u106 106),Z3408⟩,⟨Z558,Z1659,(R Z2618 u59 59),Z3747⟩,⟨Z805,(R u101 Z1932 101),Z2802,Z3906⟩,⟨(R u21 Z1078 21),(R u44 (R u42 Z2118 42) 44),(R u121 Z2979 121),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4011,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1103 85),(R (R u42 Z2142 42) u58 58),(R u121 Z3039 121)⟩,⟨⟨(R Z298 u69 69),Z4088,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 (R u76 Z1430 76) 92),(R u63 Z2394 63),Z3449⟩,⟨(R u92 (R u76 Z597 76) 92),(R u101 (R u65 Z1692 65) 101),Z2645,Z3763⟩,⟨Z813,(R u101 Z1937 101),Z2812,Z3913⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4030 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),(R u44 (R u42 Z2225 42) 44),Z3158⟩,⟨⟨Z401,Z4109,Z401,Z401⟩,(R u85 Z1490 85),(R u44 Z2436 44),Z3524⟩,⟨(R Z665 u69 69),(R Z1763 u106 106),Z2676,Z3816⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1996 101),Z2875,Z3954⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1221,(R u101 Z2311 101),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R u42 Z469 42),Z4137,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1525,Z2485,Z3591⟩,⟨Z719,Z1817,Z2693,Z3860⟩,⟨Z969,Z2033,(R u57 Z2923 57),Z3973⟩⟩,⟨⟨⟨Z180,Z4069,Z180,Z180⟩,(R (R Z1310 u28 28) u58 58),Z2353,Z3323⟩,⟨⟨Z531,Z4157,Z531,Z531⟩,(R Z1604 u127 127),Z2588,Z3666⟩,⟨Z773,(R u101 Z1891 101),Z2768,Z3884⟩,⟨(R u85 Z1060 85),Z2057,(R u121 Z2939 121),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4017 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1109 85),(R u44 Z2179 44),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z332,Z4092,Z332,Z332⟩,(R u92 (R u76 Z1436 76) 92),(R u63 Z2402 63),Z3467⟩,⟨(R (R u76 Z613 76) u108 108),Z1712,Z2649,Z3778⟩,⟨Z818,Z1957,(R u63 Z2824 63),Z3941⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4035,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1171 85),(R u44 Z2231 44),(R Z3182 u64 64)⟩,⟨⟨Z405,Z4124,Z405,Z405⟩,Z1504,(R Z2459 u64 64),Z3564⟩,⟨(R Z670 u69 69),Z1796,Z2680,Z3825⟩,⟨(R Z906 u20 20),Z2009,(R Z2884 u64 64),Z3959⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4053,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1229,(R u101 Z2322 101),Z3301⟩,⟨⟨(R Z480 u12 12),Z4143,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1541,(R u121 Z2516 121),Z3614⟩,⟨Z723,Z1851,(R u37 (R u21 Z2710 21) 37),Z3866⟩,⟨Z982,Z2045,(R u57 Z2927 57),Z3979⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4073,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u92 Z1325 92),Z2369,Z3328⟩,⟨⟨(R u76 Z543 76),Z4163,(R u76 Z543 76),(R u76 Z543 76)⟩,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2593,Z3708⟩,⟨Z780,(R u101 Z1898 101),Z2778,Z3898⟩,⟨(R u85 Z1065 85),(R u57 (R u42 Z2067 42) 57),(R u121 Z2943 121),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4021 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1130 21),Z2214,Z3105⟩,⟨⟨Z343,Z4098,Z343,Z343⟩,(R u92 (R u76 Z1440 76) 92),Z2413,Z3495⟩,⟨(R Z643 u5 5),(R u42 Z1732 42),Z2658,Z3784⟩,⟨Z830,(R u37 Z1969 37),Z2839,Z3945⟩⟩,⟨⟨⟨Z87,Z4040,Z87,Z87⟩,Z1191,(R u44 Z2240 44),Z3204⟩,⟨⟨Z429,Z4128,Z429,Z429⟩,Z1512,Z2470,Z3570⟩,⟨Z697,Z1800,Z2684,Z3830⟩,⟨Z930,Z2020,Z2893,Z3964⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4058,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u57 Z1242 57),(R u42 Z2335 42),Z3306⟩,⟨⟨(R u76 Z496 76),Z4148,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1546,(R Z2562 u58 58),Z3618⟩,⟨Z731,(R Z1869 u108 108),(R u101 (R u85 Z2742 85) 101),Z3875⟩,⟨(R u92 Z1023 92),Z2049,(R u121 Z2931 121),Z3984⟩⟩,⟨⟨⟨Z261,Z4077,Z261,Z261⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2376 u106 106),Z3337⟩,⟨Z551,(R (R Z1632 u28 28) u64 64),Z2607,Z3722⟩,⟨Z793,(R u37 Z1907 37),Z2794,Z3902⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2106 121),(R u121 Z2974 121),Z4002⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4026 u20 20),Z35,Z35⟩,(R Z1154 u31 31),(R Z2220 u108 108),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z350 u69 69),Z4105,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1475 85),Z2426,Z3517⟩,⟨Z651,Z1757,(R Z2672 u20 20),Z3797⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1986 101),(R Z2858 u127 127),Z3949⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1215,(R u37 Z2291 37),Z3208⟩,⟨⟨(R u65 Z450 65),Z4133,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1516,Z2477,Z3577⟩,⟨Z702,Z1810,Z2689,Z3837⟩,⟨(R Z957 u20 20),Z2026,Z2908,Z3968⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4063,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u121 Z1271 121),(R u42 Z2342 42),(R Z3314 u127 127)⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,Z1600,Z2568,Z3645⟩,⟨Z751,(R u37 Z1879 37),Z2764,Z3880⟩,⟨(R u92 Z1033 92),Z2053,(R u121 Z2935 121),Z3988⟩⟩,⟨⟨⟨Z291,Z4084,Z291,Z291⟩,(R u92 (R u76 Z1423 76) 92),Z2382,Z3412⟩,⟨Z564,(R u37 (R u1 Z1666 1) 37),Z2641,Z3752⟩,⟨Z807,(R u101 Z1933 101),Z2803,Z3908⟩,⟨(R u21 Z1080 21),(R u44 (R u42 Z2121 42) 44),(R u121 Z2981 121),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4012,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1106 85),Z2170,(R u121 Z3040 121)⟩,⟨⟨Z305,Z4089,Z305,Z305⟩,(R u92 (R u76 Z1432 76) 92),(R u63 Z2398 63),Z3456⟩,⟨(R u92 (R u76 Z599 76) 92),(R u101 (R u65 Z1698 65) 101),Z2646,Z3764⟩,⟨(R u76 Z814 76),(R u101 Z1938 101),(R u63 Z2814 63),Z3914⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4031 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),(R u44 (R u42 Z2226 42) 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z402,Z4110,Z402,Z402⟩,(R u85 Z1493 85),Z2437,Z3525⟩,⟨(R Z666 u69 69),Z1765,Z2677,Z3817⟩,⟨Z883,(R u101 Z1997 101),(R Z2880 u64 64),Z3956⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4050,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1223,(R u101 Z2313 101),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z476,Z4138,Z476,Z476⟩,Z1530,(R Z2486 u108 108),Z3596⟩,⟨Z720,Z1818,Z2695,Z3861⟩,⟨Z971,Z2042,(R u57 Z2924 57),Z3974⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4070,(R u76 Z181 76),(R u76 Z181 76)⟩,(R (R Z1311 u28 28) u58 58),Z2358,Z3325⟩,⟨⟨(R Z534 u12 12),Z4158,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1606,Z2589,Z3668⟩,⟨Z775,(R u101 Z1892 101),Z2771,Z3885⟩,⟨(R u85 Z1061 85),Z2060,(R u121 Z2940 121),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4018 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1111 85),(R Z2196 u59 59),(R u92 Z3091 92)⟩,⟨⟨Z333,Z4095,Z333,Z333⟩,(R u92 (R u76 Z1437 76) 92),Z2404,Z3488⟩,⟨Z618,Z1724,Z2652,Z3780⟩,⟨(R u76 Z821 76),Z1958,(R u63 Z2826 63),Z3942⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4036,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1180,(R u44 (R u42 Z2234 42) 44),(R Z3183 u58 58)⟩,⟨⟨Z406,Z4125,Z406,Z406⟩,Z1507,Z2464,Z3566⟩,⟨Z671,Z1797,Z2681,Z3826⟩,⟨Z922,Z2011,(R Z2885 u64 64),Z3961⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4055,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1230,Z2325,Z3302⟩,⟨⟨(R u76 Z486 76),Z4144,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1542,Z2541,Z3615⟩,⟨Z724,(R Z1865 u108 108),(R u37 (R u21 Z2716 21) 37),Z3868⟩,⟨Z983,Z2046,(R u57 Z2928 57),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4074,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1339,Z2370,Z3331⟩,⟨⟨(R u76 Z545 76),Z4165,(R u76 Z545 76),(R u76 Z545 76)⟩,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2594,Z3710⟩,⟨Z785,(R u101 Z1901 101),Z2790,Z3899⟩,⟨(R u85 Z1066 85),(R u57 (R u42 Z2070 42) 57),(R u121 Z2944 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4022 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),(R Z2217 u108 108),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z347 u69 69),Z4099,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u92 Z1442 92),Z2415,Z3500⟩,⟨Z645,Z1750,Z2659,Z3787⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1970 37),Z2842,Z3946⟩⟩,⟨⟨⟨Z88,Z4041,Z88,Z88⟩,Z1197,Z2276,Z3205⟩,⟨⟨(R u65 Z437 65),Z4129,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1513,Z2471,Z3572⟩,⟨Z698,Z1801,Z2685,Z3832⟩,⟨Z936,Z2022,Z2897,Z3965⟩⟩,⟨⟨⟨Z173,Z4060,Z173,Z173⟩,(R u57 Z1245 57),Z2339,Z3307⟩,⟨⟨(R u76 Z497 76),Z4149,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1547,(R Z2563 u58 58),Z3619⟩,⟨(R Z745 u31 31),(R Z1870 u108 108),(R u101 (R u85 Z2745 85) 101),Z3876⟩,⟨(R u92 Z1024 92),Z2050,(R u121 Z2932 121),Z3985⟩⟩,⟨⟨⟨Z262,Z4079,Z262,Z262⟩,(R (R Z1365 u28 28) u59 59),(R Z2378 u106 106),Z3339⟩,⟨Z554,(R u92 Z1644 92),(R Z2615 u59 59),Z3735⟩,⟨Z797,(R u37 Z1908 37),Z2796,Z3904⟩,⟨Z1076,(R u121 Z2109 121),(R u121 Z2976 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4027 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1157 85),(R Z2221 u108 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z352 u69 69),Z4106,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1481 85),(R Z2432 u127 127),Z3519⟩,⟨Z654,(R Z1759 u106 106),(R Z2673 u20 20),Z3799⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1987 101),Z2859,Z3951⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4045,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1217,Z2299,Z3209⟩,⟨⟨Z455,Z4134,Z455,Z455⟩,Z1518,(R Z2482 u108 108),Z3578⟩,⟨Z703,Z1811,Z2690,Z3854⟩,⟨(R Z959 u20 20),Z2028,Z2909,Z3969⟩⟩,⟨⟨⟨Z177,Z4065,Z177,Z177⟩,(R u121 Z1280 121),(R u42 Z2346 42),(R Z3315 u127 127)⟩,⟨⟨Z524,Z4154,Z524,Z524⟩,(R Z1601 u127 127),Z2573,Z3649⟩,⟨Z761,(R u37 (R Z1888 u5 5) 37),Z2765,Z3881⟩,⟨Z1038,Z2054,(R u121 Z2936 121),Z3989⟩⟩,⟨⟨⟨Z293,Z4085,Z293,Z293⟩,(R u92 (R u76 Z1426 76) 92),(R u63 Z2385 63),Z3427⟩,⟨(R u76 Z592 76),(R u37 (R u1 Z1672 1) 37),Z2642,Z3756⟩,⟨(R u76 Z808 76),(R u101 Z1934 101),Z2804,Z3909⟩,⟨(R u21 Z1081 21),(R u44 (R u42 Z2128 42) 44),(R u121 Z3027 121),Z4008⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

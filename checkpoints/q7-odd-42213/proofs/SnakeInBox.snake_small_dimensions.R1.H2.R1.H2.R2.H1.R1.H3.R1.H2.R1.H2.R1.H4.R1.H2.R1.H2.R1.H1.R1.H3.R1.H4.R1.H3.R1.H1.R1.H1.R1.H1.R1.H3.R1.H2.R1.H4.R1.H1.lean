import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2601695 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 11274616867) (lf 286725) (lf 286725)) (lf 99517413531813) (lf 647245) (lf 991317)) (node (node (lf 92918464454789) (lf 12214689846) (lf 92918464454789) (lf 92918464454789)) (lf 11879686309) (lf 123709085573265) (lf 3482023)) (node (node (lf 86321931657363) (lf 139653412798566) (lf 86321931657363) (lf 86321931657363)) (lf 846777897163456660) (lf 139103322218709) (lf 3359055)) (node (lf 102815008776339) (lf 140200551866527) (lf 1974503) (lf 123154966773776))) (node (node (node (lf 2483101701) (lf 15033720928) (lf 2483101701) (lf 2483101701)) (lf 56628540137479) (lf 7315497029) (lf 141304224768237)) (node (node (lf 95118293049477) (lf 1597547) (lf 95118293049477) (lf 95118293049477)) (lf 11879702671) (lf 14698602707) (lf 3309861)) (node (lf 6641530511650192507012) (lf 855784546461073558) (lf 69825498701855) (lf 3359079)) (node (lf 121508719730829) (lf 1630403) (lf 1925347) (lf 13087473688))) (node (node (node (lf 1105927) (lf 11274838056) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 6376005711) (lf 210015244632158)) (node (node (lf 5435957257) (lf 131954818023496) (lf 5435957257) (lf 5435957257)) (lf 7583703081) (lf 188022797295686) (lf 3391797)) (node (lf 100615985504407) (lf 16845856923) (lf 140202699579599) (lf 3506545)) (node (lf 999903581552459926) (lf 14295801989) (lf 69826572574767) (lf 98966515908636))) (node (node (node (lf 40134925950983) (lf 117659824472116) (lf 40134925950983) (lf 40134925950983)) (lf 10994736881380318609442) (lf 1712209) (lf 141304359002337)) (node (node (lf 14161191059) (lf 15772336214) (lf 14161191059) (lf 14161191059)) (lf 12550856883) (lf 16846151899) (lf 3178821)) (node (lf 1677910025) (lf 139100905971869) (lf 1941701) (lf 3473791)) (node (lf 6509797393) (lf 127007486173319) (lf 1974385) (lf 92369580261406)))) (node (node (node (node (lf 1106053) (lf 12214255651) (lf 1106053) (lf 1106053)) (lf 12148088997) (lf 1679555) (lf 696373)) (node (node (lf 92919001391241) (lf 138550679928886) (lf 92919001391241) (lf 92919001391241)) (lf 12684992677) (lf 132506252353741) (lf 3178761)) (node (node (lf 117108525670547) (lf 1925240) (lf 117108525670547) (lf 117108525670547)) (lf 170428463505430) (lf 139103322218653) (lf 3359063)) (node (lf 981886983952629915) (lf 140200551768223) (lf 16175128745) (lf 131951059927056))) (node (node (node (lf 4630814725) (lf 1335403) (lf 4630814725) (lf 4630814725)) (lf 96218610196615) (lf 14832771277) (lf 139105067180221)) (node (node (lf 918828891648401540) (lf 983107) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 6241820741) (lf 3326247)) (node (lf 30238650343447) (lf 101716973658265) (lf 123710025195735) (lf 3539303)) (node (lf 990895282651873420) (lf 46734412161093) (lf 16980517101) (lf 123155503644696))) (node (node (node (lf 9597689991) (lf 117659019165736) (lf 9597689991) (lf 9597689991)) (lf 1333091880732508168) (lf 100949364644900102929432590) (lf 1720444884026638398)) (node (node (lf 792713258540826760) (lf 117661971955796) (lf 792713258540826760) (lf 792713258540826760)) (lf 132503030849681) (lf 1540282755446259734) (lf 3424567)) (node (lf 118209782161559) (lf 4094124061) (lf 9371954918371161194702) (lf 3424633)) (node (lf 2080612377) (lf 56630687899719) (lf 140203907735783) (lf 109961632350236))) (node (node (node (lf 40133852274697) (lf 15772057652) (lf 40133852274697) (lf 40133852274697)) (lf 1925293) (lf 53331750395977) (lf 141304291885280)) (node (node (lf 12013756563) (lf 139652339056726) (lf 12013756563) (lf 12013756563)) (lf 33538661720085) (lf 9224371956933029675162) (lf 3375433)) (node (lf 101715094446217) (lf 1135011022429847708) (lf 129757540286628) (lf 85771570872336)) (node (lf 794641) (lf 8486430125394151096454) (lf 1657386792527724592) (lf 13087522846)))) (node (node (node (node (lf 1204359) (lf 1597603) (lf 1204359) (lf 1204359)) (lf 11611185285) (lf 1794255) (lf 16980598971)) (node (node (lf 7379454317793767399558) (lf 14227767363) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 15906349229) (lf 123709085524113) (lf 3178773)) (node (node (lf 117108525703317) (lf 17047576702) (lf 117108525703317) (lf 117108525703317)) (lf 105015777091751) (lf 139103053652125) (lf 3539287)) (node (lf 4093878299) (lf 516157) (lf 1646761) (lf 85772107743256))) (node (node (node (lf 13221568645) (lf 983075) (lf 13221568645) (lf 13221568645)) (lf 127004935774343) (lf 15906480325) (lf 139104127525053)) (node (node (lf 96217938927759) (lf 17046683715) (lf 96217938927759) (lf 96217938927759)) (lf 8781505959783715618958) (lf 121510330671253) (lf 3457321)) (node (lf 47832446984211) (lf 4228358203) (lf 140202833862871) (lf 3244399)) (node (lf 87421577519247) (lf 13758963909) (lf 16980484269) (lf 131951596797976))) (node (node (node (lf 10134610055) (lf 11275272232) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 14027448463) (lf 140204578824415)) (node (node (lf 936845489248256136) (lf 15772319828) (lf 936845489248256136) (lf 936845489248256136)) (lf 797232803100295312) (lf 122060220711062) (lf 3277117)) (node (lf 100615985488007) (lf 4094009373) (lf 141302345474257) (lf 3539321)) (node (lf 6509813785) (lf 98531217785703672605851654) (lf 140203907735727) (lf 126454307012636))) (node (node (node (lf 79791760533807327459983364) (lf 139650057355316) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1532067) (lf 53331750363153) (lf 3187075)) (node (node (lf 29138736029715) (lf 131956428636256) (lf 29138736029715) (lf 29138736029715)) (lf 103916265447589) (lf 105181121517887267174711324) (lf 3490121)) (node (lf 828746454143238280) (lf 4228309023) (lf 196819964190758) (lf 92368640737296)) (node (lf 319523) (lf 40136939708425) (lf 2056419) (lf 123155906297886)))) (node (node (node (node (lf 1597587) (lf 14228414548) (lf 1597587) (lf 1597587)) (lf 30239724216359) (lf 5436448837) (lf 9372081034554964132026)) (node (node (lf 112709673787525) (lf 15033172035) (lf 112709673787525) (lf 112709673787525)) (lf 7449468967) (lf 8855378520966094717072) (lf 3490073)) (node (node (lf 99516339626117) (lf 16912449656) (lf 99516339626117) (lf 99516339626117)) (lf 855785096552530086) (lf 53332690034775) (lf 3318163)) (node (lf 103914386186381) (lf 1597507) (lf 893035) (lf 92369177608216))) (node (node (node (lf 11074183301) (lf 17046683683) (lf 11074183301) (lf 11074183301)) (lf 127005875298439) (lf 15906480269) (lf 1139548160517701820)) (node (node (lf 113810124955783) (lf 123158724870216) (lf 113810124955783) (lf 113810124955783)) (lf 7583703087) (lf 990909030104334484) (lf 3260715)) (node (lf 87421443301523) (lf 16845873339) (lf 140202833862815) (lf 3375473)) (node (lf 122608365592731) (lf 13490495621) (lf 1957999) (lf 86871887822876))) (node (node (node (lf 13355901063) (lf 12080144436) (lf 13355901063) (lf 13355901063)) (lf 6789194545579406164104) (lf 16040845519) (lf 1153061709118423230)) (node (node (lf 1234000593027235859) (lf 139652204838996) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1080961228892078224) (lf 1558297154291458074) (lf 3408193)) (node (lf 7895918115861830975622) (lf 139100906021045) (lf 1153045214564942032) (lf 3359103)) (node (lf 1946361873) (lf 118210990497927) (lf 131407143362735) (lf 138548935098396))) (node (node (node (lf 92919001325703) (lf 116560447045686) (lf 92919001325703) (lf 92919001325703)) (lf 7315267629) (lf 123709085573321) (lf 3293443)) (node (node (lf 29138736029701) (lf 15772467302) (lf 29138736029701) (lf 29138736029701)) (lf 846777897163571364) (lf 139103053766869) (lf 3244363)) (node (lf 87421711769747) (lf 69823216672799) (lf 16040911015) (lf 13087408144)) (node (lf 1859747) (lf 1477224663142154248) (lf 1859763) (lf 131951999451166))))) (node (node (node (node (node (lf 155655) (lf 11275624488) (lf 155655) (lf 155655)) (lf 95119098552453) (lf 745551) (lf 991285)) (node (node (lf 110510650499205) (lf 15772074038) (lf 110510650499205) (lf 110510650499205)) (lf 12685025453) (lf 132505178595473) (lf 3514795)) (node (node (lf 99516071190675) (lf 16107044971) (lf 99516071190675) (lf 99516071190675)) (lf 1499191) (lf 123709890928797) (lf 3178833)) (node (lf 120407194820755) (lf 105015642808479) (lf 1892553) (lf 126453501706256))) (node (node (node (lf 4630585349) (lf 15435874339) (lf 4630585349) (lf 4630585349)) (lf 88859811084653856798556166) (lf 7315628109) (lf 141304224768221)) (node (node (lf 112710479093893) (lf 1925315) (lf 112710479093893) (lf 112710479093893)) (lf 16040468655) (lf 14430134419) (lf 3162407)) (node (lf 7822122132367603810436) (lf 101717107974313) (lf 69825364451415) (lf 3424615)) (node (lf 846763051944411276) (lf 1728707) (lf 2056427) (lf 109961363914776))) (node (node (node (lf 2617319431) (lf 13087604776) (lf 2617319431) (lf 2617319431)) (lf 10920688686960707141640) (lf 7449731143) (lf 210015244632126)) (node (node (lf 79724190736521) (lf 13422755912) (lf 79724190736521) (lf 79724190736521)) (lf 62125695639569) (lf 188022797295638) (lf 3522869)) (node (lf 118208171548823) (lf 9224227824150620029082) (lf 122609976598687) (lf 3539313)) (node (lf 999903581552459918) (lf 7822338331541218279556) (lf 110620845065368920025317422) (lf 100066027552796))) (node (node (node (lf 40133852209157) (lf 123157382692916) (lf 40133852209157) (lf 40133852209157)) (lf 1433773) (lf 53331750412361) (lf 141304358904033)) (node (node (lf 10403111059) (lf 131955757547606) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 14967070875) (lf 3293509)) (node (lf 1677893641) (lf 139100905906333) (lf 1941669) (lf 3506559)) (node (lf 794653) (lf 127008023044231) (lf 1657386792662171728) (lf 98966650126366)))) (node (node (node (node (lf 1204357) (lf 12215148598) (lf 1204357) (lf 1204357)) (lf 11342749829) (lf 1794253) (lf 3080313)) (node (node (lf 110511187435657) (lf 139650191573046) (lf 110511187435657) (lf 110511187435657)) (lf 11611185293) (lf 123709085556881) (lf 3211529)) (node (node (lf 117110136283283) (lf 16912449643) (lf 117110136283283) (lf 117110136283283)) (lf 170427993604118) (lf 139103053717709) (lf 3424599)) (node (lf 981886983818403986) (lf 860289795624386718) (lf 15503794345) (lf 9664659472))) (node (node (node (lf 9463472261) (lf 1925283) (lf 9463472261) (lf 9463472261)) (lf 127005338443943) (lf 15906513101) (lf 141304224653533)) (node (node (lf 918828892453707908) (lf 1597560) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226767) (lf 1531274456545656852) (lf 3375401)) (node (lf 47830836387863) (lf 101717040857256) (lf 140202833862875) (lf 3195245)) (node (lf 990895282651824268) (lf 46734143692805) (lf 139104396091597) (lf 126454038577176))) (node (node (node (lf 10134560903) (lf 123156577386536) (lf 10134560903) (lf 10134560903)) (lf 1333091880732491784) (lf 14027448519) (lf 141304358985967)) (node (node (lf 936828446616682632) (lf 123159530176596) (lf 936828446616682632) (lf 936828446616682632)) (lf 97318390276241) (lf 122060220809414) (lf 3473719)) (node (lf 100615985488019) (lf 4094074925) (lf 1843297) (lf 3449251)) (node (lf 253981) (lf 47833655336967) (lf 132507192058063) (lf 116558702215196))) (node (node (node (lf 40134926016521) (lf 131953475846196) (lf 40134926016521) (lf 40134926016521)) (lf 1433763) (lf 62127843418185) (lf 141304291786976)) (node (node (lf 14161240211) (lf 126458870415456) (lf 14161240211) (lf 14161240211)) (lf 1387141674136010772) (lf 1810525) (lf 3408201)) (node (lf 828746454143238280) (lf 1564735) (lf 1892455) (lf 86871082516496)) (node (lf 10625756948515482959888) (lf 8486466154191170060422) (lf 17248952529) (lf 109961766567966)))) (node (node (node (node (lf 1335431) (lf 13422362659) (lf 1335431) (lf 1335431)) (lf 12148056197) (lf 1925327) (lf 17114816731)) (node (node (lf 7379454317793767399556) (lf 14228676692) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 15906218125) (lf 132505178546321) (lf 3326229)) (node (node (lf 99516071190661) (lf 16107110512) (lf 99516071190661) (lf 99516071190661)) (lf 105015777091735) (lf 8265136760400524181660) (lf 3391835)) (node (lf 4093878293) (lf 516145) (lf 16174882985) (lf 86871619387416))) (node (node (node (lf 10000375941) (lf 1335416) (lf 10000375941) (lf 10000375941)) (lf 100617059360903) (lf 13758931085) (lf 1153060609606910172)) (node (node (lf 113810124972175) (lf 17047249022) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 120960574963908) (lf 3506473)) (node (lf 47832447049751) (lf 4094124059) (lf 123710025162911) (lf 3285391)) (node (lf 105014032031895) (lf 112713432342661) (lf 15906480301) (lf 10201530392))) (node (node (node (lf 11208351879) (lf 138549740404776) (lf 11208351879) (lf 11208351879)) (lf 11879653541) (lf 14966972615) (lf 140203773386943)) (node (node (lf 936845489248239752) (lf 131955623329876) (lf 936845489248239752) (lf 936845489248239752)) (lf 1080961229026328744) (lf 999917328870719638) (lf 3326271)) (node (lf 118208171532423) (lf 8389107741) (lf 1153045214564942032) (lf 3187075)) (node (lf 253969) (lf 118211393167559) (lf 132507191861423) (lf 15771861020))) (node (node (node (lf 84122371432583) (lf 12214362166) (lf 84122371432583) (lf 84122371432583)) (lf 1925307) (lf 62127843385361) (lf 3195139)) (node (node (lf 46731190509587) (lf 15033368672) (lf 46731190509587) (lf 46731190509587)) (lf 103916265447573) (lf 123709890978005) (lf 3539273)) (node (lf 101165338640520) (lf 8523341879) (lf 196819494158374) (lf 98965710602256)) (node (lf 1351843) (lf 44535120453641) (lf 2056403) (lf 126454441230366)))) (node (node (node (node (lf 873787397950718084) (lf 14362001443) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239321546759) (lf 6241787981) (lf 2072701)) (node (node (lf 95118293082253) (lf 15033983072) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 14430150867) (lf 3522841)) (node (node (lf 117108525670533) (lf 17046683768) (lf 117108525670533) (lf 117108525670533)) (lf 855785096552530070) (lf 53332690001999) (lf 3375457)) (node (lf 121506572230797) (lf 565315) (lf 909419) (lf 98966247473176))) (node (node (node (lf 13221666949) (lf 17046986878) (lf 13221666949) (lf 13221666949)) (lf 8486322024707362447522) (lf 8707854109071898083468) (lf 1153060608667254972)) (node (node (lf 113811198828687) (lf 126457259802696) (lf 113811198828687) (lf 113811198828687)) (lf 3288703017) (lf 120960574849172) (lf 3309867)) (node (lf 100615582834835) (lf 12819325083) (lf 140202699612375) (lf 3441009)) (node (lf 105014031999119) (lf 14295867589) (lf 69826572574823) (lf 10469269532))) (node (node (node (lf 13356032135) (lf 13087703092) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 14966972559) (lf 1153061708313116862)) (node (node (lf 10134659219) (lf 123159664394326) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 14967087323) (lf 3440961)) (node (lf 7896026202252887867526) (lf 139100906021021) (lf 140752589668560) (lf 3383707)) (node (lf 237593) (lf 127007083520135) (lf 140203773255855) (lf 139648446742556))) (node (node (node (lf 110511187370119) (lf 117659958689846) (lf 110511187370119) (lf 110511187370119)) (lf 4094009381) (lf 132505178595529) (lf 3326211)) (node (node (lf 46732801155093) (lf 131956831289446) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163571348) (lf 121510733455517) (lf 3260747)) (node (lf 102815008792731) (lf 96114251522628260181950494) (lf 15503777959) (lf 109960827043856)) (node (lf 1351717) (lf 1477224663142137864) (lf 1728691) (lf 10604183582))))) (node (node (node (node (node (lf 286727) (lf 12080021539) (lf 286727) (lf 286727)) (lf 11611218085) (lf 12175328519692063703106) (lf 1024085)) (node (node (lf 92919001325701) (lf 131953610063926) (lf 92919001325701) (lf 92919001325701)) (lf 11879686285) (lf 123709085556937) (lf 3547567)) (node (node (lf 117108257235091) (lf 16108052592) (lf 117108257235091) (lf 117108257235091)) (lf 34638307581975) (lf 139103322218701) (lf 3211601)) (node (lf 120409073901723) (lf 140200551833775) (lf 1892521) (lf 9664552976))) (node (node (node (lf 2483200005) (lf 15436374118) (lf 2483200005) (lf 2483200005)) (lf 88859811120685952352403462) (lf 6241755149) (lf 141304224768189)) (node (node (lf 112711552966797) (lf 16107044931) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 8043744303020015894674) (lf 3211559)) (node (lf 1237015) (lf 101717107974297) (lf 69825364418639) (lf 3457383)) (node (lf 990878240020267148) (lf 1859779) (lf 1941613) (lf 116558433779736))) (node (node (node (lf 2617434119) (lf 109962437656616) (lf 2617434119) (lf 2617434119)) (lf 1333091880732508196) (lf 5302181903) (lf 210015244501054)) (node (node (lf 114908697043081) (lf 138551887888456) (lf 114908697043081) (lf 114908697043081)) (lf 7583703057) (lf 188022327394326) (lf 3359031)) (node (lf 100615582834823) (lf 1548349) (lf 140202699579551) (lf 3252619)) (node (lf 999903581552427150) (lf 1630279) (lf 110621361578709332567638062) (lf 10469531676))) (node (node (node (lf 40134925950981) (lf 126455917625396) (lf 40134925950981) (lf 40134925950981)) (lf 1417379) (lf 62127843434569) (lf 141304224686305)) (node (node (lf 12013723795) (lf 14362280022) (lf 12013723795) (lf 12013723795)) (lf 6863008549520194945170) (lf 14698569883) (lf 3342661)) (node (lf 1261021641035644936) (lf 851282596235411612) (lf 1613989) (lf 3539327)) (node (lf 204817) (lf 8486466157489772093634) (lf 1657386792662171696) (lf 100066161770526)))) (node (node (node (node (lf 1335429) (lf 1597475) (lf 1335429) (lf 1335429)) (lf 99517413499013) (lf 1925325) (lf 17114833147)) (node (node (lf 110512261243017) (lf 13422362691) (lf 110512261243017) (lf 110512261243017)) (lf 15906218149) (lf 132505178579089) (lf 3326217)) (node (node (lf 86321931657349) (lf 16913358972) (lf 86321931657349) (lf 86321931657349)) (lf 1396149973036613654) (lf 121510330736797) (lf 3473751)) (node (lf 981886983952621714) (lf 1144019321196298414) (lf 1974473) (lf 138548129792016))) (node (node (node (lf 10000343173) (lf 16107044899) (lf 10000343173) (lf 10000343173)) (lf 100616656707719) (lf 14027432077) (lf 141304224653501)) (node (node (lf 87420906365063) (lf 16912449603) (lf 87420906365063) (lf 87420906365063)) (lf 16040583343) (lf 121510330785941) (lf 3408169)) (node (lf 47830433718279) (lf 101717040758936) (lf 123710025195679) (lf 3309933)) (node (lf 1302559) (lf 11953868503918561476612) (lf 139104396091565) (lf 10201423896))) (node (node (node (lf 11208302727) (lf 126455112319016) (lf 11208302727) (lf 11208302727)) (lf 101716705222823) (lf 14966989007) (lf 141304358985919)) (node (node (lf 7674638247921714299016) (lf 126458065109076) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833297) (lf 122060220809366) (lf 3506487)) (node (lf 118208171532435) (lf 4094074909) (lf 6510338129) (lf 3473785)) (node (lf 6509813789) (lf 56630687948871) (lf 132507192058031) (lf 117658213859356))) (node (node (node (lf 40134926082057) (lf 12080578612) (lf 40134926082057) (lf 40134926082057)) (lf 1532079) (lf 62128917192781) (lf 141304157569248)) (node (node (lf 7748434236364146507923) (lf 15033262176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996995749) (lf 53332555767837) (lf 3424585)) (node (lf 84122707067016) (lf 4228341815) (lf 61029808136231) (lf 9663963152)) (node (lf 1335331) (lf 8486466157489704943750) (lf 17248952497) (lf 116558836432926)))) (node (node (node (node (lf 1597575) (lf 13423108168) (lf 1597575) (lf 1597575)) (lf 6641602578041397330052) (lf 1794243) (lf 17114816699)) (node (node (lf 86321394720901) (lf 14362001475) (lf 86321394720901) (lf 86321394720901)) (lf 8707709976289488437388) (lf 132506252353681) (lf 3211543)) (node (node (lf 117108257235077) (lf 138554572243056) (lf 117108257235077) (lf 117108257235077)) (lf 101717107859607) (lf 9298167940976811278492) (lf 3440987)) (node (lf 6241624093) (lf 499761) (lf 131956832010408) (lf 10200834072))) (node (node (node (lf 11074117765) (lf 16912449571) (lf 11074117765) (lf 11074117765)) (lf 127005875364007) (lf 15906611405) (lf 1153060609606910140)) (node (node (lf 113811198713999) (lf 116561655005256) (lf 113811198713999) (lf 113811198713999)) (lf 3288719401) (lf 120960574963860) (lf 3522857)) (node (lf 47832446984199) (lf 12819341499) (lf 140202833862863) (lf 3309935)) (node (lf 122606218076311) (lf 14295834821) (lf 139104127393965) (lf 138548666662936))) (node (node (node (lf 13355835527) (lf 139649252048936) (lf 13355835527) (lf 13355835527)) (lf 12416589993) (lf 16040714439) (lf 1153061709118554334)) (node (node (lf 1204243) (lf 14228062292) (lf 1204243) (lf 1204243)) (lf 1080961229026328720) (lf 1794139) (lf 3350935)) (node (lf 118209782210711) (lf 95509714816837451367415836) (lf 123709958095056) (lf 3219847)) (node (lf 6509813777) (lf 127007486189767) (lf 140203773452495) (lf 131951865233436))) (node (node (node (lf 92918464454791) (lf 13087719478) (lf 92918464454791) (lf 92918464454791)) (lf 1053944579064430754) (lf 62128917192721) (lf 3227907)) (node (node (lf 29139004497941) (lf 138553498501216) (lf 29139004497941) (lf 29139004497941)) (lf 101716973625493) (lf 139103322218715) (lf 3162443)) (node (lf 101165338624136) (lf 8523341871) (lf 1612349146650951718) (lf 100065222246416)) (node (lf 1368227) (lf 1477224663142154308) (lf 2056371) (lf 10604077086)))) (node (node (node (node (lf 1089541) (lf 14362632278) (lf 1089541) (lf 1089541)) (lf 56628540153895) (lf 7315529805) (lf 8389500989)) (node (node (lf 112710479126669) (lf 15436636262) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 14698586323) (lf 3277083)) (node (node (lf 117110136348821) (lf 139654889193596) (lf 117110136348821) (lf 117110136348821)) (lf 828762948696850582) (lf 69825498701911) (lf 3490145)) (node (lf 121508719730843) (lf 581699) (lf 1941739) (lf 100065759117336))) (node (node (node (lf 13221798021) (lf 98967321215016) (lf 13221798021) (lf 13221798021)) (lf 8486285992611741450374) (lf 1695823) (lf 2089087)) (node (node (lf 927837191354310790) (lf 13422649416) (lf 927837191354310790) (lf 927837191354310790)) (lf 7583703085) (lf 1761367) (lf 3326251)) (node (lf 118207768879251) (lf 16845889723) (lf 122610245099679) (lf 3457393)) (node (lf 855771350710796430) (lf 117111747289221) (lf 62129856897071) (lf 10940022812))) (node (node (node (lf 7305658333200028598407) (lf 109963242962996) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483373) (lf 16040714383) (lf 1148555359906676926)) (node (node (lf 10403094675) (lf 126458199326806) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 16846135515) (lf 3522881)) (node (lf 1253401) (lf 103915996946589) (lf 140752589652176) (lf 3408255)) (node (lf 6509797401) (lf 127008023109831) (lf 8855513644349823500462) (lf 10603487262))) (node (node (node (lf 110512261111943) (lf 123157516910646) (lf 110512261111943) (lf 110512261111943)) (lf 7315234853) (lf 114912858284177) (lf 3350935)) (node (node (lf 83417800140907063963435012) (lf 15436021862) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 828761849185206420) (lf 139103053766813) (lf 3293515)) (node (lf 120407194837147) (lf 105015911309471) (lf 131407143297191) (lf 116557896908816)) (node (lf 29140078370853) (lf 14027399365) (lf 137454121795762) (lf 138549069316126))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080930868) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517145063557) (lf 1695949) (lf 1024053)) (node (node (lf 110511187370117) (lf 12214796342) (lf 110511187370117) (lf 110511187370117)) (lf 15906250925) (lf 114912724066449) (lf 3383707)) (node (node (lf 99516339626131) (lf 983147) (lf 99516339626131) (lf 99516339626131)) (lf 170428463505446) (lf 123709890863261) (lf 3391829)) (node (lf 981871590655615122) (lf 140200551833759) (lf 16175128777) (lf 15771762704))) (node (node (node (lf 4630683653) (lf 1925155) (lf 4630683653) (lf 4630683653)) (lf 100617059377319) (lf 14027432133) (lf 139105067180253)) (node (node (lf 774704907479523460) (lf 16107724912) (lf 774704907479523460) (lf 774704907479523460)) (lf 11745419407) (lf 1744981) (lf 3309863)) (node (lf 47830433718291) (lf 101717107875993) (lf 69825364418591) (lf 3506535)) (node (lf 990895282651873428) (lf 1613893) (lf 13429788191944845393964) (lf 117657945423896))) (node (node (node (lf 4764917767) (lf 116559507521576) (lf 4764917767) (lf 4764917767)) (lf 1333088032240467976) (lf 7449862223) (lf 1720444884026638398)) (node (node (lf 114910844559501) (lf 139651399532616) (lf 114910844559501) (lf 114910844559501)) (lf 97318524493969) (lf 1540282755446259734) (lf 3408183)) (node (lf 118207768879239) (lf 4094124085) (lf 140202699514015) (lf 3375481)) (node (lf 8191210140077751713934) (lf 47834058006599) (lf 110621361574202983892762670) (lf 13087506460))) (node (node (node (lf 22541666230281) (lf 12080472116) (lf 22541666230281) (lf 22541666230281)) (lf 1532077) (lf 62128917192783) (lf 141304291885296)) (node (node (lf 14161207443) (lf 138552827412566) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 16846119067) (lf 3227975)) (node (lf 101715094462601) (lf 1135011022429913260) (lf 15906414757) (lf 83572547584016)) (node (lf 794649) (lf 7896134315035445444742) (lf 1657386792661942320) (lf 10603749406)))) (node (node (node (node (lf 1597573) (lf 1335363) (lf 1597573) (lf 1597573)) (lf 12148121765) (lf 1695939) (lf 16980599003)) (node (node (lf 7379454317793297612932) (lf 13423370312) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12684992653) (lf 132506252353737) (lf 3490067)) (node (node (lf 99516339658901) (lf 17046683755) (lf 99516339658901) (lf 99516339658901)) (lf 105015777091763) (lf 139103053717661) (lf 3490135)) (node (lf 1286173) (lf 1144019321196232862) (lf 1974441) (lf 139647641436176))) (node (node (node (lf 11074084997) (lf 16107462768) (lf 11074084997) (lf 11074084997)) (lf 127005875314855) (lf 14832738501) (lf 141304224522429)) (node (node (lf 113809185431687) (lf 16913031292) (lf 113809185431687) (lf 113809185431687)) (lf 16040452239) (lf 117112149942421) (lf 3424553)) (node (lf 47832447000599) (lf 101716906541208) (lf 123710025162959) (lf 3211631)) (node (lf 6375596055) (lf 117111747322053) (lf 16980484301) (lf 15771828248))) (node (node (node (lf 13355786375) (lf 15771959336) (lf 13355786375) (lf 13355786375)) (lf 97318121824393) (lf 16040730831) (lf 141304358756543)) (node (node (lf 936845489248256140) (lf 14227955796) (lf 936845489248256140) (lf 936845489248256140)) (lf 132503030800529) (lf 118211594469526) (lf 3522871)) (node (lf 118209782145171) (lf 8389107765) (lf 1585320401457348688) (lf 3506553)) (node (lf 253977) (lf 56630687883271) (lf 140203907735759) (lf 123155772080156))) (node (node (node (lf 79790579942186610048679940) (lf 138550545711156) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1925295) (lf 62128917192777) (lf 3162371)) (node (node (lf 1220629) (lf 15772418144) (lf 1220629) (lf 1220629)) (lf 103915996995733) (lf 105181121531399715726917660) (lf 3457353)) (node (lf 101165338640532) (lf 8523341883) (lf 196819964190790) (lf 10939924496)) (node (lf 303139) (lf 1646665) (lf 9445818464107209818288) (lf 117658348077086)))) (node (node (node (node (lf 1335443) (lf 14227767331) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 1053962173398220994) (lf 16846119099)) (node (node (lf 95117487743109) (lf 14362894422) (lf 95117487743109) (lf 95117487743109)) (lf 1433647) (lf 8855446076609906966728) (lf 3473689)) (node (node (lf 117110136316053) (lf 139654083887216) (lf 117110136316053) (lf 117110136316053)) (lf 105015642742935) (lf 1826911) (lf 3277149)) (node (lf 86322065875085) (lf 175926021685296) (lf 1925227) (lf 10939990040))) (node (node (node (lf 13221601413) (lf 16912769148) (lf 13221601413) (lf 13221601413)) (lf 127005338427527) (lf 14832738445) (lf 1153060609606779068)) (node (node (lf 96217938911367) (lf 117661166649416) (lf 96217938911367) (lf 96217938911367)) (lf 62125695688745) (lf 117112082825364) (lf 3244331)) (node (lf 84022336846697872777953286) (lf 12685107355) (lf 123710025097375) (lf 3342703)) (node (lf 105014032031887) (lf 117111478853765) (lf 9298240007368015970476) (lf 139648178307096))) (node (node (node (lf 11208417415) (lf 100067638165556) (lf 11208417415) (lf 11208417415)) (lf 11879653513) (lf 13893165199) (lf 1153061709118554302)) (node (node (lf 1543675923) (lf 138552693194836) (lf 1543675923) (lf 1543675923)) (lf 1080961229026295952) (lf 6376104027) (lf 3375425)) (node (lf 118209782145159) (lf 103916399665309) (lf 140752589668572) (lf 3416479)) (node (lf 794655) (lf 113812943986823) (lf 140203773452463) (lf 10469965852))) (node (node (node (lf 110510650499207) (lf 109963377180726) (lf 110510650499207) (lf 110510650499207)) (lf 1417261) (lf 101553310987325458780586000) (lf 3252619)) (node (node (lf 46731190542357) (lf 139653010145376) (lf 46731190542357) (lf 46731190542357)) (lf 103915996881045) (lf 123709890977949) (lf 3195211)) (node (lf 10404369013426501156891) (lf 8523341855) (lf 16040911047) (lf 9664225296)) (node (lf 1466531) (lf 1477220814650114056) (lf 1859795) (lf 15771877406)))) (node (node (node (node (lf 1409359877) (lf 15033172003) (lf 1409359877) (lf 1409359877)) (lf 56627600613383) (lf 6241755205) (lf 68726792364093)) (node (node (lf 112711552868493) (lf 1925187) (lf 112711552868493) (lf 112711552868493)) (lf 12819243183) (lf 14295916691) (lf 3244321)) (node (lf 117110136283269) (lf 855785096552431766) (lf 53332690001951) (lf 3514795)) (node (lf 121506572181645) (lf 1614019) (lf 1958123) (lf 10201096216))) (node (node (node (lf 7231862348606289805445) (lf 100066832859176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707295297670) (lf 5436465223) (lf 69826438225983)) (node (node (lf 1187857) (lf 15772221512) (lf 1187857) (lf 1187857)) (lf 3288670225) (lf 52232641372183) (lf 3440941)) (node (lf 87421443301511) (lf 12550824091) (lf 140202699612319) (lf 3482023)) (node (lf 999886538786652302) (lf 13758931077) (lf 69826572574799) (lf 92369446043676))) (node (node (node (lf 1122313) (lf 116560312827956) (lf 1122313) (lf 1122313)) (lf 385059) (lf 8781650092566125265038) (lf 141304359002353)) (node (node (lf 12013707411) (lf 14362173526) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 14832853147) (lf 3547567)) (node (lf 1677910037) (lf 139100905971885) (lf 1892579) (lf 3441023)) (node (lf 237585) (lf 118211393151111) (lf 9372026984762365821102) (lf 10940039198))) (node (node (node (lf 84122371432581) (lf 126456051843126) (lf 84122371432581) (lf 84122371432581)) (lf 90673421238059478307602444) (lf 132506252353743) (lf 3449251)) (node (node (lf 83418980840616371454885892) (lf 138553901154406) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 846776247694688404) (lf 123709890928845) (lf 3342667)) (node (lf 102814874558611) (lf 140200551866551) (lf 1071983720075411622) (lf 117657408552976)) (node (lf 10773132750418740527108) (lf 936859236700815496) (lf 1024121) (lf 139648580960286))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc0248fc3c90981 0x248608c820d06ba 0xc02491c2db0635 0x117a492c119040e) (w 0x63429b81c500b2 0x249e136829f0546 0x132a494c4330151 0x1d6c384492b8a82)) (q (w 0x1a043928572925b 0x87426386818e1a 0x1d6c362492f8792 0x24ce2dd86429263) (w 0x17ec257820905fd 0x24de2f98654926b 0x183c49cc5a90c65 0x6ac19b818c9277))) (q (q (w 0x1d7c322493d834a 0x12d249fc70b0cfe 0x250e31989418be6 0x18ca4a2c1330611) (w 0x50c26649478c1a 0x252e3ad87589293 0x25360bc81070345 0x253e09c813f0035)) (q (w 0x149c4a8c93f0985 0xf4c26849538266 0xedc25b49558a5e 0xb840c54957823e) (w 0x16a446b495985c6 0x45c25a495b91a6 0x1b663ab86d892bb 0x21424afc60d0c6d)))) (q (q (q (w 0xd7c31b49618652 0x1c324b1c6610c1a 0xc7a4b2c7250e7e 0xe1c18d4967870e) (w 0x1c1e3ab870692d3 0x1b0238ec71f0e39 0xebc25946d98db2 0x25864b0886c92d7)) (q (w 0x13424b6c60d0c69 0xdcc322496f87b2 0x25ce330895e92e3 0x4da4bac6110685) (w 0x45c3e541378d2a 0x1b1418346958f82 0x123e247855c92ef 0x25e627585a50c71))) (q (q (w 0x25ee45a811710b9 0x1c844bec75b0e71 0x21b408b88d492ff 0x260e2d4863a9303) (w 0x23624c2c5f50c69 0x234a4c3c871022e 0x1bf24c4c86b022e 0x98420286bb0e32)) (q (w 0x263616f82fa9317 0x1114260498f8216 0x26461ec801a888b 0x1af24c9c2010601) (w 0x12d235ec2610cfa 0xd8431b49958936 0x25262a28948932f 0x1a54087811110bd))))) (q (q (q (q (w 0x266628784b48d2b 0x266e41e832710ad 0x266c1948325107d 0x267614082749337) (w 0x6a360c7570d81 0x221a455c8331156 0x16ac31d499f864e 0x18343db49a18a22)) (q (w 0x143c30689969347 0x269e1b082fa934b 0x89c18f49a9823a 0x26b61bf82749357) (w 0x26424d7c5fb0971 0x1d2c3a449918742 0x155a4d8c6db0e93 0x14cc26849b38a02))) (q (q (w 0x1c863ad8720936b 0x13a24dbc5fb0639 0x14142a949b98c1e 0x1aee35d82609377) (w 0x1d624dec5390ab5 0x137c2ab475992fa 0x26fe284899692fb 0x1fa63ef87e90035)) (q (w 0x27060a18147027a 0x207444b894f0fdd 0xc74405494f9382 0x269a4e0c1f503ee) (w 0xed425b49a785b6 0x2716045816c9387 0x25da4e3c3c1096d 0xeec25949778d0e)))) (q (q (q (w 0x272e1b983069393 0x15224e6c10d02e9 0x6f422989cf89c6 0x188c25a49d1838a) (w 0x185c2fe49d38bfa 0x27560eb87928c2f 0x1b34341870f0981 0x275e1b9851d060e)) (q (w 0x1d7c4ecc74b0e15 0x13024eec4c113b7 0x1bb2343c6870e12 0x183432a47098e96) (w 0x1b263a586c893bf 0x191418389e18ebe 0x2796035876693c7 0x1aba4f3c35f04e9))) (q (q (w 0xd644f346af8e96 0x19fc38584c093cf 0x27ae16d82fc93d3 0x13a24f6c51d0981) (w 0x9d24f7c17d09fa 0xe321adc35b06c6 0x27c60e281bf0676 0x3b233dc67d0cf5)) (q (w 0xa2413a467d85be 0x248c17e82fb06fa 0xb842fe49f385b6 0x27de38f870e93eb) (w 0x19124c6c1071319 0x27ee18d89f986d6 0x17f24fec2e104e9 0x1b3418349ff8c1e)))))) (q (q (q (q (q (w 0x1312500c70f0d06 0xc3436686830e1e 0x1a0c366830a9407 0x185413a46838e1e) (w 0x1bc638f86f08e1f 0x9241fc8a058d66 0x1a6e342869a940f 0x19d633b8675000d)) (q (w 0x185a33bc17b0381 0x1af439b46178942 0x8d44fe831a9413 0xb6c17c49fd83ea) (w 0x1ad634286b49417 0xfe2367c6850d9d 0x1a143614a0d88de 0x1b0e1078a0a8d0b))) (q (q (w 0x982507c46f07e9 0xdac32e46b78d6e 0xfda509c3071423 0x1be42024a1580da) (w 0xd741ab82748df3 0x1cf639f873c942f 0x14fc50cc17d09d1 0xbc0474a1b8c26)) (q (w 0x287e14482fa943b 0x6aa377c73f0ddd 0x1a43b84a21812a 0x19bc0034a2380da) (w 0x1a0c262466f8ce2 0x1ac639f86b08ce3 0x1c3a512c125098d 0xdc4186470f8b46)))) (q (q (q (w 0x28a63068656944f 0x2822515c36b0619 0x191414d85c306de 0xf144f64a098c82) (w 0x28be24d84cc945b 0x1c2c33f875f12e1 0x1c2e09284c48cff 0x28c6148833906d1)) (q (w 0x69a519c3870cb9 0x26c0674a3582f2 0x1334092830a946f 0x28ee16680ce9473) (w 0x17f251ec3c10975 0x3b251fc49f05c6 0x290e0848a4182f2 0x1972522c49f05c6))) (q (q (w 0x7743e04a478702 0x292e16087d49493 0x324068809d092d 0x293e03f80ca949b) (w 0x344064842d092d 0x1b143ad86aa94a3 0x254e1bc89528d8b 0x6f2529c17d034d)) (q (w 0x3740df4a5582f2 0x29661bb864494af 0x296e1a0833f0bf9 0x293a52ec2a70191) (w 0xcdc1b34a5f812a 0x291e30a8a4686cf 0xda2530c08d02e9 0x1d642f24a638512))))) (q (q (q (q (w 0x14744b84a658c82 0x29a6299855494cf 0x12da535ca0507ed 0x149c52c4a6d8936) (w 0x29be036824894b3 0x18d42fa828105f1 0x11cc1fc4a71850e 0x29d605d81c294e7)) (q (w 0x190253bc0b101a1 0x1d642f34a798b76 0x2c00481588eb3 0x29f604d81aa94f7) (w 0x132a53fc5d704e9 0x128c2674a818a5e 0x19c3bd4a83829e 0x14e432c4a8580da))) (q (q (w 0x2a262398772950f 0x25962ba89650989 0x2a2e02c805b0639 0x1794546c74b0e75) (w 0x1ce42f34a8f8e46 0x2a4e26f818a9523 0x5ca547ca8f0ae1 0xbc17e4a95809a)) (q (w 0x192254bc11302ea 0x1926391874b0ebe 0x2a660de852d0315 0x2a6e28284850ab9) (w 0x1c9254ec2f70ad1 0x11fc2ad47258e7e 0x11fc297855a8e7f 0xa740a2823c953f)))) (q (q (q (w 0x2a8618c831b03ea 0x5ba551c3c50afd 0x298a552c173005a 0x298e17e82fb066a) (w 0x1bb2553c10f0601 0xfec2f486ed951a 0xac2546c06b08e6 0x8d418c4aa98162)) (q (w 0x2ab649687469557 0x5ec1a14aaf8986 0x276e4ed84c29563 0x2ace016802f0601) (w 0x235a55ac17b034d 0x2ae62ff8ab78c02 0x233255dc5a90c69 0x230255ec8d30b76))) (q (q (w 0x267255fc8e30792 0x145c0e2499d853e 0x2b0e08b84b69583 0xfea562c5f905f1) (w 0x17e417e4ac788e6 0x2b2e24d8ac29593 0x1a566c4390155 0x14c4268467b8cf6)) (q (w 0x2b461438568959f 0xc72569c06b07f5 0xf245014ad58472 0x2b6605881c495af) (w 0xe3a56dc0ad01a1 0xe144d64add866a 0x2b7e10982fc935b 0x195c570c2a90631))))))) (q (q (q (q (q (q (w 0xc72571c60d070a 0x2b9616d8923054a 0xfe2573c61104ea 0x11cc2dd85e70dda) (w 0x248c5728adc95d3 0x287e50f82fc95bb 0x1792575c5310999 0x16e432e4aed8b76)) (q (w 0x1b7636f86dc95df 0xe0c18f82a70389 0x2bc64d689228dbf 0x2962579c3c90ae5) (w 0x2b724edc52713b6 0xb6c17d8ae513e6 0x1d9c16187b095bb 0x2bde059845e95eb))) (q (q (w 0x25962dd83c912c9 0x2b8e16d8ae313cd 0x2be602680530191 0x2bee00880090245) (w 0x12d2391c74b0e45 0xc425b474b8a02 0x1d7c29389e895fb 0x2bfe0a0816e93d3)) (q (w 0x196c32c85d10e1d 0x23141a987c89603 0x17ec2b382fc9607 0x14044ae84bb1286) (w 0x5044b44943822e 0x17c42b44b0585b6 0x1962584c633160f 0x2c2e38782750702)))) (q (q (q (w 0x24a2586c5270c89 0x7d411d4929806e 0xb960fb82e48477 0xfb230cc5a30c31) (w 0x167c2ee43ed8742 0xf961d083e48bbb 0xf9a1f4c3a107d1 0xe8c25243e78742)) (q (w 0xf0e1cf83c2894b 0x8f211fc1f5047d 0xe841f5423d83ea 0x177e2cf85de87d7) (w 0x8522dbc59d0b6d 0x18a4518421583e6 0x28c61928b048c53 0x169a4cec1f31339))) (q (q (w 0x7c411245a78b32 0x88e0f88222844b 0xf421d6c39b0759 0x166c2e243d1873a) (w 0x171e2cd85c68b8b 0x7fa2e1c59b0b85 0x4cc51341ff83de 0x29c61af8a70944f)) (q (w 0x2a32222c5250889 0xa844934a8d8586 0x27ce57289f2924f 0x1a33cc679000d) (w 0x1a3c06c40078ce6 0x98635c826081b3 0x101213fc6bf04fd 0x1bdc20246738dea))))) (q (q (q (q (w 0x1ae637d84048d1f 0x101235fc6fd0809 0x1c0422444058dfe 0x1bd638984d88893) (w 0x112226cc71509b1 0x1d5c37a44498eb6 0x1a6638f86988deb 0x1a8a06cc71f01b1)) (q (w 0x1d4c33946a38ea6 0x1bde3aa872a8ce7 0x1a3a003c755000d 0x1d14373468f8eaa) (w 0x98639982608dcf 0x1b8a35cc7330d71 0x1c6433c46e38e32 0x1afe38c86be8cf3))) (q (q (w 0x1aa2369c6d50da5 0x1b5434646a98daa 0x1a4e36a86928d1b 0x6a36ac8a30035) (w 0xe8c00d440f881e 0xe7e1cf801a8747 0x6a37dc80d0035 0xe6400d46fd9142)) (q (w 0xe861d0801a8733 0x6a1d2c3a50035 0x105400d44098812 0x1bfe421801a882b) (w 0x6a380c88f0035 0x22bc00d47139126 0x1c66459801a8e2b 0x6a38fc8a70035)))) (q (q (q (w 0x21d400d472b912e 0x1d1644e801a8e67 0x6a3a9c7a10035 0x216c00d47559136) (w 0x1d6e3bc801a8eaf 0x105a00dc7c70035 0x204420b40198032 0x3e00784168ef3)) (q (w 0x1de200ac015082d 0x20ac36a44179056 0x1bee0f686fa8dab 0xe6237ec8290df9) (w 0x7e41d24399901e 0x1bfe40186fe874b 0x1c4a380c8150e01 0x20dc38a47139032))) (q (q (w 0x1c6641d87188e2b 0x1caa38fc82f0e3d 0x202c399472b903a 0x1d1641287448e67) (w 0x1d523a9c7970ea5 0x201c3ab47559042 0x1d6e3b7875a8eaf 0xc7a00dc7bd0035)) (q (w 0x44493476f93fa 0x127c1db83a28ef3 0x1e8628084b50976 0x3c00a80191155) (w 0x4ec1cf47c79212 0x4ec455480d828a 0xdc44a24811828a 0x210e36783089057)))))) (q (q (q (q (q (w 0x14d400a485b8eca 0xa4431b48758a56 0x224e4d6831a911f 0x225e42e83c910c9) (w 0x277c32c82ad0715 0x16ec432438b8c1a 0x81c17e489b90d6 0x154a450c2db113b)) (q (w 0x127c1cf48a388fe 0x22be25d895d114f 0x22ce0ab8af90639 0x17c42bf85b90c85) (w 0xa7c15580c8924f 0x2be601c82f893fb 0x1962582c46f07f5 0x8742b84b0f8c1a))) (q (q (w 0x1012589c5bb1623 0x1c4a233c46708da 0x17d431c446d820e 0x2c5e2f984ce962b) (w 0x179258cc2dd1561 0x91258dc5990b36 0x27ba58ec1f103de 0x27be307853d0942)) (q (w 0xb7c251814d01d9 0x169a58fc10702f2 0x2c3a396c6bf0e5a 0x14ec3e34b218a8a) (w 0x2c960fd82fe9647 0x1b42593c6110c6d 0x2aa130c35504c2 0x16ec2b843558866)))) (q (q (q (w 0x2ca608e84b48da3 0x8742b94b2b8a1e 0x42c08f8398965b 0x2cc61eb83fe965f) (w 0x24aa599c4350c6d 0x142c4b54b3587a6 0x150c29e87c692d7 0x2ce62dd856e966f)) (q (w 0x244400780150e31 0x25404180d29677 0x2b6e03b8ada967b 0x28e207fc0ff02c9) (w 0x25ba51cc49b03e2 0x252c322496f82a6 0x2d062a184d0967f 0x2b6e59e8adb1155))) (q (q (w 0xc0417f82db0659 0x1c0e3398702967b 0x277a554c3831551 0xe1c5874b438cbe) (w 0x7c40f78246968b 0x2d260368246968f 0x2d2e17f85f50c6d 0x19125a6c59b0c81)) (q (w 0x126c25c4b4f86de 0x2d4e03683f896a3 0xe7a594c49b1651 0x1d343054b55807a) (w 0x1d3a5acc6b116af 0x8e41904b5b8de2 0x126c08e84b896bb 0x2d560f98b5496bf))))) (q (q (q (q (w 0xc824d8c9b10c15 0x10bc28a4b6182aa 0x173c4ef4b63896e 0xd7c2d6896c96cb) (w 0x2cc24180ce96cf 0x1da4287878c96d3 0x257e32f895e96d7 0xe825b6c2170641)) (q (w 0xc5c2694b6f8032 0xaec35d4b718cba 0xd8459e42b5856a 0x197c5b342bb823a) (w 0x3c00a872a96e7 0x1b5a5bac8e10032 0x17c432e4b77967e 0x2d9c4d6865896f3))) (q (q (w 0x25c25bdc60d0cbe 0x13f43e34b7d9296 0xf742bf4b7f8a22 0x2e0e49883089703) (w 0x13425c2c5b90c81 0x1f1a5c3c125078a 0x120c0654b899342 0x184431a4b8b8166)) (q (w 0x277c1568b0a971b 0x18d25c7cb67161e 0x2e4613a89e70b5a 0x1ca25c9c3730611) (w 0x1b3c1834b958d9e 0x25de4bb86aa972f 0x2cee48880191675 0x2e6646c85450fd9)))) (q (q (q (w 0x2e6e0fb81f305f1 0x133a5cec5f505f9 0x47c00d4b9f87c6 0xf645b74ba1823a) (w 0xb240674b6f87a6 0x6400a871e9747 0x2e0c36b4ba5920a 0x2e9e08583a09707)) (q (w 0x2e825d4c49b12ad 0x42c25b4ba18216 0x2eb630287ec9757 0x272a57ccaf905f5) (w 0x87458987290d9e 0x2c4e15685dc8e53 0x18625d7cb0f13be 0x128c1d14bb189ba))) (q (q (w 0x2ed604e81aa9767 0x2ede2d5850b128d 0x2ee616480b1019d 0x17445ddc3890cad) (w 0x2aae1c18aaa977b 0x2efe08e8a1705f5 0x3225e0cae513cd 0x66c0654bc3815a)) (q (w 0x12c625882fe8337 0xc225e2c44f0bbd 0x132a5e3c12906e2 0xe1418c4bc9878a) (w 0x34401580ce9797 0x2f3e21387c6979b 0x132a5e8c2270631 0x3c1d04bd38a76)))))))) (q (q (q (q (q (q (q (w 0x12dc27f84f301b6 0x12925eac0590966 0xac0554bd781ce 0xc7a5ecc0cf01a2) (w 0x11e42ad4bdb824a 0x2aa5efc53717bb 0xa140198437033e 0x5d20cfc0cb01a2)) (q (w 0x18ca5f0c0870226 0xa344b64be38cca 0x2f9628b84c0851b 0x2ba25f3c5010975) (w 0x13c1f44ae98792 0xc74026817097d3 0x2fb603f817497d7 0xe8a5f7c92d123d))) (q (q (w 0x114c1f44bf180f6 0x2fd609f817297e7 0x12c0ba4bf780e6 0x26c0694bf982de) (w 0x2ff62d8863897f7 0x130a5ffc6031079 0x1fc0b54c01925a 0xab45704c03821a)) (q (w 0x52c0a886fe95c3 0x301e24d84ce980b 0x8f2604c3b50975 0x11142244c0b80ae) (w 0x111649685bf078e 0x12ca224c49b0965 0x1a45744c0d876a 0x304649684c4981f)))) (q (q (q (w 0x8f2609c2a30cb5 0x140431d4c15853a 0xc7c02981c4982f 0x306e1ae86c29833) (w 0x301a60ec11915bd 0x6d40d24c1f82ae 0x308e0f883069843 0x1d1a612c12f0989)) (q (w 0x157c2fe4c279262 0x30ae1b988b09853 0x30b6259803b0969 0x2732617c1db0f89) (w 0xb7c5aa49cd810a 0x1322618c30105f6 0xe6249fc527127e 0x147433f4c3381ba))) (q (q (w 0x309261ac9ed0cff 0x210c3884c37873a 0x30e62e8865a9087 0x30ee32d82af0389) (w 0x283a619c1151865 0x224261ec39b073a 0x180c42c4c3f8c02 0x30fc25a8b2f1883)) (q (w 0x24e2621c4df09ca 0x2ab43054c458cca 0x1562623cc25155b 0x310c4544c49892a) (w 0x312e10982fe9887 0xe62626c60310b2 0x5e428783611442 0x78c0f487c50eee))))) (q (q (q (q (w 0x314605d81c4989f 0xca4629c2090601 0x315e2e4865498ab 0x316619b83610315) (w 0x30fc6198c4f1881 0x316e2ff88ac989f 0x75c3f34c4f989e 0x2522627cc4f18bb)) (q (w 0x1fc0b64c5f8936 0x2262631c10d18c3 0x28c49e4c4f989e 0x319e23c855498cb) (w 0x24fe099839d127d 0xfda634c39d0989 0xf044574c6b96b6 0x12ec407860310b2))) (q (q (w 0x196a619cc3f1866 0xe62636c5cf0a6a 0x11fc637c019001e 0x22b4280889098e3) (w 0x30cc639c5ff0c02 0xe741fb4c33989e 0x12246384c4f8736 0x31d65ad860a98e3)) (q (w 0x12e2627c06d189e 0x14dc6284c778ace 0x31e629c865a98a3 0x31ee2e785470cb5) (w 0x309263ec50f0c71 0x225463fc747125a 0xcdc28586369903 0x37408d83989907)))) (q (q (q (w 0x321e30689be990b 0xbec17f82090659 0x3a607480dd06c2 0x311a644c7470c15) (w 0x3a46174c8b873a 0x310462d8c330f3e 0x313462c885881d3 0x81c1964c4d8c06)) (q (w 0x310459782fb05fe 0x63c0c5833f066e 0xe6430088911886 0x313219fcc3301d2) (w 0x321428784b50bf6 0x1804448833f0f8a 0x310c62d80e90732 0xcfe0f3889881d3))) (q (q (w 0x18e2597c3c117cd 0xac0b64c338b5e 0x2ef2621c10d0356 0x210c61b4bbd8c1a) (w 0x12042ad4c37825e 0x133422984ce989b 0x313629b8c4c98b3 0x5aa642c3890389)) (q (w 0x10bc25b4c8d8112 0x2d8c25a4c8f896a 0x32460f3879e96c7 0x31c2649c3dd1255) (w 0xcec32c4c71913e 0xdcc32143418682 0x325e1b98932992b 0x22a264cc4ff0975)))))) (q (q (q (q (q (w 0x16426640e981d2 0xf7c2684c9b8996 0x61c00a8c9d82a6 0x327e00885090a0a) (w 0x15ba650c49b1935 0x113400a46498c92 0x32960a984d29947 0x30d2653c057099d)) (q (w 0x1b3c5c94c35873a 0x118428b85529953 0x195458986589957 0x275e10e89d69627) (w 0x191a656cc351161 0x31d461e4caf86e6 0x229432f8c5a987b 0x32b6656888d187a))) (q (q (w 0x12ec2fd862f05f5 0xed464881171586 0x1804301889110b2 0x172658c5ff115a) (w 0xf5c2c1813f0476 0x540c3826d0172 0x1394287850b0316 0x45c56183290976)) (q (w 0x224442c83b51922 0x17fc3008603115a 0x32b46588011113e 0x8ee43988a901d2) (w 0x32b411d807b1921 0x8ee43988a901d2 0x52656c3b514d9 0x126c4b54cb18a86)))) (q (q (q (w 0x32ce30088a892d7 0x62a65ac3df09a5 0x266265bc61109ce 0xf7c5a04cb98222) (w 0x323c26f8187002a 0x180c42c811712ba 0x1804448849b1972 0x22540a38011113e)) (q (w 0x32f624d8cb89977 0x152c4548cbb0cd1 0x138c65881868cd3 0x441ec896b09a2) (w 0x32c624d81471972 0x138c0c38cbd18b5 0x4424d8c5f099a 0x32443348c3f028e))) (q (q (w 0x22a4074823b112a 0x19a619b8a928477 0x2a4e44f8cb118b5 0x16a44ae86690c69) (w 0x22b442c8cbd196e 0x30f445285ff0c06 0x4424d8a93111a 0x2a4e03c832a8cd3)) (q (w 0x22a40748669187d 0x320c00a46698476 0x4427185470316 0x137c25a4c3d8c1a) (w 0x30f41a04c8389ca 0x227c0c58c351162 0x320c2ff88ad0022 0xd063018859022e))))) (q (q (q (q (w 0x32e428785f3132d 0x180c45688590682 0x32cc62e88910bfe 0x22a40748669112a) (w 0x22a211dc23b10e6 0x8ec648434198b6 0x2574645879e8477 0xa440c5836509ca)) (q (w 0x32dc31b8633066e 0x14dc4f846698a02 0xeec024826d002a 0x13945f3816d0316) (w 0x180c42c895d022e 0x14044548011113e 0x3a409f823b1132 0x24fc3f38c370f3e))) (q (q (w 0x19a433088b106e6 0x21cc45480e90022 0x22a461f823b1132 0x155c2188ca28cd3) (w 0x31f2218c6330aba 0xcac54683610b4a 0x1e444687771082 0x5bc0b6807b00e6)) (q (w 0xdcc49f87e7027e 0x198433288b1114a 0x12d45f385f30862 0x32cc44881111906) (w 0x21cc074839b113e 0x8ec44c86690a12 0x19846158c368863 0x22444d288b08eef)))) (q (q (q (w 0x180c300837310b2 0x10c43cf8777186e 0x226443988a90cd2 0x14cc0c344318476) (w 0x137c64f466989c6 0x523bbc0110cd2 0x134431c83df0b5e 0x61c0c58153066e)) (q (w 0x1ddc0088669196e 0x19a464d4777913e 0x19a63bb84e50022 0x224424d8b2b1881) (w 0x326a3bbc8950c02 0x1ddc33447e78be6 0x8ec44c8431112a 0x25ba074c0e91152))) (q (q (w 0x3a462d423b8a66 0x138c4be40e99152 0x19a624285548863 0x1dde2ae866518b5) (w 0x18cc307801518e1 0x17fc45686650b52 0x227c3bb848908fe 0x210608b8c088eef)) (q (w 0x1dda452c49f0745 0x54637477798e6 0x24fe2d48b8c9163 0x17ba458c89f1161) (w 0x11e4598496f853e 0x13cc27f83b51162 0x1ec30088911082 0x25f614985b69163))))))) (q (q (q (q (q (q (w 0xe8c109803f0ad2 0x140456185f7093e 0x210427f83b5022e 0x1ddc458880f187e) (w 0x269624f89c28eef 0x21c1cc8103187e 0x30ba3bbc8b10eee 0x31cc25d48b1823a)) (q (w 0x180444883b51162 0x15523bbc7770f3e 0x320430548b18a6e 0x1804448874b0936) (w 0x21ce62d8873073a 0xfdc092805f02d9 0x1d3c49686f118d2 0x126c44a860b0e8e))) (q (q (w 0x316c1cd839d0e96 0x2234439879f187e 0x30bc3cf47778eee 0x1ddc61f8117023a) (w 0x21ce1b983968eef 0x2236295861309d1 0x2256226844f0cb5 0x18ca3bbc7771881)) (q (w 0x109c21584b30be6 0x2e362838554951b 0x22a2615c12f1725 0x11cc2f347778eee) (w 0xa442db4c2f858a 0x30de2508c9a986b 0x179a61ec7090db5 0x10d425d4c418582)))) (q (q (q (w 0xcfe3bb833e98bb 0xc22634c7210ae5 0x2740694c6f824a 0xd844c14c71891a) (w 0x2ef632f8bbc98e7 0x22625c7c65f171d 0x1dde3e2877703c6 0x4544e347c58a1e)) (q (w 0x320603d816c938f 0x1f1645487c518b5 0x30fa62dc3e90995 0x22a23e2c8a90f8a) (w 0x43c0d34c3f8c06 0xcfc3cf80e906c2 0x1f1461f88590682 0x45c4ca40e98eee))) (q (q (w 0xd061da8448867f 0x21623bbc4a10999 0x26923e2c325187e 0x1ec0b94995820a) (w 0x5145f549a5828a 0x307c027817297d7 0x16ec3244c3f828a 0x45c5e082fa8c93)) (q (w 0x180c456885905b6 0x203c30088910bfe 0x203e45480e9113e 0x216408a82db15bd) (w 0x3a430086031122 0x203c0a2813b0732 0x17a21ccc8a901d2 0x216631c880f8b4a))))) (q (q (q (q (w 0xe6607487c50731 0x260a3e2c4610ab1 0x197c31948ad8cca 0x12ca5e0c60d0b52) (w 0x19844a34c838a02 0xc72648c5011917 0x45c17e4c9f845e 0x32c628b85549947)) (q (w 0xbf2659c92d0e15 0x5ca65dc2090206 0x14c432a4cbf811a 0x2d9629a8b649983) (w 0x85259cc39d1671 0xe1c1904cc38516 0xc8c10489ea998b 0xe64627879e998f))) (q (q (w 0x3c00c8712989f 0x2c62664c8d1002a 0x1c3c50b8b198702 0x332e16682c904ea) (w 0x333608181130e25 0x134426683e31765 0x141c04e81a49767 0x334615185de999f)) (q (w 0x334e10482dd05f1 0x1daa57bc47d15ed 0x275266ac1e903ae 0x643a949d583ce) (w 0x335e3d7800f002a 0x336624f810b0cf9 0x9d252bc0db14ad 0xe0c1be89e717fa)))) (q (q (q (w 0x336e19d818a97fb 0x52543c661150d 0x18e266ec479090a 0x2a762fb85f3153a) (w 0xc2266fc9ad1451 0x9d2670c931025e 0x18cc1488ce3866a 0x3c5d24ce58c6e)) (q (w 0xac12c4ba5920a 0xb412c402b806a 0x12845e9402d8072 0x339e09f816c97a7) (w 0x15a2674ccdb037d 0x11742ee4ceb8b66 0x14742614ced855e 0x33c64fb84c299df))) (q (q (w 0x25164a281330d9a 0x2c72679c94b14b1 0x7c45794cf58582 0x20b4368882295e7) (w 0x7c42c685830da3 0x7bc0f88b4899ef 0x16142c786d09693 0x33dc4098b491002)) (q (w 0x1c843a886b503e2 0x47c44e46d18e8e 0x33de2ff8830913b 0x20b41608b591639) (w 0x1eee0f187ba99f3 0x20d416d89a99352 0x205a67dc32319ee 0x20c467d8cfd8c02)))))) (q (q (q (q (q (w 0x33fe300883099f7 0xb6c67f89a9102d 0x1e541928cf7106a 0x197c5718aba9353) (w 0x33fe306882703da 0x337c41185b90ae1 0x20b432f858716ce 0x2d2458e88130582)) (q (w 0x1d443a386b50e42 0x209c0f681f10c16 0x33ec4008cf7106a 0x182a67dc8311352) (w 0x26a467d88390da2 0x250c67e49a99062 0x182c36887951287 0x20c43328cff1072))) (q (q (w 0x26a440f8cf7106a 0x20c267cc83119f2 0x16e466f4cfb8c16 0x208c41c857116ce) (w 0x20b42c386650da2 0x2c745a482c11026 0x1d443a386b50e42 0x33e4192879519f6)) (q (w 0x20d441381ed03e2 0x2d264d4881f19ee 0xbe441c866115c5 0x209c0f682090da2) (w 0x207c67b883505b6 0x200467d83231352 0x44c45041ed9692 0x51418e46d18646)))) (q (q (q (w 0xb6c08186fb045a 0x7b43ca86d10646 0x20046638b491002 0x45c67e41ed9692) (w 0x228609589da8da3 0x1cc24d4c5170985 0x125406846e78dce 0x1b1636289ca8e63)) (q (w 0x2c3a5a4c501067d 0x308c41c836b0a62 0x33f25b3c1f11396 0x1c942b84cf99692) (w 0x33e441847258d96 0x33f62fd82fc99f3 0x32224a1c9431061 0x34064e58cff9262))) (q (q (w 0x250c3308d039072 0x7b440481f11062 0x20e43628cf49287 0x7c43328661105a) (w 0x205c29c89b28d8b 0x289c30088390fba 0x7c435589311396 0x5400c86fa9367)) (q (w 0x116c21b84db001e 0x1cc4069855b0aba 0xacc15f876d092a 0x2d1c58e882d00be) (w 0x1b1441389b319ea 0x250c19488311002 0x7b44048cf91036 0x116e0f88d00886f))))) (q (q (q (q (w 0x202433088311072 0x4bc40d46c583da 0x33fc0f88b670616 0x202421b87950d8a) (w 0x130a21bc83103da 0x90419646838d06 0x7c467f830a8d8b 0x2c844e58838904f)) (q (w 0x1d443678c2306d6 0x4a440d87dd0c16 0x209e0f88827025e 0x250e0f683731011) (w 0x1c24d9c5c91451 0x171415f87370d1a 0x15cc1e68247163a 0x40f88af30ae2))) (q (q (w 0x1ad412f81ef000a 0x63a387210ea2 0x1c8457985931025 0x4bc00088010e8e) (w 0xdc43ee8b211036 0xc2c1b588390bc2 0x7b440487510d9e 0x6418860b03e2)) (q (w 0x163058c271845 0x7b440488310002 0x26cc1b580048003 0x20c441c80011046) (w 0x202422d81ed1012 0x20b2000c83103da 0x1d4435a800119ea 0xd843dd400199f6)))) (q (q (q (w 0x7be21b881f000b 0x20040f786d118a9 0x1e52000c8310002 0x7b44048001104e) (w 0xd1431c40019062 0x24c43a38cfa83df 0x421b866a84bf 0x15140e243cd8bc2)) (q (w 0x1bec09780ad1036 0x45c08f810b0f2a 0x1db43ee82090602 0xdac1b881251002) (w 0x308c1858cf503d2 0x205c3a886cf0d6a 0xf3441886010c16 0x207c0f6880903e2))) (q (q (w 0x10dc40f8005086e 0x206c2a28a38800b 0x20041948795025e 0x205c3a886b519ea) (w 0xdc4300860b0fba 0xc2c4a188391062 0x7c4002825f1846 0x20c2002c1ed1012)) (q (w 0x14416865f1a06 0x40f6880903e2 0x164f086428003 0x7b632e85f309a5) (w 0x60008cf71069 0x1c2a0f8c3b50971 0x17cc25c425f878a 0x10de33f8cee879b))))))))) (q (q (q (q (q (q (q (q (w 0x116e04482c714ed 0x2ac22b8c44d0ab9 0x180c418459385c2 0x19fe09284c28b8b) (w 0x156a368c5ad0c75 0x126c3a546fb892a 0x42e288048e17 0xe661cc879e8003)) (q (w 0x26ca2e2c43912f9 0x45c666476d8cbe 0x1e7e2148a8c8f2b 0x24ea3ddc3291975) (w 0x10443bc47dd89f2 0x200608b88ae8ef3 0x11122ccc5990e59 0x2404944458a4a))) (q (q (w 0x98c16c40918122 0xb7c3dd409385ae 0xb66232844485af 0x31da222c50918e5) (w 0x18dc31d8b4b0be6 0x4744a089968e5b 0x27943d147bb8a1e 0x19844ef4805950a)) (q (w 0x204e3318c489013 0x205e30784fd132d 0x131240dc4910ab9 0xc1a40fc3c9024e) (w 0xf242b743318662 0x1a1e34387469047 0x18ea413c12f02c9 0x1c62416c5ad06be)))) (q (q (q (w 0x1312418c147027a 0x47c5d348358792 0x22be098830a9073 0x4337869101f9) (w 0x1a460898bec81fb 0x24ee290851f11d1 0x24ec3f7851d0ffd 0x250e2eb865c9277)) (q (w 0x25f63b581e10f71 0x25f40e681d50ed1 0x15fc2cf8a7e83ab 0x15c62b8855692fb) (w 0x4bc098813501f9 0x278628486389367 0x279624485070ab1 0x178c2f382790b31))) (q (q (w 0x29d61c48a749473 0x29fe1b98b83072d 0x69c155828f19c5 0x2a360e081bf034a) (w 0x2bce02b805b09a1 0x2c76025804f09a1 0x19023acc7590c8d 0x14944c546418a46)) (q (w 0x3a590c0010a46 0x2d125a3c48b0902 0x45044b678cc2 0x19be000866e9413) (w 0x19ea003c001000d 0x433a467b8002 0x19e600086788ceb 0x1af235dc0010d75))))) (q (q (q (q (w 0x435b46bd8002 0x262e000898a8d6f 0x98215ac0010569 0x1a9c11140018002) (w 0x1ae438b42238cf2 0x1a26337868884c3 0x5ca353c46f0bcd 0x2e9e4558b8380f2)) (q (w 0x1d525f6c9cd1022 0x23bc00c800f002a 0x309e33d84049847 0x3126251814f0999) (w 0x6aa639c5f50c65 0x2b9265dc2930522 0x13940c54ccd864a 0x2c740b640eb81d6))) (q (q (w 0x52451744e5828e 0x2ecc1f484d099c7 0x33de1e384c099eb 0x282a09bc007026d) (w 0x35c07e4cf98646 0x146c28c86f881fb 0x44c1928ade8df3 0x340e4d6865c99f7)) (q (w 0x12ea682c3a9184d 0x2272683c3b7022a 0x47c25c489d8646 0x2a8e10b8aa29a13) (w 0x342e2ce85a30c69 0x15fa686c2170afd 0x167c11c8d0f9516 0x5cc3d74d118b42)))) (q (q (q (w 0x17f407086d49a27 0x16842d18af905f6 0x345603688be81c3 0x280a652c3e31949) (w 0x36c0ba4d178266 0x8741834d1982e6 0x347630088d09a37 0x149420e870308ed)) (q (w 0x130c2f386410a3a 0x227c2cb85bb15da 0x1c0e34d81648b2f 0x92244fc501128d) (w 0x302c18d4d1f843a 0x4540ba431b8632 0x34861e483f49817 0x16842d1849b0bf9))) (q (q (w 0xf145124d2385b6 0x18ca512c57f0642 0x1b52692c59d0b46 0x2a52693c1030226) (w 0x17fc4864a9580ae 0x34ae0eb87f69a53 0x34b601d80dd0741 0x1eba697c60310d1)) (q (w 0x4041d04d3183ce 0x92a699c16d021a 0x140c2ac4b5996b2 0x9a42c082d29a6b) (w 0x2e5c3a84d3784de 0x34de2c28d36972f 0x30b269cc49b1905 0x1e1a69dc5010936)))))) (q (q (q (q (q (w 0x241269ec905059e 0x34fe3c382cf1266 0x252c69b893311f1 0x34fc47c4d4186e6) (w 0x165a69fc94b1a6e 0x24b41598c110792 0x165e69b88f91296 0x167c2d185310cb9)) (q (w 0x167c2d18cc09a87 0x1b6636c83969983 0x1d44367821d1395 0x351e0928cee9a8b) (w 0x34aa6a4c2db1a5d 0xdac1834d2b870e 0x1a240384d4b9106 0xf3c09a84c48d13))) (q (q (w 0x220c10e8d4a9a9b 0x1b3c69b88f91a56 0x195a695c60b0ea2 0x34ac6a5c59f0b46) (w 0x163445f4d2b9212 0x34ac2c8884e9a9f 0x17a430e890c9aa3 0xb3c482846f1a16)) (q (w 0xe5c1a281e90f0e 0x1b7439e8d4b06d6 0x22fc30587510e9a 0x34ac42782b31aa2) (w 0x273436a461d9212 0x1fdc3e98d1917ee 0x79c0eb81e30f5e 0xb54169825704aa)))) (q (q (q (w 0x18742f6826904de 0x1b5408b8bf88c3b 0x2422206c40d0786 0x187447786611a52) (w 0x44c2068568939b 0x34bc2d0859d05ae 0x76c3e9440d82ea 0x16742d186330a12)) (q (w 0x164420687af1a52 0x273412b825304aa 0x1302129c61d11de 0x168c32a8517155a) (w 0x330447083c90b3e 0x182a206cd3711f2 0x103445f4aad8ea2 0x9a412982d30b1a))) (q (q (w 0x187447789cd04de 0x252c49942539212 0x133424d8d1c881b 0x27360f38d128c3b) (w 0x23ba30ec61d1211 0x187412b8533139a 0x94c680891084af 0x95c427821d1212)) (q (w 0xc3212bcd3711f2 0x34f230ec21d19fe 0x182c3a38d4103ca 0x50c3d7861d109e) (w 0x34dc47c8257024a 0x2424129891106e6 0xb3c6a2884e84af 0x35040e989050f0e))))) (q (q (q (q (w 0x244469b88f90e8e 0x1876484860b04a6 0x213c6a2860b1211 0x18743fb825704aa) (w 0x94c4888d3711f2 0x1876036824a84af 0x27362678be902d9 0x18044348d2311a1)) (q (w 0x95c44188d18c06 0x45c68e42579212 0xacc1cb834505f6 0x1d243054be99212) (w 0x24244d88be89983 0x92c2c68d1497d3 0x282c42782d303f6 0xe5c0f283451a7e))) (q (q (w 0x1d443a386dd0d6a 0xdac5f487af0c16 0xacc1378269063e 0x2fa612989111212) (w 0x2acc24880950195 0x22fc3e988ef0f0e 0x76c0f381e5068a 0x1b744968397106a)) (q (w 0x1b5430587510e8e 0x5040a8814b0f5e 0xc641b5838f0376 0x9cc1378be9024a) (w 0x242469b88f90566 0x6ee12b88e104a6 0x9ce09288351a9d 0xe5c1a28d0b1a51)))) (q (q (q (w 0xacc139832106d6 0xb4c2f68d3711f2 0x1b74137826904aa 0x182c3a3892d0ea2) (w 0x242412b88e10376 0x1d1a0ddc9091a5e 0x2fc169860b1a7e 0x2424134826f05aa)) (q (w 0xdcc139c2531222 0x94c48881bb1106 0x3514305438f8b1e 0x220c1c7884f17d3) (w 0x242469b88f90376 0x220a0ddc2531222 0x213c3058d451a92 0x24444848d3711f2))) (q (q (w 0x163c0ddc1bb04a6 0x165c5ed8882871f 0x9cc05f836b06e6 0x1cf41c7890505aa) (w 0x9a430587470e9a 0x94c488890904de 0x6ec12a825711c2 0x134127823c817f)) (q (w 0x93e02d8ca68377 0x2bac5798317047d 0x34dc13785311a86 0x2752129c49b017e) (w 0x2dc426785450292 0x168c127823f07d2 0x2fc209826f0b3e 0x94c477849b1a6e))))))) (q (q (q (q (q (q (w 0x94e6348746847f 0xf2405f82170c16 0x2fc10b8c6884ab 0x322469b88f90792) (w 0x8fe45f823f11c2 0x34dc47c8255117d 0x85c4e5888284ab 0x23443a886cf017e)) (q (w 0x238411f89110c16 0xed41ff423f84aa 0xb4c16884930376 0x8fc11e805b04d2) (w 0x94469b80bf04de 0x2fe4848d1d017e 0x208a0ddc92d1069 0x7ec175423f8e42))) (q (q (w 0x11bc28e854e84a3 0x95e4bf882284ab 0x25c2134ca950479 0xdcc097826f90b6) (w 0xb464ee8a7884e7 0xb4216ac345072d 0x1541f442d18792 0x104e01c8214871f)) (q (w 0x127c171814b1485 0x165e44f8d1c8927 0x168c4f083611a5d 0x190a44fc9090b3a) (w 0x227c3e948d186de 0x1ebe3d788ef03b6 0x278221fc43f0981 0x227e2ce85a306c2)))) (q (q (q (w 0x25fe31c85011a39 0x1ebe48487af1a51 0xfea4eec06708ed 0x12442aa49e180da) (w 0x1ebe69887ae9487 0xe5a579c2c10bd1 0x19842cb4b718582 0x19ea2cbc9090b3a)) (q (w 0x3492093c127025a 0xf14260412d8a02 0x2f6e19189228cf7 0x196a20dc41b0bd1) (w 0xdbc35d4c698cda 0x349c0b7436f86ea 0xc941e488bf134a 0x1c8464443758f5e))) (q (q (w 0x1fdc0a08922917f 0x1ebc192836b06ee 0x38416082d49913 0xc941178d11109e) (w 0x15d2070c2db0f5e 0x38447c83750b76 0xb6c192831d042e 0x1d4436e87af0282)) (q (w 0x242430587470e42 0x182c679874681c3 0x322407087f71212 0x12540ef878681c3) (w 0x38448286650bde 0x1f4c05f859d0b3e 0x2a5436a40bf913e 0x17f418e84a3152e))))) (q (q (q (q (w 0x168c05f88e10292 0xb6c3d783250b42 0xe5c1a2897e817f 0x386484859d0b46) (w 0x1ebc044832902e5 0xb14427878718de 0x1b7436780e10582 0x2ab448440e1921a)) (q (w 0x2fc441837301c2 0x4b468e40bf921a 0x242405f89050cca 0x34bc48485ff121a) (w 0x28f205fc90911de 0x1cc67340e18236 0x23bc2cb8d28825b 0x2fe48480bf1222))) (q (q (w 0x1d1a16ac9b1072d 0x252c53c437596fa 0x34722cfc7470b2f 0x78c3e9836118fa) (w 0x2fc484859d0b46 0x180c4848d2910d2 0x2db412240bf9212 0x111c22085e68b3b)) (q (w 0x168629c8b66888f 0x2c3a0c9c193072d 0x9ec35d45a38cc2 0x14c153823c8dab) (w 0x1e1e6628387038a 0x24023d7c665137d 0x23ac3e888ff190e 0x1f6c66287b88fa7)))) (q (q (q (w 0x14e43c347f78f86 0x1ae438b84ee8f0f 0x1116332844489df 0x1f6a38bc36112e5) (w 0x260c49c83610c1a 0x21a62b6830c909f 0x21bc43185a110e1 0x321a441c8570fc6)) (q (w 0x1edc3c887b50cc2 0x2bc244fc79b0f52 0xc9416d831d03ea 0xc944d348e1817e) (w 0xc9418e48ef821e 0x24160ff824491f3 0x2b9a484c2c11635 0x94125490d817e))) (q (q (w 0xc944444025803e 0x1cc02e49118f6a 0x19844df497f815a 0x2ab6306887d0f86) (w 0xbaa573c2db11f1 0x92a5b3c1fd0696 0x2b402e427984f2 0x169e21185a696db)) (q (w 0xf2420286a90449 0x18c42b443c7878e 0x1ff428487b88d53 0x198432f88f0990f) (w 0x329e029823c9913 0x339e1a282511611 0x260a128c34504a1 0x1972673c5a919ce)))))) (q (q (q (q (q (w 0x2cea67fc1c508ba 0x10842f44d018c1e 0x13bc211841a9a17 0x15a401a8cc28837) (w 0x111c26b841a89df 0x119c68584048837 0x7dc0fa8318888f 0x135e09884c488cf)) (q (w 0x330e1e5806107ed 0x21aa685c21d0ae9 0x1a82688c8630cca 0x175c40446e38dc6) (w 0x345609883089a27 0x1dba13ac0bf04e9 0x2fc4f9476f817e 0xd6e05f835a93e7))) (q (q (w 0x267250bc0bf142d 0x2fc4d6499d817e 0x279e05f89e6935b 0x2b72585c0bf1615) (w 0x2fc5714add817e 0x2bc605f8af095c7 0x3a449c0bf1125 0x2fc00a400f817e)) (q (w 0x6605f8018802b 0x2dea43ac0bf10e9 0x2fc5c74b7b817e 0x2e4605f8b90971f) (w 0x2f525dfc0bf177d 0x2fc5b74bd5817e 0x2ff605f8bfc96df 0x337a672c0bf19c9)))) (q (q (q (w 0x2fc6654cdf817e 0x337605f8cdc9997 0x2a325a3c0bf168d 0x2fc6814a8d817e) (w 0xe6406b8136817f 0x171c15b85e8826f 0x4e438a4d038bc6 0x348e09288349a3b)) (q (w 0xc7a692c00f0ead 0x28c43ed4d2782a2 0xbea694c7c30f72 0x34ae43e82db064a) (w 0x2aa2697c3050489 0x34c611a82c90b9a 0x2cea69bc0190e29 0x1d1259dc48508f2))) (q (q (w 0x34f60078019002a 0x349600c80151a49 0x34fe0fb81f305f9 0x1bfe00780190dfd) (w 0x30e26a0c4210bc5 0x350e4f38c398712 0xe2a6a4c38904e9 0x33a40e24d4b85ba)) (q (w 0x353e09f80b919d3 0x34da6a8c095007d 0x1aea69bc00f002a 0x279a1a5c3470696) (w 0xf2c2624d538ba2 0x355e1c48b0e9aab 0x315417e89e71a96 0x7126acc2091a7e))))) (q (q (q (q (w 0xe2461d4d5b99da 0x2c2c2d886349877 0x19843068c3b13ce 0x357e1c4865a9abb) (w 0x2c2a4a1c3891285 0x4d46aa4d619876 0x358e04481749aab 0x359632f8d4312bd)) (q (w 0x264a5e8c9ad17a1 0x264e1c289ad142e 0x32247cc22d11f1 0x6ac0d8835b058e) (w 0x3226b3c095034a 0x8bc6764d698162 0x2a2654483fa845f 0x26c6b5c17b04e9))) (q (q (w 0x35b61ad81ab034e 0x259c0e2822f0cb9 0x2d140a083870cbe 0x33e2117c3270c1a) (w 0xdf413a49678412 0xd846294d6f8706 0x193c05881bc98a7 0x193e0d38a8d06b6)) (q (w 0x6a6b8ccbb0c71 0x35ce0078019002a 0x18da546c1791519 0x4643a94d7593ce) (w 0x23e26bbc791020e 0xb5c3ad48f985b6 0x35e603c8089010a 0x35ee29f85471845)))) (q (q (q (w 0x18344788c891271 0x1bfe00a86fe9913 0x327a2dec5bd0bcd 0x2ad413a4c9f85b6) (w 0x36c3ab4ab586b6 0x349e1168d269afb 0x26aa6bfc36b0389 0x36061af89e71ade)) (q (w 0x360e03c813f02d5 0x962546c1391519 0x282a6c2c22900f2 0xeac6824d8793ce) (w 0x52c0a887549a0b 0x362e2e086429b13 0x35ba546c0171519 0x26aa6c6ccf90402))) (q (q (w 0xa7c12c4d8f8706 0x279c6c64d9193ce 0x364e33288a29b1b 0x36566b7867704e9) (w 0x35c26cbc5c10bc9 0xc841c18d6f06b6 0x17a26b8c5f10bf2 0x52c4554d9984fa)) (q (w 0x3dc3d94d9b82a2 0x171401f4d9d8fae 0x96414189ac9b3f 0x276c3fd4da18632) (w 0x2bc24edc1250282 0xbdc6c84da39022 0x2bbe28b8aee9b23 0x48a6d2c3a30bf9)))))))) (q (q (q (q (q (q (q (w 0x369e06d8009028a 0x29626d4cced0385 0x303c3c549e993d2 0xacc16388fd1226) (w 0x5640168aab0b1e 0x36c6d387b30246 0x331c16d84bd13b6 0xf244f4402d844e)) (q (w 0x327c6c088fd0ff6 0x259c4f38361005a 0x2f2c48d402d9066 0x89c2c888c3005a) (w 0x20cc48c896713ce 0x129c300860505b6 0x21b2016c60110da 0xb6300802d0646))) (q (q (w 0x276e09c813f1155 0x1f1a4f4c4f70f8d 0x2c625e5c4810916 0x309258cc2750e1e) (w 0x2f844ed4c9f8d02 0x1fea6c0c8c30f66 0x14dc5c44dab839a 0x122c0554b898c1e)) (q (w 0x8ac06880c90056 0x279c1af80b1058e 0x230c6c08cbe8057 0x360629b87c6997f) (w 0x1ebc3328b890aad 0x364a3d7c91906c2 0x57465f4b898a6e 0x36b629f87c6997f)))) (q (q (q (w 0x13ac27689970fad 0x35e416382589b5f 0x22aa6d8c2090f16 0x360e6c1816b010a) (w 0xac10b896511f9 0x20cc4f3878b1b62 0x20d447e402b997e 0x14142d78c7292cb)) (q (w 0x356429a852b0f8e 0x32fe330820905fa 0x21d412c8d911825 0x18cc4f385af0452) (w 0x1984306820912e6 0x2a9e1b08aa69827 0x7126acc5b104e9 0x44c5d34d91853e))) (q (q (w 0x2c525d3c2d71b06 0xaa6c1c2f90b4a 0xc042c7891303be 0x4944ed8113010a) (w 0x82455387d7174e 0x36c64a987fa8057 0x276c5d3402b8056 0xbe41ac838a974f)) (q (w 0x141443a8ba71a96 0x44c45580791826 0xac48d8661197e 0x20cc16b8209110e) (w 0x22ac4ed8b828057 0x44c0428174974f 0x23cc6d582d7174e 0x82455387d70056))))) (q (q (q (q (w 0x2e9e0ed87d68057 0x1b342c289f712c9 0x4bc1b989658612 0x32fe4618c138f66) (w 0x352e1808d5713cd 0xe2432d82af038d 0x36c06e82f913ce 0x26fc6a5812305be)) (q (w 0x246c30686610a72 0x246441984a7197e 0x304a06ec2090c0a 0x30ec4f341238c02) (w 0x16c46a441c79066 0x71c669896d161e 0x48c48d86610a72 0x374005800902b6))) (q (q (w 0x246425e8833110e 0x37630088c30c0a 0x1f5a091c601197d 0x304e4df81c78396) (w 0x48c48d860d0cc2 0x181448c80dd0ff6 0x3762c88601110e 0x23ca091c1e70f65)) (q (w 0x1ecc06e8cbf83ce 0x180430289190056 0x4e4399402b805a 0x43c50b830081bb) (w 0x18c2e0822299a7 0x1c0c38840638c86 0x170628e82d08447 0x1c0e1e782211405)))) (q (q (q (w 0xc0416e820104e9 0x141c00c471185f6 0xac4364a0389ee 0x14243d7402b8c02) (w 0x352e1ae82fe8f5f 0x18043d9812f12c9 0x2a1e3068a8692cb 0xdcc1b8891b0ff6)) (q (w 0x23cc48c896506d6 0x164446149658c02 0x259630089651aaf 0x151c6d5c5db0cb9) (w 0x36ce2fd8a1b0f8e 0x1ecc30281e712c9 0xac4b0802d110e 0x22aa015c2410c02))) (q (q (w 0x1754404402d8206 0x259628389e892c3 0x27a629585350f8d 0x20d26d6c5471b59) (w 0x182401548439086 0x365e15c8d969b6b 0x197268ec13f1a39 0x22aa6dbc1c519da)) (q (w 0x4fc06e4db982f2 0x36ee523827481bb 0x25126deca8b0741 0x19da4a2c51f06e2) (w 0x11fc3e346778702 0x37061c183209b7f 0x1f1a6e1c4890ab9 0x4ec18e4dc58a56)))))) (q (q (q (q (q (w 0x372629c85569b8f 0x208a6e5c17d0349 0x16bc3e348238b76 0x14143e34dcd8c72) (w 0x13d43e34dcf89ea 0x230c54d855717be 0x8841e786709ba3 0xf3e1f3857e8443)) (q (w 0x2a6e4798a9b1185 0x2f7e5ef852d0f8d 0x28a62eb83891451 0x2f7a6e8cdd111e5) (w 0x23cc4618dd11536 0x37462d8896c97bf 0x202c06e810d1acd 0xb145744d678112))) (q (q (w 0x374e1ad863695d3 0x375610d83cb0ce1 0x2b1a6ebc05507cd 0x11c45694ac780d6) (w 0x88e11184c29bb3 0x2c2a682c39b1a09 0x2c3c1c489e71ba2 0x2ac655882749617)) (q (w 0x9d210ac2890429 0x136c3e34289816e 0x4d410d86829ba3 0x377611c88aa9bb7) (w 0x1fea6efc1330ff5 0x14b44ac4de197be 0x2ac24acc1c5037a 0x2b6a558c321046a)))) (q (q (q (w 0x5e404e87c708fa 0x2b6e0d381ab02fa 0x1c02392c7250615 0x378e00c800f002a) (w 0x9d2558cd6f1561 0xe0413a4de58b5a 0x37a61648a769bcf 0x6ac0be80a50f8d)) (q (w 0x21b26f5cb7f034e 0x164c13a4ded8c12 0xd8c2e88cde8b27 0x374432c4def86b6) (w 0x16ac66f89ad0b9e 0x20cc4b686370b5a 0x1f3a6e8c65f0c1a 0x13f431c4df183b6))) (q (q (w 0xe046a44df38c1e 0x275e1e489d69a93 0x5b26fac50912e5 0x11f40654df78282) (w 0x18ec2d28a649bf3 0x37ee2eb8cde94cb 0x37f623c85370aa5 0xd2a3b7cd6f0edd)) (q (w 0x35621a5c2190cf2 0x35ec5a24dff8c22 0x16c46b785929c03 0x151c6f145938c72) (w 0x79c4314de38a7e 0x18dc6ff863a9c07 0x8d46e04dff86b6 0xb642df8a909c0b))))) (q (q (q (q (w 0x73c3f145bf88ca 0x945028b049523 0x2c162848dfe940b 0xe1c0a08d5b1465) (w 0x121c04e843a9ab7 0xec62d783b10a22 0x206a6e2cdc50aad 0x74c3eb878b0a12)) (q (w 0x381e47988c30396 0xec4704c1e90f15 0x4345104e0b9b5a 0x1b6636c82ea9443) (w 0x15a2706c8b10bbd 0x29414580a10786 0x2c1413a8621014b 0xa2e2af85f51c0a))) (q (q (w 0xf3a707c0731155 0x384605d80b7055e 0x22721aac03706a9 0xb6c67d489d85b6) (w 0x3760a080dc99f7 0x29d25b2c66116c9 0x15145c74a758a8e 0x1a261cc8688971f)) (q (w 0x2c6207ec39901f9 0x2e6c3884b19942e 0x2e6e32f8dee8e23 0x27ca6f7c5a11c01) (w 0x446a749f39a7e 0x264e19189929a9f 0x3842381c1350e05 0x34fc56e4e01854e)))) (q (q (q (w 0x2fb61938bec9c23 0xf1a4fdc5f513f5 0x110421f43c78796 0x110629c8d5c887f) (w 0x28226aec5f51b65 0xe6c2234a09969a 0x106e58d841a8737 0x12d2223c3611319)) (q (w 0x47428782fb0bf6 0x10446a7498d86c2 0x2a360808a8c9a9f 0x35721cec39d078d) (w 0x5046b343c78712 0x164e1ad85929abb 0x35c21cdcb1b0735 0x344c67241f983f2))) (q (q (w 0x79c3cc4d13961e 0x35c603688269acf 0x1f6a6d9c1db0fb5 0x76c3e44e1383c6) (w 0xe061c08b909c2b 0x345a70bc5391615 0x158c31d4d1786e2 0x2a3e2d28a8e9c33)) (q (w 0x386e03f80730e01 0x1f0a70ec1db0f7d 0x279c3614e1f83b6 0x11ac0328c268d87) (w 0x18ec3088de4984f 0x1f026f2c35b0c6e 0x176c3e34e2183b6 0x38962fa83209c47))))))) (q (q (q (q (q (q (w 0x37926c0c52d1b01 0x48c4794e279872 0x38ae0f187d69c53 0x48c6f68e2d91de) (w 0x1eba717c88711e6 0x76c3fd87d70c36 0x37723d7c7b3039e 0x384418e8af90206)) (q (w 0x49447e8ccd13ce 0xb6c41984c3123e 0x1ebc6f64ddd864a 0x83c48647af9c5e) (w 0x243616d8abb05f2 0x2434718cccd13cd 0x1ebc1928cfb1022 0x221c6f688330cca))) (q (q (w 0x2b646ca47af9c5e 0x36042aa490d9ade 0x1e2c28484910762 0x1fec0ed81e50fae) (w 0x2b663d98e2f039e 0x109c19081b90aa9 0x15a445583c30472 0x6ac0d4820f0232)) (q (w 0x18841458275129a 0x38142c98b050c22 0x88c47e81250abe 0x244c16d883305a2) (w 0x1fec253891b0f5e 0x1b47178509039e 0x1f5c1b0896710a2 0x230c6f6888703b6)))) (q (q (q (w 0x70a0dcc7b315b2 0x5f45fe85930162 0x120424587c70c1e 0x14240dc85170aaa) (w 0x7943fd87d70f16 0x20cc3d981cf03b6 0x6e671788871bda 0x2bfc55289a50059)) (q (w 0x1fea016c3250282 0x1f5c01682238396 0x37b444381b911de 0x40c11c83a28517) (w 0x27ec708831d0bfa 0x1d8c67d855f1022 0x377416889f711fa 0x1ebc48982db1066))) (q (q (w 0x221c0dc83251236 0xa2e14588c31bda 0x22ac1078d6f1831 0xbe417d8af90206) (w 0x1fec0a086df13ce 0xc9414585170a4e 0x20cc44382db0372 0x246a0dcc91b1bda)) (q (w 0x9ce0dc87b304e6 0x1f5c3c585091485 0x9cc28b81db03ca 0x1ecc097843711e6) (w 0x170a145c91b0372 0x36e40d346e78dce 0x14241b08c431902 0xa7c54c47af821e))))) (q (q (q (q (w 0xa141698a4304da 0x2b4068819f0196 0x124408181131156 0x23f24e2c08b138a) (w 0xdcc4f1821d0b0e 0x14740dc859110a2 0x2f7c6d845879236 0x246c2c388f30cca)) (q (w 0x23f22c3c1b907de 0x2a6610e89fb8b06 0xdcc479851d13c6 0x6e448d859110a2) (w 0x28c633800e95b3 0x69c4ed81b502fa 0x14241b087af0356 0x77c3c541b5821e))) (q (q (w 0x1f5c2c889c50f5f 0x24cc4fd49c5836a 0xc24367876513f7 0x1fec56c89c5024a) (w 0xa2c2c3891312a6 0x246c0dc83731bda 0x161e2c088fc8517 0x25c43af89d9123e)) (q (w 0x147414588c30372 0xbfa4e2c91b11e6 0x17d408783611c32 0x78c2758daf0fae) (w 0x25c43b1871d04aa 0x19ac28e82731bda 0x6e447989c51226 0x271648d828b1186)))) (q (q (q (w 0x8741838b950ae5 0x214447e83c90ae7 0xdcc489858f0b02 0xa2c461891b0372) (w 0x92c19986d495b3 0x34141f886f50cf2 0x22aa1d5c4a90756 0x6ac0bc809512fe)) (q (w 0x1e2c3eb810f034e 0x12ac56384eb032a 0x13041a283c50756 0x1c1c4ec8709072e) (w 0x85c10c86dd0d6a 0x4c43b2875d0ebe 0x376c4b889e3024a 0x22a4483827312a2))) (q (q (w 0x254c3fd83731bda 0x2b6416085bf0372 0x9ce48d828b1186 0x12ac1cb81950835) (w 0x1c1c39e86d70757 0xfc636386cb1262 0x106e1fa8c2707ed 0x1b7438387410755)) (q (w 0x106c37986eb0de2 0x4c409a84bf1a0a 0xccc0bb43ab8582 0x1ae406c869d0322) (w 0x1b5c1d48d05072e 0x3754366893107e2 0x9cc29183ab0612 0x241c30d82c10b7e)))))) (q (q (q (q (q (w 0x27142a583731152 0x230c0dc8ad912a6 0x214206cc91b0516 0x337a06cc0d91b6a) (w 0x197c4198dd11aa6 0x1634489417796e6 0x4cc6f041b99186 0xa2e29c8d6484e7)) (q (w 0x183451483810ed9 0x1a0448f43338cbe 0xccc47e83c9043a 0x3640bb88871066) (w 0x24bc2c343a99bda 0x221c1d487fb0266 0xea66f680d902ee 0x345c3fd8d431575))) (q (q (w 0x315c47e83c9043a 0x20cc0dc83a90a2e 0x5dc443865f0c1a 0x6e66f680d91226) (w 0x244c0dc858f10a1 0xea6599896c8373 0x23cc6f68a310245 0xeae06c88870b42)) (q (w 0x2bc44f3820f05f1 0x4ac3d98325199a 0x221c16d83ab0ff6 0x49406c8ded1066) (w 0x151c2ea8af687e3 0x23cc33082728953 0x2c6405d8c8484e7 0x10e40be85b10f8e)))) (q (q (q (w 0x382c0d581a70c72 0x13b43eb810f06c2 0x1a06306883309d6 0x4cc3fd8e0b1c55) (w 0x66c0df469d81b2 0x22c5bf80b308fa 0xb4c1508c848337 0x66c31c8adb0b62)) (q (w 0x43c1b081e90f16 0x37b434e81e30fae 0x1fec09285e10c1a 0x9cc09787b30266) (w 0x6e406c88c307e2 0x9ce0e787b28337 0x9cc47781cd0fad 0xeac3fd88871bda))) (q (q (w 0x258c6fd89e68543 0x83c57843f192e6 0x33ec571881105f2 0xb6c4198273064a) (w 0x23cc06c86611bda 0x221c1d587fb0542 0x16bc1e38b1884e7 0x84c31c8cbb05fe)) (q (w 0x1f5c4ed8361021e 0x20cc27584ed0d02 0x2a6434142a18c1a 0xf1e0eb87fa8757) (w 0x8434681e900e1 0x12ac12482450736 0x1b2c38386b10e7a 0x87418582210d8e))))) (q (q (q (q (w 0x1ecc150858311fa 0x146c28c87fb03ce 0x3646f683ab0a3e 0x6e442882c11186) (w 0x2f7a038c2730336 0x36403888f30cc2 0x66c70387fa8337 0x36403888f30cc2)) (q (w 0x1b0c57840719aae 0x48c4198325199a 0x66e09280d91bda 0x2bc4571828d1415) (w 0x1fec09587b3064a 0x66c47985a10cc2 0x49406c8ded1066 0x30c6d681be8337))) (q (q (w 0x22ac4a68179013a 0x43c0b6807300fe 0x7a43eb878b06c2 0x1fec09280c383c6) (w 0x88609787b30266 0x1fec110844111e5 0x4940cd88870266 0x66e06c8ded1066)) (q (w 0x2bcc2a7836112f1 0x78c39e871b0fae 0x11bc261870d125a 0x1ce40dd88fc84e7) (w 0x169458c85e91286 0xd8408786391976 0x19720ddc60d1066 0x2cc0d980cb089e)))) (q (q (q (w 0x1fc04a8b7f0346 0x276c1b0810f0376 0x7a406187d70f16 0x145c28f87fb03c6) (w 0x11bc0f387b304e6 0x1c406c860d1bda 0x21440cd81b90582 0x19844198e1680e3)) (q (w 0x26fc3eb82230187 0x37b403888f30cc2 0x1c66da80d90c1a 0x371206cc17d0381) (w 0x14d45ee419b8ae2 0x230c54d819b1b9e 0x1e420cdc8f30cc2 0x161a0dcc1e303ce))) (q (q (w 0xa86461828d93ae 0xe6e71688870b1a 0x27440de805d1b71 0x26c169829f053a) (w 0x2cc23e80cb01a2 0xeae04583b10f8e 0x1e2c1d58a051185 0x19ac16081e9102e)) (q (w 0x9c00f839b1226 0x78c3eb80fd003a 0x254c09281350ff6 0x38b4443837312a2) (w 0x48c0ae8ded05ce 0x2144479891b0a3a 0x357a013c071097a 0x3f64198b191b5a)))))))))) (q (q (q (q (q (w 0xe6e2a383891b55 0xf2468b8bbd0ff5 0x23f410e858d1186 0x2aec44389e70b02) (w 0x20cc306865f02ee 0x33ec50f8da282ef 0xeae419832505b6 0xf0c04981b318c1)) (q (w 0x15a414a81a30cba 0x18ac10780a50baa 0x6ec58c8b7f0a22 0x9cc28b8b0b1286) (w 0x160c461846f0442 0xb04419860d094e 0xeac44381771226 0x214403880ef0246))) (q (q (w 0x157c0138ded06c2 0x26c0598df882ef 0x84c6a841bb9bd6 0x2c40e289db0772) (w 0x22c0dd8b190712 0x20cc70581e90f16 0x221c4a287fb06c2 0x1c40778ded0756)) (q (w 0xf2411086708377 0x6ec4614221843a 0x1fec0bb88fd0442 0x48c1d58887128a) (w 0x37b4428807101de 0x9e4798e2b004e 0x327a0bbcd050835 0x2b5a0ddc21d0792)))) (q (q (q (w 0x36444f84221843a 0x373c6c0873e84e7 0x12246c043ab8a0a 0xeae1d5855d0aae) (w 0x7121dccd810ab1 0x35bc6c080bb1b36 0x1f1c19688a10ff6 0x246c10985af05f6)) (q (w 0x37d45a5863b0bea 0x98c1b08997102e 0x3ec2848b0510da 0x1c407787b31b3a) (w 0x9a07dc833004e 0x30c01343ab8756 0xee424087c68187 0x6ac10985af0152))) (q (q (w 0x205c1318b4b0c76 0x20cc2848b0506c2 0x110628b82d08837 0x1dbc4f388fd0dbe) (w 0xb6c0a08a1f05f6 0x5da255c833064a 0xc243228523097e 0x24b44a587091aaa)) (q (w 0x64c36b86db1262 0x5de255888706e6 0x16fc20d87d701e6 0xb046f680c31236) (w 0x3bc5ef83ab1226 0x241c013854b00e2 0x30e07d88511152 0x304a14fc29f0cb5))))) (q (q (q (q (w 0x30c3fd80270c1a 0x204471843ab9bda 0xc9416d8cfb05f6 0xeac48d8953110e) (w 0x3ec419807101de 0x30e6f680c30ff6 0xec456d87790f8d 0x9d466e81e50f16)) (q (w 0x5f40bc817b1156 0xd842848833034e 0x71422088fc81f7 0xb6c6cd8d6f1c0a) (w 0x30ac44343ab9066 0x2dc35589310756 0x1b445582750496 0x69c461817902f6))) (q (q (w 0x84c0e787fb01f6 0xd8459e81fb041e 0x3bc3d98d9d0a12 0x198448d883300e2) (w 0x199448988510582 0x2de6f680270186 0x9407dcb3f0d55 0x2921d5c9511366)) (q (w 0x1cf436540a58b62 0x11cc2d2830915e6 0xdc4d9878b0ad2 0x22a400e8213012a) (w 0x9220dc18f05ce 0x12fc682801f14d6 0x2a200fc0d71366 0x5b42aa80c5085a)))) (q (q (q (w 0x157c052841b13b6 0x3bc1b081ab094e 0x230c1d585170a12 0xdcc4a987fb036a) (w 0x63c05b88ef110e 0x244c1608ded05ce 0x1c445488510cca 0x9c06186611236)) (q (w 0x1c0c00f8220814b 0xeac29180a511fa 0x1fec0da88c30b7e 0x23bc443895306e6) (w 0x22a44838071031e 0x214416086611236 0x9c06186651226 0x7e05b8ded05ce))) (w 0x27ea052c93311f9 0xdcc0c986d71296 0x2144160802d110e 0x5b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,307041168527758110209454997532),(2,170982581846078),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,9334809192354147917909),(18,1333091880732368901),(19,9335061399980594618453),(21,92914571714612),(22,33400524926230185905548050403906789397),(49,34894767842419992852672233953620146715634396372998),(56,1139476682261569556),(72,900812294652559497),(73,131953274978448),(82,14094348370055435001918),(91,9334809189605368848469),(95,77078245444448234050519202),(97,9445872468812045672533),(108,8191340761509711290518),(110,716156463525953590),(112,120960574529669),(116,1491011),(117,116010960257179),(125,163286000320574),(126,5192928279893476526369305500295288),(127,46528578005512307081399403127746134020),(145,10201530465),(147,15089828501747556081668),(150,716156463324733575),(155,16321605477540953281576964),(187,6985177337161885069483784584350078749097438417691135300728821852007473170),(205,1148557001254240328),(207,8154397711225463095432),(220,10470228065),(221,3800421132487614603289),(227,10469965855),(234,86871888756833),(246,77077802650529023699435670),(247,1139548160517701693),(248,990909030104375444),(252,5132011720999380514724000937722004),(255,1315079681447600132),(266,851279296895164548),(272,31133049917342388060495894),(273,10604183581),(274,10847144912193109417990),(279,77078356052833640853528729),(285,1013428127148531847),(286,1035923583082487942),(287,1860047126156468297),(295,118211594215559),(296,1387212600152334356),(297,207264854622246),(298,106390158108042179981795401),(299,1661888742552166473),(303,188029844250711),(304,12876304794493026664514),(308,8486331031906617188505),(311,572008833883758614),(313,76774980719650129266786446),(314,102266259734690),(316,10920963408737201324040),(319,126941195826498353548787724),(324,6862963503626974257287),(325,631425893485978639896442847391),(326,596725486757981531665477328937),(335,9445881514501053227183),(336,596747549912547503969776623657),(346,1819512527466668073),(349,76472417218844598107087000),(360,4685981958111276752969),(362,66524614721584),(363,99517144965267),(364,15237582624165011775561),(370,837769598330101906),(397,69520245219352135872135336),(408,1396149423549374502),(409,77078356138428422857965727),(415,990910129817165977),(416,120960709206217),(421,17613609734229285804599059595764219908),(426,108313439338637),(429,1139514621251829917),(435,1135011022027194523),(439,1819524075560099884),(442,207266465431607),(448,42540468506039465743199196474737180831),(453,77380661434346623051677854),(455,1035941177416278159),(460,548888),(461,1148555357825917087),(462,2150158273491089243907087965470759),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(468,9445881522749269713084),(470,1459212463857246212),(472,1139523419156750481),(476,77379554481075717401731192),(481,954875284611965060),(483,10604183649),(486,1130524467044843668),(487,589329282504815960586917822598),(488,12027736546106405347334),(498,1035945575865450695),(499,963883583378350214),(500,1035941177416278150),(501,1035945575462789254),(502,1035945575865442438),(504,5192928284427944672288918715408546),(514,15053020595190753755202),(516,923326993851793540),(518,1860056472676524094),(519,932334193106534532),(521,810742502202318997),(522,986377388634980484),(523,119860593524899),(536,140752589643931),(539,572010484828921878),(543,188022327484495),(546,1139543211976859805),(547,1139511872942481555),(548,120960709206212),(557,7674633757517367419025),(563,104465954168995),(566,64079746868077093224218708),(583,1153054010859290825),(585,959367336615452819),(594,981902380739747986),(596,77077544328550300773507217),(600,66801010733996155004666020),(619,1540278906014588947),(620,1891563526716874778),(626,999917325045104775),(631,8707881124070914588813),(696,140752589652175),(697,463909248687333417),(707,16174219366),(713,626473225859519980254772060317),(715,1860056472676524126),(716,37480722203628425615786028),(718,732917933985686871804041568292),(719,1697926886091186270),(720,1148557008301383839),(721,1148557008301703358),(723,1639378441399410732),(731,1135039063399170220),(734,13577312601638340788271),(735,4685981949314176983088),(736,4685981958111478079561),(737,13503521126143398363182),(738,138554573168781),(739,13503584176538181550126),(750,1080995317645164718),(751,1144046262788145326),(779,1017933926738911410),(780,1144052860663316666),(782,10920801280799883427865),(788,138004615635100),(800,1720444884026613847),(804,4685981958111276613694),(807,349852647469084756942318556027249520443537),(820,1013431976714674377),(823,1751936540138848260),(825,14352044320389790793794),(826,1787965337157812228),(827,9408839379524156366998),(828,1823994134176776196),(829,188029843783767),(830,7748447747163028619411),(831,188026622558295),(834,3547445),(835,207264250781766),(836,21761550277852453192908804),(839,14499618272979467206722),(840,828761847507329157),(841,3350805),(842,689132662241525788),(844,3514649),(845,3547417),(849,3186983),(851,13577312605487772540976),(852,9335070436322008604836),(855,3449129),(856,3481897),(858,3547433),(859,1783483730447679532),(861,1819512527466643500),(862,1842030525603495980),(863,14942340130748496445506),(864,3416373),(866,101717040627753),(868,3449143),(871,3547447),(872,9445872508950931800237),(873,3350847),(876,2287666510257906286612),(878,3547457),(879,8191183131675536384150),(881,2662693),(883,12064675088394053337134),(886,3023177),(887,3481929),(888,3514697),(891,3219821),(892,119687567288493311217205314),(893,1153054010859307153),(894,80273342496875),(895,981897982156013608),(896,900800198816596040),(900,3449161),(901,1139534415213011092),(903,1148555905367113890),(904,6936804533563708219540),(905,954843394345042004),(906,1134987379439861884),(907,9408979012007419617437),(908,1143994578694602878),(910,3514721),(911,1080944183911415920),(912,3383655),(913,3449191),(914,495452587550883862),(916,572019281995685929),(917,963850593599782998),(918,77380587498746592842129556),(920,8892344050210917433480),(921,819735405523927094),(926,3481969),(930,1035908187637710950),(932,3449209),(933,1139534415078768788),(937,684627416702812184),(938,1008886589873487968),(939,810728206269186100),(940,38387564232372776082063408),(941,657604719426961424),(950,1148557009375518910),(951,69822255308817260636004502),(955,122060489285782),(963,631418941572030871145016451222),(970,815235655193903188),(975,1153060607123661005),(976,76472860084835697019748486),(983,9664659485),(989,1153060607123431581),(994,1153045214564941905),(995,119860593524856),(1001,633894820027031418338370387996),(1006,1153060609002791125),(1011,138003609215111),(1012,711649014467035166),(1019,440756830163169145189180882972),(1024,66498779207020608142491780),(1026,900803498021822473),(1028,1148557009174143198),(1030,7268841412844082880644),(1031,1657454962584191024),(1032,824242854582845560),(1033,9408924968812025708689),(1035,1153060607526084765),(1037,1153045214430568593),(1039,12618036865012607426579),(1041,13208440776058034905161),(1043,10330568524683177787400),(1045,170430141227039),(1046,9445872508950931742893),(1048,9371914347487110922366),(1050,1540287703248609302),(1052,7859209291242790887558),(1056,990909029500231833),(1057,3800421132488084480022),(1063,77380587593326032837394460),(1068,911200342696493439755529879600),(1069,210560637919254),(1076,93695846661227923003334678),(1081,1441221703773904944),(1082,1148541615004549255),(1089,54406311020664021645164574),(1094,9408852908469007302810),(1095,9445872513899875238061),(1097,77075810226508334890238102),(1098,1153061706366836926),(1099,8486403092793753395252),(1101,8855473082259450224692),(1102,959367338091946117),(1103,45943830283361617287807000),(1104,69824827088921),(1105,9445818456959444811983),(1106,959382729979379844),(1107,7859263343234412232836),(1109,80273342496888),(1110,1139543211977179324),(1111,1396163716931960851),(1112,1013430876397756575),(1113,532369834232725859626782916743),(1119,2941049),(1128,210015244632123),(1136,9408663735841026416790),(1143,1139511323186667673),(1148,6752323575429251383431),(1154,732948756760454571309949829124),(1156,202317723689001),(1158,549700692145365843257385468049),(1160,9297992278594801811480),(1167,1540287703718486089),(1168,828761848849604741),(1169,855785096552554646),(1170,6936804533563372576901),(1171,115461677079162465094197310),(1172,108313439240333),(1173,1148536116574019782),(1174,3383639),(1176,3383607),(1177,1720444884228038718),(1178,7859263343236157448361),(1179,1153061708313116883),(1180,1153060609606951132),(1181,1144031963700273247),(1182,66498963570875804693971084),(1183,1153060609002537147),(1184,138003474981012),(1185,9408965504507206557855),(1187,1153061709319864540),(1188,1148536116573626521),(1189,3383679),(1190,6936791010669057171596),(1191,689133764974657566),(1193,69824827285535),(1194,1013428127551529110),(1195,959382182841196677),(1196,557130448407167381323044274318),(1197,1067469668241768532),(1198,990909030104211609),(1199,1148557009375428796),(1200,9408979015306290381007),(1201,9408979012007419617453),(1202,1013431426018943096),(1203,103366375415977),(1204,9408668240540568117398),(1205,1139528917520589001),(1206,1153061709319864508),(1207,77380144857966262831538351),(1208,210015244501047),(1209,1148557008301686972),(1210,9334908288592877338778),(1211,163281637924902),(1213,7379386762146062336052),(1214,631419243840446821342454792354),(1216,689132664657707060),(1217,1153060609002799292),(1218,1153060608666992819),(1219,9371635122109512581172),(1220,8855126288044705611828),(1221,262470492037476332793191841836),(1222,1139527816062607517),(1223,959370087072440467),(1224,7933005284632488460420),(1225,631407152995754114171500994708),(1226,117111478493331),(1228,1139527817807241364),(1229,833250047327371304),(1230,105015844151461),(1231,833258850064728118),(1232,9445872508949925167261),(1233,1139548704635600920),(1234,905324692453400711),(1235,9334881264245931221140),(1236,188031454339094),(1237,7010591510958125162646),(1238,1148522920622260386),(1239,990909029164671124),(1240,2629753),(1242,1013428126947205270),(1243,950360688727212182),(1244,9335052421375286984858),(1245,9445872500154973159629),(1246,1153061707440586911),(1247,9445872513899069612189),(1248,101166009729078),(1249,117112082866324),(1251,117112082473093),(1252,120960574963917),(1253,170432825581606),(1254,569517405582639575214419263636),(1255,9371954918370892693659),(1256,628941247698974383220349649038),(1257,77682818980671849376399508),(1258,10604445793),(1259,38387195238940657974698025),(1260,3449175),(1261,716156463525953656),(1262,6815127335798129937043953392230409),(1263,1153061709319880926),(1264,12101424440460393652249),(1265,572008833883758630),(1266,9445818456959444689053),(1267,1139514621721690274),(1268,1148541615004549240),(1269,828762948898160788),(1270,1540300898059345990),(1271,1139531116677685405),(1272,76774980719648479999344782),(1273,6789226077373397647508),(1274,1126024165750956215),(1275,3514711),(1276,210019539738718),(1278,860283745827127432),(1279,1139534965237235890),(1280,188570405363750),(1281,1013431426018943123),(1283,24181209932205710035435528),(1284,115457101750651048077934636),(1285,846777897297813668),(1286,12101573072442572193800),(1287,12101573072442572193860),(1288,1148555359906676799),(1289,93701159985642116536000550),(1290,12101392913613734617113),(1291,851279847053607069),(1292,75566055071195379098968221),(1293,9408830389920510238877),(1294,7379454324941129851014),(1295,828761849185280148),(1296,8117414155484079988869),(1297,756683907134595081),(1298,56829324605287432133439569433671221335),(1299,1396163716931960863),(1300,9445881522747994398879),(1301,1396220891536605206),(1302,1540340482491293783),(1303,122060220833942),(1304,1148518522441425049),(1305,9408965508355497320607),(1306,8117414156583860076691),(1307,7674638263315883761806),(1308,7464233777429770583498205906436162),(1309,8892267487367984693388),(1310,120960574455941),(1311,1126024165952250003),(1312,63475173286816934754680979),(1313,1013431976714641553),(1314,7859137221553789517971),(1315,1148548761762881695),(1316,810733701343641625),(1317,1080949675764555804),(1318,4868332964281059952613237246247048),(1319,7674534665130284777605),(1320,594278926303840326245927731336),(1321,8117553784115361456276),(1322,7010478906672111837326),(1323,999886538451083406),(1324,210015244443679),(1325,124258908332187),(1326,6494042135699504857224),(1327,7674552683927042113669),(1328,905324691513876628),(1329,76169374120719644240347284),(1330,5192923322692562657545197152092208),(1331,1720444883154165815),(1332,1013430876867526815),(1334,118211795779732),(1335,10920801280799883444249),(1336,9445872477612233072813),(1337,12101573059248230899720),(1338,1148531716178305178),(1339,7674638264415529607304),(1340,1720444884228038750),(1341,963857191877664901),(1342,8117414164280441471121),(1343,571990141716267030),(1344,1013428127752904902),(1345,118210789040275),(1346,900799093062967305),(1347,1148557008301441183),(1348,812143072746263358769669242888),(1349,896317493198864519),(1350,8191345248066774179987),(1351,8744265658176272465958),(1352,98966650126361),(1353,6826115061371030806663),(1354,101166278189191),(1355,828761849185116293),(1358,76473265944736015861588117),(1359,1153054010859249871),(1360,569509848836932697064733999257),(1361,1071983720074371111),(1362,101165338640517),(1363,9334881263145278742681),(1364,71937838568131166416920721),(1365,8523224525002509770911),(1366,77078355872688551347273756),(1367,207264250781718),(1368,41543060570417834259477853543242899606),(1369,846777897163235461),(1370,626464157218722869561510830228),(1371,138552693194873),(1372,16913170553),(1373,1153060609606951100),(1374,8855473099851636269140),(1375,8855401035659521876039),(1376,855771350442295391),(1377,959382182505652377),(1378,1022420481855627428),(1379,12101573059248096878609),(1380,1022418282630906004),(1381,968391031027835033),(1382,1067447680156934276),(1383,1148541614467629206),(1384,1017921279804940452),(1385,12101424440460393652241),(1386,8523224525002509566087),(1390,76773578771606326192816276),(1391,828761849185075333),(1392,1076461478293684399),(1393,633902378470018916152197423266),(1394,828762948898250902),(1395,824258248752439446),(1396,38387564200843729929641992),(1397,1148541614467727510),(1398,13577375657532561612848),(1399,1148555356684542047),(1400,77075810226509984157679766),(1401,1657386792527724585),(1402,8855121781692070961176),(1403,71939277553794800009076881),(1404,846777897163571333),(1405,954848893111279751),(1406,959382179284066437),(1407,828762947421675668),(1408,77380661380303427791585442),(1409,1135017067729715261),(1410,9445872500151751557277),(1411,138004548583588),(1412,9445872506202152796324),(1414,1720444882482872351),(1415,1153061709319749822),(1416,1612349146650828841),(1417,77380661420845722727334094),(1418,1139540462862303411),(1419,138003139313814),(1420,77075699505508196780597405),(1421,202317723689008),(1422,122060220211335),(1423,968373436358566035),(1424,2576128491667288936085707345477676),(1425,9408843898520101027960),(1426,846776247694557221),(1427,1153060607593251003),(1428,990910129817165981),(1429,1139527817807437981),(1430,1612345296145539113),(1431,1139534415078260869),(1432,7674777890300112208007),(1434,1148536116574019785),(1435,1004420928095117432),(1436,1612358493171146819),(1437,9371959419221405409406),(1438,6936791015617329299604),(1440,968387732626989206),(1441,1148557009375576286),(1442,9445881522747390484639),(1443,1013429776952729733),(1444,9335065929424987136153),(1446,210015244607582),(1447,210015244501051),(1448,990910129817288852),(1449,12101424440460527869977),(1450,108312969494662),(1451,3473529),(1452,544961945942654984),(1453,3088713),(1454,8523251546600273789063),(1455,8117535783463230546077),(1456,7932955736241568268447),(1457,76170591758968490734878868),(1458,1148557009375469775),(1459,1387137825308483604),(1460,8892262985418564313228),(1461,8154420226473410658320),(1462,59847953106111429574983815),(1463,65894390187793823386845316),(1464,1441214007326769193),(1465,1148557009375109293),(1466,981902380337037398),(1467,176480139853886),(1468,1148548762098712766),(1469,77078356138423475190014114),(1470,227057674731575),(1471,1139532215585316984),(1472,8781690634858913194150),(1473,828755250437603463),(1474,210022760964190),(1475,122060219670551),(1476,9335137992517053178015),(1477,8892262976071775912072),(1478,1013431975909367965),(1479,77078356138419626764943519),(1480,633901773896662832675353378978),(1481,170432825581590),(1483,207262103035942),(1484,8228216247351033626654),(1485,77078356138405333248000157),(1486,1130504673687797908),(1487,1040449725516660871),(1488,959366236432547868),(1489,8892267488467496321164),(1490,1080983771162443888),(1491,10469965849),(1492,968391031363379333),(1493,959382182505652371),(1494,116558836768798),(1495,77380661434356521609445582),(1496,1144052860663341242),(1497,8523395679379461947524),(1498,8117490733720443977873),(1499,9445881522748665798861),(1500,8892267488468435869836),(1501,9445881521099196719263),(1503,64382089111547529435299997),(1504,140204713058524),(1505,6493970066010503446663),(1506,1144046262788169902),(1507,170427993546777),(1508,122060220809287),(1509,1013429776952729720),(1510,936845489248256133),(1511,981899631557910648),(1512,631405037375556281070769217698),(1513,140202431144134),(1514,557137400726875964603970633879),(1515,981902380739747991),(1516,62871669684270893469147278),(1517,855784546662424726),(1520,905324692319182981),(1521,9335178533710866424028),(1522,188031454339142),(1523,1139534415078654100),(1524,572023680042197033),(1525,6789226075723727536263),(1526,6752269525636653138040),(1527,1860043277261791305),(1528,63778253305456582278062212),(1529,1035950523265114246),(1530,828749752879349895),(1531,828749752879423623),(1532,101165338624135),(1533,7674638263315883761800),(1534,626473225859556014000868442271),(1535,98967321780264),(1536,227055460081686),(1537,6789108968389319204997),(1538,6752265023136403062824),(1539,118211795796118),(1540,120960574890132),(1541,959367885968441477),(1542,120960574963913),(1543,314470925933311835585707712529),(1544,227054990180374),(1546,1035925232349929606),(1547,9445872506202488479932),(1549,828762948898234525),(1550,828761849185149061),(1551,968391031162069127),(1552,67405731727066671241920652),(1553,1008926177124515936),(1554,1540278906014588953),(1556,137454457340082),(1558,120960574963845),(1559,1657386792661884945),(1560,7268863942938726662278),(1561,1139548159443837116),(1562,1135039063399170237),(1563,122060489285767),(1564,9445881516150320652447),(1565,9445881505701805940886),(1566,2695489),(1567,7933059319583089041543),(1568,1657386792661942313),(1570,1139548160853287132),(1571,544983388365709337),(1572,122060220588179),(1573,846776247694557317),(1574,1153045213557809297),(1575,66525352976425),(1576,8301967182757513912470),(1577,9334881263145614286996),(1578,846776247090618516),(1579,9445881521099398504670),(1580,118211594543254),(1581,69521425950599287018160262),(1582,1067470223434088596),(1583,1148536116774953113),(1584,689133216293068933),(1585,707149264204210309),(1586,544759511306613043529272934533),(1588,77078319240440526988361918),(1589,1697897196391268360),(1590,9445881516150522241214),(1591,170434436251703),(1592,8892253978219175354504),(1593,1153060608667254963),(1594,2695289),(1595,8744747599968431546516),(1596,9445881514501254660255),(1597,9445881516149314142367),(1598,9335178530960543547549),(1599,1697904892972556313),(1600,905307647808536711),(1601,1139534415078768836),(1603,8302030215556687446044),(1604,9408979011457663238240),(1605,1148557009039925468),(1606,6789163011584847675537),(1607,117112082899092),(1608,1148557009039925461),(1609,1148544913002610895),(1610,210015244632119),(1611,1720444884228038711),(1612,1013427027905642644),(1613,122060220809351),(1614,999917328669073543),(1616,122060220833927),(1617,7859141737249454194841),(1618,8523395679382683246727),(1619,1035923583082487951),(1620,238052790689814),(1621,1153045214429700177),(1622,118211795820692),(1623,1720444884026638391),(1624,123709823778911),(1625,227059285286982),(1626,8191322758109539254407),(1627,1139548704904274066),(1628,1139527817807241369),(1629,1067474069576982676),(1630,1139528917520195737),(1631,15033368601),(1632,3448953),(1633,12101455965657785245703),(1634,9408663734191356371094),(1635,100617462030484),(1636,981901280825409620),(1637,631422264494694302494345109649),(1638,824258249356419222),(1639,8301958157414907936913),(1640,1144046262788145329),(1641,55617266207344130883035289),(1642,10604380257),(1643,981897982155882520),(1644,959366236768223379),(1645,981889732597473426),(1646,1013429776953188487),(1648,1860034479021023257),(1649,999917329071923353),(1650,77380587633858430155210914),(1651,762648444787387575371703951380),(1652,67103426485186169287098510),(1653,1017926228882333860),(1654,131957436235919),(1655,1540300898059345942),(1656,235851553103894),(1657,227057674674207),(1658,549710364806472495737670254724),(1659,1540282755446333513),(1660,846777347407683748),(1661,100617461899397),(1662,950360688592978068),(1663,77078245372382394145038486),(1664,9372085538152712339582),(1665,7464832944337904382840132212473897),(1667,990909029500002437),(1668,8117526774614708363397),(1669,13208364209364596613161),(1670,1071983720075411495),(1671,589329282504680839952236593287),(1672,9482765963555997745204),(1673,5192928284428645675588068839227554),(1674,1396163717401862163),(1676,101165338615944),(1677,1396172513494884393),(1678,9297875169613139968124),(1679,10920936392637465042952),(1680,12101528030949210136644),(1681,1540314092601532489),(1682,981897982156111924),(1683,7010591510957722427527),(1684,54709649410832983379918876),(1685,67706782689426603701436470),(1686,7342691439533838475398),(1687,89462835188960216867962903),(1688,8892371075658985758865),(1689,60150036978056947540492422),(1690,9445746397715535364253),(1691,1135026966690889852),(1692,1139534415213011140),(1693,1139534415213011077),(1694,1035947774888738918),(1695,101167217795220),(1696,13577312605486631723077),(1698,1697926885419704361),(1699,1540314094212227159),(1700,1148522919883980959),(1701,6678523090535292575892),(1702,1540287703248461831),(1703,8191286701271551254663),(1704,59243416400319521383055493),(1708,1139541010336301218),(1709,631424986754742959874925387929),(1710,5131994374424140835062396730089526),(1711,9445881514501053210783),(1712,77380661294707545201696918),(1713,828755250437587089),(1715,92369178075176),(1716,6494042131301458346120),(1717,6420241645857945133211),(1718,626464157218677831915835392145),(1719,860288145685758111),(1720,84628017435285879810891796),(1721,981897982155915292),(1722,77380587633858429484122274),(1723,6678405983748827086872),(1724,815244451555385360),(1725,9408848406517640323168),(1726,6641507992001781465140),(1727,999886538518151231),(1728,1013432525396369528),(1729,76472675504795624666333293),(1730,55617081744409742328144007),(1731,76471347316702669704560802),(1732,8264965591174996852832),(1733,1720444884227702831),(1734,626455392838612595821153370271),(1735,6789226074075533926550),(1737,9335137992517187502287),(1738,549700692219197857197899096214),(1739,1657394489444892719),(1740,13577312588991809560613),(1741,824246153117728888),(1743,623994324093648022934819766405),(1744,42372976196676532995588376372647837832),(1746,75566202455965444049256580),(1747,7822243731756700311687),(1748,72544367756494956485927066),(1750,1148540514217484408),(1752,711638568166678583),(1753,139648446742553),(1754,11342110805),(1755,631424986754742959875395149974),(1756,5866771765802279403640),(1757,77077802650506481966006431),(1758,60150848751903525773131908),(1759,8892344073304957091960),(1760,6752310067929776644246),(1761,1153054010859290829),(1763,6789226075724599992467),(1764,1153061707440685215),(1765,8117553768172308562060),(1766,76473782453573928690876536),(1767,1139534415615606904),(1769,77380587633858429014261917),(1771,963883583378350223),(1772,12101501001654058950673),(1775,711634717661126679),(1777,9408843892472384053320),(1778,77380587593326032367927453),(1779,9408699760789754757279),(1780,8892267488468435869832),(1782,12080578645),(1783,77380661434336727245512800),(1784,123155772080153),(1785,1139540462795194525),(1787,824246153252077704),(1790,9445746396615621025951),(1791,9445872497402972487837),(1792,69823804974946434722029711),(1793,123157382332441),(1794,8523220018653901873302),(1796,9664659553),(1798,628946084324707155508800635039),(1799,5645361291824506896504),(1800,9371774752393350267028),(1801,139648446742625),(1802,109961632350233),(1803,77380661434348271983411359),(1805,7379386760500889067592),(1806,92369446043673),(1807,100066027552793),(1808,98966515908633),(1809,9408915957763271942264),(1810,1130507972356915350),(1811,5192928284428313593659592614863005),(1812,15033630840),(1813,10469965921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601695,get4 s2601695 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601695 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb446185bf02ed 0x246c454890701de 0x244c42882c10cc2 0x37b401380c30cca) (w 0x7c3eb80f3016e 0x2044708401f80e2 0x254c443832519f6 0x3bc05b801f0ff6)) (q (w 0x30c330891b00e2 0x1af200fcded004e 0x1c42013c2bd0572 0x36d400f402d93ce) (w 0x1c62968556803f 0x11e445840b789ea 0x7e300801e8187 0x3164f38b2704e9))) (q (q (w 0xe9206bc0190fd1 0x3ce00a8019001e 0x37920bbc5f10c6d 0x1e043e7850f1a62) (w 0x127c52041938fe2 0xae66c58b20836b 0x22d215ec1cf0ff5 0x10c11243a580da)) (q (w 0xfe423582b88087 0xd1c1c880fb097e 0x1bc45b382eb02ca 0x1acc360894b0d32) (w 0x1b412586ad0d56 0x17ec55540fb8582 0xf0408d84b9156a 0xae6419876f1b36)))) (q (q (q (w 0x1f1c175c4810aa9 0x37cc2b483bb1b02 0x7ec15c85b106c6 0x1f5c2d0891b01f6) (w 0x7940ed87fb0f16 0x230c2c08913039e 0x79c47985010b06 0x235445489070abe)) (q (w 0x21441978887003e 0x266207dc7b310da 0x12ea1a3c109093e 0x180c42b43ab8072) (w 0x183444789468837 0x1ef428787128883 0x12ae00b800d0026 0xc72276c60310bd))) (q (q (w 0x1e6a2dfc1f703ea 0x8d413a46718c06 0x3ec0f386708d03 0x199432f88f68d07) (w 0x1a7630180fa8d1b 0x8e418e85f50b25 0x26c0d5811b0eae 0x1f041318a4506c6)) (q (w 0x76c280876f0ee6 0x217c43187e303ca 0x49409585bf0d3a 0x1ab6197801f0d06) (w 0x6aa359c5bf0edd 0x155235cc0950236 0x1dcc28084911352 0x1a7442f886310ba))))) (q (q (q (q (w 0x1ab40b2806d00ce 0x24b43a8869b0d06 0x7c07d860b0e8e 0x6c45a380ca8d07) (w 0x1a0c5ff469d82fa 0x1a0e07d841b01f6 0x14dc356c0b30389 0x13d42828cc88d7b)) (q (w 0x71422680d08d83 0xeec2b446c38166 0x1a0c33846c78b5e 0x142c3e340fb81f6) (w 0x161407d468389f2 0x13e42858d7281f7 0x143c0f387ce8dab 0x64e41081928dd7))) (q (q (w 0x1bd628085090f95 0x1aea34ec0950d39 0x136235dc34906a2 0x14e468944d98a46) (w 0x3812381c60d0cc2 0x1d45b6470782a2 0xd141ca88588e1b 0x345403188268e23)) (q (w 0x1a6c4a583cb061a 0x1d443a38c7f0d9e 0x4bc18180e90c16 0x18c2c4886a80c7) (w 0x9042b5860306e6 0x1f8c37a870280c7 0x79c0e781db10c6 0x21c41e5c01f100e)))) (q (q (q (w 0x2172031c0630c06 0x3ec03186030b16 0x1c6e084875680c7 0x21c42488cb116f9) (w 0x76c1e588630dea 0x21743b9801f03ce 0x180c41e8d7100ce 0x1d443a3869b104e)) (q (w 0x18e07d80630c16 0x3322033c1091469 0x1c0c48d43cb8902 0x230a39fc8330ff6) (w 0x1b3434c8d710b06 0x20ac39f469990a2 0x7c46a85011726 0x32fc09786990ebb))) (q (q (w 0x18e031858501f6 0x3ee3cd86030f65 0x143c6e9406380c6 0x1dbe2ec857e8d33) (w 0x28923bcc60311e5 0x27e42f885f5170a 0xc8242cc92d1296 0x180c3eb488f8bf6)) (q (w 0xae2497c0f51163 0x20cc3fd8b0504c6 0x14044978603110e 0x24be19780630a4e) (w 0x182c3a3815f1801 0xe7a0afc0f50fae 0xeec20b80150032 0x140415c49458782)))))) (q (q (q (q (q (w 0x20cc5828263057a 0x57e0af8603110e 0x2e242fc8151079d 0x8d41318aab0d66) (w 0x24bc0af42b98b9a 0x26da0afc063065e 0x266407082171b12 0xb0428788b914de)) (q (w 0x212c077858311e2 0x64a1e7c0f50f9e 0x1fc435a83cf03ca 0x23cc30588a10ea2) (w 0x1614197815f10fa 0x23520afc06301ea 0x7c0af81938c06 0x8d46ff415f83ce))) (q (q (w 0x4941b186b2879f 0x1ace42c8c010c6e 0x24be29689450975 0x2e411c815100b9) (w 0x25141cf809107c2 0x19c25c80a10136 0x2ad42f9860f0356 0xe7a4a8c59306b6)) (q (w 0xb8c0a884b90782 0x254455586df0bf6 0x1b7c29b892e8dbf 0x1bd407782bd125f) (w 0x3d43eb8833003e 0xcbc30188870b06 0x57c31e866b0b0a 0x64e00f819300c6)))) (q (q (q (w 0x57c0c986650ef1 0x5e4389415f83ce 0x64e0d381ab012a 0x29ba4a8c15f1c41) (w 0x145c35a86b3042e 0x217416087510e8e 0x160c41e860b0dbe 0x3bc4358585065e)) (q (w 0x1f8c42b880700c6 0x217c280886d1142 0x1ace4a8801f02be 0x1624247832f0571) (w 0x14044a886b31bca 0x7c403885f097a 0x57c45087e310ae 0x26da15cc15f1c06))) (q (q (w 0x1e843a5823902a2 0x1f042c2832f125e 0x3bc335850103b6 0x7c42f863d00c6) (w 0x22843f18857100e 0x3442247c2b902be 0xae424785e103ce 0x127450c415f82be)) (q (w 0xd2a15cc50f0c1e 0xba40b182430436 0xb043658a7f0d62 0x241c48988511726) (w 0x3a409785850c06 0x160407880f90606 0x182c670874681e3 0x3c443680f986e6))))) (q (q (q (q (w 0x1ee2078c15f00c6 0x57e3ed87cf0b42 0x25120b1c6030e7d 0x57c3e1421b893a) (w 0x90e38187b882bf 0x1de428781cf02c5 0x18c07a80f11162 0xba6301891282c7)) (q (w 0x1bd46e481cf0fd9 0x58c46c88cb0cc2 0x18c07a80f1003e 0x1834514869880c7) (w 0x58e5cd89a081eb 0xb1c05883890561 0xd2e6b685d70456 0x18a247c5d51289))) (q (q (w 0x1404381406383ce 0x1a662858d248b13 0x201c42f85891c05 0x18c0788871003e) (w 0x1a62031c0631522 0x7443f140f189f2 0xcde19b83648d33 0xdc1b2c0310195)) (q (w 0x18e03180fa8d67 0x2bca07dc1370985 0x18cc2ae85a508c2 0x1b7e0568958826f) (w 0x32dc187849d1851 0x15540df81c51796 0x1c0e45580ad0a02 0x27c2598d6f111d)))) (q (q (q (w 0x360424580cb0866 0x2fdc05680730e06 0x72c0ef87fb0f16 0x204441985010222) (w 0x45408288ab0472 0x1de408888b10c06 0x180c5f6470380c6 0x251422c85548e7f)) (q (w 0x13c1fd857f08c2 0x51411c816d00be 0x24f2497c4bb074e 0x254601b80311bee) (w 0x11cc2dc87411881 0x24bc3c5857f0de2 0x5b411c8073009e 0x180c40888ab10a2))) (q (q (w 0x22c44a8873f0bee 0x12ec25a849f093a 0x1fa2174c2e90a02 0x2fac0e58175010a) (w 0x24ba39fc32715fe 0xdac1cb86db0e12 0x204445582390642 0xf0448988510582)) (q (w 0xba41a6873f0c06 0x17ec2fb849f093a 0xba628084b50976 0x18dc6ff83831c49) (w 0x5f422c85488e7f 0x27440de81c50afe 0xd8c1ad8d6f1c02 0x1de239fc1f90e7e))))))) (q (q (q (q (q (q (w 0xba6381806305d2 0x543a0c45d00b9 0x1ec0a282390afe 0x230c3d083db075e) (w 0x17dc24e86031066 0xba4381874b17ce 0x2512174c77900c6 0xf6e307892707c2)) (q (w 0x8e4190836b1852 0xf843a0857e8e07 0xc3c36f87728e83 0x320c1d38703158e) (w 0x1d3c37887471296 0xc3e435886d0c16 0x35bc2da81ef072d 0xc843a08d2506d6))) (q (q (w 0x17cc2fd85f7093a 0xb040e587e3061e 0x201c181899b02d2 0x7c34a81110a02) (w 0x41408a87570472 0x182c3a886dd00c6 0x2a220b4c86d10d6 0xe9c0b9805f00e6)) (q (w 0x1bc40b489b71906 0x21ac436860b0e9e 0x41408a87570472 0x160c42e416980c6) (w 0x1d5a0b4c87102d2 0x2f9c3a5849f0782 0x3204497885c83df 0x12743a786f103de)))) (q (q (q (w 0x5a43a5860b0bee 0x218c031850110da 0x149c557416985d2 0x4940a087e30c16) (w 0xba4438886d02d2 0xf14386416980c6 0x118421383f50932 0xe9c1f78d4f0aaa)) (q (w 0xba605680ca83df 0xc3e0b485850655 0x1b1c6a784990aa9 0x25c403d85170abe) (w 0x7ec5fb81731296 0xe5c36c87fb0dae 0x2e0c42882c10396 0x22ac3eb8373069a))) (q (q (w 0x180c48d8913110e 0x3bc08281150222 0x5a4187816f0a02 0x3ac259430f80c6) (w 0x6fc0e281ef0676 0x1c341e28be5015a 0xcee0ef877283df 0x1d3c49686f103de)) (q (w 0x162c42e860b0e8e 0x1d5c088832b0462 0x254c3f18105022a 0x7be438886d10ae) (w 0x14040f78bf70675 0x4543ab801f0d2a 0x254c3f18063020a 0x5a4187887110ae))))) (q (q (q (q (w 0xc4549875683df 0x2f9c24f816d02de 0x5a418781ef0e96 0x180c45541ef80c6) (w 0xc3e11187d68463 0x444118813f0c06 0x22aa118c105022a 0x127c5f386030782)) (q (w 0x8c603182310e96 0x1fec366852719e1 0x180c48d88870eba 0x18c0b48231027e) (w 0x2cba118c1ef024a 0x4e409f8757022a 0x21c442b89530fc6 0x5a403181ef0462))) (q (q (w 0x5a43bc886282d3 0xe8c1cf8c8282d3 0x3c00c81ef882e 0x15c43ee8489002a) (w 0x8c633285010aba 0x381413a433b82d2 0xcee19d87788b17 0x5a419d823110c5)) (q (w 0x18e47008d5882d3 0xc8471282e112b2 0x13b446a433b8abe 0x162a276c01f02d2) (w 0x18dc2d885f50c22 0x160c3e4458b8c76 0x5042c584eb04aa 0xf3a2dac7bd0f72)))) (q (q (q (w 0x143c31b885903ea 0x12ca1e7c51d0b6a 0x22ea2dac4f9093a 0x712366c78308e2) (w 0x2c436181bd139e 0x1b660c383428d87 0x20aa258c4b10ad1 0x1a446146df9262)) (q (w 0x12742fe40698f16 0x1d0627c8cd68e07 0x339a3aec5f30965 0x17ba3bcc4b901de) (w 0x1f7623f8d9308b2 0x104e2b484130971 0x21c242cc52b18ad 0x14045e088b18c06))) (q (q (w 0x24be2a38c38924f 0xafc2f784830f01 0x76c3db49518566 0x17cc4ae8bc1109e) (w 0x218a4acc5011272 0x142c61149798c06 0x32e419b497f89f2 0x25cc24e888d12ba)) (q (w 0xf842bf43378a02 0x154a1f0c5d9046e 0x36c090499788f2 0x26a620b83a29333) (w 0x3124b0c53512c1 0x2e422f49b3905a 0x31ec4978de68173 0x27161648bd8936f)))))) (q (q (q (q (q (w 0x1cc3ab49cf84c6 0x5b424f8bf093f3 0xe7a4fdcd07096a 0x27ec25d813f0272) (w 0x24bc1c04a059a0e 0xf421c0c60d18f6 0x15b414c84430dce 0x4d4323830713da)) (q (w 0xc1e28e8cef06e6 0x3ea1e8c1111409 0x143c5024025804a 0x252c18344438222) (w 0x2f62183c931125a 0x7122b6c0cf051e 0x120c3b5876701ba 0x12e2323c451089a))) (q (q (w 0x213a17bcb0905ee 0x1b9e5e0887103c6 0x1eec427c1e30f7d 0x1f024f6c603107a) (w 0x79c0f1879b1972 0x289630189390be6 0x1e4406e8ccd1365 0x78c3e187b90f7a)) (q (w 0x252c52c897103ce 0xf0428e860b0e8e 0x1b9c51287bb05ee 0x24e44c185f30c06) (w 0xb242b640dd8b52 0x2dac4f380bb0906 0x1f0425586d50f72 0x186c0eb81e303d2)))) (q (q (q (w 0x15b6285850f003e 0x2cc10789cf04e9 0x1ee45b584b10906 0x7a43e084ab0daa) (w 0x17c42fa81d703c6 0x180c2b68abb127e 0x186c06e850f0a16 0x1fc206ec5a9003e)) (q (w 0x20841c084ab8396 0x143c4bf87cf12f2 0xe0606e85e11912 0x1e022b6c2c904e9) (w 0x76c1b586471772 0x2544439839703be 0x1b744a58a590fe2 0x174c30587510e8e))) (q (q (w 0x1f3c1aa83c1128a 0x1eec41689e705ee 0x17cc307860310c6 0x212c41085a91272) (w 0xd1406e838111ee 0x1e0424189ce86ab 0x72c3f880bb03be 0x25fc3e7897913ce)) (q (w 0x20841aa850f0a16 0x120c4e2435581ba 0x1fc405d81df0f02 0x9d43a3894b14b2) (w 0x218c258820f0c16 0x142c4bf87cf0c06 0x260c2f885f50a1e 0x23dc1aa8abb127e))))) (q (q (q (q (w 0x16a406e88210702 0x22c33d83fe81bb 0xe06301886a86ab 0x174e3df87bb17fd) (w 0x22c0cf8d4702d9 0x1f243c880b308c2 0x1b5412a854f0f72 0x19ee275850f16d6)) (q (w 0x18da373c08b07fd 0x8d439f475d8eba 0x22c51683fe8e7f 0x153c23084750eea) (w 0x21dc1da875d09d6 0x176c6af475d8a3a 0x1c9249cc9e7105b 0x1eec1c04725843a))) (q (q (w 0xe0606e81e30faa 0x28144328bef10b9 0x201c3e0850f01ea 0x180c43887e30d2a) (w 0x3d63058747003e 0x4fc20983c10e31 0x2c40e285f10be6 0xd8c6ff8a8d0c66)) (q (w 0x1ffc3ed878f0a1e 0x16e42d2865b1076 0x145c2a68c410bd2 0x7a40f181d701ea) (w 0xe5c1b5874d0e7a 0xb0430587510dba 0x3d60f38671068a 0x1a2435b846f1b31)))) (q (q (q (w 0x91445780210cea 0x1f4410e8d1f1a9a 0x34a414b8a2906da 0x1e443de87b904ea) (w 0x1eec1af83590fb6 0x7a40f181d701ea 0x1ad436781e70732 0x1b741cb8747125a)) (q (w 0x1cf458d83450ea2 0x3d6160860b0e9a 0x2174353873f1135 0xd6c2878141140a) (w 0x201c3e088570d2a 0x7c25e86030fc6 0x21cc31e874d0e7a 0x182c3a886dd01ea))) (q (q (w 0x75c0f185d30582 0xdb61c080dd068a 0x50470285970fa1 0x1ee43e189e705b6) (w 0x1d1c1b687bb0f7a 0x1b7407a88730a3a 0x174c160860b0ea2 0xe041a281d703c6)) (q (w 0x18c53c87aa86db 0x14741b687910f76 0x182c3a3894b01ea 0xe040f381e30ba6) (w 0xb4c151829e81eb 0x18dc287884e853f 0x231a1b6c8550c1a 0x1f6c2378111140a)))))))) (q (q (q (q (q (q (q (w 0x1834579883b0ffe 0x104e31d86370b4a 0xa7c579846117b1 0x25b42a385a50b62) (w 0x2dac3ed87b90166 0x186c287850b0daa 0x18dc20989a2853f 0x75c0f181e9053e)) (q (w 0x1d3439e836d03ce 0xe0407a80dd0c16 0x1fcc1e888ba853f 0x1d741e787d1104a) (w 0x160c3d5436d925a 0x25c4237836d0f46 0x29942d285bb15e6 0x1cf43a3894b0c76))) (q (q (w 0x1c7416081d70e9a 0x79c28e860b0e9e 0x79c0f1867b03c6 0x24b438e81d703d2) (w 0x27b430587470e9e 0x3d41c0829f0a3a 0x45c25c40f58c36 0xf2410e8252853f)) (q (w 0x28a445c88eb0c16 0x21f44bc89e71082 0x72c3d487f11bde 0x16bc425882103b6) (w 0xdb607a88f7128e 0xe063e787bb12f1 0x25e21b6c0f506da 0x72c3f885471272)))) (q (q (q (w 0xdb4287897f0f9e 0xdb607a882111ee 0x33321e7c0f512f1 0x76c3f887a90282) (w 0x21cc1cb887d06ee 0x20841e789e71362 0x23c4160836d068a 0xe0407a884b01ba)) (q (w 0x151c255436d81ea 0x1cf42f285b913be 0x212c30582c10e9a 0x25b42d280dd11e2) (w 0x18dc28787cf12fe 0x3d41b688f70c1a 0x1d3439e8aec879f 0x1d541f0860b11d6))) (q (q (w 0x42c08f80c51846 0x16942d885af0c1e 0x18ec31b81770e5a 0x16ec39241779042) (w 0xc2c55184c687a3 0x3382185c55f025e 0x17942dc830b0c7e 0x24b43a886cf0b4a)) (q (w 0x182c3a6873d0e8e 0xc2e09783d111d6 0x45c192814115b9 0xed41ea86e687a3) (w 0x13644c5846b1172 0xd240ef81910f02 0x1d2436e839706a2 0x10f447688990ea2))))) (q (q (q (q (w 0x2bb4475860b08c2 0x104e1608d9715e6 0x1ea42098cc10e75 0x169416083730616) (w 0x104e08b8d2a8617 0x104c21ec1db0f51 0x4e40e2430b8616 0x103c3c089fd0176)) (q (w 0x77c02f87f10a2e 0x92c52c897107c2 0x351435a894b11d6 0x182c41087510e8e) (w 0x1ad42ce443d887a 0x1fc43a88d6f1b12 0x104c3d488a10c16 0x9d4055843d10fa))) (q (q (w 0x12c40fd820f0426 0x18d42f885f50c22 0x13ac285897f0616 0x63c301886302ee) (w 0xb041e7836d1042 0x3d442580dd11e2 0x13c206ec0f50702 0x19fc4fd40f584c2)) (q (w 0x986039816a82ef 0x2914361809513f1 0x5041c182c91772 0x1f8c42b850f1ada) (w 0xc2e3e08773100e 0x240a1b6cb4d121d 0x2c44e743819212 0x49e09384c4879f)))) (q (q (q (w 0x28341fa80650759 0x96c2cc443d88de 0x10f41e48d030b8e 0x19cc34786e10e5e) (w 0x313c2378a390b36 0x1d3439e874f0de2 0x44425d425b8c16 0x15a42af8594887b)) (q (w 0x92c1d385a503f6 0xb0c0358ad30bd2 0x19bc37042c387de 0x5de0888176898f) (w 0x1f6c1da850f0879 0x121c1aa443d918e 0x121e2c0890086ab 0x1c02278c60310b9))) (q (q (w 0x1f522cbc1c5027e 0x16763fc882f0886 0x6c6ad832b17ed 0x4442c187b90ed2) (w 0xed468388410976 0x250c55a45d3932a 0x160448f884c8c6f 0x21143058747125a)) (q (w 0x200c2878111140a 0x75c3f081e30f7e 0x12e403f88a48c7f 0x8dc14e8945149a) (w 0x250c4be839b0a7e 0xf141e4884d0abe 0x18fc335860d0d0e 0x2114131826d0162)))))) (q (q (q (q (q (w 0x143c0888a051ada 0x200c3df87e10ee2 0x75c305854b01ba 0x3d231fc1e903c6) (w 0x16043e840f599ee 0x16043f9466f8792 0x19fe32f84868cf7 0x35bc35bc2c90d85)) (q (w 0xcac41287830b26 0x31f41b183610b02 0xbfc18546e78b52 0x9fc3238b6703f6) (w 0xdac1c9839101f6 0x25c450489450782 0x183c31284b90c8a 0x19fc37385f30bea))) (q (q (w 0x130c092816b0cf6 0x17c032866f0222 0x330c1fa83fb0792 0x10042118425083e) (w 0x12f430d854f01ea 0x1d443428749003e 0x1d3c38e86f1125a 0xe640f481e303ae)) (q (w 0x197c1b6863f03ce 0x1d1c4a5854b01ba 0x19bc26040fb8c16 0x9fe3058747125a) (w 0xa5c2e18caf0739 0x209436687f31ada 0x2d3c15a82490b02 0x1ad41e483f3090e)))) (q (q (q (w 0x1d1c4a5836d0ea2 0x1cd423484630c16 0x1afc13f84c10222 0x24b407d846308d2) (w 0x79c1cc81e303ae 0x37432f836d0c7e 0x182c3a3894b0a96 0x13040f1866e81f7)) (q (w 0xad63058747125a 0x160443f88ef112d 0x28241c9802516ce 0x1ad415a864512e2) (w 0x79c4a587510d0a 0x11c48f840303ae 0x1d1c49684c10986 0x3ec48f84870c16))) (q (q (w 0x18fc3058747125a 0x962a580dd0cbe 0x78c012850f04fd 0x35bc70d86c2804b) (w 0x98c1648141148a 0x143c0888d6d10ee 0x20543f5877b060e 0x12f401288c70f92)) (q (w 0x78c0eb860b0e8e 0x152c06e865f03d2 0x1fc38f40258b1a 0xa743278a4d02f2) (w 0x25f4092839b046e 0x2afc47d84c30abe 0x9b40588687078a 0x143c0888d6d04c6))))) (q (q (q (q (w 0x20bc3fc87890c1a 0x94335859d0faa 0x24b42a580dd097a 0x78c0eb860b0e8e) (w 0x34bc1bd402583d2 0x1b4c2d3825d04fa 0x171c39787370dee 0x100c14d84c3123e)) (q (w 0x108c38880f5072e 0x1a9c2a78af309d6 0x75c00f861b08de 0xb040f3839903c6) (w 0x151c1aa8014808f 0x341c2e985b50036 0x1f243b483b5132a 0x13c207ac60d0f72))) (q (q (w 0x169407dc63906c2 0x1cf4484804715e6 0x24b43a7871d0e9a 0x1d4436e86b50e8e) (w 0x378c2cb425d8c16 0x3ec31685af00ce 0xe2412e846114be 0x1fac3bd8d6d0162)) (q (w 0x11c0f481d7102a 0x1784335863d0c1a 0x1d3439e89090a96 0x1d1c496874f0e3a) (w 0x182c3a886dd0d6a 0x3d40888c090222 0x11c0f481e303ae 0x1784335863d0c1a)))) (q (q (q (w 0x94484854b01ba 0x1c743a6873d0c7e 0x1ad43a3892d0e9e 0x3d630587510dba) (w 0x32c142839b05a5 0x2cc23e808b01a2 0x1b545b587b90f92 0x183402380f50a1e)) (q (w 0x1784484866b0c7a 0x37430d863f004a 0x1d4435a86dd0a96 0x1d3c38e8747125a) (w 0x75c305874d0e7a 0x1eaa012c1e903c6 0x127466b891f07c2 0x12ec25a83bb0bee))) (q (q (w 0x3843a987971ada 0x19c207ac3470a1e 0x24b407a80fb823a 0x1d9c4ea860b0e8e) (w 0x79c0f1879103d2 0x9762c687a281eb 0x335a07ac1e701ea 0x7c46b6849d0736)) (q (w 0xec4306850f0f2e 0x183402387a301f6 0x3d433587b10c7a 0x1e643d687910ece) (w 0x152c06e802513aa 0x24b43a886b50dba 0x1cf43a7871d0e8e 0x78c0f3860b0e9a))))))) (q (q (q (q (q (q (w 0x17ac068402583d2 0x2c416483f900be 0x4442438d6d0792 0x1f6c41d878f0a1e) (w 0x12f432f893b087a 0x85c51540478a3a 0x1f442af857f0cba 0x1f0c1e284bf0792)) (q (w 0x16e42108a3307ea 0x1f546208af304b6 0x1d4436787bf0f72 0x1d3439e874f0de2) (w 0x146c28e85170c16 0x348c42640f58a32 0x2c41c48943038a 0x200c3f087711ada))) (q (q (w 0x3ee088850f0c1a 0x250c0e28d2311f5 0x1e246b680b10712 0x7c6306882f0ff2) (w 0xe5c12dc5b91421 0x7c41608c410e22 0x3d4287811101f6 0x1d4436e801f0c36)) (q (w 0x1d3439e8747125a 0x11c335860d0a2e 0x78c0f480250a9a 0x182c3a786f103ae) (w 0x1a2207ac54b01ba 0x353468f821d115e 0xf543e1801d0fa2 0x2bdc5198d4f081e)))) (q (q (q (w 0x26542e985b90daa 0x1f243b482c11882 0x1efc3de87b90faa 0x24b43a886b50d9e) (w 0x182c3a6873d0e8e 0x250c2ca40fb8c1a 0x20543f5877b1ada 0x3ec28781110ba6)) (q (w 0x11c335860d01ea 0x1d3c378854b01ba 0x78c0eb81e70c16 0x942a6851703d2) (w 0x31f41b08670808f 0x197c3d88af30b4a 0x1e643c887b70c1a 0x9428e854d008e))) (q (q (w 0x1d3439e81e703c6 0x962a580dd0c16 0x35b2023c0150745 0x182a07ac11108b6) (w 0x5dc3dc40fb86ea 0x1f220bbc7eb0fbe 0x3d640a877b01ea 0x1da43dc81411919)) (q (w 0x357464641f18f86 0xa6e2c7802484ff 0x1f4215ac32918a5 0x161444b43078b0a) (w 0x1a1c1e48307056a 0x7c0f186030d2a 0xc2e1f7860b004a 0x9fe3f2827f0ee9))))) (q (q (q (q (w 0x143c1aac5910f91 0x4fc114870c86db 0x112c04a8a8d081e 0xb1c52680c9089a) (w 0x1dec0448d6d0162 0x444604881501ea 0xdb40bb81e906aa 0x152c0f1829b03ae)) (q (w 0x182c3a3892d004a 0x331c43b40f58616 0xca44c687b882ef 0x2632114c7e303c6) (w 0x135c003429b8652 0xfe4011806f0d16 0xe641e48d4d07ea 0x1dcc1a588648047))) (q (q (w 0xc1c28782b5100e 0x1d3c49686f10046 0x7a434a860b0e8e 0x7c301822903c6) (w 0x147c0ae80250482 0x384a037c0f50a9a 0x180c4388329131a 0x3d428e802500de)) (q (w 0x1f8c117887080df 0x7c4287898d04fe 0x266c0f181e90d2a 0x90400f806f0c06) (w 0x147c28e8517004a 0x110c3e0406f81ea 0x7c65308329100e 0x7c442e829b0f91)))) (q (q (q (w 0x180c11481e30d2a 0x3d428f8025003e 0x24d425d406f80de 0x3d608e850f1656) (w 0x3d20f8c65f1c4d 0x78c3cd879106c2 0x1bc012860303ce 0xd7c5e889e6804b)) (q (w 0x1be4b382db0646 0x349a07ac3231319 0x3c1d142299ade 0x21f45f4868c845f) (w 0x9447580dd1096 0x12243bc8d2484ff 0x145c3ee8559128a 0x252c43989710566))) (q (q (w 0x1d443a386dd0d0a 0x199460b83450c16 0x16a45f185f30c1e 0x9fc493841b0a02) (w 0x21cc15987dc8537 0x182c3a886dd0cca 0xc1e1e48a14856b 0x20fc43f88770f3a)) (q (w 0x182c3a786f1056a 0x257417b83a7128a 0x183c606829b12b2 0x305c5f183450be6) (w 0x16a413f85010cca 0xa6e012897884ff 0x37432f882107a1 0x4746f842b5804a)))))) (q (q (q (q (q (w 0x12ec0ed86ea85ef 0x1b41fb83a705ee 0x1bc43f882b50f52 0xf243a3874f19e6) (w 0x1a3442588b90c16 0xad614d802501ba 0xad2185c6790d75 0x9fc01288eb0b1a)) (q (w 0x16ec11f427f8462 0xad63068136847f 0x157409b879f1a01 0x140415a85010ae2) (w 0x92a15ac74d0e7a 0x1c1413e84770182 0x107421f868f0b32 0x1cf43208aed1882))) (q (q (w 0x1d3435a892d1296 0xb0430587510e8e 0xe9c58440c18b76 0xd2e57989e10b4a) (w 0x2ffa1b6c27f0b29 0x9442585011082 0x94441e437586da 0x17cc54e85690c72)) (q (w 0x1bfa128c0ef0bee 0x1f8412885af0186 0x303460485b5039e 0x182c3a88685076a) (w 0x212c28083750f32 0x25e2061c36d004a 0x284a128c0251082 0x24c41ff844d089e)))) (q (q (q (w 0x1d54355807b07ae 0x12c40fd8213048a 0x2b0c10e85fb0bee 0xb0433589790826) (w 0x25fc315862f0c46 0x1ea41da899504a2 0x23c406e80c306da 0x92a128c02504fe)) (q (w 0x1a3c13e870513ba 0x179c20e843f0b32 0x24b43a886b515da 0x16ec320874d0e7a) (w 0x9f630587471296 0x18e21bac49d1435 0xd8415d837b8ac6 0x180c43181db0f9e))) (q (q (w 0x9406e866b0c1a 0x143c6f8439182ba 0x9fc01282510722 0x167c65585e684a3) (w 0x182c2dd874d0e7a 0x1ec430189888723 0x21042b88d24873b 0x335c29a899687a3)) (q (w 0xed42da860307a2 0x30342f986330b5e 0x180c4c343d18a02 0xe441e887b707e7) (w 0x302400f839d0582 0x14041b6827f0186 0x37f43fc439184a2 0x1cf40e78137174a))))) (q (q (q (q (w 0x16bc1c8860b0e9a 0x17cc1da85b50c66 0x30c1288501181a 0x302209bc27f06da) (w 0x261c3db4391873a 0x1b1c10a8638873b 0xffc1eb80150b5e 0x21043ab807b19ba)) (q (w 0x17cc1da85b51a0e 0x1404606849f0bee 0xf443d680c087a3 0xe641c88603073a) (w 0xfbc012801f0c36 0xc82060c5011812 0xe0c119839182a2 0x20bc07085930e3e))) (q (q (w 0x10060ed87d48733 0x1fe46a288850732 0xe6630581cf122e 0x2e213ecb3904f9) (w 0x2e62dc83d70a6e 0x16bc38c85e5002a 0x21c454e811f0b4a 0x9f459d87ff0c06)) (q (w 0x73c1c083990582 0x1d1c3a687210e7a 0x4dc33080c10c16 0x16d42f985fb093e) (w 0x14041da8c0d1812 0x9430d80c304a2 0x3061b683ef04fe 0x2e2061c60307a1)))) (q (q (q (w 0xe8c2f28d3d19ba 0x2a7408f85a50b5e 0x73c3f9860310ca 0x1eac305874d0e7a) (w 0x16d424f82c10186 0x14041da8c0d1812 0x23ac426882511f6 0x9413f836d0182)) (q (w 0x3062938b7c8173 0x190a061c11f0ea5 0x4bc1b98c7f10d2 0x1d1c4a587510d9e) (w 0x26ac085802c826f 0x22746938d890eaa 0x3632128c8210646 0x94641082510706))) (q (q (w 0x221443580f50801 0x9fe1e0875484fb 0x15c419b894517cd 0x32442d885010cc2) (w 0x45400a81ee86db 0xdb42b88337020a 0x16c42d785010cc2 0xc142ba41ef9922)) (q (w 0x361219bc7211822 0xf0432e87550546 0x25fc61184b90a7e 0x23da1b6c3890736) (w 0x72c3f8836d1046 0x17ec30587470e42 0xbf401687cf0bea 0x23c456486c7131a))))))))) (q (q (q (q (q (q (q (q (w 0x82408b83291172 0x218c16b85910b1e 0x2e430188210f52 0xca467e436d804a) (w 0x21c43a582090733 0xca40b7439d873a 0x494411886b1312 0xe644ae43d1906a)) (q (w 0xe6642e897b0412 0x1d1c496872107a1 0x7bc1ce83990c16 0x1404301801f0b22) (w 0xe6605c836d0b1e 0x196c2dc87c50bc5 0x72c3c983890a72 0x1ec4305874d0e7a))) (q (q (w 0x19844b185a5018a 0x186c3db889f1922 0x1e6c3cb8501004a 0x182c3a3823f018b) (w 0xe642c887a30f62 0x2e4301836d0b1e 0xe661e48c4686db 0x21f41cc85911171)) (q (w 0x180c431882100de 0x94443e406f804a 0x23dc45081370fe2 0x182c301886300de) (w 0x4bc41a406f804a 0x4ac41a4251925a 0x3d4556888a8257 0x4ac44181db02be)))) (q (q (q (w 0x24b4012861b04a2 0x1f22095c60b0e8e 0x164442e88c70e2e 0x1bc095850103b6) (w 0x30240bb885c8257 0xe762c8885c82ef 0x76c1ce811d06a9 0x4dc13e823f02ee)) (q (w 0x182c3a386030256 0x2e4037858f0a02 0x17ec651406f86da 0x2194104895d0652) (w 0x140405c87ab0c06 0x4ae012806f11d6 0x42c10082290e89 0x363c4f3802d19f2))) (q (q (w 0x4bc43f889d0646 0x1f4a016c825024a 0x1984301886503b6 0x94475861b1202) (w 0x21fa09bc12b00de 0x76c3e880f51726 0x1fcc3018865005a 0x1d4436781371142)) (q (w 0x1bc05c812b0c16 0x1f846028e04805b 0x76c55587b880df 0x130a05cc2db05e6) (w 0x162442a40f59956 0x90c3ed412b8fc2 0x4de28081cf03b6 0x4da0bbc2c10c39))))) (q (q (q (q (w 0xad209bcd3f131a 0xfc2114c7b70cc2 0x200c41f88550cc2 0x57e0ed815e8487) (w 0x8a63cc82290f61 0x3852095c8030255 0x4ac0af827d9ae2 0xb40128229039e)) (q (w 0x4ae30587510d36 0xe420afc11d1c39 0x13644c542b58472 0x6441a8834908d6) (w 0x1d2443985e9032a 0x1cf46cb87510dba 0x31dc31c43558e9a 0xbfa1b6c5f50bf6))) (q (q (w 0xe7631c83918ace 0xc2e10c80650615 0x6f21e8c5810059 0x127c07583a3027e) (w 0x251436384b90426 0x250c700853f1846 0xd644f383890736 0xa6c410855f097a)) (q (w 0xfc6016860d004a 0x16e46bd89431b75 0x16942d785b10bca 0x20ac3f883f10c72) (w 0x23c433582c10c1a 0x374410802d07a2 0x1d3439e87510d9e 0x63c012884b0c16)))) (q (q (q (w 0x2b940a283a287e3 0x18944f385fd147e 0x104c67d82db064a 0x1006410855f10fa) (w 0x20ac3f88d7b0c6d 0x183463e85af0b62 0x1f3c1b083d10cd6 0x1d44367882107e2)) (q (w 0x37414d84010c16 0x92a1e8c025005a 0xc2e43982450616 0x15a46a782df04fd) (w 0x291c13a820f0962 0x20ac3f88d7b0736 0x188c2c0866b0baa 0x142c4bf862b0c5e))) (q (q (w 0x157c20083d10a1e 0xa6c06e8821005a 0x9430587510d9e 0xcb44c68df084ff) (w 0xf4601287a90606 0xaec63e85670975 0x76c3e7850f06c2 0x21f416d89d30be6)) (q (w 0x157c13f87a907a2 0x9414d80dd005a 0x45c17b87a881bb 0x1614012829b01ba) (w 0xdb417d40dd805a 0xf042b4427f967a 0xf6c31085688537 0xbd417bc36b17fa)))))) (q (q (q (q (q (w 0x18c0f7816886db 0x279a012c02d004a 0x202a0b4c39f07c2 0x20ec160832510e6) (w 0x5a4401882f1a7e 0x1d4436e839d068a 0xf044a28c450c16 0x17cc2fd849f093a)) (q (w 0x45c4ae81ef17ce 0x1e620b4c5010abe 0xcb44c681ef9c3a 0x9401681690606) (w 0xb04439439d81ba 0x21ca062c0c50f62 0x31409b81db1496 0x182c3a886dd073a))) (q (q (w 0xc0c196898d05ce 0x374012802d02d2 0x9fc01683450b02 0x5a42808303065a) (w 0x4de01680dd004a 0x12e428b80eb0385 0x5443a983c10986 0x380470281250296)) (q (w 0x72c1cb879306d6 0x1ec43ce82c105b6 0x1b742af84bd0f22 0x7bc3a3892d0ea2) (w 0x1604305802502d2 0x9fe01680dd0a02 0xe7601283611c3d 0xbc409280f50695)))) (q (q (q (w 0x1ee43ea8aab1c0a 0x73c1ce82db03b6 0x1bc439e81ef04fe 0x1d1c3a7874d125a) (w 0x5a428085810c16 0xd641a28137005a 0x37401289e706c2 0x9fe109829a81eb)) (q (w 0x20fc45082db00dd 0x1e4a037c7990486 0x72c3a9829b8e0e 0x1e443ce82db147e) (w 0xd2e01680250abe 0x76c00d87070f71 0x73c1ce82db147e 0x18b4312827f0696))) (q (q (w 0x157c1b089e701ea 0xb406e802502d2 0x2d741d140f5826e 0xdf44fa8c05147e) (w 0xb6c13a87e10c22 0x90c41f806f1142 0x1404016855f0f32 0x1d4c679829a80df)) (q (w 0x10c352800701aa 0x1e3ce856b052e 0x1c13a861106f5 0x92c122806500c2) (w 0x8a43ce82c105b6 0x1404456802d0f62 0x1d4435a874703f6 0x84c0378c4f0c16))))) (q (q (q (q (w 0x1c7a003c025041e 0x1f54190806702a2 0x1fe416d81db1ade 0x91c1608217110a) (w 0x1c03681cf0496 0x182c3a886b500de 0x2cf40fd820f0426 0x140409b80f5115a)) (q (w 0xb406e802502d2 0x9f42c080c48087 0x182c3a886dd0d36 0x5a4173834503de) (w 0x10c08e80ef005a 0x1e62037c0dd004a 0x360c1aa40c582be 0xb0416c830b03f6))) (q (q (w 0x1d4c3c887b10082 0x3454062827d0702 0x1b3c34d86b50e7a 0x1d443a3874d0dba) (w 0x22b4095860b06e6 0xc0c074832d00de 0x3bc01681690a02 0x10c08e811f0216)) (q (w 0x343a020c0dd004a 0x1e743a9823515c2 0x76c05c87c280df 0xbcc4f3806f039e) (w 0x42c016855f05de 0x1be012811d023e 0x5442c582f70641 0xb6c11c81cb0f26)))) (q (q (q (w 0x1e7400387530f22 0x4ac08f810b0abe 0x1d1c4a5811d01de 0x10403788ad0c16) (w 0xb401281690086 0xcea003c0dd0a02 0x8e416d831d06da 0x2e843e187b90b16)) (q (w 0x1b40b281db024a 0x252c00381cf02be 0x182c3a887470d36 0x10403788ad0256) (w 0x12f402180ef023a 0x940b485010abe 0x1ef2003c02d01ba 0x7cc3cb82bb03b6))) (q (q (w 0x3740128169000e 0x263470a4007805a 0x5a43d18303065a 0x10e1b08e148083) (w 0xc840a581510e01 0x84c1228d6f042e 0xb6c40a81fb041e 0x1bc15d8e1480df)) (q (w 0x22843a887eb0d6a 0x2304463860b0582 0x21dc02188ad12e6 0x1c42287a30082) (w 0x1404016802502d2 0x160c016858501ba 0x7a43b44007805a 0x26345d3402583c6))))))) (q (q (q (q (q (q (w 0x15f422a85dc805b 0x17cc71284d30552 0x962020c6590cb6 0x81c66982c714ba) (w 0xca4044800d012a 0x1be30288ce8087 0x1eb205cc601119d 0x17fc48540c583ce)) (q (w 0x37651780b881ab 0x2b7a07ac60310cd 0x219c16d812b823e 0x1bf43008603119e) (w 0x237c440814f02ae 0x17f41af8ac4826f 0x126c16d8af1041e 0x242c46788670c1a))) (q (q (w 0x20a42ff86010c06 0x220409b890f02bf 0x1814485413791be 0x4de09b890682d3) (w 0x141400a800f0df9 0x20a4624877719ca 0x8a62988b0f0c1a 0x8a2121c601120d)) (q (w 0x19845878455070a 0x5a456785311012 0x23b42988a2f119e 0x17fc48341699102) (w 0x9f624d84ca8453 0xc4c11485a31215 0x314476853102d2 0x243c46f8881026e)))) (q (q (q (w 0xc9407a8906818b 0x5240af41379102 0x243c0628137120e 0x3d2062c8df1102) (w 0x1d7a09bc1491246 0xdac321815f9982 0x3d209bc59b026e 0x241c4408137064a)) (q (w 0x241c28080b881eb 0x4de23f86650aa6 0x1e143fa81550d79 0x190c617836b06ee) (w 0x1d1c3a6894b0e7a 0x5a62cd89070c16 0xf4c13e8243119d 0x4dc4818169117a))) (q (q (w 0x4de44088df018a 0x35609b80d5120d 0x32845ea83c10df9 0x20a424d8a2f04fa) (w 0x237c4858c4900de 0x2e2037c0d51102 0x55c0a786fd1a76 0x1bc44088df01ba)) (q (w 0x251469c406f920e 0x1fd40e787ac8173 0x31407a806f0a66 0x79c476406f91be) (w 0x31407a806f0f5a 0x75c3fe406f91be 0x3560e587fc818b 0x214a06ec1cb0fb1))))) (q (q (q (q (w 0x13cc2aa40f58c0e 0x14dc17541378a5a 0x8a616d831c82d3 0x155a121c661175d) (w 0x73c3b5429789ea 0x16c190429b83ca 0x217c00f886080b7 0x1c00f87128577)) (q (w 0x14bc1e984ca85df 0x69c01980a885ef 0x7d434040338352 0x2112054c55f0afe) (w 0xfa20faca23100a 0xa5a185c44b002a 0x13ec1ba433b8a52 0x55c0a7839e8697))) (q (q (w 0xb6c6cd832086ab 0xdd6303891886db 0x19aa1bdc5310b45 0xe0631d86390c1a) (w 0xe764a284ff0965 0x128c171814f01d9 0xe841d184ca87a3 0x105c2a181c087b7)) (q (w 0x317c27c838d0316 0x9941b486010e26 0x10bc1cf827104d6 0x17fc38a418b8286) (w 0x62e0c5836104d7 0x62c19f86010e25 0x62e39581d70fd2 0xf8643d801f10f1)))) (q (q (q (w 0xc72161c4730585 0xe5a1f8cda7152a 0x75c3f6434f869e 0x56606d81588803) (w 0x100e00f80071195 0x104e2a0853b1a49 0xaee43080070575 0x161b980051a35)) (q (w 0x20da20bc6011031 0x1076177841b8bfe 0x14c4404441f903a 0x5c009841c8847) (w 0x133a20ec833001a 0x126c0a48ce317e6 0x14042818368884b 0xbfc192818b1042))) (q (q (w 0x1e54651833f1586 0x1c4c24d8603100e 0x9c40f981f704ca 0x4c00680170e56) (w 0x9962d785688317 0x9c6306865f1575 0x30ca21ec5070cd1 0x11740f6443f8a22)) (q (w 0x62a0f6c1c508ae 0x62e419841d0c02 0x112c1f4441d8f2e 0x118e0f3841c88b7) (w 0x4c0fb8ba105f9 0x140c25d41f383e6 0x11a62988a2e83ef 0x107223bc6131625)))))) (q (q (q (q (q (w 0x5c009801b03b6 0x13cc2ab4487801a 0x3420b88aa8963 0x2ca220bc013002e) (w 0x208420b84bf8a06 0x22ac20f848708c6 0x107e0098017001a 0x22ac20f86030ead)) (q (w 0x107e00b800d0026 0x26d2231c1551219 0x107c1ed44878286 0x25c465487648987) (w 0x133c09281490e66 0x1c643f481cf19ae 0x130c28b85310a66 0x102420783a1082a))) (q (q (w 0x133a261c41f0746 0x253c20f83a30742 0x308c0f381d719ae 0x102420784150986) (w 0xd6a261c4bd083e 0x135e639863b1c0a 0xc22278c54509a5 0x26c0d145198d92)) (q (w 0x22ac177826a8a37 0xbbe57080a884d7 0x2dd2140c28115a1 0x103c20484c304d6) (w 0x353a135c41f082a 0x14bc64d44158a6e 0x15362948c9a8a3f 0xf742fe84e70031)))) (q (q (q (w 0x160461a45538abe 0x331c109827f167a 0x18a42b445678abe 0x37322bec2f10aeb) (w 0x1a0c25c85f3093a 0x18c46a82f505e2 0x127c52d4589803e 0x181448c458b99b2)) (q (w 0x16222cdc01f0b2f 0x9d405485d9128a 0x167641986110c1e 0x18d42ea85010cd5) (w 0x15942b185890c72 0x22ac11c857f0b02 0x84c2af859d147e 0x82419682f1041e))) (q (q (w 0x20cc6b7836c865b 0x1626309870286db 0xa5a2cec59b11a9 0x17fc3da42978cc2) (w 0x12da2d1c0070b3f 0x51447c45a7822a 0x1e4042872a8b87 0x174e03b82e88b8f)) (q (w 0xeaa2b2c565096d 0x114406443ab807a 0xb04122445181a6 0x17ae29e87768bbb) (w 0x24721a7c2c1069d 0x4746d946218bfe 0x246c3db88b111b2 0x15921f9c91b07e6))))) (q (q (q (q (w 0xfce46c83f30936 0x133c26d84531289 0x1342229c49b1766 0x3a311c45508b2) (w 0x2a02312c50d09f6 0x13fc6e1462987ba 0x36c07181a28c57 0x63626f818c8c5b)) (q (w 0x188226fc49f1755 0x23641f988e9000e 0xd9c0d543f39236 0x10641d64367834a) (w 0xdc01d81aa875b 0x18e42f885690786 0x17c629487768833 0x12d2310c3b70b4d))) (q (q (w 0xf046a8463789f6 0x7de08881f68c7f 0x12d2320c5030aa9 0x33d2323c49f0216) (w 0x77c3ec464f8a66 0x12d401888a68cd3 0x140c0fb8bf902ea 0x30b44cc85f08cdf)) (q (w 0x19c625084f3096a 0xaec33dc5ff10dd 0x19fe09e84ce8577 0xf4e5b783d3001d) (w 0x25ac1da84cb0b6a 0xeec64c46818936 0x122c2408d248d07 0x11de20884768d0b)))) (q (q (q (w 0x1a1e205850718c9 0x2f2086c10d02d9 0x4f43ab42af855e 0x142c259468b828e) (w 0x1a3e34c88628d1b 0x2ecc0a9814d07b5 0x1a660aa8a2e829b 0x68a352c3e3183d)) (q (w 0xe7469246c382f6 0x133427085fc873b 0x17f206fc0db01be 0x12dc26e845301ca) (w 0x157c24d80df096a 0x12d46168d7c81bf 0xe7427985f10a9a 0x37a072c49b0c52))) (q (q (w 0x9b417240df8016 0x15fc60f85fd0bbe 0x326c1f184e10826 0x93e205849b049e) (w 0x1f040eec1dd0f35 0x30b425b84fb022a 0x37c12787570782 0x218c2af849b100e)) (q (w 0x1a2c267424f81ca 0x4863ab812107c6 0xe4090810503b9 0x143421a87c10ad2) (w 0x34944a28c8f0966 0x218c2af849b049e 0x7443cd412181ca 0x7744e3868a83bb)))))))) (q (q (q (q (q (q (w 0xf7426585430fc6 0x394431812118b2 0x1332072c5810936 0x2fa442b41218826) (w 0x20f4072886519c6 0xf04345812110e2 0x1a520eec49b0776 0x1f8c25384b5039a)) (q (w 0x14a429e84db10c6 0x7764a2849b03ba 0x93e294853d0d1d 0x1d3c3788bc907ed) (w 0xe9c24d82e58c16 0x93c1da885d00da 0x7743cd8945107a 0x2f4c61b83e883bb))) (q (q (w 0x14bc2a1868e849f 0xe9c24d806d05ca 0x77441e83b510ba 0x1e6c3458c5885cb) (w 0xf0424d81dd05ca 0x117415741dd8b1e 0xf0424d85a6855f 0xe766d4865c85cb)) (q (w 0x113c22589371255 0x104e6a481c287d3 0x114e29e85431a49 0x2fc2121c5310485) (w 0x15045a1445d810e 0xa3c05545a78b9e 0xb8c0a7831c8b9f 0x18a63a5867a85c7)))) (q (q (q (w 0x1a2a347c11515f9 0x251434642e585ca 0x316429d85ff10de 0xb9424d84cd0242) (w 0x218c0e687e28243 0x32f43e0852908a6 0x3c425989450776 0x73624d85ff10de)) (q (w 0x21942b781dd1135 0x13441e288bf01ca 0x126c07884b3039a 0x21bc090887105ca) (w 0x57c32240e58bfe 0x126c62c80e481e3 0x4440b640e585ca 0x396072886c8243))) (q (q (w 0x1c6a0afc85b1929 0x143c52441cd8236 0x3943cd85ff10de 0x126c25a886310da) (w 0x776436849b0c52 0xb96436850b0cf5 0xb96172849b1391 0xf7c69284fb1431)) (q (w 0x114c0a984d10fce 0x126c0e681d10fc6 0x3943cd82e503ba 0x12cc69684e887bf) (w 0x1e6c1ef8a4888a7 0x14bc69243df81ca 0x7243cd44e98a52 0x67c53441c981ca))))) (q (q (q (q (w 0x17c3b986850166 0x3943cd816503b2 0x182c3a8869b01de 0x115c52b8ce883b3) (w 0x1f8c0ec812509a2 0x34940c7886d0392 0xf7c43184e903ba 0x3940c7867105ca)) (q (w 0x732072c3df10c6 0x13a407287c11936 0x77417283df10c6 0x13ec6e540e58936) (w 0x73605680ce8393 0x2eda0ecc3c116a1 0xab44ef41dd8cbe 0xb96306865919ca))) (q (q (w 0x7dc05343df8cbe 0xab42ef40a79252 0x40c10789ea89d3 0xf0a314c32511c2) (w 0x1c4a01bc0370866 0x235a219c1450276 0x16e468646458bfe 0x19c61608c410492)) (q (w 0x59221dc4ef0875 0xb0c3d841f583ea 0x168c3d944ef8f32 0x140c40d467b8f4e) (w 0x1a2e15683208d0b 0x1eca346c3530f95 0x17fc364c7d703b6 0x1b4e30288d48d9b)))) (q (q (q (w 0x17fc47346d58bfe 0x1bae300891a8dcf 0x9aa37bc6010ff5 0x31ac30546fd8426) (w 0x17fc48a470180da 0x16bc4d686188e07 0x16ce205833d0b66 0x244a1e8c2f507a1)) (q (w 0x1c1e2c087058c02 0x992388c4a113fd 0x234a132c00f077e 0x992383c5810e0e) (w 0x25343eb42658426 0xe5c0ed87fb068a 0xfdc37986dd039e 0x214446182c100da))) (q (q (w 0xe9c01b86010f66 0x1c5e15e87b28de7 0x1d9a38cc48b01a1 0x1dc238dc7990586) (w 0x288c1fc847302ee 0x74c3f5471f8e36 0x1cf438c871f0ef6 0x1d3c3a686b50de2)) (q (w 0xe0438b860b0ea2 0x19f415581890a22 0xbd44ce8d6f04ea 0x15a40fd820f05e2) (w 0x23c1b5833d0de6 0xc9419085fd0b5e 0xb8c0a784a30032 0x157c38882650986)))))) (w 0x107c2c2858305b6 0xf8c2bd83c50b02 0x155c70707ba 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,307041168527758110209454997532),(2,572017632728244265),(3,139102516093015),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,16979255381),(17,56831149705197096495709606144756613136),(18,10470162529),(19,1842034377115516977),(21,92914571714612),(22,9335011869184880476185),(25,66498447197157976588894352),(27,116561655931021),(32,633902377990552206066352316566),(33,6678482549341814923397),(35,65894242622850079749456004),(45,7342659925882862485639),(49,1139537711398584407),(51,8117526762517597233299),(52,900799098364567561),(55,7181353014),(56,1153045214430716063),(72,900812294652559497),(73,131953274978448),(82,14094348370055435001918),(83,68009936441001549558292612),(84,8781690619463804051628),(91,1153060607929049247),(92,9335065931074389057742),(95,77078245444448234050519202),(96,1860056470931300383),(97,64381978300462753186365464),(98,138549069316193),(106,138549069316125),(107,65894058146376852752597022),(108,8191340761509711290518),(110,138548935098399),(111,8523382168584002486419),(112,120960574529669),(114,118211795648564),(116,1491011),(117,116010960257179),(120,69827109306430),(121,124809201172684),(122,138549739823144),(124,572023678968455193),(125,69827109306423),(126,5192928279893476526369305500295288),(127,46528578005512307081399403127746134020),(134,707149264204136581),(144,959353042561581192),(145,10201530465),(147,123625283020393905364606980),(149,959367887847833733),(150,716156463324733575),(155,1013430326977495199),(166,8523395679379462021252),(172,7895918115861831000198),(175,572017629976780822),(177,633902378470253114877692625053),(180,1013430876330254481),(187,10920981438528873594905),(197,1335449),(198,995397782834733202),(201,4462655056205404788154478449705044),(205,1148557001254240328),(207,8154397711225463095432),(218,64381867651527906635710611),(220,10470228065),(221,3800421132487614603289),(227,10469965855),(228,8080633258427125235852),(230,7674638255618497020039),(234,86871888756833),(236,990910129816895621),(238,1148557009375371469),(246,77077212323189069018554518),(247,92369446961192),(248,631425893485965129096285642909),(249,959367887847710748),(250,693306874489584320478529634324),(251,1013427027301343385),(252,5132011720999380514724000937722004),(255,1315079681447600132),(266,851279296895164548),(269,117112150016197),(272,31133049917342388060495894),(273,10604183581),(274,10847144912193109417990),(276,828762948898177174),(279,65894242622850079749456006),(280,139104395993301),(285,1013428127148531847),(286,1035923583082487942),(287,15237582624166085582921),(289,77078356133924276428005582),(295,77077507502626044510847176),(296,15237474523479364001817),(297,207264854622246),(298,106390158108042179981795401),(299,1661888742552166473),(301,1148555358832025663),(302,132501352284184),(303,188029844250711),(304,6789090952341408063623),(306,9335070434673412186245),(308,8486331031906617188505),(309,9798992004),(311,572008833883758614),(312,140204713058492),(313,76774980719650129266786446),(314,102266259734690),(316,10920963408737201324040),(318,122060220833990),(319,1062973771169046661),(320,124257968726189),(324,6862963503626974257287),(325,631425893485978639896442847391),(326,596725486757981531665477328937),(331,1148557008301703387),(333,10604380185),(335,8117526774614708363417),(336,596747549912547503969776623657),(341,626467483277539988163595247701),(343,131402243891334),(346,8523251546600273862791),(348,9335052420825128099997),(349,117659824758836),(350,10604183577),(353,7464738912278951770777726516273169),(360,4685981958111276752969),(362,66524614721584),(363,99517144965267),(364,15237582624165011775561),(369,968375087236694163),(370,9445881522747390787746),(372,7674561686727914750087),(373,1013431976714690705),(375,571988146840934169516193472684),(379,1013428127752904905),(387,99135717629532080812924953),(389,8486484173537817460935),(391,10604478584),(397,69520245219352135872135336),(406,42041521130738713406204300872586821719),(408,1396149423549374502),(409,77078356138428422857965727),(411,124825649622825273462874167),(413,1153060607929049303),(415,990910129817165977),(416,120960709206217),(419,139102516387987),(421,1148538315798208669),(423,11806479219254102499369),(426,7932987261437885997188),(429,1139514621251829917),(434,7674732823513889079429),(435,76170444013856571673182348),(438,55315034743434373644714104),(439,1819524075560099884),(442,16912416821),(445,1148557008301646014),(448,9335133494965008302268),(453,77380661434346623051677854),(455,1035941177416278159),(456,8744644003431160627348),(460,4464575984432985858073),(461,1148555357825917087),(462,631424986754742959875395149978),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,7822320253360564019209),(468,9445881522749269713084),(469,120960574595205),(470,1459212464192790532),(472,1139523419156750481),(476,77379554481075717401731192),(481,954875284611965060),(483,10604183649),(485,68010121088617062100770900),(486,1130524467044843668),(487,72845455396146612872118417),(488,64986588923851839359893651),(489,8043748802220925706402),(493,8191322731717166416004),(495,9408979020803647176866),(496,1139528367697477686),(498,1035945575865450695),(499,963883583378350214),(500,9445881505704490705103),(501,1035945575462789254),(502,1035945575865442438),(504,524942193997013566982808838279),(505,139649050722388),(512,116558836539476),(513,1139533859148005463),(514,15053020595190753755202),(516,923326993851793540),(518,1860056472676524094),(519,932334193106534532),(521,77077212129509543949582478),(522,8301967165713808564359),(523,1736867),(524,5132034003921157733884552184889501),(525,16912769145),(526,1335320),(527,163),(529,1148557009174143191),(530,69521167687169556727668870),(536,140752589643931),(537,7822243730107432730708),(539,572010484828921878),(541,584376010969011970168549965992),(542,1013431975708008605),(543,1139548158437064861),(544,1153061709319733421),(545,76472417308913291784069273),(546,1139543211976859805),(547,1139511872942481555),(548,120960709206212),(552,932341889620869256),(553,41542878107970445532528149560772698246),(557,1035942826683719814),(558,7785431311701242953865),(561,549710363957796167558068674705),(563,104465954168995),(564,1148541614467752086),(566,64079746868077093224218708),(571,9445881515601102094555),(579,1013428126947205273),(583,9408915964911037358277),(585,959367336615452819),(594,981902380739747986),(596,77077544328550300773507217),(597,123155906297885),(600,1153045214564933845),(607,1013428127954018461),(609,118207298977924),(611,1463706163987136516),(619,42540427899124553931712959405897261206),(620,15495837029652341907482),(623,117111143178387),(626,999917325045104775),(628,1144046262788145343),(630,9372085527155850346583),(631,7464738912278951770799166992875537),(632,9408807866973765755030),(652,231451358846998),(653,6936754980772325261457),(655,1013428127752904839),(678,1013430327111729287),(681,571993285661201328016884719763),(690,117112082571412),(691,5111739212801197782841035582505093),(694,8892168410377017901201),(696,140752589652175),(697,463909248687333417),(698,9261283446282805084316),(702,75868433991948740660207772),(707,16174219366),(708,1148542164492001458),(709,8338887690853832376467),(713,626473225859519980254772060317),(715,16912416853),(716,37480722203628425615786028),(717,8053776469),(718,14228062295),(719,138548666638360),(720,1148557008301383839),(721,959350291634511896),(723,1148557009375387855),(729,9261332990826642858146),(730,139102919499972),(731,1135039063399170220),(734,13577312601638340788271),(735,101167352012950),(736,4685981958111478079561),(737,824258248953766023),(738,138554573168781),(739,7895967656007152246870),(743,918838238302544004),(745,7674750845609181282439),(750,1333127614860410916),(751,1144046262788145326),(757,120410952949910),(760,123709756727446),(779,1017933926738911410),(780,1144052860663316666),(782,10920801280799883427865),(784,959382182840967301),(785,131406069620886),(786,995412629462950021),(788,9408663735839751323795),(789,1153054010859233485),(790,846763051743076492),(795,986405430476644500),(799,64381351133681695375556741),(800,1013431976244936861),(802,138552693170260),(803,120960574726291),(804,4685981958111276613694),(807,4564074537305577696359785356640388),(820,138548935098385),(823,68009936495049693761577108),(824,7464659664470876563976334306779144),(825,14352044320389790793794),(826,1787965337157812228),(827,9408839379524156366998),(828,1823994134176776196),(829,117662039605272),(830,7748447747163028619411),(831,968389381894381715),(832,9335052418626105188514),(833,123709353992340),(834,9445746392766927315089),(835,68009641230048174714011781),(836,21761550277852453192908804),(837,8818367923833254756502),(838,954848891298807869),(839,959382179619610757),(840,828761847507329157),(841,3350805),(842,689132662241525788),(844,999917329071923359),(845,3547417),(846,557121078272726585324201902213),(849,3186983),(850,1040449725718257799),(851,13577312605487772540976),(852,9335070436322008604836),(854,8191286718314182787217),(855,3449129),(856,3481897),(857,936857034120347781),(858,3547433),(859,42207877481547381159018756632776679560),(860,8117526762517462917253),(861,1819512527667970077),(862,8301967182756440096913),(863,14942340130748496445506),(864,9335065932723455115348),(865,6936818032266821402764),(866,101717040627753),(867,1139534964834541732),(868,10470228088),(870,10470228093),(871,3547447),(872,9445872508950931800237),(873,14228103288),(874,1736829),(876,5071142200200959281524266887250066),(878,3547457),(879,227054990057503),(881,2662693),(883,138552827387990),(885,17046683733),(886,3023177),(887,3481929),(888,3514697),(890,1139534415614607388),(891,10603896862),(892,119687567288493311217205314),(893,1153054010859307153),(894,99516876472454),(895,981897982156013608),(896,4464440867097980248089),(897,138554572218480),(898,16107044949),(899,15503884400),(900,3449161),(901,1139534415213011092),(902,59848063818106017361830023),(903,1148555905367113890),(904,1139534965237276850),(905,954843394345042004),(906,1134987379439861884),(907,10604445816),(908,8301958167859664371848),(909,61151141169389172906386815044272332824),(910,3514721),(912,3383655),(913,3449191),(914,495452587550908438),(916,572019281995685929),(917,963850593599782998),(920,8892344050210917433480),(926,3481969),(928,76472712510885858941009944),(932,3449209),(933,1139534415078768788),(937,684627416702812184),(938,1008886589873487968),(940,38387564232372776082063408),(941,657604719426961424),(950,1148557009375518910),(951,8523413689382341042342),(963,631418941572030871145016451222),(970,815235655193903188),(975,1153060607123661005),(976,76472860084835697019748486),(983,9664659485),(989,1153060607123431581),(995,119860593524856),(1012,711649014467035166),(1019,440756830163169145189180882972),(1024,66498779207020608142491780),(1026,900803498021822473),(1028,1148557009174143198),(1030,7268841412844082880644),(1031,1657454962584191024),(1032,824242854582845560),(1033,9408924968812025708689),(1035,1153060607526084765),(1039,12618036865012607426579),(1041,13208440776058034905161),(1043,10330568524683177787400),(1045,170430141227039),(1046,9445881505703953555615),(1048,9371914347487110922366),(1050,1540287703248609302),(1052,7859209291242790887558),(1056,990909029500231833),(1057,3800421132488084480022),(1068,77380661420846272550281435),(1082,1148541615004549255),(1094,9408852908469007302810),(1095,950363987262095510),(1097,77075810226508334890238102),(1098,1153061706366836926),(1102,959367338091946117),(1103,45943830283361617287807000),(1104,69824827088921),(1105,9445818456959444811983),(1109,80273342496888),(1111,1396163716931960851),(1113,532369834232725859626782916743),(1128,210015244632123),(1143,1139511323186667673),(1154,732948756760454571309949829124),(1158,549700692145365843257385468049),(1160,9297992278594801811480),(1167,1540287703718486089),(1168,828761848849604741),(1169,855785096552554646),(1170,6936804533563372576901),(1172,108313439240333),(1173,1148536116574019782),(1174,3383639),(1175,9445881516149314019487),(1177,1720444884228038718),(1182,66498963570875804693971084),(1184,138003474981012),(1185,9408965504507206557855),(1186,119861063303365),(1188,1148536116573626521),(1189,3383679),(1191,689133764974657566),(1193,69824827285535),(1194,1013428127551529110),(1195,959382182841196677),(1197,1067469668241768532),(1198,990909030104211609),(1199,1148557009375428796),(1200,1148557008704381135),(1202,1013431426018943096),(1203,103366375415977),(1204,9408668240540568117398),(1205,1139528917520589001),(1206,1153061709319864508),(1207,77380144857966262831538351),(1209,1148557008301686972),(1210,9334908288592877338778),(1211,163281637924902),(1213,7379386762146062336052),(1214,631419243840446821342454792354),(1216,689132664657707060),(1218,1153060608666992819),(1221,262470492037476332793191841836),(1222,1139527816062607517),(1223,959370087072440467),(1224,7933005284632488460420),(1225,631407152995754114171500994708),(1226,117111478493331),(1228,6641530511650326749316),(1230,105015844151461),(1231,833258850064728118),(1232,9445872508949925167261),(1234,905324692453400711),(1235,9334881264245931221140),(1236,65894242622850078675615876),(1238,1148522920622260386),(1239,990909029164671124),(1241,77380587593326032837787810),(1243,77380661380295180246335647),(1244,9335052421375286984858),(1245,9445872500154973159629),(1246,1153061707440586911),(1247,9445872513899069612189),(1248,101166009729078),(1249,117112082866324),(1253,170432825581606),(1254,569517405582639575214419263636),(1256,628941247698974383220349649038),(1258,10604445793),(1259,38387195238940657974698025),(1260,3449175),(1261,716156463525953656),(1263,1153061709319880926),(1265,572008833883758630),(1266,9445818456959444689053),(1267,1139514621721690274),(1268,1148541615004549240),(1269,828762948898160788),(1271,1139531116677685405),(1272,76774980719648479999344782),(1273,6789226077373397647508),(1275,3514711),(1278,860283745827127432),(1280,188570405363750),(1281,1013431426018943123),(1282,66498779297092601092710548),(1283,24181209932205710035435528),(1285,846777897297813668),(1287,12101573072442572193860),(1291,851279847053607069),(1294,7379454324941129851014),(1295,828761849185280148),(1296,8117414155484079988869),(1297,756683907134595081),(1299,1396163716931960863),(1304,1148518522441425049),(1307,7674638263315883761806),(1308,7464233777429770583498205906436162),(1309,8892267487367984693388),(1310,120960574455941),(1311,1126024165952250003),(1313,1013431976714641553),(1315,1148548761762881695),(1318,4868332964281059952613237246247048),(1319,7674534665130284777605),(1320,594278926303840326245927731336),(1321,8117553784115361456276),(1322,7010478906672111837326),(1326,6494042135699504857224),(1329,76169374120719644240347284),(1331,1720444883154165815),(1332,1013430876867526815),(1334,118211795779732),(1335,10920801280799883444249),(1336,9445872477612233072813),(1337,12101573059248230899720),(1338,1148531716178305178),(1339,7674638264415529607304),(1341,963857191877664901),(1342,8117414164280441471121),(1343,571990141716267030),(1345,118210789040275),(1346,900799093062967305),(1347,1148557008301441183),(1349,896317493198864519),(1350,8191345248066774179987),(1351,8744265658176272465958),(1355,828761849185116293),(1359,1153054010859249871),(1360,569509848836932697064733999257),(1362,101165338640517),(1363,9334881263145278742681),(1364,71937838568131166416920721),(1368,41543060570417834259477853543242899606),(1369,846777897163235461),(1370,626464157218722869561510830228),(1371,138552693194873),(1372,16913170553),(1374,8855473099851636269140),(1376,855771350442295391),(1377,959382182505652377),(1379,12101573059248096878609),(1380,1022418282630906004),(1381,968391031027835033),(1382,1067447680156934276),(1386,8523224525002509566087),(1391,828761849185075333),(1392,1076461478293684399),(1393,633902378470018916152197423266),(1394,828762948898250902),(1395,824258248752439446),(1396,38387564200843729929641992),(1397,1148541614467727510),(1398,13577375657532561612848),(1399,1148555356684542047),(1400,77075810226509984157679766),(1401,1657386792527724585),(1402,8855121781692070961176),(1404,846777897163571333),(1405,954848893111279751),(1407,828762947421675668),(1408,77380661380303427791585442),(1409,1135017067729715261),(1410,9445872500151751557277),(1411,138004548583588),(1414,1720444882482872351),(1416,1612349146650828841),(1417,77380661420845722727334094),(1418,1139540462862303411),(1419,138003139313814),(1420,77075699505508196780597405),(1422,122060220211335),(1423,968373436358566035),(1425,9408843898520101027960),(1426,846776247694557221),(1429,1139527817807437981),(1430,1612345296145539113),(1432,7674777890300112208007),(1434,1148536116574019785),(1435,1004420928095117432),(1438,6936791015617329299604),(1440,968387732626989206),(1441,1148557009375576286),(1442,9445881522747390484639),(1443,1013429776952729733),(1444,9335065929424987136153),(1449,12101424440460527869977),(1450,108312969494662),(1451,3473529),(1452,544961945942654984),(1453,3088713),(1455,8117535783463230546077),(1456,7932955736241568268447),(1457,76170591758968490734878868),(1458,1148557009375469775),(1460,8892262985418564313228),(1462,59847953106111429574983815),(1464,1441214007326769193),(1465,1148557009375109293),(1466,981902380337037398),(1467,176480139853886),(1468,1148548762098712766),(1469,77078356138423475190014114),(1471,1139532215585316984),(1472,8781690634858913194150),(1474,210022760964190),(1475,122060219670551),(1476,9335137992517053178015),(1477,8892262976071775912072),(1478,1013431975909367965),(1479,77078356138419626764943519),(1480,633901773896662832675353378978),(1481,170432825581590),(1483,207262103035942),(1484,8228216247351033626654),(1485,77078356138405333248000157),(1486,1130504673687797908),(1487,1040449725516660871),(1488,959366236432547868),(1489,8892267488467496321164),(1491,10469965849),(1492,968391031363379333),(1494,116558836768798),(1496,1144052860663341242),(1497,8523395679379461947524),(1498,8117490733720443977873),(1500,8892267488468435869836),(1501,9445881521099196719263),(1503,64382089111547529435299997),(1504,140204713058524),(1505,6493970066010503446663),(1506,1144046262788169902),(1507,170427993546777),(1509,1013429776952729720),(1510,936845489248256133),(1511,981899631557910648),(1515,981902380739747991),(1517,855784546662424726),(1520,905324692319182981),(1523,1139534415078654100),(1524,572023680042197033),(1527,1860043277261791305),(1530,828749752879349895),(1531,828749752879423623),(1532,101165338624135),(1533,7674638263315883761800),(1534,626473225859556014000868442271),(1537,6789108968389319204997),(1539,118211795796118),(1540,120960574890132),(1541,959367885968441477),(1542,120960574963913),(1543,314470925933311835585707712529),(1544,227054990180374),(1546,1035925232349929606),(1547,9445872506202488479932),(1549,828762948898234525),(1550,828761849185149061),(1551,968391031162069127),(1552,67405731727066671241920652),(1553,1008926177124515936),(1554,1540278906014588953),(1556,137454457340082),(1558,120960574963845),(1559,1657386792661884945),(1560,7268863942938726662278),(1562,1135039063399170237),(1563,122060489285767),(1564,9445881516150320652447),(1565,9445881505701805940886),(1566,2695489),(1567,7933059319583089041543),(1568,1657386792661942313),(1573,846776247694557317),(1574,1153045213557809297),(1575,66525352976425),(1576,8301967182757513912470),(1578,846776247090618516),(1580,118211594543254),(1581,69521425950599287018160262),(1582,1067470223434088596),(1583,1148536116774953113),(1584,689133216293068933),(1585,707149264204210309),(1588,77078319240440526988361918),(1590,9445881516150522241214),(1591,170434436251703),(1592,8892253978219175354504),(1593,1153060608667254963),(1594,2695289),(1596,9445881514501254660255),(1597,9445881516149314142367),(1598,9335178530960543547549),(1599,1697904892972556313),(1603,8302030215556687446044),(1605,1148557009039925468),(1606,6789163011584847675537),(1607,117112082899092),(1608,1148557009039925461),(1609,1148544913002610895),(1611,1720444884228038711),(1613,122060220809351),(1614,999917328669073543),(1617,7859141737249454194841),(1618,8523395679382683246727),(1619,1035923583082487951),(1622,118211795820692),(1625,227059285286982),(1626,8191322758109539254407),(1628,1139527817807241369),(1629,1067474069576982676),(1630,1139528917520195737),(1632,3448953),(1634,9408663734191356371094),(1636,981901280825409620),(1637,631422264494694302494345109649),(1638,824258249356419222),(1639,8301958157414907936913),(1640,1144046262788145329),(1641,55617266207344130883035289),(1642,10604380257),(1643,981897982155882520),(1644,959366236768223379),(1645,981889732597473426),(1646,1013429776953188487),(1649,999917329071923353),(1653,1017926228882333860),(1654,131957436235919),(1660,846777347407683748),(1661,100617461899397),(1662,950360688592978068),(1663,77078245372382394145038486),(1668,8117526774614708363397),(1669,13208364209364596613161),(1674,1396163717401862163),(1676,101165338615944),(1678,9297875169613139968124),(1679,10920936392637465042952),(1680,12101528030949210136644),(1684,54709649410832983379918876),(1689,60150036978056947540492422),(1690,9445746397715535364253),(1691,1135026966690889852),(1692,1139534415213011140),(1693,1139534415213011077),(1695,101167217795220),(1696,13577312605486631723077),(1700,1148522919883980959),(1701,6678523090535292575892),(1702,1540287703248461831),(1703,8191286701271551254663),(1704,59243416400319521383055493),(1712,77380661294707545201696918),(1713,828755250437587089),(1715,92369178075176),(1716,6494042131301458346120),(1717,6420241645857945133211),(1718,626464157218677831915835392145),(1719,860288145685758111),(1720,84628017435285879810891796),(1721,981897982155915292),(1722,77380587633858429484122274),(1723,6678405983748827086872),(1724,815244451555385360),(1727,999886538518151231),(1728,1013432525396369528),(1731,76471347316702669704560802),(1732,8264965591174996852832),(1738,549700692219197857197899096214),(1741,824246153117728888),(1743,623994324093648022934819766405),(1744,42372976196676532995588376372647837832),(1746,75566202455965444049256580),(1750,1148540514217484408),(1752,711638568166678583),(1755,631424986754742959875395149974),(1756,5866771765802279403640),(1758,60150848751903525773131908),(1759,8892344073304957091960),(1760,6752310067929776644246),(1763,6789226075724599992467),(1767,1139534415615606904),(1771,963883583378350223),(1772,12101501001654058950673),(1775,711634717661126679),(1780,8892267488468435869832),(1784,123155772080153),(1794,8523220018653901873302),(1796,9664659553),(1798,628946084324707155508800635039),(1799,5645361291824506896504),(1800,9371774752393350267028),(1801,139648446742625),(1802,109961632350233),(1803,77380661434348271983411359),(1806,92369446043673),(1809,9408915957763271942264),(1810,1130507972356915350),(1812,15033630840),(1813,10469965921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601695 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe2379c1e50f45 0x11cc402871f98ea 0x1e64511871e8e5b 0x11ce37984730e5a) (w 0x11ce23981e50f65 0x17f2379c119007d 0x53c25183210b66 0x15a42e286f30986)) (q (w 0xe9c35a824b03f6 0xb0430587010ea2 0x1e2c3b88767100a 0x157c04884730ef6) (w 0xf142c2858305b6 0x160420f857b07c6 0x26b41078d4a88e7 0xc842fe817f0c32))) (q (q (w 0x53c25181070cfa 0x5fe20f82db0abe 0x2742058d6f1279 0x1bcc5b0893c8de7) (w 0xbfc2b4835d086a 0xe8410983bf0232 0x157c239809d02fe 0xf8c2bd841f05b6)) (q (w 0x1c6c3d1417f8816 0x11ce30086c8877f 0x5fe38382ab02fe 0x13be3d184ef0ecd) (w 0xec379cc350ad1 0x36f41098adf15f2 0x107c16d855f05c6 0x1e8a38dc57b0b02)))) (q (q (q (w 0x1d3c37883f51c2a 0xc4c266471f8c16 0x33414d84ee8e5b 0x118435a86f10e7a) (w 0x1c7c3a8874f0e9a 0xa0c05e86c90c16 0x2d840d2836904c6 0x139c26e84e10e5a)) (q (w 0xc401d85fd05fe 0x185c25083a7006e 0x157c109800f0ad2 0x16142c0858305b6) (w 0xf741f1857b078a 0x2f6155817f0e36 0x128c2a983d10ad1 0x157c05e84c30786))) (q (q (w 0x1c6c1f1858305b6 0x11ca05ec2ab02fe 0x46423943d1820e 0xbfc1e883a109c3) (w 0x5fc05e8563186a 0xf8c2c0841f05b6 0xb8c26140bd8556 0xeb20bfccfb064a)) (q (w 0xa413d81ff0dc6 0x1bc41cb861d16a6 0x1d443a786dd0d6a 0xdac16087010c16) (w 0xb6c173814f0642 0x1354132864483ff 0x11ac23286e10ce6 0x1d3c3788b53075a))))) (q (q (q (q (w 0x22442af87010c16 0x23540ff83a1003a 0x2f442388b50f4a 0xf74037870702fe) (w 0x160c18184bd07c6 0x15ec1e2841f0b0a 0xeb409386e4803b 0x1bc430e8b530052)) (q (w 0x1d1c3a786b5125a 0xb04380860b0ea2 0x22441e287a500df 0x10cc18e40bd9192) (w 0x235405e8cfb064a 0x160c16d8847116a 0x2f600e857b0b0a 0x33ec1928dc71b79))) (q (q (w 0x76c3d3412785b6 0x18644d3801f0f9a 0x107c16d8a1f135a 0xec2ba417f867a) (w 0xe84109811915f2 0x2f5c2fe817f01b6 0x2a2c18e83e70822 0x160c16d855f0632)) (q (w 0x7420f857b024e 0x24c01b836482ff 0x285c61a82b10ad2 0x138417f847306c2) (w 0x101c20f83a10426 0x1641f3844b08ae 0xbc41b086f283ff 0xaae300871684f7)))) (q (q (q (w 0x157c18981ff0296 0x15dc2c2858305b6 0x160420f857b024e 0x7fe05e817f003a) (w 0x11cc083827b05fd 0x441f384070786 0x3243c5427b8016 0xdb40f282870526)) (q (w 0x49c3d981cf0ff6 0x6fa143c41f0af6 0xa1a171c17d0a5a 0xe8402a804f0c02) (w 0x5fc13d84730232 0x15ec093801d017a 0x107c2af82db0b06 0x1c0445b40558b02))) (q (q (w 0xa1e42487a711ca 0x1ecc0e78cc50ff5 0xa1c00f86010c32 0x102c25285fd067a) (w 0x1542b483a70786 0x7fc19083c50232 0x2f40bf827b08e6 0x107c2bd8127003a)) (q (w 0xb6c2c185810b0a 0x35bc155401d8abe 0x7417f835d00ab 0x2f420f812708e6) (w 0xb6c2bd81ff0642 0x741078054803b 0xb6c05e81ff0642 0x7620f857b024e)))))) (q (q (q (q (q (w 0x160400e870511a5 0x1640a583a0803b 0x84c1078d6f0642 0x1c381405585b6) (w 0x238c2c08913003a 0x2c3442a40bd8b02 0x252c1cb82c10fc2 0x182c3a887470dba)) (q (w 0xdac4d683830e2e 0x30443a3417f84c6 0x49c1e287170c16 0x15ec1908125083e) (w 0x1aa425d41ff85b6 0x52c1d083c10ace 0x1641f3840703fe 0xc6419082f305e2))) (q (q (w 0x160c16d855f02fe 0x15ec093801d0b0a 0x5fe1a280bd083e 0x159c1d0814b03fd) (w 0xbcc02c83e7080e 0x160c16d83190642 0x279c2bd8127003a 0xfda0ffc41f02fe)) (q (w 0x230c0368397187a 0x9ee16a87b310a2 0xe9c13d82c103dd 0x9d410782910ad2) (w 0x285c0ff836b066a 0x160c2af834502fe 0x15ec09383c50b0a 0x214a0bfc0bd083e)))) (q (q (q (w 0x21440f7c0070bfe 0x2f400e85850582 0x1d1c496825e83ff 0xd4c3c8425f8c16) (w 0x2c0c627806f0f6a 0x92c0b0879280df 0x47417f81fb00aa 0x131426081af00de)) (q (w 0x97c190836b05aa 0x1d1c35a892d03de 0xb6c003860b0ea2 0x49c1e285850b06) (w 0x74253841f0af6 0x1be0ff817f017a 0x15ec09380550e2d 0x4745d34161883e))) (q (q (w 0x1ecc0b081af85fe 0x7416d817f00de 0x1be20f857b024e 0xc02281db01fd) (w 0x1a4c2f28299044a 0x1b8437285a50d46 0x7ec01483ad0ad2 0x1cf4537861d16a6)) (q (w 0x1d3434d86b50de2 0xe9c30587510e9e 0x22dc14382c100da 0x1bc42487a711ca) (w 0xb9c2af856b0606 0x129c1e285850b06 0x107c2bd8127003a 0x10d40074003817a))))) (q (q (q (q (w 0x1160ec827f09ba 0x15a428680550311 0x139c1dd85b30972 0x33642c583210aa6) (w 0x17f402283a1029e 0xf8c1ee849b1072 0x157c2bd801d0006 0x2a0c001c41f05b6)) (q (w 0x189c21a8c34803b 0x764109827f05fe 0x116432884e8808b 0x8e4269857f0642) (w 0x47c022405582ae 0x11400e84c2808b 0x157c24d85fd00aa 0x76001858105b6))) (q (q (w 0x116107835f05fd 0x9d405482350d15 0x156001841f05b6 0x1be0f281db0ed1) (w 0x1ac4377873d077e 0x244a05ec6c916ae 0x154406980bd0e06 0x151c32d86470cda)) (q (w 0x6244a283870baa 0xa0c147808f0ad2 0xc9430c829106ba 0x83c50f804505fe) (w 0x33642c584e700aa 0x16142c0858305b6 0x28fc08580110016 0x168c3d340bd8abe)))) (q (q (q (w 0x49e14d867a81ff 0x58619c82ef04e9 0x107c16d898f143e 0x157c51f810b0006) (w 0x183c363801882ff 0x6245d886468313 0x107c13a897d0bb2 0x2f400183150afe)) (q (w 0xbc42af8a3f0672 0xa3c064418982fe 0x2c04781890506 0x5fc18a857f055e) (w 0x49c00880030abe 0x7405e813b0296 0xbfa05ec5830b0a 0xb6c05e81278aca))) (q (q (w 0x25f205ec10b093e 0x10442ef417f8c2a 0x184c24741898c32 0xe7c11c857f0312) (w 0xd74148857d04fe 0x98c133820f05fe 0x160420f82db0abe 0x12d20c4c0bd0006)) (q (w 0x157c16d85fd1762 0x76419c812683b3 0x17f4001841f02fe 0xbfa093c55f05b6) (w 0x8e405483390dfa 0xc0c481270af2 0x157c16d85fd017a 0x2dd428584b8824f))))))) (q (q (q (q (q (q (w 0x2a413a85d9128a 0x183c3088045000e 0x74001841f024e 0x49e2af82db0bfa) (w 0x9d436385d90f8d 0x1844022832d0152 0x107c16d855f0c1e 0x7447283250006)) (q (w 0x1fec2b3836c82ff 0x175c30c81cf0816 0x107c05482750af2 0xdb20ecc7b30006) (w 0x7be38b88ab0472 0x76419c82ff0426 0xc94093817f0312 0x157c16d85fd017a))) (q (q (w 0x287c0b082fa824f 0xb6c2af85fd024e 0x12ea093c003083e 0x5861b48c350a1a) (w 0x58413286c7008d 0x251420f82f10ad2 0x142c31c4047893a 0x239c45087b482c3)) (q (w 0x5dc3f5417f8bfe 0x5fc3f087f90f26 0x58430587510d6a 0xe8c0a880150e2e) (w 0x7ec109856307e6 0x1764192804705fe 0x15413a85d715c2 0x160c16d855f0152)))) (q (q (q (w 0xc2c0841f0b0a 0x17cc05e801d094e 0x1ff2023c127093a 0x1fbc00380a98bfe) (w 0x62662e856882ef 0x5dc00e81cf01fd 0x62207fc717003a 0xe8c10983bb0abe)) (q (w 0x49c05e82db056a 0x83c6754189883e 0xad40a280fe83b3 0x15fc2ef89ad0642) (w 0x160420f82db0472 0x11c13684070006 0x7fe2af83bb03b2 0x33ec07f8d6f0311))) (q (q (w 0x107c09381ff0746 0x157c1dd81d9017a 0xad417986d881ff 0x177c30a89ad0632) (w 0x8e420f82db04da 0x1e4c0bf87b6824f 0x228448d417f8536 0x5fc47287b30ff6)) (q (w 0x1b1c2158439019a 0x14457082f50ad2 0x9d466881510096 0x15fc093897d00aa) (w 0x45c08e84090472 0x107c16d80ff023e 0x2f400e80030b02 0xeec0ec840b080e))))) (q (q (q (q (w 0x162427440cd8abe 0x34d43ed40ff802a 0x199c23781db11ee 0x245c46380071882) (w 0x1d3439e88e910aa 0x252c32181278c16 0x6ba0bfc60b0e8e 0xb6c016832d13ce)) (q (w 0x74472841f0006 0x23cc69a87d6805b 0xb433381e703b6 0x11642ea844f02fe) (w 0xb6c1b582ad01fe 0x16e406685810b0a 0xc2af82390afe 0x5da016c583003a))) (q (q (w 0x1164093817f06ee 0x16e415e85df178a 0x49e0e787b881ff 0x9b4023811d03b6) (w 0x16142c080ff04c6 0x74001855f0afe 0x8e401682b50b06 0x162400a402d85b6)) (q (w 0xb433d40ff8baa 0x8e42bf80ff003a 0x157c16d80cd0006 0xb60a28ad4803b) (w 0x7616d801d064a 0xbfc2d88359008d 0x33ec109827f0ace 0x33400e826b023e)))) (q (q (q (w 0x7605e82db0abe 0x9aa023c60111a5 0xb6c67d8325005a 0xd5c1ae8054805b) (w 0x287c4498e10817b 0x7455c40cd85b6 0x47e2ff88c481ff 0x22da0bbc1030059)) (q (w 0x73c03687eb02aa 0x1d4434d812502ca 0x464135417f8c16 0x5dc7084189820e) (w 0xc940bbc02d0c52 0xc944088176835f 0x17cc558417799f6 0x5e417f80ed041e))) (q (q (w 0x76620f82db017a 0x1c5a0ffc47311a9 0x5dc00e81ff03b2 0x83c0f741d981fe) (w 0x1b220f7c1770426 0x7640f782ff017a 0x2f607f817705b6 0x2544b28c210aad)) (q (w 0x7940f3878b11e6 0x199c0e787fb1b36 0x1b2450b85d90bae 0x27ac17f83150afe) (w 0xc20f82db0abe 0x3fc0bb87b30b02 0x366c15e41d9817a 0x1ecc05e81d90426)))))) (q (q (q (q (q (w 0x15a205ec0ff02ee 0x179406585a5006e 0x6242dc804b00a2 0x11840fd87d70afe) (w 0x18740ed878b042e 0x1cf41618a6f0ce2 0x59434b86b10dde 0x244c160855f024a)) (q (w 0x3bc461885100da 0x33c1e1828083b3 0x177c5e2809b080e 0x2b42bf8cc506da) (w 0x381408c81890472 0x76c3c587fb0fae 0x2f40ec81e5039e 0x157c07f81770f66))) (q (q (w 0x16142c0858305b6 0x106205ec01d0006 0x14242ef85b1080e 0x1fec4798cc506da) (w 0xab41b081cf03ce 0x8e42bf82db0642 0x2c7c08c818903de 0x73c0ed87fb0fae)) (q (w 0x23942c080030abe 0x5dc3d980bd003e 0x3fe2c1801d11aa 0xbfc2fe84a303dd) (w 0x11402a83590c22 0x239416d855f01fe 0x2f400e88d5003e 0x1540aa82bc80ab)))) (q (q (q (w 0x5dc00f87b311ca 0x15605e801d11aa 0x3fe11a83151b0d 0x15a42d8897504e9) (w 0x62401d8313030e 0x17644f382ff05f2 0x84c13280ff0afe 0x1c440ab815504d6)) (q (w 0xc20f82db0abe 0x7c1d2403b817a 0x1a6c092817f02ca 0x1e9a07fc60b0ea2) (w 0x2c920bbc7a5003e 0x1f34160861d06c2 0x7c07b88e3116e 0x14240c940f781de))) (q (q (w 0x1f2c465815106c2 0x76c0f3877d0fda 0x22d446982c3039e 0xb6c07f80ef01ee) (w 0x1d3c37887510d6a 0x5dc305874d0e7a 0x211c00f884881ef 0xec07bc0f701ff)) (q (w 0x16142c08583005a 0xb602a80bd003a 0xb40a7813b01ed 0x742c285810b06) (w 0x15fa016c055017a 0x381466285091c1a 0x1f2c4658461042e 0x79c3388a6f0fda))))) (q (q (q (q (w 0x1b416081cf03b6 0x5dc30088b511a6 0x1cf43a886b505b6 0xee07f860b0e9a) (w 0xea07bc02d035d 0x15401680f71506 0x16042c28003003a 0x3fe2af80bd0b06)) (q (w 0x8e42bf84e90641 0xec388826504d6 0x7402a802d01ee 0x160c2c085850006) (w 0x3fc2af82db017a 0xec29784d082ff 0x7402a802d01ee 0x160c2c085850006))) (q (q (w 0x61e0bf855f017a 0x144c109818905fd 0x8e44f38d7504d6 0x2c5c311857f046a) (w 0x5fc20381870cd6 0x3dc01d8711083e 0xc00e8055005a 0x2f42c185810b0a)) (q (w 0x5fe07f855f05b6 0x8e42bf86530641 0x1c442a0826504d6 0x15401680f70076) (w 0x16042c28003003a 0x157c16d80bd0b06 0xec268817f01fe 0x2f402a802d01ee)))) (q (q (q (w 0x16042c28003003a 0x1fc2001c55f0b06 0x75400ec78103a6 0xee2cd88e4805b) (w 0x1804436405591aa 0x3de70488f2817b 0x3fe46a801f11c9 0x5fe0828115081d)) (q (w 0x61e27984ff0dfd 0x982061c10b0185 0xb7c13541af827e 0x756180821305f6) (w 0x166a0ecc17b0385 0x140436041ef8c02 0x896299869883ff 0x30a12fc52b052d))) (q (q (w 0x12842a640c3822e 0x9ee251867e84c3 0x7b2140c54107d1 0x2c34341ed8a8e) (w 0xa1e08d863e8017 0x10fa14bc41f1ac1 0x34fc06642998c1a 0x7d60ae81f4819b)) (q (w 0xb0a155cc591399 0x184c42c42b58482 0x14b42ac42c38cc6 0x26b458042d589ee) (w 0xbe620f89ac85df 0x9aa189c47f08bd 0x5f40bc832d801e 0xcf633189bc866b)))))))) (q (q (q (q (q (q (q (w 0xd9628483610355 0x305a1b6c5311935 0x13c32743a58cca 0x50c2438aa502e6) (w 0xf4624a8ba2877f 0xf8e00f80071199 0x15521f3c60111f9 0xb4a1f4c4810a5e)) (q (w 0x211a136c26704da 0xfda1f9c853000e 0x34da1d6c3f9075a 0x70463d862b0862) (w 0x3621fbc5390cc6 0x14b425840d98a7e 0x37628180dc87f3 0x156a140c2810ab5))) (q (q (w 0x210a204c5570852 0x76c3ec441986e6 0x21e043810c8863 0xeb2086c50301c1) (w 0x13cc60643ad898e 0x79c3da4439893a 0x184c0be839c887f 0x184c29f8658873b)) (q (w 0x119668e80d488b3 0x11ce34785fb152d 0x347406244879a3a 0x3160b7817508e6) (w 0x11963ec846502dd 0x123e03f80730e29 0x6041e7838d0d79 0x127c33e86831a6e)))) (q (q (q (w 0x1254247833d026e 0x247209bc16d064a 0x6061b5837307ee 0x23143058b5b158d) (w 0x7dc28183a7140a 0x214c41b81df0fb2 0x245408b83291232 0xfde10782fe871b)) (q (w 0x199c1cb8d49068a 0x14dc35e855b06d6 0x19f40c189450902 0x123c24f82df09be) (w 0x330436d838d0f1a 0x214c41b89150582 0x45c48c816d0652 0x4dc2818646871b))) (q (q (w 0x4de08b816d091e 0x6ac2fd83f7014d 0x7dc28184b50062 0xe5c0ef83450fb2) (w 0x1e3415f8cc10db6 0x24440b68181026e 0x45c194885302ba 0x43433440a79232)) (q (w 0x2472086c0a71a3a 0x1e3424a833d1726 0x182c3a886cf021a 0x57448880a7024a) (w 0x1bc415a40a79232 0x1cec3a8874f0d6a 0x245448c8cc10c16 0x84c6cf827e821b))))) (q (q (q (q (w 0x45c1db89570bee 0x29c1c681671a3a 0x12dc0758412826f 0x1acc333826d012e) (w 0x2cc2ad80d1149e 0x13cc69b8b470a6e 0x1e3451e84ff0a06 0x59c09b88c5021a)) (q (w 0x20dc053838d1a3a 0x25e08b832910a6 0x157440088750ccd 0x1f642818a3d0aaa) (w 0x45c41b84070396 0x2572053c0970ffa 0x1a0a086c49d09e6 0xeac2324137822e))) (q (q (w 0x45c41b866f1946 0x3520c0c95d0bf6 0x17b439840d5812e 0x123c24080af014e) (w 0x20042b881d30f1a 0x43409b8d37106e 0x60404b87fd0c8e 0x45c25d83c111ea)) (q (w 0x140c06a87d8812f 0x25a053c8f5012e 0x5ba04bc8f501ba 0x29c08b8175090e) (w 0x29c04b87fc814f 0x25c08b80c4812f 0x3160eb8096814f 0x312a06ac3c11a39)))) (q (q (q (w 0x45c06a84b70bf6 0x35606287fd1a3a 0x12740d080990a29 0xf0425b84bb007e) (w 0x35417881e90f1a 0x152c08b81671a3a 0x3143fe80a7012e 0x60c0bc8b628133)) (q (w 0x1e32053c49f0cfa 0x5b4053848f03d2 0x45c06287fd0132 0x2adc04bc0970a96) (w 0x4f42518aea8133 0x26604c8918814f 0x179a062c50f16bd 0x1d3c38e854f15de))) (q (q (w 0x12ea06ac74d0e7a 0xb342b640dd877a 0xf640458d32826f 0x26c51d408b89a2) (w 0x21b407282ba82cf 0x33a05ec0bd10be 0xa4c56640e5813a 0x60e29c86408303)) (q (w 0x353a0d0c457071d 0x3242168497089a 0x9b6056807301a2 0x986130851f0029) (w 0x2c40e181991771 0xaee33289ba8333 0x294a1c6c3250199 0x1504591438f89f6)))))) (q (q (q (q (q (w 0x34ec082826a876f 0x2e7a1dec49b0e96 0xc9465143f7828e 0x1ec5fa441385b6) (w 0x4e609c826a885b 0x7bc46b442d885a 0x14ec23b446591ce 0x46c084826a88ef)) (q (w 0x1c00f88d28213 0x5b403d826a8237 0x30c45364087810e 0x55c0a7826a890f) (w 0x1e940f787a6891f 0x129630088d88943 0x2332258c6010f95 0x2e4405e44b78c02))) (q (q (w 0x130e04c87b48983 0x2372262c6011195 0x100c46d43e387c6 0x1ae4033826a8807) (w 0x131e245855c80cf 0x19ba26ac153173d 0x7c3e644dd8222 0x150c26944e18f96)) (q (w 0x6340d144d387ba 0x141c27b800e89df 0x147e50b81aa8a27 0x14fe27e85111991) (w 0x11b63e5811908d9 0x5b463180730745 0x153e29489448a9b 0x376007862501b9)))) (q (q (q (w 0x15465d9814704d5 0x2eca243c4870179 0x2d022a8c551027a 0x127431b45538286) (w 0xf561ea84a88ab3 0x70a11bc23712f9 0x146a254c0b10712 0x5e42548b19142e)) (q (w 0x26c58c451b820e 0x2dc22b1c4a90346 0x3374117435386a6 0x26a2117c48508f2) (w 0x156400a4565801e 0xd741ab82368ab3 0xe4211bc013142e 0x1f321c8c5fb095e))) (q (q (w 0xb0453f44af83b6 0x32c14280aa8acf 0x5419640ab81a2 0x141c50184f7050b) (w 0xa1600c8284865b 0xcd40d280950931 0x7fc4d943358012 0x277a2b6c5cb0b9a)) (q (w 0x22bac5d50a82 0x542b240018662 0x13f428882848663 0x13e428582848aef) (w 0x121624282848af3 0xa0629882810485 0x1f822bdc21d0bb9 0x114c25a457d839e))))) (q (q (q (q (w 0x2f32229c60f09f2 0xce430c4589826e 0x24ac22a89de8673 0x18041f9458b8a82) (w 0x2be405e43f38bfe 0x168e2a38cfe8b37 0x2f22d9c5470d59 0x47405e44bf897e)) (q (w 0xaee24482ba8b97 0x12262e8896f0cad 0x93a087c10f0179 0x2f2127c4110a76) (w 0x47428f42df85be 0x242c00388ce823b 0x2745dc835a8823 0x2e2416a8cc91342))) (q (q (w 0x1bd440c84950cca 0x122c1e542d5831e 0x147e0c481928797 0x1bd40b483b10509) (w 0x21e22e6c52d031e 0x1d4434d8003104e 0xba43d2805f0c16 0xd9428f80ef0d2a)) (q (w 0x233427682e706c2 0x23542e688b505a2 0xf2c14288c9013a 0x14e4296853311b2) (w 0xb54469854b0a2e 0x17360c786f502d2 0x21e42bf83991199 0x2ff402c805709d2)))) (q (q (q (w 0x1a5417181c30f4a 0xd8428f81a7015a 0x5a416a8819017a 0x19843078491116a) (w 0x27bc464855711aa 0xf2c0be89b90bee 0x17340c786f50aaa 0x18e20e1c8d50c06)) (q (w 0x17cc2a689290526 0x2a3465c81f70356 0x2f216ac5010222 0x83405e42e386ba) (w 0x80610080bc841b 0x2f217ec2fd0179 0x248c05e435d9242 0xbee17d80bc8733))) (q (q (w 0x2f208bc1170179 0xc0405e42ff85fe 0x13a649280bc8603 0x2f208cc1190179) (w 0x40c05e4107820e 0x42e08580bc8207 0x2f2089c1130179 0xbd405e42f385e6)) (q (w 0xca619480bc85eb 0x2f2103c2070179 0xc9405e43238646 0xb6e16d80bc864b) (w 0x2f2176c2ed0179 0xd5c05e42dd85ba 0xd661ac80bc86af 0x2f2104c2090179))))))) (q (q (q (q (q (q (w 0x84c05e420f841e 0xcbe173832e8427 0x2f2195c2e70655 0xd8405e42f185e2) (w 0xd7e1af80bc86c3 0x2f228fc95d0179 0x27cc05e457f9416 0x176650b80bc8b9b)) (q (w 0x2f22eecab30179 0x2b0c05e45df9462 0x17f656580bc8bcb 0x2f2308ca710179) (w 0x298c05e4615943e 0x18664f380bc8c2f 0x2f2311ce110179 0x2bc405e462795c6))) (q (q (w 0x18de57280bc8c53 0x2f231fca970179 0x2b2405e464595be 0x193e59580bc8c8f) (w 0x2f2328cb1f0179 0x2dec05e46539002 0x19a65b980bc8cb7 0x2f2338cb8f0179)) (q (w 0x2efc05e4673967a 0x19f65d080bc8cf7 0x2f233fc9bf0179 0x210405e468797c2) (w 0x1a3e60d80bc8d17 0x2f2349cc550179 0x2d2405e4697983a 0x1a8e3ca80bc8d33)))) (q (q (q (w 0x2f2354cca30179 0x27ac05e46b19752 0xcfe19f80bc8d73 0x2f216bc2d70179) (w 0x111405e46c19996 0x1b1e40b80bc888b 0x2f2348c6910179 0x20e405e46d98f76)) (q (w 0x1b8644e80bc8db7 0x2f2371cd090179 0x333405e46e599f2 0x1bf667d80bc8de7) (w 0x2f237fcbdb0179 0x2b9c05e470391de 0x1c466bb80bc8e0f 0x2f238acb190179))) (q (q (w 0x264c05e471b92ce 0x1cb669480bc8e3f 0x2f2397cd790179 0x2a9c05e473199a6) (w 0x1cd64c680bc8e67 0x2f239bce170179 0x111c05e428b8516 0x3f607e80bc888f)) (q (w 0x13b2199c3330179 0x9fc05e44ed85ce 0x10e02180bc84ff 0x18a0f9c1f30179) (w 0xb9c4cc406385ce 0xd9e17383668e7f 0x85214fc29f0179 0x170c05e421585ce))))) (q (q (q (q (w 0x137e26f80bc8b87 0x2f23a2c98f0179 0x99405e40cd819a 0xb9e173843a84cb) (w 0x2f2022c0450179 0x62405e40c38186 0x7560ea80bc8313 0x2f2095c12b0179)) (q (w 0x43405e40038006 0xd961b280bc821b 0x2f2114c2290179 0x25c05e40998132) (w 0x10ee5ce80bc812f 0x2f2062c0c50179 0x11cc05e475799fa 0x104e20980bc88e7))) (q (q (w 0x2f2261c4c30179 0x11b405e438d871a 0x146e28d80bc88db 0x2f22b1c5630179) (w 0xe4405e4237846e 0x15b62b680bc8723 0xa1205ec11d0179 0x35a08ec4fb0a1a)) (q (w 0x1fb206bc015001e 0x1fba27dc007003e 0xa023aec7ed003e 0x11e424242818cc2) (w 0x176453e871488f3 0x38c02b826a890b 0xc8c37f831909d2 0x13a620f871f05b6)))) (q (q (q (w 0xd5e16e835705fd 0xbb425c84350ad1 0xf6a176c3bb0bf6 0x34ec3a580db1936) (w 0x10d623485310936 0x11a62b184a90bb1 0x15a2254c49b1669 0x12ec2fb8115042a)) (q (w 0x45451e42158966 0x1dce30183748ac7 0x13cc24d82f70509 0x9aa17bc34109fe) (w 0x2e5c30544f382f2 0x2a1c3f64775843a 0xdac1b9837111b2 0x44c19483008eef))) (q (q (w 0x184c29d86548ef3 0xe962d483a48ef7 0x34e462c85f11289 0x8745cb45f18936) (w 0x1e1625887d68f07 0x9e2277c4ef0355 0x373c2ae41fd83fa 0x43c3114279953e)) (q (w 0x1e3e0f187cc8f13 0x6d23cac1e90efd 0x1cac4a781b585be 0xa1a3cdc7ef022e) (w 0x6bc3cd821300fe 0x7a40eb877f0fde 0x207408b866f11b6 0x2d62143c1cb0f9a)))))) (q (q (q (q (q (w 0x22dc3bf82bf00d6 0x17ec39589c3035e 0xbec3a281fb0426 0x19be47281170602) (w 0x84c4a7811702dd 0x1d164a7816e8e57 0x9fc37186310dcd 0x191c3ab87450782)) (q (w 0x45c472866f0e56 0x18c42db466f8fde 0x1b8c2c782910c63 0xbb43ab83c104fe) (w 0xa46104864705fa 0x171c148894f02e1 0x19bc424869305ae 0x5d2143c287022e))) (q (q (w 0x18044644291821e 0xbb6472828705af 0xfa2e3c1111385 0x84610885690526) (w 0x23ca149c3f31091 0x1e8428786479c56 0x5fc604860306ea 0x11741da83ff07ae)) (q (w 0xbfa337c41f132a 0x19bc109827f0c62 0x5fc1d08c090422 0x17dc2fd840707ae) (w 0x107c22e858d07fe 0x5b20bfc3b5132a 0x5fc1f68059022e 0xed41ff85830936)))) (q (q (q (w 0x8464ca841f08ba 0xfb402c84ad02d9 0xed41ff85830936 0x26540bf841f08ba) (w 0xb9c2d787728743 0x5fc19882110742 0x12742fb83b50b22 0x10a428a417f932a)) (q (w 0xade15b85bc8423 0x15e4215821502c1 0x85624e85f30662 0x85423e860301ed) (w 0x5fc11783b50ee6 0x16444ca849d083e 0x1c2ff8096842b 0x16ec002887a85cf))) (q (q (w 0x237447188e9064a 0xa1e17382871092 0x19b400387950805 0x160c07b82870caa) (w 0x11ec227847d089a 0x85434584290662 0x126c0bf822f0b22 0x265420f85f3093a)) (q (w 0x3374598828481ef 0x30341da843909fe 0x18844ca826b00f6 0x11f4598417f81ee) (w 0x3dc30185e4842b 0x15e41ba422f876a 0x11f40f0878a850f 0x179447987d7050e))))) (q (q (q (q (w 0x171c606817f045e 0xa1a0f0c3b501ee 0x8bc0f083ff07ae 0x17944ca826b00f6) (w 0x3dc6068621076a 0x3de280840280f7 0x1e320f0c5ff11e9 0x100c0f0422f8bfe)) (q (w 0x16e02c805a850f 0x60c14283b10ccd 0x140c23c868502d2 0x1f5c3c587fb0872) (w 0x76c0f281cf11e6 0x1ec3d9858d03ce 0x85603b821485cf 0x1ac4198c10b04d5))) (q (q (w 0x14041ba43a1995a 0x176410686728763 0x25a419785ca87af 0xcbe2f985f5191e) (w 0x180c2ff8699012d 0xfb63208e1c812f 0x326c36d845301e9 0x29a4245828504fa)) (q (w 0xbdc24d880303ea 0x3d629980ef030e 0xe9c1fa84610aa9 0x49426883c50966) (w 0x211424d853301ea 0x1a6c2be818705ee 0x182c3a786f10ea2 0x61c25a80970f32)))) (q (q (q (w 0x12041f640f58936 0x25c3cc81e50ee2 0x31b204bc0f50a5e 0x25c14940f58cc6) (w 0x61e10682fe812f 0x2da20fac20f05fd 0x2ed2106c6c1012a 0x32f46b342938a1a)) (q (w 0xfcc42485ff10a6 0x212a1f6c0971096 0xfb43df809703c6 0x1804428409790a2) (w 0x25408c81aa87db 0x1cc0a3816a87e7 0x10e610982fe87eb 0x25e04b83ed108d))) (q (q (w 0xfb633283610c75 0x1b5a22ec5290f8d 0x7fc4b9447b8dbe 0x70c270447d92c2) (w 0x7943ae877d03b6 0x12b600f8007039e 0x12542f7856d07c5 0x46c4ad87750cca)) (q (w 0x186c15982c10726 0x13fe00f80071032 0x1b3c00387770611 0x145600f860b0ea2) (w 0x138422282b511a5 0x262a15ac01f03be 0xb6426c83fb08d6 0x11f433c88d90052))))))))) (q (q (q (q (q (q (q (q (w 0x6540c883510692 0xe5c46983450d76 0xf8c10c83050b02 0x3a41258d1f0492) (w 0x186c20880070606 0x1ad436e87490e8e 0x182c3a786f10ea2 0x145409a8131003e)) (q (w 0x4c430184fe8263 0x1d7400f81c309c2 0x4c600385150266 0x4c43be86030569) (w 0x1bc43a886b5000e 0x182c3a6873d0e9e 0xf246854131803e 0x17bc2dc858107c6))) (q (q (w 0x256c3be8665092a 0xacc16082bf0236 0x1d1c39080070c36 0x1dda08dc01f0c16) (w 0x241209ac01f000e 0x7ac35d83510432 0x13b4350869f0182 0x11f433c867511b2)) (q (w 0xf8c035806500c2 0xe5c3ba8131068a 0x12b408d81351a2a 0x1d1c36e86cf0d6a) (w 0xc0c074860b0ea2 0x186c20880070a96 0x16c414b4061803e 0x1294330853912da)))) (q (q (q (w 0x4942c788d3081a 0x1b741cb8835068a 0x16141f1882b0eba 0x1d1c4968061012e) (w 0x7c30587510d9e 0x198463c4065800e 0xdcc19b84a50b72 0x20ac3ae806506d6)) (q (w 0x1b3c2c283e30792 0x1c30587510e8e 0x1a8a032c061012e 0x32341e580d1015a) (w 0x234c162877d0e5e 0x2dc301858f0652 0x31fc3ae812502ee 0xf8c1e4882b106a))) (q (q (w 0x1d1c49680070b0a 0x1d4436780650566 0x7c03080970c16 0x8fc2c283e280cb) (w 0x199433088d311b2 0x182c3a3800700ca 0x18600f8061012e 0xb92032c12f0831)) (q (w 0x198464885af13d2 0x20341c640b78a02 0x104c08b83ab0976 0x1e2c4cf8d628183) (w 0x3a616082c5012e 0x173c0c0860f0c71 0x344064848b1796 0x9341f2870c8237))))) (q (q (q (q (w 0x2dc195811b09da 0x10540398bf7015a 0x77c479878b0a02 0x22ac41983ef03c6) (w 0x1fec4ed8303020a 0x1f5c00f89810396 0x12f407f81150222 0xc4456082d08263)) (q (w 0x13b41f2805d11fa 0x2b45fb89131236 0x8c42d0841500e6 0x77c47987fb0f16) (w 0x221c40881e30396 0x4143eb88ab0262 0x7c4c081150222 0x7e25e80ff07de))) (q (q (w 0x11842f386ed1a41 0xb442dd85170aaa 0x30407484ed11fa 0x244c2a588330606) (w 0x140425d83a70462 0x246c25e80ff003e 0x1e4195836080bb 0x360420a816d05aa)) (q (w 0x2fe44a987fb13b6 0x158c34189450746 0x20cc48d805d110e 0x127424f85010976) (w 0x12f407f801f0e96 0x12f407f8833016e 0x4b42b188aa80bb 0x12f407f850f068e)))) (q (q (q (w 0x7a43eb87fb0f16 0x17447981e303ae 0x1d4455401f803e 0x239202ec0970102) (w 0x230a00fc143003e 0x50c00f80ff0886 0x1c7c18c401f9066 0x18043d240b785b6)) (q (w 0x167c003817681d3 0xf041aa4131897a 0x323c27c8cd718b2 0x126c3cb8a6d096a) (w 0x4d609887a70186 0x37020b6c3610371 0x1d020bbc1570466 0x126c25a8c8f18b2))) (q (q (w 0x4c43d3813502ae 0xe940dc87a88323 0x1e5c60f8dbd05e6 0x172c004801105b6) (w 0x1e9c3d881350322 0xdac32441358262 0xf1402d87ab0a2e 0x30c60f86a51936)) (q (w 0xbfa0c8c49b05b6 0x3164247803d02da 0x1ea453684b50af2 0x126c09a81910e16) (w 0x4c43d382db0f6e 0x4d638d8096807b 0x21e20b6c5ff08c9 0x65644381918c02)))))) (q (q (q (q (q (w 0x239448d82d111f9 0x86616b88e483d7 0x19b4416424d8462 0x25a15ac20d090a) (w 0x17ec17d42098412 0x40c16f82fc858b 0xb66348878a85ab 0x4f609e81471155)) (q (w 0x5c402782c5099d 0x15141e3404f828e 0xb1647284e511ca 0x23ca179c53109c9) (w 0xb1647282f3058a 0x37a43608bfb0e29 0xc162fa82fa85e7 0x25a188c6870859))) (q (q (w 0x874503407980f2 0xd2610086e4866f 0xd462a1853d1845 0x126c4b5845307a5) (w 0x2b46dc435587b2 0x17621d2c1c50382 0xb6c2338319044e 0x1fc06443ab8646)) (q (w 0x4ec15387e9012a 0xeac5508319028a 0xb8c2ec82f90c52 0xbec19285df05b6) (w 0x177c3b5832505b6 0x18f4181872d021e 0x1a5c3a943cb883a 0xb6c4b481510296)))) (q (q (q (w 0x98c056823c87a7 0xe1c2a28463038a 0x195c246866c87b3 0x2c4154829d019e) (w 0xcbe286832f017a 0x1e9c30087a5000e 0x16cc66b809d07b2 0x107416d832101b2)) (q (w 0x3721fdc7b3070e 0x10461a58aa90bb6 0x104e2a386251841 0x225417f802f0195) (w 0x83415a866d033a 0x104c23481b101ba 0x2543d280070696 0x1e9c38887530c02))) (q (q (w 0xfec0aa81510296 0xe1c3d983d30646 0xf2c4ea87670372 0x152c0f181d703d2) (w 0x1eca06ec41d05b6 0x168426181b18bfe 0x39215ac0dd0f52 0x12042ac40e58916)) (q (w 0x2fa1e5c71901a2 0x21d413182a309ce 0x122c05e81a5127a 0x172c2818011018e) (w 0x2fc3098014818f 0x204c16982a308be 0x32c04d809d10ea 0x140c2e583cb018e))))) (q (q (q (q (w 0x1e9430087b2817f 0x18f40d8889e818f 0x37415a87930396 0x26c31684ee856b) (w 0x5ca133c26705c6 0xac3e683cb8292 0x1fba1e9c3250f96 0x72c3f6802b0796)) (q (w 0x804354873107a6 0x22419282db04c6 0xf2e37e87e88057 0x18a409d85c30396) (w 0x107419285df0056 0x10c3c243d3856a 0x4ec1e9826b0dc2 0x177c20e802b0c52))) (q (q (w 0xae15a85c3064a 0x368418b83ab0f09 0x1b84042877902d6 0xc9416d8113040e) (w 0x1d6c0e987e88087 0x4ec081838c840f 0x170c2ef8043040e 0x77c0e5876a8087)) (q (w 0x177c20e802b0086 0x9a4383402b856a 0x81e19280438de6 0x51409d86910fd1) (w 0x77c0e5876b040e 0xac15a83250bbe 0x51409d83ca84d3 0x22aa103c5df040e)))) (q (q (q (w 0x7dc21942d985b2 0x4ec0a2801b101a 0x1a44239877c862f 0xc9434a8175062e) (w 0x51419282d90c02 0x81c0e9841d0276 0xf2e15a802b04d2 0x2a8418c8a5d0635)) (q (w 0x254133807f135a 0x1f3c3c08755021e 0xb6c0a2813b0796 0x74c19285df083a) (w 0xad40158269040e 0xc94015804301ba 0x2c4653402b856a 0x14e41c381c50dfe))) (q (q (w 0xc0c03787b90fee 0x76c0e7863d05b6 0x202405440438056 0x14d407280d68153) (w 0xaa43fd80a90a56 0x1e1c11e8c15054e 0x6240d540a985b6 0x39630087ec81bb)) (q (w 0xb8c04d80dd0a06 0x2a419089ad0ff6 0x10c3c387df0536 0x2a601581cf05b6) (w 0x33c03b82cd0b29 0x68c24080af033e 0x13dc283818d002a 0x1de04d82e30022))))))) (q (q (q (q (q (q (w 0x1dc05e86f70fd9 0x26b41bf83850136 0x1de16d87870fbe 0x2f63fd80bf01c9) (w 0xc8402d804d00a6 0xa6c3ef80a900ee 0xac0e782db0f0e 0x41c3f440538086)) (q (w 0x18a438f822d06ba 0x1bfc4b485bf063a 0xb6c02180530646 0x232a021c02b039e) (w 0x100c04e8601065e 0x1bfc1ec88f31846 0xe1c66280d90b66 0x1f3c41087810fe2))) (q (q (w 0x7940ae82db0086 0xac0ed81cf03ce 0xb6c18a86968087 0xa8c63440539b12) (w 0xe1c08c84110d82 0x1c542ec818680b7 0x232c209805b00ef 0x14c47984030c02)) (q (w 0x25408c882105b6 0x1e043f881551b12 0xd2438a40538f9e 0xeac2338319044e) (w 0x16e1c382db0646 0x3d44f28459001d 0x3a054c5390cc6 0x176c03b40bf8812)))) (q (q (q (w 0x3429c8c79017e 0x46421c40778232 0x24c0ce8168817f 0x176405d82b114ea) (w 0x24e006864b017e 0x24c1cd83d70e29 0xe7403b8119001a 0x1de0ae85390152)) (q (w 0x122c2138091007d 0x2460518119171a 0x24e3c586010ef9 0x19041d9803f0106) (w 0x6ac178809108f2 0x1dc00785130146 0x46402d82db062a 0x52c13580a9073a))) (q (q (w 0x10c029853902a2 0x7940f381cf03b6 0x1a5c1c3802b02ba 0xb6c0a8814b04d6) (w 0x14d4175400f8086 0x39c667888d01ae 0x29ec3f4815901c6 0x16402580bc807f)) (q (w 0xfe3ef803f00a2 0x12e64385031759 0x172c33d8227016d 0xc8c3fd86010fda) (w 0x1f7c16d804b007e 0x290c127893c807f 0x12e04a81190a62 0x32c5bc802f0ad1))))) (q (q (q (q (w 0x14c405a85db0d66 0x2f32017c7df135a 0x197427482af05a6 0xbc2ec870f0346) (w 0x144c5a380f50b6e 0xd944d6804b09ee 0x46404a82670016 0x14c40a781570fd2)) (q (w 0x3c14d87df007e 0x73c0ed804300a6 0xac0ae81e503ce 0x1f642ff87d68017) (w 0x14c00587b90b42 0x79c0e781db0086 0x130a005c02b03ca 0xc005400f8bfe))) (q (q (w 0x76c0e587928057 0xbc0938790805f 0x1fc40e787a8805f 0x78c00d403f93aa) (w 0x75c3dc40438eaa 0x37c43d4404b83c6 0x43c06640518372 0x72c3f44053864a)) (q (w 0x16e08981030036 0x1fa40ef807f0ed5 0x1fc3b440778f72 0x1dc0e581d30036) (w 0x5bc5fc81750276 0x45c1f8805a8037 0x6e19282db0036 0xb6c02dc04d0639)))) (q (q (q (w 0x1de192801b0282 0x1804041c0ff0b2d 0x182c1e482528123 0x23244c088cd12f6) (w 0x24c5b682170122 0x5ac08b878503be 0x26941df83e500ee 0xc9416d841515aa)) (q (w 0x6c0a0815d083a 0x44c081826a80ef 0x6c0a08077071a 0x43c0a0838c8037) (w 0xc9431140778036 0x28e029801a8123 0x2a63fd81d305b1 0x39205ac601062d))) (q (q (w 0x1fc239809303a6 0x51409d80a9016a 0x57420e83250146 0x5d403b801b031e) (w 0x6e192801b021e 0x1de3aa81d70fd1 0x1dc3488cd50039 0xc940a081450276)) (q (w 0x1de1c6801d8036 0x10a051c60111e5 0x1dc081804397ee 0x14c3e781df0f02) (w 0x7400d83250fe2 0x10c01240538dfa 0xc9408781030096 0x14c31186fd0036)))))) (q (q (q (q (q (w 0x960158325003a 0x72c0eb87890f9d 0xc9400d801d004a 0x12fc074401d8056) (w 0x6b401f81310f4e 0x392012c1cf003a 0x942ff87fd0e6a 0x10e300846c804b)) (q (w 0x4c43d3405382a2 0x177434e81a280ef 0x70c0b640a9812a 0x13602682e8816b) (w 0x9404986010169 0x2d600e807703ca 0x1ad40648a85048d 0x182c1d18751006a))) (q (q (w 0x85c153829d0972 0x2d5404b8c09143a 0x7ec0a883ab0632 0xbf42e682fb0706) (w 0x172c0f9867b0926 0xb6c03b80b50a06 0x2d6012818f003a 0x2de1cc868f1add)) (q (w 0x9405a81550b7e 0x1d9c0f38780804b 0x7940f487a8816b 0xb3433586108177) (w 0x1d4c2ff88b30986 0x79c26240bd85b6 0x19ec1ae809b017a 0x16fc1cc86371ade)))) (q (q (q (w 0xac16d81550ca2 0x9405d80b5007e 0x79c14340bd803a 0x9400e80bd00ee) (w 0x2f600e8e29004b 0x122c248832d0669 0x2545e683d10902 0x366c05fc0b10232)) (q (w 0xb6c1c18319053a 0x366c08c80a88193 0x1c5c064841f0bb2 0x2a605e8025003a) (w 0x52c38886450ea5 0x1d9c0e9879302a2 0x2a40c7801d05b6 0x52c34b875a817b))) (q (q (w 0x2f40f2829b02a2 0x1eca054c2db0152 0x2da05ec025003a 0x2f40e787fb1066) (w 0x15fa012c0250152 0x35cc04f80cf133a 0x4466d81bf0a6e 0xdf40098d6f02a2)) (q (w 0x16c0554011815a 0x2416d80110816 0x1d1a004c0ad02a2 0x1f543058011881a) (w 0xa3c067405b892a 0x2b402d80090506 0x76c03787db0fa2 0x4c6b7836b00a2))))) (q (q (q (q (w 0x54416d8ad50056 0x2600e8025005e 0x1dc1128afb0c29 0x35bc02882db0012) (w 0x74012802f0026 0xe6400e80250d92 0x74012802f02a2 0x1f3400384b08013)) (q (w 0x4c0aa83988027 0x9401785ff0fb2 0x12c202dc1db003a 0x19f430b409f844a) (w 0x16c04f84b10026 0x14401782db03b6 0x26004801d004a 0x130c30c820f0afd))) (q (q (w 0x18dc1cc8d6f0bfe 0x2420e807702aa 0x1b2400e8025005e 0x1b32004c01d004a) (w 0x27c0094025803a 0x76c02880250fb2 0x3a2012c01d0d92 0x940288077044a)) (q (w 0x6c2012c01d0d92 0x16b41f6405b803a 0xf407440778a12 0xac3d9805b0986) (w 0x172c022403d803a 0x27e30081c280b7 0xff4049809b0ba5 0x11458381890b2a)))) (q (q (q (w 0x164c001820f0b62 0xb6c131807700b6 0xf40f280090646 0x3fa02dc0250a12) (w 0x58203bc093013e 0x8cc1428e250b5e 0x172c1c78ab518a2 0x544284836100ee)) (q (w 0xd427940779ade 0x6241b28673034e 0x365201ac50906c2 0x54403b853302ee) (w 0x7402d82db006a 0xf40f280090646 0x133201ac41f004a 0x255421e85eb0aca))) (q (q (w 0xfca02dc5330476 0x2da4056808f0a26 0xb34171816701a6 0x14cc231809b092a) (w 0x24c0aa865100b6 0xc8c00e84bf082e 0xf40f280250012 0x243417183f280b7)) (q (w 0x1344554077874a 0x2745dc85d907e6 0x1af44b280771b02 0x13624a82db0642) (w 0x2da40db89650351 0x176404d82cd02ce 0x1de24a83831ade 0x1dc1f98d9b0099)))))))) (q (q (q (q (q (q (w 0xf4404e8d80809b 0x12542ec81990162 0x366c0ec8588811f 0x25946c086bd0166) (w 0x69a049c4950a0e 0x13404fc179020e 0x1e2c03b808f0126 0x14c05681bc809b)) (q (w 0x63c0d385cb0086 0x10c0cb81cc80a7 0x52021c18f0b96 0x1c4a03bc1510d7a) (w 0xe7c1d186010972 0x10c0d5809d00ee 0x14c0be817b026e 0x14e04f83f3092a))) (q (q (w 0xb340d580430351 0x12540298d6f0136 0xce400c8da48087 0x14b404e801501e6) (w 0x2c41e880bf0a6e 0x17646b782c90332 0x5624a82db05c6 0x54021850302d9)) (q (w 0xf40f2804d006a 0x8bc015805b004a 0xf40f28025009a 0x106c4194015806a) (w 0xa1200ac035002a 0x31341968071098e 0x540158667004a 0x8bc3c54015806a)))) (q (q (q (w 0xf40f28035002a 0xe00188ea802b 0x35fa00cc8f10b76 0x15dc32183510166) (w 0x100c1c081550a22 0x640f088f306c2 0x79405a80250b4a 0x182c3a3894b003a)) (q (w 0x54479802b11ee 0xa00cc03d03ce 0x1d3439e801915da 0x25c47882c10c16) (w 0x23cc01588f70646 0xf40f38009002a 0x4dc5c28aa88007 0x85c17f83570bb2))) (q (q (w 0x252c30e8a6f03f6 0x182c3a887470d6a 0xb6c2e5858d1172 0x23cc4108323012e) (w 0x79405a8025098a 0x23cc01588f7003a 0xf40f38009002a 0xe4c07840198006)) (q (w 0x23cc01588f70032 0x6601e81e7002a 0xbd461185111ad9 0x26c166829516d2) (w 0x27bc23182630b5a 0x208447983610806 0x9400c851703c2 0x23cc00e81e5016a))))) (q (q (q (q (w 0xf40f38009002a 0x17fc38b40038006 0x392004c01d0006 0x1ff427d87ef097e) (w 0x1c5c01e81cf0012 0x74001803f005e 0xd5469d88b88007 0x126c64d84cb07b6)) (q (w 0x5630683a88013 0x6643d800707c1 0x7629d85410509 0x13c2012c50f0a7d) (w 0x19f4236402b8286 0xd62a18c9c805f 0x154201ec0bb0169 0x198439b4043883e))) (q (q (w 0x5e00b851a809b 0x224a006c00d0419 0x14e16d83031382 0x25a02dc2cb012d) (w 0x80404b40718406 0x23e2c7809680ef 0x25a049c585012d 0xb3c04b409f8b22)) (q (w 0x2ae16380968153 0x25a044c089012d 0x21404b408d811a 0x2060408096810b) (w 0x25a03ac075012d 0xc9c04b407d80fa 0x2de1918096816b 0x25a05dc227012d)))) (q (q (q (w 0x81404b40bd8456 0x3261058096817f 0x25a06bc22d012d 0x96404b40dd8652) (w 0x38e1208594812f 0xbca073c2410655 0x3c6044802308c2 0x3ce25e80610805)) (q (w 0x117207ac60911a9 0x197c0b141078a5e 0x232429987ec8227 0x1e2c0348a728233) (w 0xa41d640699186 0x207c537824b043e 0x1b41e489d90d5e 0x1e2a014c709060e))) (q (q (w 0x494486412783ca 0x247c41a88870a2e 0x4c61e48833184a 0x1260698049019d) (w 0x34640b9814504d5 0x51403c826a828b 0x53e00388b48297 0x4e20acc08902e5)) (q (w 0x317c2554139827e 0x1c84596413f8f9e 0xde4094815e82c3 0x58e1e085fc82bf) (w 0xbf20a2cc0b0289 0x59e06e82df0412 0xb8418f80bb04e9 0x9aa0b4c893135a)))))) (q (q (q (q (q (w 0x7140bc817b0512 0x11ac2cc416d8382 0x5de2dd8aed0bce 0xa1a0bec2090d71) (w 0x2f0a0c3c8f3097a 0x10a4244418d80ea 0x16ac00a86330c32 0x1c84588418f8c1a)) (q (w 0x13d414241998e8e 0x14bc451419d8a0a 0x15d40ce82e4833f 0x69e298841f0347) (w 0x316a0d6c6d105dd 0x22220dbc53106da 0xa520e6c8ff0376 0x2fe05f809b00b6))) (q (q (w 0x1e4042c08504d5 0x7ce03b857e83b3 0x52437980530c32 0x40c066405381ba) (w 0x18fc0a540cd8276 0x8a2081c2db01ba 0x52e05b80d702ae 0x55e05b835f03e5)) (q (w 0x166c17d80db04d5 0xc6405d861901ae 0xb6c0ab816905f2 0x19b40c88603016e) (w 0x61c46d40d7883e 0x4d6313813481b7 0x15141c381550081 0x2dc20f81348083)))) (q (q (q (w 0x9e0138404826b 0x64430181351571 0xd843dc40d781ae 0x13ac32e83810a8a) (w 0x17a406a85b90b4a 0x1cf41b583930d4e 0x78c237860d0e9a 0x1de03b873082ab)) (q (w 0x1a8c6a4805b04d9 0x2240b58db7021e 0x235c30681e90efa 0x1f2a0b4c0dd083e) (w 0x78c14b8c3b00ee 0x50c0b4861b0cda 0x37420f863d1732 0x180c30081d70fda))) (q (q (w 0x23240f4802280ef 0x2334469846f00ee 0x24b43788601116a 0x35c30587470e9e) (w 0x1e92011c4c502ba 0x8c300807783ce 0xd641384023898a 0x63c142853b0716)) (q (w 0x169c029865f0ce2 0x33408140538316 0x31c414240cd816a 0x7b406c828481af) (w 0x5a60c782848207 0x79c0c5c0030f39 0x8c301805283db 0x3c43e540539572))))) (q (q (q (w 0x1fb40f481e30efa 0x1d3c49686df0de2 0x33443c860b0e8e 0x23240ae88190c06) (w 0x22d4466802300a6 0x131430080770c02 0x14e14080988047 0x18d40678bcd0301)) (q (w 0xe5c30c806f0566 0xdac67682ad089e 0x90c1bd84230cfe 0x1be20f86610c1a) (w 0xbb2066c5fb05fd 0x2140ba40f181ba 0x21606e810f09ca 0x34404e80af0509))) (q (q (w 0x120414240498092 0x12602480af8916 0x8c30185ff00a5 0x1b740378ab882eb) (w 0x5d43d2860b0ea2 0x1be01186010c06 0x29c02980850d19 0x76c37a40538a62)) (w 0x1e942ff88d712e6 0x180c037834500a6 0x29c6010046 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,51510100117918069358780894998945906716),(1,1499188),(2,572017632728244265),(3,139102516093015),(4,626464763194450338504130691144),(5,140203169079348),(6,631422265453843926784230334516),(7,138546585698328),(8,1697926886091186238),(9,1139528363938881564),(10,1153061709319610556),(11,77077212070959999209316404),(12,1139528365683712054),(13,123707340300340),(14,140202699579596),(15,9334768659959716700280),(17,77077507511629394467561512),(18,1139532215585316948),(19,279806488733480985624857493553),(20,8539149485082681995240049668857881),(21,9408807866973765755033),(22,123155906789520),(23,671110017394835484),(25,66498447197157976588894352),(26,118211392823431),(27,116561655931021),(29,14362280021),(30,15033630864),(31,15033680024),(32,9445881515600095142047),(33,1040453574142926980),(34,1139508573870653492),(35,131955623403632),(36,68010120926458884253614215),(37,10604478561),(38,9408979012003527122996),(39,64986699608804486940778548),(40,15033663640),(41,631421964071191482336969433128),(42,14363033720),(45,97318390079528),(46,657605269384003624),(48,76472860089295311148228663),(49,1139537709519003701),(50,4685936913317500477465),(51,66498779238544156535169158),(52,99139296554613400769445913),(56,95118829854760),(58,79723788034088),(59,116558433886292),(60,84121834545192),(61,14295834777),(62,110510113611816),(64,79723788017704),(65,117661972234325),(67,7416298266895443984530),(68,84122371432488),(69,549710364621833915466157047953),(70,110511187370024),(71,1974312),(72,9371770232298968088628),(73,1892392),(75,6789194543930004275240),(76,138548733771828),(79,1646632),(81,15033172053),(82,14094348370055435001918),(84,132503030603816),(85,97318524297256),(87,123709689569425),(90,101717107744808),(91,101717106917416),(92,9335065931074389057742),(93,100617059360808),(94,127005338427432),(95,8707709974639147098152),(96,8117526759769019457588),(97,959348643239198744),(98,9335020892328060756020),(99,14228324376),(100,11074052136),(102,950362886475251764),(106,7647099845561589291390735718416432),(107,72845824340035835939397768),(108,9408825870374541697174),(109,15034138720),(110,101715093651496),(111,8523382168584002486419),(112,120960574529669),(113,131956832010281),(114,116558836736030),(115,101717039816745),(116,116558434082840),(117,116010960257179),(120,963854438668599336),(121,9334597489634342150199),(122,14228062261),(123,9335047914476721348704),(124,572023678968455193),(125,69827109306423),(126,5192928279893476485829761893859380),(127,139102583947384),(129,77076954019223093254529174),(131,1013432526134935672),(132,117108525670534),(133,117107988783156),(134,1013430326977044532),(135,86321931657268),(137,77078356138414129341022365),(139,117108257234996),(140,8302039252440206442526),(141,42041399453605601884095902070009266296),(142,121510330744989),(143,138551887863880),(144,959353042561581192),(145,10201530465),(147,9664659481),(149,959367887646138420),(150,716156463324733575),(152,56827985787969369835217742328976973849),(154,9445881522744772165672),(155,1085469776657268881),(156,87421443301508),(158,968358042658701432),(159,77077286110168660109893728),(162,959367887981846664),(165,968374534258720808),(166,8523395679379462021252),(167,9334953287748799856712),(170,4204037599978985519077177950034141600691945502),(171,1139511322648936488),(172,828746454143213608),(175,572017629506822169),(176,1860043275650916393),(177,968391028141760564),(179,689132116713570344),(180,633902378470253122026061709364),(182,549702807765550168858441203844),(187,500916748117353100192416018919107626139692),(190,828762946682650664),(191,123709353959577),(193,9408852904619977990301),(195,15033172055),(196,86321663098932),(197,83566508015640),(198,6493970066010503438376),(199,77380661434357069687046196),(200,116560447348790),(201,4462655056205404788154478449705044),(202,14228570166),(204,1697917539570868265),(205,1148557001254240328),(206,139103322218702),(207,9445818456959310553295),(208,126457260597391),(209,633902378470208089879152877730),(211,9445881522747994808535),(214,5192928284428313593659594359890082),(215,6789117975588439728263),(216,10201571352),(218,64381166666242057993084980),(219,77077507516134644034158792),(220,10470228065),(221,3800421132487614603289),(225,76472860080309007312625748),(227,10469965855),(228,8080633258427125235852),(230,623991299749632836744430034969),(234,846777894948618292),(236,84122438541352),(238,1148557009375371469),(240,138553498476640),(245,76775276011639157526609993),(246,83569393713204),(247,712789),(248,631425893485965129096285642909),(250,846774598091571252),(251,1013427027301343385),(252,5132011720999380514724000937722004),(254,10920963413135516311560),(255,1139534415615606868),(260,11073388584),(264,9298167940976811319452),(265,11074052148),(266,932355636938809479),(268,14363033686),(269,117112150016197),(272,31133049917342388060495894),(273,10604183581),(280,139104395993301),(283,631419243840446822990715346996),(287,15237582624166085582921),(294,1139543211977130070),(295,1148544363515273416),(296,15237474523479364001817),(298,106390158108042179981795401),(299,1661888742552166473),(301,1148555358832025663),(302,132501352284184),(303,140204712927451),(304,1013428127752880263),(306,9335070434673411792948),(309,9798992004),(311,572008833883758614),(312,140204713058492),(313,76774980719650129266786446),(314,102266259734690),(316,77380587593328783898837112),(317,118210788794515),(318,122060220833990),(319,1062973771168653364),(320,9408979020254428274903),(322,14631420108),(325,631425893485978639895167754292),(326,596725486757981531665477328937),(328,828748653367722036),(329,7859236316688510255249),(331,9445881505701604614294),(332,1148557006959247517),(335,8117526774614708133940),(336,596747549912547503969776623657),(341,69521167673658755832266900),(347,13577312601638340780073),(348,9335052420825128099997),(349,1139543211977195725),(350,10604183577),(353,1148550411634614491),(354,9408528609707780145238),(360,4685981958111276752969),(362,828752501658509364),(363,117661972242518),(365,12282388532),(366,12550823988),(367,12013690932),(369,103915459944500),(370,9445881522747390787746),(371,14295834744),(374,963871485595402292),(377,5172611198900231592598311581843508),(378,101715899752500),(379,123709488275657),(380,140200551833772),(381,846777896961998900),(382,828760198978109492),(383,846774597487591476),(384,846777896022474804),(386,1130506872912248884),(389,8486484173537817460935),(391,10604478584),(392,7416419867384119222324),(393,72846562295392469364818062),(402,101717107744820),(408,959348643239854132),(409,77078356138428421582872628),(411,255039829302720546188015509512),(413,1153060607929049303),(414,1148550411231821983),(415,990910129816936500),(416,120960709206217),(419,139102516387987),(421,1148538315798208669),(423,11806479219254102499369),(425,11806479219254102401053),(427,842263300809064500),(429,1139514621251829917),(432,139100905775156),(435,76170443977819527712964661),(438,1148541614467727495),(439,1819524075560099884),(442,16912416821),(445,1148557008301646014),(448,9335133494965008302268),(455,8080633274370178130068),(456,8744716073670656098356),(461,1148555357825917087),(464,968391031362994228),(472,1013431426488401973),(475,1148540514956050552),(476,77379554481075717401731192),(478,9335065929424986906758),(481,954875284611965060),(483,10604183649),(486,1130524467044843668),(487,72845455396146612872118417),(490,9408879922918737567889),(495,9408979020803647176866),(497,1139537163924217958),(499,15435874389),(500,1013430876867518609),(501,1035945575462789254),(505,8117414155483543019572),(506,7932928698149116190855),(507,1040449725516685447),(508,1153045214363558047),(512,116558836539476),(518,1860056472676524094),(519,932334193106534532),(522,8301967165713808564359),(527,163),(529,1148557009174143191),(530,69521167687169556727668870),(536,138548935098393),(538,9408979012007084335266),(539,572010484828921878),(541,1130504672546816052),(543,138548666663009),(544,1153061709319733421),(546,1139543211976663092),(547,1139511871331786804),(548,120960709206212),(552,932341889620869256),(557,1035942826683719814),(562,138552828133500),(564,5172564143275981133106339327909940),(571,9445881515601102069975),(572,123709689569481),(573,176477455179807),(578,5172559195142712139902418035023924),(579,64987621964039613358063668),(583,118209782145156),(585,959367336615452819),(592,117661972496408),(594,139652204839033),(596,1148536116775346377),(599,117658213859353),(600,116558702518300),(603,126458065264742),(607,1013428127953821748),(608,633901773896662832674883518516),(609,138546787024920),(610,123159530381408),(617,8523364151436311257238),(618,1040449725516734599),(619,42540427899124553931712959405897261206),(622,8301994201055870820505),(623,117111142899764),(624,1139528367697264668),(630,9372085527150213128245),(652,231451358846998),(655,990909030103982132),(678,522459663867091640850098307217),(679,8302039254097997709509),(681,968387732626989209),(689,120960574496901),(691,4685981934469159133206),(696,140752589652175),(697,463909248687333417),(699,139103053660317),(700,139103053717710),(701,10920981455022487576612),(707,16174219366),(709,9445881522746920943823),(717,846777896961876020),(718,14228062295),(719,138548666638360),(721,9408965491310919409814),(723,1148557009375387855),(729,9408771827179013193873),(730,139102919499972),(736,4685981958111478079561),(738,138554573168781),(741,117108525670452),(748,851275997957562420),(754,959382182505422900),(757,120410952949910),(760,1139534415213011094),(766,968391031027605556),(780,1139514621251829812),(782,10920801280799883427865),(789,1153054010859233485),(800,1013431976244936861),(803,15033663608),(807,1139527817807241268),(808,968361341596360756),(809,66498779121447266145042484),(813,77078356138423475189858356),(820,1148557009375043636),(826,1787965337157812228),(827,9408839379524156366998),(831,9445872513899069415476),(832,9335052418626105188514),(833,123709353992340),(836,21761550277852453192908804),(840,828746453807570996),(842,689132662241525788),(844,9335065929424986906676),(845,3547417),(854,8191286718314182787217),(856,968391031362986036),(858,3547433),(859,42207877481547381159018756632776679560),(863,14942340130748496445506),(864,631422264347052794260856381492),(865,6936818032266821402764),(866,101717040627753),(867,1153060607525888052),(868,10470228088),(871,3547447),(873,14228103288),(874,1736829),(876,1153060607123234868),(877,7859209280796557885492),(878,3547457),(879,227054990057503),(885,17046683733),(887,3481929),(888,3514697),(890,1139534415614607388),(892,119687567288493311217205314),(893,1153054010859307153),(896,4464440867097980248089),(897,1139511321576022068),(898,16107044949),(900,3449161),(901,1139534415213011092),(906,77075441242078467832651828),(907,10604445816),(910,3514721),(912,3383655),(913,3449191),(914,495452587550908438),(916,572019281995685929),(920,55617007907890002828402740),(921,9334881253798960111668),(922,1139527816062410804),(926,3481969),(927,5756068781163868618805),(933,1139534415078768788),(939,950360687451996212),(940,38387564232372776082063408),(950,1148557009375518910),(951,8523413689382341042342),(957,1153061708313092311),(961,1697913688528707625),(967,117658213949526),(975,1153060607123661005),(983,9664659485),(995,119860593524856),(1028,1148557009174143198),(1031,1657454962584191024),(1041,13208440776058034905161),(1045,170430141227039),(1048,9371914347487110922366),(1095,950363987262095510),(1097,77075810226508334890238102),(1109,80273342496888),(1111,1396163716931960851),(1128,210015244632123),(1158,549700692145365843257385468049),(1174,3383639),(1175,9445881516149314019487),(1177,1720444884228038718),(1184,138003474981012),(1185,9408965504507206557855),(1186,119861063303365),(1188,1148536116573626521),(1189,3383679),(1193,69824827285535),(1199,1148557009375428796),(1200,1148557008704381135),(1205,1139528917520589001),(1206,1153061709319864508),(1211,163281637924902),(1218,1153060608666992819),(1224,7933005284632488460420),(1239,990909029164671124),(1243,77380661380295180246335647),(1246,1153061707440586911),(1253,170432825581606),(1256,628941247698974383220349649038),(1259,38387195238940657974698025),(1261,716156463525953656),(1265,572008833883758630),(1268,1148541615004549240),(1271,1139531116677685405),(1272,76774980719648479999344782),(1275,3514711),(1278,860283745827127432),(1280,188570405363750),(1287,12101573072442572193860),(1296,8117414155484079988869),(1299,1396163716931960863),(1307,7674638263315883761806),(1308,7464233777429770583498205906436162),(1315,1148548761762881695),(1318,4868332964281059952613237246247048),(1319,7674534665130284777605),(1320,594278926303840326245927731336),(1321,8117553784115361456276),(1322,7010478906672111837326),(1331,1720444883154165815),(1334,118211795779732),(1339,7674638264415529607304),(1350,8191345248066774179987),(1351,8744265658176272465958),(1370,626464157218722869561510830228),(1372,16913170553),(1374,8855473099851636269140),(1396,38387564200843729929641992),(1398,13577375657532561612848),(1401,1657386792527724585),(1402,8855121781692070961176),(1407,828762947421675668),(1410,9445872500151751557277),(1417,77380661420845722727334094),(1418,1139540462862303411),(1422,122060220211335),(1435,1004420928095117432),(1441,1148557009375576286),(1442,9445881522747390484639),(1458,1148557009375469775),(1460,8892262985418564313228),(1462,59847953106111429574983815),(1464,1441214007326769193),(1467,176480139853886),(1471,1139532215585316984),(1472,8781690634858913194150),(1475,122060219670551),(1477,8892262976071775912072),(1484,8228216247351033626654),(1485,77078356138405333248000157),(1491,10469965849),(1498,8117490733720443977873),(1501,9445881521099196719263),(1504,140204713058524),(1507,170427993546777),(1509,1013429776952729720),(1511,981899631557910648),(1523,1139534415078654100),(1524,572023680042197033),(1527,1860043277261791305),(1537,6789108968389319204997),(1539,118211795796118),(1543,314470925933311835585707712529),(1556,137454457340082),(1558,120960574963845),(1559,1657386792661884945),(1563,122060489285767),(1564,9445881516150320652447),(1567,7933059319583089041543),(1568,1657386792661942313),(1580,118211594543254),(1583,1148536116774953113),(1584,689133216293068933),(1585,707149264204210309),(1591,170434436251703),(1592,8892253978219175354504),(1593,1153060608667254963),(1596,9445881514501254660255),(1598,9335178530960543547549),(1605,1148557009039925468),(1607,117112082899092),(1609,1148544913002610895),(1611,1720444884228038711),(1613,122060220809351),(1618,8523395679382683246727),(1622,118211795820692),(1625,227059285286982),(1626,8191322758109539254407),(1629,1067474069576982676),(1630,1139528917520195737),(1634,9408663734191356371094),(1649,999917329071923353),(1679,10920936392637465042952),(1680,12101528030949210136644),(1692,1139534415213011140),(1693,1139534415213011077),(1696,13577312605486631723077),(1700,1148522919883980959),(1702,1540287703248461831),(1704,59243416400319521383055493),(1716,6494042131301458346120),(1717,6420241645857945133211),(1718,626464157218677831915835392145),(1719,860288145685758111),(1720,84628017435285879810891796),(1728,1013432525396369528),(1741,824246153117728888),(1750,1148540514217484408),(1752,711638568166678583),(1759,8892344073304957091960),(1771,963883583378350223),(1772,12101501001654058950673),(1775,711634717661126679),(1799,5645361291824506896504),(1801,139648446742625),(1809,9408915957763271942264),(1812,15033630840),(1813,10469965921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2601695 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1984030813510f1 0x14c3018ab91192 0x8e0118601116a 0x14e1728b650339) (w 0x14a037c0b30509 0x8a029c5310cc6 0x13f40d64023811e 0x44c5cd82850a76)) (q (w 0xa12042c65f0b4e 0x2fa053c0d90b66 0x2ec30c40bf8b62 0xbe424783190b36) (w 0xb6c05b81571126 0x366306867e8177 0x8a089c1e30f95 0x3741484023813e))) (q (q (w 0xc440b94135811a 0x5d60ed87ca82af 0x6063fe81d10f69 0x114414a842b092d) (w 0x69a069c09b01a6 0x1dec142419d8cc2 0x69e2d3865f031e 0x68e29886610345)) (q (w 0x5a63318b6502d1 0x1fb412f84791379 0x186030882b116a 0x1fb2011c0930045) (w 0x69c55c41ad8396 0x1fb41998ab883a3 0xf140b041f38dbe 0x322a0b0c12509a2)))) (q (q (q (w 0x17ec02242018b5e 0xd5a022c3dd0056 0xa9413a824503f6 0x1141424203842e) (w 0x43c4f782990e2a 0xc3412d8724808b 0x87430587510d9e 0x81e5c08576840b)) (q (w 0x7d2022c6190089 0x6240ea41f585c6 0x36633080d88313 0xa120b0c1610409) (w 0x180c00141d594a6 0x82e3008879040b 0x233410e82b70001 0x35245b8804504ee))) (q (q (w 0x29c23781550712 0xd840458299116a 0x1df40a181e30f96 0x75c0f487ed1732) (w 0x1d3436e86cf0e7a 0x107c31e860b0ea2 0x8c469820b119e 0x1804465860311ae)) (q (w 0x630088cb00ee 0x11632a85f503e9 0x25b2000c5ff0001 0x233430c821d151e) (w 0x68c16085b9055a 0x235c330842306f6 0x82c30088d3083e 0x17fc30180010046))))) (q (q (q (q (w 0x2bcc21086f88003 0x19d42378bef1a42 0x347c45780210d12 0xb0410e8d4d0af6) (w 0x24b43a886b50d9e 0x1cf43a786f10e8e 0x318a010c60b0e9a 0x5c234826b0366)) (q (w 0x13ac01280d50a8e 0x107c237812d0326 0xb040eb87ed0efa 0x78c3e583610d2a) (w 0x235c306860b03d2 0x8c46988cb0c06 0x940ea408b8c02 0x233404588b507aa))) (q (q (w 0x1a541b082990042 0x75c0f187ed0f96 0x7a43be820510f2 0x232444888cf11ae) (w 0x4301815d1196 0x17fc011860111a6 0x8630088cb00ee 0x6e01086030035)) (q (w 0x232400d806110f1 0x1d4436786610002 0x630080210c16 0x1e9430180d902e9) (w 0x180401088d70002 0xd3c00140018bfe 0x69c2e886188037 0x72c3e5402184e2)))) (q (q (q (w 0x197c5a280850fda 0x21e40008ab9083e 0x180c0c740258c02 0x420f88d70cbe) (w 0x14ec14285ff0c02 0x662012c0250a82 0x455c8b430b72 0x1e0a030c0230c16)) (q (w 0x182c0308b9906e2 0x9401186010c7a 0x29a012c601119a 0xe1c20040618282) (w 0x21e4301800a80ef 0x614142400b8c02 0x26dc16e8343002a 0x19a426086191a92))) (q (q (w 0x183432f8c390c06 0x1b7c3f68001083e 0x232430587470016 0x35a005c601004a) (w 0x2ae2006c00d00fe 0x1634000400b8016 0x2c28b8bef116a 0x94464860b0e8e)) (q (w 0x1db2005c601119a 0x2c4658ab900ee 0x5630088790002 0x180420f81d11191) (w 0x180c000800b0b92 0x182c3a3860303e6 0x2c3008001083e 0x14ac32d400b802a)))))) (q (q (q (q (q (w 0x107c3018ab902d2 0x180443c800b0002 0xa2c4db81fe802b 0x14c4648a270fda) (w 0x107c10e86030cd2 0x1b3c00086630046 0x8e30088d70ea2 0x2334161860302d1)) (q (w 0x180420f88d70046 0x5430580010016 0x13c243400b8bfe 0x37419f81170c5e) (w 0x56005866d0c06 0x10bc142858b001d 0x126c30185fd067e 0x54005824f02ba))) (q (q (w 0x25ac00e8680802b 0x1ec00a401d883e 0x54c65a40158016 0xe6c1ad80670047) (w 0x96287860d0936 0x180c00a81ed10f9 0xd2c0128944809f 0x14401f8025818a)) (q (w 0x2c20f81e90ece 0x19b430181e700a7 0x79c3d14067802a 0x19c2a2803e80ef) (w 0x9401e4067802a 0x2f1c3f8854500a2 0x1d4436780670f52 0x5420f800b0c16)))) (q (q (q (w 0x96336804f0c06 0x2c30186d90371 0x28da027c015004a 0x2cc2278d4900b6) (w 0x107c58986590caa 0x1d4040826a80cf 0x54027859e80eb 0x18340f0404f83ce)) (q (w 0x1514028803d00ce 0x21f43d48bc70fe2 0x182c3a886cf009e 0xffa00ac025002a) (w 0x8444c8826b00fa 0x1ac425984df023a 0xa141d7841f0936 0x9633684770c06))) (q (q (w 0x19b420f86030175 0x2d461f403d802a 0x10401f800b084a 0x9200ac015007a) (w 0x2c00a801d0952 0xf7c27c8284802b 0x3a00ec1dd0b4e 0x9f422a88090c06)) (q (w 0x2c24d8015036e 0x12fc2ff8430804b 0x9f422a88090c06 0x2c24d8015036e) (w 0xbdc00a4025804a 0x30b200ac0250016 0x126c0218c930af2 0x23c0498014804b))))) (q (q (q (q (w 0x22140b088fa802b 0x17f41e283a7141e 0x1bc43a3800b04fa 0x14c00a860b0e9e) (w 0x79c30184c30c1a 0x1b1439a8050807b 0x180c26180250083 0xf40f380150016)) (q (w 0x740f384c2804b 0x107c301800b004a 0x317c65e804a803b 0x2c00e88c500ee) (w 0xe8200ec6030006 0x2c24d801d1936 0x4fa00ec5ff0c06 0x540058041197a))) (q (q (w 0x740f0801d0c06 0x3a00ec6030006 0x29b41d387010e16 0x9f41b686db078a) (w 0x5400e86030936 0x10d2007c41f0016 0x3c08f4015883e 0x2c00e801505ee)) (q (w 0x5608a826a801f 0x3c2a28531007d 0x14ec142850b067e 0x76005800f0a82) (w 0x7447a80990301 0x180c00785450a62 0x45c647400f8bfe 0x25ac3d1401d8936)))) (q (q (q (w 0x1bc06840258f6a 0x120c142403d98e2 0x2a4638803d007f 0xe54407863a807b) (w 0x107c26b4041868a 0x26c6a4816c8097 0x230a027c41f012a 0xdcc206405385ce)) (q (w 0x1be1b180be80cf 0x1d4135803901a5 0x35b40d4818d02f2 0x26c02d836304c6) (w 0x14bc2a74039883e 0x67c14240778892 0x1f633282bb0676 0x41c332862b11a9))) (q (q (w 0x3d203ec60900fa 0x206294852f0172 0x30bc159811b0f15 0x16ec36b8739072e) (w 0x23f41b980670342 0x2c741fb888709a2 0x338c69d88c3028e 0x235424d82f7077a)) (q (w 0x1f40408913069a 0x116c06540678fae 0x2ac6b4407d8342 0x107c6b580328103) (w 0x2165b487c68067 0x9d2045c2e701e9 0x107c1ad40a7883e 0x2e620f85d88153))))))) (q (q (q (q (q (q (w 0x103a05dc41f0c31 0x107c36040bf883e 0x35620f8d6e818b 0x1cc206bc41f0e29) (w 0x107c02640d9883e 0x45620f8b04809b 0x243208dc41f1569 0x107c5cd411f883e)) (q (w 0x4fe20f8d6c825b 0x37a0a6c41f0299 0x107c6a440df883e 0x4de20f813682ab) (w 0x194a0b0c41f0a99 0x107c26e4169883e 0x5d620f848482db 0xbca0c0c41f03e1))) (q (q (w 0x107c004418d883e 0x30620f80c08013 0x820c7c41f0405 0x1cfc2f84021883e) (w 0x38a407a870b1a76 0x326c084419386ea 0x235424d870b00ee 0x64c3048e290a12)) (q (w 0x4140ec419386ea 0x235428080668333 0x191c30389190c12 0x317c11140678326) (w 0x19c48d819301ea 0x2db445540678fae 0x27f406880950896 0x6fc4f8827302f2)))) (q (q (q (w 0x50c2a180b30d5a 0x5bc08081d8833f 0x32f41ba410182e6 0x1824033819311aa) (w 0xaac251816080cf 0x6bc60188aa82c3 0x2a436180a682df 0x1c406941738102)) (q (w 0x2040b980a900b6 0x51c62c405b812a 0x4c43644071817e 0xdbc393827713ee) (w 0x239448389331046 0x3542040c7b300ce 0x366c08483c10192 0x2a6249807502a2))) (q (q (w 0x1be054806f023d 0x9c60780810f15 0x149c3fd85bb11a2 0x230c16885250d7e) (w 0x18c47e89130f66 0x246c03388e51232 0x1b22013c8a9120e 0x1d7c384806900de)) (q (w 0x221c28b83c9004e 0x149c3fd80ff00ca 0x244c3d988c305a2 0x239448c806311fa) (w 0x1aaa013c91b00ce 0x9dc0fe811f1966 0x1cec0bb8aed0d92 0xb0457480290f16))))) (q (q (q (q (w 0xf240f788a900da 0x19444385250a2e 0x230c16885270ff6 0x246403188fd0f66) (w 0x244c013806711ca 0x350469040279236 0x1c9c39086f10e72 0x16ec013856f08d6)) (q (w 0x18c47e88c30792 0x2394489891b1232 0xb9c07f402780ce 0x9e48c802700ce) (w 0x9c29182d100a5 0x246403180ff11fa 0x19c472891b1226 0x11e40c140278c0e))) (q (q (w 0x8041a58e228053 0x31e40ed87d7022a 0x1984280844102aa 0x1ecc1ba81cf0ff6) (w 0x167409188f3004e 0xee2013c06711ca 0x602029c40708fe 0x257a031c1dd1b5a)) (q (w 0xae43e34069825a 0x1404029862b1b02 0x3fc36487170cca 0x38a403380271232) (w 0x115c6eb40278c0e 0x2a34135405393a2 0x2944225844d16da 0x16c05580bd01a2)))) (q (q (q (w 0x16e09f80b10112 0x3b425c856118e5 0x39c0b7849f02f2 0x1f5c287811100b6) (w 0x1fec092878b03c6 0x75c21b81e911fa 0xc0c01388c30b82 0x239448c80ff1236)) (q (w 0x152c335891300ce 0x19c48c80ff05ce 0x230c146808f00b7 0x16c033891b11ca) (w 0x19c48c80ff05ce 0x1dbc2a4405b8c0e 0x47c0fc81bd09c6 0x1e2c02982350162))) (q (q (w 0x32ec0f480d50236 0x23f4335850f0096 0x75c3fd81410b82 0x152c47289131236) (w 0x6a025c1111186 0x12c07f401b96ee 0x78c3eb86071232 0x19c02d8887004e)) (q (w 0x5608280148097 0x472029c07f1c1d 0x31c4042406f9716 0x4440e48367059a) (w 0xe0c35b4081804e 0x2a6287813e810b 0x6f2037c06f0101 0x35405380ad02f6)))))) (q (q (q (q (q (w 0x1bc04a809b1156 0x124c02980850152 0x5040f788d50222 0x75c0f487fb0f16) (w 0x239402d8887004e 0x1f5c025854b00ce 0x29a025c08b03c6 0x7043e380b1030a)) (q (w 0x5ca02dc6ad038a 0x7c01c8111009e 0x20604480ff0a1e 0x4446d6809d02e5) (w 0x3fc28780810072 0x7a43c583750112 0x12c01381d70ff6 0x78c3eb854b00ce))) (q (q (w 0xe240588a548073 0x1e2c00f80a902de 0x39c0eb87fb03d2 0x3fc08880390096) (w 0x9c0f187d700ce 0x331421389ae8073 0x293404e829d0196 0x168c058805300c2)) (q (w 0x7c0548493070e 0x7a40eb878b0ff6 0x143c30681110072 0x19c025802701fe) (w 0xdd40f187d70a96 0xf6044803c8073 0x9c01e834b0b39 0x78c3eb88e50096)))) (q (q (q (w 0x7a43c580670072 0x18a01ec1d70ff6 0x2da408e40618a1e 0x5bc33b8a8d026e) (w 0x1ba031c111009e 0x1e2c013807f012a 0x75c3fd806103d2 0x12c0f187d70072)) (q (w 0x27428681a480c3 0x22ac03181791b5a 0x4440d7806113b6 0x78c3eb804b004e) (w 0x1fec0f4878b0072 0x167401e80e703ae 0x1a201ec06711ca 0x1f5c02583750a1e))) (q (q (w 0x3d401e803903c6 0x126201cc0f505ce 0x15742b8879f1796 0xfe41ba803d8a02) (w 0x1f5c025c1cb0ff6 0x28e2030c03911e6 0x118469085e30842 0x149437487390aaa)) (q (w 0x16ec11f85170a46 0x140427688fd03d6 0x235403086670c36 0x244c45488c303de) (w 0xe4479806711ca 0x5fc01340619236 0x1842ce803911e6 0x2352031c06711ca))))) (q (q (q (q (w 0x19c47281ef0096 0xdd2025c03911e6 0x12e02580698cc2 0xe447980630fae) (w 0xfbc0cd837480df 0x18e01c806300de 0xfe42ae8571179d 0x7644ed812080df)) (q (w 0x1bc333834701c2 0x23cc03181f70a06 0x246c6d880270072 0x1fe033888711ca) (w 0x155c2ae842713d1 0x140c0fb807f00d2 0x9c01c88f300c6 0xfe46df406381ea))) (q (q (w 0x1a6331833d0c56 0x18c03fc23106e9 0x18e07a803911e6 0x2d457f81990289) (w 0x9c03188d5061e 0x51409d81d88103 0x2d446a80810202 0x18e304802700c6)) (q (w 0x2352040c3c9066d 0x239403081ef02da 0x19c01c88f3004e 0x23cc025806301ce) (w 0x5b43eb404b8072 0xe447980270096 0x12e07a806301ce 0x12c01c807f11e5)))) (q (q (q (w 0x12e03388e50b3a 0x155423082571881 0x23f40f585bb0a2e 0x23cc03188e509da) (w 0x244c48d80670072 0xdac44740619186 0x6c00a84b30472 0x1bc28b84bb03d6)) (q (w 0x18448c86670aae 0xe4479804b00c6 0x235448d8067004e 0x23cc1d888c31226) (w 0x1fec0a088d50072 0x5602580270396 0x1e2c57484ed11f9 0x124c03780530cce))) (q (q (w 0x246c48988c311ca 0x23cc02581f70a06 0x17c03380270072 0x6c276891880bf) (w 0x18c1bb852703d6 0x246c02588c30072 0x48200dc06711ca 0x6c3fd814100be)) (q (w 0x12c01380150fae 0xf200ac8d51226 0x541ba866104be 0x182446a803911e6) (w 0x7bc03f88d4802b 0x239400a803911e6 0x27a437d401580ce 0x5200dc6630c56)))))))) (q (q (q (q (q (q (q (w 0x85414240158116 0x180c00a40278b6a 0xe61f188fe802b 0xf63ec80070f99) (w 0x1f2c3f681c30ef9 0x4941e28c068097 0x3bc1d381650e02 0x17e036870b1a72)) (q (w 0x239a030c5290509 0x1ffa031c91d001e 0x23da033c7ef001e 0x2222036c8db001e) (w 0x98413540198032 0x238c007891680df 0xa61a5802880ff 0x29da011c02304d5))) (q (q (w 0x53c45b40858156 0x22dc00788c68113 0x1f6c00787cc8117 0x26e00588d8812b) (w 0x27606d824d11cd 0x1d2a053c3dd0aa5 0xa12054cbe70436 0x1f42055c38f0526)) (q (w 0x32f40f187c317d2 0x316205ac0150132 0x15e424d80b51062 0x540078099067e) (w 0x2fe1e789f0817b 0x58c2c080bd011d 0x59c03840bd802a 0x540b1849b022e)))) (q (q (q (w 0x23dc5f488ea80e3 0x1a642c080bd10fa 0xcfc2bc8071001e 0x9aa05ec0150132) (w 0x3261fb83dd04f6 0x12f405a81e30129 0x2d600a8099197a 0x23dc478872911d5)) (q (w 0x1a6405e80b510fa 0xcfc2bc80c900e2 0x3c24d81630132 0x52404840b5802a) (w 0x5408b800f016a 0x24409e8c588123 0x126c19f81630af2 0xe2048c0150132))) (q (q (w 0xc9400c8be90b02 0x26400380f105da 0x1fba05ac0150122 0x75c05d8579125e) (w 0x23a432f82711782 0x264003809d016a 0x1e3a05ac0150122 0x152c31e866b0db2)) (q (w 0xd8463e40bb802a 0x18343c780bd802a 0x2bcc2d280bb11d2 0x11bc305874d0e7a) (w 0x129c00388e30112 0x2f41b083908113 0x72c3f740bb802a 0x2a405d87cd082a))))) (q (q (q (q (w 0x158c4a084bb02d2 0x22406d80f70a3e 0x45c00380f1016a 0x54048807b0132) (w 0x8243998e2a8113 0x147a05ac01501ba 0x1d5c05a88f30a02 0x5408b820901ba)) (q (w 0x2d403d82a0816b 0x221c3818e2a8197 0x38aa065c0150196 0x18f42a5866b0db2) (w 0x13a065c0150196 0xa4c0d5801f1b5a 0x5408b850f06c2 0x16c41cd8032803f))) (q (q (w 0xd8414c801f0f8e 0x18341a580bd0a1e 0x75c3fd8e2b002a 0x7e47280cb1236) (w 0x246c110896111f9 0x1fec4a9813306e2 0x230c05d8887082a 0x25042b181690182)) (q (w 0x14040548be70e96 0x45c05a801f01b6 0x22400a88e500f6 0x7e00a80990122) (w 0x12fc2184033887e 0x23d400f87b511ce 0x3e4027c0150066 0x2312044c01f0f6a)))) (q (q (q (w 0x9443fe803d0052 0x1d1c3678bc703b6 0x12f447a860b0ea2 0x24c01c4029923a) (w 0x7c3da80890052 0x22602784bd0066 0x163446285810399 0xc0c00f87b5009e)) (q (w 0x250c05c40918112 0x76c21d8301007a 0x18746b881fb01de 0x14e401c8583118a) (w 0x1ff407c891d0052 0x1d4434d86b5039e 0x24448a82c10c16 0x23d418180890d8a))) (q (q (w 0x1ed402784bd0066 0x62014c015003e 0x12f401480198006 0x35a014c015009e) (w 0xce2fd839b03ea 0x15ba008c3730021 0x1b3c3918309170e 0x14201cc7650ebe)) (q (w 0x1e9c007866b0db2 0x326a01ec015000e 0x1c2c28080c300ee 0x1c3d3849b007a) (w 0xa4047803d802a 0x1dc004404f803e 0x2638585010216 0x5433586d90f9d)))))) (q (q (q (q (q (w 0x135400887d080a3 0x12fc01787d50f72 0x2f1c0f380510e16 0x182c3a886cf03b6) (w 0x54007849b094e 0xbe0ed80948023 0x440f388f7097e 0xa4047800f000e)) (q (w 0xcc2008c015009e 0x2dc0a5817d0256 0x7b2028c01505b6 0xeec0374077802a) (w 0x1c2c69d8d390216 0x5424d807710fa 0x7c008805100df 0x33432740118052))) (q (q (w 0x14600a85cb06c2 0x5410481db0026 0x46008804f0052 0x16ec1bc85210eb1) (w 0x1d9c3d5879308ea 0x9c2c1803515ea 0xe843d887a90af2 0x9417b8341076a)) (q (w 0x7c3db87a304ba 0x4e00a800f0052 0x15e401380350059 0xd041da83a10b96) (w 0x5417b8cad12d6 0x9400488b8804b 0x44014801303ce 0xc43b4009802a)))) (q (q (q (w 0x540148009004a 0x4e00a80028013 0x1edc2c08be90f55 0x540c5803d001e) (w 0x3e00f80110052 0x1cd43e7402583ce 0x5418181db0d8a 0x182c3a8869b00be)) (q (w 0x240078029003e 0x1ba004c0250022 0x7c00480150006 0x1cd425740098052) (w 0x7c3d383030d8a 0x440048029000e 0x540048019002a 0x7c02886c8800f))) (q (q (w 0x5410480071232 0x1b1439a86c88013 0x2400f89190026 0x30da003c015000e) (w 0xb54142826b09b6 0x374038833f02c6 0x5407887a68013 0x541048008801f)) (q (w 0x6c4004c015003a 0x1e2a007c007001e 0x4940f4816b00ba 0x14741b985ff04de) (w 0x37416a801501ba 0x541048007022e 0x4600780070362 0x1e404b805702e1))))) (q (q (q (q (w 0xda41e0828304d6 0x5b416a85e505ba 0x374180875705fa 0x824003861b022e) (w 0x36c0d88019802a 0x3c25e80070022 0xcfc62c811c801f 0x78c3eb80150936)) (q (w 0x17fc00a8163027a 0x17fc0034011800e 0x962ff88e4803f 0x2512008c0070022) (w 0xfdc13580df0192 0x540b185fd0936 0x1e2c05f87fa804f 0x68448981df0396))) (q (q (w 0x134439487d70616 0x4f447e84bf021a 0x9c2ff88f3020e 0x18f4181801d02c6) (w 0x9400a800700f6 0x46008800f000e 0x2bca012c0150369 0x11bc12a8b710c3e)) (q (w 0x275c47e85811226 0x230c36e873d0e3a 0x17fc3b287610ec6 0x1c03d837314ce) (w 0x36046ef84c8804f 0xa628185550a2e 0xfac18980b30f5d 0x72c3fd8d81082a)))) (q (q (q (w 0x28042dc80290fae 0x23f41e4821d000a 0x11fc4618373097a 0x160400a810d050a) (w 0x45c341807b003e 0xa600a8027030e 0x1eba016c5030ae1 0x1fec6c0855b1796)) (q (w 0x199c01687d70396 0x18f430d801f0052 0x1a0c0868285000e 0x540138187022e) (w 0x1c0d8800f0022 0x251408e829e801f 0x1d5c1a580d90736 0x38ac00a81170876))) (q (q (w 0x7c48d81d70ff6 0x2400c80dd01b6 0x2600a800f0412 0x1cc0c68c71007d) (w 0x3409c802504d6 0x541a58117018a 0xf342eb8bba801b 0x2ac4a2811d0172)) (q (w 0x30a2008c0150696 0x9ac32680eb05be 0x45c63085b3037e 0x542ea8a470166) (w 0xedc09e84cc8033 0x239424d801d02c6 0x75c06d401d802a 0xd4c3eb4025897a))))))) (q (q (q (q (q (q (w 0x6c5e586411226 0x5408681d30f16 0x246c4f4837108f6 0x45c00380250d06) (w 0xafc040401b802a 0x38aa012c47100d6 0x246c012878b001a 0x6c3fd88c30b0e)) (q (w 0x3603d84bd01b6 0x9603d856b01c5 0x151c2ea804501f9 0x7a43c58011080e) (w 0x78c3eb802511fa 0x186c06d800d0cda 0x12f448d8117000e 0x3600a801b0ff6))) (q (q (w 0x140c28f89410065 0x92008c015022e 0x1714527402580d2 0x26f400c89db04fe) (w 0x77c3c58bcb0166 0x105401288fd0abe 0x36043e380110fae 0x34086868300d2)) (q (w 0x246c00e801b0ff6 0x186c08b8009003e 0x2600a800f000e 0x26004801f0f65) (w 0x5c0ba80750109 0x5429c85cb0a06 0x56c02c8236801b 0x2c44a181c5060a)))) (q (q (q (w 0x140c00b81750712 0x3e00a85390b96 0x23cc008c1e70011 0x2e9c0044017803e) (w 0x7c4728017097e 0x2f2c0064019802a 0x23f4032891b0696 0x1c5c364878b0126)) (q (w 0x64461815d03ca 0x5c004801f05ce 0x640dd8586801b 0xb9c461800d0012) (w 0xd141c74017803e 0xee43c585671796 0x186c31e866703ca 0x1fec28185cb025e))) (q (q (w 0x6e00a8913039e 0x6c48d800f024d 0xc0c36281cf0ff6 0x6ec47e84bd02ba) (w 0x444798683002e 0x23f42af80070b96 0x3400480190376 0x5400f82e71186)) (q (w 0x1e00f8009174e 0x7c0038003110d 0x3740634003802a 0x44a003c0150006) (w 0x1ccc71580030c02 0x5400382090986 0x1c00186d4800f 0x235430284c2800f))))) (q (q (q (q (w 0xc00380c68013 0x360018ab8800f 0x3e46c8be91199 0xc261800d0da5) (w 0x50c3f64011802a 0x278c28b852109a2 0xdcc10e8573078a 0x5e30088d9119a)) (q (w 0x18040018581001d 0x1e2a00cc0030322 0x1bbc6ec803108a2 0x1b2c1d380370786) (w 0x15a42f6851116fe 0x17e44c28b151396 0x16a4087836105fe 0x38ac00a80031186))) (q (q (w 0xbd40b0401b843a 0x1e2c00d8213027a 0x246c2c088fd03d2 0x16347158015110e) (w 0x4600380110032 0x4400580210011 0x3a008c0150006 0xc00585810c02)) (q (w 0x1b4a007c0030322 0x3c00440198006 0x2600a8003000e 0x9ac0f483f50f15) (w 0x43c39984470426 0x3c0048e2b002a 0xc10c80070022 0x21a004c003018e)))) (q (q (q (w 0x540a1810f0ca2 0x2c2c18016801f 0xc00380e90006 0x102008c00305ae) (w 0x11bc2af87cb040e 0x16e455e81e316e2 0x190c45a88d3042e 0x1b3c36e86011396)) (q (w 0x1cf43a3894b0ea2 0xdcc001860b0e9a 0xc2a5800b0cd6 0x1c0048011001a) (w 0x150c1098022802f 0x18d42bb82ff0be6 0xd843288381130a 0x384c00dc015021e))) (q (q (w 0x75c57980670b4a 0x1edc48b808b08de 0x152c005866b002e 0xc305874d0e7a) (w 0x1c0048011001a 0xc0c8800305ae 0x1fec0078e2a801b 0x3447287b303ae)) (q (w 0x67c35a818e801f 0x2cdc142874300b6 0x16942d885af15e6 0x194400d86c700a6) (w 0x1e2c0f187d7021e 0x19ac48982c103d2 0x540a1854b0c7a 0x75c3fd86050986)))))) (q (q (q (q (q (w 0x11bc00188d50f66 0x2522008c0151226 0x50c14b81f50bf6 0x5408788e50a8a) (w 0x19b40f187d7078e 0x1f200bc7b30a96 0x1e2c01584d300a6 0xbfc0f480a10bf6)) (q (w 0xa14081821302aa 0x1944162829904d6 0x50c087836113de 0x1fec715801511ca) (w 0x4448d801703ae 0x1ecc472800f1186 0x1e0038009001a 0x644252851d01f5))) (q (q (w 0x1674001800b000e 0x1e0f380070006 0x7bc48c802111c9 0x2600a800311aa) (w 0xc04d8be9011d 0x3e2c088cc801b 0xc46988d5001a 0x4600a82fa801b)) (q (w 0x194200bc01506c1 0x54222401b802a 0x7e00a804c803b 0x130a011c01504c9) (w 0x540874025802a 0xa600a83f2804f 0x372015c0150d21 0x5409a402d802a)))) (q (q (q (w 0xce00a81568063 0x622010c0150041 0x23c3824015802a 0x125413c4035801a) (w 0x25dc12440378cca 0xdc3c582bf00d6 0x163405186011186 0x7bc04e821d06e6)) (q (w 0xd40128007001a 0x1baa01ac00d0e0a 0x1c0f7809d0042 0x8601a800d004a) (w 0xd4010807f1225 0x34302800d03de 0x842c083e68043 0x1840214021801a))) (q (q (w 0xfa40138a21176a 0x340108704804f 0xc00384c4801b 0x1462010c00711e6) (w 0x12a01ac3730252 0x1b2201bc8d703b6 0x5745f48919003a 0x1804001800e807b)) (q (w 0x3e01e8587007a 0xbe031801d005d 0x3c01780091235 0x23c2ff8009897a) (w 0xc369800d0042 0x34010808f0012 0x129407c824c8013 0xc55c80030016))))) (q (q (q (q (w 0x3e004800d0042 0x119400e81db09c1 0x2400780190006 0x11c004c021001a) (w 0x65400489130006 0x5643be40098006 0x1cf41848c2f024a 0x325c3b287610d9e)) (q (w 0x233404f8abd116a 0xdcc004802d0bc2 0xc3d280930006 0x4f40ac400d8c02) (w 0x1ce4617878b0056 0x16ec01688c3081a 0x1ecc04f88fd0012 0x3600683730126))) (q (q (w 0x180464b81190071 0xdcc25e85bb02be 0x840048003096e 0x294004400f801a) (w 0x9ca00ec00f06e6 0x1d41358049015a 0x27bc00d802918de 0x1b242998509002e)) (q (w 0x7943c580350ff6 0x743b2875f0d9e 0x57431e891906e6 0x64010800f001a) (w 0x12006c093001e 0x1804002c8cd157a 0x3400480030bc2 0x343948008801f)))) (q (q (q (w 0x8a007c00f11fa 0x14cc053814d0bd6 0x9a00cc55f0286 0x1e943be87cb0dea) (w 0x74c1a281cb0c02 0x182c3a886dd16e2 0x241b980210006 0x6e0078025001a)) (q (w 0x3c001801901c9 0x65c008401d8042 0x17ec0df8273019e 0x2bc65280ad02a6) (w 0x4629989ef002a 0xc00d801d01d1 0x9c3c54015804a 0x71c284801703a6))) (q (q (w 0x543d980190ff6 0x56010800f004a 0x73c0f28601006d 0x6600a80210006) (w 0x1b1400b8011024d 0x18f40e787fb02ba 0x24643648021001a 0x3c00a815d0032)) (q (w 0xc36985ff001b 0xcc0d6400d801a 0xb4018808d0962 0x3e400188b50942) (w 0x3430080031192 0x4600188d4801f 0x44001800d0105 0x160c002400f801e))))))))) (q (q (q (w 0x22d400780090bc2 0x42002c6010006 0x1600680050076 0x3e001800d05ad) (w 0xc00780f31571 0xc02a8005000e 0x26c46a4005801a 0x3e03688f2801b)) (q (w 0x4648c86050019 0x2e472800b11d1 0xc00286010019 0x5e3028024802b) (w 0x5a007c187001d 0x342f0856b0502 0x24003800f0006 0x5a00cc0051236))) (q (q (w 0x246c00c88fd033a 0x3c001800d002a 0x140058007000a 0x1400681ef0006) (w 0x4479400b8006 0x5415e400191ee 0x7c008400b8016 0x178400280011236)) (w 0x2c00180070012 0xc0ca4001802a 0x130002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h16 h28 h32 h44 h58 h64 h108 h114 h116 h123 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2601695 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3981,(R u1 Z6 1),(R u1 Z6 1)⟩,Z920,(R u37 Z1873 37),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z179,Z4059,Z179,Z179⟩,(R u85 Z1103 85),Z2046,Z3335⟩,⟨⟨Z486,Z4153,Z486,Z486⟩,(R Z1340 u122 122),Z2367,Z3680⟩,⟨Z656,Z1595,(R u116 (R u114 Z2674 114) 116),Z3909⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4000,(R u1 Z38 1),(R u1 Z38 1)⟩,Z956,(R u37 Z1911 37),Z3186⟩,⟨⟨Z290,Z4093,Z290,Z290⟩,(R u85 Z1158 85),(R u121 Z2102 121),Z3495⟩,⟨Z506,(R Z1393 u123 123),Z2392,Z3784⟩,⟨Z717,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101),Z3927⟩⟩,⟨⟨⟨Z88,Z4020,Z88,Z88⟩,Z989,(R u37 Z1960 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u16 Z371 16),Z4110,(R u16 Z371 16),(R u16 Z371 16)⟩,(R u32 Z1200 32),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3564⟩,⟨Z544,(R u85 Z1493 85),Z2425,Z3831⟩,⟨(R Z773 u80 80),(R u114 Z1758 114),Z2815,Z3944⟩⟩,⟨⟨⟨Z151,Z4040,Z151,Z151⟩,(R u21 (R Z1059 u5 5) 21),Z2011,Z3293⟩,⟨⟨(R u65 Z441 65),Z4128,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1274 121),(R u101 Z2316 101),Z3632⟩,⟨(R u16 Z570 16),Z1545,(R u116 (R u114 Z2579 114) 116),Z3884⟩,⟨(R u16 Z792 16),Z1810,Z2859,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3985,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u114 Z924 114),(R u101 Z1890 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z184,Z4063,Z184,Z184⟩,(R u85 Z1107 85),Z2051,Z3351⟩,⟨⟨Z492,(R Z4157 u124 124),Z492,Z492⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2371,Z3716⟩,⟨(R Z668 u69 69),Z1599,(R u116 Z2680 116),Z3914⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4007,(R u1 Z45 1),(R u1 Z45 1)⟩,Z968,(R u101 Z1933 101),Z3193⟩,⟨⟨(R Z296 u69 69),(R Z4097 u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1168 85),(R u58 Z2134 58),Z3506⟩,⟨Z518,Z1434,Z2409,Z3792⟩,⟨(R Z721 u80 80),Z1723,(R u114 Z2790 114),Z3931⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4024,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1014 u28 28) u52 52),Z1983,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z400 u80 80),Z4114,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1218,(R (R Z2196 u41 41) u59 59),Z3575⟩,⟨Z548,(R u32 Z1503 32),Z2429,Z3860⟩,⟨(R u16 Z778 16),Z1773,Z2837,Z3949⟩⟩,⟨⟨⟨Z159,Z4045,Z159,Z159⟩,(R u85 Z1064 85),Z2022,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u65 Z449 65),Z4132,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1305,Z2325,Z3652⟩,⟨Z605,(R Z1550 u96 96),(R (R u114 Z2592 114) u122 122),Z3896⟩,⟨(R u32 (R u16 Z797 16) 32),Z1814,(R (R Z2885 u52 52) u64 64),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u114 Z928 114),(R u101 Z1895 101),(R u121 Z3138 121)⟩,⟨⟨Z192,Z4081,Z192,Z192⟩,(R u85 Z1111 85),Z2055,Z3412⟩,⟨⟨Z498,Z4161,Z498,Z498⟩,Z1372,Z2375,Z3724⟩,⟨(R u16 Z674 16),(R u32 (R u16 Z1609 16) 32),(R u116 (R u114 Z2689 114) 116),Z3918⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4011 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,Z972,(R u101 Z1937 101),Z3204⟩,⟨⟨Z334,Z4101,Z334,Z334⟩,Z1180,Z2161,Z3512⟩,⟨Z528,(R u21 Z1449 21),Z2414,Z3821⟩,⟨Z761,(R u114 Z1750 114),(R u114 Z2797 114),Z3936⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4031 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u116 Z1022 116),(R u101 Z1988 101),Z3251⟩,⟨⟨(R Z404 u80 80),Z4119,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1229 u96 96),(R (R Z2221 u108 108) u123 123),Z3602⟩,⟨Z555,(R u32 Z1514 32),Z2475,Z3864⟩,⟨(R u16 Z784 16),Z1788,Z2841,Z3954⟩⟩,⟨⟨⟨Z163,Z4049,Z163,Z163⟩,(R u85 Z1069 85),Z2029,Z3318⟩,⟨⟨Z462,Z4137,Z462,Z462⟩,Z1325,Z2354,Z3658⟩,⟨(R Z615 u108 108),(R u32 Z1559 32),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3900⟩,⟨(R u21 (R u1 Z842 1) 21),Z1822,(R u121 Z2939 121),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3996,(R u65 Z32 65),(R u65 Z32 65)⟩,Z941,(R u37 Z1906 37),Z3155⟩,⟨⟨Z286,Z4085,Z286,Z286⟩,(R u21 Z1142 21),Z2060,Z3437⟩,⟨⟨Z502,(R Z4165 u124 124),Z502,Z502⟩,(R Z1389 u123 123),Z2383,Z3756⟩,⟨Z705,Z1659,(R u37 (R u21 Z2710 21) 37),Z3922⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4015,(R u65 Z69 65),(R u65 Z69 65)⟩,Z982,(R u101 Z1941 101),(R Z3209 u122 122)⟩,⟨⟨Z344,Z4105,Z344,Z344⟩,(R u32 Z1191 32),(R Z2168 u122 122),Z3522⟩,⟨Z539,(R u85 Z1482 85),Z2418,Z3826⟩,⟨Z766,(R u114 Z1754 114),Z2806,Z3940⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1036,(R u101 Z1998 101),(R Z3260 u123 123)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4123,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R Z1234 u96 96),(R (R Z2299 u41 41) u61 61),Z3615⟩,⟨Z560,Z1533,(R Z2485 u80 80),Z3880⟩,⟨(R u16 Z788 16),Z1800,Z2851,Z3959⟩⟩,⟨⟨⟨Z175,Z4054,Z175,Z175⟩,(R u21 Z1080 21),Z2042,Z3325⟩,⟨⟨Z473,Z4149,Z473,Z473⟩,(R Z1336 u122 122),Z2361,Z3665⟩,⟨Z645,Z1572,(R u116 Z2627 116),Z3905⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1843 u44 44) u52 52),(R u121 Z2943 121),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3982,(R u1 Z9 1),(R u1 Z9 1)⟩,Z921,(R u37 Z1879 37),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z180,Z4060,Z180,Z180⟩,(R u85 Z1104 85),Z2047,Z3337⟩,⟨⟨Z488,Z4154,Z488,Z488⟩,Z1341,Z2368,Z3689⟩,⟨Z657,Z1596,(R u116 (R u114 Z2676 114) 116),Z3911⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4003,(R u1 Z39 1),(R u1 Z39 1)⟩,Z959,(R u37 Z1913 37),Z3187⟩,⟨⟨Z291,Z4094,Z291,Z291⟩,(R u85 Z1159 85),(R u121 Z2106 121),Z3498⟩,⟨Z507,Z1422,Z2394,Z3787⟩,⟨(R Z718 u80 80),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101),Z3928⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4021,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1010 u28 28),(R u37 Z1970 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z380,(R Z4111 u124 124),Z380,Z380⟩,Z1201,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3570⟩,⟨Z545,Z1496,Z2426,Z3832⟩,⟨(R Z774 u80 80),Z1760,Z2829,Z3945⟩⟩,⟨⟨⟨Z156,Z4041,Z156,Z156⟩,(R u85 Z1060 85),Z2016,Z3298⟩,⟨⟨(R u65 Z443 65),Z4129,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1277 121),(R u101 Z2317 101),Z3639⟩,⟨(R u16 Z576 16),Z1546,(R u116 (R u114 Z2580 114) 116),Z3885⟩,⟨(R u32 (R u16 Z793 16) 32),Z1811,(R (R Z2880 u52 52) u64 64),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3986,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u114 Z925 114),(R u101 Z1891 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z185,Z4064,Z185,Z185⟩,(R u85 Z1108 85),Z2052,Z3352⟩,⟨⟨Z495,Z4158,Z495,Z495⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2372,Z3719⟩,⟨(R Z669 u69 69),(R Z1600 u96 96),(R u116 Z2683 116),(R Z3915 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4008,(R u65 Z62 65),(R u65 Z62 65)⟩,Z969,(R u101 Z1934 101),Z3198⟩,⟨⟨(R Z298 u69 69),(R Z4098 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1169 85),(R (R Z2139 u41 41) u44 44),Z3508⟩,⟨Z519,(R (R Z1442 u96 96) u124 124),Z2411,Z3811⟩,⟨(R Z723 u80 80),Z1727,Z2793,Z3933⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4025,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1985 101),Z3239⟩,⟨⟨(R Z401 u80 80),Z4115,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1220,(R (R Z2217 u108 108) u123 123),Z3577⟩,⟨Z550,(R u32 Z1511 32),Z2435,Z3861⟩,⟨(R u32 (R u16 Z780 16) 32),Z1774,Z2838,Z3950⟩⟩,⟨⟨⟨Z160,Z4046,Z160,Z160⟩,(R u85 Z1065 85),Z2023,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R u65 Z450 65),Z4134,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1309 u25 25) u28 28),Z2329,Z3653⟩,⟨(R Z612 u80 80),Z1553,Z2594,Z3897⟩,⟨(R u16 Z799 16),Z1815,(R u116 Z2902 116),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3993,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u114 Z929 114),(R u101 Z1896 101),(R u121 Z3143 121)⟩,⟨⟨Z193,Z4082,Z193,Z193⟩,(R u85 Z1112 85),Z2056,Z3420⟩,⟨⟨Z499,(R Z4162 u124 124),Z499,Z499⟩,Z1373,Z2377,Z3735⟩,⟨(R u16 Z683 16),(R u32 (R u16 Z1614 16) 32),(R u116 Z2692 116),Z3919⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4012 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,Z979,(R u101 Z1938 101),(R Z3205 u122 122)⟩,⟨⟨Z335,Z4102,Z335,Z335⟩,Z1182,(R (R Z2164 u108 108) u122 122),Z3514⟩,⟨Z531,(R u21 Z1455 21),Z2415,Z3823⟩,⟨Z762,Z1751,(R u114 Z2798 114),(R Z3937 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u116 Z1028 116),(R u101 Z1995 101),Z3257⟩,⟨⟨(R Z405 u80 80),Z4120,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1230 u96 96),(R Z2222 u123 123),Z3612⟩,⟨Z556,(R u32 Z1516 32),(R Z2482 u108 108),Z3866⟩,⟨(R u32 (R u16 Z785 16) 32),Z1796,Z2842,Z3956⟩⟩,⟨⟨⟨Z172,Z4051,Z172,Z172⟩,(R u85 Z1073 85),Z2030,Z3319⟩,⟨⟨Z466,(R Z4138 u124 124),Z466,Z466⟩,Z1326,Z2356,Z3660⟩,⟨(R (R Z616 u80 80) u108 108),(R u32 Z1560 32),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3901⟩,⟨(R u85 (R u65 Z862 65) 85),Z1825,(R u121 Z2940 121),Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3997,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z944,(R u37 Z1907 37),Z3158⟩,⟨⟨Z287,Z4086,Z287,Z287⟩,(R u21 Z1144 21),(R u121 Z2093 121),Z3439⟩,⟨⟨Z503,(R Z4166 u124 124),Z503,Z503⟩,(R Z1390 u123 123),Z2387,Z3758⟩,⟨Z706,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37),Z3923⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4016,(R u65 Z70 65),(R u65 Z70 65)⟩,Z984,Z1957,(R Z3210 u122 122)⟩,⟨⟨Z346,Z4107,Z346,Z346⟩,(R u32 Z1193 32),(R (R Z2169 u108 108) u122 122),Z3524⟩,⟨Z541,(R u85 Z1487 85),Z2420,Z3828⟩,⟨Z767,(R u114 Z1755 114),Z2811,Z3941⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4037,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),(R u101 Z1999 101),(R Z3262 u123 123)⟩,⟨⟨(R u65 Z434 65),Z4124,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1265 121),(R u101 Z2304 101),Z3616⟩,⟨Z562,Z1536,(R (R Z2486 u80 80) u108 108),Z3881⟩,⟨(R u32 (R u16 Z789 16) 32),Z1801,Z2852,Z3960⟩⟩,⟨⟨⟨Z176,Z4055,Z176,Z176⟩,(R u21 Z1081 21),Z2043,Z3327⟩,⟨⟨Z475,Z4150,Z475,Z475⟩,(R Z1337 u122 122),Z2362,Z3666⟩,⟨Z647,Z1579,(R u116 Z2630 116),Z3906⟩,⟨Z883,(R (R Z1844 u44 44) u52 52),(R u121 Z2944 121),(R Z3978 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3983,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u114 Z922 114),(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z181,Z4061,Z181,Z181⟩,(R u85 Z1105 85),Z2048,Z3339⟩,⟨⟨Z489,Z4155,Z489,Z489⟩,Z1358,Z2369,Z3690⟩,⟨Z660,Z1597,(R u116 (R u114 Z2677 114) 116),Z3912⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4004,(R u1 Z43 1),(R u1 Z43 1)⟩,Z962,(R u37 Z1914 37),Z3188⟩,⟨⟨Z293,Z4095,Z293,Z293⟩,(R u85 Z1166 85),Z2112,Z3500⟩,⟨Z512,Z1423,Z2399,Z3789⟩,⟨(R Z719 u80 80),(R u101 (R u65 Z1704 65) 101),Z2753,Z3929⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4022,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1971 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z392,Z4112,Z392,Z392⟩,(R u32 Z1202 32),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3572⟩,⟨Z546,Z1500,Z2427,Z3854⟩,⟨(R Z775 u80 80),Z1765,Z2830,Z3947⟩⟩,⟨⟨⟨Z157,Z4043,Z157,Z157⟩,(R u85 Z1061 85),Z2017,Z3304⟩,⟨⟨(R u65 Z446 65),(R Z4130 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1282,(R u101 Z2320 101),Z3641⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1547 u96 96),(R u116 (R u114 Z2583 114) 116),Z3886⟩,⟨(R u32 (R u16 Z794 16) 32),Z1812,(R (R Z2881 u52 52) u64 64),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,Z926,(R u101 Z1892 101),(R u121 Z3132 121)⟩,⟨⟨Z187,Z4079,Z187,Z187⟩,(R u85 Z1109 85),Z2053,Z3359⟩,⟨⟨Z496,Z4159,Z496,Z496⟩,(R (R Z1366 u28 28) u59 59),Z2373,Z3721⟩,⟨(R Z670 u69 69),(R Z1601 u96 96),(R u116 (R u114 Z2685 114) 116),Z3916⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4009,(R u65 Z63 65),(R u65 Z63 65)⟩,Z970,(R u101 Z1935 101),Z3199⟩,⟨⟨Z331,Z4099,Z331,Z331⟩,(R u85 Z1170 85),Z2150,Z3509⟩,⟨Z521,(R (R Z1445 u96 96) u124 124),Z2412,Z3816⟩,⟨Z724,(R Z1737 u50 50),Z2794,Z3934⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4027,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1020,(R u101 Z1986 101),Z3241⟩,⟨⟨Z402,Z4117,Z402,Z402⟩,Z1224,(R (R Z2219 u108 108) u123 123),Z3578⟩,⟨Z551,(R u32 Z1512 32),(R u16 Z2444 16),Z3862⟩,⟨(R u16 Z781 16),Z1782,Z2839,Z3951⟩⟩,⟨⟨⟨Z161,(R Z4047 u124 124),Z161,Z161⟩,(R u85 Z1066 85),Z2025,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨Z455,Z4135,Z455,Z455⟩,Z1319,Z2342,Z3654⟩,⟨(R (R Z613 u80 80) u108 108),(R u32 Z1554 32),Z2613,Z3898⟩,⟨Z830,Z1817,(R u116 Z2903 116),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3994,(R u65 Z27 65),(R u65 Z27 65)⟩,Z930,(R u101 Z1898 101),(R u121 Z3144 121)⟩,⟨⟨Z284,Z4083,Z284,Z284⟩,Z1128,Z2057,Z3424⟩,⟨⟨Z500,Z4163,Z500,Z500⟩,Z1375,Z2379,Z3737⟩,⟨(R u16 Z687 16),(R u32 (R u16 Z1620 16) 32),(R (R u116 Z2698 116) u124 124),Z3920⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4013,(R u65 Z67 65),(R u65 Z67 65)⟩,Z980,(R u101 Z1939 101),(R Z3206 u122 122)⟩,⟨⟨Z336,Z4103,Z336,Z336⟩,(R u32 Z1187 32),(R (R Z2166 u108 108) u122 122),Z3515⟩,⟨Z532,(R u85 Z1475 85),Z2416,Z3824⟩,⟨Z763,(R u114 Z1752 114),Z2799,Z3938⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4033,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u116 Z1033 116),(R u101 Z1996 101),(R Z3258 u123 123)⟩,⟨⟨Z406,(R Z4121 u124 124),Z406,Z406⟩,(R Z1232 u96 96),Z2276,Z3613⟩,⟨Z557,Z1525,(R (R Z2483 u80 80) u108 108),Z3868⟩,⟨(R u16 Z786 16),Z1797,Z2849,Z3957⟩⟩,⟨⟨⟨Z173,Z4052,Z173,Z173⟩,(R u85 (R Z1075 u69 69) 85),Z2031,Z3321⟩,⟨⟨Z471,Z4139,Z471,Z471⟩,Z1328,Z2358,Z3661⟩,⟨(R (R Z617 u80 80) u108 108),(R u32 Z1562 32),(R (R Z2619 u52 52) u59 59),Z3902⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1839 u44 44) u52 52),(R u121 Z2941 121),Z3975⟩⟩⟩,⟨⟨⟨⟨Z35,Z3998,Z35,Z35⟩,Z945,(R u37 Z1908 37),(R u58 Z3176 58)⟩,⟨⟨Z288,Z4090,Z288,Z288⟩,(R u85 Z1156 85),(R u121 Z2096 121),Z3446⟩,⟨⟨Z504,Z4167,Z504,Z504⟩,(R Z1391 u123 123),Z2388,Z3762⟩,⟨Z707,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101),Z3924⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4017,(R u65 Z71 65),(R u65 Z71 65)⟩,Z985,Z1958,Z3211⟩,⟨⟨(R Z352 u69 69),Z4108,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1197 32),Z2170,Z3525⟩,⟨Z542,(R u85 Z1488 85),Z2421,Z3829⟩,⟨(R Z771 u80 80),Z1756,Z2813,Z3942⟩⟩,⟨⟨⟨Z139,Z4038,Z139,Z139⟩,(R u21 Z1046 21),(R u101 Z2000 101),(R Z3263 u123 123)⟩,⟨⟨(R u65 Z437 65),Z4126,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1268 121),(R u101 Z2310 101),Z3619⟩,⟨Z565,Z1543,(R (R Z2487 u80 80) u108 108),Z3882⟩,⟨(R u16 Z790 16),Z1808,Z2855,Z3961⟩⟩,⟨⟨⟨Z177,Z4056,Z177,Z177⟩,(R u21 Z1083 21),Z2044,Z3328⟩,⟨⟨Z480,(R Z4151 u124 124),Z480,Z480⟩,(R Z1338 u122 122),Z2365,Z3668⟩,⟨Z648,Z1591,Z2639,Z3907⟩,⟨Z894,(R u116 Z1856 116),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3984,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z923,(R u101 Z1889 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z182,(R Z4062 u124 124),Z182,Z182⟩,(R u85 Z1106 85),Z2050,Z3341⟩,⟨⟨Z491,(R Z4156 u124 124),Z491,Z491⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2370,Z3708⟩,⟨(R Z666 u69 69),Z1598,(R u116 Z2679 116),Z3913⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,(R u1 Z44 1),(R u1 Z44 1)⟩,Z967,(R u101 Z1932 101),Z3192⟩,⟨⟨(R Z294 u69 69),Z4096,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1167 85),Z2117,Z3505⟩,⟨Z516,Z1428,Z2401,Z3791⟩,⟨(R Z720 u80 80),Z1712,(R Z2778 u50 50),Z3930⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4023,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1972 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z395,Z4113,Z395,Z395⟩,Z1214,(R (R Z2195 u44 44) u59 59),Z3574⟩,⟨Z547,(R u32 Z1501 32),Z2428,Z3858⟩,⟨Z776,Z1770,Z2832,Z3948⟩⟩,⟨⟨⟨Z158,Z4044,Z158,Z158⟩,(R u85 Z1062 85),Z2019,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u65 Z447 65),Z4131,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,(R u101 Z2322 101),Z3645⟩,⟨Z599,(R Z1548 u96 96),(R u114 Z2586 114),Z3895⟩,⟨(R u32 (R u16 Z796 16) 32),Z1813,(R (R Z2884 u52 52) u64 64),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3991,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u114 Z927 114),(R u101 Z1894 101),(R u121 Z3137 121)⟩,⟨⟨Z191,Z4080,Z191,Z191⟩,(R u85 Z1110 85),Z2054,Z3408⟩,⟨⟨Z497,Z4160,Z497,Z497⟩,Z1368,Z2374,Z3722⟩,⟨Z671,(R Z1603 u96 96),(R u116 (R u114 Z2686 114) 116),Z3917⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4010,(R u65 Z64 65),(R u65 Z64 65)⟩,Z971,(R u101 Z1936 101),Z3200⟩,⟨⟨Z333,Z4100,Z333,Z333⟩,(R u85 Z1171 85),Z2152,Z3510⟩,⟨Z522,(R (R Z1446 u96 96) u124 124),Z2413,Z3820⟩,⟨(R u16 Z731 16),Z1749,(R u114 Z2796 114),Z3935⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4029,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1021,(R u101 Z1987 101),Z3247⟩,⟨⟨(R Z403 u80 80),Z4118,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1227,(R (R Z2220 u108 108) u123 123),Z3579⟩,⟨Z554,(R u32 Z1513 32),(R (R Z2456 u44 44) u64 64),Z3863⟩,⟨(R u32 (R u16 Z783 16) 32),Z1785,Z2840,Z3952⟩⟩,⟨⟨⟨Z162,Z4048,Z162,Z162⟩,(R u85 Z1068 85),Z2028,Z3317⟩,⟨⟨Z459,Z4136,Z459,Z459⟩,Z1320,Z2353,Z3656⟩,⟨(R (R Z614 u80 80) u108 108),(R u32 Z1557 32),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3899⟩,⟨(R u21 (R u1 Z836 1) 21),Z1818,Z2909,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3995,(R u65 Z31 65),(R u65 Z31 65)⟩,Z936,(R u101 (R Z1904 u69 69) 101),(R u121 Z3150 121)⟩,⟨⟨Z285,Z4084,Z285,Z285⟩,Z1129,Z2058,Z3436⟩,⟨⟨Z501,Z4164,Z501,Z501⟩,Z1384,Z2382,Z3746⟩,⟨Z702,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2700,Z3921⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4014,(R u65 Z68 65),(R u65 Z68 65)⟩,Z981,(R u101 Z1940 101),(R Z3207 u122 122)⟩,⟨⟨Z343,Z4104,Z343,Z343⟩,Z1189,(R (R Z2167 u108 108) u122 122),Z3521⟩,⟨Z533,(R u85 Z1481 85),Z2417,Z3825⟩,⟨Z764,Z1753,Z2803,Z3939⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u116 Z1034 116),(R u101 Z1997 101),(R Z3259 u123 123)⟩,⟨⟨(R u1 Z408 1),Z4122,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1233 u96 96),(R u37 Z2278 37),Z3614⟩,⟨Z558,Z1532,(R (R Z2484 u80 80) u108 108),Z3875⟩,⟨(R u32 (R u16 Z787 16) 32),Z1798,Z2850,(R Z3958 u124 124)⟩⟩,⟨⟨⟨Z174,Z4053,Z174,Z174⟩,Z1076,Z2033,Z3322⟩,⟨⟨Z472,Z4140,Z472,Z472⟩,Z1331,Z2359,Z3663⟩,⟨(R Z642 u5 5),(R u32 Z1563 32),(R u116 Z2626 116),Z3904⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1842 u44 44) u52 52),(R u121 Z2942 121),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3999,(R u1 Z37 1),(R u1 Z37 1)⟩,Z946,(R u37 Z1910 37),Z3178⟩,⟨⟨Z289,Z4092,Z289,Z289⟩,(R u85 Z1157 85),(R u121 Z2100 121),Z3471⟩,⟨Z505,(R Z1392 u123 123),Z2389,Z3763⟩,⟨Z715,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z3926⟩⟩,⟨⟨⟨Z87,Z4018,Z87,Z87⟩,Z988,(R u37 Z1959 37),Z3231⟩,⟨⟨Z353,Z4109,Z353,Z353⟩,(R u32 Z1199 32),Z2188,Z3530⟩,⟨Z543,(R u85 Z1490 85),Z2424,Z3830⟩,⟨(R Z772 u80 80),(R u114 Z1757 114),Z2814,Z3943⟩⟩,⟨⟨⟨Z141,Z4039,Z141,Z141⟩,(R u21 Z1049 21),Z2009,Z3292⟩,⟨⟨(R u65 Z440 65),Z4127,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1271 121),(R u101 Z2311 101),Z3620⟩,⟨(R u16 Z566 16),Z1544,(R u121 (R u114 Z2516 114) 121),Z3883⟩,⟨(R u32 (R u16 Z791 16) 32),Z1809,Z2856,Z3962⟩⟩,⟨⟨⟨Z178,Z4058,Z178,Z178⟩,Z1102,Z2045,Z3333⟩,⟨⟨Z484,Z4152,Z484,Z484⟩,(R Z1339 u122 122),Z2366,Z3670⟩,⟨Z650,Z1592,(R Z2646 u123 123),Z3908⟩,⟨(R Z908 u50 50),(R Z1866 u108 108),(R u58 (R u57 Z2947 57) 58),Z3980⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

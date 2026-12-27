import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2730443 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 138552693194836) (lf 1106053) (lf 1106053)) (lf 12685025453) (lf 6510223377) (lf 2023651)) (node (lf 14161191059) (lf 3959857203) (lf 191321466445908) (lf 563013732344234044)) (node (lf 7969822190145161560200) (lf 4228341811) (lf 1876069) (lf 3211559)) (node (lf 99517413531813) (lf 35738289143856) (lf 132507057627309) (lf 1245208))) (node (node (node (lf 13355786375) (lf 139653278580836) (lf 13355786375) (lf 13355786375)) (lf 7449600047) (lf 14430134419) (lf 8389566549)) (node (lf 10268876933) (lf 522450545680875540) (lf 16980353237) (lf 572024230805094494)) (node (lf 990895282450497676) (lf 68723839311917) (lf 531485236149411878) (lf 3277107)) (node (lf 1324114368627277863) (lf 9445602263833815416992) (lf 1648386740300070958) (lf 125355600674856))) (node (node (lf 84122371432581) (lf 62126769446959) (lf 9003002018649834291348) (lf 8523800679)) (node (lf 100615582834835) (lf 531458844581576726) (lf 140202699612375) (lf 141304359002337)) (node (lf 999903581216882830) (lf 139100905971885) (lf 7584161895) (lf 3178861)) (node (lf 26940786663461) (lf 852048) (lf 62129856716849) (lf 105565330604086))) (node (node (lf 96216999387271) (lf 106114751766697) (lf 123709622509721) (lf 1702429936701104186)) (node (lf 18143619768341) (lf 101717107974313) (lf 53332488618016) (lf 3293449)) (node (lf 15101075617) (lf 12953575607) (lf 132506789388457) (lf 98965710602256)) (node (lf 8560118005452542083208) (lf 15906611405) (lf 9445818464107210014896) (lf 131954281152576)))) (node (node (node (node (lf 10000343173) (lf 126458199326806) (lf 10000343173) (lf 10000343173)) (lf 11611185293) (lf 132506252353743) (lf 2056403)) (node (lf 14161240211) (lf 12550840499) (lf 15101305051) (lf 141304224522429)) (node (lf 14698373275) (lf 16845873339) (lf 63778922995748) (lf 3326247)) (node (lf 125906229469349) (lf 106115691421857) (lf 139104127393965) (lf 125354526933016))) (node (node (node (lf 13355901063) (lf 138554572243056) (lf 13355901063) (lf 13355901063)) (lf 16040468655) (lf 63777849122836) (lf 7852433461)) (node (lf 117108257235077) (lf 6936804533563976614036) (lf 192420978090070) (lf 572022031244836926)) (node (lf 14966595735) (lf 12953559227) (lf 131407143297191) (lf 3260753)) (node (lf 127005338443943) (lf 125908377182341) (lf 140203907735759) (lf 139649252048936))) (node (node (lf 756683911430455428) (lf 62126769446957) (lf 64877494984726) (lf 7986798647)) (node (lf 14429659287) (lf 105015777091751) (lf 14967038159) (lf 141304358772929)) (node (lf 53330676293657) (lf 1564735) (lf 7584161893) (lf 3342701)) (node (lf 468400752277372964) (lf 6979977224) (lf 508966138500743216) (lf 123157516910646))) (node (node (lf 13892706439) (lf 132504104607917) (lf 123159866687640) (lf 17114816731)) (node (lf 17593863946260) (lf 101717107875993) (lf 141302345490641) (lf 3326229)) (node (lf 15100813457) (lf 17114341567) (lf 1941613) (lf 116557896908816)) (node (lf 483373) (lf 14027448519) (lf 9445818463007429755056) (lf 1753174)))) (node (node (node (node (lf 13221601413) (lf 125359358771296) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 123709085556881) (lf 1728691)) (node (lf 151736094490645) (lf 1482805) (lf 123709890928845) (lf 9445872513900345000124)) (node (lf 12684845197) (lf 16845856923) (lf 9003074085041039229092) (lf 3260715)) (node (lf 125906229436549) (lf 141300197728441) (lf 1135037413527748780) (lf 139648178307096))) (node (node (lf 22541666230281) (lf 12819226767) (lf 117112149942421) (lf 16443547861)) (node (lf 14295670933) (lf 9002857884217955877012) (lf 140202833862875) (lf 140204578824383)) (node (lf 12819062927) (lf 16980091067) (lf 9076843046387410583718) (lf 3277149)) (node (lf 100617059360903) (lf 127008023109831) (lf 140203773452463) (lf 116560312827956))) (node (node (lf 95117487743109) (lf 62126769446929) (lf 9076798002144061571270) (lf 17114783927)) (node (lf 12282159251) (lf 135802505322663) (lf 1843297) (lf 141303419248833)) (node (lf 1319057) (lf 69823350956087) (lf 7047258153) (lf 3342703)) (node (lf 128104447402121) (lf 14631420108) (lf 141303419363537) (lf 138550679928886))) (node (node (lf 114910844559503) (lf 132503030800529) (lf 14832853147) (lf 2072701)) (node (lf 119309428007061) (lf 106115288604825) (lf 9445746397716005191888) (lf 3277079)) (node (lf 123708011454617) (lf 12819292335) (lf 1639371844329701420) (lf 126453501706256)) (node (lf 12483674284) (lf 14966972615) (lf 1007667) (lf 1966192)))) (node (node (node (node (lf 7231862348606289805445) (lf 139653010145376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228259887) (lf 14430150867) (lf 958565)) (node (lf 117108257235091) (lf 270245118056103956) (lf 15101305037) (lf 2089087)) (node (lf 846764701211852940) (lf 68723839311931) (lf 9003074085041038983332) (lf 3211569)) (node (lf 1368103) (lf 9445602264933595545776) (lf 69826572574767) (lf 1376296))) (node (node (lf 1188972293469110281) (lf 1450033) (lf 8117540287063797563540) (lf 1040503)) (node (lf 47832447000599) (lf 30239992635415) (lf 15101321431) (lf 9445881521099197104318)) (node (lf 999887088542466190) (lf 12953559213) (lf 62129454243941) (lf 3211615)) (node (lf 819750800968704134) (lf 117661570228358) (lf 1080995317645164718) (lf 126455917625396))) (node (node (lf 13758472325) (lf 132503030849705) (lf 9076798002144061472918) (lf 2056315)) (node (lf 14429642887) (lf 9076626847213796245654) (lf 53332555735073) (lf 1157563658807279808)) (node (lf 12953329817) (lf 106115691405495) (lf 860201) (lf 3219847)) (node (lf 128105521160329) (lf 14027432077) (lf 132507057660081) (lf 117660629778496))) (node (node (lf 7674638256168252850312) (lf 8855301943827497287824) (lf 16846119067) (lf 68726792364093)) (node (lf 7969714099905612644488) (lf 864792845495894168) (lf 9445746397715736690848) (lf 3227941)) (node (lf 55528894308389) (lf 9371810785588751548590) (lf 132507057823949) (lf 92369177608216)) (node (lf 7315267629) (lf 16040714383) (lf 2007267) (lf 123159530176596))))) (node (node (node (node (node (lf 1204357) (lf 139652204838996) (lf 1204357) (lf 1204357)) (lf 11879686285) (lf 7583965201) (lf 2023635)) (node (lf 10403111059) (lf 3959873587) (lf 191323345518685) (lf 141304224768189)) (node (lf 1269907) (lf 8254906427) (lf 63778923020389) (lf 3227943)) (node (lf 95119098552453) (lf 35738289143840) (lf 139104127590605) (lf 116558433779736))) (node (node (node (lf 11208351879) (lf 131956831289446) (lf 11208351879) (lf 11208351879)) (lf 11879702695) (lf 981902380739747986) (lf 8389566517)) (node (lf 12147957909) (lf 101716973740197) (lf 16980353229) (lf 572024230805094462)) (node (lf 990895282853150860) (lf 68723570810925) (lf 64878166204454) (lf 3178813)) (node (lf 1324114369164197927) (lf 125908377247941) (lf 140203907735783) (lf 126455112319016))) (node (node (lf 92918464454789) (lf 35737416605737) (lf 1761367) (lf 8523800663)) (node (lf 118207768879251) (lf 531454995955236886) (lf 14967070935) (lf 141304359002305)) (node (lf 1318945) (lf 16980091061) (lf 860263) (lf 3195245)) (node (lf 22542605918217) (lf 655368) (lf 62129722499121) (lf 1490998))) (node (node (lf 113809185431687) (lf 97318390276241) (lf 123709622493337) (lf 17114833147)) (node (lf 13745439023113) (lf 101717107974297) (lf 141302345490653) (lf 3178773)) (node (lf 10805780625) (lf 140200686117047) (lf 128108541542568) (lf 100065222246416)) (node (lf 8560118009301034123400) (lf 14832738445) (lf 8892402629997261095088) (lf 138551351017536)))) (node (node (node (node (lf 11074084997) (lf 131955757547606) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 123709085573265) (lf 2056371)) (node (lf 7748434236364146507923) (lf 12148170899) (lf 139103053766869) (lf 139104127525053)) (node (lf 12684894363) (lf 12819325083) (lf 130307766132933) (lf 3162411)) (node (lf 125905424130181) (lf 106115691323553) (lf 1135039063399366828) (lf 126454038577176))) (node (node (node (lf 13356032135) (lf 139654083887216) (lf 13356032135) (lf 13356032135)) (lf 12819226791) (lf 7785324564) (lf 16980549861)) (node (lf 117110136316053) (lf 9002857885867424759972) (lf 192422991364191) (lf 141304358985967)) (node (lf 10403111055) (lf 139101174472891) (lf 9076870068535266394310) (lf 3293521)) (node (lf 100616656707719) (lf 116561924366468) (lf 140203907735727) (lf 100067638165556))) (node (node (lf 756688309946753158) (lf 35737416572945) (lf 7919558678) (lf 7986667575)) (node (lf 100615582834823) (lf 101717107859607) (lf 17114587351) (lf 141304224686305)) (node (lf 53330676293649) (lf 35738356244535) (lf 62129454227497) (lf 3211631)) (node (lf 468396903785332744) (lf 1695949) (lf 141303419363565) (lf 125356540198966))) (node (node (lf 13892968591) (lf 132503030833297) (lf 123159866671256) (lf 17114816699)) (node (lf 13745371906056) (lf 106115288703145) (lf 141302345490593) (lf 3162391)) (node (lf 15101075617) (lf 12819325111) (lf 68727060930661) (lf 117657408552976)) (node (lf 163831125229612) (lf 14966989007) (lf 958515) (lf 1835104)))) (node (node (node (node (lf 11074183301) (lf 126458870415456) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488437388) (lf 132505178579089) (lf 9224480056518695862450)) (node (lf 151738241974293) (lf 33538661834789) (lf 139103322218709) (lf 9445872513899808129212)) (node (lf 14832328845) (lf 9224227824150620029082) (lf 8707908163813707907236) (lf 3309867)) (node (lf 810742502202318980) (lf 141300197695665) (lf 1957999) (lf 98967321215016))) (node (node (lf 1677860873) (lf 16040583343) (lf 121510599237829) (lf 16443547829)) (node (lf 117110136283269) (lf 9002857885867424645268) (lf 15101321435) (lf 9445881521099734106334)) (node (lf 14966841499) (lf 106115557138605) (lf 9076870068535266164902) (lf 3293533)) (node (lf 127005875364007) (lf 118211393151111) (lf 131407143362735) (lf 117659824472116))) (node (node (lf 11611021453) (lf 91882494582086001678942224) (lf 8191327264458147414166) (lf 16577781975)) (node (lf 14429642899) (lf 7010591510958326464662) (lf 53332690051153) (lf 1157564759124345024)) (node (lf 1581217) (lf 69823350956079) (lf 925801) (lf 3252619)) (node (lf 101716168319113) (lf 14027432133) (lf 141303419363505) (lf 139650191573046))) (node (node (lf 6493974569610265067656) (lf 7084346957107568115856) (lf 14967070931) (lf 68727732019293)) (node (lf 119309428072601) (lf 864792845495992488) (lf 8302034753247350751392) (lf 3293463)) (node (lf 123708011454609) (lf 140200551833775) (lf 1639378441600868396) (lf 131951059927056)) (node (lf 1417261) (lf 16040714439) (lf 67078129090610) (lf 2064508)))) (node (node (node (node (lf 9597689991) (lf 126459138850916) (lf 9597689991) (lf 9597689991)) (lf 7449485359) (lf 14698586323) (lf 958549)) (node (lf 12147925139) (lf 522450545680990244) (lf 16980386013) (lf 69827243663455)) (node (lf 990879889287708812) (lf 68723570860085) (lf 1892455) (lf 3326257)) (node (lf 56628540153895) (lf 9445602264933595545760) (lf 69826438291503) (lf 116559507521576))) (node (node (lf 84122371432583) (lf 35737416622121) (lf 9003002018649834406036) (lf 974951)) (node (lf 152835740336151) (lf 34638307581975) (lf 140202833862863) (lf 9445881518900173848766)) (node (lf 999903581619568790) (lf 139101174472877) (lf 7047274597) (lf 3244383)) (node (lf 1035923583082487942) (lf 126457663250566) (lf 1144046262788145326) (lf 131953475846196))) (node (node (lf 13758734477) (lf 106114751783057) (lf 9076798001593970114710) (lf 8523849851)) (node (lf 14429905047) (lf 9076653869361651826838) (lf 53332622934096) (lf 3318163)) (node (lf 15100813465) (lf 12953575611) (lf 132506789404901) (lf 3277179)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 141303419314385) (lf 123158187999296))) (node (node (lf 7674638256168252833928) (lf 8855301943827363070096) (lf 9224371956933029675162) (lf 563017031416119388)) (node (lf 7969822190145161576596) (lf 864792845361676440) (lf 9445746396616225063072) (lf 3309861)) (node (lf 55528894341157) (lf 1581121) (lf 132507057823917) (lf 98966247473176)) (node (lf 7315234853) (lf 8781650092566125265038) (lf 2007251) (lf 125358553464916))))) (node (node (node (node (node (lf 1204359) (lf 123159664394326) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 62128917192721) (lf 2023603)) (node (lf 14161207443) (lf 1378133375436881971) (lf 123709890978005) (lf 139105067180221)) (node (lf 1532059) (lf 12819341499) (lf 522476937383026724) (lf 3260711)) (node (lf 125905692598437) (lf 35738289045536) (lf 139104127590573) (lf 117657945423896))) (node (node (node (lf 13355835527) (lf 138553901154406) (lf 13355835527) (lf 13355835527)) (lf 12819243183) (lf 1744981) (lf 7852564565)) (node (lf 14295441557) (lf 103916265447589) (lf 1826911) (lf 572024230804963390)) (node (lf 10805797015) (lf 11658900734477227950124) (lf 64878568857638) (lf 3211583)) (node (lf 100617059377319) (lf 117111747289221) (lf 132507192058063) (lf 131952670539816))) (node (node (lf 92919001325701) (lf 62125695672361) (lf 7919616087) (lf 8523800631)) (node (lf 10268893319) (lf 531458844581478422) (lf 17114587355) (lf 141304358904033)) (node (lf 35736342700049) (lf 16980091053) (lf 7047274537) (lf 3244397)) (node (lf 26940786663433) (lf 851976) (lf 508967238281003088) (lf 116560447045686))) (node (node (lf 11745239183) (lf 132503030833321) (lf 123159866687700) (lf 16980599003)) (node (lf 18143619768329) (lf 106115288719529) (lf 141302345490649) (lf 3195157)) (node (lf 12953329817) (lf 12953575599) (lf 131957033582760) (lf 105562780467216)) (node (lf 8560118009301034107016) (lf 15906480269) (lf 9445818464107209818288) (lf 139650862661696)))) (node (node (node (node (lf 13221568645) (lf 138552827412566) (lf 13221568645) (lf 13221568645)) (lf 12684992653) (lf 132505178595473) (lf 1859795)) (node (lf 1220629) (lf 12550856883) (lf 14832853205) (lf 9445872513900345131228)) (node (lf 10403094669) (lf 16845889723) (lf 130307497435301) (lf 3195179)) (node (lf 99517413499013) (lf 141300197744817) (lf 1080994217999302828) (lf 131951596797976))) (node (node (node (lf 7305658333200028598407) (lf 139654889193596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745419407) (lf 63777849122836) (lf 16980549845)) (node (lf 12147925125) (lf 9002857885867424759956) (lf 192422991355990) (lf 141304358887647)) (node (lf 12819062935) (lf 12685107381) (lf 9076870068535266394278) (lf 3178845)) (node (lf 127005875314855) (lf 125358017388676) (lf 132507191861423) (lf 105565196386356))) (node (node (lf 756688309946753156) (lf 62126769446953) (lf 122610110881991) (lf 17114783975)) (node (lf 118207768879239) (lf 135802102669479) (lf 17114587343) (lf 141304224686273)) (node (lf 1297089471455625232) (lf 69823350956091) (lf 860261) (lf 3260783)) (node (lf 468400752277372936) (lf 1794253) (lf 132507192107217) (lf 126456051843126))) (node (node (lf 927837190414786694) (lf 106114751733905) (lf 14967087323) (lf 16846119099)) (node (lf 17593863946248) (lf 106115288703129) (lf 123709890961617) (lf 3211543)) (node (lf 106113677861009) (lf 140200551866551) (lf 68727060930605) (lf 123154966773776)) (node (lf 1433773) (lf 16040730831) (lf 1007735) (lf 1867876)))) (node (node (node (node (lf 13221666949) (lf 131956428636256) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 132506252353681) (lf 2007157)) (node (lf 10268876947) (lf 29140480991253) (lf 15101305045) (lf 9335178535360133824700)) (node (lf 14832607387) (lf 1548349) (lf 9003056068993060733092) (lf 3326251)) (node (lf 1026915284316102788) (lf 141300197695649) (lf 69826572574823) (lf 100066832859176))) (node (node (lf 2751602697) (lf 16040452239) (lf 121510330671253) (lf 16443416757)) (node (lf 7822230218758660702340) (lf 1499191) (lf 123710025162959) (lf 9445881521099734106302)) (node (lf 14966841487) (lf 12953559221) (lf 9076870067985174806694) (lf 3342685)) (node (lf 127005338427527) (lf 127007486173319) (lf 140203773255855) (lf 123157382692916))) (node (node (lf 13758505101) (lf 106114751783081) (lf 9076798002144061571222) (lf 16577781943)) (node (lf 118209782145171) (lf 9076653869361651925158) (lf 53332690051105) (lf 1157564759124213952)) (node (lf 1843361) (lf 11732417495893935570990) (lf 7584161833) (lf 3162491)) (node (lf 128105521160357) (lf 14832771277) (lf 132507057856721) (lf 1572928))) (node (node (lf 7674566190327676371080) (lf 8855301943827497320616) (lf 14967070875) (lf 68727732019261)) (node (lf 119309428007049) (lf 864792845495992472) (lf 9445746397716005191840) (lf 3326241)) (node (lf 1351717) (lf 17114325175) (lf 1639378441399468076) (lf 138548129792016)) (node (lf 3288703013) (lf 13893165199) (lf 2023669) (lf 2080894)))) (node (node (node (node (lf 10134560903) (lf 131956697071716) (lf 10134560903) (lf 10134560903)) (lf 4228243495) (lf 14295916691) (lf 958517)) (node (lf 14295408787) (lf 522450545680990228) (lf 139103053717709) (lf 69827243663423)) (node (lf 990895282853200020) (lf 35738221977645) (lf 61029942616103) (lf 3195187)) (node (lf 56628540203047) (lf 9445602264933595480224) (lf 1648379043718676526) (lf 117659019165736))) (node (node (lf 92918464454791) (lf 62125695688745) (lf 9002984002601856041108) (lf 974935)) (node (lf 152837887819799) (lf 279253416822489110) (lf 15101321423) (lf 9408965512754617893054)) (node (lf 999903581619568782) (lf 16980123837) (lf 7047274597) (lf 3277151)) (node (lf 1035927981531652230) (lf 126458200121478) (lf 1974385) (lf 138550545711156))) (node (node (lf 918828891648401540) (lf 132504104607919) (lf 123709622509781) (lf 8389615675)) (node (lf 118209782145159) (lf 9076653868811560468630) (lf 53332622934048) (lf 3350935)) (node (lf 12953329809) (lf 140200686117051) (lf 128108608659625) (lf 83572547584016)) (node (lf 8560118009301034123428) (lf 15906480325) (lf 141303419314353) (lf 125357211287616))) (node (node (lf 10134659219) (lf 1466419) (lf 1810525) (lf 563017031416119356)) (node (lf 7969822186296669536392) (lf 4094124083) (lf 15504023779) (lf 3326245)) (node (lf 1315079681447624741) (lf 35738356260897) (lf 139104396091597) (lf 100065759117336)) (node (lf 7315365933) (lf 1712209) (lf 2007219) (lf 126458065109076))))) (node (node (node (node (node (lf 9798992004) (lf 125358687682646) (lf 9798992004) (lf 9798992004)) (lf 12684992677) (lf 1513271053890756624) (lf 2056419)) (node (lf 12013756563) (lf 12282405043) (lf 139103322218715) (lf 141304224653501)) (node (lf 1794203) (lf 12685107355) (lf 63778654560292) (lf 3309863)) (node (lf 99517145063557) (lf 35738154827808) (lf 130307497500845) (lf 123155503644696))) (node (node (node (lf 11208417415) (lf 139653412798566) (lf 11208417415) (lf 11208417415)) (lf 11879702671) (lf 7785381973) (lf 7852564533)) (node (lf 99516071190661) (lf 101716973625493) (lf 69825498701911) (lf 572024230268092478)) (node (lf 12819112091) (lf 106115557187765) (lf 131407277777095) (lf 3350935)) (node (lf 96218610196615) (lf 125907840311429) (lf 132507192058031) (lf 138549740404776))) (node (node (lf 92919001391241) (lf 35737416605713) (lf 6308945942) (lf 7986798679)) (node (lf 12282175639) (lf 101717107957927) (lf 140202699579599) (lf 141304358904001)) (node (lf 53328528744465) (lf 9298023808194401697964) (lf 7047274537) (lf 3260781)) (node (lf 26940786647049) (lf 6979977224) (lf 508967238281003056) (lf 117659958689846))) (node (node (lf 13892722831) (lf 106114751766673) (lf 119311374647448) (lf 16980598971)) (node (lf 18143619751945) (lf 106115288719513) (lf 123710025179297) (lf 3277077)) (node (lf 15100813465) (lf 140200686117039) (lf 131957033566376) (lf 1179664)) (node (lf 385069) (lf 8707854109071898083468) (lf 9445818464106941382832) (lf 1736788)))) (node (node (node (node (lf 11074117765) (lf 139652339056726) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 132506252353741) (lf 1859763)) (node (lf 46732801155093) (lf 12282388627) (lf 16980353243) (lf 9445872513900345131196)) (node (lf 12684845205) (lf 12550824091) (lf 9003074085041039229124) (lf 3244331)) (node (lf 125906229502117) (lf 106115557171361) (lf 1135039063399170220) (lf 138548666662936))) (node (node (lf 1122313) (lf 16040452263) (lf 121510599237843) (lf 16980549813)) (node (lf 14295408773) (lf 9002839869819446395028) (lf 123710025195735) (lf 141304358887615)) (node (lf 14966546583) (lf 139100906021045) (lf 8781695141208057757862) (lf 3195229)) (node (lf 127004935774343) (lf 125358554259588) (lf 140203773452495) (lf 1474612))) (node (node (lf 9731940485) (lf 62125695639569) (lf 119311441649815) (lf 17114783959)) (node (lf 118209782161559) (lf 105015642742935) (lf 9371954918371161194702) (lf 141304224555201)) (node (lf 1319065) (lf 35738356211759) (lf 7047258153) (lf 3285391)) (node (lf 468400752277356552) (lf 1794255) (lf 141303419363561) (lf 131953610063926))) (node (node (lf 44533509398537) (lf 132504104607913) (lf 14832853203) (lf 1144052860663316666)) (node (lf 17593863929864) (lf 101716973658265) (lf 141302345441489) (lf 3227927)) (node (lf 123705863905425) (lf 17114325179) (lf 68726792429613) (lf 125353990062096)) (node (lf 1532077) (lf 14027448463) (lf 974899) (lf 1884262)))) (node (node (node (node (lf 13221798021) (lf 138553498501216) (lf 13221798021) (lf 13221798021)) (lf 3288719399) (lf 1080978823360118928) (lf 1024117)) (node (lf 99516071190675) (lf 33538661720085) (lf 139103322218701) (lf 9445872510601273245884)) (node (lf 12684894357) (lf 35738222026805) (lf 9003074083391570215076) (lf 3178801)) (node (lf 1026919682631049348) (lf 7121298999747529801888) (lf 62129856897071) (lf 105564391079976))) (node (node (lf 2751668233) (lf 8781505959783715618958) (lf 9003002018649834406084) (lf 2023543)) (node (lf 1237015) (lf 34638307680279) (lf 140202833862871) (lf 9445881521099733975230)) (node (lf 855771900466610318) (lf 139101174472885) (lf 1908841) (lf 3162463)) (node (lf 127005875298439) (lf 127008023044231) (lf 1144046262788341934) (lf 125356405981236))) (node (node (lf 11610988677) (lf 97318524493969) (lf 9076770979996205891734) (lf 16577650871)) (node (lf 12282159239) (lf 9076653869361651925142) (lf 53332689952801) (lf 1157564758318907584)) (node (lf 10805780625) (lf 11732696719070832541742) (lf 7584161833) (lf 3187075)) (node (lf 128105521225897) (lf 15906513101) (lf 141303419347153) (lf 116561118134336))) (node (node (lf 7674638256168252850316) (lf 8855234388183685070992) (lf 14698569883) (lf 68727731888189)) (node (lf 6789122479188201341064) (lf 833265998702641304) (lf 9445746397716005126304) (lf 3178789)) (node (lf 29140078370853) (lf 17114325167) (lf 139104396091621) (lf 139647641436176)) (node (lf 4094042157) (lf 16040845519) (lf 2056437) (lf 117661971955796)))) (node (node (node (node (lf 11208302727) (lf 138553766936676) (lf 11208302727) (lf 11208302727)) (lf 7449468967) (lf 14698602707) (lf 8389566565)) (node (lf 117110136283283) (lf 522446697188851732) (lf 14832804045) (lf 69826438225983)) (node (lf 990895282853200012) (lf 68723839311925) (lf 64878568865895) (lf 3227955)) (node (lf 1324087980348211239) (lf 9445602264933327044768) (lf 1648386740367253550) (lf 123156577386536))) (node (node (lf 92919001325703) (lf 35737416622097) (lf 9003002017000365523092) (lf 974903)) (node (lf 10268893331) (lf 531458844581576742) (lf 17114603743) (lf 141304359002353)) (node (lf 999903581619536014) (lf 12685058221) (lf 7584161895) (lf 3318163)) (node (lf 1384489) (lf 7047094281) (lf 62129856946225) (lf 139650057355316))) (node (node (lf 9731956871) (lf 132503030849681) (lf 119311441764505) (lf 8523833403)) (node (lf 1253401) (lf 106115288719541) (lf 53332622835744) (lf 3260681)) (node (lf 15100813457) (lf 106115691372719) (lf 132506789404841) (lf 92368640737296)) (node (lf 8560081976655523119240) (lf 13758931085) (lf 9445818464107210014928) (lf 126456722931776))) (node (node (lf 10403094675) (lf 3691421747) (lf 68725987057749) (lf 563017031415988284)) (node (lf 7969822190145161576584) (lf 8254890043) (lf 15436906723) (lf 3162407)) (node (lf 1315106069726691365) (lf 35738356162593) (lf 139104396091565) (lf 105563317338136)) (node (lf 11879686309) (lf 7584096337) (lf 2056439) (lf 131955623329876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4e169860505b5 0xaa615485fd0565 0xb6e056818d067e 0xaa2417c28705ad) (w 0x1a92418c0ad030e 0xd9c0f848338cb6 0xa41fd435d86ba 0x89411484bd027e)) (q (w 0x20d61ef805c86cf 0x1a4e34b85f70d25 0x146234bc2ed0559 0x1b2289c5130bf2) (w 0x183c296406d846a 0x2e407445198c0a 0x15dc00a83ac906f 0x199434684370876))) (q (q (w 0xf4241cc41b0c5a 0x112241dc4bd0966 0x17ec21c483d8bde 0x182421d44398882) (w 0xb02220c62d0d1a 0x198c346483f84fe 0x193c22a48418c5a 0x19fa422c0c91087)) (q (w 0x26c08c48478cb6 0x31400348498206 0x180c22c40bf817e 0xb240de445388a6) (w 0x1d3c38244598456 0x212e2ff868c8e0b 0x7c2426c15b01fd 0x1a421adc35b06ca)))) (q (q (q (w 0x10ea427c6630d86 0x15dc42048518156 0x1f8c3f287e10fba 0x1d3c3a348538fae) (w 0x215633186908e8f 0x1c3242bc37703e1 0xda435b48598eb2 0x21761ba82d290b7)) (q (w 0x217e328837505ad 0x1a82430c5770a1d 0x12e422a48638cb6 0x10b630d842c90cb) (w 0x1a8a433c61b0855 0x198c34748698cb6 0x214631a885090d7 0x1112436c3510d49))) (q (q (w 0x69c0f8486f8c7a 0x21c60d7802c834f 0x1a8a439c6c110a9 0x181415648758c72) (w 0x21e613081f090ef 0x3da43dc26f0741 0x15a434a487d82ca 0x17ac14c487f88fa)) (q (w 0x15dc34942998542 0x1b6e36d86f28543 0x1bce317862d0f61 0x1a92440c6390d49) (w 0xa2c15648838cb2 0x18bc19b8690910b 0x5641b4839e910f 0x7ac36e87149113))))) (q (q (q (q (w 0x1c5620c843a8dbb 0xb4a445c65105ad 0x223e1b0888d8356 0x22461a1862f0d21) (w 0x2112449c66703e1 0x53c07c48458996 0x225e3a986ee912b 0x226605180a50f61)) (q (w 0x226e250862d0875 0x227631a82870559 0x1bbe37787530e75 0x1a4239dc1ff03e1) (w 0x1a4a44fc4570bf6 0x228e25188a18afa 0x22a452c103000d 0x22a614788a78206))) (q (q (w 0xd0c15648ab813a 0x22be0d282d2915b 0x18b405882871159 0xdb61b681f09163) (w 0x22ce0c4826f03c9 0x177a45ac5690d25 0x184416c48b78aee 0x199423d48b98c06)) (q (w 0x22f624b84f09177 0x2242389c71303d5 0x41c09c48bf8936 0x230e2fe868c9183) (w 0x17a2462c5950a3d 0xb62463c57f04ca 0x18bc45648c98cae 0x30400348ad850e)))) (q (q (q (w 0xcf41d048cb8196 0xea421e48cd82ca 0x28404a8006919f 0x23461288386812b) (w 0x4dc1f88475099d 0x1d5c38544cf827e 0x24e04981eb0dc6 0x1aca469c66d0c25)) (q (w 0xd43ae48d58cc6 0x1454105858e91af 0xd040f848d98a1e 0x182c35e48db865e) (w 0x190c253844491bb 0x41c247847a91bf 0x238e2c1851091c3 0x1d2472c27f057d))) (q (q (w 0x191447248e780aa 0xcc41a281f091d3 0xf9a476c12311d7 0x141a477c589002a) (w 0xc2c1bc48f182f2 0x22a479c13f0272 0x81c0f848f58516 0x20bc15782ad06d6)) (q (w 0xa3430948f7850e 0x221247dc66d11f3 0xd2444148858136 0x23f614681f09107) (w 0x111247fc0ad1159 0xd4447449018c86 0x240e0ba829e91d3 0x5e4482c5510a0d)))))) (q (q (q (q (q (w 0x24261ac839a920f 0x1382485c64b0889 0x16041e8490d87fe 0x16062f385e107d2) (w 0x243e2f382050bbd 0x19f2488c66b03e1 0x5443b349138ada 0x245e05b80ec922b)) (q (w 0x101426f491985ae 0x19ee2b4867a9237 0x247611582230731 0x247e11582230739) (w 0x17842f383d70b21 0x248e2a883c49243 0x234a492c1050275 0xdc49148d3883e))) (q (q (w 0x249e36e87509247 0x3a2494c5690bc5 0x23f416b492b816e 0x5c1d7492d8366) (w 0x24c614382aa925f 0x24b4146830d0c25 0x7c2499c1b303e2 0xd2435149358352)) (q (w 0x24e60c78930926f 0xf0249dc40109c1 0x1c3c0f5493d87fe 0x24fe01b83c48e1f) (w 0x7c2193c32703e1 0xac24a0c33f065a 0x41c23d49438c16 0x251e33484c5128b)))) (q (q (q (w 0x84a4a4c2070559 0x13c091494b80a6 0x253e019875e929b 0xe5a4a8c5850a21) (w 0x2dc223495386c2 0x255608383d0888f 0x1ad24abc28d0625 0x17bc15e49598cc6)) (q (w 0xea428a42bd858a 0x5060858140858b 0x1af24adc3350559 0x15440e5495d86ea) (w 0x216439c455182f2 0x40c08e485983d6 0x2586029807692bf 0x48c08e804f1149))) (q (q (w 0x2596135807692c7 0x1ea24b3c3a90871 0x184a4b4c79d094e 0x229a4b5c41d051e) (w 0x107445548a7813a 0x25b61b786bc9157 0x1d24b7c91103e2 0x191443649718082)) (q (w 0x25ce250843a90db 0x11524bac64b0895 0xc3c30949778832 0xc8c33e430f8622) (w 0x13c4b849798ada 0xc1e183834692e3 0x112a1a3c66b12d9 0x237442f496d816e))))) (q (q (q (q (w 0x1e24bdc0c706ea 0xccc193497d82ae 0x4ec1fa8954864f 0x13ca4bfc83b027e) (w 0xdc0e6498187d2 0xe6c12d83269307 0x7fc1554985873e 0x261e102868f0c16)) (q (w 0x4f24c4c403078d 0x1654350498b80d6 0x263e0298122931b 0x264620f84af08a1) (w 0xca6194833903e1 0xaaa4c9c4bf0d6d 0x7be0f78289032a 0x2656014802b05b1))) (q (q (w 0x14b24cbc3f30b75 0xd7c194499989fa 0x24224cdc39f0742 0x9a412e81f10652) (w 0x12d427c49099336 0x15ac33e499b8812 0x267e05b82d8933b 0x268607f800901f5)) (q (w 0xe7a4d1c0351311 0xccc193835b0446 0xe84133835a934b 0x19411b49a78736) (w 0x26941ad825b1353 0x26964d38333064e 0x234348860b0559 0x26ae213842b08fa)))) (q (q (q (w 0xd641af826903e1 0xb524d6c39b0742 0x164c28f49af8366 0x26ce30b88469363) (w 0x26de21d89b588fa 0x26e6367849b0d21 0xc4a4ddc35903e1 0x18e441949bd820a)) (q (w 0x25de22e89769067 0x26fe004800b0551 0x20024e0c1050239 0x1a3a4e1c6170c36) (w 0x89439d49c58aee 0x271e01085308e77 0xab415982890e75 0x2ac21e42b38742))) (q (q (w 0x17e430782ae9393 0x18d420c89c89397 0x273e25b8452939b 0x13f42ad86530a61) (w 0x274e01a83c893a3 0x20724eac25d064d 0xb624ebc5550a9e 0x6dc16c49d9803e)) (q (w 0xe7c1af832693b7 0x93c3bb49dd8742 0x19409f49df9056 0x278e02f807893c3) (w 0xaba1b6c37306d9 0xb524f2c6330322 0xdcc35a89e7845e 0xb624f4c6510cc6))))))) (q (q (q (q (q (q (w 0x8ae143882f0456 0xaba4f5c655105d 0x12dc42149499292 0x27be2ca85c693db) (w 0x184a4f8c5930d79 0x8b409f49f38612 0xb4a4fac37105a6 0xdb441749f78446)) (q (w 0x23de11588f693f3 0x148a4fcc65113f1 0x1b444d649fb8c8e 0xa1c4f488da93fb) (w 0x7c011807293ff 0x5841ad839e9403 0x2816249843a9407 0x281e19d832b03e1))) (q (q (w 0x27de1af89f7073d 0x2442504c36105a5 0x282e35d86b70b56 0x196416083490d6d) (w 0x31c42f4a0d8be2 0x215c5054a0f850e 0x284632685a3068e 0x27564ee89d51359)) (q (w 0x277634686070a2d 0x24440f8836f0d6d 0xcdc159839a9427 0x1ae42ff86ba8567) (w 0x3c10481948d73 0x1b61fc806c8d77 0x283a41ac0111069 0x117c4e64a0f85c6)))) (q (q (q (w 0x223e06b888e939b 0x2542471c62b11c5 0x58c4b849518c56 0xb1631882c492e3) (w 0x27ea4e4c6351391 0x191c22249fb8a7a 0x241e3138906942b 0x261a4eec62b13b9)) (q (w 0x195449649878682 0x25fe0aa897e925b 0x26924d3c15d134d 0x17b450649a582ba) (w 0x89e1138366941b 0x26aa1b3c6551265 0x191c22549338c5e 0x1c2e38581ea9357))) (q (q (w 0x7aa386c70d03d5 0x1c7c14241eb8e22 0x1c7e39082848e23 0x1982142c71d0509) (w 0x1d54330471d8eb6 0x1bae3ab86ea8cc3 0x1cda37fc7570dfd 0x1d5c38547218eae)) (q (w 0x19863ab86608e17 0x1cba372c7590dc9 0x1d643a1472f8eb2 0x1c363ac870c8e6f) (w 0x1be2142c7590509 0x1d4c38146f98ea6 0x1c463a987108e07 0x1b7a3a1c74f0e99))))) (q (q (q (q (w 0x1d3c39446df8e9e 0x7ae3a781ea8e53 0x1caa370c73f0dc1 0x1cfc399472b8e7e) (w 0x1bf639386fc8e67 0x1ba2384c7270e11 0x1c9c37a46e98e4e 0x1c6e393871a8deb)) (q (w 0x261a393c2e5111d 0x24b4169473f8c5e 0x1d3e1e688388e9b 0x14123a9c5571345) (w 0x2c0ca475582f2 0x23c23abc2af1292 0x187c4ce47598c4e 0x20e632a85308eb7))) (q (q (w 0x103c2ef488f835a 0x12ec1e848f18af2 0x1a424c3c4b1125b 0x285e2c6899d841e) (w 0x10ec21c83dd0c12 0x124c220c4410c5a 0x286e13f829c9433 0x28760c4828b055d)) (q (w 0x1a50fc36d1115 0x1782510c0990152 0x28962af8a238b46 0x289e3dd85950f71) (w 0xaba514c2510709 0x15243db4a2b830e 0x15344104a2d8f76 0x1fec2a487fe945f)))) (q (q (q (w 0x14ec2a488229463 0x22e40d580069467 0x285e50b868c946b 0x28de30b8619103d) (w 0x1a51cc40909e1 0x1eda51dc851083a 0x285a51ec6190c3a 0x207a51fc43707ba)) (q (w 0x157c28c481f8a9a 0xc40e74a418b46 0xa6a522c24f1487 0x26ea523c1790c4e) (w 0xe841cd825b04ce 0x29261af839e9377 0x26ee4dd8a0704b6 0x195c06e8a0105b1))) (q (q (w 0x292e13e82c09403 0xaaa526c1491219 0x7be0f782890026 0xe6c39f822503e2) (w 0x48a159c2b30742 0xffc1e4473f8d76 0x29460ba8506949f 0x1a4c34882051125)) (q (w 0x294e33186b69127 0xace19b862f0565 0xab4009820b0329 0x1a4c348860b0556) (w 0x1c2c3918324832b 0xa240f782ac864b 0x99c12d81f083df 0x295601b80ee8e47)))))) (q (q (q (q (q (w 0x1a52bc19b0a41 0x21fc2e44a598136 0x1c941ab487f89c2 0xa244de4a5b8e1a) (w 0x297e126838694bb 0x1994261841f11c1 0x2386069808a8987 0x26c081828b0842)) (q (w 0x298e36187f494c3 0x2340708a4b0561 0x2996046842a9497 0x1f4a533c64f14a5) (w 0x24c2534c36106d2 0x18ec28f4a6b85be 0x29be333869094db 0x1d92538c06700ed))) (q (q (w 0x128434a4a7382a2 0x29de0cd852294eb 0x29e604f80b3000d 0x18bc25080b10875) (w 0x29f61f0869094f7 0xafa53fc04f00f5 0xdc1e44a818be2 0x2a163618a529507)) (q (w 0x1ca543c3690739 0x114a544c05f00a6 0x5d44984a8b88d6 0x1fcc2b58502951b) (w 0x441d64a8f8fda 0x48c548c43f07be 0x17ca549c6350162 0x197433f4a958506)))) (q (q (q (w 0xac43088a92952f 0x2a3a54cc1230d76 0x86c3514a9b946e 0xa1c17c4a9d8432) (w 0x2a1a54fc2a90562 0xf42550c6c702a6 0x2a0454e4aa38766 0x1c5a540c219042e)) (q (w 0x7e42b94aa58e16 0xa1c16f82ac954f 0x26a61b889a89553 0x294a555c6bf11a9) (w 0x1afc5334aad86ea 0x1c46388870e955f 0x35400343018602 0x85c15e4ab181ba))) (q (q (w 0x7dc34042bd8432 0x2a5e18c8a969567 0x148255ac4cb0fc9 0x141255bc21b042e) (w 0xcdc5544ab98c32 0xdc0e54aa98c5e 0x18bc46d82b09577 0x18bc19b8930957b)) (q (w 0x1b343ea4abf85be 0xb72560c7f30fe2 0x2a7a561c65701b6 0x182c3484ac58686) (w 0x1d22564c2b1158f 0x2202553caa70dba 0x1f82565c34d0cbe 0x20aa566c6bf0d86))))) (q (q (q (q (w 0x2b3656687e50d9a 0x20a43f186c71059 0x18bc5644acd959a 0x2b3e31a88009593) (w 0x10fa568c3430561 0x18ec2914ad38832 0x2b5e18a838295ab 0x1a339c6730be5)) (q (w 0x10041e44ad9802e 0x2b760d982dc95b7 0x1fb2559c1f91565 0x168c36c4adf9246) (w 0x1af2570c6b70d7a 0x18bc5674ae38b46 0x278e0ae89e2959f 0x10fa572c1b705b9))) (q (q (w 0x472573c4190162 0x1cfc54f4ae9811a 0x2bae1a486a48e7f 0x1f52576c6590d79) (w 0x16a446a4aef870a 0xd042bf886a95e3 0x97c0f84af38c5e 0x19c206807695eb)) (q (w 0x24de2c9893695ef 0x215257cc0d9000d 0xb7242ac62f0d7e 0x9a41ce4afb8332) (w 0x1b1c1b481531416 0x2bfe3a8859c95fb 0x1ad2580c47f09b9 0x90c3894b0386ba)))) (q (q (q (w 0x2c45624b058476 0x169c0d9852c958b 0x295e31f8a56960f 0x1ada584c6bf15e5) (w 0x106422d4b0b86da 0x2c3e0cc81ca961b 0x1a9e35485ed0d4d 0x21b2354c6670d29)) (q (w 0x282a588c2c10be2 0x1412589c6c706ba 0x2c5630f81f903ea 0x7c258bc15d0739) (w 0x199c298852b045e 0x1a4c348857f0c0e 0x2c6e02780769633 0x19c206815100e9))) (q (q (w 0x2c7e333868e963b 0x299c46a82331425 0x169c2994a6795e6 0x2c862bf868e95e7) (w 0xf42591c1f111b6 0x2c9621d843d07b6 0x2c9e35986070a55 0x2504594c3771415)) (q (w 0x132c3fa4b2b867e 0x2cbe3248a76965b 0x1372598c0db10bd 0xfcc35e4b3388fa) (w 0x26141198326966b 0x26160ae89a7134a 0x9a6134825d03e1 0xb624d2c40109bd)))))))) (q (q (q (q (q (q (q (w 0x182c1574b0f961e 0x116c3068530966f 0xac435d81189673 0x2c463228b109677) (w 0x2c4259ec321070d 0x8cc2dc4b3f86a2 0x2d0e21080069683 0x48a598c2871661)) (q (w 0x12744204b4580aa 0x19403b4b478afa 0x1ad25a5c25f1693 0x26ba5a6c5ab06ee) (w 0x250415649af86e2 0x17c0394b4f8162 0x2d4e1f685ba96a3 0x2b6a5aac2e10f31))) (q (q (w 0x16ac5764adb8066 0xcfc4a0867f06da 0x2b7c5aa4aed862a 0xa8c4a581f096ab) (w 0x250427f86130512 0x178c2d585a30d56 0x252e5aa87c28547 0xe1c1c1821904a5)) (q (w 0x1e625aac56f0cf2 0x2c5459e4b5795be 0x17c0278006962b 0x298459ec07900f6) (w 0x167a5acc77102a2 0x147c5adc19d124e 0x2c5454b8b590a46 0x1f5430f863f0d32)))) (q (q (q (w 0x1b642de84e10802 0xe125aec4d10daa 0x2ade324834f156e 0x2d725afc4270fcd) (w 0x176c2ee81d90abe 0xbe426886d90a6e 0x2d7606f894b056a 0x178c132825912dd)) (q (w 0x168c28f8b5892df 0x15a401785e30b26 0x1d9c28183c504e2 0x100430f83fd0c7e) (w 0x9c44944b6189c2 0x1b545b086d89253 0x252c15a82f909a2 0x1fb42a68b5d01be))) (q (q (w 0x7642af8b5896bb 0x24a428145dd8bba 0xff430f85a30ece 0xf741d649298802) (w 0x2d64151800d16c3 0x1ff457382710832 0x193c2ee89290ee2 0x10041fe847d08fe)) (q (w 0x2d5438d87508547 0x2adc28f85030b3e 0x1a642de84010546 0x2b7c1e0863f0c3e) (w 0xd2c1a7870c8547 0x19e45aa83830e32 0x5d40ef45dd8ade 0x1b642a682a28e33))))) (q (q (q (q (w 0xad417c84d10daa 0x1f545ae80df1296 0x2a9412942a38fda 0x24a601781de8e37) (w 0x252e01e8043000d 0x2a961fe854d0781 0x2984138894b167a 0x51c3cb87dd0eca)) (q (w 0x2b7c15181430292 0x140a151c4d10db2 0xff44b78b558ad2 0x25be252855f0b46) (w 0x1f0c2838aed1519 0x153432784dd094a 0x12b455b8858951b 0x137458a84ad8fde))) (q (q (w 0x193c34c896f152e 0x2a342a684dd09c2 0xaba42cc7ed146e 0x141c14380b102ea) (w 0x11fc2a687c30fce 0x10042ee850292df 0x28dc4b78adf0b7a 0x1fb42a683c110b2)) (q (w 0xeb416d85908bbb 0x168c2f1459187ba 0x74411b48598abe 0xddc03285e300f2) (w 0x54454989410b56 0x130422841d184e2 0xa8c2ee8b5692df 0x177626886d50db2)))) (q (q (q (w 0x2984539894b1679 0xff4200876504e2 0x29ce56f879709c2 0x7920e8c1d10f2d) (w 0xf241d6802f030e 0x7441fe85db07a6 0x164456d876504e2 0x7463cb841915ce)) (q (w 0x11f40e8847f0fad 0x1f742a68adf14e6 0x134436a86d90bba 0x69c00341d18546) (w 0xd1c0c08187034f 0x176c2e881e303ca 0x2984138894b167a 0x51c3cb8ab50eca))) (q (q (w 0xa8c0e881430292 0x193c34c86d915be 0x19f20e8c4d10daa 0x1d042b842a3863e) (w 0x51c4d243c98e16 0x174632889588b23 0x11122eec6cb0d19 0x124c21c4741894a)) (q (w 0x2a362bb868c94e7 0xe84349820504ed 0x281c1348a48956b 0x276a4d6c9ad0656) (w 0x129443649db8caa 0x2bb61f483b8956f 0x115c25a80210775 0x3244324b1588aa)))))) (q (q (q (q (q (w 0x7c4e3486588c2 0x1e842a487a4938f 0x2d5e0d882d2967b 0x26b25acc6c312b1) (w 0xffc26f49ad8d9a 0x33c45c845696bb 0x2d9620285c896c7 0x13725b3c5430f45)) (q (w 0x161434a4b698286 0x27be29f89ee96d7 0x2db62bd818f0a21 0x14425b7c5530f49) (w 0x8cc4f34b7189fa 0x2dce06b800693cf 0x106422b4b7581a2 0xb540cc89fa96ef))) (q (q (w 0x9e01381ba96f3 0x2dee19e84a1109d 0x26325bec2390b8d 0xcc4c4498d8c82) (w 0x2dfe24986929313 0x24e20b9c1731375 0x2b44f24939867e 0x2dde06e8b769377)) (q (w 0x296229cc5390a09 0x4bc08d4a59815a 0x2acc1c341298252 0x196c43a412f8642) (w 0x2e0605c844a90eb 0xf0c5c1c0330ecd 0x3b25c2c3fd082a 0x18f45c04b879706)))) (q (q (q (w 0x1fb42a48a8e9713 0x1b440b589d49717 0x109c16f847f0fd6 0x10aa4eac7f30c36) (w 0x1eba5c6c61b011e 0x24ca4eacb8d13aa 0xb7c4ea86cd066e 0x24ce5c687af0c36)) (q (w 0x15a42bb85090fd9 0x1b34564869302ea 0x21ee175887a93ab 0xe841cd830b0e75) (w 0x12e45c284f6971f 0x11fc3f586d102d6 0x23419a89d50fe6 0x1fa45af842b08fa))) (q (q (w 0x1fc449987c31712 0x2e343d7861b084a 0x1fd432d87f29267 0x275627a86c90d9e) (w 0x2e4613f863f0581 0x1fd25c9c4fd0c25 0x196c2f94b9586a2 0x2e6627e87ee972f)) (q (w 0x2e6e21b80150875 0xcc0f1826d0ecd 0x1884213426d805e 0xa2c56c4b9d88fe) (w 0x2e7e21f82a9055a 0x1a5d0c3fd0785 0x9fc2f94ba380fe 0x2e9e2d586b8974b))))) (q (q (q (q (w 0x2e8a5d4c235027d 0x237c3fa4ba38152 0x2eb646f87e89757 0x147a5d7cb9d0fcd) (w 0x164c2d187ef0a76 0x17cc32d87f50d66 0x185c3388b8b0fe2 0x27542f94bb18fda)) (q (w 0x1fb445987f093ab 0x15342a9802f0f32 0xf041e185370ab2 0x2ece23188509167) (w 0x11745dacb890fd1 0x2ee65c087e8976f 0x1a425ddc5531279 0x1fcc5608bbd867a))) (q (q (w 0x193c42d4bbf86f6 0x1e0242dc65b0fea 0x2bc0034bc19702 0x7ac38e4bc380fe) (w 0x2e565ca8382978b 0x1a5434683150d7e 0x18642a68502978f 0x15a42bb87ed1793)) (q (w 0x1fba5e6cbc71797 0xd4429d87f51422 0x1fb430c83830a06 0x140a5e7c5690aee) (w 0x2e525e8c6190a92 0x1a5434683150d82 0xff42a983c097a7 0x2f5e0af84f297ab)))) (q (q (q (w 0xf025ecc56b17a1 0x19345714bdb8a86 0x1fc42cf85250fde 0x1d445dd8ae38fea) (w 0xd240978bdd8dba 0x185c1a58351069e 0x104c1f3412f8c7e 0x2eec24f83a50fe2)) (q (w 0x13c033856907a2 0x52c1be87670d02 0x53c09f8617025e 0x1943b3412f8692) (w 0x2f740f9824703e2 0x4bc26a8677070e 0x53c081813f000e 0x12942f98659020a))) (q (q (w 0x111405b82b70576 0xd2431f86170896 0x4be1a58351069e 0xdf6027806511d9) (w 0x1afc476cbbb0fe1 0x1b25efc6b917bb 0x25b409f406d86fa 0x12840038bdf00da)) (q (w 0xd2431f814f0206 0x1b61a887f51746 0x1fb43d781910561 0x2b8a5efc6190c3a) (w 0x91e1288247124e 0x18b45dd8bcd0fe1 0x4bc03687f297c3 0x2534003406d8fce))))))) (q (q (q (q (q (q (w 0x1d9c08184a10686 0x1d04036412f8296 0xc741c3406d8c7e 0x7ac0488ae30492) (w 0x198438e86e30e86 0x129415b82bb0be6 0x2d7c485844b09aa 0x2e7443387f30cc6)) (q (w 0x1fd403684250c36 0xd241a783510696 0x4fa036c0df0c7e 0x7c41e8837700d6) (w 0x1c091805700b2 0x4140a78103062a 0x1fd425280b70706 0x242c225847d09aa))) (q (q (w 0x219c0468b5f11be 0x1b431f87e70c36 0xd2e3318be083d7 0x62415446618942) (w 0x168c35946e385de 0x19840f5471d8c9a 0x23aa571c8df0fea 0x1cc09182f304ae)) (q (w 0x1041be804f01ee 0x12845c88007016e 0x4bc3b387af0206 0x1b457181430296) (w 0x41c3ea81eb1746 0x85c049412f8f86 0xa7432e84d51566 0x23942f983830702)))) (q (q (q (w 0xf02049c27f063e 0x3dc17787990ab2 0x1d9c08180070082 0x2e8c0a1814b09ae) (w 0x2b8e20983d09567 0x13c039807b00ce 0x92c3f887670082 0x2f8e0a78239049a)) (q (w 0x2f8c3cc82ef1061 0xe0c18a8103000e 0x24c3d78ab3070a 0x185c2258445016e) (w 0x7ac212812f0fe6 0x37c31f810700da 0x1fb2036c7d50f86 0x9345e887990dc6))) (q (q (w 0x215434a87f10ad2 0x2f12097c6630c5e 0x239418b85f3042e 0x23409787af04fe) (w 0x1f9c5af842b08fa 0x7dc18a86990cc2 0x1fcc31f83850706 0x2f444b870e825f)) (q (w 0xc940f5cb91062e 0xe140fb8a810cc3 0x225e06f863f0706 0xac217fc2ff1529) (w 0x2734530827d15b2 0x1f9c44c85f30c6a 0x7ac5ce865b0f5e 0x1fa406f8a81112e))))) (q (q (q (q (w 0xbfc1c281f7062a 0x21120f5c63f0706 0x1f9c422c41908be 0x1fd40978b9d112f) (w 0x29ea097c7e903d6 0x1f9c3d7841908be 0x185c30d861d0fe6 0x1ca097c7e9025e)) (q (w 0x48c1be88eb04be 0x2d7c5dd847d0fe2 0x1f9c30d8b9d0fe6 0x13c02080f908be) (w 0x1d9c08180070142 0x7ae06481430296 0x2e743f98aaf11d9 0x1fd459688450fce))) (q (q (w 0x7ac097834906a2 0x1b43f487d50fd6 0x2192036c7c30fd6 0x10645d1843b0bea) (w 0x2f2c346412f88c2 0x16543f886cb03d7 0x1fd43f785430a3e 0xdf62ff864f0ca6)) (q (w 0x21961e083fd09e5 0x59c2a18833094a 0x1fd43f787f306a2 0x17d4327865306fa) (w 0x26021bec4610c7e 0xbc5d04981896a 0x32425c80f909e6 0x186c532846102b6)))) (q (q (q (w 0xf0a097c12f0fce 0x219c04680f9005e 0x10e400680f894f7 0xff453d87e71746) (w 0x15643cc4a7b89e6 0x114559c3c5152b 0x9fc5cb4ba1805e 0x2f163d787f30fea)) (q (w 0x1fc417786cb0d8a 0x18fc2ac85530f32 0x1b7c201803897a3 0x1b2c39886df8fe2) (w 0x2f9626887f30906 0x12ac36286df0e79 0x17cc5f2865b0fea 0x1e6417787af04fe))) (q (q (w 0x186c26880df0c7e 0x1ce437280908dbf 0x101a372c4d10956 0x2442de86e70e52) (w 0x2532373c6710da6 0x1fc41268381062a 0xd4437387f30d96 0x1d9c14886e50d32)) (q (w 0x1b7c0df803505e6 0x37c5e883c50782 0x1f0c30d87d509a2 0x1ce620483d08dcb) (w 0x2f963f8873d881e 0x13dc1fe83c10aa6 0x2d7c5d080f70dca 0x1f9c30d84a510ce)))))) (q (q (q (q (q (w 0x118c3f38867011a 0x2dc22284a514f6 0x4bc3f4815b0896 0x41c3e1863f00da) (w 0x186c213412f914a 0x11f423186e58fce 0x1b424a812e94f7 0x2f9e23e842680db)) (q (w 0x1b45f4c7e70c36 0xbc1e2406d825e 0x1fcc24987e6825f 0x2aca5f5c6170c36) (w 0x5b407b802f008e 0xbb445984010ece 0x1e6430c890497db 0x5d40c881870fda))) (q (q (w 0x2e8c00383350552 0x2fb43f54bef85da 0x20c0ac80fb08c6 0x2fbe5d182ed17de) (w 0x10043cc80470ecd 0x1fac1e283c30ab2 0x3dc07d802f08c6 0x21f25f8c08302b2)) (q (w 0x18fc4b6487d9742 0x2fc4003887d0f86 0x21f60368be91746 0x1fa422f80c91341) (w 0x2fc4003815910fa 0x21f60368be91746 0x1c0ac8ba101f1 0x2fc62ac83c49343)))) (q (q (q (w 0x2fd63cc8bf3805e 0x1d9c5fbc03517e1 0x2fd407c816d17f3 0xea400380830f32) (w 0x10645d18631087a 0x241c3f6408397d2 0x2fa45f787af0106 0x1b443e82f10f32)) (q (w 0x2fee10581928107 0x5645f9cbf301f1 0x2e8c31f844b016e 0x2fa404187e917fb) (w 0x21f417887990f86 0x147c3f7408380da 0x1ae42c985a317ff 0x12943fa83690d8e))) (q (q (w 0x2eec3f8844511be 0x117c3f587e90ab2 0x1e640418c0188c6 0x18fc5f4887d05e2) (w 0x3002041c06d0f86 0x1b3c5e2487d8c7e 0x3dc27b82ed0d92 0x112c22280b7094a)) (q (w 0x23431f87e908ca 0x1a4a5e2c7e70856 0x30065e58be9867a 0x2eec3f987f11582) (w 0x2f1423087eb173a 0xbc01a876702da 0x15641e083c507fa 0x21f643e87e706f6))))) (q (q (q (q (w 0xff43f886d109ed 0xbc1e283c30aa6 0x5c405b84a501ee 0x1fa4232844b088a) (w 0x1fc413788cc8787 0x2e745dd87f31582 0x2341e184610fd6 0xdec31f87e70856)) (q (w 0xf0e43e879905e2 0x1fc4363826f1111 0x1fa446f8bbb0fea 0xf0c231845f0fd6) (w 0xf0e43e879905e2 0xbc443ec15901f5 0x2ff42258799016e 0x402444cba30c7e))) (q (q (w 0x1e6401782f102b2 0x1fb42a68907078a 0x1fa420c843b0c62 0x2fbc3d78ba31112) (w 0x112c3f448898786 0x2f1605b80c91747 0x40c4d04bfd8c7e 0x1f0c04183c317fa)) (q (w 0x22243f38a6500da 0x20e041806d0f86 0x280a444cb8f0551 0x2224199832704aa) (w 0x1f9c5f787ae9113 0x1b4041861b0c3a 0x62417582a880db 0x64414580068107)))) (q (q (q (w 0x2fc24d0c2a9055a 0x143421f4a03806e 0x2fbe5018798971f 0x1f9c53c8bfd8106) (w 0x185c3f983370c36 0x2fba601c6190fda 0x1b43c082a905d6 0x24143cc4c05866e)) (q (w 0x30260038187180f 0xbac6034c0b82ea 0x1fb46058087055a 0x2ff40ba83370c5e) (w 0x1e046018337180a 0x6245f74bfd80da 0x301e0368781180b 0x302e3688bd90fe1))) (q (q (w 0x256a444c1611111 0x302c4444c0d85d6 0x18d43f38b9d0fd6 0x24143cc82eb181a) (w 0x1fb460487ed010e 0x1e046018175180e 0x21e5fe87f300da 0xaa417589230f31)) (q (w 0x1fba444c7ed066a 0x161c109490595aa 0xe4c0f883d100b6 0x1af442d85b10b5e) (w 0x1fd459687ef06d2 0xa242f9865b14ee 0x2a54302827d0c16 0x20c4d082b10f32))))))))) (q (q (q (q (q (q (q (q (w 0x1fcc601863f066a 0x2ff404388890c66 0x1b43c087c3020e 0x84e25f86b8810f) (w 0x1b43c080871769 0x10ac3f340878f86 0x21c0468a791113 0x21e03687811806)) (q (w 0x16a4491c4cd0d71 0x29d63168a749343 0x196418a86750fe6 0x9bc55046758ad2) (w 0x2a3c32d87f10fea 0x15a432c8a750fe6 0x18fc2f987ed0a06 0x1b1c3278b0297fb))) (q (q (w 0x196c3f887f50b56 0xce419487f3151e 0x19643cc8bfd067a 0x1f9c2a685f3120e) (w 0x18fc5c48b8d0fd2 0x1f0c13f806d0f02 0x1fb404387af0c3a 0x198c19d868e951f)) (q (w 0x147a581c5850c56 0x1fbc5fec5950a7e 0x2eec32c8bbe9807 0x10ec22e87eb0be6) (w 0x9fc33884a11786 0x2e343f384190c62 0x18745c487e90c7e 0x3026596885a980f)))) (q (q (q (w 0x196c3fa86590d8e 0x12dc42d4c0b91da 0x1fd460587eb0d92 0x18fc2f986590cb6) (w 0x301c3f98b890fd2 0x1ebc13f861d151e 0x1f0c0368781010e 0x183c2b082c4810f)) (q (w 0x29341588a9f0fe2 0x117423e81150fd6 0x10641d4843d15a6 0x64431987d50f02) (w 0x147c2e08386951f 0xf143f887ef01ce 0x14dc2b0855d0782 0x183c2f985150cee))) (q (q (w 0x150c5cc45c184fa 0xbc0ec83c50a2a 0x279415881110032 0x1e640c886170b82) (w 0x1d9a2e0c6331406 0xf141fe803300ea 0xec44e84b998782 0x154c3f787f10352)) (q (w 0x25040358b990a86 0x441d3812307a2 0x280c3cc85c1001a 0x2e743f5815508fa) (w 0x2a3c3f38b5f0856 0x1fa431f8103000e 0x1f543c086171712 0x1fc05680068b83))))) (q (q (q (q (w 0x144a2e0c5c100ff 0x1fc42b487990ac2 0x1fac52686811406 0x10f4569845d08fa) (w 0x1c14d83a902ea 0x18c420c8bc30206 0x9fc18f8b8d0fce 0x2e243f485c10f5e)) (q (w 0x17063c086170faa 0x137411c88590959 0xf040a4838707fa 0x1fd43f4845d0fd6) (w 0x174c2e781dc895b 0xb0c50686bd0332 0x12b442180b7025a 0x19cc3fa8b2d0c9e))) (q (q (w 0x1e640ba817b0ad2 0x140c32c865b0cba 0x15342f987590536 0xc7c5c687e70832) (w 0x1fa43d782f504fe 0x2f643f886171712 0x1f5408385c10fda 0x18fc0368781010e)) (q (w 0x2c745c144ad8f86 0x2c94089800d078a 0x10642a6843b087a 0x1fc45c487e90c6a) (w 0x41c2e087ed17b2 0x1fcc0368781095a 0x13ca2e9c7c3010e 0x1fac25c8155170a)))) (q (q (q (w 0x1f9c5af8b9d08fa 0x1fc45c487e90ba6 0x41c2e087ed17b2 0x1fcc30b806d0f02) (w 0x2e522e9c7c3010e 0x140c07386c50cf2 0x11f42a683c509ee 0x2e143f38b5f0856)) (q (w 0x1fa45db84b902aa 0x185c5ec87f11712 0xbc1388a7e8d03 0x10041e28767122a) (w 0x1e642a683c107fa 0x174c34087eb15be 0x17043f68bd90fe2 0x1fcc0368781020e))) (q (q (w 0x22943e180870faa 0x1fe3f984ad00fe 0xbfc0fb8549154d 0xe141c185070a12) (w 0x1fb410a86190c7e 0x300a256c18903e2 0x60425645098ca6 0xab415882f902ea)) (q (w 0x1f543e18383062a 0x170622e87e8895b 0x2ee22e9c62d1409 0x216631f8b9b08ba) (w 0x2f7c452c3430f5d 0x10645dc4a0d8c3a 0x18fc316849310b2 0x61c17c4859800e)))))) (q (q (q (q (q (w 0xc92526c2ad0562 0xe0c32f82410492 0x292c2f987f1070a 0x2b241a8827d0d96) (w 0x21cc0c387f50562 0xd0c24d80ad0f32 0x1ebc317842b1406 0x186c338863f171a)) (q (w 0x1f0c3c087d50fce 0x1f0c036878110b2 0x40c003807f010e 0x11f442a88ec8483) (w 0x186c1a1842516be 0x21663c08b8d0f5e 0xbfc525c1f70649 0xe141c18a8114ff))) (q (q (w 0x2c763fa8a8f86a2 0x18fc30d8b8d10b2 0x1e043ea81490ce2 0xa0c13f8a4a90b3) (w 0xe142f983831502 0x2f843058659141a 0x1c3388bc30942 0x283631f83510c5a)) (q (w 0x1fd2525ca791499 0x1f9c50684a10696 0x9043f5814910b2 0x21c3ea807f0206) (w 0x1b63e1806d0f02 0x198c2f986450fe9 0x198c5a6407f8cb2 0x10ec1ed843c810f)))) (q (q (q (w 0x10449d87668483 0xd2c0a587668697 0x151c53b40418082 0x1af43fa434b8c92) (w 0x21664d887ee8c93 0x1fd44d8c65b10d9 0x293625284bf141b 0x115253bc16b09ed)) (q (w 0x114a228c4510052 0x125c1e880d90766 0x12944d88b2c964b 0x2e661f583d09707) (w 0x13d25dcc0d908b5 0x15f41d64bc382aa 0x103c1e84bdf8aee 0x13ec23a83eb17c3))) (q (q (w 0x31409f4c0389ea 0x50c0af8b86980f 0x1acc5a086b6970f 0x302e23e8b5e9683) (w 0x1fc4138805f12f9 0xff420083ff0ece 0x9c42f3497d807e 0xffc2c987670fe2)) (q (w 0xf0428f83fd0802 0x9fc311829c981b 0x80c1858856981f 0x17c03a813f00f2) (w 0x1004017876702ae 0x80e1e083c507fa 0x19342d181af1331 0x15343cc87ef0fda))))) (q (q (q (q (w 0x80c29b85590a86 0x111405b8203894a 0x1fc45c4878112ea 0x30465d5863f1776) (w 0x2252609c0a501f1 0x215c09f4c15816e 0x1b260bc05f00a6 0x29fa608c7c31822)) (q (w 0x29fe1c28383057a 0x36402f8915027d 0x1fa41a48351165a 0x2eec1294c198ece) (w 0x7dc141870b0e2e 0xe141c182c1057a 0x3b450180331832 0x1f0c608863f00da))) (q (q (w 0x2b02129c7810292 0x1c5e30b82bd9776 0x10043b3803d13c5 0x1ebc17588b307fa) (w 0x1fd432d85f304fe 0x1fc4560826f0d8e 0x1c5c5018bbb0f32 0x94c38bc7d50c7e)) (q (w 0x94e3c087c300da 0x278e5ce8bdd0fe5 0x186c5ce8b8d163a 0x1b438b81490c7e) (w 0x2f1a60cc7810f86 0xc945e5827f00fe 0xe0c54082ff03ee 0x19c41a8863f070a)))) (q (q (q (w 0x116a192c4a10c5a 0xe8c2ff83d10766 0x1ebc2bb8ae7178e 0xc9430c861d0fda) (w 0x106405b84a1020e 0x1b5436b8c1b8c5a 0x5241bd84d10d32 0x30443f482530e2e)) (q (w 0x1f9c3c087c300da 0xc843864c1d9832 0x17cc1c1874b0cba 0xae415d819d0b3e) (w 0x1fcc30b85230a3e 0x1fc43f786bf0a86 0x193c22d8bbb076e 0x1f9c20c8c1d0fea))) (q (q (w 0x52405b863f1832 0x30443f482530e2e 0x6763c087c300da 0x1fb43d783a315cd) (w 0x18b419286190c3a 0x19644404253893a 0x1ebc31784a3178e 0x15f412987e7171a)) (q (w 0xf441a886d50dae 0x11d459684c90996 0xdec0a4819d094a 0x1f0c03687810e2e) (w 0x67660887e909a2 0x2a0417f81f70cc1 0x18fc30d83850706 0x25ca0fbc35101be))))))) (q (q (q (q (q (q (w 0x106422f862d014a 0x1fa40fb87e704a7 0x14742ce41f78ce2 0xafc1e08743043e) (w 0x1a9c05e85f10de2 0x135426c8b3f1102 0x94c3f3861b084e 0x1b5436b85bd03ee)) (q (w 0x134431f837b06a2 0x2f63fa87e901be 0x7de30d8a6501f1 0x2e9215ec6710579) (w 0x2ac43e42ff8c7e 0xe5a192c2ed08be 0xc945d744d586b6 0x185c32d82ff0f5e))) (q (q (w 0x2f43ea82bd0fe6 0x2f63fa87e9019a 0x2f442289e30fcd 0x1b460887e9033a) (w 0x8444f40bd8f86 0x2341e180f9067a 0x109c215816508fa 0x3345ce87f30cc6)) (q (w 0x67644b861b0c9e 0x196c15ec2530fe5 0xc943d7861d05fe 0x6760ce87f5019a) (w 0x1fca192cbcb0d25 0x109c5ce847d1802 0x1f9c30d8bbb0fe2 0x11c41e8419d833a)))) (q (q (q (w 0x18d442883b30482 0x12943d784530156 0x33432d89b105fe 0x147615e845f0832) (w 0x147628e88450fe9 0x1f5428e86170579 0x25f41e0419d833a 0x1fb4483854d0f32)) (q (w 0x9fc03f868d0c56 0x2f2c34983430f5e 0x109c23e8bbb0fe2 0x1f9c30d8b9d0fe6) (w 0x2f43e1806d033a 0xaf65ce87f2833b 0x147623b84710875 0x1fd43f882030889))) (q (q (w 0x31431f88df1776 0x167623e8b688407 0x1b40ce82030fd1 0x1004459419d8f86) (w 0x1e6417589850ece 0x280c3c042039406 0x50c089807a8cc3 0x11f426d84dd07fa)) (q (w 0x2efc32d8c088d4f 0x1d9c137803d0d4e 0x1e645dd85910fe2 0x2e2432c87e90cc2) (w 0x80c3d7861d05fe 0x2cb43f445918f02 0xbfc5c4865b0d4f 0x1ebc3f9827f1762))))) (q (q (q (q (w 0x185431a86310c5a 0x1d2e31f85f50bee 0x1fcc5dd84a1177d 0x187417f865910b6) (w 0x1eba42dc4a50e96 0x16445da885b0406 0x24ca101c7810e96 0x1eba2c8c7e71776)) (q (w 0x80c2c8474b971a 0x1d2c3f342038f02 0x2ec22c8c62d0c5e 0x18c43d7827f1706) (w 0x1fcc5ce87e70c6a 0x17dc5c487e90b22 0x1ada3a5c63f0bea 0xe0c3fa83490c9e))) (q (q (w 0xbfc18f86590cb6 0x185c5c487e91706 0x13fc13e861290b7 0x150c60685611762) (w 0x280c3f787f10f32 0x106422d83b71776 0x2e743f38b890fd2 0x150c606487d8c7e)) (q (w 0xac417c81d5112f 0xe0c18a80b1055a 0x194c3fa87ef06a2 0x1f9c3a586050c9e) (w 0x18fc5c487e9173a 0x1f540a4885b0f5e 0x6743c0806d0406 0xac244fc7c3017a)))) (q (q (q (w 0x150c60682ad03aa 0x1fc43cc8b2b0162 0x2eec501866f0fde 0x116c3058311076e) (w 0x1ebc5c1889f10fa 0x1fa406c841910b6 0x41c5ce8b890fce 0x1d2c0a4863f0fe6)) (q (w 0x1e0403682030faa 0x7563e180bd033a 0x306c4518b911149 0x11ac1e88bbb0fe2) (w 0x134422d84510766 0x18242ff87810292 0x1fd41a8847901b2 0x2adc10187d50cc6))) (q (q (w 0x1f5432c86630fea 0xf741e843118406 0x2e343f384c915a6 0x1a4434687af021e) (w 0x11d42528b331122 0x302c448466f8292 0x1f9c30d8b8d0f5e 0xd145e788ec90b7)) (q (w 0x1284348868d062a 0x524188866f10b6 0x1b410187d50e96 0x1f0c05e819d0f02) (w 0x6743c08bb503aa 0x18ac54640bd8f86 0x129455284f6833b 0x18fc31587ed088a)))))) (q (q (q (q (q (w 0x2f43f581670936 0x7ac3f841d58f86 0xf0413f855300fe 0x13dc37483fd0122) (w 0x111424184a50e6a 0x1fac31f886716be 0x186c21280df0ce2 0x1fac0b3849b03aa)) (q (w 0x1e20eac7c3017a 0x2f5401d81eb844e 0xf440f8805d00d2 0x1a1c09183e50422) (w 0x1fc40b3849b0002 0x80e08281070d96 0x53418a82510701 0x1fac24d8bd30d2a))) (q (q (w 0xa5c5408380829b 0x152446285070342 0x53431587ed120e 0x9fc472807f0406) (w 0x1bfc37486f50122 0x2d7c241872d0e6a 0x1fd43f8808d06a2 0x75436086cb10ce)) (q (w 0x1fac3e1863f00da 0x109406f8671017a 0x1d0427a40918c36 0x1f54367863f0786) (w 0x126c3e1861b0122 0x24605e87eb02ce 0x13ec27a83dd1731 0x1d4c3cc414d8d1a)))) (q (q (q (w 0x3e401d803f0ece 0x53436587f1018a 0x147421d8a730c12 0x1f9c3168463014a) (w 0x126c03681670122 0x1f9a048c0bd0fd6 0x2445e0414d971a 0x2a8a048c7c30c7e)) (q (w 0x36427b845b07ae 0x17fc30484790972 0x1ebc316814c8343 0x68445f81d58d22) (w 0x126c0b5833d0d26 0x12b2101c6cf0f02 0x182c33381a10286 0x234338885b0d26))) (q (q (w 0x1fd41a8861b0856 0x2e343d7834310e6 0x1e042c8849b0fce 0x2443f482030faa) (w 0x1f0c03680bd0fd6 0x39c0718a7e8343 0x1b2c3f88553078a 0x10ac3fa83510342)) (q (w 0x2e343d7834310e6 0x11743f3861b0b22 0x1f543c086710c7e 0x2443f4849b0406) (w 0x2f43f587c300da 0x3842548b108343 0x120c3968721151e 0x186c5c68b5f0856))))) (q (q (q (q (w 0x89e1a8863f084a 0x1f9c20c850908a1 0x1b2c3fa87f1044e 0x19c43f5863f0d82) (w 0x182422843118fd2 0x42c0ea44798bfe 0xc4424d84f5117e 0x1f543c081a108f2)) (q (w 0x1fac04887e90406 0x12e43e1806d017a 0x2443f480bd0fd6 0x6863658c028217) (w 0x1b043f888c50fe9 0x56c59284f50342 0x114c1db87ef0a86 0x13d20d0c0cd08c2))) (q (q (w 0x1f520eac6cf02e2 0x11c422881d506fa 0x118425c81a108ee 0x1b404887e90216) (w 0x2f43f587c30c7e 0xae45c384f28123 0xf04291849107fa 0x1fbc2a183d10be6)) (q (w 0x1fd432983b30cb6 0x11744f6845108a6 0x12e430b863f0832 0x2f6c3f7410b81b2) (w 0x114c27983b707fa 0xf042a987f08343 0x27420eac3fd170a 0x1fc43f783b7035e)))) (q (q (q (w 0x7c2101c5530a86 0x1d403c805304ae 0xbc019876700be 0x1fb40ea8203078a) (w 0x280c3cc81a10d02 0x2e243f480d90972 0x11f408282b982aa 0x2e243f4810b16be)) (q (w 0x2943f3437d8c2e 0x11e6046886708e3 0x2dc06689750fd1 0x3e40fb84708953) (w 0xbc01f8ab2895b 0x12b625484ad0a13 0x14761be878102b6 0xa4403a8c170dcd))) (q (q (w 0x6fc01a82f30ece 0xf141fe84f70dbe 0x2d7c53d837b0782 0x18fc0828445094a) (w 0x219c046815b01ee 0x11843f484630fce 0xdf43c084a90a3a 0x185c05e87eb020e)) (q (w 0x1f0c03680910fe6 0x154c5f284f68cdf 0xd436f468197a2 0xff402f84f70ece) (w 0x1a041e083c50cde 0x29ec254815b01ee 0x1f9c5af8867011a 0x185c22284a508c6)))))))) (q (q (q (q (q (q (q (w 0x147423087e90c7e 0x1fcc083837d0f02 0x1fac3e1806d0122 0xdf43c08509017a) (w 0x1fac3e1806d020e 0xdf604887f3017a 0x11c21a5c34b0f31 0x3e4238c08d0856)) (q (w 0x19be60583c28a3b 0x185c254851d08c6 0x682254c50902e2 0x36425c810b1816) (w 0x185c0838b890fd2 0x42e0b084a90f02 0x68623e849516bd 0x1fcc1be810b0fa9))) (q (q (w 0x1b405e87eb0122 0xcd4041410b8f86 0x10ac5c587af011a 0x1e643f38933171a) (w 0x1fcc30b8a03176e 0x1f54254810b0f02 0x1fac04887f306fa 0x1b63e1806d017a)) (q (w 0x20e0b583350239 0x11743fa82270fcd 0x18bc1a187e910e6 0x13443e187f31712) (w 0xd2405b813a8123 0x514019838301da 0xae4003804f0ece 0xc541968b8314c2)))) (q (q (q (w 0x1fa40aa811d0236 0x1f0c03680911712 0x2340588888817b 0x1f9c5c687af017a) (w 0x2f60d087c3176e 0x18745f580910f5d 0x1eba048c0bd0c2e 0x2e3423e808d0106)) (q (w 0x2f63f38b5f0856 0x1f543e1806d176e 0x2edc3f340918122 0x2463e180910c36) (w 0x118c3f3861b0cdd 0xbcc4a0811c8217 0x13dc11886df037e 0x56c09d813901ee))) (q (q (w 0x129405b83fd005e 0x25d41e083c5011a 0x1b45af842b1216 0x1f9c30d84610fd2) (w 0x1e040858a7b08c6 0xaba113c7c30122 0x1ebc13e86330312 0x196c5e882ff0be6)) (q (w 0x219c3f987f5011a 0x186c31f86cb0d8a 0x15343f685530fe2 0x46a118c5590f32) (w 0xf741d580a70022 0x18cc0c485150a22 0x1fd41068a108573 0xbfc32d811d0236))))) (q (q (q (q (w 0x29ec30d806d149a 0x150c3f785530fe2 0x42c3ea82270462 0x2443c084630fce) (w 0x1fc346410b8f86 0xbce13f862b0aee 0x1fcc085808d10cd 0x1fc453d861b05e6)) (q (w 0x8c42a687ed0aa6 0x1e0423187e7044e 0x1eba085c7c30122 0x118c036810b0572) (w 0x15643cc853714f6 0x1fb42a187ef09fa 0x2443c082270a9a 0x246048878102b6))) (q (q (w 0x1fca085c03101dd 0x1b2c36287d5141a 0x13cc27d84a50da2 0x1cf2118cb85044f) (w 0x15dc34684fb0cca 0x12cc39e42b98d96 0xeaa179c4fb09ea 0x143c25681911476)) (q (w 0x89c20785d70a22 0x18cc118878105e6 0xbce04887c302aa 0x89c196c3fd0781) (w 0x2443e1854302b6 0xbce17984fd0fde 0xbcc3c081550461 0x89a118c7c30122)))) (q (q (q (w 0xff43c0876702de 0x2fc41e08037006a 0x15841a587ee85e7 0x1f0c118834b8ab6) (w 0xa2c210808a8463 0x1e021bec0c3012e 0x14265c084a982b6 0x1cac20380330951)) (q (w 0x5f2254c4d10df6 0xff411384a905e6 0x140c1e083c503f6 0x1fb430c854d0a0e) (w 0xa4404887c30462 0x2fac0d042318b7a 0x2c7a118c23105e7 0x8942f244a98aee))) (q (q (w 0x175e27e85148a3b 0x472337c4af1175 0x1b40aa849b0686 0x106424a843a8d03) (w 0x2e0c279443b8c66 0x2d7c0aa87d508fa 0x1fa40ea843b017a 0x1fcc30b8b891716)) (q (w 0x2443e1806d0d02 0x1b9a05ec2310fe2 0x13ec02a84b3125a 0x20c08d876709e6) (w 0x11f41fe840302ce 0x1b45af842b0782 0x154c148809109a2 0x2f43c082310fe2)))))) (q (q (q (q (q (w 0x1fd2041c7e70c36 0x2dc36087d5167e 0x3e427d84a505da 0x1d9c0b784f30202) (w 0x11f41fe8403005e 0x154c5af83c1078a 0x20c3f987e70c36 0x8c43f880910f86)) (q (w 0x3e2041c0bd0f02 0x25d41e280b7005e 0x281420c87e90a12 0x10ee31a85530c7e) (w 0x1fa400385090959 0x10e420c841d0752 0x1fb4179863f10a2 0x20c21d87f317b2))) (q (q (w 0x1f0c04880bd0f02 0x1f9a041c2310fe2 0x20c04680b110ce 0x2f631589c48107) (w 0x1f9c3d7861d14c9 0x103c24c82268463 0x13d452687f285e7 0xbc45e885770faa)) (q (w 0x1fb43cc81010a26 0x14dc2ac800f1742 0xf0441a805d0a9a 0x47410683fd082a) (w 0x59c08d82f3044e 0x2e343c08b5f08fa 0x1f9c3d7861d00da 0x1f0c04880830462)))) (q (q (q (w 0xf4425787e88203 0x12941ec83eb088a 0xf42106c4f509f6 0x11143f484af096a) (w 0x18fc5ea84f3094a 0x1fd41a8838085e3 0x13cc3b384bf04a2 0xc5417883d900aa)) (q (w 0x11f40b3811b023a 0x1b45c6878116be 0x8c43f387af0c3a 0x1fc43e180910106) (w 0x1b2410641018202 0x1fcc17f865b0fea 0x1b408e811b067a 0x8c43d7861d0c7e))) (q (q (w 0x1f543e180910106 0x1ebc30e81a10202 0x4043ea816b0106 0x8363168b7a8203) (w 0x129422284b90fd1 0x9fc31f89d50463 0xbc2179c4950c3a 0x29421c811b07be)) (q (w 0x244080849500da 0x27400342f18f86 0x2e6c27a83110877 0x1fa420c84b9140a) (w 0x18b417887811702 0x1f5431f849509a2 0x1f0c048810105e6 0x13ca178c0830f5e))))) (q (q (q (q (w 0xbc43f98a4d17aa 0x1f0c04882f30faa 0x40424a80830f5e 0x11143f442f182aa) (w 0x196423d84a5095e 0x106c31f806d05fe 0x55424a82270e7a 0x24404187af0c3a)) (q (w 0x40417887f10f86 0x12c4334847a8107 0xfac1f686b88123 0x89e22880068203) (w 0x1a32178c07f0d29 0xf4c1eb84370c12 0x2943c042f38c5a 0x142602a811e8623))) (q (q (w 0x13ca340c3211225 0x1b7e24c86c982aa 0x1b9e13f83510581 0x4ea374c41f08a1) (w 0xd0c15046f58692 0x11f423f87f30df7 0x1cd62de89328e43 0x11f41a188550fe9)) (q (w 0x10940a48b5f151e 0x18fc5ce87f30c36 0x1ebc04187eb0f86 0x1cd43ea474b971a) (w 0x12843f347358e96 0x2fba192c3250e6a 0xcf4192474b8ac2 0x1f542de87f31582)))) (q (q (q (w 0x7b45968b12864b 0x1f5419487f50c9e 0x1d4e3e18b890fd2 0x193c3ea8b2d15f9) (w 0x1f0c5c487e90fea 0x21ec5f747538ea6 0x1ebc3ea833502a6 0x185c3a9865b05fe)) (q (w 0x1f0a3a9c7c3064a 0x1c5e04187eb0e2e 0x280c3cc82eb1455 0x1c5c53c88e1000e) (w 0x17cc3d7827d0c6a 0x1b1c3fa865b05fe 0x2e243f484190ea6 0x1b43ea83250c2e))) (q (q (w 0x1cd43f387c30c7e 0x19f40fc871a864b 0x2cb40198aaf0fe6 0xadc1a880ed0fea) (w 0xe0c1c38349069e 0x17c41418a4b062a 0x16f406f827d0bd6 0x1f9c31a814906f6)) (q (w 0x1fac1928a030e6a 0x144a141c7c30106 0x7442e585cf0752 0x193c1a486b70d7a) (w 0x196432d87f50706 0x19c430b8b830be6 0x18d40a4837b0c7e 0x280c3cc81870886))))))) (q (q (q (q (w 0x1fac19287350fce 0x21a15bc7c30106 0x17ae32780878d7e 0xadc3f988db172a) (w 0xdec06f8a4b062a 0x1f0c19286350292 0x1fac39a87e70506 0x2b5c53a47178106)) (q (w 0x1cd43f387c306a2 0x20c3f583250292 0x1afc53347538c16 0x12943a987f510b7) (w 0x2f2c5e3847d09ba 0x1cd43f386350292 0x1f0c04187eb064a 0x4623a9c60b0c0a))) (q (q (w 0x24ec3b38915009e 0xadc2f983150cee 0x1c5c3a987f30c2e 0x52431f806d0506) (w 0xc9439a87e714f2 0xa0e3e180830fd6 0xa0c003828b11c1 0x1f9c20c806d14f2)) (q (w 0x153428342838e6a 0x2fbc0ba81890fda 0x17942af8858856f 0x15cc33881d10bd2) (w 0x5f413886fd0e92 0x15a41fe876703f6 0x140c1e08adb0a0e 0x1f0c31f87ed0a9a)))) (q (q (q (w 0xdec2de80830fd6 0x1f9c31a8291064a 0x7460df84430e6a 0x6640d785230fdd) (w 0xbc3b3827103be 0xd2c10183c515b6 0x1fac3e1863f03a2 0x2fbc15b82830106)) (q (w 0x303434482b083a3 0x80c5e387ef086a 0x144c303860f09fa 0x280c3cc81890a22) (w 0x1fcc3f685770e96 0x18fc0e886170c32 0x1fac19281490f86 0x1cd43f386350106))) (q (q (w 0x7463e18bb50506 0x1f0c2bb84a1178d 0x91a101c6310cb2 0x7d40ee871b0332) (w 0xd241a7823902ea 0x2e0c1c183870536 0x1fcc18f865b0cba 0x1f9c2de834b0406)) (q (w 0xdec17a81490e6a 0x1fa417f865901be 0x20c3f5861d1712 0x7443d7827f064a) (w 0x80e0df87c30c7e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(19,1035923583082487959),(32,5645320752828106113089),(54,1491099),(63,1139548702219100210),(65,1843382),(67,1148557009711145135),(72,9408852908469007302810),(73,170160791926406762347115329441125254995992),(74,10268876934),(94,9445872513900143747260),(95,10268893316),(128,1153061706366836926),(133,184665178586120209),(148,1004423673317326988),(151,1122408),(160,8191210156570895892622),(166,14227513369),(185,77380587521253595594285201),(202,5192923329947593733634870962725032),(206,9445872513900143747292),(208,15101304948),(211,6862963507475801849988),(232,132503366443033),(234,15101206553),(245,4564057206446336809721012212007047),(247,73752887558569537844977832),(251,7969714099905612546133),(257,1085493416492867609),(262,140204712829121),(265,1153061708313141438),(275,74357129233564152391417988),(277,9076626847213997645974),(280,15101321334),(288,9002984002601856114836),(291,340319256851791316128275001053805719896081),(297,139102651064473),(308,132504104681649),(310,70124818809616195328876553),(322,1769946543018115123),(332,32988905898004),(336,9445872508951536042172),(337,4612235521360849805365),(340,846777897163456660),(345,633901773084789919550507647136),(348,626471413245761003031109501088),(350,16912228437),(354,8560320698775009263749),(361,855785096552431766),(365,101167217877125),(376,626471413061253009549421895730),(377,77380587498748243787522253),(383,67077994373173),(384,2324532976258006761516),(387,9298023808193998979227),(391,9076897086833086128283),(392,14295408664),(402,132503365484569),(403,106115557138606),(404,12953559214),(406,1712232),(419,1148553160883421371),(421,132506789388343),(429,12953575596),(430,140200686117036),(435,4949479939901214698630587385962646),(438,140200551833772),(446,968373436022988947),(481,8117544779664482795575),(484,4132561619849797025836),(534,6174711828),(540,990910679573102740),(541,117107988676740),(544,633901773527669423100053332116),(547,10134208599),(552,9076798002144061571207),(553,999917878962077846),(556,1035932930072174726),(568,10268876916),(572,1253525),(596,77380587606848379813331131),(598,972865490711011383),(609,16980336855),(615,628941247698974383220416757902),(618,7121289990348714901664),(644,8117490733720645353617),(649,1062977070777794724),(652,1071984270166614182),(654,77380144857966262831538351),(668,4280153591239049781284),(680,454892702174330888),(704,633898146676441616215547707565),(712,16980549657),(718,121506840191070),(736,123709622493270),(744,9445881522748464283831),(745,9335065929974743187604),(747,9003056070092773687460),(750,76473782561672966145056988),(757,1148557009375387823),(804,9224480053219892379774),(816,1245225),(823,76472860116370793573269658),(825,4612217506962407661618),(826,117106243641405),(829,1067421839351775324),(832,4612235521361185349677),(841,1153060608667254972),(843,73751596286481079238598804),(851,14966308950),(852,9335151509363249086651),(860,1153061708313116862),(861,125355601207437),(868,1013431976714764496),(877,3318039),(878,224854020571180),(879,1013431976446263501),(880,3318025),(881,8449455562006065258644),(882,1736796),(883,4686004455216075153430),(884,9076798003793396162695),(885,3186967),(887,2875671),(889,139104663273524),(890,999887088542466111),(892,3252517),(893,9445872508951536042165),(895,3186983),(897,3252519),(898,3285287),(900,3350823),(901,213858904293420),(902,216057927548972),(903,217707194990636),(904,2140065535520911245356),(905,222105241501740),(906,9003002018649968648340),(908,8560081976655522889765),(909,33852062992223840661471248),(910,9445881521099398504670),(911,1801471740409708595),(912,77380144817403622165553237),(913,106115355779217),(915,106115154387079),(916,3285329),(917,3318097),(919,3219805),(921,3318109),(922,132503365656601),(923,3219821),(924,1085491219885859020),(925,105015844151461),(926,132506252427473),(927,40546078805581219366122614084905140372),(928,14966243415),(929,3285359),(931,3285357),(933,132506789388313),(934,8523251547150365327510),(935,77380587593326035388268757),(938,4280131071041755062313),(939,604183654732200676539210301577),(940,57181383073833),(941,563017031214735420),(1039,138553766936681),(1047,9076653869361651949718),(1048,846777897163497605),(1049,69827377741886),(1050,108313439240333),(1051,391843406298685460),(1052,8560329705973257527462),(1053,15101321420),(1054,51682885394454),(1055,531458844581601302),(1056,9445881522748330311893),(1057,9408839395470833500310),(1058,140202162692249),(1059,572025879938170940),(1060,846776246486589580),(1061,9445872512251077689564),(1062,8302007711854148894856),(1063,9408979022452780179644),(1064,8117540287063797440665),(1065,5192841610185201675368160293453888),(1066,9408979020803512697013),(1067,140200551858348),(1069,77078356160951921304854709),(1070,1148519072331514006),(1071,1148519072331612310),(1072,76473561187228334476247236),(1073,572025880072536158),(1074,8302034753247350358120),(1075,696340),(1076,572025880072536126),(1077,9445881522748867313852),(1078,572024229194113079),(1079,770135),(1080,69822771754588833749991559),(1081,9408979022453115945148),(1082,69827377872958),(1083,9113790554088039424148),(1084,869296994543583401),(1087,42041906573270440252408935167459459104),(1088,69827176415294),(1089,1130508518354239582),(1090,1098981675520925843),(1091,9445872513898734166197),(1092,14228029460),(1093,9408695262688423854230),(1094,7010591510957722353799),(1095,8560329705973257527465),(1096,1153060609606779061),(1097,77380587606836832189685934),(1098,972861642219094152),(1099,9445777893769492619361),(1100,84122639433780),(1101,1139529467276443796),(1102,7859159753297566802068),(1104,9445872508950931939516),(1105,1153060609002676412),(1107,959382181297438867),(1108,945856537129287827),(1109,117110270509203),(1110,1139511873076895892),(1111,7010591510958125162646),(1112,1139527816062623925),(1114,1153060607593250925),(1115,77380587593335931865440464),(1116,950360688727212182),(1117,9335052421375286984858),(1118,77380587521269540660576461),(1119,1153060609606820021),(1120,999919524538138766),(1121,9445872513899808129203),(1122,572022031446245479),(1123,77380587593332631719485609),(1124,7932928714643804045462),(1125,100615582834820),(1126,9445872482560236716185),(1127,73752924578172770226176133),(1128,508942496047562769),(1129,74357940935341591244529842),(1130,9445881522749001547998),(1131,684626310949175305),(1132,623995533130310267332200071364),(1133,139100905971886),(1134,9408947493956987895987),(1135,8523620439),(1137,9335097462319832735908),(1138,531458844581601318),(1139,7674768860557446594696),(1140,571992890495377446),(1141,16980091054),(1142,1966177),(1143,626464158473250091408106291333),(1144,77380144857964065217847501),(1145,628940642424331266672850813070),(1146,7748447747163028619411),(1147,74357940746170613403664532),(1148,75566940623001156505264311),(1149,74357940935341590908985527),(1150,100617327853740),(1151,1139511873076895877),(1152,8523595863),(1153,743157713747722260),(1154,15435890726),(1155,6778429481),(1156,9445818439364708327584),(1158,62128917282848),(1159,9445818464106941382829),(1160,140204578291884),(1162,1318928),(1163,83015275585544),(1164,609123930094064865851774017544),(1165,508960090515308561),(1166,9445602263833815408807),(1167,9445602263833211363488),(1168,633901471333153050184327233708),(1169,1153061708312993982),(1170,999903583431557270),(1171,201764276387884),(1172,8560081976655523119113),(1173,83015275585556),(1175,125358554259621),(1176,9002857885867559002276),(1177,106110388969497),(1178,1040433780048076967),(1179,1076465322825826422),(1180,9003042533452281192621),(1182,7584153697),(1183,6979657753),(1184,12685058222),(1185,9261364506677514371220),(1186,1126021967399051474),(1187,140202498285778),(1188,9002839869819446468756),(1189,92918531629193),(1190,8117414157133011886213),(1191,756683904920002569),(1192,9335097462319832473764),(1193,7121289990349184696480),(1194,13826097307),(1195,9224227824150620070042),(1196,9445881522749001547966),(1197,9002880403865561612436),(1198,9408965512754617893047),(1199,990895282853150867),(1200,7674638263316085088398),(1201,8117414157133011886214),(1202,72845455256526777146785932),(1203,8449599696438547349637),(1204,9371909852130196578344),(1205,75566940623001156706558099),(1206,10134405207),(1207,77078097784923955066978502),(1208,936832844864536709),(1210,5838921750),(1211,9076811516241478590614),(1212,4612235521361185251373),(1213,77078097870495644441305241),(1215,1013422079700615318),(1216,68010194893611054185111712),(1217,468400752277372953),(1219,140202833862860),(1220,62129386496017),(1221,8191286718315256610970),(1222,572024230469492830),(1223,8117414164280642797713),(1224,9076811514592278274246),(1225,9445881521099733999806),(1226,9076694401758298259591),(1227,1144046262788087982),(1228,9076870068535266418854),(1229,77380144799408473029337248),(1230,77380587633871627382128813),(1231,9076626847213796245527),(1232,1153061708514320574),(1233,62129386627089),(1234,53332622442513),(1235,1153027620096901265),(1236,8781474434586324025489),(1237,6912925718),(1238,9335137974922451017888),(1239,9076838516946374115503),(1241,69827377725500),(1242,121504558719036),(1243,604180029024783576820607852604),(1244,9335178535359395406012),(1245,1031425481885761669),(1246,1126004373065261234),(1247,846777897163235461),(1248,990895284665188500),(1249,16913170549),(1251,9076843046387410083975),(1252,7969952822025031950489),(1253,1022418282630906004),(1254,968391031027835033),(1255,9408852906269715513494),(1256,8892371100950437871782),(1257,57179973689361),(1259,131956697014313),(1260,74355727132375417770549383),(1261,8523224525002509566087),(1262,77380587570812985120686244),(1263,9372026932528314458153),(1264,8191210148874247389329),(1266,8449437547608159715461),(1267,9076874545743393079471),(1268,77380661434325732129390767),(1269,8523251547150365401238),(1270,9408852906269715611798),(1271,572019282331623472),(1272,9408965512753543889007),(1273,74357940935336641697374386),(1274,8191183131675536392342),(1275,77378373727311667563593878),(1276,9408668240540769550486),(1277,56631627538470),(1278,72846082535912671599321248),(1279,77380661434328480975610037),(1280,4361173682034490242070852326752391),(1281,335897),(1282,76473561115161943271424148),(1283,139101174472878),(1284,869295895434543254),(1285,77380661402831873436532908),(1287,140200014946457),(1288,9445881516150925017260),(1289,9445881518899099713708),(1290,6912983127),(1291,633901773896676373164203933900),(1292,633901773527669425848832401556),(1293,522450545815232532),(1294,73752924434039987212812435),(1295,9408668240540568223894),(1296,117108257235078),(1297,77380661380311127192035504),(1298,77380661380311127124476073),(1299,8855473082259450224692),(1300,508942496181780497),(1302,1080989266974941236),(1303,139653278580841),(1304,1080989269122424916),(1305,131956831232101),(1306,63777626210742464689619076),(1307,16913301621),(1308,77380144799411771899838671),(1310,15302295669),(1311,348491185633614272747359012979740235178194),(1312,9408924972107674493094),(1313,3837138962656105013265),(1314,4169432557562009690129),(1315,454896551270432809),(1316,77378373727311667630825632),(1319,62129387085832),(1320,90717494771813),(1321,9445881522749001416894),(1322,22542136057876),(1323,495453140528062505),(1324,12147925126),(1325,4648863265240792809516),(1326,1126004373065261237),(1327,508942496047636512),(1328,14429888659),(1329,141304224292990),(1330,10000171093),(1332,106115690905654),(1333,9002880406064719110308),(1334,7382827111),(1335,9445872510600199241915),(1336,7674777876553801015436),(1337,9335065929974743072916),(1338,1139548160517644476),(1339,9445746397716005126337),(1340,117110136283270),(1342,77380587633871627382005948),(1345,57179973689369),(1346,9408979023552426025150),(1347,9445881489759759892640),(1348,6494033124651959386247),(1349,67708037221178442230464662),(1352,73752887702699021316554893),(1353,68916889244808477129744544),(1354,1376361),(1355,563013731270271035),(1356,4949472510447700955404735215829140),(1357,138553766846568),(1358,572024230804594735),(1359,604172774547398091968487817364),(1360,1148550409084174512),(1363,37480832969650263864754220),(1364,1139516820879220884),(1365,9408979023553701462238),(1366,9445881522749001416887),(1367,9408979020803647135934),(1368,118209782145156),(1369,1376264),(1370,348491185430730741382270250912280632098960),(1372,59380608049188),(1373,468396903785332761),(1374,9334867750697800335508),(1375,1139516820879220900),(1376,141295566585920),(1377,968378385771675814),(1378,626471412212576677524416004248),(1379,9445872510600199241907),(1380,77380587498732848476881044),(1381,69825297129531),(1382,1157494381789184064),(1383,134702322122836),(1384,9335151479123860553876),(1385,9003002018100078477460),(1386,6980165670),(1388,108312969494662),(1389,57181114408977),(1390,74357461157846294518423702),(1391,15301156889),(1392,5172638446277916354218360879710398),(1393,1085487370991157393),(1394,74357461157846294518218887),(1396,990895282853199893),(1397,860257356004376670),(1398,117661771554950),(1399,105557277409312),(1400,77380661434359820882526415),(1401,74357830281905342680260774),(1402,1085469776657350801),(1403,8892262985418631422092),(1404,118207634620548),(1405,9076653868811560337447),(1407,1837530228068237358),(1408,563003286044188704),(1409,9445881522747860328621),(1410,1819489987478298665),(1411,74357830281905344559374511),(1412,1148557009375109293),(1413,77380661420849020725026988),(1414,9076798001594171441302),(1415,4989928379747691908088833499234312),(1418,609136020865042665328319053961),(1419,9445602264933595480209),(1420,42540427923887284501318277863484997820),(1421,7674638256168252850309),(1422,628911021011335287843219472416),(1424,77380587633871627650302125),(1425,633901773896676373711140855982),(1427,633902378211985201893505482950),(1428,77380661402831873436410028),(1431,57181517307945),(1432,1148536114828992693),(1434,77078245480477032680317118),(1435,9261364504478491115668),(1436,609136625549340423124380074134),(1437,4949472500775113761823840770670740),(1438,1080989266169634856),(1440,633902378359595187678180262094),(1441,118211661054084),(1442,8117490733720645304465),(1443,9445881522748665798861),(1444,7674638264415596716172),(1445,8892267488468502978700),(1446,9445881521099734130863),(1447,9002970475858109022382),(1448,6493974569610130817159),(1449,1144046262788169902),(1450,130299913371749),(1451,7010591510958125006983),(1452,9408979023553499766974),(1453,311994743918506125906139250727),(1454,62128917299232),(1455,14228029532),(1456,130307430326404),(1457,609131789255658050814481842329),(1458,4169450606599229276177),(1459,126455112343592),(1461,76473782561666368001245357),(1462,73753367372096930460377261),(1463,131952670482472),(1464,9003074085041173471396),(1465,100615448576132),(1466,12282159236),(1467,74356907868130567932797063),(1468,609123930094064865856539369559),(1470,797199263834407016),(1471,9445872506202488479932),(1473,1004420922792747063),(1474,132506252353561),(1476,5838921753),(1477,138553766871153),(1478,5704687641),(1479,604186376475677435718452682900),(1481,75566940623003906559590578),(1483,572025880072585266),(1485,9003002018649834406021),(1486,8389402709),(1487,4949452701291341524531943656554630),(1489,14362263574),(1491,9445881516150320775343),(1492,8818543570815791923350),(1493,17046446167),(1494,14362337377),(1496,633900867054665642106090864690),(1497,8302025742199402438809),(1500,9076798001593970114695),(1501,925793),(1502,9445872513900345000129),(1505,1153045214564942040),(1506,10268893302),(1507,5132068673496882697502474499448864),(1508,884837),(1509,16980517101),(1510,626473226745224929853475053600),(1514,1712241),(1515,8302034753247350751377),(1516,8389533797),(1518,141304359002209),(1519,1139543212782297220),(1520,1085491219885859022),(1521,8043469540002237915177),(1523,14832009301),(1524,1153060608667254977),(1525,15101304949),(1526,7121258448107148050529),(1527,1376281),(1528,335880),(1529,7969714099905612644393),(1530,1376393),(1531,335889),(1532,1179689),(1533,1067452079008948356),(1534,69826908135527),(1535,126451756941416),(1538,125906229436441),(1539,8191210140627440353415),(1542,77379812505759683604963425),(1543,562982942461566996),(1545,7969952794534355320968),(1546,972861642084778007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730443,get4 s2730443 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730443 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91c2e7819903b9 0x193c38d86b70d7a 0xd3c11c817502f6 0xe1c14d87f50692) (w 0x196c32e8b830706 0x9fc2de863f063e 0x6fc32c861d0f86 0x18b42508bcc848f)) (q (w 0x80c3f682470fe6 0xbd40a487350fce 0xbfc32c80df06f6 0x1fac30e8b890fd2) (w 0x7443d783250106 0x1fac4768bef0f86 0x16b42f041d18106 0x33406180068407))) (q (q (w 0x147c0bd8b5a8187 0x17cc283865d15aa 0x2f6430b853b172e 0x3363e1827f0c7e) (w 0xd24123c0930fa9 0x12945d886bd0d8e 0x9fc0e880830fd6 0x168c32685010cb2)) (q (w 0x2f643f880cd0fde 0xbfc32d87f50c7e 0x1fa2066c7c30c2e 0xade2228283908a) (w 0x10940e88781019a 0xbfc32d87f50c7e 0x12843f987c30c2e 0x74415b8780819b)))) (q (q (q (w 0x233a15bc7c30c7e 0x193c22a80c30152 0x30e318845f0832 0x1fac1a48369048d) (w 0x7443e1863f0106 0xaec29242478c2e 0x168c3ea87ef0126 0x1adc35e86c70b26)) (q (w 0x1f0c31f80830fd6 0x24e252861703a2 0x2dc123814f0275 0x129406187e912ea) (w 0x7443c0806d056e 0xbfc32d87f5084a 0x12843f987c30c2e 0x1a061c0cd0fda))) (q (q (w 0x117c3e183a9095a 0x1e044e6806d06fa 0x32407c40cd83a2 0xeb2064c1d10f02) (w 0x90406680c9001a 0x117c064c419139a 0x111426e87e90286 0x1f0c31f80830fd6)) (q (w 0x18d40e887810156 0x2ac31a80c8856f 0x1e02064c1d10f02 0x1d9a15dc1d102ae) (w 0x50c27082bb0802 0x32604187eb0192 0xc960e8814f0f01 0x104003841d11e9))))) (q (q (q (q (w 0x3e41b4801b0faa 0x2dc192813b0272 0x1fa446f89750fea 0x20c3f5806d0192) (w 0x12940e887810156 0x1e62064c7c3056e 0x3dc3b382ef17ee 0x7443c0801b00be)) (q (w 0x1445fc87988037 0x63407b801905de 0x23d400d80070082 0xddc1b787d503e2) (w 0x2dc09d813917da 0x237c4ba83250fea 0x117c21784330fd2 0x2ac15b84a50192))) (q (q (w 0x1fac03680c30f5e 0x7443c087c30106 0x114003404188fa 0x10437240c3807e) (w 0x2874061404188fa 0xbbc0c4863303ca 0xa240d381e086fb 0xabc10080c3058a)) (q (w 0x1b8c1be8a1d1396 0x18d42a687ed0312 0xbbc5ce87e70156 0x7443c080830fd6) (w 0x69e54a85370fe6 0x19400d81b90a59 0x129409c864d0b46 0x237c22280b70fea)))) (q (q (q (w 0x33427e87e912ea 0x1e6459782bb0fde 0x1fc41a580ab00da 0xf0420087671776) (w 0x7443c087c30c7e 0xdf200dc0830fd6 0x10043b3801b04e2 0x2eec3f8834b0782)) (q (w 0x7443c087c30156 0x1faa00dc0830fd6 0x6e604180cd973a 0xf041a784d70705) (w 0x19741e1870b0faa 0xc54308867f10a2 0x5f415482af0dee 0xa4402081bf05de))) (q (q (w 0x18d40e887810156 0x140c2b7850702ea 0x1f0c15b801b0fda 0x1f9c04187eb0c2e) (w 0x1bd41c2417d8372 0xc944ba81c7016e 0xf043f483c509ae 0x3241e1845f0faa)) (q (w 0xadc252817d0f32 0x1040e8878100da 0x20c3f587c30a0e 0x6e43f3801b0fda) (w 0x71c1c340c98c2e 0x1fac1e083c509b2 0xbbc3ea87990106 0x9f415882af066a)))))) (q (q (q (q (q (w 0x5d406486730cf2 0x1f0c31f85070a06 0x7443c080ab0c2e 0x1f9c00d87ed0c6a) (w 0x6e3f981a70372 0x2e743f381d10621 0x32604187eb0fe6 0x3e405b89750505)) (q (w 0xbc20087670576 0x7443c083c50782 0x2e5c3fa8b9d0fce 0x18fc04187eb04fe) (w 0x185c3e1801b0f5e 0x4ea064c0c90fe6 0x2dc25282bb048e 0x10044ba84450ece))) (q (q (w 0x32422f83c10fd2 0x1e040368b970fea 0x1f9c13f861703a2 0x18fc00d87af173a) (w 0x20c3f587f30f86 0x1af422286a68193 0x239416183490126 0x19342d1852d0332)) (q (w 0x196432d84fd0fea 0xbfc3f887ef0fda 0x185c5dd85430a9a 0x6c3d78b9d04fe) (w 0x1fac3f987c30c7e 0x6e06485370106 0xddc47584790239 0x1e04036814f0276)))) (q (q (q (w 0x1fd400d804103a2 0x12944ba80b711be 0x1fac3e1863f088a 0x14ec28140938106) (w 0x5f62b48bc88193 0x1afc34985eb11d5 0x24c3f4801b0082 0x10ac0a78ae8834f)) (q (w 0x1040e8878100da 0x10431682f08373 0x91e3e1827f0036 0x5f412381b90fcd) (w 0x7d438d41b98c32 0xa6c483814b048f 0x23ac10a83830702 0x20c3f582ff0cbe))) (q (q (w 0xd442de827f0036 0x18640be81a70fea 0x6e60dc83150f86 0x6e43ea8ac117d1) (w 0x6c33880410b7a 0x152449e417d82fa 0x20c3f5817d0fe2 0x28c0a7811c82fb)) (q (w 0x7443c0806d0686 0x5f43d7801b0082 0x2ac22f871482fb 0x5f60be87ec8373) (w 0x215456081431639 0x2341a18721023a 0x6e43f38b5f0856 0x20c3f5806d0522))))) (q (q (q (q (w 0x19c402081d10f02 0x5f431580930fd2 0x1f0c31f87f10036 0x85c0e0824680db) (w 0xd44474814b0702 0xc54560829b178e 0x1fd434a868d0cbe 0x9fc0d382ff00fe)) (q (w 0x20c3f5806d0f5e 0x18ac33880410f86 0x6c0be87f10aee 0x1f9c0dc87ae80db) (w 0x7443c0861b0c3a 0x18ac04987e90082 0x1b200dc01b02fa 0x20c3f5801b1776))) (q (q (w 0x10605588888037 0x2eec3f885770579 0x1fe0b1876680db 0x1cea041c3c10802) (w 0x78c16c82d3051a 0x1e640d682e903c2 0x6c2a185590fde 0x5f604181f68127)) (q (w 0x69e31880a50879 0x183428741b98832 0x6e40be87e68383 0x6c32b80cf0126) (w 0x1fac0b381f683a3 0x33c0dc87e703a2 0x18ac3f941d18036 0x3f20fbcb9d0a1e)))) (q (q (q (w 0x2c003424794ca 0x183c147801f0a2a 0x6c16b82d30bfa 0xade1748ab28507) (w 0xa3c16c42bb8036 0x1fbc3cc81ad0186 0xbc600d85430ab2 0x108416c81ad1629)) (q (w 0x33c32b80c3051e 0xbc41e243118036 0x195c0e8802f019e 0x74401782b70036) (w 0x2fec28741d18036 0xade2fd860d0a2a 0xc9600d82e917e9 0x10ac225808d1829))) (q (q (w 0x1f9a1a5c63d0c3a 0x1ebc192834b034e 0x7443f4801b05c6 0x2a460a844a834f) (w 0xd2c3f381a7056e 0xba43d7863d064a 0x7443f4801b05c6 0x145404689028153)) (q (w 0x9f42fe860f01fa 0x19441ba885f0506 0x112c46f80b70fea 0x1fa431e80a90036) (w 0x283c3fa41a783a2 0x1114141c01b094e 0x1fa431e81a70f5e 0x25b20d3c7eb03a2))))))) (q (q (q (q (q (q (w 0x2a442682b78c7a 0x7460d381d10fd2 0x69c0ad847101f5 0x23402041a78152) (w 0xc9632a87ee8083 0x69c06080c31565 0x30600d81d1005e 0x7020d3c1ad03c1)) (q (w 0xab44e484390d16 0x1f9c3d782870156 0x185c30d861d0fe6 0x2a400d80c10c2a) (w 0xf1401782468153 0x5bc3b340c18c36 0x3043f341c181fe 0x33c05485370372))) (q (q (w 0x11451a41b98036 0x6c21e80fd083a 0xf04201876683a3 0x3fc5dd87eb02de) (w 0x1f9c0e880990186 0x7043f540998182 0xf145dd802f006a 0x26629b80990f32)) (q (w 0xbc01a807f01fd 0x1fc42b08799078a 0x25b405485370132 0x2660dc87e90c7a) (w 0x1fa4054c63d0895 0x6c060c0b7019e 0x7065dd87ea8373 0x2e740e8c1670fd5)))) (q (q (q (w 0x299407d42478fe6 0x18c43f381b9048e 0x26604c86150c56 0x5f65f8802f02f9) (w 0xe02123c37505b9 0x55c609434b8692 0x2fc401780350ece 0x6c04c82e90f32)) (q (w 0x2340a78bf2869f 0x1e641a787e70856 0xb8c3d7861d05d2 0x6c060801b0132) (w 0x6c1b6874c8133 0x7de10581f6869f 0x7dc289857b11d9 0x1fca0fbc4fd069e))) (q (q (w 0x2e74164844d155e 0x1fc42d1852d0a56 0x6e400d81f71776 0x13f431c87f50c6e) (w 0x117c3f3863b0fde 0x18f43f484610fd6 0x156c47641f78132 0x1fbc23087eb03ee)) (q (w 0x26431e863b0fd2 0x12ac37780ba83ef 0x1fa40548445069f 0x1fc45dd87eb08c2) (w 0x37c00d82b50ab6 0xad41a743518d32 0xd3e22584450036 0x1fa40fb869901be))))) (q (q (q (q (w 0xdf604c87eb08c2 0xd1c2bd81b303e1 0x18c42d1850f0a5a 0x19545dd84650fe2) (w 0x7dc1a884fd0036 0x110c1be84d10132 0x18ac43043c3894a 0x2e745dd87f30fe2)) (q (w 0x10be04c845f0fce 0x10bc3f483c30889 0x2640fb835109fa 0x1b43f3435186fa) (w 0x237c3f4845f00db 0xdf61a887f50132 0x56c1e1c08d01ed 0x186c1e2802f0856))) (q (q (w 0xbc61788092885f 0x1fac23187e7085e 0x19540dc809906fa 0xdf627e850f0036) (w 0x48c08d8671060d 0x1bb423e872f0906 0x1fac23180bb16be 0x6c15a88df0896)) (q (w 0xc1e3d7861d01be 0x118422f806d0fd5 0x64c00783070fd2 0x3c417382e305d2) (w 0x143c105837d01e6 0x7dc04c801b0a2a 0x1b61a887f509fa 0x1f9c04c84610199)))) (q (q (q (w 0x1b431587f30c62 0x24c07a82f0819b 0x16f401a84068127 0xb9c17486d30f32) (w 0xbc1fe80f709ee 0x1ca404983c50782 0x23425280bb0de2 0x10ac0d0844b088a)) (q (w 0x1fa446f87eb02ce 0x18ac31887e7019a 0x37c15a806d0c2a 0x19540fb81b90132) (w 0x1b61a887f50036 0x1bb4338872f0905 0x129427b80bb0da6 0x2d7c225844508fa))) (q (q (w 0x11842318bd50fd2 0x2eec3d787eb0c3a 0xad407982e705c6 0x24e3f880df0036) (w 0x1d9c215816f0785 0xf143f580cd806a 0x1faa0d0c61b1776 0xc1e231845f175a)) (q (w 0xc1c3f3812f0341 0x15743f887990126 0x1fd403685370ab6 0x7dc0dc809906a2) (w 0x5941a48aee80db 0x6c07b82d30286 0xd4636582a08343 0xc7c26c87f30fd6)))))) (q (q (q (q (q (w 0x11f41c08385062a 0x9f432b82dc86fb 0x1a7422285f30fd2 0xf0e00d83490d3e) (w 0xdf4217c2e30f5d 0x1c1a1bec01b0342 0x67c01cc0390dc2 0x6c15a81c500de)) (q (w 0xdf417387d480df 0xf0c037801b0342 0xf040468199043e 0x2d7c21585230a3e) (w 0x150c06f83c5005e 0x2ff43f8861b084a 0x11841a787e8838b 0x1a321bec0df09a2))) (q (q (w 0x18ac33185770d7e 0x24f43f987f10867 0xdf43f5443d973a 0x1fd45af847d087a) (w 0x150c212861b038a 0x147c10f859e838b 0x1bc45dd87430a46 0x6c15a844b0176)) (q (w 0x1fa446f854301be 0x1f9c231845f0fd6 0x19444ae41c5838a 0x6e40e2809886fb) (w 0x1b603687ef03ee 0x66404cc1ad1209 0x241c42e879903ef 0x1fd414180b70f5e)))) (q (q (q (w 0x152446f84450896 0x1b43f6801b0c7a 0x1fd42d1897a8507 0x6c32a84a5094e) (w 0x1fc4226c7ef088a 0x66442e44658c7a 0x112c56a87f5016e 0x14ec31e801b11be)) (q (w 0x1fb4141846588ca 0x241c3cc428380da 0xb8c17487af08e3 0x1fb400d828308f3) (w 0x11e400d428380da 0x11b424f83d08957 0x115422b83f10872 0x6c32b80cf0832))) (q (q (w 0x11b614187e908be 0x17f407f859d086d 0x11b451089950042 0x106422a8457094a) (w 0x6c067865708be 0x1fb414187e90956 0xd8c169445780da 0x12b645687ae88db)) (q (w 0x2e74483808d0fe6 0x1f9c30c801b0856 0x149404c87988a4b 0x2660cc854d0036) (w 0x5d40ed82390341 0x30c2158507011a 0x2643cc82d9051e 0x1f9c30c801b0a4a))))) (q (q (q (q (w 0x33c32b84570a9a 0xa0c3f484ab0036 0x1fb204cc06d0fda 0x3fa0d0c06d0a9a) (w 0x2640e842838372 0xf14017828288af 0x3da141c1a108ae 0x115c0dc802f14ca)) (q (w 0x118c3f3854d078a 0x1fb430c80990fd6 0x11c204cc28300da 0x1fb400d809905d2) (w 0x18b421b409980da 0x1b0442042838926 0x6b416c44578926 0x2ac31a82ae88e3))) (q (q (w 0x2504060822a8a4b 0x5d415482af0bea 0x1fb430c80410a0e 0x1ebc171828700da) (w 0x1060d0801b0132 0x11f45f588470fe5 0x23dc3018bb3140a 0xc5446589f90fea)) (q (w 0x14944a482ad002e 0xa1c02080ab0c6a 0x5407e406d8036 0xc440244099801a) (w 0x26407e80fb02de 0x68600d8041019e 0x195c00f802116c5 0x149613e829c8623)))) (q (q (q (w 0x7422b7c12f01f9 0x4bc07f81d191be 0x15be052856e8b3b 0xe1c0a18bd509f5) (w 0x26cc12687eb08fa 0x1b4c3cc831f1776 0x15bc17182e90f5e 0xdec2de86710036)) (q (w 0x2132183c3070d32 0x2eec1e287eb005e 0x118c0e0456f8aa6 0x13ca2b7c56f0b9f) (w 0x2f5407c8435130e 0x1fac3b3846302de 0xaec5dd802f006a 0x1fd42b782e90f32))) (q (q (w 0x154c1d1801b060e 0x4bc07f416f8082 0xc1c0b881c0860f 0x5bc3ea82e70aa6) (w 0x2e2a0b7c5cf0036 0x5bc3f6861f0ce2 0x1bc1a582d282df 0x148c1e08199043e)) (q (w 0x1fbc1e2863b0a3e 0x37c00d85370abe 0x7de0fb801a8383 0x7741a482390701) (w 0x141c0ba81f705a6 0x1e640e0854d0036 0x187c0b787f1120e 0x118c03641c18956)))))))) (q (q (q (q (q (q (q (w 0x195c3f484650fd6 0x1ebc055863511ee 0x5bc00d87d50382 0xfc510406d8956) (w 0x118c0b880fb01fe 0x6c3938a2081ff 0x50c4d287668383 0x70407e80fb008e)) (q (w 0x117c20c8455094a 0x1fac23287e90cae 0x12ac0b7801b01fe 0xc1c0b2806c808f) (w 0x11c3cc84ab0a9e 0x11943f4406d80da 0x3fe231845f0fd6 0x1b6255816f00da))) (q (q (w 0x3ec188816d0091 0x1eba024c09901fa 0x1e6402480ab120e 0x3fc00d8041008e) (w 0x2272023c16f0956 0x6c18f87af1132 0x27f2024c315084a 0x1fa207fc01b02e2)) (q (w 0x3fc3f58465008e 0x1b418a80490faa 0x11e255816f0fe2 0x147c1e0821b00dd) (w 0xc1c0a183870a46 0x1fbc31d81c5078a 0x12406f85370ab6 0x5bc3f880470fda)))) (q (q (q (w 0x1ebc29282d680db 0xe0c04680ab0692 0x6c1e2802f01fa 0x18f40e2844c80df) (w 0x118c22f87eb0fd2 0x5bc3f880470fda 0xc1c0a1806e81fb 0x12430b82f101fa)) (q (w 0x7142ce404980da 0x1fd43f487ef0a86 0x18dc32886570caa 0x6c02387ed0092) (w 0x1d9c20083c0808f 0xc1c0b8816d0fd6 0xbc2023c0470faa 0x6c29b8543064a))) (q (q (w 0x12407e80468093 0x1fac25284f2808f 0x237c22281d108fa 0x195c3fa87e91366) (w 0x1b600d86370ca2 0xe043f7834915c9 0x71c13e85ef0a46 0x288414c829d0386)) (q (w 0x1ebc18f8623011a 0x1e642ac82bb05c6 0x11c17387d505d2 0xc7c03680f90036) (w 0x55c1e083fd005e 0x156415d80350ece 0xb8c3d782e90f32 0x11c00d82e70faa))))) (q (q (q (q (w 0x2a5c582838680db 0x2ec26984d70db6 0x1fa431e80a9088a 0x1b4231845f0fd6) (w 0x188c18f85590782 0xba43ea87af0f32 0xad402382e705c6 0x294a023c0df0036)) (q (w 0x1fd4328837517ba 0x6c22288df094a 0x117c3f587e90c7a 0xf744c3406d88c6) (w 0x198c36088410d6e 0x18e4118406f8926 0x1b40ad886481f3 0x11c3f980f90926))) (q (q (w 0xdb4328806e80db 0x1b044398841041e 0x6c249806d0fea 0x11c3f9862d0082) (w 0x130443787e880db 0x12941fb83dd07a2 0x10452986b50d1a 0x1be331801b0ca2)) (q (w 0x11c3f9862d17ba 0x1b43f5801b06ea 0x3e602387f30942 0x1fd446f82530fd1) (w 0x1fcc03687eb01f2 0x1b60248047808e 0x11c03682e91529 0xadc3f440478036)))) (q (q (q (w 0x6c060804680db 0xa3411981f0808f 0x6b40c282d905a6 0x20c07b40f98036) (w 0xf14017842b011a 0x12402387e70c36 0x3f623e86948107 0x3fe00d88cb0105)) (q (w 0x1241e2802f0199 0x12602387e70c36 0x3fc3f5801b1196 0xa3c06181e0819b) (w 0x6b429682d901f2 0x195446580cd0f32 0x1faa061c4fd0036 0x3e65dd80cd8092))) (q (q (w 0x5c0d380490f31 0x6c02080c3001a 0x12404187ea8093 0x2e8a024c01b0182) (w 0xaba041c0b7019e 0x3ea060c2870c66 0x1fa061c63b038a 0xd243ea83850496)) (q (w 0x30c169814302ca 0x10ac291808d0332 0x186c00d8545178a 0x1fe31d80470fce) (w 0x234041814f0185 0x1f9c30d801b0856 0x1243f7863b008e 0x67c20180388093)))))) (q (q (q (q (q (w 0x147c29183c10b2e 0x1fc43f7863b078a 0xad40df85610aba 0x12429b80df0036) (w 0x2eec5e280cc8073 0x1fc3f7855b0fe2 0x20e02480390f32 0x18f43f480cf01f1)) (q (w 0x1fbc2ad87f10106 0x12401c879900fe 0x68403640398036 0xebc00a80010132) (w 0x12602080470072 0x2a405b816701ed 0x3402484610fd2 0x11c01c83af002a))) (q (q (w 0x9c43b340498082 0x2eec0ed84010fe2 0x1b62a681f70782 0x1fe328859312b1) (w 0x24bc483806d0f31 0xe41d7800d0fda 0x1243f58041008e 0xabc31782bc80db)) (q (w 0x1fac03687af050e 0xebc49780150092 0x1f9c020801b0072 0x6c23c8039808e) (w 0x1b625d8af08093 0x11843f480bb0151 0x11f406f82b50572 0x1ebc3148167084e)))) (q (q (q (w 0x1f9c00d803905c6 0x1243f6862b008e 0x17cc18183808107 0x5dc14a82970e16) (w 0x1f5415a81a30392 0x10ac174879905ce 0xe417187af0c52 0x1bfc02387e70036)) (q (w 0x16642ba85c68133 0x18e4462809903ce 0xba43cc824d0092 0x6c01c82e70faa) (w 0x1bc1a2836c8133 0x2643fa86c110e6 0x1bac3a380830fe2 0x120c315872d0e62))) (q (q (w 0x1fac213847d0fe6 0x1ebc31480490fda 0x1f9c00d803905c6 0xf4c1e8406f808e) (w 0x27b44c084f3083e 0x10423089cf096e 0x1fa431e834e8107 0x11f406f87f50106)) (q (w 0x18a40dc8167084e 0x1ebc3f580470fce 0x20e01c801b05c6 0x1c3c0e487030345) (w 0xd3446282950d02 0x18e45cb865b06a6 0xad412683810106 0x18a421582e90f32))))) (q (q (q (q (w 0x1bc18f80470fce 0xb9c3ea82e30f5e 0x2ffa04cc01b0072 0x6e416e83c30caa) (w 0x18e40378b9704fa 0x6c17187af0c52 0xd2401c80470fce 0x7245f180068177)) (q (w 0x40c05d81990046 0x8c409d813f020e 0x1e6417387d50692 0xa540dc816705d2) (w 0x10ac31c806f172e 0xb8c3d786290fd6 0x11c3f3801b0072 0x8ec12183c88177))) (q (q (w 0xa0433e80bb0702 0x1e6431c8b970cb6 0x11c3f3862905d2 0x1ebc037831f0092) (w 0xe417387d505c6 0x1be04180990036 0x18a4213847d0879 0xe400d82e30f5e)) (q (w 0x1fb402387e700de 0x5f43cc40838092 0x237c3f480cf05d2 0xe400d80830fea) (w 0x26602387e700de 0x5c05dc2090325 0x156c18a85110246 0x15dc3f7838709fa)))) (q (q (q (w 0xf0404981c509b2 0x1f54020809901e6 0x10ac04682e905ce 0x1ebc314842708fa) (w 0x2e743f9862b05c6 0x33c31c80470fce 0x20c3fa88df0fd2 0x1bc01c80490fda)) (q (w 0x64c28840938036 0x13f42ad80530022 0x7141fe87ef00f6 0x18ac02080f50782) (w 0x237c3f480cf0c72 0x15dc11c80830fea 0x2e743f9824d0fe2 0x24c125876702c6))) (q (q (w 0xba43cc82e70faa 0x1f9c03780490fda 0x6c01c82e3008e 0x237c3f480cf02fa) (w 0x1e6403780830fea 0x1f9c00d803905d2 0xba43cc8559008e 0x11a201cc01b0072)) (q (w 0x148a020c03909a2 0x6640d687ef0a86 0x1a6c32440478036 0x147a024c4a50b26) (w 0x55409f406f8a86 0x14c41f983b9004a 0x1bc3f7855d0a5a 0x182c30785f30092))))))) (q (q (q (q (q (q (w 0x187400d82dd04fa 0x1c6a024c047094a 0xe141c18281063a 0xf0c01980e50be6) (w 0xf14462869b0b36 0x1fd43f7854300de 0x187400d86510caa 0x280c3cc8047016e)) (q (w 0x1c1a041c0390f02 0xcc0cf84070e56 0xf041e288c50b36 0xad42a1806f0a46) (w 0x1be01c87810036 0x14c4288857b132d 0x1fbc27e855d0a5a 0x1fd40f8818500de))) (q (q (w 0x1241ba837106d6 0x280c3cc80470106 0x6c31880410fd6 0x2dc2228b8d0fce) (w 0x1fa401c87810896 0x77c2af87f08083 0x6c0d682390b86 0xa4c33a85f28093)) (q (w 0x3940ba8049070e 0xf142838503005e 0x1f9c30e854d0782 0x1e6401c8781171a) (w 0xe0a037c44b120e 0xa742f980e10606 0x1c0438683170502 0x141c10f817b033e)))) (q (q (q (w 0x1fbc29d8ad50a3e 0x1043f6890700de 0x6c15a861d0896 0x1063f480390f02) (w 0x196434d837d0fe9 0x1be2c984a50036 0xc041c182fd0e21 0xd5a041c01b056a)) (q (w 0x67c12183850786 0x1c7c14287050e4a 0x6c15a808303d2 0xf12049c21f0332) (w 0x1bc2f9809301ca 0xe43c0851f0a46 0x112c2228543016e 0x91a037c0410fd2))) (q (q (w 0x1d2c45b40938ca2 0x1fac3f88b850d96 0x24c3fa84a7118a 0x148c05b85930332) (w 0x150c22584450a3e 0x185c30c87f30fda 0x1fa401c878100de 0x6c02087af050e)) (q (w 0xb641708bee80df 0x1ebc14380390f02 0x1bc3f786550082 0x2fba020c0b70036) (w 0x1e0400d8041035a 0x112c03787ef0072 0x19b44b540418fd2 0xe8c56c81f107a2))))) (q (q (q (q (w 0x6c288850f030a 0x23ec1e8406f8c62 0x1bc2bd857903e2 0x14b41d883b70b4e) (w 0x195c27e863113a2 0x6c0d6855f0832 0x141c138871880df 0xf1401780330ece)) (q (w 0x1bc3f686190a9a 0x1e6400d855f035a 0x26601c87811406 0x17942b986710da9) (w 0x324283856903f6 0x1b52061c7f10c32 0x1d2c60685e31796 0x167c34c80c30fda))) (q (q (w 0x1c0438487370ea2 0x164c10f83fd033e 0x147c29183c104e2 0x150c1e280330ece) (w 0x1fc43cc80990fde 0x11743f58bbb1406 0x1e041bd801b056a 0x302020c0410072)) (q (w 0x2fbc061c2e10312 0x6c5c687af019b 0xe43c0842b011a 0x33e02087e70c36) (w 0xe43c0859115a1 0xf12070c01b050e 0x1fcc339808301ce 0x7ec0ba821f01c2)))) (q (q (q (w 0x2b5406485070a3e 0x1ebc06787ed0a76 0x10ac0468b5f171a 0x1f9c01c87810c36) (w 0x1241c340838082 0xf143cc802f01ce 0x1fcc33c83c11406 0x141c281817501c2)) (q (w 0x2345af8b8d0f5e 0xe43c0861b0856 0x20c3f780410fce 0x3343f640498a9a) (w 0x1ebc215808d0092 0x1043f3861b171a 0x10601c87810036 0x1f5400d8c05157d))) (q (q (w 0x12601c87810082 0x1b3c0ea84a514ed 0x1e043f48469088a 0x225c3f740838072) (w 0x1fc456080990e96 0x19c422e87eb1776 0x2e343f38a030f32 0x1e0402487af0082)) (q (w 0x124c04140998072 0x2e343f3809908d2 0xe43c080490f5e 0x1982024c0410faa) (w 0x2dc50440838072 0x6c172844b008e 0x9b42a183c48133 0x1fc403785610fde)))))) (q (q (q (q (q (w 0x1fa422e87eb1776 0x1e641728099008e 0xe43c0801b0106 0x24a037c0410faa) (w 0x147c0cc859311ba 0x2344ad40cd8a46 0x10ac00d82df050e 0x1f9c5c687af0c66)) (q (w 0x1243f9861700de 0x1043ea80390f02 0x2e2c5288abe8093 0x2e3449987af0a92) (w 0x186401c87810036 0x1864283406f8fda 0x2dc06e8ba2819f 0x29e41af81b105a6))) (q (q (w 0x5d449882af064e 0x18d416f854d019e 0x1f9c3f6801b050e 0x4bc0ed40e180de) (w 0x3ce00d82e504de 0x2eec04c85c10fd5 0x241c3cc806f0fce 0x1043ea80e10f5e)) (q (w 0x3ca037c0490fda 0x153402380cf02ea 0x241c3cc806f0fe2 0x1243f680e10f5e) (w 0x532020c0410faa 0x1fa45dd87eb08ba 0xe43c080410c7a 0x76c1318766808f)))) (q (q (q (w 0x154c1e2802f0066 0xb8416a836d0302 0x6b402387af050e 0x18e43fa86370036) (w 0x1e04020863b0fde 0x20c3cc40478072 0xe0a023c0470093 0x113c049406f863e)) (q (w 0x6b4520855f0a66 0x18dc00d80830f32 0x1fc42d1863d0fd2 0x1fbc31c87f5008e) (w 0x2972020c0410c76 0x7c4488894106de 0x266135825f008f 0x114c22a83b71685))) (q (q (w 0x17c43840cf8ca6 0x8a42dd40e1876e 0x3d612a887881e7 0x23ac2d382590bc1) (w 0x195416a40f98d26 0x3fe326852a81f7 0x14b429786530771 0x58e32a88f8829b)) (q (w 0x59e2d1864d0a65 0x67a0b7c0170325 0x5de28f8523043e 0x1aa20bdc4fd111d) (w 0x19ba0bec1f111d6 0x7c20d0c487083e 0xdc41b588db16d6 0x180c3608992834f))))) (q (q (q (q (w 0x154c41141b18c12 0xdb42e841b98a86 0x192c41e82c08383 0xc140f841c38172) (w 0x716348868d041e 0x71e327841f12dd 0x77a062c0c51129 0x746021818304c6)) (q (w 0x16e20bdc55d02f5 0x22c20f3c23507f2 0x19544d741e985c2 0x22e2fd808a83ef) (w 0x1122118c37105a5 0x6cc4cc423b894a 0x3f607e84268487 0x2562123c18f12a1))) (q (q (w 0x1a52129c5a30c9a 0xe1c23e8569062a 0x10140a584e10b92 0xf4070425184a2) (w 0x164c25286b881c3 0xa161ee83aa84db 0xa4e32d84a70d41 0x2bca14ac64d0d6d)) (q (w 0xfa40a642978352 0x56426a414d8a5e 0xaee1f983b88573 0x164c2e242bd8a5a) (w 0xaf615e888e85e3 0xa3416a42fd938e 0xc0e18a88b48603 0xc1e1f282110b19)))) (q (q (q (w 0xc54188c4a10d21 0xd2e304843e864b 0x13ea188c6630621 0x1954121434f87d6) (w 0xd5e14689bc8487 0xebe253844705a5 0x9ca1e1c149070d 0x103c2f442738402)) (q (w 0x117450243c98afa 0x228a201c4190c5a 0xe43c04407867a 0x10d221ecb89086b) (w 0x1b0c581444d971a 0x94e35f825288bf 0x24e2203c6cd080d 0xf5417944658c66))) (q (q (w 0x11e631584a885e7 0x382241c65716ed 0x190446240e181b2 0x32630c80c88953) (w 0x1d3a14bc55f052d 0x189c3aa44ab8916 0x135629d8ab889a7 0x10d217fc61d05fd)) (q (w 0x2b3442941d583aa 0x140e31a8b4e89b3 0x2e7a0cac62f0329 0x18e45cb45258c6a) (w 0x5ce36781728adf 0x2b822b9c62f1645 0x157c07c45758c9a 0x12c000804c81f3))))))))) (q (q (q (q (q (q (q (q (w 0x9e40f6827a8097 0x14bc3008532809b 0x9ee321829284f3 0x15ba149c61d1435) (w 0x193c42d452f8c2e 0x15142a7881a8a67 0x2b243048b8e8adf 0x12842c8c6910d26)) (q (w 0x2d822cbc0b10686 0x1a4c304843f002e 0x2c41a188911592 0x2d9a2ccc62d0942) (w 0xdc46b459d8ab2 0x170e29d87588b83 0x1a4c2e7c3070245 0x178e30e829c8ba3))) (q (q (w 0x23522f5c2b50035 0x66c16145ef8d82 0x199424788908c2b 0x189e1ee86928c3f) (w 0x2ab2314c46709e9 0x2e407546378ca2 0x198c36182948c7f 0x198c3288612852b)) (q (w 0x15fc1a086928c93 0x121c24b83d08cbf 0xfc0d581e08cc3 0x19b62a787a8807f) (w 0x2072337c14f027d 0x1af2339c5530a9a 0x95415c46758b62 0x2ac19a82a90302)))) (q (q (q (w 0xab414481f105da 0xcd417682a90302 0x13d215cc6350156 0x126c34a434f869e) (w 0x193c25b845a8cef 0x103c24c84f68cf3 0xd8417282d28d13 0x1a7622e82828d37)) (q (w 0x33a34fc3771315 0x33e00184b901a6 0xf42069c15f0271 0x1aa620886a78816) (w 0x10fa36ac6c10c6d 0x14b236dc5f90c1a 0x1b8627e81ad0aba 0x199c16c81a503e1))) (q (q (w 0x67a371c5ff0c16 0xf420cfc70f0e06 0x27ea372c4a3091e 0x13341e846eb8336) (w 0x195c06a84548ddb 0xf6c31346ef8842 0x1bc630588c28c4f 0x1bd6108820f0245)) (q (w 0xe7237bc2e30455 0x24c237ec20f040a 0x69447e46ff85c2 0x2792380c2d3143e) (w 0x11c2382c0a705c6 0x2cc21f44718caa 0x2e416047078c6a 0x1b82160c27f0c96))))) (q (q (q (q (w 0x841dc464b8caa 0x1c462ad852c8e17 0x2ee231fc0370c7d 0xee429a4715876e) (w 0x9fc0cd82be8e2f 0x9c16b419b8c76 0x193435a402785aa 0x195422382dc8e33)) (q (w 0x14440b7850e888f 0x1c6e3268b5882df 0x1a7238fc49509ed 0x10645cd469d8832) (w 0xb52390c4930c5a 0x17f416a4727850e 0x1cae0a483848e53 0x1cb62fa86050555))) (q (q (w 0x19f229cc1790a71 0x5d414c472f8cb6 0x1cd601283ba8e63 0x64a1e3c033078d) (w 0x129c50a47378026 0xe461c881228e87 0x229a3a3c2810535 0x1d2620e828f01a2)) (q (w 0x20ba3a5c03701d5 0xa41dc474f85c2 0x1e0609880728ea7 0x226a037c14900dd) (w 0x36c4bb47c388d2 0xd34389483d8cae 0x126c5f4434d86a6 0x2bc4b347138d9e)))) (q (q (q (w 0x8741108520908b 0x88613e8afa843b 0x28a2423c4cb0ae9 0x12fc36a484d828a) (w 0x21463608a528dab 0x4fc011822d0375 0x55404983750047 0x9343f84853897e)) (q (w 0xdd436286b890b3 0x21861ba825290b7 0x72c0e782170345 0x122424c83d08347) (w 0xa561b4829490cb 0x2fc2438c65d0cf9 0x1ae243cc86701c6 0x21e405442f185e2))) (q (q (w 0x194441348798f32 0x1efa43dc2d90caa 0x1eac3de87b50daa 0x224c48f82dc90fb) (w 0x1b3c348839d0bfe 0xddc4ac48898c56 0x1f22448c64d0b62 0xc644384895941e)) (q (w 0x11b6173846c90e3 0x14c243cc8790869 0x220c1cd4897836e 0x2bac16b48838d22) (w 0x7c244ec5ff0cb2 0xb5c44fc35906be 0x22243158ac6914b 0x1dec554877c9113)))))) (q (q (q (q (q (w 0x168c27e80fe914f 0x1b5441048b18ab6 0xb72459c7cb1022 0xcf43e048b58ca2) (w 0x91411e870e916f 0x91618d8746847b 0x1d1e3d68abd0fc5 0xa8418a873113b9)) (q (w 0xfe435e48c38aee 0x19941e848c5827e 0x1b2c36687da9197 0x145c00780ba919f) (w 0x19441b18a848177 0x1c4246bc7cb0fba 0x1c4632684fd0b46 0x143a44ac8950f0d))) (q (q (w 0x156c28748dd8c0e 0x23a612685c891c3 0x1ee2470c4fd11c1 0xa563d687bf052a) (w 0x10b247cc0b71355 0x225440c442d88fe 0x6fc43c48958f6a 0xf9437a858c90f3)) (q (w 0x23ee09188550d2a 0x97c481c5a71351 0x18bc47d49058366 0xd7247dc3430cc6) (w 0x241e1cd83a104c2 0x15840c2857b0a25 0x242e1ba87008a27 0xe7a489c0f5072d)))) (q (q (q (w 0xcec195835d01ea 0x3d21cfc6c3120e 0xd661d0839b06b2 0xcac50380f51491) (w 0xddc5d3435986b2 0x2c2a48fc8db120f 0x17d443b492d8ca2 0xa34092831290ef)) (q (w 0xa6a092c70103e2 0x15742eb429b8be2 0x1c0604688ac8baf 0x1eea456c3770d71) (w 0x13da497c78d011e 0x285c1eb893382aa 0xddc33a49398d1a 0x247c42a46758c9a))) (q (q (w 0x6242eb48558d7e 0x95c039491f8c66 0x46c091812b11d6 0x32c446493b809e) (w 0x96413281f08197 0x14c08281f0911b 0x24f64758123023a 0x1e9e3d386d50f29)) (q (w 0x1bfe31981890dfd 0x256e1b8836b03e1 0x2576172816b06b1 0x492489c1051225) (w 0xd8c1cc825504c2 0x259e2028764824b 0x1a4a376c4c50dd9 0x13141e8496f840e))))) (q (q (q (q (w 0x168c13285e092e7 0x19403a49758abe 0x25ee143847092ef 0x25f647589c103e1) (w 0x2606238860f111d 0x229e3bf88a70f1d 0x4724c2c5690a09 0x5843e449139226)) (q (w 0xc4c0f84837906e 0x2576367895c930f 0xf124c5c1f5070d 0x10ac054843501c6) (w 0x2504158442b8c36 0x5ec4cb86e09333 0x173413c46e18caa 0x1a8c2df8380934b))) (q (q (w 0xc7c33e8979069a 0x102427b434d8cb6 0x242233ec6cb0b7f 0x24940f846d18da2) (w 0xdc45d4490992b6 0x25e6447852d132e 0x23724c0c55f1301 0x6742b085770c56)) (q (w 0x1c34392835491bb 0x1c3610581f086ab 0xe72392ca071569 0x2dc04949af84d2) (w 0x14b24dec0e91363 0x79c09e49c1932e 0x272638581e2938b 0x14b24e5c18512a1)))) (q (q (q (w 0x22c15649cd8b4e 0x22e145809b0206 0x17924e8c4bd0cf9 0x1a2c12c85ad8b5a) (w 0xf4544468b91b6 0x2776365819c93ab 0x278e2bb85610a21 0xeaa4f6c58503e1)) (q (w 0xa1428849f987b6 0xaa24fec51513f7 0xa12501c0a31282 0xa1628a8511002a) (w 0x65a4eac26313a9 0xcf43d64a058002 0x28362da86bc9413 0x284a50dc49b1785))) (q (q (w 0x10243454a139652 0x287627e89e28d17 0xca419c85ab1241 0xfcc44689c88673) (w 0x11c44c0828d0a32 0x16bc1dc4921835a 0x4fc0f386bc9303 0x27264ca800683cf)) (q (w 0x244e489812d0239 0x3d607a838d0601 0x2342180c36f1249 0xdc416e438d828a) (w 0x287e0d686e1124b 0x2f0a510c40f09f5 0x41c08d4a29897e 0x287e32a8a1e9457))))))) (q (q (q (q (q (q (w 0x21ca51dc8eb0ba1 0x278a520c49b11d6 0x292631589dd0c0e 0x183c14689cd03e1) (w 0x292e32a895b05ba 0xb941ac86630249 0xa5c4758b18824b 0x29364758690852f)) (q (w 0x23ca528c2251125 0xfe62d983f707f2 0xd72479c40113a5 0xfdc529445f88be) (w 0x8f252ec6630d6a 0x68e0d181cf0e06 0x8f614c830309a5 0x64a181c6470a3d))) (q (q (w 0x8d42674647840e 0x1e7c2a7881094cb 0x275e4eb8b3c94cf 0x20aa336c66d1041) (w 0x1c6a53bc7a90aaa 0x16c4296471b8b62 0x29fe2a7878894f7 0x287631981891439)) (q (w 0x5660ac80c713ed 0x255a4fbcbe70541 0x14c24abc1050cce 0xd7438d49c19382) (w 0x14c21aeca070676 0xb1c28c81f114ca 0xd6c4d742c7851a 0xb940a983588e37)))) (q (q (q (w 0x207429f881a935f 0x11e623c826894cb 0x178433285a507a1 0x81c0ff8627017a) (w 0x13f4288816f0a1e 0x1f843ef862b0aee 0x153c2aa85450fba 0x25d20dfc537037e)) (q (w 0x24d453d49758afe 0x10aa53dc64d03e2 0x1bb438e4a818a9a 0x24d42d9852c9513) (w 0x199433383d103e2 0x15fc0f84a8d8bfe 0x199c5838693151f 0x23aa54ac6910c0e))) (q (q (w 0x35c1dc4a978366 0x274413c8a4b1547 0x2a9647581550366 0x7c2556c2230bc1) (w 0x16ac0e0435786ae 0x2ab2557c8eb068a 0x7fc2884aad845e 0x31c16e41ff82de)) (q (w 0x199424786949567 0x215e1b78856956b 0x181c3338b0703e1 0xd142d38aa4956f) (w 0x17ac3e94aa591d6 0x2af64ad813e9573 0x2b72560c55b16e1 0x16c40e04ac792b6))))) (q (q (q (q (w 0x2b464ad874c9593 0x2b444ad860f058d 0x27b633389ec858f 0xd5a31bc6ed0c6d) (w 0xd5e34a858512b6 0x2b562c184a30d19 0x2b5e346860702dd 0x1a4a1ebc3d7142d)) (q (w 0x27b6475869113da 0x1a4a1ebc3d70d19 0x2b8647581f10b12 0x2542492c1b31249) (w 0x145a4a8c58512de 0x16c4121496f840e 0x27b41638ac695cf 0x195427e862b12a2))) (q (q (w 0x256c56e817c858f 0x2844a64ac78caa 0x249632a89248143 0x22604484770845) (w 0xc4a23bc60b1249 0x58e14681630112 0x1c82189c2870e09 0xba4065470588ba)) (q (w 0x1c86170897a8197 0x1b201fc2e9007d 0x133434f406d8d82 0x165e31985968d3f) (w 0x218a1e4c6cb0791 0x18ac4f148638c72 0x191632286e6929b 0x2b52373c655160d)))) (q (q (q (w 0x132c299497b8c56 0x278e0fc8aa68a67 0x1b42553c6531671 0x188c15146d182d6) (w 0xd6617283588547 0x27b2557c6bf155d 0x16bc1fc49ed8c56 0x3d61c980f487f3)) (q (w 0x19fa0d3c62b034d 0x1894283467f8c2e 0x1896305889c8a0f 0x2482092c6c30249) (w 0x1b2c345489d8abe 0x24863038a8c8d17 0xce2489c1531225 0x18ac1ab43398d8e))) (q (q (w 0xa5e2af829686af 0x221631783431109 0x1434292800116c1 0x182c34a8611087e) (w 0xaa431784a1055a 0x1662292c3430162 0x14f418145978b2e 0x16660a889d48a7b)) (q (w 0xd5a19cc33d0671 0x54449d435791d6 0xd36311834c9277 0xddc4eac36f0ae5) (w 0x126c0ca4a8d8cc6 0x151c41141958686 0x199c54745478aae 0x2a3e47586910d26)))))) (q (q (q (q (q (w 0x181c33389cb03e1 0xcc0774ad586ae 0x19544bc4add828a 0x182c16e4979835a) (w 0xfcc3a94ae98bfe 0x2276325817b113a 0x27864ad89e11211 0x198c44889d504a5)) (q (w 0x29f44354aef8d7e 0x21ac0f7870c94fb 0xb8c4f489ff0556 0x168649385a083df) (w 0x26b2386c1070275 0xa1c0f7492785ce 0xddc50641ef8c5e 0x102c27b49e9899a))) (q (q (w 0x283625883d093ff 0x1e8a578c5b30771 0x15be2b787a10a76 0x2bce3cf85451025) (w 0x2bee3bc85450f15 0x1e9253fca7f0ef1 0x205257ec53f0a8a 0x1e82581c79f0aaa)) (q (w 0x10ac582c5590a9a 0x1ea42a28826960f 0x2c462ac8b6e9617 0x10ac589c5590f51) (w 0x18ac30d80fc962b 0xf4c1d540fd8aee 0x7fc5118b149633 0x15dc315842b0a6e)))) (q (q (q (w 0x2c5435f8b0709fa 0x6742ff89cc9447 0x109c46d847d155a 0x109e2bb84fd13ee) (w 0x288c21386bf1625 0x2c1c21585370c36 0x1e7a511c42b0b3a 0x288c21588df0ab2)) (q (w 0x3f61a180fc9447 0x13f4560820702dd 0x18ac29b859d02df 0x109c2ce42078aee) (w 0x288c36589f7040e 0x10ac29b861b160e 0x8cc15b874c840f 0x109e21585370486))) (q (q (w 0x81e21582071621 0x1afc129897506d9 0x27de517842a92eb 0x1314446858114f5) (w 0x168c38e836f01fe 0x288e33186bf04a6 0x81c215853713ee 0x7c42bf8a24955b)) (q (w 0x94c043836f111a 0x180410389f70d7e 0x14ec4134087955a 0x150c40d46019042) (w 0x10ac0438a8113ef 0x242e174890a810f 0x2042512c8df0f69 0x21e0438a8111be))))) (q (q (q (q (w 0x1efa540ca810fd9 0x288c2268a25944a 0x14dc540820709fa 0xba444e4a238856) (w 0x15dc24d80f8955b 0x81c5118b078d96 0x150c3dc4a239502 0x288e226842b1446)) (q (w 0x2c4e3c4853b0f15 0x6244a6860701f9 0x21e5118207010e 0x81c51182b70e41) (w 0x236c53781f081fb 0x1b8c45f4a6f8c5e 0x78c01780eb016e 0x14dc53781a504b2))) (q (q (w 0x11f4365865f05c2 0x2c4c380861b0852 0xb84043842b01fa 0x27da07ec2071446) (w 0x31c390865f8a9a 0x288c103842b01fa 0x1a2c1e840fd8036 0x121c24b8607017a)) (q (w 0x3f40c48a49129a 0x81c51180870d96 0x3f65198a64810f 0x1a2e30385f90d21) (w 0x3ec307828d14f5 0x10aa371c1ad06da 0x1b82380c0870ce6 0x1b8c370494d8466)))) (q (q (q (w 0x272c2158537084e 0x21c215853709fa 0x109e10382e90e02 0x1eea371c5530f9d) (w 0x154c49749f78aa6 0x109c043842b10ce 0x6c21580870372 0x234061801a810f)) (q (w 0x81c380808710ce 0x81e5528a94810f 0x1db42508905151d 0x8f60bc823c884f) (w 0x156c2bb816f06a1 0x241620584f28e03 0x24be245849d07a1 0x288e04e841d1135))) (q (q (w 0xa52519c36314b9 0x2fa214ac4a5094e 0xd744274a498942 0x4e009843894cb) (w 0x224a58ac50b086d 0x200a12dc39d04b6 0x189258ec7ff10c2 0x26744204b1f894e)) (q (w 0x1e624cec62d0cc6 0x22dc4d34b2394aa 0xebc3f249a78ec6 0x27b40d9889106e2) (w 0x6fc250823d0fba 0x21c3eb87ad05f6 0x255c39141bf8292 0xd843b4833d073a)))))))) (q (q (q (q (q (q (w 0x2c9604384a112af 0xe72594c33d04b5 0x97619e8a8f04ba 0x6cc30584a7088d) (w 0xe7444986910eee 0x18b419e8a6504b6 0x2c94043836112ae 0x6fe0a38143037e)) (q (w 0x18b41b084a11651 0x6fc3cd87970ebe 0x51c0a48143010e 0x1f0417b89a6837f) (w 0x2c8c0a48147037e 0x255e04387e6837f 0x6dc00384691735 0xb5c1698611051e))) (q (q (w 0x269e31682fb0caa 0x2b44475857f0d29 0x1eec269881c964b 0x1f9458f8b249653) (w 0x269c0f683750dae 0xbec268844315a2 0x21c3eb862d0942 0x2dc3a54b1f8c7a)) (q (w 0x1da58fc149163e 0xff408281130e46 0x129c03384db026e 0x123c3b4880307a2) (w 0x21c23e84a10946 0x1a5458a85308227 0xb7457484cf0c22 0x211400381b700be)))) (q (q (q (w 0x22ac316865509fa 0x133e13e82dc891f 0x5e42a88221053d 0x1dcc30e848f103a) (w 0x11a452786550f76 0x39408989570ab2 0x50c2688443016e 0xd8436186cd028e)) (q (w 0x6fc5918b1f067a 0x44e00d87990e96 0xa7444f81b3099d 0x195418a833b140e) (w 0x44e0898434837f 0x1d7c0af840b0e3d 0xb5c2528349109a 0x199431287a507a2))) (q (q (w 0x1a442bf85890c16 0x1ea4249862d16fe 0x1afc40c42218daa 0x153c269448f8d96) (w 0x1a4c3fd856909b7 0x7b424d834513da 0x26722a8c7f915a2 0x1c7e40c8ad10942)) (q (w 0x2b4411e85851041 0x18b45bf88730ab2 0x6cc4f64b158926 0x9f40bc887b1166) (w 0x2c5418a829d0532 0x187428d871f0926 0x8f44f688108e3f 0x2c0c56884a103da))))) (q (q (q (q (w 0x2ca258ac62d084e 0x16141fe89d711d2 0x12941b384f70afe 0x1824305862505b2) (w 0x2dfc34586910ad2 0xd9e249862d0caa 0xa7413e8a9705b1 0x1c7c58a8367062a)) (q (w 0x187432a8143028a 0x154617d85510faa 0x1fec16c860b06ad 0x73c0e681790332) (w 0x7b42aa824d0936 0x1f5c3658ad10ffe 0x271a38fc6550ff2 0x1cc03b86070bb6))) (q (q (w 0x4c4592826b000e 0x48c08f86d7015e 0x14c1a281ed06ea 0x2b4425089a71156) (w 0x18b432a82fb0eda 0xd5c0bc881c8bb7 0xb6413e860b053e 0x48c0578007036e)) (q (w 0x2b440f6877300a6 0x1fb24d3c8ab0caa 0x66416c860b06ae 0x9340e781cd02f2) (w 0x7b430e89a70aaa 0x2b441a2865515a2 0x5142ed84930d96 0x1c7c3ea82fb0286)))) (q (q (q (w 0x18f408984430aa2 0x2dc59180e5010e 0x271c03940e585f6 0x1a541ab82050ace) (w 0xb640e6c60b0c1e 0x2bc00381b700be 0x14c1b381230d96 0x1d840f688ab068a)) (q (w 0x21f40a2849315a2 0x1ec437987ad0f6a 0x44c33880b701ca 0x50c17d80870c7a) (w 0x23aa072c6551646 0x2bc091436783ee 0x3943a54551809e 0xb6436581cc81cb))) (q (q (w 0x1c0db805f0442 0xd140298123015e 0x195456888ab03da 0x1d20e6c4930c5a) (w 0x886083812b0d52 0x2bc017811b8236 0x2dc5ba80eb009e 0x514249875f039a)) (q (w 0x3943cd87970f3e 0xbec043863d0226 0x39600d8b230286 0x12f40e6c067027d) (w 0x21c52a879a8bb7 0x136c44487fa8e3f 0x126c19e87130ad2 0x1e6c3d880b706c2)))))) (q (q (q (q (q (w 0x1d2c0a186cf010e 0x21c3cd87f90e3e 0x22ac2a880068e3f 0x160c1d185168aa3) (w 0x6cc574487d8c5a 0x224e1ce86911126 0x224a4d3c1130fd5 0x2a5e05b8361037e)) (q (w 0x2dc1b0833d1125 0x1d2c36784930c5a 0x18b412d894e8e97 0xd8419e86cf0926) (w 0x1e4c30e8a9701d6 0x1b3c249862d0e96 0x44c38f89a702c2 0xdec45b416181ca))) (q (q (w 0xe6c52883a08e3f 0xe840a188368743 0x18b424986cf0e3e 0x5843e282f70f92) (w 0x10d4089808701ca 0x44e07981de81cb 0x265a0b0c22503e1 0x182c296888f124a)) (q (w 0x6b432a86910d16 0x6b432a82bc8e3f 0x1d2e5a9852c857b 0x48c34a80110695) (w 0x124c0aa80af0b9e 0x224e057893a906f 0x227c347820b03b9 0x11c4169860b0716)))) (q (q (q (w 0xe2e1ac81ad05ca 0x255c32a84a11529 0x3bc11c89288d1f 0x5142134929870e) (w 0xa640ba89290292 0x24ac525494f835a 0x129c26f83fd118e 0x253c3da87bf0292)) (q (w 0x1f92463c975035a 0xc5446387db11be 0x1a3e4ab89750d1e 0x1a44331896d0e3d) (w 0x231e31e89570942 0x24940ef804316e9 0x5143b688eb04ae 0x9f40ba89290292))) (q (q (w 0x231c18a829d0532 0x1a3c3d781ad0c3a 0x278c282468f8faa 0x1cac5178777047e) (w 0x2ba400383490b32 0x1a5441081750306 0x9942bf8ad503be 0x19c452588ab03da)) (q (w 0x128430e85bd035a 0x3a405b8957062e 0x52446f80ef005e 0x8fe39889288307) (w 0x60e0d681490306 0x196457489370a59 0x292c2bf86950c0e 0x24ec3b643178caa))))) (q (q (q (q (w 0x3ac0578145005e 0xc5c05b8b7501d2 0x60c0d689570942 0x1afc0c1848f0c7a) (w 0x23ac13889028307 0x24a40a481450eda 0x60c18a829902ea 0x1da20c1c7af035a)) (q (w 0x77c518826304a2 0xa7c53d81751396 0x24c13e860f051a 0x198c34c81ad163a) (w 0x81453a43178c3a 0xa7c53d817503be 0x6b413e860f051a 0x1cc60d680930cc6))) (q (q (w 0xc5c3988315047d 0x3a407780b7005e 0xc5e0d6861d0292 0x3bc05b802f0e61) (w 0x183c4e348c781d2 0x195404987310aa2 0x24ea2a8c4a1035a 0x240e5ba80af0086)) (q (w 0x50c0a2876d0aa2 0x19d22a8c4a1118e 0x1fe42a888eb0e82 0x18f4043861d062e) (w 0x62c16243178cc6 0x1664003455189fa 0x28b4128876103a2 0xa341478a7b1396)))) (q (q (w 0x52449580930c1e 0x198c18b87b50f76 0x1a3c0d681830dae 0x259c43f418381ca) (w 0x77c2a4823904c6 0x1ab40ba89cb11ae 0xa3428c829f14f6 0xbc049827d0c1e)) (w 0x2b3407480ef016e 0x237c3f286630ce2 0x18bc1ad0c3a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(9,8117540287062857785477),(13,182),(17,69521425837986203972141206),(19,609136019573626447386241253544),(28,153),(31,8560113501852780404871),(32,217),(35,140199880671404),(36,168),(37,92369178460297),(38,1080969475564830864),(54,9408979023553701355727),(55,4612122903329531928601),(63,9445881522745243000943),(65,41),(67,16979255381),(68,117661972979867),(69,846777897163341971),(72,9408852908469007302810),(73,1148518522240155798),(74,10268876934),(76,1148550408278778001),(80,8117414157133347430533),(84,712726),(93,604186074244249544311061151885),(94,9445872513900143747260),(95,10268893316),(96,8449437548707872800916),(97,1031424932129874068),(98,972861642084778119),(100,7248601189),(101,855784545856987271),(102,5172623582532897940802931373441127),(103,1040455223477985427),(105,8302034716959037333646),(112,1040449722765156487),(114,626467481986069718775355588628),(121,1144046262788145329),(122,77682560577619534850367654),(124,77380587593334832286630057),(125,8523251547150365376678),(126,131956832239721),(127,9408911461862038323398),(128,1153061706366836926),(133,184665178586120209),(137,5152326322788259209273290939203720),(141,557139514502138156813596590216),(146,9408978994413086105769),(148,1004423673317326988),(151,1122408),(160,8191210156570895892622),(166,71939646596776409890603142),(172,9445602261634725044377),(176,105015844151468),(177,41543324348218522390642658449754120375),(179,9408924972660920205478),(183,4949504701725126823706373920293032),(185,9335065917328413089937),(187,10847216997278763368488),(189,1040457421293019305),(190,9335151509363248971948),(193,189339366580466037840800914004826048876559318454050836),(202,77380587534781986662424744),(205,463904850171043881),(206,9445872513900143747292),(207,2140065532221906550823),(208,1139534415481462938),(209,279805884713202951990446161928),(211,76473782494107423842164917),(216,1148557008301613246),(220,16108011625),(223,5132021616359666952852580826783764),(224,9445881522748464226476),(225,423386197889835033),(226,77380587633871626241040558),(227,1148538315999994054),(230,8191286718314249896081),(232,8560068465856640852101),(234,1843409),(243,5172633493308612027649046307143830),(244,1139527815995498665),(245,4564057206446336809721012212007047),(247,633902378470194555987774734489),(251,1040432681274720431),(255,604186074354943536044875063464),(257,77380144848956864486310063),(259,348491185552484634634799332260419357819063),(262,140204712829121),(265,1153061708313141438),(270,531481937547092015),(272,68007981009567443235995784),(275,74357129233564152391417988),(277,9076626847213997645974),(280,828762948495523990),(285,122603466055702),(286,633901772789241148365995319316),(287,4705937501953285857870488042414100),(288,9002984002601856114836),(289,8781695141208258961583),(290,563013729055580196),(291,9335097462319832539309),(296,626473226744648405331644784657),(297,1148557009375518910),(301,5192923329947298464133601450786961),(302,633901773675301922483341869216),(308,132504104681649),(310,1153061705090981983),(313,7084401001952498221200),(316,1071984270166769830),(317,572025879535558743),(321,9335065929974743187652),(322,73753035317191154599231637),(329,32989040254996),(330,626452065303857769845063417908),(331,5192923330552647033851778346565801),(332,32988905898004),(333,554006529867948068),(336,9445872508951536042172),(337,563017030878896181),(340,846777897163456660),(345,633901773084789919550507647136),(347,1237079),(348,959372835650085017),(349,131406002446470),(350,70126220951341721758015622),(352,391847256133115929),(354,8560320698775009263749),(355,2854841154338252893318979813772274116506943638),(361,855785096552431766),(365,101167217877125),(376,633902377326325248144136011856),(377,9445872495206566863053),(382,4990047236500344315675665480597641),(383,8187732021),(384,1148539963320828054),(385,60480119693399),(387,131957302001805),(391,9076897086833086128283),(392,9445881522748867125436),(393,1031424932129742981),(395,105736374157689182848490029773804211563839462306031512703444656148),(402,9445872513900344942653),(403,106115557138606),(404,12953559214),(406,1712232),(412,77077913376036608720478384),(419,1148553160883421371),(421,9261364524271848161428),(422,122106193817087101062619189),(423,9445746396616225054880),(424,9335137994716412084412),(426,2361467000100808409132),(427,9335178527112722571438),(428,9445872482560169549984),(429,12953575596),(430,1148557008704118973),(435,9335092936727154057394),(438,140200551833772),(446,1148555359906676919),(453,42540427918931897197607367374722637974),(454,508942496047505425),(456,77681601346928800324288652),(463,9408978994412817555616),(464,633901773675207332047424520352),(471,57430765657764010711064663),(481,436884902009765913),(483,57179973558289),(484,9335137996365679403184),(491,633901773896676373164203933905),(508,72241841050086835198623894),(513,1139534415213011092),(515,139104395829441),(531,42540427918934617280841125622708961296),(533,6980034645),(534,68725986992148),(535,101717107744820),(537,1148557009375502556),(538,24),(540,990910679573102740),(541,117107988676740),(542,712759),(544,633901773527669423100053332116),(547,69822476669749443953410135),(550,696373),(552,9076798002144061571207),(553,999917878962077846),(555,1148557009039925461),(556,1035932930072174726),(559,1148557008569901247),(562,1031425482020004013),(566,9408708772936409096342),(568,8523224525002509721750),(571,1130530512345358486),(572,77380587593330981445533873),(577,7969961830873688367239),(583,1157564208629399648),(596,69826572517479),(597,9445872508950864920789),(598,1139511873076625460),(609,16980336855),(615,9076653868810755031091),(617,486445941139087401),(618,59380540940324),(620,544751650374046837663964233792),(621,59380406329385),(641,959367887847833774),(643,57181383335972),(644,8117490733720645353617),(649,1085493417432424617),(652,1071984270166614182),(654,77380144857966262831538351),(658,139102516609205),(663,8523849778),(665,1148557009375387829),(668,35063018219430295808417833),(670,60480052568151),(675,131956831232041),(680,8560329707623531487365),(695,126459139391593),(697,77380587633869974691815598),(698,631425591586592153365460287678),(704,633898146676441616215547707565),(712,5192923329947630627136762545610900),(715,140754468642997),(716,95119098388615),(718,15436415081),(720,4649079462212430839852),(726,77380144848943670346776751),(735,77380144799411771899764896),(736,83572547723273),(737,56631627259945),(743,72544293960510362747142292),(744,633901773527669423098173849748),(745,9335065929974743187604),(747,9003051565391419875492),(749,8301967182756507205777),(750,76473782561672966145056988),(753,32988906012692),(757,55),(759,9408979023553500029150),(768,1144040764491153513),(778,4353895502396998885398),(783,140754468692149),(786,75866884406878309532483678),(787,1153060606586691772),(788,633893310382813301946463813784),(795,1153061709319602359),(799,391843406902665236),(802,571992890495377430),(803,851279296895164548),(804,77078356151936474907336882),(805,1071983720276615337),(815,15436906601),(816,139103322218702),(822,1144039660952993897),(823,999903581149773966),(825,16107995241),(826,1148555359436914863),(827,9335178535360133865660),(828,9408852905719624155286),(829,1067421839351775324),(830,76473450434700800018735264),(831,68727664771132),(832,4612235521361185349677),(836,9445818456959444689056),(837,1153060608063275196),(839,23386847573716203227591338108717224459374766006292),(841,1153060608667254972),(843,73751596286481079238598804),(845,869295344739205270),(846,1139534415213011140),(847,1148531716178313370),(851,1013429776953213073),(852,123709689569425),(860,1153061708313116862),(861,125355601207437),(868,1013431976714764496),(872,1085491218207932599),(874,140204712927415),(877,1022438075987951764),(878,224854020571180),(879,1013431976446263501),(880,76775645023141753464930473),(881,131953610006582),(882,16980353230),(883,8892375605650314944687),(884,9076798003793396162695),(885,463926292795285545),(886,17114587340),(887,999917878961954963),(888,1153060608667254963),(889,139104663273524),(890,1067474069577007252),(891,9076622342514455814294),(892,3252517),(893,9445872508951536042165),(894,9445800424966601416864),(895,1031427681043259561),(896,5132053817309347941824291428270248),(897,3252519),(898,1139534415213011077),(899,8117526774614708363397),(900,3350823),(901,117661570228361),(902,999919526551486614),(903,217707194990636),(904,1148550411634647206),(905,139104060448961),(906,9076838537839242788999),(907,609138438938087858917432672390),(908,9445881521099197178046),(909,77380144655277889844248736),(910,9445881521099398504670),(911,2854841154338496304518051293573320141870276758),(912,1040432131384615062),(913,106115355779217),(914,42540427909024748703872391591845167248),(915,9076653869361651949734),(916,9076901570639759335590),(917,436884902143983641),(918,1112492474403037348),(919,572025879938302012),(920,23295503705049301664326581176788009534087273816084),(921,3318109),(922,126457663250575),(923,810742502202318997),(924,1085491219885859020),(925,105015844151461),(926,132506252427473),(927,40546078805581219366122614084905140372),(929,69825901371479),(931,475422778704764485921533329460),(932,14295687315),(933,5152341178370962201361576673788070),(934,8523251547150365327510),(935,9076653868811761819798),(937,117661570228375),(938,4280131071041755062313),(939,604183654732200676539210301577),(940,57181383073833),(941,563017031214735420),(960,57732701861173651116753032),(979,9408852879875328360488),(993,76472823195857749519040660),(1039,138553766936681),(1047,9076653869361651949718),(1048,846777897163497605),(1049,69827377741886),(1050,108313439240333),(1051,626471413208863011283593035909),(1052,8560329705973257527462),(1053,15101321420),(1054,1013431976379195575),(1055,531458844581601302),(1056,9445881522748330311893),(1057,9408839395470833500310),(1058,1031445275444158597),(1059,631425591586592153364990525630),(1060,846776246486589580),(1061,9445872512251077689564),(1062,508942496181723153),(1063,9408979022452780179644),(1064,9408979023552627589310),(1065,77077507516117049700319382),(1066,9408979020803647176885),(1067,17114325164),(1068,131945757810729),(1069,9408924975959052632247),(1070,1148519072331514006),(1071,1148519072331612310),(1072,1148557009375518903),(1073,69827377872990),(1074,15101305038),(1075,696340),(1076,572025880072536126),(1077,9445881522748867313852),(1078,572024229194113079),(1079,770135),(1080,563013732344012859),(1081,9408979022453115945148),(1082,69827377872958),(1083,1112492474403037332),(1084,5839167529),(1085,55617340012335922936791142),(1086,9335083949870810767524),(1088,69827176415294),(1089,348491185511860379796876932600370304041054),(1090,139100570427539),(1091,9445872513898734166197),(1092,348491185207636623302928506920389236228246),(1093,9408695262688423854230),(1094,132503634845865),(1095,8560329705973257527465),(1096,1153061709319823535),(1097,626464158657555390463720095877),(1098,8264708851355110244376),(1099,74357498236005667501957255),(1100,84122639433780),(1101,1139529467276443796),(1102,72846304058985436350439593),(1103,106115691372716),(1104,9445872508950931939516),(1105,1153060609002676412),(1106,74356059178275094828253334),(1107,45944641940083268456448024),(1108,945856537129287827),(1109,117110270509203),(1110,1153061708313116847),(1111,7010591510958125162646),(1112,1148550411634647238),(1113,9335079391288017813558),(1114,9408695262138332397718),(1115,1139514621787897910),(1116,950360688727212182),(1117,9335052421375286984858),(1118,77380587521269540660576461),(1119,1153060609606820021),(1120,999919524538138766),(1121,633901773564567414845756317716),(1122,631424986976067851716553605270),(1124,7932928714643804045462),(1125,139105066926284),(1126,9445872482560236716185),(1127,1157564208629153856),(1128,508942496047562769),(1129,74357940935341591244529842),(1130,9445881522749001547998),(1132,623995533130310267332200071364),(1133,139100905971886),(1134,77380587593330983257538729),(1135,8523620439),(1136,9003096605238333579460),(1137,9335097462319832735908),(1138,531458844581601318),(1139,7674768860557446594696),(1140,4169450606598088564777),(1141,16980091054),(1142,1966177),(1143,626464158473250091408106291333),(1144,77380144857964065217847501),(1145,57181114540049),(1146,7748447747163028619411),(1147,74357940746170613403664532),(1148,10134282327),(1149,77078356079875580388180116),(1150,100617327853740),(1151,1139511873076895877),(1152,8523595863),(1153,76472675617385064789368977),(1154,68010268698602297288294545),(1155,1153061708514443439),(1156,8191178623127905370262),(1157,9408663730893022765206),(1158,62128917282848),(1159,9445818464106941382829),(1160,140204578291884),(1161,66498041368794952853807252),(1162,1318928),(1163,83015275585544),(1164,609123930094064865851774017544),(1165,508960090515308561),(1166,9445602263833815408807),(1167,1040457421158785193),(1168,76473819401112418329657513),(1169,1153061708312993982),(1170,1040432131183337622),(1171,9335137974922383720601),(1173,83015275585556),(1174,9445881521098123042988),(1175,139103053717710),(1176,9002857885867559002276),(1177,1153045214564942032),(1178,1040433780048076967),(1180,5192923331761572848961158962200796),(1181,626464157034160845534719443077),(1182,9335043388883304874129),(1183,6979657753),(1184,12685058222),(1185,9261364506677514371220),(1186,1126021967399051474),(1187,140202498285778),(1188,9002839869819446468756),(1189,92918531629193),(1190,628946084324734182053226406057),(1192,77380587552798587014054061),(1193,7121289990349184696480),(1194,13826097307),(1195,16980279383),(1196,9445881522749001547966),(1197,12819292332),(1198,1139534413736370345),(1199,990895282853150867),(1200,7674638263316085088398),(1201,8117414157133011886214),(1202,72845455256526777146785932),(1204,9371909852130196578344),(1205,75566940623001156706558099),(1206,10134405207),(1207,73753182891143743202107565),(1208,936832844864536709),(1209,140202699505868),(1210,9408979020804250853545),(1211,7674633752568625463432),(1212,42207857218949957399025034942892736662),(1213,1153060609606852813),(1214,9335043388884110278804),(1215,1013422079700615318),(1216,9408915964910768808070),(1217,468400752277372953),(1218,1067416890341367844),(1219,75564874335436931207626906),(1220,62129386496017),(1221,292766964148117536),(1222,572024230469492830),(1223,8117414164280642797713),(1224,9076811514592278274246),(1225,9445881521099733999806),(1226,9076694401758298259591),(1227,1144046262788087982),(1228,9002826357371028406420),(1229,77380144799408473029337248),(1230,9445881522747256512685),(1231,9076626847213796245527),(1232,1153061708514320574),(1233,62129386627089),(1234,72846525433434467273851046),(1236,8781474434586324025489),(1237,6912925718),(1238,9335137974922451017888),(1239,1153060605781270697),(1240,1148518522240155671),(1241,69827377725500),(1242,121504558719036),(1243,604180029024783576820607852604),(1244,9335178535359395406012),(1245,1031425481885761669),(1246,77075773310495582868152340),(1247,846777897163235461),(1248,628947897750361596845895303334),(1249,16913170549),(1250,72544367756494956485935258),(1251,9076843046387410083975),(1252,74356280539203979342659716),(1253,9335097462319832473769),(1254,74357830281905344559308966),(1255,9408852906269715513494),(1256,9335137992517053178016),(1257,57179973689361),(1258,633902378470293667066085286062),(1259,131956697530473),(1260,74355727132375417770549383),(1261,8523224525002509566087),(1262,9335178533710396661980),(1263,9372026932528314458153),(1264,8191178622027588354193),(1266,8449437547608159715461),(1267,9076874545743393079471),(1268,1148555360443424943),(1269,8523251547150365401238),(1270,1153060608197492910),(1271,572019282331623472),(1272,9408965512753543889007),(1273,74357940935336641697374386),(1274,8191183131675536392342),(1275,131953475788852),(1276,121510263562372),(1277,604184865318429938479120285828),(1278,73753035317191154599231620),(1279,77379554490089513927573649),(1280,4361173682034490242070852326752391),(1281,828761848916770969),(1282,1026919682631049351),(1283,139101174472878),(1284,1139514621653680180),(1285,77380661402831873436532908),(1286,1148541615004565708),(1287,140200014946457),(1288,9445881516150925017260),(1289,9445881518900375175340),(1290,6912983127),(1291,633901773896676373164203933900),(1292,633901773527669425848832401556),(1293,1153060607929073880),(1294,9335137995816191828137),(1295,628946084029577244384978870422),(1296,77380144799410672119685280),(1297,139102718173331),(1298,1144037462734725172),(1299,8855473082259450224692),(1300,1153061707440685272),(1301,990912325283381388),(1303,139653278580841),(1305,77380661434359818600587447),(1306,63777626210742464689619076),(1307,16913301621),(1308,77380144799411771899838671),(1309,633901773527669423097234325652),(1310,15302295669),(1311,348491185633614272747359012979740235178194),(1312,1148557009576796334),(1313,3837138962656105013265),(1314,4169432557562009690129),(1315,454896551270432809),(1316,1153060608667197633),(1317,72846340961463739788607638),(1318,9445872513900345000110),(1319,62129387085832),(1321,9445881522749001416894),(1322,22542136057876),(1323,495453140528062505),(1324,12147925126),(1325,4648863265240792809516),(1326,9445881522749001294014),(1327,508942496047636512),(1328,14429888659),(1329,141304224292990),(1330,9408979022453518598337),(1331,1026943871617933408),(1332,106115690905654),(1333,9002880406064719110308),(1334,7382827111),(1335,9445872497403442348204),(1336,7674777876553801015436),(1337,9335065929974743072916),(1338,1139548160517644476),(1339,1144046258022760553),(1340,117110136283270),(1341,77077581330138582339649705),(1342,77380661434362020106969276),(1343,1026913084218613784),(1344,15301533781),(1345,57179973689369),(1346,9408979023552426025150),(1347,9445881489759759892640),(1348,9445881521099398504652),(1349,67708037221178442230464662),(1350,9445881522748665618613),(1351,9445872510601608790190),(1352,73752887702699021316554893),(1353,68916889244808477129744544),(1354,42540427923887284501318277863484915895),(1356,4949472510447700955404735215829140),(1357,138553766846568),(1358,572024230804594735),(1359,604172774547398091968487817364),(1360,1148550409084174512),(1361,963883583311110295),(1362,5132046386949029117392578699305143),(1363,70126220933327874010955926),(1364,1139516820879220884),(1365,9408979023553701462238),(1366,72846304058985436283216025),(1367,1148557009375174839),(1368,118209782145156),(1369,9076653868811560468633),(1370,1139544861982810300),(1371,626473529050466816413817823404),(1372,17047142526),(1373,468396903785332761),(1374,8191178622027588354190),(1375,1139516820879220900),(1376,9003096605238333579428),(1377,968378385771675814),(1378,626471412212576677524416004248),(1379,5132053815798190626750515750731926),(1380,77380661434351570652618924),(1381,69825297129531),(1383,134702322122836),(1384,1040432681274671254),(1385,9003002018100078477460),(1387,42540427918933106160482617329886527656),(1388,108312969494662),(1389,57181114408977),(1390,35735805788177),(1391,15301156889),(1392,9445872497405053059246),(1393,1085487370991157393),(1394,74357461157846294518218887),(1395,9408884439714383716527),(1396,1130507972356915350),(1397,860257356004376670),(1398,117661771554950),(1399,1148557009375518901),(1400,8818584116408188526726),(1401,1035951070872674400),(1402,1085469776657350801),(1403,8892262985418631422092),(1404,118207634620548),(1405,1035920283473354776),(1406,131952670482535),(1407,1837530228068237358),(1408,563003286044188704),(1409,1080987067146379360),(1410,15302197353),(1411,9335137995816192188585),(1412,1148557009375109293),(1413,1144040760464621673),(1414,9076798001594171441302),(1415,4989928379747691908088833499234312),(1416,16107503721),(1417,1035953268822188056),(1419,9445602264933595480209),(1420,116562259910788),(1421,7674638256168252850309),(1422,76473081441251083886133332),(1424,77380587633871627650302125),(1426,42041906573286462873472895791922528406),(1427,633902378211985201893505482950),(1428,72543961702884874864361513),(1432,1148536114828992693),(1434,77078245480477032680317118),(1435,9261364504478491115668),(1437,4949472500775113761823840770670740),(1440,633902378359595187678180262094),(1442,8117490733720645304465),(1443,9445881522748665798861),(1444,7674638264415596716172),(1445,8892267488468502978700),(1446,9445881521099734130863),(1448,6493974569610130817159),(1450,130299913371749),(1451,7010591510958125006983),(1454,62128917299232),(1456,130307430326404),(1458,4169450606599229276177),(1462,73753367372096930460377261),(1465,100615448576132),(1466,12282159236),(1468,609123930094064865856539369559),(1470,797199263834407016),(1471,9445872506202488479932),(1476,5838921753),(1478,5704687641),(1479,604186376475677435718452682900),(1481,75566940623003906559590578),(1485,9003002018649834406021),(1486,8389402709),(1493,17046446167),(1497,8302025742199402438809),(1501,925793),(1502,9445872513900345000129),(1505,1153045214564942040),(1515,8302034753247350751377),(1516,8389533797),(1519,1139543212782297220),(1520,1085491219885859022),(1527,1376281),(1539,8191210140627440353415),(1543,562982942461566996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730443 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240c455894b0e61 0xc5c0a387650942 0x237c3f280870fae 0x95c4d443178c3a) (w 0x51c3b288eb0b62 0xc5414e827d137a 0x187446f87e5062e 0x1a3c0c187ad0fb6)) (q (w 0x200a0a3c0e5035a 0x52446f80e91362 0x17f431687f90fae 0x3940d68087028e) (w 0x1a444e888ca828f 0x265c24d81551146 0x2ba4296888f0466 0x6b432a86910d16))) (q (q (w 0x181c4bc41838936 0x82c08f86950266 0x8e40ef81970412 0x287c1a48837070a) (w 0x5540d6865505ba 0x5d41f98112832f 0x183c28c829f111e 0x1f9a089c1ad04fa)) (q (w 0xbc089849b032e 0xc540c186cb0c3a 0x3a407780b7047e 0xaf20cbc1ad010e) (w 0x60c345888f0052 0x18a20c1c49b0886 0x71211fc3d10966 0x8e40ef82fd0c0e)))) (q (q (q (w 0xb7449283490702 0x112c05b81ad0caa 0xa7414c827d02ea 0x126c2218183062a) (w 0x1ec303874a8307 0x77c10582090d2a 0x82e13181ad0caa 0x82c01e88ab000d)) (q (w 0x1d9c4ad81ad03a2 0x21c3f382dd124a 0x74624d81ad0caa 0x183c08989c70579) (w 0x23ac0e841138caa 0x110c30e8113124a 0x192a0e8c63d12da 0x1b2c0e8420b929a))) (q (q (w 0x65c0a181450306 0x60e36a863d0c3a 0x124c32a86cb040d 0xf74087843e832f) (w 0x223c11a897f026e 0x183c30885190de2 0xd14475895b124a 0x1c7c24981ad02aa)) (q (w 0x1d820e8c6d50926 0x514003802f1126 0x24ac06b80d101d6 0x16643b042fd816e) (w 0x256c41b884d000e 0x195416e8a1f0692 0x22ac3dd86d5035a 0x20ec1ee8282862f))))) (q (q (q (q (w 0x184434a897909ca 0x124c18b860b0c1e 0x174a18bc1550daa 0x8d42728137021e) (w 0x183c308851912f2 0xd14475895b158e 0x6b40aa83170d0e 0xbf40e886d50926)) (q (w 0x1ec42218493032e 0x2b22087c0870306 0x124c3608a41133a 0x39408787d48307) (w 0x15f411f410f828e 0x55433086cb01f2 0x265c551892481f3 0x223c1f986d501f2))) (q (q (w 0x17e42fe862d0a5a 0x19542218147021e 0xeb207cc0e5035a 0x182421b8b9b15c2) (w 0xb74492836b038a 0x28fc378410f8caa 0x1b5c087860b0c22 0x2d8434a410f8942)) (q (w 0xc5425084371736 0x24c13e8611053a 0x43e51e810f0cc6 0x1c3b684a11125) (w 0x3ac0a48145005e 0x2dc06b80d101d2 0x1ebc31681ad021e 0x21c22184690fce)))) (q (q (q (w 0x14c3c0811e821f 0x256c0eb81d911d6 0x195416e82d9124a 0x5541104147835a) (w 0x51c3b34197809e 0x74656e849b02aa 0x20dc5b080410505 0x184414e83150d2a)) (q (w 0x157c0e8827d0c16 0x1f9c15b849b0aba 0x21c072855d147a 0xa0c27289e083a3) (w 0x1a440038b610b32 0x57c24988370cee 0x44403941d79156 0x95c032813703b2))) (q (q (w 0x75c4758371115e 0x157c0a3860b0c22 0x4460af84930aba 0x3ac003802f1125) (w 0x44405b80d701a2 0x1ec456e87610926 0x446072808703a2 0x43c088862d0fcd)) (q (w 0x3942ae855f010e 0xf4c1d640f981f2 0x3e607c87d4821f 0x5d414c831512a5) (w 0xbc1ac80f503b6 0xb9407480eb0286 0x44405b869a8223 0xeba088c1ad0caa)))))) (q (q (q (q (q (w 0x50c1cf87bf06c2 0x1ed414a87bb16ba 0x6b428d895d0222 0x4462af82e506f6) (w 0x11c40df85fd0715 0xb9430e80e9016e 0x3aa0a3c3590286 0x78c0178113133e)) (q (w 0x51c36686c301ea 0xb940d686550c3a 0x44e1ae812481eb 0x257422180f51449) (w 0x39407c81110226 0x3d624e86ec81cb 0x29a43268a65150a 0x6a07cc62d0fa6))) (q (q (w 0xb72072c43501ca 0xa72088c36d051a 0x17ac07241138502 0x27604e895e81cb) (w 0x49618e898b0531 0x29320a3c3ff11d1 0x105a0dfc62d0942 0x7461e983e90d52)) (q (w 0x9e20ebc1a9151d 0x17642e681df0e16 0x7662af84f70cfa 0x16941e8888d0791) (w 0x181c33386650a5a 0x14d2110c55f0bfe 0x74449a83d107da 0x174427b834507a6)))) (q (q (q (w 0x199421f815503a3 0x17fc30386090cce 0x23424984a50c5a 0x129431689390a02) (w 0xee211fc5010926 0x269433e81d9140a 0x83c0aa855f09ee 0x75c11086910d1a)) (q (w 0x12943168443047e 0x10fa0ecc5010926 0x181c304866503a2 0x18b42e883d70662) (w 0x19540aa849309ee 0xfa41e841d18f96 0x10fc49a83a30a62 0x17fc30486670cca))) (q (q (w 0x8fe2ae84fd0c5a 0x5ec15e802912f1 0x171214ac55d09fa 0xa543e742b78aa6) (w 0xbd401081e285fb 0x8e43258279029a 0x154c15b85c90b26 0x15a4198893505fa)) (q (w 0xff411f86910d1a 0x2544316869909ee 0x5362ae849309fa 0x14c429683f307a1) (w 0x199421f89350746 0x18b42ff86090cce 0x53211fc55d09fa 0x81a0a6c1d102aa))))) (q (q (q (q (w 0x2c1c0e8c7cb0caa 0x234221814d0abe 0x124c252862d01ca 0x11020a6c0e503b2) (w 0x110c23481d98942 0x179c06b8aec840f 0xd1412c85a71496 0x157c54a8297151e)) (q (w 0x12840d686550c5a 0x1c7c0a082c6852f 0x1b841058b75046a 0x81c2ae85510c96) (w 0x5343e484a1052e 0x1a640468443094a 0x111a0a0c62d01ca 0x19643218aeb0c16))) (q (q (w 0x81e249823e829b 0x17420a0c1411201 0x1e5211ac49302aa 0x8d611a875906ce) (w 0x1f2c0fb81551475 0x275c49c860b046a 0x17211fc4930c5a 0x161427b81230d4e)) (q (w 0x286a02ec49316fe 0xb1e25282b78082 0x141217acaa50f29 0x74417a81790a9e) (w 0x1a4434685690baa 0x1a244e884f71196 0x1874249862d02aa 0x746249862d0e02)))) (q (q (q (w 0x1e5456880b70891 0x1f2a17ac3450c86 0xf7c11a8129158e 0x182c4658685087e) (w 0x17441a2862d0c12 0x12f42498a1909ce 0x2b2c0bc81a2846b 0x1f043e787cb01c6)) (q (w 0xf940948ad10892 0xbd411a868d142e 0x190c4eb862d0a36 0x286427385d1068a) (w 0x23411f808d0926 0x8d61d183d08347 0x182411fc97b07a1 0x12cc11a843f05fb))) (q (q (w 0xadc249862d097a 0x228a0d1c1a3011a 0x4a215bc3d105ea 0x232c312843f07be) (w 0x1f2a17ac62d0c12 0x15f434682f50eb2 0x12cc15b855907a2 0x124c3168643097a)) (q (w 0x394046844303a2 0x74631684930e02 0x1c5a15bc1b3151d 0x2b444e8860f01ae) (w 0x7b432a815503ee 0x68a17ac5a70366 0x39417d82c703a2 0x6645ba88b88347))))))) (q (q (q (q (q (q (w 0x260c44d81d9108a 0x205412684a108d2 0x7463cf808d1606 0xc40a2891715a1) (w 0x744547842703da 0x1f243cf87db0942 0x110c0a082fb0346 0x21c3f3862d01ca)) (q (w 0xeb41a5414191be 0x173c091805b0cee 0x18b4475897d106e 0x38c05441a382aa) (w 0xa5433981d1878a 0x110c34c8155094a 0x1a6436b801b10de 0x14c20ecc0e50282))) (q (q (w 0x183c28c80d715e2 0x19540d981f713ea 0x6dc06b802c852b 0x1c02583b500d2) (w 0x10fc02b8053046a 0x18243328123013a 0x18b41ab88eb12fa 0x10fc1d48006805b)) (q (w 0x27d4308828f01ae 0xb6316802d03ee 0xb42b382950345 0x7dc0d1402d82aa) (w 0x226c21c8611046a 0xb427284bd0966 0x1b5c24d808d0886 0x6c17d80e50d32)))) (q (q (q (w 0x21c3f381d90282 0xb436587ea805b 0x172c34a402d8282 0x18344e6852d11d6) (w 0x237c01640698c12 0x17442c28206805b 0x1284389816b0d22 0xdec4d787c9116e)) (q (w 0xfdc29541418c5a 0xea4285805d07e2 0x11a40b585d1046a 0x199421f889b0c4e) (w 0x2924348868b0c12 0x18b4221833d0942 0x5ac1d0405d8caa 0x22dc17b84a10347))) (q (q (w 0x50402e81d98f92 0xb41bd80e5011a 0x75c110405d8c5a 0x22dc25081418d22) (w 0x18b41bd89af0f92 0x81e0aa867c83af 0x53444d84a508d2 0x101c34888cb0c12)) (q (w 0x110c19e84a1056e 0x234016805d0c5a 0x1740eb81d901ca 0x176316802d06f6) (w 0x128434886090f85 0x18b40468443067a 0x394016805d09a2 0x227c12d405d92ae))))) (q (q (q (q (w 0xcf409186f5106a 0xb94489869a83af 0x24fc3cf41d9835a 0xcf425081d91606) (w 0x23404387f90f92 0x17436686cf01ca 0xbd2016c8df005a 0x176547829705f6)) (q (w 0xd2a016c02d0f5d 0x5ac389869103ae 0x75e250833d0d9e 0x75a0a6c1b30299) (w 0x106c4a241d9811a 0xb2110c4a10cca 0x1b3c0d1402d8bd6 0xcf40a041a3867a))) (q (q (w 0x68a0a0c4930d9a 0x154c1e242958926 0x20540c187ce856f 0x38c15b862d1056) (w 0x38e072802d0152 0x38a0c1c2f70345 0x126c51440e38bd6 0x200c3fc84670d82)) (q (w 0xb4043844301c6 0x198c44881be81c7 0x267456481be8347 0x1720dfc6630942) (w 0x110c55c862d0942 0x75c0a0818280bb 0x18b4247808d00ba 0xb407280e30942)))) (q (q (q (w 0x1b42be8a0c80bb 0x198c32684570e3a 0xb4071848f00ba 0x1740d1881880bb) (w 0x17601680e3091e 0xf443e28aaf1145 0xd2425284b10386 0x1934129871d00da)) (q (w 0x17440187f90cc6 0xb404380e3091e 0x1b601687f480bb 0xbc019893b0ee5) (w 0x2dc06b80ed000e 0x2462019c1ad0126 0xcc3d282fb006e 0x1f840a4864d06ea))) (q (q (w 0x288c10684a11776 0x110c234889b0c22 0x174036808d09a2 0x21c3f3801b01ca) (w 0xa5c03487c28067 0x1954316855f035a 0x7dc59240698942 0x226c05b86090c22)) (q (w 0x18b401b846901da 0x1f9417d81490942 0x17426880690f52 0x218422180e5011a) (w 0x97202ec02d0066 0x1743668a6902a6 0x18b4019802d0942 0x1f1202ec01b056a)))))) (q (q (q (q (q (w 0xd2425281c3163a 0x198c35f82530e3a 0xcc2de805d1006 0x712016c02d010e) (w 0x94c38e8b4d01ea 0xce32686630d7e 0x176008800d00e9 0x762034c02d0869)) (q (w 0x54449e406d8c5a 0x3b602f807481c7 0x2f8207ac03900d1 0x124c27d834f0956) (w 0x2a3a0a0c6cb08c6 0x1d620c1c69108ee 0x1b7457f41c394ce 0x199c2bf871a83af))) (q (q (w 0xa0a0ecc6910d26 0x18ac5604253875a 0x29425085d084bb 0xade3288a32852f) (w 0x5ba163c27f0c29 0x7620b7c5770ab6 0x76631684a102a6 0xbd6301861105a9)) (q (w 0x1dc20ecc33d03b1 0x2e416342f78802 0xc5e2cb87be858f 0x15cc1e8836f1341) (w 0x15fc10085e48663 0xddc0e2434f87d6 0x12845de41c58cc6 0x199411a435d8c5a)))) (q (q (q (w 0x134a1b3c19d11ba 0x230a1c2c6930ad2 0xe2e316843f011a 0xe7e28b8737087d) (w 0xcac50382690b59 0x7041a788d484d3 0x1c72195c5a90ca2 0x2ac34b434f8962)) (q (w 0xeb61b489a08743 0x272c446820303e1 0x15842bb86070cce 0xf260e286b88407) (w 0x94a103c4bd040d 0x94e249862d1736 0x2062101c20306cd 0x248a106c7db041a))) (q (q (w 0x14e43c443678b26 0xed429a43ed8ef2 0x294a1fbc5b3036a 0x23421f86030476) (w 0x18b416082930692 0x94a05cc0b90c7a 0x2dfc348857d0c12 0x8ee249862d067a)) (q (w 0xf5c149c38f09f5 0xa4c31342c18d22 0x1824129843705e6 0x124c316823b0582) (w 0x8d417e82828477 0x1e942a087a284a7 0x5c449342838a8e 0xb062cb87b48527))))) (q (q (q (q (w 0x18745aa84a11081 0x9b2179c51b0b3a 0x66c52b8a150692 0x146c2ce82f30f42) (w 0xdd403f853c8337 0x9b62e1879500ff 0x66c13686370f95 0xc94523419b968e)) (q (w 0x68c136c62d0f46 0x2a2440d42f38cc6 0x2d1c331827f05e6 0xf44195886a85e7) (w 0x1924282841b0ad2 0x9b43e6817904fa 0x18b427f859d0f46 0x9b630e8b470cc6))) (q (q (w 0x9b438e84a510dd 0x9b60cd82f30cc6 0x9b440d81bf0f95 0x1e4a0cdc19b05e6) (w 0x241c4ea41bf8b2e 0x1bac0df426d8d72 0x241c2458330837f 0x198c3dc86ed10aa)) (q (w 0x6fc019c033168e 0x131442a41bf8c5a 0x2a344d083d10916 0x6fe5a381bf0f6e) (w 0x9b203fc07f0f55 0x14f2136c6630dda 0x2d1c03f826d0b26 0x18b4019819b037e)))) (q (q (q (w 0x29741e840338336 0x2c24234836d0956 0x1f2c3db865103de 0x2d1c0cd81bf0066) (w 0x3d440940338886 0xc54250838480ff 0x9fc3d4866d148e 0x11d409f419b91be)) (q (w 0x104c1e8895b026e 0x55c206826b00e2 0xd43c88777018e 0x8e41fe81cf1506) (w 0x164c2b485e10bbe 0x1f4c0bc853d09aa 0x158c46f853b0f52 0x9f452340718a36))) (q (q (w 0x31c0c18925062a 0x1f4c03484a1151e 0xa4431687a9104e 0xcc0cd88df00e2) (w 0x1c40e1879e80e3 0x1d0c07a881a80e3 0xa4403888111042 0x165c3d740338066)) (q (w 0x1eda019c03300e3 0x261442041838b2e 0x165c3d6419b82f2 0x70e1968268837f) (w 0x8d20e7ca490f2d 0x5bc1cf8b0b0386 0x1824332833b066e 0x10cc0ce82a10c0e)))))))) (q (q (q (q (q (q (q (w 0x18b4043867109b2 0x12842bb85010b7a 0x1e8a0e1c03311be 0x7be2218969142a) (w 0x55c033823900f1 0x1e4450a84d7070e 0x1ddc1fe802f006e 0x209c47983c1078a)) (q (w 0xff411c85e484d3 0x4fa136c4df070e 0xfac206875d017e 0x2fc16e42f387de) (w 0x88c12f875d0ec6 0x52c17985e513da 0x164c13681430292 0x2204350886d0692))) (q (q (w 0x16740f78269094e 0x5bc1c583a9046a 0x10cc31e862d0522 0x18242ff85770de2) (w 0xc540ce86650cb2 0x1bec3df40bf8542 0x28543dc41ef8866 0x129c150862d02de)) (q (w 0x12842cb80bf03de 0x2bd205fc0330386 0x19c0ab80790402 0xdc01a87870eda) (w 0xf041e283fd005e 0x5bc579838b046a 0x2fc3cf862d0522 0x67433286670c12)))) (q (q (q (w 0x128405f82c10066 0xd425082a0806b 0xcf43cb40338066 0x2fe19e87dc806b) (w 0x28242b489d70eaa 0x5620b7ca3d006a 0x1d643df415985ce 0xee20e1c8210f52)) (q (w 0x159c296852b036a 0x263450387a3036b 0x7be22187a50f2e 0x281a05fc759017d) (w 0x2fc3d68a27036a 0x129c350859303de 0x17fc30386590386 0x110c0b788410d1a))) (q (q (w 0xd0c4eb863d0c5a 0x29243d6416f8066 0x1a144eb81cf017e 0xd0c31683cb142e) (w 0x2fe250803302de 0x29c20b7c143150d 0xff4202875f02ba 0x814108816f09c2)) (q (w 0xf8423e892f0b1a 0x1e94316886b109e 0x5b60b6825a836b 0x1d7c48d8143052d) (w 0x73e3d2862d02da 0x1e8c0e7859700d1 0x1964352898d0692 0x1e9431e862d0d22))))) (q (q (q (q (w 0x110c0da89690f52 0xc5a0dac7970942 0x20842b481cf89a6 0x1284316884f0d26) (w 0x1f920f7c9d7036a 0x7be31681ef0622 0x206c3b7816d00d1 0x129c40e898d1236)) (q (w 0x1d82108c6910cb2 0x289c48d806902da 0x15a410884d30f76 0x1a941a486a10d26) (w 0x1964253863d13ae 0x206a0b6c62d0d22 0x289c2698b29131a 0x10dc04680f101ca))) (q (q (w 0x1bf42c68627087e 0xd240b681431106 0x275c31e86a50d42 0x18243498569094e) (w 0x165c31686910cb2 0xcc05f81ef036a 0x134c0df40e58942 0x12843ee86930ad2)) (q (w 0x275c05f81b501ca 0x21643cc40bf8066 0xcc05f8315070e 0x1eec0cd882a81cb) (w 0x29421f40f1903a 0x1d543df416d8c5a 0x5b430189591042 0x16342e383dd0b26)))) (q (q (q (w 0x5b60788569041e 0x1e2a0cdc8410385 0x5b4034877b07da 0xd24078819b0ad2) (w 0x275c51e88590702 0xbc2078c597062a 0x71425284d70ad2 0x1e943d484451082)) (q (w 0x18b4072814901e2 0xcc4eb80bf0c7a 0xc4205fc8df0942 0xc4441540e58c5a) (w 0x73c41040f18c5a 0x1a4c34885690cc6 0x1e644eb84a10c5a 0x15a40a3416d91be))) (q (q (w 0x2fc0b641478d26 0x1bb449640bf8066 0xcf43f2416d8f82 0x18f416384348337) (w 0xcf40d187de836b 0x6fe1a18a088347 0x25ca0d1c1b50345 0x198c45b892d056e)) (q (w 0x198c0d1816d133a 0x6fc4208583133a 0x80413a416d8336 0x2fc250816c8337) (w 0x2df41ce4035806a 0x1d7c35c815d0b26 0x138426e8405094a 0x8e41b385c682db)))))) (q (q (q (q (q (w 0x1e8c57e816d02de 0x11f44978a5d0c9a 0x117c435884f0ad2 0x18b43d287970f52) (w 0x39601a80e482db 0x20ac4ef8b650eed 0x5bc0ae825a82df 0x1a4c2b4858506b6)) (q (w 0x29dc3f2862d0942 0xcc01a816d01ca 0x22b201ac8df017e 0xcc3f840e58b6a) (w 0xd452f879882db 0x10d20b6c16d062a 0xd40b6816f8292 0x68e50a882282db))) (q (q (w 0x196443687cf029a 0x161433381f1094e 0x137423e86930d22 0x5b407884a70c5a) (w 0x53601a8033017e 0x19941e883f70345 0x1a2c00385830bfe 0x27b404e86930d22)) (q (w 0x1e343b984a10142 0x5340a181490296 0x5b407884a70c5a 0x28601980bf006a) (w 0xf4205fc62d0b21 0x17fc3328a7907ee 0x18b434880bf14de 0x15540a340f189fa)))) (q (q (q (w 0x5b405087990942 0x6d43e44035806a 0x164c38c81c11026 0x1ed41c085c70692) (w 0x21044ce85690b2e 0x93433183151606 0xcc40a8819041a 0x28625080350f3e)) (q (w 0x27bc2b4856515ad 0x204c0a3c62d0a36 0x1ed43ac881101ea 0x2845818597068a) (w 0x205419e87db049a 0x128401a879f0066 0x18b418888188143 0x1db20a6c0350142))) (q (q (w 0x8e41278349162e 0x204c2ca81470d46 0x1a442c2865901ea 0x1e7c31e862d0d26) (w 0x2840198035102a 0x1ed42698811029a 0x128452485970ad2 0xd4581879f0fb6)) (q (w 0x27bc03f41478066 0x51c126814d0ad2 0xd4148879f102a 0x165c34987b50066) (w 0xce05080350942 0x48c53a86091521 0x18b405281650b9e 0x29d201ac33d0942))))) (q (q (q (q (w 0x48c2e786bb1286 0x1fe29280b1072a 0x28625080b111f5 0x29625085cf14e9) (w 0xcf4250862d00fd 0x1f542538a6280ff 0x51e268803310de 0x5361a184a11531)) (q (w 0x290a0b2c9f10b8d 0xd0c39f416d8496 0x68e250862d0162 0x134401986bf1755) (w 0x1ebc48a80a0836b 0x18b43f882510eb2 0x1b5c33187990a9e 0xcc0a3837b036a))) (q (q (w 0x1e42050c7ed09a2 0x6fe35f84a7127e 0x6fe0df893f0f19 0x29d405b858513c1) (w 0x6c3b389150896 0x1b5c18a866304a2 0x1e640df85bd14be 0x18b401c886f094a)) (q (w 0x28426880330c7a 0x51c0b7814706f6 0x51e17188f68143 0x28605081b51621) (w 0x7620b7c4a10865 0x198c4f841b58d9a 0x1fd432883750a3e 0x129c252863d0036)))) (q (q (q (w 0x1a43f781bf90de 0xbac29241c18072 0x128405880e28387 0x1f3c1288763039f) (w 0x2bbc33186750f82 0x129425387d301f2 0x17ac31687cd10de 0x7040f481bf0382)) (q (w 0x15343ee40f98142 0x7060dc80f8837f 0x3e20ecc67301f1 0x2ab403441ef8cbe) (w 0x150c413420d943a 0x7bc07c816f11be 0x3e446f8a2e82df 0x28400d816f12ea))) (q (q (w 0x284221816f041a 0x7060e0816f8036 0x82a0ecc16f03b1 0x1c8403480cb06da) (w 0xfcc4e583b90052 0x764325817b09fa 0x14dc00d816f0382 0x28622180a101f2)) (q (w 0x8d2065c6cb0b2d 0x2843f540f993a2 0x1ebc3ac87ec82df 0xe7a0e0c59d0f32) (w 0x81c11a41d992de 0x181c304866503b2 0x7042bb835113ba 0x165c0b784930c5a))))))) (q (q (q (q (q (q (w 0xc0a0e0c16f0d96 0x2e243d341ef8b2a 0x7bc3d442078ce2 0x10d404187a5040e) (w 0x1fbc0e08b1102de 0x81e3168ac48383 0x6c636081c50361 0x42a0e2c41b128d)) (q (w 0x35c16e410b8286 0x8364e883d08417 0x12940aa86890442 0x5bc24986cb142a) (w 0x3242b484568423 0x22ca064c16f0fea 0x21cc18a86c10172 0x2044249862d1042))) (q (q (w 0x16341ee81830142 0x115c3608873041e 0x32440888210926 0x10d410880a10c5a) (w 0x32625487f08173 0x2e610880fd0172 0x1b2c249820313b9 0x251c2da83d081fb)) (q (w 0x29040d884bf0792 0x18b422b85830d82 0x2e40b787f50926 0x2e40b780fd0192) (w 0x5bc07e81b90382 0x2e63f781c10172 0x55405286091525 0x28401a8786814b)))) (q (q (q (w 0xb201ac0330d9a 0x1b3401a80df00fe 0x2843ed80b90066 0x1e1c15c80f48067) (w 0xcc05087db0172 0x37c0e1802c806b 0x2e43ed8033006a 0xbe4292402d8142)) (q (w 0x2e201ac2b50067 0x53c0a6407f81ea 0x53603f80ab0c5a 0x5440ba816d0ed9) (w 0x1e1c03481a3040e 0x28405c879f029a 0x1e1a016c02d06f6 0x14943e482ef1712))) (q (q (w 0xb4050807f03d2 0xb605088110a9a 0x2492050c07f0196 0x6dc10540cb96ea) (w 0xd0c24980a4829b 0xb6050807f005a 0x6b417086550e4d 0x1fc058802c8143)) (q (w 0x18445c78694805b 0xbb41d082a90c16 0xac2052c3370c5a 0x1a520a7c6950a1a) (w 0xfdc46d87470a1a 0xe8c1d4800707a2 0x1824308841d0836 0x2ecc0528a730c06))))) (q (q (q (q (w 0x18b433884630156 0x296148849309fa 0xd0c05f86cf0065 0x5bc03f80a50926) (w 0xce15a80b9005a 0x2fe3cb863f0efd 0x1a4c2c1858501e1 0x23405f86cf066e)) (q (w 0x1fc05284930066 0xce05c802d02de 0x145a05fc59700fd 0x35c15280070752) (w 0x236c4b5892503ee 0x13f431686870d06 0xa1c05c8655005a 0x2745b9892481e3))) (q (q (w 0x29143b28169039e 0x3c415881750322 0x1f0458887e1050e 0x2fc36786cb0f2e) (w 0x124c3168671114e 0x5bc03f80a50522 0x2c401980b9005a 0xfdc46d403380fe)) (q (w 0xea411a814f000e 0x1824308841d0836 0x2ac5d98a730c06 0x124c27e862d08c6) (w 0x2e40168035013b 0x5bc019837b00fe 0x1e5414380ca806b 0x2ae1a1807e814b)))) (q (q (q (w 0x2dd44b58ae5000d 0xa1c0f8866706d6 0x18b43ca80a50caa 0x20c05c802d09fa) (w 0x1fc016818f0322 0x18b401a80ab153e 0xcc1bd807f013a 0x2c405c802d02de)) (q (w 0x8a40ef403380fe 0x24d40f889c70a32 0x18141458289000e 0x247c1a1814e806b) (w 0x154449080350162 0x62443e84931396 0x1fc2ae862d09fa 0x2e4016816f0066))) (q (q (w 0x14a41f985b8805b 0x1824574845b045e 0xce32886b70d72 0x241201ac54514d9) (w 0x9ac0f8407f897a 0x15ac2a585c6813b 0x2ae468880a814b 0x18a205cc4871785)) (q (w 0x88424381550986 0x57c31440bf8072 0x3c601582dc8197 0x53e36784af017d) (w 0x5b63d880870f65 0x2fa0b7c5f50e51 0x81444f40bf8966 0xcf417388cd0736)))))) (q (q (q (q (q (w 0xd6426d879c8307 0x5b42b48087100e 0xcf4348862b110e 0x5ac332835d090e) (w 0x68e367814f0e26 0xd642b784d30f35 0x68c3fb87fb00d2 0x15a40b6862b0306)) (q (w 0x1c4c0b5835d0d22 0x121c443814f067a 0x1f9a034c6cf0cca 0x17fc4dc414f805a) (w 0x11e413b891d05aa 0x1b3c0c7889f0732 0x5cc55f8287066e 0xb7c0ca816d85be))) (q (q (w 0x60e3678671159e 0x1da4018854f161d 0x1fec3cd81790f06 0x18b437987f701b6) (w 0x5cc0a785f50bfa 0xe24590889e832b 0x26b416c82d30c16 0x29140e587ff0332)) (q (w 0xc40bc854f01b6 0x1e6c3fd87b10cae 0x1b3c3fb87830ed2 0x6540b98183029e) (w 0x8ea0bcc195052a 0x8f20cac6cf08ba 0x1e74403854f00da 0x1b3c24981950f66)))) (q (q (q (w 0xf4425a867c832b 0x48c2e781a387ca 0x23419e871302d6 0x1fec2a786cf047a) (w 0x1fdc3cd87b10936 0x53c0c18179032a 0x274c3b4417980d2 0x156427b83fd0816)) (q (w 0x1c4a0cac4b50f36 0x5ac0ca83d10b06 0x1fdc03486cf0936 0x89a0cac179029e) (w 0x1c1412984b50dde 0x6c632b841908ba 0xff420589d30ed5 0xdc077814309ee))) (q (q (w 0x12f43ce84930ab2 0x1a40d8878500da 0x18240ec406d8d9e 0x160c3468b7f0c0e) (w 0x124c036823507a2 0x60c0bc862b032a 0x25740a780690d9e 0x23c55487b280db)) (q (w 0x1daa0bcc087011a 0x5b40b982b30216 0x1e74367862f05be 0x21c3c2817912ba) (w 0x18e4407410b80da 0x257452a879c82db 0x1b4043878502f2 0x2dc01880ea8307))))) (q (q (q (q (w 0xcf412d88890ed6 0x18ac2c2889f0936 0x1ecc3ce84db100e 0x1c4c2b481830286) (w 0x21c3c281790216 0xc6367806d12ba 0x1742036c86700d9 0x1b404681230346)) (q (w 0x126c19e871302d6 0x1a601880690d9e 0xc444f80db1111 0xcf4389858502d6) (w 0xc624d80690d9e 0xd640b981590e49 0x5c417386cf0526 0x17ba018c49b0062))) (q (q (w 0x17d442540698c9e 0x2e625780b880db 0x3ae30d861d0f61 0xef2085c48d0389) (w 0x12dc4284159889e 0xac388416b8c9e 0x21c3e2402b9162 0x10ac3ec41718f8e)) (q (w 0x21c01687f882e7 0x60e18f838082f3 0x1b7a0cac57704b9 0x12dc03441a38822) (w 0x29612680a480d3 0xeea0d8c0b7107d 0x36c4f041c187d2 0x71602981188387)))) (q (q (q (w 0x73e2f185f10cfd 0x4a0f4c4af08a1 0x15e42874013802e 0x60e1268182802f) (w 0x2292101c48d07a1 0x127c101420591fa 0x81e24283d08407 0xe1a105c4911441)) (q (w 0x20e20fcc1fd03f2 0x66455d41fd89fa 0x13ec257873c8423 0xfd439a422189ea) (w 0x266c1058206844f 0x120a103c45d0442 0x15e4470420b876e 0x10da110c3d1046a))) (q (q (w 0x1ba41dd4239893e 0x195c22d41c7838e 0x10ac3d8423b81b6 0xac1dc423d8f66) (w 0x271435e402b9162 0x1a542e586908497 0x131c3278aaa849b 0xec076424f8b52)) (q (w 0x70e0a881c284a3 0xb62129c0d9027d 0x96e32b828f01aa 0x1a8a12ec0af0875) (w 0x1234515425f843a 0x2c6c5a5809c84d3 0xca41cb409d809e 0x9d602f807684db))))))))) (q (q (q (q (q (q (q (q (w 0x2d0213bc6170e5d 0xc2c0b042898cd2 0xa5611985ba8527 0x4600883df0755) (w 0x1f4004801d000d 0xc141008160852f 0x155c52787f882c3 0xf9a01bc0370ffe)) (q (w 0x18f40b640bb8176 0x15644d1878c82db 0xfc459a42018ef2 0x53c3f942a18772) (w 0xab416588f4829f 0x8cc16e42b3850e 0xade32a81b30486 0x1427e82bb1071))) (q (q (w 0xb2415642b98842 0x27f215dc287060a 0x13f40b189eb054a 0x107430480030c66) (w 0x14b2001c0850842 0x20400182bb0572 0xe31984fd0caa 0xb741f980d50771)) (q (w 0xc3400288390a5a 0x13f414380030c26 0xa12042c6330caa 0x27c03e89eb054e) (w 0xc2418680850566 0x19540018613061e 0xe319828709fa 0x1444107809b0561)))) (q (q (q (w 0x13f40d981f1031e 0x2160018633050e 0x1ac4288857b0529 0xb6430981f1054e) (w 0x1f404082b705ba 0xfcc0018633050e 0x13f4042852d1072 0x83c158407d8caa)) (q (w 0x206319818f0a22 0x2040f880d1056d 0xa1c27e800300fa 0x64414289e48007) (w 0x6dc003407d8c66 0x195403e89c90a62 0x1f6001828709fa 0xac40f8842313e5))) (q (q (w 0xee4142857b079e 0x18cc00081910a22 0x9344fc850e810b 0x16ec46d8577156e) (w 0x14b401483b5056e 0xa1c32a81b71072 0x1c27e82470c66 0x21e43cf409f8006)) (q (w 0x1fa4170827b0ff2 0x1ea443c880281ab 0x1f417080d5101e 0x16cc1dc883880fb) (w 0xac446d81b30486 0x27c0008191050a 0x27e319828709fa 0x20b440688df102d))))) (q (q (q (q (w 0x7c203ec07d013e 0x204158858f065e 0x14542888285074e 0x6dc0038191010a) (w 0x1954296852b0486 0xc319828709fa 0x22446d8986810b 0x192433185b106da)) (q (w 0xa1c27e8247013e 0xeaa044c0850c66 0x163c46c85110322 0x24443098423079a) (w 0x18cc14384fd0caa 0x2142d180890006 0x63c1428080813f 0x356319828709fa))) (q (q (w 0x143c2e585cd09e1 0x11cc23783cd0756 0x1f418686130846 0x265c17182dd08ce) (w 0x6dc41c89950052 0x18cc14384fd0caa 0x58e04285930006 0x32e23e84a50195)) (q (w 0x7c40018163000d 0x13c20b1c0d5013e 0x184c1e8847308de 0xc242d285cb0b9a) (w 0xac403e84670b1e 0x14542888285074e 0x27c0b183130322 0xa1c27e865503e2)))) (q (q (q (w 0x22404285930c66 0x1d4c41c407d81aa 0x1f40d985b3056e 0x1f6042828709fa) (w 0xf42042c63316d9 0x184c20d8235002e 0xee401482dd061a 0x7c431982870a52)) (q (w 0x1f427e86e7010a 0x1a00bc5a50caa 0x2260db80858322 0x22404fc2c5000d) (w 0x5c2988089836e 0x195403e84fd0006 0x1c0c8809e802f 0x13f4044852c813f))) (q (q (w 0x22632a807d0006 0x63c04084310a29 0x265c358836d0c26 0x20e401482b705ba) (w 0xa1c27e809f036e 0x195403e80030c66 0x5e04480170112 0x1f627e8003013d)) (q (w 0x20632a83b7112d 0xf4419785a50b1d 0x2b641d382b10a22 0x18cc27e8007002a) (w 0x22404285148113 0x6cc06a81f111a6 0xa1c32a85310a56 0x20403e80030c66)))))) (q (q (q (q (q (w 0x163a042c4fd002e 0x184c0d989cd0d0a 0xf44469841f03e2 0x144414283a70562) (w 0x35400381910a2a 0xc31982870caa 0xec427e808100fa 0x122001c017010a)) (q (w 0x1d72001c0030aba 0x96c00340178402 0x41c25980d28093 0x21632a814c80fb) (w 0x227c193818f14d5 0x3744ed40898c66 0x184c35882dc81ab 0x20340c187d8829b))) (q (q (w 0x143a0b1c80b0f3a 0x4440f84183846a 0x175c57381850223 0x1f9a0c7c6550aba) (w 0x58e0b182018856 0x15744858185007d 0xdd425f866e807f 0x60e3188182841f)) (q (w 0x58e16e834902c5 0x31404680eb053d 0x6dc010809304fa 0x5d41db8b11047a) (w 0x60c014803f0006 0xf44020858709fa 0x17f40b140c5800e 0x8f406288e30a22)))) (q (q (q (w 0xf4400185870306 0x11b401f8b11076e 0x13f400381b70052 0x195457381110caa) (w 0x3160038029036e 0x44627584e911cd 0x145c0088b1900e9 0x1b642c1887d02ae)) (q (w 0x7c411b804d0222 0x1af435a85fd051a 0x64c1b68ae905ba 0xf4400184fd0caa) (w 0x11b401f80250042 0x149c00381b70052 0xf6c1ab4011818a 0x128c34a411183da))) (q (q (w 0x13f408885170c8e 0x442c3803f0006 0x2ba416e85fd07a2 0x19540038029036e) (w 0x4410786d88023 0x9432a8ae90d6a 0x149c0db802908da 0x461ba8007018a)) (q (w 0x6dc42e800305f5 0x31600880070052 0x57403983d900f1 0xf6405d41118e46) (w 0x2ee1f183e507be 0x16c435a8393046d 0x7fc293871882bb 0xe720b1c4fd0726))))) (q (q (q (q (w 0x149c288864702a6 0xb4c0b184fd0e32 0xb742fe800315d2 0xa432a81b706c6) (w 0xe541c84163800e 0x17f405d80b502c6 0x7c42c384fd0006 0x9457482d302ba)) (q (w 0x6dc1b182dd051a 0x2ee00380290caa 0x5c04780370f35 0x2c4411e80eb053e) (w 0x5d435e86b509c6 0xf6c28785170a4e 0x7c42c380bb09fa 0x17f4146811102ba))) (q (q (w 0x2ba416e82d304fa 0xc32a80c506c6 0x841db83d1036e 0x4400380250052) (w 0xde3088238802f 0xb744e4836305f5 0x5c3188235006e 0xf440db80030caa)) (q (w 0x4400380290082 0x18c411a818e8023 0x14440c28a7a802f 0x63c0a683dd051a) (w 0x192c2ae84fd0caa 0xdc2fe8092806f 0xa400880170846 0x1c1e881b7076e)))) (q (q (q (w 0x5e3188b928023 0x56201bc6c70759 0x12e441e40bb8052 0x3ae0af85da818b) (w 0x222088c41f03d1 0x15040f7408986be 0x5660a88962829b 0x20920aec63103b1)) (q (w 0x23c3de41638a86 0x133c2f941838f1e 0x21d40548349016e 0x63e30d863d0cb6) (w 0x64e24484b31265 0x7663628669069d 0x60a0f4c5451049 0x243a061c08d0186))) (q (q (w 0x14dc2d181d90e7a 0xb3435b41838d8a 0x77c0f281bd08b2 0xf4400686690962) (w 0x102420783ab0002 0x15ec28981850bd2 0x60c2ce865f04ca 0x60e362853703da)) (q (w 0x12fc36288570d71 0x6f621584250306 0x10ac212818310ad 0x424244809083cb) (w 0x16a41e885ab03e2 0x7945058603037a 0x10ac25f84250306 0x56c23340918d8a))))))) (q (q (q (q (q (q (w 0x110c084c4f709e2 0x12fc04886c5081e 0x2460488499084a 0xaf400280010021) (w 0xf341e584fd02f6 0x462a98828800b 0x19cc0dc80050035 0x10ac29b80911622)) (q (w 0x5a420b40058886 0x22d435784f50212 0x119c24488d90bfa 0x401f83d10756) (w 0x192c15e802907e6 0xfe27e817b035a 0xee41e880251181 0x2b43198998804b))) (q (q (w 0xafc00389f704fa 0x4e40cc810311ca 0x16bc1fa83b50a5a 0x215c1bb8185004a) (w 0x2dc0aa897f0692 0x1b8c32684fd0152 0x21bc252863d007e 0x2c4433981b9000a)) (q (w 0x110c21280870a6e 0x2662012c42b0122 0x9f431980a994b2 0xd2447282bf13ee) (w 0x29ec0c289550276 0x13f458885370602 0x2a2084c1b90ce6 0x9fc4fb86330312)))) (q (q (q (w 0x2a63398b1104fa 0xb0c0aa80b70211 0x6bc0d485af0152 0x9429880ff0332) (w 0x21bc252803f0dc6 0x6e427e864d000a 0x110c0488b110ce6 0x14dc04384250c7a)) (q (w 0xaf400d40058856 0x2c4429b8443004b 0x10ac0dc867309fa 0x247c0c489fa807f) (w 0x27da048c4fd0c66 0xfc0008091089a 0x109458886730372 0x219a01fc42b0a6e))) (q (q (w 0x2e343c840a98186 0x110c3e9889d05d2 0xba40c780a88187 0x192c44e86550b26) (w 0x30c00d80870886 0x142f581af007e 0x14dc21280910f5e 0x1e4a000c0010856)) (q (w 0x162ac87950006 0x10ac000843d089a 0x9400240019502 0x14dc2218867011e) (w 0x421e842b09fa 0x1fba000c4351502 0x621580010a86 0x1624d83430245))))) (q (q (q (q (w 0x9616f889f05a9 0xfe3eb80010fb1 0xd6c1948053023d 0x1b2c5bf409186ca) (w 0xfec11985b68153 0x30e06c83b3027e 0x1c52c804f0009 0x2b7207fc16914c2)) (q (w 0x23ac53a4109811e 0x56e2538b008273 0x5ee27a83d509f1 0x60e083848908f5) (w 0x63e33481070495 0x6a633484c50d6d 0x23220d7c5f7166d 0xeec4c841bd850e))) (q (q (w 0x7be1d2843883cb 0x2bd20ffc9e7004d 0x18c4560420f84d6 0x8f602989648473) (w 0x332019c0db0065 0xdc01540cd8ca2 0xde24a8bd68057 0x1792121c3cf0511)) (q (w 0x16a420486b902c2 0x121c24b83d10976 0x198c4ee8577017a 0x91e25d85be817b) (w 0x216a125c3270f5d 0x1b2c45e424d8b46 0x17ec301814684d7 0x7ae20581ea828f)))) (q (q (q (w 0x90a110c6310441 0x12cc0c142438982 0x9ee141842a8307 0x200a13fc2df0f5d) (w 0xb4a141c80f0002 0x1ff2142c01f003a 0xa62144c8090002 0x7ee191827703f6)) (q (w 0x1c320bcc1791009 0x17c41514277898a 0x2504091428d853a 0x16941d88278852b) (w 0xf4410181ee84f3 0x48c093812083df 0x94202dc49f00b6 0xddc09e412182ae))) (q (q (w 0x25040e2412780ca 0x19a40838675008e 0x464029804682af 0x199400b41c5824e) (w 0xc7c60740178836 0x1f3c1c6876284a3 0x66c4328122853b 0x17403d806500ce)) (q (w 0x13c0a88015001a 0x5619a87ae801b 0x19ea02ec235086d 0x66e35985e50cb2) (w 0x90214fc4cd1189 0x13340e6424188d2 0xa9e2fb834a839b 0x258403980210381)))))) (q (q (q (q (q (w 0xf420e0c22700a6 0x13c56983a504d2 0x1eba134c1510406 0x103c13542b38162) (w 0x16ac28e86b484d7 0xaee2658a128573 0xf4215ec0a30f5d 0x71a0d4c9a10352)) (q (w 0x1eba0e3c3cf0982 0x68c4aa428b8516 0xa520d1c0eb0276 0xbe415540b18162) (w 0x19e41ba85fb0c22 0x18bc3048694852b 0xa541bc86d30476 0x7d414d429588ce))) (q (q (w 0x18740fc83870546 0x2d2c47541f5863a 0x64c1e888a300aa 0x57c20a86cb13a2) (w 0x17c4b041f98936 0x4c4048429b94b2 0x2461ad826712c2 0x15408f816100ed)) (q (w 0x12cc09a813307a2 0x4ce0af807f09e6 0x4d607a814d0ff9 0xf4426182678fee) (w 0x57c03f81330822 0x4ce24d88030ffe 0x1fdc3ff82910269 0x226423341359006)))) (q (q (q (w 0x4d43d78343023a 0x41c26181930d82 0xa5215fc15f0936 0x89439d82930b12) (w 0x3b403b803d0042 0x22640988105025a 0xd0c002811f14b2 0x57c24d80910f5e)) (q (w 0x2d2002c4e500aa 0x1d411280e30012 0x26081813100ee 0xf441d9823307f5) (w 0x43402a800701c6 0x4c40818009009e 0x1f140d880d28013 0x14c1e881c300ce))) (q (q (w 0x5845a4409180aa 0x24048811f11d6 0x126c1a4815f08ce 0x18e414884e509de) (w 0x99a004c6c11006 0xa443ff800908c2 0x7aa004c6c11006 0x28c07181590076)) (q (w 0x19c1a1849b02be 0xc2b38aa68077 0xfec07083f9036e 0x3fc1d980d90186) (w 0xf44033803b08ce 0x139400487af000a 0x57c36086cf09de 0x17c06c813f000b))))) (q (q (q (q (w 0x130c35480ff09ee 0x7e424d815f0972 0x139460384668013 0x15409084668077) (w 0x24635484bd07a2 0x24427b80050075 0x7e424d815f0d52 0x2602f87af0012)) (q (w 0x2430f84ef057d 0x562004c7af03f2 0xd0c00480a394b2 0x13da004c49b0f5e) (w 0x57c01d81930122 0x94a01dc05f0936 0x17c0af803b0972 0x13dc25c80908077))) (q (q (w 0x57c01d82bf000a 0x1ff201dc1f90936 0x1fdc05b80f51356 0xec35484c300fa) (w 0xee004829100be 0x24627780bf0d51 0x240fc84c30269 0x57c24d84f70d82)) (q (w 0x14241e840b58122 0x4f4032806711d6 0x7c447783d0817f 0x13c032806701c6) (w 0x191406d87c48187 0x4fc4b880b708ce 0x41408180070186 0x7e405a8005017e)))) (q (q (q (w 0x1f5c36088030076 0x57c24d84f70d9e 0x1fda002c0090122 0x12fc25c88031202) (w 0x160028009894a 0x1e0c0d38b890f89 0x17c44c8307027a 0x28c08e811f156a)) (q (w 0x19940fc87af0686 0x22ec2fd84c30fee 0x1427986a9020e 0xee004815f0936) (w 0x4cc3fe88f90345 0x1fdc01d829101ea 0x13d435486c10986 0x7e4002800909e6))) (q (q (w 0x1eba002c15f0936 0x6343d74009867e 0x2460c087ae8077 0x1eba051c2ab0f5d) (w 0xb6c3d740b5855e 0x30e41787ae817f 0x1eba069c2ad0f5d 0xac43d740e18666)) (q (w 0x3d615487ae81c7 0x1eba07fc8490f5d 0x2b43d741059062 0x26e04d87ae815b) (w 0x1eba04bc0970f5d 0x2cc3d740a7814e 0x41e31787ae8167 0x1eba08ec6350f5d)))))))) (q (q (q (q (q (q (w 0xbac3d7411f8c66 0x4b60c387ae8243 0x1eba099c2e10f5d 0x6243d74135850e) (w 0x6060c887ae82b3 0x1eba0c3c29105f5 0xd043d74189854a 0x64649887ae831b)) (q (w 0x1eba0c9c9410f5d 0x26fc3d741a391fe 0x6c650787ae834f 0x1eba0f5c9490f5d) (w 0x8ac3d741f991b6 0x8ae4f287ae844b 0x1eba119ca610f5d 0x2afc3d742538eae))) (q (q (w 0xa1e29987ae84cf 0x1eba149ca9f0f5d 0x22fc3d742958a06 0xaa659d87ae854b) (w 0x1eba155cb310f5d 0x11943d742ad94b2 0xac64dd87ae855f 0x1eba060c0c10f5d)) (q (w 0x1c1c3d740998132 0xb0639687ae857f 0x1eba161c6f70f5d 0x1d3c3d742c78626) (w 0xb3639087ae8593 0x1eba023c0470f5d 0x1bfc3d7408b8116 0xb7e43b87ae85b7)))) (q (q (q (w 0x1eba170ca030f5d 0x2bbc3d742e3910a 0x28605087ae85cf 0x1eba0aec29102b9) (w 0x2243d740038006 0x27e04f87ae8113 0x1eba012c0250f5d 0x6bc3d741bd837a)) (q (w 0x51e0a387ae835f 0x1eba0abc1570f5d 0x2c43d741c5838a 0xa4614d87ae8163) (w 0xa6e0c9898f008d 0x117420c863100b9 0xbae2f6852080bb 0x64a176c64f1619))) (q (q (w 0xa32093c1c5024e 0x55434441c58c46 0x1c145ef869c851b 0x21c3f940a98152) (w 0x1f7411087e0810f 0x60a110c54d0aa6 0x181405a42ef883e 0x15c415142f18bea)) (q (w 0xbce0ba85068547 0xb4a078c02901e1 0x6a2044c08904fe 0x55425f86c50d12) (w 0x64c01d82928353 0x217c0c382b284ff 0x17dc304860b0482 0x90601d80e2830f))))) (q (q (q (q (w 0xa4e04c804f15ed 0x59217cc49f1689 0x15b412488570cb2 0xbba0b2c1f30d02) (w 0x2b409141f38cd2 0x1b2c27b4249809e 0x2a7410b82ea85df 0x125c45042178c82)) (q (w 0xbee25e89fe85d7 0x9a20aec23502b9 0xb6c3cc40af815e 0x66e23e819a846b) (w 0x9a629689810a61 0xb6e2f580310f8d 0x1dac03882fb02b9 0x181c3048665028a))) (q (q (w 0x3f40a0819d0f0a 0xb6c3ec86cb0926 0x2acc23340718aee 0x158410782730446) (w 0x103c47885e509f6 0xd242c989d107a2 0x199433386a50d42 0x67403686f10cb2)) (q (w 0x2f40b6880f0aee 0x1982036c2db0d96 0x1294038806d097a 0x57643687c680e3) (w 0x103c17784a500da 0x196433289d107a2 0xb6c3ec849b033a 0x1b636580bd101e)))) (q (q (q (w 0x295404680f9054d 0x6743cc87850cca 0x1b424980fd0282 0x1c40ae406d8d96) (w 0x1f6420782ef094a 0x1b405e880f05b6 0x834365819d0cb2 0x126c365819d0cca)) (q (w 0x126c1a8406d82aa 0x1b64072406d80da 0x1e62038c2930536 0xa2c05a40bd82b2) (w 0x182c0694097812e 0x14fc21540e58bee 0x3f60f0879881f3 0x1534405806d100d))) (q (q (w 0x6940c9406d8aa6 0x506099813505aa 0x94a0acc1b10f15 0x10ac0398783023a) (w 0x2c4c03281a50446 0x2fc158804f008e 0x35c06882ad000e 0xaac42f82d50f0a)) (q (w 0x1ce1ba8651026a 0x1e1406d84cb0199 0xdd408e87830856 0x17c0dd40cd8c76) (w 0x132c0e1813f03da 0x104c36c415d86ea 0x8bc11180770d6a 0x127c0c380b100ca)))))) (q (q (q (q (w 0x10ac3c1802d00ef 0xf4402a815d0f0a 0x4d416e8277039a 0x5b657d83750ca2) (w 0x16d40c3c46903dd 0x4a20cec10b1352 0x1d2094c4cd0406 0x45408080e30016)) (q (w 0x61c14980710db2 0x42c09481270256 0x10ac0278783005a 0x3443c282ad000e) (w 0x3340b680db01ae 0xdd4039813315f6 0x52c0ac81b10eba 0xdec0a1813509a2))) (q (q (w 0x36c47c878480e3 0x8c16e40738f16 0x12fc1ba80730592 0x1e1c3288143026a) (w 0x48a011c1b100e2 0x4d44294071855a 0x1cc099885e80e7 0x1dc3fc4073826a)) (q (w 0x5e457980550856 0xb240ae83d1100a 0xdd40498277039a 0xdec09a80730eda) (w 0x51406f86510286 0x2042039c0230292 0x4d416582b116f2 0x2dd41ba88130ca2)))) (q (q (q (w 0x1ae203ac0db100a 0x67404c82290db2 0x90203bc375015a 0x1dc049c0470326) (w 0x10ac3fc811d0252 0x4d403a817915e6 0x20145ba804f015a 0x504082407581b6)) (q (w 0x2dd41ba80750266 0x1a03ac6510eda 0x19440998141020a 0xafc233407786ea) (w 0x21940bd84f707a6 0x16d4049409987a2 0x84c2fb86090132 0x24e05684bf1326))) (q (q (w 0x1ac11b81970099 0x2c0c080470552 0x26605680e30076 0x1aa403f80bb07f5) (w 0x8dc34f804d022a 0x1aac04c819300d6 0x1fa2026c4bf0bee 0xd43fe406b84f6)) (q (w 0x15c091849500d6 0x1af402381930b26 0x2b43cc804d13d2 0x6a40c7809306f6) (w 0xd60a180df097e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15100207189),(1,127008962437172),(2,1139534415011127380),(4,12684992564),(6,594279228609068704196814053509),(8,138554572243049),(9,990910679572848773),(10,12953559092),(11,76473634929166983102111922),(13,182),(17,77077507326900985707896856),(18,74356059173768746019110964),(19,609136019573626447386241253544),(21,9408924972111030304961),(22,16980287575),(24,139103321989303),(25,77380661375799829842084023),(26,12806795687928028358185250122134318603015748137362089687916569),(27,8302034751048126169233),(28,153),(29,95118829854772),(31,1013427578131185728),(32,217),(35,140199410892852),(36,7932928714642998476932),(37,92369178460297),(45,7859236318339858276500),(46,69219305198682468769243342),(52,1148557009174143191),(54,1139534415145017430),(55,4612122903329531928601),(56,8117414157132474925108),(57,77077507326947715824648225),(58,42373807874508206124391184410052296720),(59,9408663729242211663924),(62,1013430322749120654),(64,8560329705974398378119),(65,41),(66,1040435979809603719),(67,8322211925),(68,8449478081103512387636),(69,846777895082942516),(72,95119098552372),(74,10268876934),(75,9002839860471919697972),(77,10000425012),(78,72845455315073572302602373),(79,70126147164364874680680500),(80,1040435979809529908),(81,9002857885867223318580),(82,4612194985665198825513),(83,84122639835188),(84,9335137992516717682876),(85,72543444770686604279021585),(86,10000310324),(87,9002979499001959817349),(88,8117526754821082808372),(89,117107988668468),(90,9002839868169239298100),(92,9445872500154771898583),(94,125905154768936),(95,101166680678452),(96,8449437548706731819060),(97,9076653869361651695668),(98,123709488275639),(100,131949919010919),(101,633893310087629333880734736477),(103,1040455223477985427),(105,9002857885867223187508),(106,8523364137141049639047),(112,106115557072948),(113,9002857882567748780084),(114,1130506872912248884),(117,1013423728363749521),(118,7674566190327542120583),(120,9076694405056833142919),(121,1144046262788145329),(122,846777896022474804),(124,62129319895125),(125,8523251547150365376678),(126,8560118003803140194344),(127,846764700742025268),(131,16980549684),(132,382841706011369489),(133,17114554581),(135,125358352932996),(136,9076811514592278274183),(137,522450546083667988),(141,557139514502138156813596590216),(142,16443416628),(143,16443547700),(144,106115288604724),(146,292763115857379348),(147,77077212075461949636354100),(148,9408843897416897953932),(150,92919806599220),(151,1122408),(153,101717107875892),(154,12282388532),(156,1139548160517644462),(160,9076653872110430920756),(163,7785350241959946649652),(166,69826572509271),(167,8322211924),(171,631419243692967430049691213876),(173,4686035998007800537120),(176,12819341489),(177,138553901154409),(178,5172623582530499562311832192950317),(179,9408924972660920205478),(181,1148557008301646014),(183,1103486374659940518),(184,1139528367697477686),(185,963875880353570880),(187,10847216997278763368488),(188,139103255052384),(190,9335151509363248971948),(193,137454054760658),(195,554663031953185203973046567045),(196,103916265316404),(198,139100905906228),(199,631423777828923345248166854816),(200,9002857885867558862900),(201,12685000756),(202,1139543212379906212),(203,8301732974134400450693),(205,348491517859476152316468501292743885037684),(207,2140065532221906550823),(208,1139534415481462938),(209,1139511873076502580),(211,846777894210412596),(212,1148553161084772542),(215,1130504672546816052),(216,140200014716980),(218,139104395894977),(220,16108011625),(222,7932928714642998607924),(223,125357211328576),(224,8486398587000874860689),(225,999917327058567313),(226,4612172442925298786324),(227,9408947489558740271319),(230,9408771827179080302737),(231,563000534983155732),(232,57180443320341),(234,1843409),(235,4132570628148563394604),(236,1148550411634614491),(242,609136020865056176677292982406),(243,5172633493308612027649046307143830),(244,1135033558256918569),(245,9002839868169843277876),(249,140202833830103),(250,562985691106353184),(251,1040432681274720431),(252,139100905914420),(253,572025875709927444),(254,8560329707622524969126),(255,609138741132487128346504085672),(256,14227931223),(258,74356059178275094559817878),(259,9445818456958974992544),(261,8523368657785120546951),(264,752158315127275545),(267,4685968447862754123823),(270,531481937547092015),(272,69823509822540955417124928),(274,9076626847213594787892),(275,15436669071),(277,8449437545956878884916),(280,828762948495523990),(281,14429610036),(282,1031427681042202664),(284,8892393620049025999012),(285,999917328870719671),(286,8892267487368991350926),(287,9445872513899338350798),(289,77380661402831324217827543),(290,563013729055580196),(291,77380661380305079072579744),(292,8117414157132810461236),(293,106115557081140),(294,9408924972110761935031),(295,1148557009375387855),(296,562985691240636436),(297,604183654732187160241427783732),(301,968375087236694163),(302,14295408774),(303,38387896309803697576927279),(307,1139516820879081524),(308,631423777533779945867128914054),(309,9335137992517187469517),(310,7121298997547969659040),(314,7674638256168252833927),(315,1148538314254712982),(316,8892375605649576943782),(319,4949383364860749652842873397223476),(321,1144038014773264510),(322,855785096552194183),(323,1148557009375387700),(324,1035951623716372582),(326,1153054010859307213),(328,62870636653085369312616500),(329,77077913263409231419187252),(330,959367887646474292),(331,10134659209),(332,32988905898004),(333,77077138351539348116217908),(334,72542264440274665255387161),(335,77078245480468785201938582),(336,77078245480472634096861318),(337,901258132033129809411611992108),(338,1153060609606819892),(339,1130524467044843668),(341,1148536114828992564),(342,10000318516),(343,1031425482019938356),(344,1031425481684066356),(345,14295408692),(347,70126220964835477874401430),(348,633902378359595188228338614447),(349,9445881518900375117996),(350,10268876852),(351,8117526774614707970100),(352,1112492474402897972),(353,9076622339214444511284),(354,8560320698775009263749),(355,1031424930250530868),(358,1040432130579152948),(361,855785096552431766),(367,1112492474402766900),(368,828757999954894900),(369,139100570148916),(371,1148557009375518772),(373,9445872508951267483836),(374,9408839394920943370390),(376,1112490274037334068),(377,90716689440853),(378,950363987329343654),(379,1035907085978312785),(380,7859236316688711581841),(383,8187732021),(384,1148539963320828054),(385,60480119693399),(404,12953559214),(412,77077913376036608720478384),(419,1148553160883421371),(422,122106193817087101062619189),(426,2361467000100808409132),(438,140200551833772),(446,1148555359906676919),(471,57430765657764010711064663),(481,436884902009765913),(483,57179973558289),(513,1139534415213011092),(533,6980034645),(534,68725986992148),(535,101717107744820),(538,24),(542,712759),(550,696373),(553,999917878962077846),(598,1139511873076625460),(609,16980336855),(652,1071984270166614182),(663,8523849778),(698,631425591586592153365460287678),(704,633898146676441616215547707565),(718,15436415081),(720,4649079462212430839852),(736,83572547723273),(750,76473782561672966145056988),(757,55),(768,1144040764491153513),(815,15436906601),(816,139103322218702),(825,16107995241),(826,1148555359436914863),(828,9408852905719624155286),(830,76473450434700800018735264),(841,1153060608667254972),(846,1139534415213011140),(852,123709689569425),(868,1013431976714764496),(872,1085491218207932599),(874,140204712927415),(877,1022438075987951764),(879,1013431976446263501),(882,16980353230),(883,8892375605650314944687),(892,3252517),(897,3252519),(898,1139534415213011077),(900,3350823),(903,217707194990636),(906,9076838537839242788999),(917,436884902143983641),(921,3318109),(924,1085491219885859020),(925,105015844151461),(932,14295687315),(934,8523251547150365327510),(941,563017031214735420),(1039,138553766936681),(1049,69827377741886),(1057,9408839395470833500310),(1059,631425591586592153364990525630),(1062,508942496181723153),(1067,17114325164),(1073,69827377872990),(1074,15101305038),(1076,572025880072536126),(1079,770135),(1080,563013732344012859),(1082,69827377872958),(1085,55617340012335922936791142),(1093,9408695262688423854230),(1098,8264708851355110244376),(1101,1139529467276443796),(1103,106115691372716),(1108,945856537129287827),(1111,7010591510958125162646),(1127,1157564208629153856),(1135,8523620439),(1136,9003096605238333579460),(1141,16980091054),(1142,1966177),(1156,8191178623127905370262),(1158,62128917282848),(1170,1040432131183337622),(1197,12819292332),(1200,7674638263316085088398),(1211,7674633752568625463432),(1220,62129386496017),(1241,69827377725500),(1242,121504558719036),(1243,604180029024783576820607852604),(1248,628947897750361596845895303334),(1249,16913170549),(1252,74356280539203979342659716),(1255,9408852906269715513494),(1260,74355727132375417770549383),(1274,8191183131675536392342),(1280,4361173682034490242070852326752391),(1283,139101174472878),(1288,9445881516150925017260),(1297,139102718173331),(1300,1153061707440685272),(1306,63777626210742464689619076),(1307,16913301621),(1308,77380144799411771899838671),(1317,72846340961463739788607638),(1325,4648863265240792809516),(1331,1026943871617933408),(1342,77380661434362020106969276),(1343,1026913084218613784),(1349,67708037221178442230464662),(1357,138553766846568),(1360,1148550409084174512),(1368,118209782145156),(1374,8191178622027588354190),(1377,968378385771675814),(1381,69825297129531),(1388,108312969494662),(1389,57181114408977),(1391,15301156889),(1393,1085487370991157393),(1396,1130507972356915350),(1404,118207634620548),(1410,15302197353),(1421,7674638256168252850309),(1427,633902378211985201893505482950),(1445,8892267488468502978700),(1448,6493974569610130817159),(1451,7010591510958125006983),(1456,130307430326404),(1466,12282159236),(1478,5704687641),(1486,8389402709),(1516,8389533797),(1527,1376281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730443 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1b6c1f3809f0b15 0x2b436f8467074a 0x12c00c404d80b2 0x1594026841107a6) (w 0x1da200cc059015a 0x1dc43b5877301f2 0x240c480188097 0xf4443280590246)) (q (w 0x1b5409a82cb006a 0x6a40c780ad00ee 0x36c06b80d1000e 0x1cc03a84bf0ca2) (w 0x8c06f81450292 0x661ba837b0286 0x4540cb82bf0095 0x39409e825315b2))) (q (q (w 0x8b42fb8609035e 0x7fc01382b106fa 0x2b40d4801905aa 0x35c0688077000e) (w 0x4d425f837501b6 0x52403980750ca2 0x50c01180df028a 0x17dc13f401986f6)) (q (w 0xd1c1be821503e2 0x29443885930b42 0x1e6434c837b0ad6 0x9a2011c65102ca) (w 0x2c436d85670366 0x13c354800d092a 0x8c3b787fb02ae 0xc28d86510002)))) (q (q (q (w 0x93415680a106f6 0x4d41ba8085097e 0x2c41538674804f 0x1aa400687ff092a) (w 0x1dcc0008157009e 0x28dc013400d897e 0xab400686d50006 0xdd40508135010a)) (q (w 0x15541bd84bf049a 0xab43f98799001a 0xdd40508135010a 0xdec36a84bf049a) (w 0x1c21a81450fd2 0xdd404280db01a2 0x640a18135018e 0xa4c571809c801b))) (q (q (w 0x49c40a866b0256 0x42c09480230aea 0x2b440b842b0ff2 0x13c0bc8a670c32) (w 0x1db4408880516ea 0x50c1bd81450292 0x28406d80030a36 0x9e00c800d06ea)) (q (w 0x8c3c68293030d 0xb408581290fe6 0x10ac3ae8783009e 0x225453f86190296) (w 0x1e243c28007055a 0x21406880a1004e 0x50c09a82b506ea 0x64001851b0d32))))) (q (q (q (q (w 0x360d8800d01b6 0x38c43285f7053d 0x1c02b803b0246 0x24240c982ad0206) (w 0x21449284bf0276 0x50c328813506ea 0x211a011c019001a 0x10ac07187850bee)) (q (w 0x127c00387830076 0xa6c1e880ff0dca 0x52c3ae81cd00a6 0xdec3c382ad14fe) (w 0x64c023814304ee 0x15d426587e8804f 0x38c3fc85f70856 0x92401d82f90946))) (q (q (w 0xf4407f8007015a 0x1db40e6805314ce 0x64c01381450292 0x2144928277008e) (w 0xdec09a802306ea 0x3416680030286 0x1da2006c1b10032 0x7aa00cc76b0002)) (q (w 0x7c4ad82d90bea 0xb82011c135050a 0x3dc00582f10586 0x31c2178143014e) (w 0x8c4548006804f 0x10bc15e80f7028e 0x8e01380c70286 0xdc456c80d716ad)))) (q (q (q (w 0xa543a4843f05e2 0x17d409a84950566 0x2c4bb40278c06 0x1c3b486a9009e) (w 0x50c21a8001028a 0x6201ac0d101ae 0x514005800f0236 0x34401a8785000e)) (q (w 0x3e011814301ae 0x1514419837f0391 0xb4c3cc84a50332 0xd60a188af13ea) (w 0x256c01a89b5001d 0x1fcc18a819302ea 0x12b416f82f103d6 0x17fc0c185f5026a))) (q (q (w 0xa0c32a82890c06 0x3e32b800d004e 0xf44086841101d9 0xb4400f80eb026e) (w 0x17c30185ff0306 0x1cec3548290806b 0x256c1b580090582 0x51400c803505a6)) (q (w 0x2b45ba82ad086a 0x195c0c18027001e 0x3e0a185ff0c06 0x1c06b89d901d9) (w 0x2fc004805301fe 0x65c08c4009826a 0x1ffa013c04f034e 0xc540c9875b1696)))))) (q (q (q (q (q (w 0x8ac02787fb004e 0x35c06882ad000e 0x196c004895b0186 0x1609a80050fe6) (w 0x64c3ad8b4b1015 0x196c0618027062a 0x13c40387f312b6 0x2b411581a3017e)) (q (w 0x7c0764009826a 0x64c029808b000e 0x30c16c822512b6 0x14000800916ea) (w 0x17c03e4005826a 0xb8c0d1800716ea 0x119c25984f50da6 0x104420a83d110ca))) (q (q (w 0xa0c00c80050816 0x10d40a2800f0286 0x161bd800d0046 0xb543cc859d0421) (w 0x7dc1b881750282 0xacc14a80b501a6 0x4d421a8005023a 0x17040e54005801e)) (q (w 0x5d439d82091402 0x1c0c88799160a 0x272411d85fb146a 0xdac0c980bf055e) (w 0x30c112819912b6 0x36c25c8233037a 0x50c09a800f000a 0x5243f540058046)))) (q (q (q (w 0x1fa2002c005086a 0x4cc5f740098002 0xbaa002c005086a 0x198c53e400d8d96) (w 0x1f1c0168170801f 0x7e043814e8033 0x91a011c64f0485 0x56c04340278d8a)) (q (w 0xd63118244805b 0x9201dc64f038d 0x193c15d4025826a 0x13610d82168097) (w 0x63a027c31f0389 0x5440934057898a 0x17e0a8829a80b3 0x1e62035c2610f31))) (q (q (w 0x9943cc407384c6 0x1de048879880eb 0x1e6203ec2550f31 0x15843cc407f84de) (w 0x22e2ae8798810b 0x1e62048c55f0f31 0x4843cc409385ca 0x27613887988133)) (q (w 0x1e6204fc2590f31 0x1143cc40a184ae 0x10e0218798808b 0x1e6201ec03d0f31) (w 0xba43cc40a5825a 0x2b60998798814f 0x1e62058c1a50f31 0x6143cc40bb835a))))) (q (q (q (q (w 0x31e0c587988187 0x1e62066c1d30f31 0x7743cc40d18356 0x35e0ed879881a7) (w 0x1e62071c1e30f31 0x1fc07140e583be 0x3ae05d853081c7 0x3b631c859b04bd)) (q (w 0xca2075c65501d5 0xd8416983970162 0x73a07bc09301b6 0x24407240ff863e) (w 0x58a080c09d0176 0x7a2081c81f03fa 0x392082c0d1036e 0x39652580750186))) (q (q (w 0x40c2ac80290042 0x44082881f02c6 0x39606d80e48043 0x2e00580cd0091) (w 0x11605380450091 0x15ec11c8b8d1001 0x2c022878f1496 0xfcc1dc80e501b6)) (q (w 0x195400184fd0a5a 0x207c0b181030ab2 0x24c07140118022 0x1cc021807a808b) (w 0x84008404980a2 0x1d404f81f08023 0xee4014874c8043 0xa6075889f0126)))) (q (q (q (w 0xb12028c0c701a5 0x27e04584fd018e 0x44a053c0bd0181 0xf45a840c18636) (w 0xb540b080d2818f 0xd4c2cd8868819b 0x92c058802481c7 0xf5415c402581c2)) (q (w 0x15f4007868d03f2 0x23aa007c1070cc6 0xbb454540e18b56 0x2e343be40e58776) (w 0x41625a8a388207 0x1f5c2f580310f89 0x44608881e4821b 0x1442089c0930da1))) (q (q (w 0x30e31585850186 0x39208ac0770321 0x114c30883f301e2 0x132c1ba845506fa) (w 0x36c23586630ca2 0x39601c801b0db2 0x394338801f0fd1 0x3740de40e58db2)) (q (w 0x45206ec0ad01a2 0x41e08380ad031a 0x1f1a08ac1730fad 0x202a08cc7c50856) (w 0x46e215847f121a 0x39426583750065 0x8043f440338036 0xaaa019c0330372))))))) (q (q (q (q (q (q (w 0x1cc42b40e5815a 0x5fc37c87448243 0xec00783d08247 0x1fa435f864f049e) (w 0x10ac2358033089a 0x3943e8400f8072 0x11343f485eb173a 0x8fa007c42b001e)) (q (w 0x197c33186bf049e 0x150c404403b8076 0x2e740b180870076 0xcc01c800f08d6) (w 0xce13a8006801f 0x3e3f5800f0fcd 0xee36086630549 0x28409f8b1b15f1))) (q (q (w 0xca032c15f00ca 0x11c02980730092 0x8cc02b86a900ca 0xce0af864f096e) (w 0x1134007803b0fe5 0x15403183d08077 0x15e354827500f2 0x4fc30482270cf1)) (q (w 0x18e32784b703ce 0x1e4029806103e1 0x8c08884ef04ea 0x193c01e8057079e) (w 0x16402181968047 0x8cc25b80d9000e 0x18c0908022807b 0xa740b480d90602)))) (q (q (q (w 0x10e25b82ad01ba 0x258402f84ed139d 0xddc09880730382 0x16401e806310ae) (w 0x10c25b829d02d2 0xf621a85eb01ca 0x1c24486a90091 0x2f643b7404380e2)) (q (w 0x206a024c763046a 0x15e3e6823517b2 0xc64190821d14b5 0x14c02140598c76) (w 0x10c03980228087 0x8cc019885706de 0x164426804902aa 0xc540dc869900ae))) (q (q (w 0x207417980f48047 0x3740568235055a 0xc540dc80230f9e 0x3c21a803d0bd6) (w 0x2dd2011c03b089a 0x4d41ba888b0562 0x17ac08c4033815a 0x202c5ec88070066)) (q (w 0x6e401d80230002 0x1f9c3ea844d001e 0x15fc33086928047 0x682019c6c5049e) (w 0x16ac1e881f10616 0x1a4127800d0066 0x48c151400d82d6 0x39414387d08067))))) (q (q (q (q (w 0xee22680230bd6 0x10242d4819b004d 0x55414681f307a2 0x1d432784b70d8a) (w 0x8c362803d8096 0xee01d861b001e 0x28a427c84890e71 0x12fc3628155051a)) (q (w 0xec004404388ce 0x384006403b801e 0xf4400400d80d2 0x8c362800d1386) (w 0x10a006c03b001e 0x3c011800d0072 0x1ac03e8046801b 0x541b48153072e))) (q (q (w 0x44c3e8400f8132 0x8e22687e6802b 0xd2006c00d001e 0x86452d865d0066) (w 0x5240fa83c30706 0x58406b4033863e 0x3e44024035859e 0x154c08a403b9026)) (q (w 0x21c3f4403d8fc2 0x1c05f836c8087 0x2ec12d80dd01f6 0x3400d8135015a) (w 0x1cc03d4047889a 0x2c9a024c15100a6 0xdb407d404b8c9a 0x4d405680bb020e)))) (q (q (q (w 0x14c2f5801880a7 0x11c226800d0fe6 0x14339811a8033 0x6401e801b0006) (w 0x1fac023844d001a 0x113417387f28033 0x1fac5ce800d0032 0x1fa2006c44d001e)) (q (w 0x1f9c0068001008e 0x12c0108580801b 0x193425f83471422 0x1b140ec80910b46) (w 0x36041800c801f 0x31a00cc28d07a1 0x2bc1e8800700aa 0x104421403d82a2))) (q (q (w 0x6c006841901b6 0x12e3fa80478996 0x1ac03e80db0409 0x1560588a0680a7) (w 0x2af202bc0c302f9 0x1034033823d0992 0x15a02cc15101b6 0x15e048857709fa)) (q (w 0x1d2404e80590079 0x1660458510807b 0x2a43658117040d 0x19f41e8405f8806) (w 0x1b2c25c8155051a 0x9c362801880c3 0x4141e8401982aa 0x9e365826b0172)))))) (q (q (q (q (q (w 0x1ffa031c2b71381 0x1a032c82908fe 0x10643298715013e 0x1a60a980f680cf) (w 0x17625784b500b9 0xec400380f300a1 0x3ac040825b0a5a 0x22c32b84fd0176)) (q (w 0x195c029806880a3 0x1541cc40538126 0x24c06d836105a6 0x18b4261803c80ab) (w 0x124c02e8026807b 0x16cc014402788ba 0x2ec4e0852d03da 0xa627e808b0caa))) (q (q (w 0x16627e863100b1 0xa8202ec15304d9 0x14b428c80f10c0e 0x1a605d837502ce) (w 0x6624a810b0031 0x226a035c0bb1495 0x24c02840718832 0x23b43f540298052)) (q (w 0x100c105825c80a3 0x10422687f30fce 0x1fa4028801b0fde 0x9f4558806280e7) (w 0x14bc04f84fd0116 0x1fd454d86570176 0x19c42a9801b0fde 0x1ccc24040638fd2)))) (q (q (q (w 0x1cc031802280eb 0x154c06440638106 0x434400406380c6 0x1e605882d480e7) (w 0x1fa2031c0630fe9 0x7c023c063008e 0x2a6c01487d480c7 0x19c42a987ef0036)) (q (w 0x18f403a834c8053 0x208203ac5530856 0x1d4141882700b2 0xa642b4856b02ea) (w 0xa418f804f01fe 0xa6041844309a2 0x18c014814d0fe9 0x11c0e8804700a2))) (q (q (w 0x26243b340298aa6 0x129401b404f8aa6 0x13c02081d510de 0xa4006804700a2) (w 0x182014c4350fe2 0xbdc1e340378986 0x204c412803d0ee2 0x20430780d4808f)) (q (w 0x24c02280d30016 0x2e05d809100fe 0x2ba201ec03d0ec9 0xd1409c83d100b6) (w 0x1160f680db0986 0x12840098a23000d 0x82c01787670202 0x1041e287eb15b6))))) (q (q (q (q (w 0x6c01487f3008e 0xda009c7e90046 0x24405d82790cc2 0x4bc024402f8052) (w 0x1dd420a84b90386 0xbc40087e30212 0x1fbc014800b018a 0x4e3f4801b0026)) (q (w 0xa3c0408ad911c1 0x5c27e8577032a 0x194c29b8221037e 0x10422a40178c5a) (w 0xefc05b84df094a 0x194c0a480ef01d2 0x1b9c02b402f8832 0x11201bc81109fa))) (q (q (w 0x36c1e8806b0afa 0xdc017808d0986 0x9e431680170942 0x6c05d800b0022) (w 0x4c3f7854d0a6e 0x4601187e90052 0x17742f486670041 0x1c140138b61021e)) (q (w 0x18b4365869d0926 0x19a00bc53700da 0x207c22e84b9019e 0x440118017101a) (w 0x7c00980290fde 0xd2456140118106 0x2c13e87d500de 0x1fbc3f485f30176)))) (q (q (q (w 0x1fac30e865b0c72 0x20c00880290036 0x4e08987d48017 0x5e3f480c50045) (w 0x21d2005c00b0036 0x7ec060835503ae 0x5bc4db40218c3a 0xe5c058831505ea)) (q (w 0x24c1b0815300ba 0x2c41d787f8804f 0x24c1b0805d004e 0x237c3ed402f80fe) (w 0x24c10a805c806f 0x23c017404586c2 0x16f40228021011a 0x11a401b807f056a))) (q (q (w 0xa400584430022 0xa400d80130036 0x237c3f540138106 0x21bc25286c88043) (w 0x11f4010804103aa 0x2c009831f1366 0x12c3f4400b8022 0x2a82017c00b0027)) (q (w 0x1f0403f802b0672 0x17ac03480290122 0x1fbc048864d0b46 0x1fd401784430052) (w 0x744060402b8016 0xcc10c854d14b6 0x17ac03783c303ea 0xce18f861d0292)))))))) (q (q (q (q (q (q (w 0xcc2f580690f91 0x2443fa864d0b46 0x4401485bd0fde 0xac01784430016) (w 0xa2425f80188023 0x2c3fa4019904e 0xa40088019001e 0x20c01784430016)) (q (w 0x203402987d08017 0x3e0148023036a 0x1f040118adb0079 0xa400787d90fc6) (w 0x3e2f5800b0a86 0x1f6c3e4807f00a9 0x3c40b8805119e 0x1ca007c0290bd6))) (q (q (w 0xa4018805f0206 0x1fa401485eb002a 0xbfa007c7d5001e 0x3b40cf40118cb6) (w 0x187406081fb0a46 0x4432d863b0a86 0x9a008c00b001e 0x234011801b0082)) (q (w 0xa4007807f0022 0x1caa007c0130faa 0x2b2a008c04d06a6 0x106422a819f094a) (w 0x1fa43f386570a46 0x4400d8041089a 0x5240748125016e 0x462f5863b0a86)))) (q (q (q (w 0x4400d80170fd5 0x1fca008c00f0016 0x8c02087e900e2 0x5da008c011011a) (w 0x3040fd870f0e06 0x38c2a1861d04a2 0x7d40cf40158c76 0xbfc29180e70502)) (q (w 0x196c00a83c50a5e 0x18ec2a1801101c6 0x3e009800f0016 0x67c3a881fb0b3d) (w 0x5dc060821f0e12 0x7c0e883030a46 0x16f430e800f087a 0x2c31d85430052))) (q (q (w 0x200a005c4350106 0xe4005400f801a 0x3f40b082848017 0x2c06880ad01a6) (w 0x2b415980a68023 0x4e00d80830016 0x2d200ac00b0145 0x2c05f40178016)) (q (w 0x7e00580b28033 0x47a011c00b0239 0x2c09a40278016 0xae00581928053) (w 0x99a017c00b0465 0x2c14a40318016 0xde00582b08067 0xab201cc00b058d))))) (q (q (q (q (w 0x2c001403d8016 0x106005809a8007 0x2f2022c00b0111 0x2c05240478016) (w 0x1600580048093 0x1da025c00b0159 0x2c04b404d8016 0x1460058234809f)) (q (w 0x372029c00b014d 0x2c01240558016 0x96000880a8017 0xa0a02bc00d0f21) (w 0x2140084059801a 0x4c3ff8783012a 0x12c0298051008e 0x2c4066405b8036))) (q (q (w 0x1a02ec08511d6 0x11c0138039009e 0xf2013c01b0096 0x6c025805300aa) (w 0x4401380568073 0x10ac3f58537005a 0x14402380130002 0xe4013c7e90036)) (q (w 0xb600d800500b6 0x1ffc04280110079 0x12c02980470026 0xaa01ec01b00a2) (w 0xe0c1a482d30162 0x14418a80e9016e 0x140258053011a 0x1a015c02d0036)))) (q (q (q (w 0x14c01480370082 0x34a016c01b0096 0xde03f83290162 0x2c3f0805d0fc5) (w 0x14402580470052 0x1f62005c02b0036 0x2c32b87f30062 0xac023801b010e)) (q (w 0x12c01b400b807a 0x214008802c8063 0x4600d804700a2 0x4440a80650851) (w 0x12c029808d0026 0x2c31086710036 0xc401f400b807a 0x1440238013010a))) (q (q (w 0x2c01c802b0036 0xf401c800b004a 0x4600987e68017 0x9600880390085) (w 0x234001842d0075 0xe400d804b00a6 0xae00880250016 0x26cc3b580cb10c5)) (q (w 0x1b4c06f80ab0b2a 0x9c000828900b2 0xc540018013001a 0xdec00585bd00a2) (w 0x4401c801b000a 0xe01580250ce2 0x2c406b82970089 0x4c3eb832900fa)))))) (q (q (q (w 0x12c0298051008e 0xaa001c0030036 0x20c00180390012 0x7c02480168007) (w 0x644ad40058046 0x36c01782d7000e 0x15402586570052 0x6c21a8adf000f)) (q (w 0x8c2004c7e90006 0x2dd4019804b0162 0x12c002c029000a 0x4601080088017) (w 0x6a009c04b0035 0x4400087e7000a 0x604180130012 0x12c014837300f1))) (q (q (w 0x2c00d40058ca2 0x10ac003880e8013 0x24007800d0c02 0xc000801b0a36) (w 0x12c01480328007 0x4413800d000a 0x1e00087f4800b 0x5c01a801d04b9)) (q (w 0xdb4011804d002a 0x21ec07d8007001a 0xa400180050176 0x20c000801b0096) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h33 h44 h60 h64 h78 h79 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u21 := Z1042
  have u85 := Z1043
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u39 := (R u37 (R u33 Z1878 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R u33 Z3989 33)
  have u81 := (R u33 Z3991 33)
  have u36 := (R (R u33 Z4079 33) u100 100)
  have u53 := (R u33 Z4091 33)
  have u117 := (R u33 Z4092 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2730443 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4122,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1104 85),(R u36 Z2029 36),(R u121 Z2936 121)⟩,⟨(R u65 Z441 65),(R u57 Z1242 57),(R (R (R Z2351 u14 14) u38 38) u45 45),(R (R Z3184 u64 64) u190 190)⟩,⟨Z617,(R u21 Z1458 21),Z2541,Z3500⟩,⟨Z920,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2795,(R u33 Z3926 33)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4147,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1144 21),(R u121 Z2106 121),(R u57 Z2952 57)⟩,⟨(R u78 Z496 78),(R (R Z1314 u28 28) u154 154),(R u78 Z2374 78),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u78 Z722 78),Z1515,(R (R Z2616 u49 49) u179 179),Z3559⟩,⟨(R (R Z959 u3 3) u17 17),Z1658,(R (R Z2832 u39 39) u53 53),Z4026⟩⟩,⟨⟨Z178,Z1191,Z2169,(R u57 Z3010 57)⟩,⟨Z541,(R (R Z1364 u28 28) u155 155),Z2420,Z3293⟩,⟨(R u79 Z776 79),Z1544,(R u36 Z2653 36),Z3810⟩,⟨Z990,(R (R (R u36 (R (R Z1839 u34 34) u35 35) 36) u44 44) u164 164),Z2869,Z4050⟩⟩,⟨⟨Z332,Z1219,Z2256,(R (R Z3129 u45 45) u53 53)⟩,⟨Z566,Z1422,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3357⟩,⟨(R u79 Z813 79),(R u79 Z1585 79),Z2686,Z3901⟩,⟨Z1039,(R u101 Z1939 101),Z2907,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4126,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1108 85),Z2045,(R u121 Z2940 121)⟩,⟨(R u65 Z450 65),(R u121 Z1268 121),(R u78 Z2359 78),Z3200⟩,⟨(R u79 Z660 79),(R u85 Z1482 85),(R (R (R Z2566 u34 34) u49 49) u178 178),Z3506⟩,⟨Z924,Z1635,Z2799,Z3932⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4163,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1159 85),(R (R (R Z2140 u41 41) u44 44) u170 170),(R u57 Z2956 57)⟩,⟨Z500,Z1335,(R (R (R Z2404 u15 15) u39 39) u45 45),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u79 Z757 79),(R u78 Z1529 78),Z2639,Z3692⟩,⟨Z969,Z1758,Z2840,Z4033⟩⟩,⟨⟨(R Z190 u100 100),Z1197,(R (R (R Z2193 u41 41) u44 44) u171 171),(R u57 Z3014 57)⟩,⟨(R u79 Z545 79),Z1372,(R u79 Z2426 79),Z3300⟩,⟨Z796,Z1553,(R u60 Z2658 60),Z3817⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u164 164),(R (R Z2885 u64 64) u184 184),Z4056⟩⟩,⟨⟨(R u79 Z344 79),Z1223,(R (R Z2274 u100 100) u124 124),(R u121 Z3143 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1428,Z2469,Z3420⟩,⟨(R u78 Z818 78),(R u79 Z1589 79),Z2753,Z3907⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),Z2911,(R u33 Z4083 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4133,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),Z2052,(R u121 Z2944 121)⟩,⟨(R (R (R Z480 u2 2) u9 9) u14 14),Z1288,Z2366,Z3207⟩,⟨(R u78 Z705 78),(R u85 Z1493 85),Z2589,Z3522⟩,⟨Z929,Z1645,(R Z2804 u117 117),Z3939⟩⟩,⟨⟨Z158,(R u85 Z1169 85),Z2152,(R u121 Z2980 121)⟩,⟨(R u78 Z504 78),Z1339,Z2411,Z3252⟩,⟨(R u79 Z764 79),(R u78 Z1536 78),Z2644,Z3746⟩,⟨Z979,Z1808,Z2850,Z4039⟩⟩,⟨⟨Z285,Z1202,Z2217,(R u121 Z3038 121)⟩,⟨(R u79 Z550 79),Z1385,Z2435,Z3310⟩,⟨(R u79 (R u78 Z805 78) 79),Z1560,(R u36 Z2663 36),Z3825⟩,⟨Z1025,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2893,Z4063⟩⟩,⟨⟨Z389,Z1227,(R u101 Z2311 101),Z3158⟩,⟨Z607,Z1437,Z2482,Z3427⟩,⟨Z822,(R u79 Z1596 79),(R (R Z2776 u38 38) u53 53),Z3911⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1995 101),(R u57 Z2925 57),(R u33 Z4095 33)⟩⟩⟩,⟨⟨⟨⟨Z87,Z4140,Z87,Z87⟩,(R u21 Z1131 21),(R u121 Z2093 121),(R u60 (R u57 Z2948 57) 60)⟩,⟨Z489,(R (R Z1309 u28 28) u154 154),(R u78 Z2370 78),Z3211⟩,⟨(R u78 Z718 78),Z1504,Z2593,Z3546⟩,⟨Z936,Z1654,Z2815,(R u33 Z4020 33)⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),Z1182,Z2165,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z522,Z1355,(R u79 Z2415 79),Z3261⟩,⟨(R u79 Z772 79),(R u78 Z1540 78),Z2648,Z3752⟩,⟨(R Z983 u81 81),(R (R Z1813 u97 97) u100 100),(R Z2855 u117 117),Z4043⟩⟩,⟨⟨(R u78 Z291 78),Z1215,Z2221,Z3105⟩,⟨(R u79 Z556 79),Z1391,Z2450,(R Z3316 u124 124)⟩,⟨(R u79 Z809 79),Z1580,(R u60 (R u36 Z2667 36) 60),Z3868⟩,⟨Z1035,(R u101 Z1935 101),Z2901,Z4069⟩⟩,⟨⟨Z404,Z1233,(R u101 Z2322 101),Z3178⟩,⟨Z613,(R Z1445 u124 124),Z2486,Z3491⟩,⟨Z898,Z1601,Z2791,Z3922⟩,⟨(R u21 Z1080 21),(R u101 Z2000 101),(R u121 Z2932 121),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4123,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1105 85),(R u36 Z2030 36),(R u121 Z2937 121)⟩,⟨(R u65 Z443 65),(R u57 Z1248 57),(R (R (R Z2353 u14 14) u38 38) u45 45),Z3188⟩,⟨(R u79 (R u78 Z645 78) 79),(R u21 Z1462 21),(R (R (R Z2562 u34 34) u49 49) u178 178),Z3501⟩,⟨Z921,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2796,Z3929⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4150,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1156 85),(R Z2112 u97 97),(R u57 Z2953 57)⟩,⟨(R u78 Z497 78),Z1316,(R u78 Z2375 78),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u78 Z723 78),Z1518,(R (R (R Z2618 u35 35) u49 49) u179 179),Z3598⟩,⟨(R (R Z962 u3 3) u17 17),Z1755,Z2837,Z4027⟩⟩,⟨⟨Z179,Z1193,Z2170,(R u57 Z3011 57)⟩,⟨Z542,(R (R Z1365 u28 28) u155 155),(R u79 Z2421 79),Z3294⟩,⟨Z777,(R u78 Z1545 78),(R u60 (R u36 Z2655 36) 60),Z3811⟩,⟨Z992,(R (R (R u36 (R (R Z1840 u34 34) u35 35) 36) u44 44) u164 164),Z2875,(R u33 Z4051 33)⟩⟩,⟨⟨Z333,Z1220,Z2262,(R u121 Z3132 121)⟩,⟨Z567,Z1423,Z2464,Z3412⟩,⟨(R u78 Z814 78),Z1586,(R (R Z2697 u100 100) u124 124),Z3902⟩,⟨Z1040,(R u101 Z1940 101),Z2908,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4129,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),Z2046,(R u121 Z2941 121)⟩,⟨Z455,(R u121 Z1271 121),Z2361,Z3204⟩,⟨(R u78 Z700 78),(R u85 Z1487 85),Z2579,Z3517⟩,⟨Z925,Z1640,(R Z2801 u117 117),Z3933⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4164,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1166 85),(R (R (R (R Z2141 u34 34) u41 41) u44 44) u170 170),(R u121 Z2977 121)⟩,⟨Z501,Z1336,(R (R (R Z2406 u15 15) u39 39) u45 45),Z3239⟩,⟨(R u79 Z761 79),Z1530,Z2641,Z3694⟩,⟨Z970,(R (R Z1760 u97 97) u100 100),Z2841,Z4034⟩⟩,⟨⟨(R Z192 u100 100),Z1199,(R (R (R (R Z2194 u35 35) u41 41) u44 44) u171 171),(R u57 Z3015 57)⟩,⟨Z546,Z1375,(R u79 Z2427 79),Z3304⟩,⟨Z797,Z1554,Z2660,Z3820⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1889 101),Z2887,Z4057⟩⟩,⟨⟨(R u79 Z346 79),Z1224,(R (R Z2275 u100 100) u124 124),(R u121 Z3144 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1431,Z2471,Z3422⟩,⟨(R u78 Z819 78),(R u79 Z1591 79),Z2764,Z3908⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1986 101),(R u57 Z2918 57),(R u33 Z4085 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4134,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1128,Z2053,(R u121 Z2945 121)⟩,⟨(R (R (R Z481 u2 2) u9 9) u14 14),Z1293,Z2367,Z3208⟩,⟨(R u78 Z706 78),Z1496,Z2590,Z3524⟩,⟨(R Z930 u81 81),Z1650,Z2806,Z4017⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1170 85),Z2154,(R u121 Z2981 121)⟩,⟨Z505,Z1340,(R u79 Z2412 79),Z3258⟩,⟨(R u79 Z766 79),Z1537,Z2645,Z3747⟩,⟨Z980,Z1809,Z2851,Z4040⟩⟩,⟨⟨(R u78 Z287 78),Z1205,Z2218,(R u121 Z3039 121)⟩,⟨(R u79 Z551 79),Z1388,Z2437,(R Z3312 u124 124)⟩,⟨(R u79 (R u78 Z806 78) 79),Z1562,(R u60 (R u36 Z2664 36) 60),Z3854⟩,⟨Z1029,(R u101 Z1932 101),Z2894,Z4064⟩⟩,⟨⟨Z400,Z1229,(R u101 Z2313 101),Z3166⟩,⟨Z610,(R Z1442 u124 124),Z2483,Z3428⟩,⟨Z823,Z1597,(R (R Z2777 u38 38) u53 53),Z3914⟩,⟨Z1076,(R u101 Z1996 101),(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u185 185),(R u33 Z4099 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4141,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1133 21),(R u121 Z2096 121),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u78 Z491 78),(R (R Z1310 u28 28) u154 154),(R u78 Z2371 78),Z3225⟩,⟨(R u78 Z719 78),Z1507,Z2594,Z3551⟩,⟨Z945,Z1655,Z2824,Z4023⟩⟩,⟨⟨Z172,Z1187,Z2166,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R (R Z533 u3 3) u9 9) u15 15),Z1358,Z2416,Z3262⟩,⟨(R u79 Z773 79),Z1541,(R u60 Z2649 60),Z3753⟩,⟨(R Z985 u81 81),(R (R Z1814 u97 97) u100 100),(R Z2856 u117 117),Z4046⟩⟩,⟨⟨(R u78 Z293 78),Z1216,Z2222,(R u57 Z3106 57)⟩,⟨(R u79 Z557 79),Z1392,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3326⟩,⟨(R u79 Z810 79),(R u79 Z1582 79),Z2674,Z3870⟩,⟨Z1036,(R u101 Z1936 101),Z2902,Z4070⟩⟩,⟨⟨Z405,Z1234,Z2325,(R (R Z3179 u64 64) u190 190)⟩,⟨Z614,(R Z1446 u124 124),Z2487,Z3495⟩,⟨Z901,Z1606,Z2792,Z3923⟩,⟨(R u21 Z1083 21),Z2009,(R u121 Z2933 121),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),Z2031,(R u121 Z2938 121)⟩,⟨(R u65 Z447 65),(R (R Z1256 u9 9) u17 17),Z2356,Z3193⟩,⟨(R u79 (R u78 Z647 78) 79),(R u85 Z1475 85),(R (R Z2563 u49 49) u178 178),Z3503⟩,⟨Z922,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2797,Z3930⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4152,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1157 85),Z2117,(R u57 Z2954 57)⟩,⟨(R u78 Z498 78),Z1325,Z2382,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u79 Z751 79),(R Z1525 u14 14),(R (R (R Z2620 u35 35) u49 49) u179 179),Z3608⟩,⟨Z967,Z1756,Z2838,Z4030⟩⟩,⟨⟨Z181,Z1195,(R (R (R (R Z2191 u35 35) u41 41) u44 44) u171 171),(R u57 Z3012 57)⟩,⟨(R u79 Z543 79),(R (R Z1366 u28 28) u155 155),(R u79 Z2424 79),Z3298⟩,⟨Z794,(R u78 Z1546 78),(R u60 Z2656 60),Z3813⟩,⟨Z995,(R (R (R u36 (R (R Z1842 u34 34) u35 35) 36) u44 44) u164 164),(R (R Z2880 u64 64) u184 184),Z4054⟩⟩,⟨⟨(R u79 Z334 79),Z1221,(R (R Z2270 u100 100) u124 124),(R u121 Z3137 121)⟩,⟨Z570,Z1425,Z2467,Z3413⟩,⟨(R u78 Z815 78),(R u79 Z1587 79),(R (R Z2698 u100 100) u124 124),Z3903⟩,⟨Z1041,(R u101 Z1941 101),Z2909,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4131,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1110 85),Z2047,(R u121 Z2942 121)⟩,⟨Z459,(R u121 Z1274 121),(R u78 Z2362 78),Z3205⟩,⟨(R u78 Z702 78),(R u85 Z1488 85),Z2586,Z3519⟩,⟨Z926,Z1641,(R Z2802 u117 117),Z3936⟩⟩,⟨⟨⟨Z139,Z4167,Z139,Z139⟩,(R u85 Z1167 85),(R (R (R Z2143 u34 34) u44 44) u170 170),(R u121 Z2978 121)⟩,⟨(R u78 Z502 78),Z1337,(R (R (R Z2408 u15 15) u39 39) u45 45),Z3245⟩,⟨(R u79 Z762 79),(R u78 Z1532 78),Z2642,Z3742⟩,⟨Z971,(R (R Z1761 u97 97) u100 100),Z2842,Z4035⟩⟩,⟨⟨(R Z193 u100 100),Z1200,Z2201,(R u121 Z3036 121)⟩,⟨Z547,Z1376,(R u79 Z2428 79),Z3305⟩,⟨(R (R Z799 u14 14) u15 15),Z1557,(R u60 (R u36 Z2661 36) 60),Z3822⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1891 101),Z2888,Z4058⟩⟩,⟨⟨(R Z349 u69 69),Z1225,(R u101 Z2304 101),(R u121 Z3150 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1432,Z2472,Z3424⟩,⟨Z820,Z1592,Z2768,Z3909⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),(R u57 Z2919 57),(R u33 Z4087 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4137,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,Z2057,Z2946⟩,⟨(R u78 Z486 78),Z1296,(R u78 Z2368 78),Z3209⟩,⟨(R u78 Z707 78),Z1500,Z2591,Z3525⟩,⟨(R Z932 u81 81),Z1651,Z2811,Z4018⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1171 85),Z2161,(R u121 Z2982 121)⟩,⟨Z509,Z1341,Z2413,Z3259⟩,⟨(R u79 Z770 79),(R u78 Z1538 78),Z2646,Z3749⟩,⟨Z981,Z1810,Z2852,Z4041⟩⟩,⟨⟨(R u78 Z288 78),Z1213,Z2219,(R u121 Z3040 121)⟩,⟨Z554,Z1389,Z2439,(R Z3313 u124 124)⟩,⟨(R u79 (R u78 Z807 78) 79),(R Z1574 u15 15),(R u60 Z2665 60),Z3865⟩,⟨Z1030,(R u101 Z1933 101),Z2897,(R u33 Z4065 33)⟩⟩,⟨⟨Z401,Z1230,(R u101 Z2317 101),Z3167⟩,⟨Z611,(R Z1443 u124 124),Z2484,Z3475⟩,⟨Z883,(R u79 Z1598 79),(R (R Z2778 u38 38) u53 53),Z3916⟩,⟨(R u21 Z1077 21),(R u101 Z1997 101),(R u121 Z2930 121),(R u33 Z4101 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4144,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1140 21),(R u121 Z2100 121),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u78 Z492 78),(R (R Z1311 u28 28) u154 154),Z2372,Z3226⟩,⟨(R u78 Z720 78),Z1511,Z2601,Z3555⟩,⟨Z954,Z1656,(R (R Z2829 u39 39) u53 53),Z4024⟩⟩,⟨⟨Z173,Z1189,Z2167,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R (R Z534 u3 3) u9 9) u15 15),(R (R Z1362 u28 28) u155 155),(R u79 Z2417 79),Z3263⟩,⟨(R u79 Z774 79),(R u78 Z1542 78),(R u36 Z2650 36),Z3754⟩,⟨(R Z988 u81 81),(R (R Z1815 u97 97) u100 100),Z2859,Z4048⟩⟩,⟨⟨(R Z296 u69 69),Z1217,Z2250,(R u57 Z3112 57)⟩,⟨Z558,Z1393,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3328⟩,⟨(R u79 Z811 79),Z1583,Z2677,Z3895⟩,⟨Z1037,(R u101 Z1937 101),Z2903,Z4071⟩⟩,⟨⟨(R u65 Z434 65),Z1235,Z2329,(R (R Z3180 u64 64) u190 190)⟩,⟨Z615,(R u21 Z1452 21),(R u121 Z2516 121),Z3496⟩,⟨(R (R Z904 u2 2) u17 17),Z1609,Z2793,Z3924⟩,⟨(R u21 Z1085 21),Z2011,(R u121 Z2934 121),Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4125,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1107 85),(R (R Z2035 u38 38) u39 39),(R u121 Z2939 121)⟩,⟨(R u65 Z449 65),(R u121 Z1265 121),Z2358,Z3199⟩,⟨(R u79 (R u78 Z648 78) 79),(R u85 Z1481 85),(R (R (R Z2565 u34 34) u49 49) u178 178),Z3505⟩,⟨Z923,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2798,Z3931⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4153,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1158 85),(R (R (R (R Z2138 u34 34) u41 41) u44 44) u170 170),(R u57 Z2955 57)⟩,⟨Z499,Z1328,Z2388,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u79 Z753 79),Z1527,Z2626,Z3613⟩,⟨Z968,Z1757,Z2839,Z4032⟩⟩,⟨⟨Z184,Z1196,(R (R (R (R Z2192 u35 35) u41 41) u44 44) u171 171),(R u57 Z3013 57)⟩,⟨(R u79 Z544 79),Z1369,Z2425,Z3299⟩,⟨Z795,Z1548,(R u36 Z2657 36),Z3814⟩,⟨Z1001,(R (R (R u36 (R Z1843 u35 35) 36) u44 44) u164 164),(R (R Z2881 u64 64) u184 184),Z4055⟩⟩,⟨⟨(R u79 Z335 79),Z1222,(R (R Z2273 u100 100) u124 124),(R u121 Z3138 121)⟩,⟨Z576,Z1426,Z2468,Z3417⟩,⟨(R u78 Z816 78),Z1588,(R (R Z2699 u100 100) u124 124),(R u33 Z3904 33)⟩,⟨(R u21 Z1044 21),Z1957,Z2910,(R u33 Z4081 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4132,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),Z2051,(R u121 Z2943 121)⟩,⟨Z475,(R u121 Z1277 121),(R u78 Z2365 78),Z3206⟩,⟨(R u78 Z703 78),(R u85 Z1490 85),Z2588,Z3521⟩,⟨Z927,Z1644,(R Z2803 u117 117),Z3938⟩⟩,⟨⟨Z141,(R u85 Z1168 85),Z2144,(R u121 Z2979 121)⟩,⟨(R u78 Z503 78),Z1338,Z2409,Z3246⟩,⟨(R u79 Z763 79),Z1533,Z2643,Z3743⟩,⟨Z972,(R (R Z1762 u97 97) u100 100),Z2849,(R u33 Z4036 33)⟩⟩,⟨⟨(R u78 Z284 78),Z1201,Z2205,(R u121 Z3037 121)⟩,⟨Z548,Z1384,Z2429,Z3306⟩,⟨(R u79 (R u78 Z804 78) 79),Z1558,(R u60 Z2662 60),Z3823⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1895 101),Z2890,Z4061⟩⟩,⟨⟨Z372,Z1226,(R u101 Z2307 101),(R Z3155 u117 117)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1434,Z2478,Z3425⟩,⟨Z821,(R u79 Z1595 79),Z2771,Z3910⟩,⟨(R u85 Z1062 85),(R u101 Z1988 101),(R u57 Z2922 57),(R u33 Z4089 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4139,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1130 21),(R Z2060 u100 100),(R u60 (R u57 Z2947 57) 60)⟩,⟨Z488,Z1305,Z2369,Z3210⟩,⟨(R u78 Z709 78),Z1501,Z2592,Z3545⟩,⟨(R Z934 u81 81),Z1653,Z2813,Z4019⟩⟩,⟨⟨(R u36 Z161 36),Z1180,Z2164,Z2999⟩,⟨Z512,Z1353,Z2414,Z3260⟩,⟨(R u79 Z771 79),Z1539,Z2647,Z3750⟩,⟨Z982,Z1811,(R Z2854 u117 117),Z4042⟩⟩,⟨⟨(R u78 Z290 78),Z1214,Z2220,(R u121 Z3041 121)⟩,⟨(R u79 Z555 79),Z1390,Z2444,(R Z3315 u124 124)⟩,⟨(R u79 Z808 79),(R Z1579 u15 15),(R u36 Z2666 36),Z3866⟩,⟨Z1033,(R u101 Z1934 101),Z2899,Z4068⟩⟩,⟨⟨Z403,Z1231,(R u101 Z2320 101),Z3168⟩,⟨Z612,(R Z1444 u124 124),Z2485,Z3488⟩,⟨Z894,(R u79 Z1599 79),Z2790,Z3917⟩,⟨(R u21 Z1078 21),(R u101 Z1998 101),(R u121 Z2931 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4146,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1142 21),(R u121 Z2102 121),(R u57 Z2951 57)⟩,⟨Z495,(R (R Z1312 u28 28) u154 154),(R u78 Z2373 78),Z3231⟩,⟨(R u78 Z721 78),Z1513,(R (R (R Z2615 u35 35) u49 49) u179 179),Z3557⟩,⟨(R (R Z957 u3 3) u17 17),Z1657,(R (R Z2830 u39 39) u53 53),Z4025⟩⟩,⟨⟨Z175,Z1190,Z2168,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u79 Z539 79),(R (R Z1363 u28 28) u155 155),(R u79 Z2418 79),Z3292⟩,⟨(R u79 Z775 79),(R u78 Z1543 78),(R u60 Z2652 60),Z3756⟩,⟨Z989,(R u36 Z1837 36),Z2863,Z4049⟩⟩,⟨⟨(R u79 Z331 79),Z1218,Z2253,(R u57 Z3118 57)⟩,⟨Z565,Z1421,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3355⟩,⟨(R u79 Z812 79),Z1584,Z2680,Z3900⟩,⟨Z1038,(R u101 Z1938 101),Z2906,Z4072⟩⟩,⟨⟨(R u65 Z437 65),(R u57 Z1239 57),Z2341,(R (R Z3181 u64 64) u190 190)⟩,⟨Z616,(R u21 Z1456 21),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3498⟩,⟨(R (R Z906 u2 2) u17 17),Z1614,Z2794,Z3925⟩,⟨(R u85 Z1103 85),(R u36 Z2028 36),(R u121 Z2935 121),Z4120⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

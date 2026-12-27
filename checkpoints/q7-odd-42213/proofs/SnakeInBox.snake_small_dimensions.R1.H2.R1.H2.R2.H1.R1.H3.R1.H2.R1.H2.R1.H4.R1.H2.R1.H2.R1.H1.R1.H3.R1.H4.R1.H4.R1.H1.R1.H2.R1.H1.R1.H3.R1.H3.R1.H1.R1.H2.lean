import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558702215196) (lf 57349) (lf 57349)) (lf 876591) (lf 132506252353681) (lf 62129856897071)) (node (node (lf 113810124972175) (lf 1597512) (lf 113810124972175) (lf 113810124972175)) (lf 12148170899) (lf 16846151899) (lf 958565)) (node (node (lf 18143619768341) (lf 139653412798566) (lf 18143619768341) (lf 18143619768341)) (lf 17114325179) (lf 123710025162959) (lf 1153061709118423230)) (node (lf 35736342732825) (lf 745551) (lf 4353927054535982596134) (lf 3178845))) (node (node (node (lf 4630585349) (lf 117658348077086) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 1744981) (lf 140203773255855)) (node (node (lf 1204243) (lf 16912449603) (lf 1204243) (lf 1204243)) (lf 1556658) (lf 68725987057693) (lf 974935)) (node (lf 102814874558611) (lf 811075) (lf 9371954918370892693662) (lf 3260675)) (node (lf 123705863905425) (lf 6241755205) (lf 7584161895) (lf 3285391))) (node (node (node (lf 2617434119) (lf 1925155) (lf 2617434119) (lf 2617434119)) (lf 7449600047) (lf 9003002018649834291348) (lf 132507057660081)) (node (node (lf 46730922074117) (lf 125358553464916) (lf 46730922074117) (lf 46730922074117)) (lf 16845856923) (lf 139103322218701) (lf 2072701)) (node (lf 103914386186381) (lf 117111747289221) (lf 141302345474257) (lf 3178789)) (node (lf 15369281669) (lf 6375989319) (lf 1007723) (lf 123154966773776))) (node (node (node (lf 10268778631) (lf 138550545711156) (lf 10268778631) (lf 10268778631)) (lf 62126769446957) (lf 123709622509721) (lf 1007667)) (node (node (lf 117108257235077) (lf 126458870415456) (lf 117108257235077) (lf 117108257235077)) (lf 139100906021021) (lf 53332690001999) (lf 9445872510601273245884)) (node (lf 122608365609119) (lf 127008023109831) (lf 59930162274341) (lf 3350935)) (node (lf 15503581351) (lf 8781650092566125265038) (lf 110016824868412175078228012) (lf 117657945423896)))) (node (node (node (node (lf 548871) (lf 126454307012636) (lf 548871) (lf 548871)) (lf 1925293) (lf 1728595) (lf 69826438291503)) (node (node (lf 927837190414786694) (lf 14362894422) (lf 927837190414786694) (lf 927837190414786694)) (lf 1482805) (lf 1810525) (lf 8389566549)) (node (node (lf 119307817394313) (lf 16913358972) (lf 119307817394313) (lf 119307817394313)) (lf 17114325151) (lf 123710025097375) (lf 141304359002337)) (node (lf 53330676293661) (lf 1679555) (lf 131407277777095) (lf 3211615))) (node (node (node (lf 10000343173) (lf 10604077086) (lf 10000343173) (lf 10000343173)) (lf 11611185293) (lf 522468140014780436) (lf 1974385)) (node (node (lf 1812127763) (lf 14227767368) (lf 1812127763) (lf 1812127763)) (lf 532533) (lf 105180088500219139439820828) (lf 2056315)) (node (lf 837756402579759250) (lf 1859779) (lf 53332690051105) (lf 3350935)) (node (lf 319523) (lf 14027432133) (lf 62129454227529) (lf 3187075))) (node (node (node (lf 13355786375) (lf 12080119860) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 423386199232135190) (lf 9445818464107209818288)) (node (node (lf 46732801122309) (lf 131955623329876) (lf 46732801122309) (lf 46732801122309)) (lf 68723570860085) (lf 121510330736797) (lf 563017031416119356)) (node (lf 8117288054694580748428) (lf 1026932878448541828) (lf 8302034753247350751392) (lf 3227943)) (node (lf 125906229436549) (lf 7449731087) (lf 2056427) (lf 131951059927056))) (node (node (node (lf 10268844169) (lf 589888) (lf 10268844169) (lf 10268844169)) (lf 16174686383) (lf 123159866671256) (lf 2007267)) (node (node (lf 117110136348821) (lf 138553498501216) (lf 117110136348821) (lf 117110136348821)) (lf 139100905906333) (lf 53332689936415) (lf 572024230805094494)) (node (lf 8191210140627843104910) (lf 1035945575865442498) (lf 4280131071041755185188) (lf 3211591)) (node (lf 15637733541) (lf 53331750395977) (lf 139104396091597) (lf 10201423896)))) (node (node (node (node (lf 1204357) (lf 138548935098396) (lf 1204357) (lf 1204357)) (lf 128655344124076) (lf 6107619411) (lf 140203907735783)) (node (node (lf 44533509398537) (lf 15302418532) (lf 44533509398537) (lf 44533509398537)) (lf 103915996881045) (lf 68725718605909) (lf 16980549861)) (node (node (lf 118757524668552) (lf 139654083887216) (lf 118757524668552) (lf 118757524668552)) (lf 4362592305) (lf 140202699612319) (lf 141304291885280)) (node (lf 88521357631641) (lf 1925327) (lf 1071984270166999206) (lf 3309923))) (node (node (node (lf 13221601413) (lf 139648580960286) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 117112149942421) (lf 508967238281003056)) (node (node (lf 14161191059) (lf 15435874376) (lf 14161191059) (lf 14161191059)) (lf 4228358203) (lf 139103322218715) (lf 8523833435)) (node (lf 1286173) (lf 55531042054213) (lf 53332622934048) (lf 3178773)) (node (lf 55528894341157) (lf 15906480325) (lf 15638257893) (lf 86871082516496))) (node (node (node (lf 891803995215036551) (lf 116560312827956) (lf 891803995215036551) (lf 891803995215036551)) (lf 16040583343) (lf 122610110881991) (lf 958563)) (node (node (lf 117108257235091) (lf 125358687682646) (lf 117108257235091) (lf 117108257235091)) (lf 68723839311917) (lf 9298167940976811344028) (lf 139105067180221)) (node (lf 1302559) (lf 56630151028807) (lf 9445746396616225063072) (lf 3195179)) (node (lf 1324083581831888902) (lf 16040730831) (lf 62129722662957) (lf 86871619387416))) (node (node (node (lf 112710479126669) (lf 15301640256) (lf 112710479126669) (lf 112710479126669)) (lf 16174686353) (lf 6376087635) (lf 2056403)) (node (node (lf 7822230220957683957892) (lf 15772450916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1135011022027194524) (lf 69825364418639) (lf 572022031244836926)) (node (lf 18144022470673) (lf 44535120453701) (lf 9003074085041039229092) (lf 3195211)) (node (lf 15637815461) (lf 62128917192721) (lf 139104127590573) (lf 139648178307096)))) (node (node (node (node (lf 1597587) (lf 10603749406) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 14295916691) (lf 140203907735727)) (node (node (lf 7674638247921714299016) (lf 1597547) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1098977826827436180) (lf 68725987057749) (lf 16443547829)) (node (lf 10404369013426501148690) (lf 1597507) (lf 140202699514015) (lf 3187075)) (node (lf 123705863954585) (lf 1679437) (lf 1908841) (lf 3342701))) (node (node (node (lf 1105927) (lf 589859) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 8117540287063797563540) (lf 132507192107217)) (node (node (lf 46730922074131) (lf 16912449608) (lf 46730922074131) (lf 46730922074131)) (lf 12685107355) (lf 139103053766813) (lf 16980598971)) (node (lf 3394471141484863324172) (lf 55531042021381) (lf 123710025212065) (lf 3277079)) (node (lf 11611185285) (lf 1695823) (lf 1925227) (lf 13087408144))) (node (node (node (lf 40133852209157) (lf 126455917625396) (lf 40133852209157) (lf 40133852209157)) (lf 35737416622097) (lf 122060287959238) (lf 974931)) (node (node (lf 86321931657349) (lf 131955757547606) (lf 86321931657349) (lf 86321931657349)) (lf 68723570745373) (lf 1826911) (lf 9445872513900345131196)) (node (lf 52231030431767) (lf 56630687948871) (lf 15504023779) (lf 3195187)) (node (lf 1368199) (lf 13893165199) (lf 68726792429645) (lf 10201096216))) (node (node (node (lf 17043571204103) (lf 16107044928) (lf 17043571204103) (lf 17043571204103)) (lf 3959840787) (lf 14832853203) (lf 1728691)) (node (node (lf 47830836371475) (lf 15435915366) (lf 47830836371475) (lf 47830836371475)) (lf 69823350956063) (lf 105785658228184424664121374) (lf 140204578693311)) (node (lf 53328528793625) (lf 468418346611146760) (lf 9003074085041038983332) (lf 3342667)) (node (lf 1044931881714614408) (lf 132505178595473) (lf 9298240007368015970476) (lf 10469507100))))) (node (node (node (node (node (lf 155653) (lf 117658213859356) (lf 155653) (lf 155653)) (lf 10994736881380318609442) (lf 1080987069898670284) (lf 69826572574799)) (node (node (lf 113811198713999) (lf 14227767363) (lf 113811198713999) (lf 113811198713999)) (lf 1532083) (lf 14967070875) (lf 958549)) (node (node (lf 13745439023113) (lf 16107044971) (lf 13745439023113) (lf 13745439023113)) (lf 140200551866527) (lf 140202833862871) (lf 1153061708313116862)) (node (lf 53328528777241) (lf 745539) (lf 4353900032388126785574) (lf 3195229))) (node (node (node (lf 2483134469) (lf 123155906297886) (lf 2483134469) (lf 2483134469)) (lf 12685025453) (lf 51132995625029) (lf 8855513644349823500462)) (node (node (lf 1543675923) (lf 16913031292) (lf 1543675923) (lf 1543675923)) (lf 1458342) (lf 68725718556749) (lf 8523800679)) (node (lf 120409073885339) (lf 1614019) (lf 9371950412022486253726) (lf 3293443)) (node (lf 725166411895472272) (lf 7315497029) (lf 62129454243913) (lf 3309935))) (node (node (node (lf 4764917767) (lf 16107044899) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 1761367) (lf 9445818464107210014928)) (node (node (lf 46732801155093) (lf 126458065109076) (lf 46732801155093) (lf 46732801155093)) (lf 9224227824150620029082) (lf 123709890863261) (lf 68727732019293)) (node (lf 121508719730843) (lf 125907840311429) (lf 123709890896033) (lf 3227941)) (node (lf 99517413499013) (lf 7449731143) (lf 1941739) (lf 125353990062096))) (node (node (node (lf 84122371432581) (lf 139650057355316) (lf 84122371432581) (lf 84122371432581)) (lf 62125695672337) (lf 123709622493337) (lf 811091)) (node (node (lf 117110136316053) (lf 15033262176) (lf 117110136316053) (lf 117110136316053)) (lf 103915996946589) (lf 69825498701911) (lf 2089087)) (node (lf 122608365592719) (lf 118211393151111) (lf 4280131071041755430980) (lf 3178821)) (node (lf 15503515783) (lf 1712209) (lf 139104396091621) (lf 123155503644696)))) (node (node (node (node (lf 548883) (lf 10469859356) (lf 548883) (lf 548883)) (lf 1532079) (lf 5839167571) (lf 110620845065368920025317422)) (node (node (lf 927837191354318991) (lf 15033172035) (lf 927837191354318991) (lf 927837191354318991)) (lf 33538661834773) (lf 53332555817045) (lf 8389566517)) (node (node (lf 87971199090824) (lf 17046683755) (lf 87971199090824) (lf 87971199090824)) (lf 140200551768223) (lf 140202833862815) (lf 141304358904033)) (node (lf 53328528744465) (lf 1794253) (lf 128108608413863) (lf 3244383))) (node (node (node (lf 11074084997) (lf 15771877406) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 522464291522641940) (lf 62129856946257)) (node (node (lf 3422740499) (lf 14362001480) (lf 3422740499) (lf 3422740499)) (lf 434201) (lf 105181121531399715726917660) (lf 8523849851)) (node (lf 981886983952629915) (lf 1613893) (lf 53332689952801) (lf 3211529)) (node (lf 417827) (lf 14832771277) (lf 7047258185) (lf 3219847))) (node (node (node (lf 11208351879) (lf 12080144436) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 531476438915366934) (lf 9445818464106941382832)) (node (node (lf 83417800140907063963435012) (lf 138552693194836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 68723570860061) (lf 139103053717661) (lf 563017031415988284)) (node (lf 8117414157133615939732) (lf 1026937276495052932) (lf 9445746397716005191840) (lf 3309863)) (node (lf 1026919682631049348) (lf 4058707078566841466894) (lf 1941613) (lf 138548129792016))) (node (node (node (lf 9887797121270329483268) (lf 14227767360) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030849681) (lf 1794139) (lf 2007251)) (node (node (lf 117110136283269) (lf 139653010145376) (lf 117110136283269) (lf 117110136283269)) (lf 851282596235411612) (lf 69825498701855) (lf 572024230805094462)) (node (lf 999903581619609742) (lf 963883583311200390) (lf 128108474179749) (lf 3227975)) (node (lf 11879637129) (lf 62128917192777) (lf 139104396091565) (lf 15771828248)))) (node (node (node (node (lf 1597573) (lf 139648446742556) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 5839151123) (lf 132507192058063)) (node (node (lf 114908697059469) (lf 15435874371) (lf 114908697059469) (lf 114908697059469)) (lf 846776247694688404) (lf 51133398294557) (lf 16980549845)) (node (node (lf 118757994471560) (lf 139654889193596) (lf 118757994471560) (lf 118757994471560)) (lf 35738356162593) (lf 140202699579599) (lf 141304291786976)) (node (lf 88521357631633) (lf 1794243) (lf 1044962122311188646) (lf 3342691))) (node (node (node (lf 11074183301) (lf 12080021539) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488437388) (lf 121510599237829) (lf 508967238012370992)) (node (node (lf 14161240211) (lf 876616) (lf 14161240211) (lf 14161240211)) (lf 4228341811) (lf 123709890977949) (lf 8523833403)) (node (lf 33537319477275) (lf 46734143692805) (lf 53332622835744) (lf 3326229)) (node (lf 55528894275589) (lf 13758931085) (lf 16175145191) (lf 98965710602256))) (node (node (node (lf 1122313) (lf 117659824472116) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 999917878962176198) (lf 958547)) (node (node (lf 99516339626131) (lf 126458199326806) (lf 99516339626131) (lf 99516339626131)) (lf 68723839311901) (lf 9298167940976811278492) (lf 141304224653501)) (node (lf 34636831121431) (lf 56630687899719) (lf 1859683) (lf 3244331)) (node (lf 1433767) (lf 14027448463) (lf 68727060930637) (lf 10200834072))) (node (node (node (lf 112711552966797) (lf 15435874368) (lf 112711552966797) (lf 112711552966797)) (lf 1080961229026328720) (lf 8255168603) (lf 2056371)) (node (node (lf 47830433718291) (lf 131956697071716) (lf 47830433718291) (lf 47830433718291)) (lf 1564735) (lf 52232641437727) (lf 141304358887615)) (node (lf 35736342749213) (lf 468418346611163204) (lf 8707908163813707907236) (lf 3244363)) (node (lf 15637815433) (lf 101553901283135817486237712) (lf 130307497500845) (lf 86871887822876)))) (node (node (node (node (lf 106662426886276) (lf 13087522846) (lf 106662426886276) (lf 106662426886276)) (lf 7315234853) (lf 14698602707) (lf 132507191861423)) (node (node (lf 7674638256168252850316) (lf 1925315) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9002857884217955877012) (lf 53332555767837) (lf 16443416757)) (node (lf 87421711769747) (lf 565315) (lf 8265145767599913156766) (lf 3195139)) (node (lf 88521223381137) (lf 5436448837) (lf 62129454243941) (lf 3211631))) (node (node (node (lf 1543577607) (lf 14227767331) (lf 1543577607) (lf 1543577607)) (lf 7449485359) (lf 9003002018649834406036) (lf 132507192107185)) (node (node (lf 46731190509587) (lf 17046683720) (lf 46731190509587) (lf 46731190509587)) (lf 16845873339) (lf 123709890928845) (lf 17114816731)) (node (lf 3394471143134332092428) (lf 97926681079912863791333380) (lf 123710025179297) (lf 3293463)) (node (lf 15369347237) (lf 5436465223) (lf 893035) (lf 9664266256))) (node (node (node (lf 9739988966106397196292) (lf 12080472116) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 62126769446959) (lf 122060220809414) (lf 974899)) (node (node (lf 99516339658901) (lf 138552827412566) (lf 99516339658901) (lf 99516339658901)) (lf 95507501207548606221221916) (lf 53332690034775) (lf 9445872513900345000124)) (node (lf 2287540397372235497486) (lf 56630687883271) (lf 1053968771944571074) (lf 3309875)) (node (lf 1892519) (lf 16040845519) (lf 68726792429613) (lf 13087473688))) (node (node (node (lf 87420906365063) (lf 16912449600) (lf 87420906365063) (lf 87420906365063)) (lf 11289668610479358230546) (lf 16846135515) (lf 1126034062429536434)) (node (node (lf 47830836371463) (lf 15772467302) (lf 47830836371463) (lf 47830836371463)) (lf 69823216705567) (lf 123710025195735) (lf 140203773386943)) (node (lf 35736342749201) (lf 647245) (lf 1892455) (lf 3178833)) (node (lf 127554490237064) (lf 132506252353741) (lf 1957999) (lf 10469531676))))) (node (node (node (node (node (lf 548869) (lf 123155772080156) (lf 548869) (lf 548869)) (lf 1433773) (lf 1008921229322190992) (lf 69826572574767)) (node (node (lf 113810124955783) (lf 14228676692) (lf 113810124955783) (lf 113810124955783)) (lf 1466515) (lf 14698569883) (lf 958517)) (node (node (lf 88520954912905) (lf 16108052592) (lf 88520954912905) (lf 88520954912905)) (lf 12819226783) (lf 123710025162911) (lf 1148555359906676926)) (node (lf 35736342732817) (lf 12175328519692063703106) (lf 4353927054535982366758) (lf 3277149))) (node (node (node (lf 2483200005) (lf 125354929586206) (lf 2483200005) (lf 2483200005)) (lf 15906250925) (lf 51132995510293) (lf 9372026984762365821102)) (node (node (lf 1812111379) (lf 17046683715) (lf 1812111379) (lf 1812111379)) (lf 1556646) (lf 51132995575837) (lf 8523800663)) (node (lf 102815008776339) (lf 1630403) (lf 1843297) (lf 3318163)) (node (lf 1008894837821505680) (lf 7315628109) (lf 7047274569) (lf 3342703))) (node (node (node (lf 4765048839) (lf 16912449571) (lf 4765048839) (lf 4765048839)) (lf 12819243183) (lf 52232641372183) (lf 9445818464107210014896)) (node (node (lf 46731190509573) (lf 14227955796) (lf 46731190509573) (lf 46731190509573)) (lf 1548349) (lf 139103322218653) (lf 68727732019261)) (node (lf 103914654638229) (lf 125908377182341) (lf 141302345441441) (lf 3326245)) (node (lf 125906229502117) (lf 5302181903) (lf 1958123) (lf 126453501706256))) (node (node (node (lf 9731907717) (lf 548928) (lf 9731907717) (lf 9731907717)) (lf 62126769446929) (lf 123159866687700) (lf 4501537042519412064306)) (node (node (lf 99516339626117) (lf 15772418144) (lf 99516339626117) (lf 99516339626117)) (lf 139100905971885) (lf 53332690001951) (lf 69827243663455)) (node (lf 999887088878043278) (lf 127007486173319) (lf 4280131071041755430948) (lf 3195205)) (node (lf 11879637157) (lf 53331750412361) (lf 132507057823949) (lf 125354526933016)))) (node (node (node (node (lf 9518817198302440767492) (lf 15771861020) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 6107603027) (lf 110621361578709332567638062)) (node (node (lf 927837191354310790) (lf 15033983072) (lf 927837191354310790) (lf 927837191354310790)) (lf 33538661720085) (lf 68725987057755) (lf 7852564565)) (node (node (lf 972865490711117960) (lf 17047576702) (lf 972865490711117960) (lf 972865490711117960)) (lf 1144019321196232862) (lf 140202699612375) (lf 141304224686305)) (node (lf 53330676293657) (lf 1695939) (lf 131407143297191) (lf 3318163))) (node (node (node (lf 13221568645) (lf 131951999451166) (lf 13221568645) (lf 13221568645)) (lf 12684992653) (lf 522468140014665748) (lf 62129722499121)) (node (node (lf 10403094675) (lf 15033172040) (lf 10403094675) (lf 10403094675)) (lf 532505) (lf 105181121517887267174711324) (lf 8389615707)) (node (lf 981886983818403986) (lf 46734412161093) (lf 53332555735073) (lf 3293449)) (node (lf 811043) (lf 15906513101) (lf 7584161865) (lf 83572547584016))) (node (node (node (lf 13355835527) (lf 13087703092) (lf 13355835527) (lf 13355835527)) (lf 16040452263) (lf 531472590289027094) (lf 9445818463007429755056)) (node (node (lf 86321931657363) (lf 139652204838996) (lf 86321931657363) (lf 86321931657363)) (lf 68723839311925) (lf 139103053652125) (lf 563017030879117372)) (node (lf 8117414157133615939724) (lf 1630279) (lf 9445746397716005126304) (lf 3326247)) (node (lf 1368103) (lf 14027448519) (lf 68727060930661) (lf 139647641436176))) (node (node (node (lf 86321394720901) (lf 14362001472) (lf 86321394720901) (lf 86321394720901)) (lf 11879686289) (lf 6376104027) (lf 2007219)) (node (node (lf 6641530511650192507012) (lf 126459138850916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1135011022429913244) (lf 69825364451415) (lf 572024230804963390)) (node (lf 999903581552459918) (lf 1035941177349128326) (lf 130307497435301) (lf 3342663)) (node (lf 15637815463) (lf 53331750363153) (lf 132507057627309) (lf 131951596797976)))) (node (node (node (node (lf 1204359) (lf 98966650126366) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 14430150867) (lf 132507192058031)) (node (node (lf 6493974569610265067656) (lf 15436636262) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1098981675319574692) (lf 68725718605853) (lf 16980549813)) (node (lf 972865490711117960) (lf 35738221944865) (lf 122609976598687) (lf 141304157569248)) (node (lf 123705863954589) (lf 1925339) (lf 1071984270166769830) (lf 3178861))) (node (node (node (lf 13221666949) (lf 524323) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 119311307415701) (lf 508966138500743216)) (node (node (lf 945853788618653843) (lf 1925192) (lf 945853788618653843) (lf 945853788618653843)) (lf 12819341499) (lf 139103053766869) (lf 17114833147)) (node (lf 51129237069845) (lf 55530236715013) (lf 53332488618016) (lf 3211543)) (node (lf 10773132750418740527108) (lf 15906611405) (lf 16175145189) (lf 9664200720))) (node (node (node (lf 40133852209159) (lf 123157382692916) (lf 40133852209159) (lf 40133852209159)) (lf 8781505959783715618958) (lf 122060287959250) (lf 1007735)) (node (node (lf 117108525670547) (lf 14362173526) (lf 117108525670547) (lf 117108525670547)) (lf 68723570810925) (lf 9298154428528259072156) (lf 139104127525053)) (node (lf 52229017165847) (lf 47833655336967) (lf 6913040483) (lf 3309867)) (node (lf 11745419399) (lf 14966972615) (lf 68727060930605) (lf 98966247473176))) (node (node (node (lf 918828891648401540) (lf 876608) (lf 918828891648401540) (lf 918828891648401540)) (lf 1466419) (lf 4501428942933745877018) (lf 1859795)) (node (node (lf 47830836387863) (lf 138553766936676) (lf 47830836387863) (lf 47830836387863)) (lf 69823350956091) (lf 69825364418591) (lf 141304358756543)) (node (lf 53328528793629) (lf 468414498119122952) (lf 9003056068993060733092) (lf 3260747)) (node (lf 96768164659336) (lf 132506252353743) (lf 139104127393965) (lf 10469269532)))) (node (node (node (node (lf 1089541) (lf 10603790366) (lf 1089541) (lf 1089541)) (lf 7315365933) (lf 14430134419) (lf 140203773452495)) (node (node (lf 7674638256168252850312) (lf 16107044931) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1098981675319459988) (lf 68725987057741) (lf 1040503)) (node (lf 102815008792731) (lf 581699) (lf 9371954918371161194654) (lf 3227907)) (node (lf 123705863938201) (lf 6241787981) (lf 7047274597) (lf 3244399))) (node (node (node (lf 2617319431) (lf 15301640227) (lf 2617319431) (lf 2617319431)) (lf 4228243495) (lf 9002984002601856041108) (lf 132507057856721)) (node (node (lf 46732801122323) (lf 117661971955796) (lf 46732801122323) (lf 46732801122323)) (lf 12819325083) (lf 139103322218709) (lf 17114816699)) (node (lf 88521223397525) (lf 97926681115943859833552900) (lf 123710025113761) (lf 3326231)) (node (lf 12148056197) (lf 6376005711) (lf 909419) (lf 116557896908816))) (node (node (node (lf 84122371432583) (lf 15772057652) (lf 84122371432583) (lf 84122371432583)) (lf 62125695688721) (lf 123709622509781) (lf 1007715)) (node (node (lf 117108525703317) (lf 139652339056726) (lf 117108525703317) (lf 117108525703317)) (lf 103916399665309) (lf 69825498701915) (lf 9445872513899808129212)) (node (lf 3468267126628559306766) (lf 98531217785703672605851654) (lf 1876069) (lf 3178813)) (node (lf 15503515783) (lf 14966972559) (lf 110016382146554406048989228) (lf 10201137176))) (node (node (node (lf 113809185431687) (lf 17046683712) (lf 113809185431687) (lf 113809185431687)) (lf 1482931) (lf 14832853147) (lf 2007157)) (node (node (lf 10256524826167014998022) (lf 131956831289446) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11732417495893935505438) (lf 140202833862875) (lf 1153061709118554334)) (node (lf 53328528793617) (lf 745549) (lf 61029808365639) (lf 3211601)) (node (lf 127555161342088) (lf 123709085556881) (lf 69826572574823) (lf 13087506460))))) (node (node (node (node (node (lf 155655) (lf 125354795368476) (lf 155655) (lf 155655)) (lf 1532077) (lf 1080978823360118928) (lf 69826438291535)) (node (node (lf 113811198828687) (lf 14362001475) (lf 113811198828687) (lf 113811198828687)) (lf 12550824083) (lf 9224371956933029675162) (lf 8389566565)) (node (node (lf 119307280490633) (lf 16912449643) (lf 119307280490633) (lf 119307280490633)) (lf 17114325167) (lf 140202833862863) (lf 141304359002353)) (node (lf 53328528777233) (lf 1695949) (lf 4353927053985891008550) (lf 3342685))) (node (node (node (lf 4630683653) (lf 126454441230366) (lf 4630683653) (lf 4630683653)) (lf 12684992677) (lf 522468140014780484) (lf 9372022478413690945710)) (node (node (lf 3422724115) (lf 17047249022) (lf 3422724115) (lf 3422724115)) (lf 12752142502) (lf 68725718556701) (lf 7986798679)) (node (lf 120407194820755) (lf 1728707) (lf 53332690051153) (lf 3326211)) (node (lf 303139) (lf 7315496973) (lf 7584161893) (lf 3252619))) (node (node (node (lf 11208302727) (lf 17046683683) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 531476438915366982) (lf 8892402629997261095088)) (node (node (lf 46732801187861) (lf 15772319828) (lf 46732801187861) (lf 46732801187861)) (lf 68723839311931) (lf 139103053717709) (lf 563017031416119388)) (node (lf 6936696433977169445004) (lf 954875284410613892) (lf 9445746397716005191888) (lf 3211559)) (node (lf 125905692565637) (lf 7449862223) (lf 1925347) (lf 15771762704))) (node (node (node (lf 10268778629) (lf 1597504) (lf 10268778629) (lf 10268778629)) (lf 11879702673) (lf 119311374647448) (lf 2056437)) (node (node (lf 117108525670533) (lf 131956428636256) (lf 117108525670533) (lf 117108525670533)) (lf 139100905971869) (lf 69825498701903) (lf 69826975227999)) (node (lf 999903581619609754) (lf 127008023044231) (lf 4280113054993776934948) (lf 3227973)) (node (lf 11208532105) (lf 62127843434569) (lf 132507057823917) (lf 126454038577176)))) (node (node (node (node (lf 1106053) (lf 131951865233436) (lf 1106053) (lf 1106053)) (lf 1925307) (lf 5704933395) (lf 110621361574202983892762670)) (node (node (lf 44533509398543) (lf 15301640259) (lf 44533509398543) (lf 44533509398543)) (lf 4279914870218672078868) (lf 53332555816989) (lf 7852433461)) (node (node (lf 118757994471572) (lf 138554572243056) (lf 118757994471572) (lf 118757994471572)) (lf 4362592317) (lf 122610245099679) (lf 141304291885296)) (node (lf 53330676293649) (lf 1794255) (lf 1071984270166999238) (lf 3228003))) (node (node (node (lf 10000375941) (lf 138549069316126) (lf 10000375941) (lf 10000375941)) (lf 15906349229) (lf 121510330785941) (lf 508967238281003088)) (node (node (lf 12013707411) (lf 15301640264) (lf 12013707411) (lf 12013707411)) (lf 1531963) (lf 123709890978005) (lf 8389615675)) (node (lf 981886983952621714) (lf 55530505183301) (lf 53332622934096) (lf 3326221)) (node (lf 1351717) (lf 14832738501) (lf 132506789404901) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 12080185396) (lf 13356032135) (lf 13356032135)) (lf 12819226767) (lf 531476438915268630) (lf 1007733)) (node (node (lf 99516071190675) (lf 123159664394326) (lf 99516071190675) (lf 99516071190675)) (lf 35738221912093) (lf 9298167940976811344076) (lf 563013732344234044)) (node (lf 8117414157133615890572) (lf 47834058006599) (lf 9445746397715736690848) (lf 3162411)) (node (lf 56628003266567) (lf 14966989007) (lf 62129722662989) (lf 85772107743256))) (node (node (node (lf 95118293082253) (lf 15033172032) (lf 95118293082253) (lf 95118293082253)) (lf 16174686381) (lf 8255152219) (lf 2056419)) (node (node (lf 7822122132367603810436) (lf 15301697636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1135011022429847708) (lf 52232909938719) (lf 572024230268092478)) (node (lf 1318945) (lf 1035945575395639430) (lf 9003074085041039229124) (lf 3162443)) (node (lf 15637733513) (lf 62127843385361) (lf 139104127590605) (lf 138548666662936)))) (node (node (node (node (lf 1597575) (lf 10603724830) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 14698586323) (lf 140203907735759)) (node (node (lf 7674566190327676371080) (lf 1925187) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1098981675319574676) (lf 53332555767885) (lf 16443547861)) (node (lf 10404369013426366930962) (lf 292768064666468384) (lf 140202699579551) (lf 3162371)) (node (lf 88521357598865) (lf 1053962173398220994) (lf 1071983720075411622) (lf 3309933))) (node (node (node (lf 13221798021) (lf 1597475) (lf 13221798021) (lf 13221798021)) (lf 3288719399) (lf 9003002018649834406084) (lf 141303419363565)) (node (node (lf 1220629) (lf 16107044936) (lf 1220629) (lf 1220629)) (lf 12685107379) (lf 121510733455517) (lf 16980599003)) (node (lf 3394471143134332141580) (lf 55531042086981) (lf 123710025212121) (lf 3227927)) (node (lf 12148121765) (lf 15906480269) (lf 131957033582820) (lf 9664225296))) (node (node (node (lf 40133315338245) (lf 125356405981236) (lf 40133315338245) (lf 40133315338245)) (lf 1450033) (lf 118761685926086) (lf 974947)) (node (node (lf 117110136283283) (lf 15772336214) (lf 117110136283283) (lf 117110136283283)) (lf 68723570810909) (lf 9298167940976408625308) (lf 9445872513900345131228)) (node (lf 34636696870935) (lf 56629748359175) (lf 106993846205060452603936802) (lf 3326251)) (node (lf 15503581351) (lf 16040714439) (lf 62129722466349) (lf 10201071640))) (node (node (node (lf 918828892453707908) (lf 1925184) (lf 918828892453707908) (lf 918828892453707908)) (lf 3557187603) (lf 14967087323) (lf 1859763)) (node (node (lf 47830433718279) (lf 139653278580836) (lf 47830433718279) (lf 47830433718279)) (lf 69823350956079) (lf 105784551419033653416149022) (lf 140204578824383)) (node (lf 35736342749209) (lf 468418346611163144) (lf 9003074083391570215076) (lf 3293515)) (node (lf 127555161342116) (lf 123709085573265) (lf 8855504637150434525356) (lf 98966515908636)))) (node (node (node (node (lf 1409359877) (lf 116558836432926) (lf 1409359877) (lf 1409359877)) (lf 7315234829) (lf 8043744303020015894674) (lf 140203773452463)) (node (node (lf 7674638256168252833928) (lf 16107724912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12752142502) (lf 53332555702301) (lf 974951)) (node (lf 120407194837147) (lf 680003) (lf 9371954918371161129118) (lf 3252619)) (node (lf 123705863938193) (lf 7315529805) (lf 57731273498697) (lf 3260783))) (node (node (node (lf 4764803079) (lf 15435874339) (lf 4764803079) (lf 4764803079)) (lf 7449468967) (lf 9003002017000365523092) (lf 132507057856689)) (node (node (lf 46731190542357) (lf 123159530176596) (lf 46731190542357) (lf 46731190542357)) (lf 16845889723) (lf 123709890928797) (lf 16846119099)) (node (lf 103914654638235) (lf 125908377247941) (lf 123709890961617) (lf 3326235)) (node (lf 15369412773) (lf 7449747535) (lf 876643) (lf 117657408552976))) (node (node (node (lf 9731907719) (lf 131953475846196) (lf 9731907719) (lf 9731907719)) (lf 35737416605713) (lf 119311441764505) (lf 1007699)) (node (node (lf 99516071190661) (lf 125359358771296) (lf 99516071190661) (lf 99516071190661)) (lf 139100906021045) (lf 53332690034719) (lf 9335178535360133824700)) (node (lf 122606352326811) (lf 98531217821735768159698950) (lf 59930162520133) (lf 3309887)) (node (lf 11745419399) (lf 16040714383) (lf 110016824881924623630434348) (lf 116558433779736))) (node (node (node (lf 96217938927759) (lf 589891) (lf 96217938927759) (lf 96217938927759)) (lf 12550840499) (lf 14967070931) (lf 1024117)) (node (node (lf 1253401) (lf 138553901154406) (lf 1253401) (lf 1253401)) (lf 12819325087) (lf 123710025195679) (lf 1153061709118554302)) (node (lf 53330676293663) (lf 647235) (lf 4353927054535982596166) (lf 3293521)) (node (lf 127555161325704) (lf 132505178579089) (lf 62129856897103) (lf 10469572636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x111a48ac353088d 0xa7248bc35909c2 0xb8c149c2930cda 0xa820e1c0e50386) (w 0x6f4149429d84fa 0x1aac376491981ca 0x2476205844a9237 0x247e363865f084d)) (q (w 0x248632c865f0dd9 0x112622786590891 0x113e37086670db9 0x112232cc51308a5) (w 0x93415346dd86a6 0x248e18386ff0dc3 0x113c17082e90422 0x15cc3348578924b))) (q (q (w 0x15e612980888ae7 0x1baa493c6770b21 0x1f404c49298bfa 0x1bf203bc39700ee) (w 0xd41a4407d8ce2 0x1b5c21b843b0bc6 0x26620b86930d6e 0x4a609e80ad0251)) (q (w 0x4f6220866b0871 0x1a4c36b86710875 0x1a4c35a86d68873 0x24ae20584288883) (w 0x215a496c6ab0d95 0x24be42f88610bc6 0x15fa498c1990225 0x38c21d49338aaa)))) (q (q (q (w 0x21c42f18440926b 0x21ac43d887d10f2 0x24e63d58770926f 0x1b6a49dc6b50db5) (w 0x24f638486b505ca 0x105449fc51708a9 0x214c40a885110c6 0x22b423088aa9283)) (q (w 0x21bc0cc88169287 0xc2415249458226 0x159a4a4c1db128f 0xc24150494b8cc6) (w 0x1ba24a7c87d129b 0x141422a49518d56 0x111c32f86e892a7 0x10b6341842c92ab))) (q (q (w 0x1b624abc6ab0dd5 0x1a6c49a49598d6a 0x6fc4788210926b 0x1c2449d495b836e) (w 0x257e2ce88de92bb 0x3f24b0c69d0dd5 0x6dc10849638e6a 0x1fdc071880092cb)) (q (w 0x25a60c8816492cf 0x1b7a4b5c3b70dbd 0x213a4b6c4890b96 0x159a4b7c8a901c6) (w 0x1c9439d49718cba 0x1cee34988508e4b 0x25ce43180e31199 0x1bb239dc6950e75))))) (q (q (q (q (w 0x38c46449758d3a 0x1e343bb497790be 0x25e610183850eaa 0xa5a4bdc1d90545) (w 0x25524bec0d70502 0xa4a1e2c3c50792 0xbcc15043c9836e 0x80c394875692ab)) (q (w 0x25fe33584568eaf 0x111a4c0c4150875 0x76415249839242 0x261e205842a930b) (w 0x1424c4c2850541 0x1a5436d498b83b2 0x644086498d85ce 0x26463d38736931f))) (q (q (w 0x259c06d80dd10a1 0x264e13e829692cf 0x1e2a4cac4d90a65 0x1cf239bc7370f4e) (w 0x884108473d8e52 0x13342f4844e8f17 0x1fb42d387e4932f 0x266e17382969333)) (q (w 0x8424cec1d30549 0x265422a499f8602 0x26862aa8566932b 0x208a4d1c19d10dd) (w 0x261a4d2c19d0322 0x141422c49878d06 0x26a635886ec934f 0x121a4d5c6790545)))) (q (q (q (w 0x1d5410149ad8d6e 0x26be2fe86f08eab 0x1b5a4d8c3d70c4d 0x249649289b38cda) (w 0x15544dac5fd0afd 0x26e613781fe936f 0x6a4ddc9210895 0x1a544cd481b9036)) (q (w 0x1224365499b84fa 0x364066801a937b 0x1afe35f867a937f 0xdca4e0c17f0fa1) (w 0x1ad437e49c38656 0x271e3d3871c938b 0x17e24e4c00d0ea6 0x272e2b785750456))) (q (q (w 0x273616f82e50421 0x271c3b949cf852e 0xa624e3c385001a 0x1e9c3b9496592ca) (w 0x274e32e856493a3 0x275635284e3088d 0x275e08f84b9090d 0x8424ecc2c5062d)) (q (w 0x1c9a4edc2e105d2 0xa0405a47278e52 0x109c33185628e53 0xbfc113821093bb) (w 0x9f414e8299052e 0x2786069899a93bf 0x266a4f1c2830421 0x1a9422349e581ca)))))) (q (q (q (q (q (w 0x1aac36349e78816 0x27ae063842893d3 0x21a24f6c68f0936 0x14d24f7c8710662) (w 0x17b41cb49f187d6 0xc943258645079a 0x192c112864293e7 0x27de35e821093eb)) (q (w 0x14ca4fcc5d50d91 0xcc421349fb87e2 0x27fe05f87f693fb 0x32500c3e30a69) (w 0x1b2a38ec71f0e3a 0x4740b3471f8d12 0x1afe20d86be9407 0x2816427833110ad))) (q (q (w 0xa82503c3a30d8d 0xa52504c1e113c6 0x75c1084a0b84fa 0x283e17986ea941b) (w 0x282a4e4c9c90405 0xfb429a4a11838a 0x1af4143867a9427 0x285e1f58372942b)) (q (w 0x158a3a9c7530405 0x1dcc1c24a198cba 0xb8c16e82108ee7 0x287643b87f91437) (w 0x172433982bb12c9 0x287e32f86ca92cb 0x16a41b94a21884e 0x47c2434a238662)))) (q (q (q (w 0xa5a288c6bb0a22 0xa40ff4a25844e 0x27fe06189fe944f 0x1eea514c49b0fed) (w 0x15c2515c3eb07e2 0xcac2154a2d8be2 0x6340c187f8945f 0x28ce33086ec9463)) (q (w 0x3251ac497084d 0x14c238bc7190e2e 0x138c4f347198936 0x27de2e489f693cf) (w 0x273a51bc6b50dfd 0xd142ba49cf84fa 0x1a1c2e686c69473 0x28f618487049477))) (q (q (w 0x19ea51fc06f0135 0x2d2520c419050a 0xa1406a8a438236 0x1c420140d58832) (w 0x29160cd8095013a 0x31c347849b1255 0x46c090830c948f 0x2926034809c8243)) (q (w 0x14c2525c4cb0875 0x27bc2134a4d82ea 0x294620a8454949f 0x294e2ea82d50d91) (w 0x1e2252ac0530215 0x1fe249cc3851272 0x89c1774a5785ae 0x29261388a4894b3))))) (q (q (q (q (w 0xbb6176820705e1 0x1bb2178c41d0cf5 0x24aa52dc4f505f2 0x297634580c7094e) (w 0x297e32583ad0c89 0x1122046c24b0119 0x15fa530c35309ea 0x272531c44d0cc6)) (q (w 0x17f43744a6580fe 0x29a6253842894cf 0x29ae10282070619 0x18ca536c61f0421) (w 0x13ec2294a6f8bfa 0x107422b4a718836 0xcc44a5842a94e7 0xfbc3d94a758d1a))) (q (q (w 0x29e6346842a94ef 0x205a53dc87113de 0x15542c0494f929e 0x1d963d5876494fb) (w 0x29fe35584a70d95 0xa8a4a7c0f5129d 0x6bc1494a81809e 0x2a161eb86249507)) (q (w 0x2a1e303860912f1 0x1642544c6630b05 0x11c0894a8b8ab2 0x2a3e2fe8580951b) (w 0x15fa548c5fb0b09 0x28142154a938cba 0xfd4280854e952b 0x2a662e686c8952f)))) (q (q (q (w 0x2a6e2fd834d0b2d 0xa8a54ec5cd0ad1 0xa40874a9f839a 0x29743fc4aa18226) (w 0x219c07089bf10d6 0xa5c15a8a58937f 0x19cc14b4a598532 0x122405b86db1547)) (q (w 0xa7a552c4270856 0xd4c2c14aa783c2 0x17ec2bf4aa98aaa 0x2ab633f892c9557) (w 0xb0a557c34d0b05 0x1a7448d4ab1823a 0x111a55ac4f51567 0x10a255bc3531512))) (q (q (w 0x2ae6253840b0cfe 0x44a55dc5e30db1 0x17f44614abd88c2 0x1a744d74abf9192) (w 0x23641a988b6935f 0x2b0e13e82a29583 0x1e2a562c3530899 0x1242c9478b848a)) (q (w 0x2b263418a68958f 0x10f2565c6a11239 0x17f44a84acd81c6 0x19a433b8294959f) (w 0x19a433b829895a3 0x1a6c20a8acc8cd3 0x1c9e393800c95a7 0x15da56ac50308b1))))))) (q (q (q (q (q (q (w 0xfbc31a4ad7844a 0x2b6e0f182a295b3 0xc3256ec6a514b5 0xc1c4cf4adf856a) (w 0x1a640e48298933f 0x248e35a892295c3 0x9f414e82490545 0x2b9635c821115c7)) (q (w 0xa8a537c3ef14dd 0x2b8c56f4ae7808e 0x289414c4adf853a 0x2ba62818454944b) (w 0x734575c2f30549 0x2bbe2fe863095db 0x19ea541c2c51505 0xd4c4394af18576))) (q (q (w 0x2bd6169892c95e7 0xc14152824b02d5 0x2bde4cf829c8497 0x296a57cc5550b05) (w 0x2b7a52dc6a50d56 0x9f414b8ae313be 0x2aa63538aa893bf 0x273257dc35306e9)) (q (w 0x252491c27d1246 0x10ea57ec0470096 0x31c5344aff897a 0x15642c74a698d1e) (w 0x2c0e016843c9603 0x1c0c380861913ed 0x23fc1698808960b 0x22e416987fe960f)))) (q (q (q (w 0xe144e887669613 0x9f44a649d18676 0x84418187009617 0xcc447a4b0d93ee) (w 0xf7c2bc4b0f9172 0x12e025808c8af3 0x188a046c5c50c4d 0xc941b446238b8a)) (q (w 0xdb6192836c86d3 0xdaa2adc3290ab5 0xc9c20f436b864a 0xd1e1918346883f) (w 0xd2a1a4c3230691 0xc941b7434b8646 0x18962e2862486df 0x17e22fbc5c30bed))) (q (q (w 0x17144d845f98b86 0x26c622f8ad28c4f 0x1782542c5c51509 0x16ec2ef45e18b76) (w 0x17762dd85dc8bbf 0x9ea0e8c1a903a1 0xc6c19e427b8356 0xcee18d833a867b)) (q (w 0xd721afc31d06bd 0x69c0da435d863a 0x18362de860c836b 0x182a307c5bd0c1d) (w 0x16fc2ab460b8b7a 0x24f634a893c8aaf 0x28e2516c6911459 0x1a6c5664a398d2e))))) (q (q (q (q (w 0x2aa62cf8aa8959b 0x24a2569c6a71229 0x1a9c48b4b118d46 0x2c4e07a8a60922f) (w 0x25924f9c20913e5 0xe4c04c49658cce 0xf1627883c48133 0x273a58ac4a11499)) (q (w 0x16f454349cf8d2a 0x29be2d18a6e950f 0x1da492c6b51249 0x1a545524077802e) (w 0x2b163538ac4954b 0x324dfc00f137d 0x1c6c00647238e46 0x36390800c8e37))) (q (q (w 0x80a390c74f0405 0x1d6413d42038ea2 0x9ee3ad827a8e9f 0xe123a8c76f0709) (w 0x1dd41c247598ee2 0x1dbe3bb83848eb7 0x155a1c2c7790709 0x1e4c2ab47718f1e)) (q (w 0x155e3c885568eeb 0x1d42390c7a90e41 0x1eac3c147518f52 0x1c6e3d5871a8eef) (w 0x1d3a101c7ab0405 0x1eac3ac474f8f56 0x1d0e3d387428eb3 0x1d9a3a4c7a70e91)))) (q (q (q (w 0x1e9c3b547678f4e 0x1dc63d387708ed7 0x323bcc7a10f3d 0x1e843ad400d8f42) (w 0x1cb63c6872c8eb7 0x1c8a3bfc78d0efd 0x1e343b747238f1a 0x1d163b087448edf)) (q (w 0x1d3239fc7610e7d 0x1d84399474d8ec2 0x1cbe3b0872e8e67 0x6a3b0c89b0035) (w 0xc9c00d438d871a 0xc8e191801a864f 0x6a3c1c8370035 0xc6400d478d9132))) (q (q (w 0xc96192801a8633 0x6a194c3290035 0xe4c00d43898712 0x1e3e448801a8727) (w 0x6a3c8c8810035 0x219c00d4793910a 0x1e86451801a8f3f 0x6a3d3c8a70035)) (q (w 0x222400d47a9913e 0x20de44a801a8f57 0x6a3edc7db0035 0x213400d4867911a) (w 0x1ee63dc801a909b 0xe5a00dc7fd0035 0x4c1cb40198032 0x5e00b83968027)))))) (q (q (q (q (q (w 0x155a1cbc1ad0ee9 0x6b43b84557835a 0x1dd650482a48ee3 0xf1204cc38b0131) (w 0x3c03b43c58d4a 0x1ff62e5857680ef 0x1a1c54c48818d9e 0x22260ed8592910b)) (q (w 0x193435c826f05d5 0x1a442f1844f0dae 0x179c177488d8b6a 0xa4c14c857104fe) (w 0x16d40df86990cd2 0x13f428380169123 0x226611786da912b 0x914139489b8bee))) (q (q (w 0x2894177829684e7 0xa6244fc6730d7a 0xa82451c1bf0502 0xcac21e48a7933e) (w 0x2a66063842a9413 0x2c5e13285cd15b1 0x16ec10b83a312f1 0x216258cc5650ace)) (q (w 0x1c7258dc84f06a6 0x112c224841306aa 0x217c2fe8858963b 0x23dc19888ba963f) (w 0x2c8e0de82989643 0x2072592c69504fa 0x22ba593c8250b56 0x227a594c5a70b5a)))) (q (q (q (w 0x169c47e489f8cce 0xb4c3fb4b2b8b3a 0x7641934b2d859a 0x226c36b4b2f9356) (w 0x19fc34088f49137 0x141c1fa85469663 0x1a0434288569667 0x10dc1d8889a966b)) (q (w 0x213c2d58856966f 0x23d42d588b89673 0xa7c180878a9677 0x16cc49381fd03f6) (w 0x249a59ec1db0c22 0x2b6259fc6110b66 0x76c2c84ad98b5a 0x15645a1c6111683))) (q (q (w 0xcac21f4b458b6a 0x2bf657e82a2968f 0x1b1a5a4c0330529 0x2d2e34385650cba) (w 0x2d36207840d138d 0x159a5a7c0bf0859 0x2dc3318293035e 0x2d46346842d084e)) (q (w 0x1c025a9c4d908b5 0x13744d44b558d6a 0x2d66338845696af 0x25b629a896d0c69) (w 0x2ac25adc4df0a61 0x106c4eb4b5d84fe 0x2d24ebc6b70a1e 0x2d861408b5f883a))))) (q (q (q (q (w 0x17825b1c0d30236 0x19922f0c76f0f2e 0x2dc2154b658abe 0x2da6245842696cf) (w 0x122c5b5c4dd0a61 0x2d6e2458b5a96db 0x1b6a5b7c3b50bed 0x123c5b54b718d72)) (q (w 0x2dce1da86da96d7 0x4c00b80190f3d 0x2dde036809e96eb 0x243400980170f4d) (w 0x2dee2e5862e96f3 0x20f217dc2fb0dd9 0x2df60d381ad0aca 0x158a5bfc5fd0c5d))) (q (q (w 0x223c4508b818b9a 0x22125c1c31b0642 0x1d7416d4b858d56 0x1d762e086c685b7) (w 0xb2c5c3c6af0d95 0x8e411d86ea9713 0xc7c18d84268473 0x1d443ca85de9717)) (q (w 0x16ec10b839f171b 0x2e362dd8b8c971f 0x1d443bd4b91842e 0x1c1c4e2477b87e6) (w 0x2e561848b549727 0x15925cbc6111389 0x1c1c5aa4b998b7e 0x1d762dd875c9737)))) (q (q (q (w 0x1b3a5cec5550cc9 0xcdc4ee4b9f842a 0xb1c5c34ba18bb2 0xe6c50c86c6970f) (w 0x145c43e4ba38bb2 0x10c2c14ba5902e 0x8ec11b8a7c974f 0xf041e3857e9753)) (q (w 0x2e9e0208ba69757 0x158a5d6c6110c95 0xe942b44baf8aaa 0xe945c84bb18742) (w 0x17042de86e89723 0xbd435989749767 0x2ede3838878976b 0x158a5dcc87b10fa))) (q (q (w 0x1a6c4654bbb874a 0x2efe383880e977b 0x2f0634f8555174d 0x2e6257cc69f15f1) (w 0xdc1914b998b76 0x6400b878e9787 0x85c5cf4bc58026 0x1c143088714973f)) (q (w 0x1a7c53e4bc78e02 0x2ef634a8bbc94fb 0x1bb25e4c0eb0f41 0x136422c4bcb85e6) (w 0x2dd643b8b74979b 0x11525e7c1af0ad1 0xe7c4ee4bd18cf2 0xd345e64bd38736)))))))) (q (q (q (q (q (q (q (w 0x2f5e35986ea97ab 0x25625ecc6171389 0x2f6e34a82e50bd6 0x24ea5eec5fb141d) (w 0x177249dc6950e0e 0x27225efc76f0f2e 0x7842c849c985a2 0x1c1c5ed4be18c2a)) (q (w 0x4c00b87aa97c7 0x1c025f2c8d70032 0x1ad43838bdb133e 0x2f9e206842697b7) (w 0x1bbe37886550ddd 0x1162378c6b90dbd 0xebc1a44be9869a 0x35c5f5c43b087a))) (q (q (w 0x17ac36c4bed8022 0x14c25f7c211139a 0xcac1ba4b919722 0x12842984bf1887a) (w 0x2fd6009834897e7 0x1dba557caaf08b5 0x1dca5fbc4e709ba 0x2da25fcc4e709ba)) (q (w 0x645bc4b69881a 0x12242984b79921a 0x2ff61e6840297f7 0x24325ffc3ed0a65) (w 0x30062e285c90dfa 0x1bfa601c34d08b5 0xd9c22b4c058d52 0x2d441628a20980f)))) (q (q (q (w 0x12642e689dc96a3 0x3ac00d4c098d1a 0x35c1924c0b81d2 0x303e35686c6981b) (w 0x156a605c0d71815 0x2d2414b455b8b8e 0x304612886229693 0x209a609cb55138a)) (q (w 0x10741934c158bfa 0x17a42638440982f 0x306e35486ca9833 0x26e135807f0135) (w 0x307630c830b0dfd 0xa5a553c305154d 0x25260fc0e91436 0xf443124c2180f6))) (q (q (w 0xdcc1e085329847 0x2fc5644c2587ca 0xcbc2ec8562984f 0x2e2c4414c298d0e) (w 0x30b61d883489857 0x15fa5d5cbab0a65 0x2eac617c3bf0776 0x1ec036879e9757)) (q (w 0x1832618c09d013e 0xdcc43f4c338f36 0x2d4261ac31d0636 0x13a42994b518d0e) (w 0x30e60e9829e986f 0x6d261dc50d08a5 0x16cc5a14c3d8436 0x1c142fd85809687))))) (q (q (q (q (w 0x1a7c36586a90cba 0x310616686c8987f 0x134626b838b09a1 0x160226bc73901f9) (w 0x1c62621c1cd0b42 0x197c5694c458312 0x31260e682a4988f 0x18c2567c6a3159d)) (q (w 0xbcc14e4c4b8b9a 0x313e38686d6989b 0x12f409e4c518bc6 0x31562f186d698a7) (w 0x229a62bc33116a1 0x296414e4c59944a 0x286a62dc69904fa 0xcc41ba4c5d95c6))) (q (q (w 0x1404024836c98bf 0x254a630c45508ae 0x11c563495388c2 0x318e2f28572958f) (w 0x319615180470221 0xa82633c5cb0ac5 0xfac2994c698cf2 0x31b64d5845698d7)) (q (w 0xdb2637c3f10a69 0x31ce22a8c7187aa 0x31d602e81970225 0x31de17c84eb135d) (w 0x15d263cc35306e5 0x1d8c19d4c7b8cd2 0x15e43824c7d8e2e 0x1a0c05b892a8af3)))) (q (q (q (w 0x2bbe2d08aee98ff 0x31aa044c08902d5 0x19cc2bc4c8189d6 0x320e272852e8af3) (w 0x2b4a642c69b052d 0xbcc15281cd1512 0xd4c2d286a11566 0x179c0e285709513)) (q (w 0x9f434a8296990f 0x322e27285329913 0x1a344fe4c8d82fe 0x323e2d58c5693fb) (w 0x324606c80630215 0x1b82649c6a51235 0x105422b46e184a2 0x2476353891c992b))) (q (q (w 0xa7c64bc1cd1551 0x326e1f186489933 0xcc45a74c9d8b96 0x327e0bc8530969f) (w 0x10a2650c1830e31 0x86c5c64ca38186 0x3cc07b8726994b 0x329e3b98385163a)) (q (w 0xd3c1e2c3c50795 0x1a8c53343cb8c06 0x2e063438b8094cf 0x1c0c38086e113ed) (w 0xcc42b34ca9933e 0x32b622e89809957 0x2842657c4bd089d 0x3945704a1185c6)))))) (q (q (q (q (q (w 0x32ce198842c9963 0x32d62aa859b0ac9 0x10a24b0c6ab12c1 0x2e0a65bc46d08e2) (w 0x10aa5c1c88f0b4e 0xc6c18f86830186 0x10dc01a843a9973 0x12643448b8a9977)) (q (w 0xa5c1408bc2997b 0x31125e1c43f0526 0x129c5c54cbf89c6 0x18643814cc18d12) (w 0x1c0c129816a9987 0x27ee0be89fa998b 0x1fea663c4e51499 0x118c49a4cc99982))) (q (q (w 0xc742d68a16926b 0x2a643fd4ccb8636 0x333e0df8292999b 0x2752668c6110df9) (w 0x2bd2669c31f063a 0x2be44494af58cfe 0x335e215888299ab 0x336634984cb0dbd)) (q (w 0x115a66dc69315fd 0x42a66ec45507aa 0x33860cb8cdf80d2 0x338e21d83af0879) (w 0x1c02672c17f0a61 0x285a160c2c1057a 0x116250bc31b063a 0x30443804ce786c6)))) (q (q (q (w 0x3745254c118dfa 0x105422f8a4b8d26 0x33ae65e88a099d3 0x258262ac69118a9) (w 0x33c5b04ced8bfa 0x33be122864896c3 0xdd2678c5590ae9 0x2aea679c31b063a)) (q (w 0xc7c5b34abb8d22 0x1aec2434cf58636 0xf443814cf789fa 0xb444fc4cf9879e) (w 0x130c0ca854893f3 0x9941f786328987 0x33f620d845499f7 0xc6267fc61b0c89))) (q (q (w 0x109a680c06100ce 0x32f44454d038932 0x38c22f89809a0b 0x335e0718cd69303) (w 0x332c44e85e319d5 0x1fec0cd87b699d7 0xc741b9871907da 0x1e2a683c16f0636)) (q (w 0x7f415182a50506 0x169444981db03f6 0x19d42b74d09912e 0x10ac05b81109a17) (w 0x15bc34888a09a1b 0x33c4514d0f997a 0x212c68088a38d32 0xa141514d118552))))) (q (q (q (q (w 0x224c0ed8d011a27 0xaa44254d158b4a 0x10ac44180e31a2f 0xc7c08880b710ca) (w 0x2dc66b4d198636 0x346266bc31b063e 0x7ea688c8651a22 0x1b546854d1983b6)) (q (w 0x38c14b8acd027a 0x2284441884b04fa 0x19f433f86830d0a 0x14c6864d0b9a22) (w 0x1a0c18d831f19e6 0x10640338b2e9a1b 0x1eda688c43d0222 0x222c0d08c3507de))) (q (q (w 0x34468081131996 0x21fc68688831a22 0x16d444e4d0d8b32 0x3322685cd0b1a1a) (w 0x228465e888b033a 0x33245b3810e9993 0x1a5c441831b063e 0x2d9e685867d0d22)) (q (w 0x332644b899f0ee9 0x2272685c22b1a1d 0x15cc2f38d0d9996 0x22942ac8cc91a16) (w 0x220c34f88930d3a 0x1184445887f08be 0x342e5b386a1110e 0x21fc68585af1a19)))) (q (q (q (w 0x221c44984611116 0x342e5b386a10d3e 0xdfc27c873701f9 0xe0e1c1800b0012) (w 0x6ec151866d0ae9 0x16c42ac8cc903b6 0x220c675887e8e6f 0x2d9c669888708be)) (q (w 0x42a664c737114a 0x20642158199016e 0x33cc559805309ea 0x334e341831b063e) (w 0x1eda675cd151a11 0xfbc0858819032e 0x111c61a80b709ea 0x227467980530856))) (q (q (w 0x33ac66988a10bc6 0x221c441887f0d06 0x3324445846108c6 0x225c18e877505e6) (w 0x342c5b3831b063e 0x15d41158737114a 0x34123dbc5590ade 0x1a5c4418b6708c2)) (q (w 0x20663db86911142 0x2dc6758a5519e5 0x29743fd819d0856 0x221c4f3888b10fe) (w 0x2284441884b1032 0x19f434886970d32 0xc6c18f831d0f6e 0x1cde2d88737114a))))))) (q (q (q (q (q (q (w 0x1694190831d1369 0x16c396874a8f6f 0x1404881d10e5b 0x6fc68b40918012) (w 0x16d440cc1fb10ca 0x33cc0298583039a 0x22742d28321063a 0x333c42547b78f6e)) (q (w 0x55418b82a9058a 0x1134223838302b2 0xc742928461110e 0x1b5a0aac0ff063e) (w 0x1a4435a85e30e0e 0x285c450889d02b3 0x5544324383997a 0x8fc04883831116))) (q (q (w 0x15fc61a8489016e 0x33cc615842b0b06 0x108434187b7114a 0xc8418d831f063a) (w 0x1832048c5a501fe 0x1de42c1857f047e 0x139407e87391996 0xdfc18e844d088e)) (q (w 0xc840058009063e 0x221c4ea85a501fe 0x220c231845f1116 0x21fc18f831d0122) (w 0x224c6858b670017 0x7342c140918e6e 0x7340ed8cd482ab 0x223c2d5887e86ff)))) (q (q (q (w 0xaa443243838122 0x1ede0ce8ccc8e6f 0x26d625e8693086d 0x285e25e87090881) (w 0xa6252ac1db0545 0x1fea52ec0e30d36 0x1a544508cc118ba 0x297414982991106)) (q (w 0x225c66b8567035e 0x223c34083210636 0x1cdc425827d0122 0x2bdc4ef40918706) (w 0x225c071869b144a 0xd4088438384fa 0xe2c28f4737805a 0x21941c18d1696cf))) (q (q (w 0xdfe18e837e8707 0x842615c59919d5 0xa8c152828304a2 0x317644b81db0376) (w 0x2dc2938d070215 0x14c2158427186a 0x1a0c18d831f19e6 0x21fc61583831106)) (q (w 0xa1468081fa9857 0x76c2c882a318ba 0x1a6414c4c5d8ab2 0x2c0874cbd84fa) (w 0x33c14c400b8d3e 0x33d2660c699037e 0x33261c188830d06 0x212c66487b70015))))) (q (q (q (q (w 0xc7c18c82851982 0xe0c44186830636 0x30ac4458c5d1126 0x7ec2d281548017) (w 0xc74016803710fe 0x224c34f80910642 0x18440c403798ba 0x2e01b800b03b2)) (q (w 0x18040e883ef0e59 0x33cc2bf8583186a 0x227443f88930d3e 0x1418e85b50b62) (w 0x166407f83210012 0xdfc15140058016 0x9f4447887f0b56 0x6740854009800a))) (q (q (w 0x212c54c87fb0017 0x1a0c18d831f0012 0xd2c01a802d1106 0x160488383000a) (w 0x160028c2b1115 0x2f62004c5030df9 0x7342c340378a0e 0x55618482a68123)) (q (w 0xa921a5c1bf1979 0xab4432437f83b6 0x1e4a1c1c0050fb2 0x231c00b80130032) (w 0xc0e1818b5c8e5b 0x1ede06780df0f25 0x116422a8367182d 0x33406c87928ff7)))) (q (q (q (w 0x6fc13f82949033 0x1854134864490ff 0x1132441c44f13b6 0x11b41c2488f8816) (w 0xb9c3fc4893874a 0x160c11f81d0913b 0x15644444a998afe 0x63c0bf87b096bb)) (q (w 0x27060c689c097b3 0x1bc610889db0de1 0x305e05e80c90e4d 0x1f6a615c4991441) (w 0x1fac00980170032 0x106406b8728986b 0x32f615e812c98bb 0x23f62d285ad11f9))) (q (q (w 0x842664c99f146d 0x1b5c1178ccb856a 0xa40fa4ccd8db6 0x106c61d40298066) (w 0x32f665e81649877 0x334e1f6817d0a65 0x1a84225c0f50895 0x11940874cd58816)) (q (w 0x33ae230845899af 0x188a5aec5b116b9 0x26ea67ac25307be 0x26ee27a869d05f2) (w 0x20fa680c0df15c1 0xdb2547c843151e 0x16d45474d058a02 0x16640d681a90b62)))))) (q (q (q (q (q (w 0xcc441c41a98d3a 0x69c0d4883d0ace 0x2a3e33f8599035a 0x2c8e34d80eb1645) (w 0x35c5718965052d 0x1e0a4b2c69b04fa 0x2c8c4b28d0792f6 0x210c2d9855b0cf6)) (q (w 0x20f45be84090b9a 0x20ec34d81a90cca 0x6ac34e86ab151e 0x19fc2cc827d035a) (w 0x7a44cf829e8353 0x9f44208299144a 0x1f4c15688348357 0x211c0d580e303d3))) (q (q (w 0x6a641d869b0352 0x33aa421c18917e5 0x7643c148478a06 0x33044b2c2a301be) (w 0x20f2547c27d0696 0x6b40d38a8f1956 0x6a441c867f0b32 0x69c15687d2834f)) (q (w 0x33c4b241a7906a 0x211434a827d0356 0x37c59241a9834e 0x1a5442089de8357) (w 0x1f4c0d388450352 0x341a0d4c835055a 0x1f4c0d581a9019e 0x69c4228835055a)))) (q (q (q (w 0x88c66541a784fa 0x6f4033829303fe 0x315c41c41a99082 0x286c42287f5094e) (w 0xa64149883b0d2a 0x1674571884114ba 0x9f415181db107e 0x2d20d6ca8f107a)) (q (w 0x84415e89df0cd6 0x1e0c0d681b715ee 0x2b8c0d388410352 0x9f415181d9053a) (w 0x33c06f8782834f 0x9f415181d9034e 0x6a612281f6834f 0x7a20d6c0f51375))) (q (q (w 0x2fc55c41a7834e 0x1e0e0f08a8a83d3 0x43a3e9c6831255 0x19e414c45398a72) (w 0x20e60df8aff0feb 0x28da41dc1c51459 0xe8c1b9483d8c22 0x21061d88346907f)) (q (w 0x2116382867108b5 0x299a495c34d16a5 0x138c374496589b2 0x177436449bb8d56) (w 0x2a3e030810a9517 0x20d40d382a91065 0x20ce141829e834f 0x17da41ac34d16b9))))) (q (q (q (q (w 0x29921dbc3b70462 0xf3c2a84aff84ce 0x2d4e3588664964b 0x2ac2256c39d0959) (w 0x167457c4ab18506 0x17a41fd864c95f3 0x2fce029837896fb 0x155a002c0050fb1)) (q (w 0xc843b845578642 0xc8619083968ee3 0x20f21cbccb90009 0x38c3db47d98e0e) (w 0x20f634d89808f6f 0x29f24c0c70b1665 0x16745e04a7d8b3a 0x284634c8a109667))) (q (q (w 0x21fa449c5bb1125 0x12d404c487f8d32 0x26de2cd89b68133 0x227a58bc5a9162d) (w 0x1a6c5f6489f8d6a 0x18b63168b8e9783 0x288249bcbb9126d 0x16ec2f04a218d12)) (q (w 0x277634689dc8bc3 0x2f4a5c7c6891741 0x1a6c60f4ba18d1a 0x287e3298a1e97a7) (w 0x2f0a598cb311705 0x1a9c5314b838d36 0x2e062d38b8094c7 0x2fba447c6a1111d)))) (q (q (q (w 0x1a1c5d14bc38d2a 0x2fb60c98c309747 0x220a1e5c4f10795 0x19fc61f48838b66) (w 0x14741c7852097df 0x148635189b68a3b 0x26ea4dbc4191781 0x128c5c749bb8d4a)) (q (w 0x2e861ce8ba0971f 0xf2a5d1c39d1745 0x2cbc22b43cb87ce 0x125c1c243e794e6) (w 0x2a8c4c64bc18916 0x1a4c26580e905ce 0xede1db814e9547 0x69c63e4c1f889e))) (q (q (w 0x30fe38489c49863 0x19ea62bc4c50ff1 0x3cc2264c7d8ab6 0x32e635383530826) (w 0x15fa660c4670a95 0x34262aa8d0786a6 0x111c1b98409168d 0x2f164788bc4968f)) (q (w 0x113a685c6b50cf5 0x1612686c5eb05ca 0x17f42268d0f8082 0x1dbc393855706aa) (w 0x198c32b83cb070a 0x19442144657834e 0xf40e846518cc6 0x3456585882e9a23))))))))) (q (q (q (q (q (q (q (q (w 0x7ea68bc8611226 0x3c268dc06103b2 0x271a68ec015001e 0x247422380f306b2) (w 0x1e2427c491d834e 0x229448589c78eb2 0x30360758c0c9a3f 0x4b2690c41b08b5)) (q (w 0x4b60b5816d0322 0x5b62518a07084d 0x109c36580271391 0x32a4e4c1a70852) (w 0x281e0d387170e62 0x2c8a691c0cf021d 0x12845564d2584fa 0xfb40c385349a4f))) (q (q (w 0x139446e4d298942 0x138c4184d2b89d6 0x31aa695cd2b1042 0x16ac45b4d2d89ca) (w 0x1c12594cb2911e6 0x274c4424d2f8c3e 0x1ec40c387f293a7 0x5d40be87ae9a63)) (q (w 0x17145364d319a62 0xfc41f688b694db 0x34d63368a549a67 0x159c2b1821b0bbd) (w 0x1ee269bc6630ca6 0x1f1c00b80130032 0x2c96592854a9a73 0x116a69dc4990a5d)))) (q (q (q (w 0x85c2f04d3d8a06 0x1b2a10bc62f0c66 0x8b466545e185a2 0x25a40a4814b049e) (w 0x12422c414982ce 0xe8c2e88978845b 0x25a60d385670aca 0x332e35884ed0dd1)) (q (w 0x25e269fc76d06b9 0x35060d384ed09e2 0x14c26a1c7091729 0x2a1a6a2c533073a) (w 0x69c58c4a87834e 0x1c5e0d387169633 0x1c6a006c1a70019 0x69c5a6471b834e))) (q (q (w 0x1c9e0d38726969b 0x1c8a38ec1a70e39 0x69c3aa4723834e 0x1d5e0d387568eab) (w 0x1c823a9c1a70ea5 0x69c1014721834e 0x2c760d38b1c8407 0x329a4bcc1a712f1)) (q (w 0x69c60b4ca7834e 0x196e32d8a32834f 0x28ce03081d903f9 0x305e3f380690f89) (w 0x25e228fc4770a3d 0x22aa12fc77b04be 0x249c1514d4787d6 0x76c2d885909a93))))) (q (q (q (q (w 0xfb43e54d4b8ab2 0x23432347cb9172 0x353e0e982a29a9b 0x1ae415181d30421) (w 0x1a40894d518ce6 0x1d4c3a481d09aa7 0x355e1f586329aab 0x64009801710cd)) (q (w 0x1c9c1c24d5991ca 0x133425c8c349ab7 0xf941a783729abb 0x358620e84549abf) (w 0x24024d9c6731365 0x53a6b1c69d0d3e 0x4326b2c231045e 0x1e042544d67845a))) (q (q (w 0xdb422c44a98ea2 0x71c2b94d698ff6 0x1ba41de862e838f 0x18242c24d6b8c06) (w 0x69c3b88355039e 0x73e4bc83850ee6 0x1a74278834f088d 0xd540d383208ee3)) (q (w 0x1c6c4b1432186a6 0x81410582ea92c7 0x7741b385929adb 0x35c60518a069adf) (w 0x14d421483e51699 0x1dca6b9c32d0666 0x2d5a6bac4e109b6 0x74c4f14d778d4a)))) (q (q (q (w 0x71a4f1c2a5114e 0xa8c453858b0be6 0x267c38241c78686 0x35e61968d5a8be7) (w 0x112a6bdc49919c9 0x165a225c6a509ea 0x136448d4d7d83b6 0x3606024836a9aff)) (q (w 0x2d026c1c57311e1 0x16425a0c5c70b8a 0x36c3f54d858b5e 0x1dcc3b5835c9b0f) (w 0x36c55c880c9b13 0x362e07188c7016e 0x24a26c6c66b08b5 0x17f462549298d56))) (q (q (w 0x363e24d85349897 0x10b20c5c18b0a69 0x16126c8c5730656 0x17544bc4be997d2) (w 0x172420a867a9b27 0x365634d827d0b8e 0x23ea69fc7271a7d 0x3640854d979682)) (q (w 0x26264c487609b33 0x366e06780df0ec1 0x231a6cec33111e1 0x1024205867b0d36) (w 0x360a6cfc5c70b92 0x360e2e1832b0662 0x139438283091055 0x36862e285c909b2)))))) (q (q (q (q (q (w 0x43406c80cd0649 0xaa442e4da38336 0xdca6d3c27d1b4b 0xd345114da98b5a) (w 0x23c44ad85709b57 0x171c2e1820f041a 0x361e6c3880c9b5b 0x12f434984151975)) (q (w 0x36c64d584549b5f 0x29526d9c2ad0fd5 0x35f26d3c8771b4e 0x1c126dac5c70b8a) (w 0x36de2e285c90a06 0x21726dcc2a910ed 0xa7a6ddcdb91586 0x1a646d64dbd84fa))) (q (q (w 0x8742b24dad91e2 0x172400442198432 0x166c62540098b8a 0xa6406d82ee8b37) (w 0x312e1078209052a 0x1b1a6c3c1891b0d 0x312a6dfc6ad0922 0x21743f5827d0d32)) (q (w 0x312e43b82a9055a 0x115a6e0c04f08ad 0x36ec1c88dc106da 0x36ca6e1c4151b4e) (w 0x370e43b8dc308be 0x170c0f681e50ae1 0x1a5c6e2cdbb0b8e 0x36ec0e68aa911e2)))) (q (q (q (w 0x370c46b8da711f6 0x1d5c3d24dc3916a 0x3726027836c9b8f 0x372e0f681e50ae5) (w 0x7946e286911895 0x21da625cdbb11e2 0xc346344dc5855a 0x37143f5893108ae)) (q (w 0x8346dd81eb041e 0x37246258aa911ae 0x369c47d8391116a 0x7ae3718dbb039a) (w 0x37162ce8dad1b49 0x118446b83531169 0x312c57c8db31b9b 0x36ec0e68da711f6))) (q (q (w 0x235a0f5c87703d6 0x22d46e48ad51552 0x7ac48681cd0722 0x7b4154885d1b5a) (w 0x369c47d88771b76 0x7ac6e68af883d7 0xaa40f6885d1b5a 0x23ec6dd81cd10ee)) (q (w 0x21dc4728db31b4e 0x312e300897883d7 0x370c4638d831169 0x30ac6dd81ed03ca) (w 0xa6416286951212 0x76413e8d9b0526 0xab40f2885d0fd6 0x231c34181eb0552))))) (q (q (q (q (w 0x7ae6dd88771b86 0x1b220f6c18d1b0d 0x123454347eb8d56 0x361e271852e9b07) (w 0x1ab44bc4da787d6 0x17442e789789b5b 0x14de29b86d68b9f 0x17460cc8aa10ff5)) (q (w 0xdb26ddc4090851 0xcc4215404d809a 0x373624c8c8e9b87 0x158a544c4e31511) (w 0x1ba26e7c567187a 0x21da6e8c4e70c0e 0x942b34db39b66 0xcbc5dd85349ba7))) (q (q (w 0xbd45eb4dd587d2 0x25e416584a897af 0x1ab423686c69baf 0x2b2c08087d29bb3) (w 0x3cc07b87269bb7 0x3de3578dac81e7 0x36b635782c90d91 0x36d647d834d1b69)) (q (w 0x2e02004c7090011 0x146a5c0c5550662 0x172437f8c010612 0x24341ca83910b8a) (w 0x172438486fc8723 0xcbc1b943958b8a 0x138c6d0890c9803 0x377624b85349b43)))) (q (q (q (w 0x18d26efc25b12f1 0xe743174de1873a 0x1d526f1c5d30d8e 0x2c423aac2f705ea) (w 0x23c2549c5fd1526 0x76457c8d9b0696 0x223a6f2cdb3039a 0x102c0b6488f9666)) (q (w 0x362e6c58db282db 0x44c550822d0ec1 0xb409e4de79b66 0xd4c6f282a29bd3) (w 0x9f445a8a5511f6 0x44c0308d9a9bcb 0x26226f5cdb3021e 0x6640308067061a))) (q (q (w 0x83c1068deb0222 0x11844bd8d9b1b66 0x36cc13e8de511ae 0x7342c2420d8dc6) (w 0x37962fe8989854a 0x8346dccdb910b9 0x14dc61f420d91ca 0x17142e486950e12)) (q (w 0x1c2c32445378b86 0x2c5c1bc890507c6 0x1d8445188f10662 0x18403480670f8e) (w 0x7ac2e185c500a6 0x14ec37e4ded9b66 0x14ee2e285c90a8a 0x1b5c6d985390729))))))) (q (q (q (q (q (q (w 0x1c242e485c30d2a 0x362c6f6810a872b 0x14dc45a88c71212 0x21dc6d984630a76) (w 0xbbc0f382928a6f 0x7646cd83950222 0x8246f582a3033a 0x14dc13e8db3041e)) (q (w 0x36e4106890d11ca 0x19ac0ce8a588413 0x2a0422a8de71b36 0x118456a827d1ac2) (w 0x36dc28180091b66 0x235c43b82a910ba 0x2394106890d0412 0x242d288b48013))) (q (q (w 0x2600485991b2e 0x299c104c65d0b01 0x2adc47d420d8bfa 0x1a84152837f039a) (w 0x27545698db4841f 0x22d410782f31242 0x231a107c00909c6 0x83c48642ef8e32)) (q (w 0x1064177880c841f 0x1a5433d8b2f13c2 0x36842e385c90356 0xbbe13e8db30012) (w 0x2d0c47d8ad31169 0x20ac0bf82ef0e2a 0x171c13e8b0b1b3e 0x1b8c22183911b42)))) (q (q (q (w 0x21dc0048525041e 0x3662107c8771b4a 0x62429a42ef80ce 0x18c5b187608723) (w 0x20ac40687c7008e 0x6240c781ed0216 0x246d9816f02fe 0xe564cd890883db)) (q (w 0x14c438c8499101a 0xa8c0f6897b1b36 0x246ca827d118e 0x369410788d71b66) (w 0x36741bc41ed90ee 0x1f1c3b083ed1146 0x14c033806900c2 0x7d229bc0091b66))) (q (q (w 0x19c0854539835e 0x151610e86348a77 0x290a2e3c3311295 0x12641ca45c9850a) (w 0x66c3e383ed0a6a 0x22d429b810b02de 0x36940048db301b6 0x35cc45a439590ee)) (q (w 0x2dc6cd842d0072 0x1a0c6d988970b72 0x1e5469b45378012 0xcc44fe875116a2) (w 0x16d441588f109be 0x24143e3864719c2 0x22d41f483eb07da 0x14d41f183bd0a6e))))) (q (q (q (q (w 0x225c2e185b90b8a 0x6240f68db303d6 0xe54406849b10ee 0x2643b8da50012) (w 0x231c0f5c45f14a1 0x83c46b8db30012 0x23ea004c1ed09b2 0x242cc8b411b8a)) (q (w 0x7b6064871c8013 0x18ca004c00910ed 0x35c2107c3c7077a 0x142c6a143958086) (w 0x1c9c1ad844c8a6f 0x2eec21345b981e6 0xd6c44745c3866e 0x1d6c3c284aa8b8b))) (q (q (w 0x1e161c084aa8ec3 0x14c41dd848b0ee5 0x1a8429984471a8a 0x176c36447c78816) (w 0x1b7c5bd8878901b 0x1a5443e86b51276 0x2176159827a9057 0x12aa43bc6a11995)) (q (w 0x1abc54547818f02 0x12443a889790f2a 0x225e35786c8911f 0x1e063a8888f0f01) (w 0x14d2447c62f1205 0x14dc43148b58736 0x231e40a886110aa 0xe12391c72304f5)))) (q (q (q (w 0x13b427886ab02da 0x14d2472c68311af 0xb4440648f1831a 0x23ee5ce835c901b) (w 0x1dcc393876b0156 0x254435583c3070a 0x2c2c41149058086 0x21f449e8af69213)) (q (w 0x2bda486c00910f6 0x2c2c40e494b8012 0xd742be86649487 0xe061c0846f1996) (w 0x3162528c0db1335 0xb1c3c04a8b84fa 0x356a3c0c49112f2 0x204a57bc333069e))) (q (q (w 0x2c2c4164b4194a2 0x21ec44e882a96a3 0x83457689ae9057 0x2b960048ae496f7) (w 0x2e763548bcb0541 0x31424984a51ab5 0x2f2e19683849777 0xe1217dc6b305f5)) (q (w 0x1bbc37683c30d62 0x1ac41e1876098b3 0x2d4a69bc9750dde 0xcc41968af70642) (w 0x142190c0bd0816 0xf0c3b74b5380f6 0x198432d86e910ba 0x54c299465b9766)))))) (q (q (q (q (q (w 0x1bb20a9cc590776 0x2f02158c6b30562 0x54e5d9849702a6 0x21762d786111601) (w 0x3322580c5570cc9 0x244cf4cc98012 0x128c2488772933f 0x22b426287fe9a87)) (q (w 0x315e62b886e9ab7 0x1fca1bdc37b0f09 0x109a3c2c82f098a 0x5644814bcb9796) (w 0x21840ac885e9ae7 0xe526c5c86310ae 0x2b2c2138447004e 0x1420586a10d06))) (q (q (w 0x36560bf8962872b 0x20946cbc7071729 0xd5457b4d9b91e6 0x3ec0d34d9d865a) (w 0xcb46ce8385089a 0x13cc27780bd0816 0x36860cc87f29b3f 0x2e5e3838b97104d)) (q (w 0x21ba090c1210169 0xe946f04da58e1a 0x36ce107846d0ec2 0x21ba6dac0fb0899) (w 0x36e643e8db78e12 0x371635a8a3d102d 0x12aa6f0cb95102d 0x3612255cbb108da)))) (q (q (q (w 0x11325d8c5590c22 0x1ce41e084f301fa 0x102c0d3800d070a 0x3605e80c9000a) (w 0x361642a870d10bd 0x1b9637285fd1601 0x1e241aa8db509f1 0x13e6000875913a2)) (q (w 0x23d448986991515 0x15ba3c4c00910c2 0x2ec5dd4a8b8cde 0x2eee00f83789603) (w 0x8426dac6a90df9 0x2449242118012 0x1de0048076924b 0x276a3bac0090ee9))) (q (q (w 0x2450d49db8012 0x272e00489ca9437 0x1e2a4e7c009139d 0x244e6478b8012) (w 0x2c360048b0c939b 0x248a4efc00913bd 0x2445349238012 0x2cf60048b3c914f)) (q (w 0x5a009c0090025 0x2400c40178012 0x225600488948033 0x2f0a5edc00917b5) (w 0x245fa4bc38012 0x2f4e0048bd297eb 0x3332654c0091951 0x244414ccd8012))))) (q (q (q (q (w 0x1bc600486f09107 0x17ca0a4c0090291 0x2450645f38012 0x278e00489e2941b) (w 0x71a6a8c0091aa1 0xe745dd40098012 0x62445a8384838f 0x9c0028a070e4e)) (q (w 0x1d763ae8906916b 0x258a503c6831a05 0x32a5ddc0050146 0x27443998ac50146) (w 0x340e0138005070a 0x42c434805315f5 0x1f5c43788170332 0x14c1bb886895f7))) (q (q (w 0x4c4264de78216 0x1fcc58588129bd7 0x17840b689789bdb 0x201a6f7c683170e) (w 0x2a0c3674c5b98b6 0x2d92541c5cd1696 0x1c8416d46c38d86 0x1c8637085f285b7)) (q (w 0xa4c33382e31436 0x201413e80db0532 0x2d963f1885511d6 0x37c634184a70d9d) (w 0x27326f9cb010855 0x289414b85f30dc2 0x1a54475827d0d6a 0x37d64cf87008dc3)))) (q (q (q (w 0x37de38486b5127a 0x1f543f187f10fde 0x2fce5f9810a9bf3 0x4c00c8017106d) (w 0x37f62dc83849bf7 0x37fe20589fd10d1 0x31405d835b0e39 0x2e3c2148773089a)) (q (w 0x380635086830816 0x1a0c4248ca30fad 0x218c65187f09c07 0x27f445d4e058d06) (w 0x16d434c8c7a9c0f 0x1abc16d4c7b837e 0x6400b8dea85b7 0x6ec2f385709c13))) (q (q (w 0x31ea706c5b51c17 0x20bc4128a070656 0x335a63dc40b09ca 0x179c2b94e0f82de) (w 0x2202708c5b50376 0x1a646678669058a 0x2dc1a54881837e 0x21c42058e031c27)) (q (w 0x278a70ac7d31bfe 0x386640b8e178612 0xc244a686730e01 0x386470887151c37) (w 0x139450388170656 0x21ec26c840b0a4a 0x267c5824a0790e2 0xd1c03381fe960b)))))))) (q (q (q (q (q (q (q (w 0x33842bc816a9c33 0x15e65478309129a 0x21a46cf8e1d902e 0x1fe44d1886509b2) (w 0xcac4408849018e 0x2dc350840b084e 0x281c341887b10e2 0x1f4c70a8dff10fa)) (q (w 0x281e4cd87f89103 0x380c3eb80b7017e 0x37fe44087d30816 0x2c3270acc6f1771) (w 0xc2c6614b0d983a 0x2f8c5864c1d939a 0x31bc43c4b0d8d6a 0x65c3da8e15161a))) (q (q (w 0x335c43e86c102de 0x15e2586c5250886 0x212406387f90322 0x21f421080b7161a) (w 0x136427288170fa6 0x264a586cdff1102 0x2dc661c6951246 0x30fc31c8c1e9c2b)) (q (w 0x1ad436d844f0d22 0xba46fa4c1f8a9a 0x1fe462b89a3183e 0x2dc70a8849018e) (w 0x307e43786b509b2 0x2160428cbd02d5 0xf4431c8a550c45 0x1f4a65ec54d089e)))) (q (q (q (w 0x36e46ff887d183e 0x1f9a440cb0d1102 0x30c0d387e50b8a 0x2f1e5e38a05161b) (w 0x307e3e880c31029 0x1f5442c80b90b71 0x1f726fac6a10816 0x23c46ffc7e513fa)) (q (w 0x387e0db894a9c2b 0x2c346fa4e218526 0x38445e3866f1686 0xcac1cd838513c6) (w 0x278a586c715004e 0xc245868e151c22 0x138427284d9183e 0x109c1958b8b09b6))) (q (q (w 0x1c543e986830816 0xab43e84b0d8a4a 0x1394586829d0612 0x2d0e5d38a98961b) (w 0x31ec5e3c9fd1485 0x1f4c05b84e51616 0x31ee29287150816 0x7340ed8bef10b1)) (q (w 0xc240c88947165a 0x2fbe43088150af2 0x139426c8e158552 0x2c3463d87d3016e) (w 0x2f1c4124b0d9102 0x13942058b0b0696 0x1b2a5e3c7d3016e 0xab46fa87ef059a))))) (q (q (q (q (w 0x23c43f74c7b8d06 0x31ec1c2839b02da 0x19cc354829f03b6 0x2e2c60f83090e02) (w 0x1a0c2058427004e 0x13645e38e150fa6 0x2dc26d84e109ca 0x23c658688810fa6)) (q (w 0x2ec7008b331169 0x29540c889011026 0x34ac1a588f719ae 0x9f468b88f10fe2) (w 0x149422184210512 0x109c3e980b709ca 0xab43418b8b0816 0x22d644084e109b6))) (q (q (w 0x23c4586c2a910c5 0x33c245ac881116a 0xd2c6ff48f18b62 0x2f1c1568880978f) (w 0x2f1e20587d3016e 0x31ee20589fd1159 0x2a3c3c881c31951 0x32c3ff80a1033a)) (q (w 0x3fc13e8289016e 0x227c66888b099e3 0x1c2c67881311c02 0xe143998c7b116e) (w 0x22d426c83c1088a 0x2f1c21380271716 0x2dc541840b13fa 0x22c263dc6830fa6)))) (q (q (q (w 0x295415181cd15f2 0x102c4fe827d18f6 0x31ee20589fd1176 0x1e3c14f81c3133d) (w 0x6744768a8f03b6 0x28405d8c5b1a06 0x13cc3b984f90e3a 0x23dc46f8b0b104a)) (q (w 0x2dc45a834b18f6 0x1a8421380271716 0xa243e986830816 0x2f1e5e380ff04fa) (w 0xb1414b8699115d 0xcdc19683a30d9e 0x109c3e980b7178e 0x2f1e13e86830816))) (q (q (w 0x2c2c5218c8f1049 0xb1414b86991642 0x2f1c27784730d96 0x109c3e980b704fa) (w 0x2152239c6830816 0x1f525e3c7e30186 0x31ee1568c5b8552 0x1f52678c4731102)) (q (w 0x15745024df5855a 0x20d442c4dff8552 0x2ec0518d03089a 0x102c3b984f90e3a) (w 0x20d642b80270d42 0x13bc41a832d109d 0x13644318bef09e6 0x11cc6ff80ff1716)))))) (q (q (q (q (q (w 0x2dc341840b084e 0x33c444088b50fa6 0x109a239c8810552 0x1a0c205855d161e) (w 0x31fc1a54bef88e6 0x2fbe2398bef11ea 0x15e44178d9f1171 0x31c3f78811033a)) (q (w 0x10a421380b70186 0x244c4748bef10c2 0x102c45a84731142 0x11ce26c86a10d06) (w 0x22d62da85e30ae5 0x5aa5f7c3550899 0xc2c6624cf199ea 0x1c8635a8720998b))) (q (q (w 0x34ac681c3050549 0x28944e681d30e42 0x110c3e980b7052e 0x37fe13e869509b2) (w 0x1b84700c7091985 0x2c8421346e198fe 0x31fc341840b0696 0x11cc26c8dff0dc2)) (q (w 0x1fb4061885e8dc3 0x1f3c06387d49bff 0x1c42fb49ff93fe 0x38560a786df00de) (w 0x842697c30b1a5d 0x2aec7088cc505c2 0xb8635a88b70e0e 0x2012662c5b50add)))) (q (q (q (w 0x1eb24d2c9a51b42 0x5bc0c9853507e2 0x8440398c349b43 0x53c0a5811d023e) (w 0x34bc30e89db1aba 0x37fc6d08cf10d6a 0x2e5418487070e0a 0x1ad426c89ff183e)) (q (w 0x47e3e980b709ca 0x34be40a8d9710bd 0x2efa5cbcb971059 0xcea6aecb950322) (w 0x66c2e287b107da 0x1d9c6ae87f3172e 0x14d41cd8d75001a 0x136c27284d902de))) (q (q (w 0x1a842138027000a 0x1f4c06386830816 0x2e541708bbe8677 0xcdc1968d9b103a) (w 0x17ec68742e18656 0x1c1c1ad89c5089a 0x342bc882d172e 0x34bc063833b05c2)) (q (w 0x2dc26d84e509b2 0x102c35084270fa6 0xb86156811f0d06 0x65c0b78c6f0f65) (w 0x1eba19dc8150af2 0x1ec22e2c191032e 0x17162e287f30336 0x47c17082a90675))))) (q (q (q (q (w 0x139415687d3016e 0x2814213411f89b2 0x1574196883485c3 0x13cc2778a05109e) (w 0x3fc00286c1118e 0x11cc370811f18f6 0x102c44084270fa6 0x47e44082a90d06)) (q (w 0x1494695819119ad 0x19c08d87a68677 0x367c418810b0292 0x6742628a8f1176) (w 0x31c409833b11d6 0x218c2148427016e 0x1b8408f88a51c0a 0x102c221842108e6))) (q (q (w 0x47e26c86a10d06 0xcee3838c1d1275 0x3712239c7211399 0xa7a277c82b0bf6) (w 0x17dc4cf838903b2 0x282c36f81b7037e 0xb9c4f089e51276 0x17de34a86b504fa)) (q (w 0x13bc2fb82ad0f9d 0x139424484d91a2a 0x47c293849b0932 0x37b45288d1689df) (w 0x139424c849b09de 0x6fc47844ef823e 0xcac4f786e18d32 0x1f8c156886e9057)))) (q (q (q (w 0xb94239483589de 0x129c47486951416 0x20d407f8e1f16ca 0x9f4277811f09b2) (w 0x20d64cf89e288e7 0x2874440c99f1871 0x1e7a49dc27d05c6 0x388406989e392f6)) (q (w 0x2d9613e893b1232 0x388417188811435 0x129c5b24b9784fa 0x25ec3ed4b65823e) (w 0x3945b282ad177f 0x2d9613e8b9701a6 0x30763e782ad0ff1 0x53c14982291295))) (q (q (w 0x129c5b28c1c98df 0x286c1e44b65823e 0x31ba1e4c307133e 0x36c5cb493b9276) (w 0x2be41a987fe983b 0x2b0c0e681db1012 0x6a637c34b100e 0x31bc06780df12f6)) (q (w 0x129c5b28c1d04fa 0xab443d4b65823e 0x343e6fc8df718df 0x76c47f8aa91171) (w 0x1e263c48ac3039a 0x33c06f897b0f41 0x343c6fb827d0f12 0x1224277847316ca))))))) (q (q (q (q (q (q (w 0x33d2239c4d9023e 0xa940b584ef83b6 0x18cc13287b30326 0x1c1c382885f0bf6) (w 0x1fdc5ca83090d6a 0x149c40a88611092 0x136427284990936 0x21225b2c473023e)) (q (w 0x34be3ea8d0f855a 0x29dc1bc4d5d88e6 0x213c085805300d2 0x2c6c0298b3c94ef) (w 0x15341f1837306f2 0x213c53b885f0e16 0xd345ae8b1a94ef 0x1c9c07c844d167b))) (q (q (w 0xcc4502833309f2 0x1364205884f14ee 0x1fdc6ae819d0912 0xe143508855094e) (w 0x2d94251846d138e 0x13e6239884b023e 0x28140dd8ad703e9 0xa8c4cf866d0cee)) (q (w 0xcac0ec8061054a 0x33406c842b109a 0x13cc40a4a77816e 0x67453b857909f2) (w 0x102c25387f71aba 0x215408f84d90d06 0x56a27cc47316ca 0x2c0409a80fb00f2)))) (q (q (q (w 0x212c341840b152a 0x1fdc3d988610d22 0x13cc0b7819d0342 0x30fc4ed8cbc80f3) (w 0x1c041838ccd0cda 0x2c0209ac7090d6a 0x102c215837306aa 0x281409a87f70d06)) (q (w 0x1e42a683e3109e 0xc1c66686911bea 0x1c24279870105e6 0x218442488c70d6a) (w 0x212c5b2885509f2 0x47c24484d908e6 0x56e15489a280f3 0x842239c2a910dd))) (q (q (w 0x1f5a27cc26904de 0x2a5615585798552 0x64440b4b6580f2 0x8426aece1d197b) (w 0x53c0a5806f023a 0xc244c24d9793b6 0x33406c88170f3e 0x1c126aec7f91aba)) (q (w 0x1c1c4a3816b09de 0x1ad45ca81910612 0x126c1548d5c89df 0x13645b284e5023e) (w 0xe3c0964d9b80f2 0x36ca67accf50c46 0x11cc03c4d9f84ca 0x65440b4d9b9b36))))) (q (q (q (q (w 0x37160ce87f89b43 0x69c07d8bef10d1 0x3fc00286a10816 0x37e65ae88729bef) (w 0x21a44f78dff86a6 0xccc38e4e05869a 0x113407c80fb10d2 0x102c6fb89871c0a)) (q (w 0x357407f80050d42 0x11b42518773070a 0x3fc0028079023e 0x2d9426c8d5d09e6) (w 0x21ec09a87f8930f 0x122426c8dc5130e 0xaa45b28d9b023e 0x3ec5f7413580f2))) (q (q (w 0x33343488a7a930f 0x1ad43848701060e 0x122426c840b10f6 0x4d42538079018e) (w 0x1e41548d9b023e 0x1a640df8a0a80f3 0xc1417f8210826b 0x23dc1528a1116cb)) (q (w 0x24042c28933039a 0xf1c279883114aa 0x2952508c27d0782 0x155454c4bef84fa) (w 0x2fbc48083531533 0xd2c45d88f7130e 0xab43a487f101b6 0x21f45088d1f1a86)))) (q (q (q (w 0x11b4350840b10c6 0x204c24c84a3114a 0x284603c811f094e 0xd3468fcb5d1201) (w 0x1c7407c844d158a 0x261c45283331642 0x21f2590c40b0d42 0x1e45088d5d8552)) (q (w 0xab403c887c9423 0x2c326cdc0790fe2 0x366c43e849b1682 0x47c03c8a111226) (w 0x2c044c388ba9bef 0x261e45286a10816 0x102c2158b211175 0x1dcc4e389870d06))) (q (q (w 0x12946fb88a508da 0x2844489811f1682 0x273208fc0791b36 0x4d41528987860a) (w 0x24cc2c288f7039a 0xf041e384f31062 0x9f452a89010d42 0x1e45088913023e)) (q (w 0x1e603c887d161a 0xa4c33981bf1c29 0x47e34a82e7052e 0x2b2a1e0ccd51a29) (w 0x1f5c701827d129e 0x376c6ca49c78816 0x111c29880270086 0x1f4c05184271716)))))) (q (q (q (q (q (w 0x1a0c20589c71596 0x17dc3fc49c78d42 0x126c24c84890782 0x28464e387d71092) (w 0x1f3a1e0c3c10fdd 0xab43ea87ef0bee 0x122424c849b1422 0x328a4e3c079138e)) (q (w 0xaac3eb4a118d06 0x2eea5a0c9c71643 0xaa45a04ca38192 0x6241ca49c7938e) (w 0x1a0c20584290a62 0x2dc70785309683 0x149422184210fa6 0x28dc1ed851a9a2b))) (q (q (w 0x12e45ba451b96aa 0x366e2f589249b2b 0x1ed26edcbb710f2 0x5bc0cd853307e2) (w 0x8ac11281f49bef 0x764151866d0dbe 0x42c06c80cd0f3e 0x3340874e0385d2)) (q (w 0x19c030879f08ca 0x20d46ed8df71c06 0x1ad429284430842 0x126424d887b0ff2) (w 0x1e44e38d150912 0x13e430c86489bb7 0x1b641d582df139a 0x1a5435a85e90dae)))) (q (q (q (w 0x2d061548b409bef 0x380e4088c1d10c1 0x20543d98cd3109d 0x366a70ac1910336) (w 0xce442b4d9b8e0e 0x1b7c3e3871d0be2 0x2054336817f01f2 0x21340ec89470546)) (q (w 0x2dc06c80cd0856 0x20d41748e1519ae 0x1a0c22184210bee 0x10c07f80050a4a) (w 0x1ad420586a1088e 0xb940db8a0a8bef 0x1fdc70ac94b0d2a 0x6a2fbce030bee))) (q (q (w 0x380e0098019002e 0x126424485f71595 0x3fc6ed8b410936 0x376c1548079138e) (w 0x21541a588de8bef 0x376e03c8aca938f 0x1f5c424827d129d 0xd2c527494f9bb6)) (q (w 0x1a0c20587d3016e 0x268c06d893a949f 0x129c486493b8262 0x1224437893b0ff2) (w 0x2bca486c849149e 0x109c415c4471056 0x24ee35086830816 0x253a579c11b0291))))) (q (q (q (q (w 0x2422486c5f7121a 0x1fca484c7e301ea 0x2b2c1ca80f5172e 0xf024a7c7d3016e) (w 0x2b2c484894f0a6e 0x2fc66187ee8783 0x14de3e980b70782 0x1f9c0b98ba9062d)) (q (w 0x2fc1698bbb0fca 0x84c4a782f30ea6 0xd2c4a6829d14aa 0x24345c3827d106a) (w 0x111c021871d016e 0x102c21380270146 0x1a0c3508b8b0fa6 0x1fba4a7c0791596))) (q (q (w 0xf0429b80bf0e12 0x2b2c3e98909129e 0x2b2a1e0c5f700f2 0x3d43f745379212) (w 0x3943ed4909905e 0xf244a7c7cf01a6 0x34c40d4b8b8f9e 0x3d43f981c30792)) (q (w 0xa7415181d91716 0x129c13e8835129a 0x24f44844b8b9596 0x2e2c13e8835129a) (w 0xf0424485371596 0x2c6a1e0c5f700f2 0x2054223894703b6 0xf043ea8acb01ea)))) (q (q (q (w 0xf0603c86a10816 0x252c5128d351161 0x102c21480b704fa 0x15741ac8a050d06) (w 0x1ab457b8c31070a 0x1c9c36786cb0746 0x28c1ca80c505a6 0x3fc0028429084e)) (q (w 0x1a8434184470086 0x20221cacacb0816 0x307452a87ff06a6 0x9f44bd453784fa) (w 0x14de25385369213 0x19c3e188a30f71 0x111a49ec06100d2 0xe5420586a10a6e))) (q (q (w 0x2954142884c8a6f 0x2a3c0858b1b00ce 0x29de0ce840b14ee 0x19c030811b1099) (w 0x1fda0a4c10b0292 0x129c29b885514ee 0x1a0c2058447072a 0x385447443958d42)) (q (w 0x289434a8b0e8a6f 0x109c13e894b0696 0xe5463f86830816 0x1e42fb890d0782) (w 0x156458d844695ef 0x6ec34885f10aee 0x102c213832b140a 0x20d443086a10d06)))))))))) (q (q (q (q (q (w 0x24341e0839515ee 0xa7257bc0790bee 0x1a543848ae3199a 0x7643d04b8b8d6a) (w 0x14dc7008788972f 0x1e42fb890d072a 0x2e5c56147898782 0x1e2406780df1716)) (q (w 0xe5457b85370912 0x1e42fb890d0782 0xd3c6ce8df28a6f 0x1e2624986830816) (w 0x111c53b87f7109e 0x1435086830816 0x231c07d80f901fe 0x2bdc29b8acb10aa))) (q (q (w 0x17dc48683c1072a 0x17dc239439580f2 0x2c841ca43c1872a 0x21c229bc3950552) (w 0x1c746a189fd1bf2 0xd341a9834f06aa 0x111c07f80050816 0x1e4350840b10d2)) (q (w 0x14dc1ca80c9017a 0x24361428a54918f 0x1fe44928d651069 0x371443d8db718ae) (w 0x17dc05b80c7118e 0xf0629b83c1072a 0x102c2158e05088d 0xf0403c86a10d06)))) (q (q (q (w 0x184413786448783 0xaa41e045378b66 0x126468a4395872a 0x17de1ca887c8783) (w 0x22ec1a98bef1201 0x1e4350840b088e 0x17dc1ca8b0d072a 0x295433b888880f3)) (q (w 0x3cc1dd8384872b 0x3042998b6d1a8a 0x40618e84e30202 0x27542718acb0fae) (w 0x21ea2fbc40b00f2 0x329c3eb48c7940e 0x138c43487710666 0x10ac1d089d5063a))) (q (q (w 0x102c2fb84290916 0x17de350868300f2 0x6dc03a867312d5 0xa4c0a78297023e) (w 0x235a03ac9190d2a 0x21ca08fc68301e6 0x3042dc896b97de 0x21943eb88d70172)) (q (w 0x1a8434180790816 0x4745718210940f 0x29de149814b036e 0x350443982790b71) (w 0x8d455386c30bb6 0x29dc1628a1d0d92 0x102c1a588710672 0xc6c35586a10d06))))) (q (q (q (w 0x1fe427a88170912 0x3944f1427984fa 0x368413e827901a6 0x235c43787d70ff2) (w 0x10ac2148ab90636 0x13d42fb840b140e 0x1a0c03c86ab02da 0x74c68142799092)) (q (w 0x264c503c9cd13c7 0xce46fe4a778d2a 0x21cc2aa8567066e 0x6bc07780a117de) (w 0x4d45058b4910e2 0x1a84341840b0842 0x9f403c84f109da 0x65450388650fae))) (w 0x13d440b8a770d2a 0xef80f2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,548888),(4,77077544427631691666178181),(5,1013396238090010760),(6,160630891384678872741281714289239547617286),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(20,96768164536453),(27,9445881522748665897167),(37,113260906135695),(38,126457663250575),(58,626470203544993465528128610452),(59,4422080338314117699579800034803847),(60,567511834144989269),(62,1153061708313116883),(66,549711271537550549223010877575),(68,549707644132965457774102315142),(70,1144045712428351662),(72,6161744005855072501830),(76,9445872508950864920789),(77,72845455265533977341075596),(106,117108659953811),(119,344403143532885976680555085003618767249472),(121,15089828501747556081668),(123,309522188201359284755134529580),(128,2576128492271751886428165143453717),(143,21104029996757999467983707289224929284),(144,628937015609960920239196766355),(148,837758051981418645),(150,549711270910478344306996428942),(154,15369470133),(158,990910679573102740),(164,4503239680035521958357808002007092),(169,555361926702969179923416419251334754328599),(170,140199679279263),(172,1148557009375502556),(173,725165861937872949),(182,4612235521359440683085),(197,436899746758729745),(211,15089819494550180372486),(212,1044940128655818916),(213,139100368871557),(214,572004985794191385),(218,1315079681447600132),(225,99517413433477),(227,31435502751195376564477957),(231,52250695928842437366872047115518710700504193118534246154360946709),(232,161631296610310),(244,562997787881611289),(245,122060220833945),(246,119989023840511190087385094),(257,1769972931565568044),(260,4538430527368699109414),(262,38387748713329811161595942),(263,508963938873499696),(264,12483674284),(267,20605326119329653072614739004164243522),(268,4280113054993776877613),(278,999917878961578119),(284,572024230804594735),(293,122057536045215),(303,1248986025796747394734326425294449235749904430),(313,1080968925809049744),(316,3083235776805246819953510753763380),(317,1819486138784964626),(329,103366241058964),(334,1556661),(344,572022030170824763),(352,1153061707239088283),(365,2535605765745018684318307206922268),(368,68915413068368538411614260),(374,138551150149788),(375,87971467567237),(376,9224471039423098011795),(381,572022030170808351),(385,77078245219249011094184093),(396,80273342496835),(400,95043462333967462457727414593742225031099345015054342),(401,108311694327940),(402,109411205955716),(403,116008275722372),(404,124804368744580),(413,77078356138423477673042079),(414,11953940565911115702276),(419,116561924366468),(420,125358017388676),(421,15369412756),(430,12027736546106405347334),(431,12027736550504854511622),(436,126458200178887),(437,117661570228358),(438,126457663250566),(439,126458200121478),(445,12839492374438441771036),(447,1892542),(448,3635194350411353336435647771422357811062259718),(449,67),(450,15053020595190753755202),(452,112709740839044),(454,113809252466820),(456,436899746759057437),(457,120406322233476),(458,15571148998),(459,5704802357),(475,594282856124500891624589729940),(480,5645266689841166999637),(482,38387453479846891496267846),(484,1148522920487919764),(485,572019280922140745),(499,118761685827716),(527,981902380739747986),(534,50583239688212),(540,77380587570808037050065044),(544,9445881522748330311893),(548,51682885550102),(549,572004986935042073),(551,1153060608667254972),(569,15033172021),(596,2150173130585465956269840052797468),(597,57823933122668218190641081403094368284),(598,105181121517887267174752284),(609,68010268680583500598075549),(616,1135030266232471708),(619,14757530380152145592326),(631,9408979010354058338457),(636,16174760113),(648,9408830389920510238877),(653,633902378470176560832933511326),(654,1144037465621446814),(655,9371954918371362455710),(656,572019281996062790),(667,9445881516151260635309),(668,96768164429861),(669,87971199090821),(674,4169432579004164341805),(683,222108194734179),(685,15436906723),(697,1062977070777794724),(700,10200981528),(717,4686036006804967432240),(732,8295797712875854511016283685928964),(737,35062686146509021792321613),(738,725163654659670032),(739,35062686146501874832449572),(740,945843343459516563),(743,2292182188181463838263381710028846),(744,69823768117495883099267225),(750,13429734148748914294828),(751,13429788193594314162220),(752,4612235521359776063533),(761,1148555359906676908),(763,45943092323527228463423552),(764,1135039063399170220),(773,13503521126143398363182),(774,13503584177088541343790),(775,13503584176538181550126),(785,1080995317645164718),(786,1144046262788145326),(787,1144045712428294318),(790,37480722203630075017445425),(808,54432000286740),(811,11601929382714764460358457239573048944642750562308),(812,9408812373322977894598),(813,21103887990178701400275674759837409298),(820,124806717800596),(863,9003029041897000100018),(865,2535593389368600766685292511404082),(878,463922444504735766),(880,127008962543797),(882,67128589945346827633368782166284714034),(887,69826371108926),(888,76473561164703735578198173),(907,1751936540138848260),(908,436900846605959197),(909,1769950938648330244),(910,1787965337157812228),(911,563017029805318204),(912,9408979010355333554348),(913,19949416080169151068422148),(914,3318039),(915,1842008532686258180),(916,945855437886095507),(918,981901280825409620),(919,3350797),(921,3350805),(923,118760477499525),(925,139104663273524),(926,3350807),(927,3350811),(929,3252517),(930,3350821),(932,3252519),(934,3350823),(935,1769946542883889170),(936,14352044320389790793794),(937,1783483730447679532),(938,14905541226988472623148),(939,1842030525603495980),(940,14499618272979467206722),(941,14794766178158820032578),(942,138546250604636),(944,2515281263158786803703400460992540),(946,3219781),(947,3252549),(949,3252551),(951,14942340130748496445506),(952,572004986935435337),(953,14610298737421724516418),(954,15503704236),(955,3219805),(956,3285359),(957,2271892346101135253292025345753104),(959,3318097),(960,766334582169882323106033408076405398339142056031988056092),(961,1071984270167023791),(962,8302030215556687446044),(964,17614157423670534124192275966462148614),(965,105015844151461),(966,80273342496875),(967,1026900988382969956),(968,80273342496840),(969,954843394345042004),(975,80273342496832),(976,1134987379439861884),(979,1143994578694602878),(980,1080944183911415920),(981,963850593599782998),(987,815235655193903188),(988,657604719426961424),(995,980480551227332701892322541600),(997,1134986279256858705),(1001,50583374045204),(1004,1148557009375518910),(1005,684627416702812184),(1013,572025879938302012),(1018,1098994319703179412),(1021,1040453574210543748),(1022,9003042556542897651821),(1030,4612235521360380043309),(1036,7822126636516986896468),(1037,711649014467035166),(1045,3671408320523190573742992946405440),(1049,12752216230),(1050,2089132),(1051,1035908187637710950),(1052,626471412803021125915298406548),(1053,9335097462319832539309),(1054,990910129817165977),(1055,4021858626415561875526),(1056,130306356584580),(1057,563003286044024861),(1058,9408911456363406213310),(1059,1148541614467629209),(1062,810728206269186100),(1070,1148550411634647238),(1075,1008886589873487968),(1083,69826371084375),(1087,125906699378869),(1088,140199679353004),(1089,77380587593334832286630045),(1090,563017031214735420),(1092,127558852821190),(1094,633901773564567414846562664604),(1095,8854932610720404930640),(1096,9298244506566039666836),(1097,15053034108739421585474),(1098,1148541615004549255),(1099,563013732343971899),(1100,77380587633871627382128813),(1101,633901773896676373164203933900),(1102,1139514621720789020),(1103,1148555905836744852),(1105,125906229338259),(1107,17114218668),(1114,1139543212245418148),(1123,815232904736538652),(1131,8275537592843072004576358370549826),(1138,1010197460063806521014512951362),(1144,1099005318040944804),(1149,443748479585451042171716152016080417996806),(1150,131956831232073),(1154,778601281644528880666236108210085427812142241723290148868),(1156,1482887),(1158,1892499),(1162,4353895523839958990921),(1163,463924093772251215),(1164,103366241001605),(1165,572025880072405054),(1166,10779756655022886570788088330953265099869750607876),(1167,4612208495363965493316),(1168,69825297276990),(1169,1153061709319479477),(1170,9445881522748330311837),(1171,1071984270166614182),(1172,4686036009554417606718),(1173,118211593625671),(1174,572025879938170940),(1175,8744567407048492089396),(1176,1013428674085724296),(1177,4353927054535982620742),(1178,8302025742199402438809),(1179,66495569216819112572518464),(1180,12950091770787864870978),(1181,54707361739826827729903680),(1182,815235654388318224),(1183,1148536666665402527),(1184,65288635654557348558962718),(1185,977365238222078024),(1186,7969682565358747648030),(1187,17114120351),(1188,17114652831),(1189,17114243244),(1190,17114218655),(1191,6678405983748827086872),(1192,572025880072536158),(1193,1013428127752511641),(1194,1458239),(1195,572025880072536126),(1196,9445881522748867313852),(1197,837769048171520100),(1198,9408979022453115945148),(1199,1026943867390058592),(1200,69827377872958),(1201,19948382936384840604368900),(1202,1004372544080191591),(1203,689132662241525788),(1204,1293597046759004971236982133828322460260745252),(1205,12147540032),(1206,42041906573270440252408935167459459104),(1207,689132662241689652),(1208,4538421516870707871780),(1209,9371635122109512581172),(1210,69827176415294),(1211,8855126288044705611828),(1212,262470492037476332793191841836),(1213,1458311),(1214,1098995419684708499),(1215,134704671678662),(1216,9408924968811891458255),(1217,4686004471161141379134),(1218,1556615),(1219,1139515721770246303),(1220,7010294233245779025990),(1221,108861181722759),(1222,9445872513898734067869),(1223,7969709598505209856136),(1224,3252503),(1225,134153036538004),(1226,7969961829217642086432),(1227,9445872508949925167261),(1228,1080989265095893016),(1229,139100368904340),(1230,1556655),(1231,17114325164),(1232,4280113056093489889316),(1233,725165861937872960),(1234,725163659088871452),(1235,1013428677844189343),(1236,572022030171070526),(1237,1728678),(1238,9335052421375286984858),(1239,572019281996005438),(1240,968391031027835033),(1241,1153060608667254963),(1242,9335065929974743187652),(1243,1026939476591943827),(1244,1085495065156288648),(1245,572025879535558743),(1246,995364245313847356),(1247,46246910329041007134900277),(1248,711652310518341665),(1249,887266306565939270),(1250,1153061709319880926),(1251,1008887687103119412),(1252,11419342045013421804929676744779144666375417643014),(1253,623995533130310267332200071364),(1254,139100905971886),(1255,139100369043604),(1256,2150183033198643116711202311913476),(1257,309520072839564499570345345060),(1258,572010484829143110),(1259,1139531116677685405),(1260,851216067862069280),(1261,139100905914525),(1262,3984965149814021595204),(1263,139654352773268),(1264,139100368904339),(1265,1433759),(1266,139100368904325),(1267,572010484829167686),(1268,572025879938302044),(1269,4280059003001081602077),(1270,436895898602479645),(1271,125350030385216),(1272,508960090381426720),(1273,633898146676441616215547707565),(1274,9445818464106941382829),(1275,140204578291884),(1276,4612235521361185349677),(1277,508960090515300369),(1278,454914145604223049),(1279,810733705034899477),(1280,114905475416096),(1281,8191210155471317229725),(1282,1026919676791791668),(1283,139100905971871),(1284,9002984002601855647813),(1285,134153036538020),(1286,127006076666023),(1287,860257356004376686),(1288,414377900465627161),(1289,436899746289025041),(1290,9408938480159858057363),(1291,1148557009039925461),(1292,4538421519069932724292),(1293,103915996954781),(1294,851279847052804124),(1295,68725651431484),(1296,563000536661000252),(1297,4169419070955336572998),(1298,1098977826827509908),(1299,1044931881580273797),(1300,6641530481409864146996),(1301,79172421296209),(1302,9335097462319832473764),(1303,887272903971323924),(1304,85768416796697),(1305,127555161235591),(1306,4280081520999218651204),(1307,1153061709319880894),(1308,8560320698775009263749),(1309,563017031214735452),(1310,1148555359906676895),(1311,62870636653085369849487502),(1312,1126034062429560979),(1313,140199879835678),(1314,4868332964280174423327107244474504),(1315,436896998315434013),(1316,8892267480221696008334),(1317,9335025395928627650713),(1318,436900847075713053),(1319,815202115928105024),(1320,139100368904345),(1321,4612235521361185251373),(1322,1892530),(1323,702630265642000437),(1324,76171329507116654844412052),(1325,572025877991792671),(1326,959366238378950809),(1327,9445818464106941358256),(1328,4685936913317500280854),(1329,4058752127208035762198),(1330,62870636662092569238446216),(1331,572024230469492830),(1332,562996688168853533),(1333,139650795937950),(1334,1148549312122667180),(1335,4685981958109867147281),(1336,1013430327178879174),(1337,118761685827731),(1338,3837377677628094578708),(1339,139100368920724),(1340,454910297112084500),(1341,1026867449788104724),(1342,60480052568102),(1343,4686036008453026578461),(1344,13356122247),(1345,448179029088841898906497097820),(1346,1144046262788087982),(1347,314470321470415540720478142508),(1348,4686036001307006525513),(1349,9261364533069216522436),(1350,972869339471618183),(1351,87971199090823),(1352,8818075149170712821798),(1353,38387748713329811161399358),(1354,1245237),(1355,77380144799408473029337248),(1356,88860401641707632669016070),(1357,1040455769877504071),(1358,37783212016546201601605668),(1359,1458215),(1360,118757994471557),(1361,1153060607123431581),(1362,633901771608996313068376571972),(1363,127005539819679),(1364,463926292795432998),(1365,8818075149170713051206),(1366,69827377725500),(1367,549710364953677121268910669862),(1368,9224227824150619873437),(1369,69827377741886),(1370,572025877991768095),(1371,35667149065321336745304102),(1372,562997787881611284),(1373,9445872513900143747260),(1374,1013428124397019272),(1375,8855473099851636269140),(1376,1080981565830127687),(1377,1482918),(1378,463918595878494230),(1379,1044962122310688903),(1380,562996688168656916),(1381,51682885672982),(1382,7969952822025031950489),(1383,572025879736934494),(1384,124807187701924),(1385,463922444504809545),(1386,1148541614534877382),(1387,73752924623199418436657316),(1388,508966136420106257),(1389,15503605895),(1390,572024228724351007),(1391,139650661785758),(1392,1031423832416747653),(1393,1482927),(1394,139105066721452),(1395,11946500231),(1396,1148541614534877394),(1397,1359935),(1398,516135),(1399,572019282331623472),(1400,9003029036947452944562),(1401,549711874266461908909560070291),(1402,572025878327336989),(1404,56631627399206),(1405,3002054144002000603630780962553880),(1406,6567833611745679736967),(1407,7674633752569565028488),(1408,262471398990104467994314973190),(1409,73752444949314401467441285),(1410,1153061708514443436),(1411,9298194926832661831741),(1412,1134992872836702269),(1413,17114243231),(1414,139650057355329),(1415,1135032458745126981),(1416,572024230469492798),(1417,4685936913317500280857),(1418,563003286043746333),(1419,4612194980715517452305),(1420,157908300264026684373581145366796356141092),(1421,1035926876180766772),(1422,982960057972650308992139182084),(1423,8855473082259450224692),(1424,10201071669),(1425,117110136520837),(1426,9445746396616225054880),(1427,125354929627166),(1428,16107995241),(1429,131956831232101),(1430,810733703222796349),(1431,14161166468),(1432,138553766846531),(1433,56631627014151),(1434,15302295669),(1435,348491185633614272747359012979740235178194),(1436,125356406022196),(1437,138553766936681),(1438,1031423276553396276),(1439,1148550411634237606),(1440,29319919527919615061008408),(1441,88860401641707632467689495),(1442,140203907670245),(1443,332152148205239737023341769194789487059014),(1444,1098981675319574661),(1445,4612172464368527310884),(1446,262468981064678267941168398340),(1447,3726656680789190877209),(1448,1148549858522431518),(1449,7305658338148032249991),(1450,1153061709319749822),(1451,572022030372397118),(1452,138003206561990),(1453,436899197338517535),(1454,15504023750),(1455,968371786755506323),(1456,968373436022988947),(1457,968373436358566035),(1458,12819202207),(1459,9371954918370355814558),(1460,522470889196527684),(1461,572010485097168925),(1462,572010485097603104),(1463,1080994217999442092),(1464,9445872510600199241915),(1465,77380587633871627382005948),(1466,119860593524800),(1467,62870636594536924620849285),(1468,1144034165945630846),(1469,4686004481607642964062),(1470,77380587593332632860598448),(1471,4685981960860727042128),(1472,4612194981816908292169),(1473,66498779337639292866560134),(1474,572025879736918076),(1475,563013731270271035),(1476,563013731270221853),(1478,307042983687519092713074475052),(1479,563007134804648013),(1480,20605305834442053500828298921227198496),(1481,1148557009375576286),(1482,1153061709319749791),(1484,522476387627212836),(1485,1148557009375445182),(1486,1130501371528659038),(1487,563013731270139949),(1488,468429892288651341),(1489,563007134804615245),(1490,1004420922859847710),(1491,4353900032388126400519),(1493,35667149065323536439697440),(1494,77380661380308928101482672),(1495,4280131071041889673284),(1496,1148550411634647206),(1497,69826908086366),(1498,69825297129531),(1499,1157565308946219072),(1500,1157494381789184064),(1501,1106912743459423043588),(1502,134702322122836),(1503,801724306354634776),(1504,123314344747336099095494722),(1505,77380587633869974691815598),(1506,1026940575633997924),(1507,8264952076524132671509),(1508,76170185763930494244798588),(1509,67792980807015830055011877026336940098),(1510,118761685827679),(1511,6087948021261535060036),(1512,122060287959219),(1513,959366238379032733),(1514,118761684983879),(1515,572022031244599355),(1516,711647912471830561),(1517,1148557009375445173),(1518,1076465322825826422),(1519,2271899778577775274351287710793772),(1520,1085495069049110703),(1521,1148557009375109293),(1522,981902380337037398),(1523,522468140417458244),(1524,549710667369599468961901895718),(1525,73752887684684622807072900),(1526,515036254945552998896938057792),(1527,1892533),(1528,4949442797771027061301771655233544),(1529,48362678154861646935826500),(1530,1026940575633998021),(1531,122408425186410819356295234),(1532,119688342092277903713206338),(1533,121502545199136),(1534,1080987069898653895),(1535,436900845800652817),(1536,3837377674879584247878),(1537,122060220809287),(1538,1153061708312854651),(1539,1040450275608510599),(1540,37783101295547713162223684),(1541,959366236432547868),(1542,959376134184804486),(1543,563013732344234075),(1544,77380661420845722727334094),(1545,77380661434356521609445582),(1546,8486213912474090856478),(1547,1035903237687017488),(1548,9445881522748665798861),(1549,1130472233732112444),(1551,6641539518845151330325),(1552,53198639737299335484866695),(1553,1144046262788169902),(1554,3837359659931050475552),(1555,562996688168656921),(1556,4612154448320548937801),(1557,4612208489316181639228),(1558,130307430326404),(1559,4353900032388126875727),(1561,14462814868921438027822),(1562,981897982155882520),(1563,436893149621911583),(1564,12752142511),(1565,1148538315999994054),(1566,1315111018065862660),(1567,1148557009174143198),(1568,4612235521360849805365),(1569,6161744007504809746530),(1570,436900846606229533),(1571,553999385324347465),(1572,1556519),(1573,18777597050402363529304283675741339692),(1574,1482815),(1575,76473782561672966145056988),(1576,76473782561672965675294940),(1577,9335065929974743072916),(1578,9445872513900143747292),(1579,1139532208202579996),(1580,8275537590727082831315641160974398),(1581,98966247579672),(1582,117110136324243),(1583,3837377677628094857224),(1584,8486515702584238030985),(1585,8892375604549394137252),(1586,972875386315767943),(1587,8744279165676485886020),(1588,1728702),(1589,508960090515644448),(1590,118761685827750),(1591,16912449561),(1592,126458804101254),(1593,8486475169637500248198),(1594,972864940955279495),(1595,4685981958111477899295),(1596,3837386685927331012676),(1597,12080840769),(1598,9224471041622993944754),(1600,4685981954811332132895),(1601,436899747228942367),(1602,959370086871089300),(1603,73753367372096930460377261),(1604,139100838862996),(1605,436896997979717663),(1606,436896997979987999),(1607,6678284360167790911561),(1608,720662262310903941),(1609,572025878461734974),(1610,118761685950662),(1611,752157769398411337),(1612,7010564445374929100873),(1613,9445818464107209556049),(1614,9445818464103182475345),(1615,436900847075713049),(1616,436900846605934617),(1617,25691629156803867679301638),(1618,307042983687519092713074475045),(1619,160630891364396463137371789459258297491460),(1620,1153061707239014572),(1621,35062686146509021792247844),(1622,9003024538847128756372),(1623,9445872506202488479932),(1624,1031423832416821381),(1625,454914145604149268),(1626,4280153591239049781284),(1627,522469789684899860),(1628,463918595274121235),(1629,9003002018649834406021),(1630,725165861937610782),(1631,4685909891720541642781),(1632,633893310382813301946463813784),(1634,9003096605238199337156),(1635,436899747228540957),(1636,1153061709319880876),(1637,572022031244812375),(1638,77380587633871626241040558),(1639,125906699329684),(1640,9445881521099398504670),(1641,436900845800644625),(1642,423386199433142297),(1643,8265105231901107626132),(1644,9335178530960543547549),(1645,9335065929974743187604),(1646,118761685926095),(1647,87971199090833),(1648,87421443276945),(1649,9002984002601856114836),(1650,436900847075991583),(1651,999917878962151559),(1652,1139528917520195737),(1653,1013431976379072665),(1654,572025879736934462),(1655,77380144857966262831538351),(1656,72544367756494956485935263),(1657,57179504140296),(1658,39881687938962269401209586782764736658),(1659,9408852908469007302810),(1660,1153061706366836926),(1661,4169459613796873543697),(1662,122060489294039),(1663,77380144848956864486310063),(1664,1031423832416788613),(1666,8486515706432528638086),(1667,35667370430758769427931209),(1668,35667370430758769629257801),(1669,9408979022453182972082),(1670,9445872508950931742893),(1671,12080021529),(1672,161631296610313),(1673,1360019),(1674,5645140587402198966357),(1675,1134976383651840030),(1676,127558852313224),(1677,127554355929223),(1678,954862087519248519),(1679,1144040212722073702),(1680,122060489285830),(1681,972877036053012627),(1682,14295670917),(1683,572025878662840349),(1684,563003284634443793),(1685,1144031963700273247),(1686,4169401057655868620831),(1687,12080840756),(1688,711654512695975969),(1689,131947905556497),(1690,2007271),(1691,172884047579944536523232365190066219761692),(1692,981897982155816976),(1693,563003286044188752),(1694,1148541614467727558),(1695,252563344724350999821138575364),(1696,2576128491667288936085707345477676),(1697,119688268305299409180672066),(1698,53332622811168),(1699,963832449174519889),(1700,130857454854310),(1701,15973802213),(1702,5152328797761643523430703074508974),(1703,1458351),(1704,16980598956),(1705,118757994471569),(1706,3910970977696532979718),(1707,4169459613798484222000),(1708,1008926177124515936),(1709,1139532208202645532),(1710,17046683701),(1711,3837359664329499680836),(1712,122060287959187),(1713,17047535735),(1715,67103352950413652806238343),(1716,8191327264457878454404),(1717,38387896309805347112812623),(1718,103915929854108),(1719,1044962122311327879),(1720,163423802254450953630540414980),(1721,9408979014206442307691),(1722,119687567288493311217205314),(1723,572010485097619518),(1724,17614096571487847391846150224063021060),(1725,4612122919273994133535),(1726,130857387704518),(1727,1004372544281559102),(1728,117661570228361),(1729,21104030009139818081447655068085469228),(1730,9482765963555997745204),(1731,572010485164728400),(1732,2150187984958800258232302042628102),(1733,66497561474192870334038068),(1734,134705074331846),(1735,436895898468089885),(1736,71335183677927803335647252),(1737,20771479616327491572077834781940203566),(1738,9335047910078071152704),(1739,626464157218668824716580651153),(1740,720662262310830213),(1741,9408979020803512574109),(1742,2150158273491421285300415744196626),(1743,168798831488418878347511966592629746139153),(1745,65289336770480575704268934),(1746,1157564208629153856),(1747,4685981954812607651913),(1748,508950743257497668),(1749,7342313103625336520777),(1750,563013732343963701),(1751,9335065929974877429893),(1752,122060287959206),(1753,20605326109426132610780269359451734044),(1754,1153061708313116795),(1756,1157564200911634496),(1757,950323299224297492),(1758,12752167078),(1759,563013732344225877),(1760,972895731106242695),(1761,4280099535397728100372),(1762,1013398437112578076),(1763,1652879341253935148),(1764,126457663250599),(1765,1062975419295604903),(1766,6678284360168126455881),(1767,722992045628808589561739771908),(1768,4686022498754864357455),(1769,35062686146509020650971141),(1770,287233524912201913119432843296),(1771,1393940870584360860621218334683927534438301740),(1772,563013732344258651),(1774,436895898468458528),(1775,18777495598732707710884520403124232236),(1776,9445881522747389509662),(1777,37783433390990833404936269),(1778,57428662436176493441507398),(1779,48362678154861646935801920),(1780,8117540287059636330629),(1781,65894058146388948185825332),(1782,815237302916988956),(1783,170161456337568177857095719329379058720814),(1784,563009332753956893),(1786,98966247579700),(1787,9445881522748665733301),(1789,1035947774888738918),(1791,8449500546318849335360),(1793,981897982155915292),(1794,391859901590708288),(1795,9371513498529012818002),(1796,981897982156111924),(1797,9003096603039176081581),(1798,1099010815599329453),(1799,8265105231900637823009),(1800,132506520682669),(1801,15369412629),(1802,17114833077),(1803,17114169503),(1804,70125519875978382674264217),(1805,140754602934431),(1807,17114243237)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26143cf80ad02cd 0x282c5a481b716ca 0x2d944ce433784fa 0x281c19b4af7939a) (w 0x205c34a8a7701de 0x13642fb886f10f6 0x212413c807909ea 0x19942be855681df)) (q (w 0xac444b82b30d86 0x362213cc6ab0dd2 0x196c6ce86650afa 0x10c34182fd01f2) (w 0xc6c3b7875f0482 0x1a8422386e90786 0xf0c3b782790816 0x10ac22386e90636))) (q (q (w 0x1f4c56584a30922 0x1a0c20586ab1566 0x2aca13cc0790d42 0x2fc46382b3989a) (w 0xb0c108457d816e 0x1e7c0e980ad0587 0x2d946a88985054a 0x9f45058b49036e)) (q (w 0x17de5038a770d2a 0x21ec2fb8cd5102d 0x1e43eb857d04f2 0x2f2a077c84901de) (w 0x2bea2becb010e4e 0x1fe406d834b13de 0x2fbc5278873094e 0x1e427184f501fe)))) (q (q (q (w 0x6f4140879e8cb7 0x15f2361c293052e 0x205a2bec0c50176 0x1e427a889794ee) (w 0x2612463c65b10f6 0x1e7c34a8337130e 0x7d219bc0cf01be 0xcdc463498784d2)) (q (w 0x205c0cc865b10f6 0x138c26c80ef10de 0x196e424807909ea 0xace32d82b300f1) (w 0x293a463c49b1a29 0x3ec22388690f12 0x1a842058acb01f2 0x205c527c0ff000a))) (q (q (w 0x2274463886f0332 0x4d44f748c79912 0x2bee341840b0856 0x7540fa82451339) (w 0x2bec1488b8b939a 0x33c06f81050f3e 0xacc43d88c7016e 0x182a159c65b01de)) (q (w 0x1e8c1bc87b507de 0x14c03483530482 0x111c3b889510ede 0x5b424884250216) (w 0x1aac55982791276 0x1435086830816 0x1e432d886901fe 0x1b0a13cc2b301de))))) (q (q (q (q (w 0x225a361c695151e 0x21ec361889d149e 0x3bc32d82b304f2 0x21a4415842a81df) (w 0x2dc35086830816 0x72a077c65b01de 0x9e60fa81fd0b6a 0x2bca077c0ef1091)) (q (w 0x35e2159c199098a 0x2d9461c465b8666 0x9f448c81c31436 0x20ae15687e28d87) (w 0x225e03c84e301de 0x227605c80c10e4d 0x157c33280a704f5 0x10944e88b8713d2))) (q (q (w 0x1dbc3558683004e 0x1f6c36187ce84f7 0x1e4436187fe918f 0x102c13d8427094e) (w 0x13c427686a10d06 0x9461e4919863a 0x1f9c2aa85670ac6 0x92c50d493b8fca)) (q (w 0x202408d81950296 0x227401c835b1232 0x109c24484a71276 0x13b426c840b04f6) (w 0x1aac0b6889709e2 0x3bc18e88d70e8a 0xd2c34186a100f2 0x25ec463491997de)))) (q (q (q (w 0xce41ad87270142 0x9f418e87e50fce 0x2ae41568bef0696 0xc7446b89190856) (w 0x1e4077840b089a 0x370a1adc6830d42 0xd543f388ed113a 0xd2c5f7835b158a)) (q (w 0x102c226831d11ae 0xd6e34186a100f2 0xd6c3e882ad01dd 0x2a921adc07909ea) (w 0xb9c26280750e1a 0x264c5128af680eb 0x231e13e87ef0d2a 0x2fbc47f899b1011))) (q (q (w 0x23d44cd88069233 0x231e46387d09337 0x3bc1ad89d1855a 0x24ea1adc07909ea) (w 0x235c13d893b8e8a 0x13c4276840b000a 0x1a0c35080ef02da 0x47a527c0790d56)) (q (w 0x1e452780c10706 0xe0e1ad8bef0696 0x1f9446b83311275 0x24ee3418079000a) (w 0x40c0608cf3023d 0xd2c03c83831276 0x2a621c1c35b17de 0x24ee3f287e71666)))))) (q (q (q (q (q (w 0x52c149811d12b5 0x20940ca824b1436 0xce408ec34b100e 0x235c3a6893b023e) (w 0x10ac55c84890636 0x1a0c20583830fa6 0x1e427a84d90d42 0x2fbc1a58445112e)) (q (w 0x13d407789d106b6 0x18243c0411f80f2 0x24244a7435b9252 0xe0e05b8ab9055a) (w 0x1f923c0ca070269 0x2b1419887e716ba 0x102c226834d0fba 0x1e0449d48978d42))) (q (q (w 0x9f444b844514aa 0x13d435087d10fde 0x13c4276876f0e96 0xe0c156831b00f2) (w 0x2dc21587d30742 0x3bc08f86830816 0xe0e30286ea823f 0x27a419887550bba)) (q (w 0x109413d85e11bde 0x1dbc3cb86a10816 0x9ee355868302da 0x111600380a711f5) (w 0x401289a106b9 0xd2c45784450196 0x1b0c41b435d81fe 0x165a222c809104e)))) (q (q (q (w 0x11140ed829f17ba 0x28405386650aa6 0x2bcc41b40a784fa 0x745f78809104e) (w 0x2b1454780a70196 0x1364226834d06ba 0x13c43ac87690d56 0x269427680ff000a)) (q (w 0x32a053c4e309ea 0x29c05180fd0002 0x9ec2138489094e 0x13c427684f50816) (w 0x1cf439986ab02da 0x47c07f800511ae 0x1a0c350807901de 0xcc408e89c6814f))) (q (q (w 0xd765f788b0823b 0x2074222caf30f21 0x19c030811d0ffe 0x2ae424489a50216) (w 0x102c05387d30856 0x13d427184d90d06 0x1ffa053c11f00f2 0xe745f988b914a2)) (q (w 0x3fc00289a50ec2 0x113401d8374823b 0xc1440e435586aa 0x1a544c989cd133a) (w 0x2c041aa86c39172 0x1a842058425023a 0x13c427684f509c6 0x47c07f800500f2))))) (q (q (q (q (w 0x27344c94733814e 0x209434a81990496 0xcc41a589c7161e 0x13d427184d90ed3) (w 0x1ccc21380a7023e 0x1b0c341840b00f2 0x1cce053807909ea 0x1b0a3c0cb650549)) (q (w 0x29c399842b0ed2 0x138c26c86830816 0x29e08f807909ea 0x1bac109833106b5) (w 0xbcc5b287ff1012 0x1fcc00d898517de 0x3fc00286ab1572 0x1a84205842b0742))) (q (q (w 0xd6e03c87d30d06 0x2d92399c9cd0269 0x26140ec81f50446 0x1e840df813500c2) (w 0x6dc5b2476991ea 0x1e5e4e689851416 0x1a5406f80cf0f1e 0x235e32e8b10912f)) (q (w 0x37c3b48733112d 0x2e2a399c9e3019e 0x206c0df813500c2 0x33c399882f104a) (w 0x16c40fd473381be 0xcc4399476983ba 0x1a0c20580b70856 0xc1434a8796912f)))) (q (q (q (w 0x207445c8791130a 0x37c1ad88970f2f 0x29c05b80db019e 0x13c427a84e301de) (w 0x2722053c11f00f2 0x3f417b89911a86 0x2ed452d86ab1566 0x102c2238043063a)) (q (w 0x1e456586a10d06 0x182c3158568823f 0x199462c82410aae 0x1de41be846f1996) (w 0x109c08e83790e9e 0x1cd439c873d0e4a 0xccc062801f004a 0xc745da896301fa))) (q (q (w 0x47c22383530086 0x102c3b88acb0146 0x3fc03c86a10d06 0x34da08ec0ef014e) (w 0x15f42138d71038e 0x2b7417c86b10cb6 0x111c021831d023a 0x1dc456580a3023e)) (q (w 0x1e435086830816 0x47607780a701fe 0xfb456e89711279 0x5bc012853301fa) (w 0x35c4212873d0222 0x2d045e0846519ae 0x28c08e8525197e 0x10c18e84430842))))))) (q (q (q (q (q (q (w 0x3fc0538acb088e 0x1a0c077840b0ee2 0x1e3a08ec0790d42 0x42c54780670696) (w 0xd2c41241c78332 0x3fc4b180a1038e 0x3e43c48d36838f 0x71c1beca5b05f2)) (q (w 0x71e021831d138e 0x71c2928e0f0a65 0xe84199833106e2 0x108408e87d30856) (w 0x1a0c20584470886 0x3bc0538acb0d42 0xd6c399411d80f2 0x37c06780db0ee2))) (q (q (w 0x102c05b842b0662 0xc741be868300f2 0xe8456584470086 0x1a0c350840b0856) (w 0x71e03c80b70fa6 0x71c1e08c8d0e65 0x2dc215833106e2 0x102c0538447023a)) (q (w 0x476350868301de 0xd7445c8359023d 0x1ffc4d28cd700ea 0x10844b18027018a) (w 0x111c021831d0886 0x3fc35086830816 0x22ba03acacb0146 0x9c6e941c78696)))) (q (q (q (w 0x71c2e183850e4e 0x197435886ef0786 0xc7403a8add05f2 0x1a0c20584470086) (w 0x2b2c051811d0d42 0x1d603c80ef014e 0xc5c1628ccf1335 0x19740ae8567011e)) (q (w 0x2b7417c811707e6 0x3f439f877d18ee 0x26445e087591b12 0x9429987c70776) (w 0x335c6b8842502de 0x2d041e084970916 0x28c03a8525197e 0xc745da84430842))) (q (q (w 0x1a0c20584470086 0x3bc0538acb0d42 0x1d608e80ff00f2 0xc7434184911209) (w 0x3e43938c58811f 0xce404786c305f2 0x111c021831d038e 0x10ac1d0840b0d42)) (q (w 0x1a0c20580750fa6 0x1e407780a71596 0x129c3cb4075823a 0x1a54628408f8ffe) (w 0x22b445c8ac1115e 0x1c9c6c48339135e 0x1ac43778c590786 0x2b7417c80f90d52))))) (q (q (q (q (w 0xc74221808f14b6 0x1a8420584470086 0xe8424480791596 0x23c65f87fe811f) (w 0x33c06f87d30856 0x47403a80b701b6 0x1e4077840b014e 0x30407940758d06)) (q (w 0x5b408f8491070a 0x109c223831d0d56 0x1a84205842b0146 0x23e03c8acb0d06) (w 0xab407ecbef0fcd 0x1a84205844706a6 0x29e03a80ef014e 0x111c4a883c3011d))) (q (q (w 0x23e35080790816 0x1d405382ad0fb9 0x6d4255407581de 0x36cc5ae826110ae) (w 0xdcc6c2834d1636 0x23941f1874110c2 0x15242a587170f0e 0x119c05c80c1113a)) (q (w 0x1fdc0ca81490faa 0x110c21083550afa 0x13c427684d91096 0x13d440a84e310aa) (w 0x122421580b700ea 0x1a8403c80ef084e 0x3302053c6830816 0x213a05cc8551b0a)))) (q (q (q (w 0x3312053c075014e 0x2e9c42f892f0aa6 0x11341bb885907de 0xa1432d8d9d14aa) (w 0x19c348884d0142 0x2a3c43087b300a6 0x2dc13d8ce10216 0x212c35080ef0816)) (q (w 0x281419584f109da 0x21540cc884f0662 0x1e427a881509c6 0x2c7a08bc0a700ea) (w 0x1bac0dd8e110ed2 0x1844c282f316ca 0x52406c80cd109a 0x122435584a70fee))) (q (q (w 0xfbc6c2854c823b 0x2846ce837707c6 0x1ecc0298067109a 0x212c670810b151e) (w 0x47e42a8199109e 0x5265ae8a851a95 0x1c3432b8ba710b2 0xddc1f1854d1b0a)) (q (w 0x212c371865b0076 0xcb4199807510aa 0x1a8403c844d0662 0x172c6e5403b8816) (w 0x95c13686310f02 0x33ec1f187b3013e 0x22d442f86e5042e 0x2134033802f0066)))))) (q (q (q (q (q (w 0x113401d80a10156 0x4c408f8d1d167a 0x122408e88610ec2 0xcc43b781170fa6) (w 0x92c4278a05065a 0x3bc20584210332 0x136442586a10d06 0x138c42a84f109da)) (q (w 0x1d403c84f5102a 0x3bc6fa80a70656 0x19744ba403b80ea 0x94152856705e6) (w 0x2cf46b881db10ae 0x1d442587891636 0x28c21384470086 0x1a0c350840b0856))) (q (q (w 0x3fc03c803b1596 0x165a053c075109e 0x332c33285fb0aa6 0xe740ed8ca70d62) (w 0xd3442583791636 0x142470440ab888e 0x2dfc05c411789fe 0xe641d2839d022e)) (q (w 0x2ac69f8381123a 0x1db43c3819506f6 0x227440a88550e46 0x40406080bf0206) (w 0x29c3ea89ff035a 0x23c051848910c2 0x110c210842b084e 0x10c5da80751096)))) (q (q (q (w 0x1a84341840b088e 0x1e4077803b1596 0x111c59e8a04811f 0x23c03a86a10816) (w 0xe745f9403b8076 0x2dc063800d134a 0x1a0c20583550856 0x13d4271803b0d42)) (q (w 0x1d607f807909da 0x1c343eb8d9f0fd9 0x152c3f7837900b6 0x654251839d0e56) (w 0x2f1c60f800d0e36 0x2f406380c913fe 0xe5c1aa842b0186 0xa2435086830816))) (q (q (w 0x13d427184d90076 0x119c244807909da 0x3603a84210886 0x19dc43c85b31111) (w 0xd4c02dc87314aa 0x342134075869a 0x1112006c6830816 0x1ffc40e810b00ce)) (q (w 0x2dc06389a5151e 0x1a0c205842b011f 0x13d427184d90076 0x3603c800d0912) (w 0x2dc06389a50215 0x102c00684268147 0xaa401d400d8d06 0x10ac06187d7014f))))) (q (q (q (q (w 0x2ae01d86830816 0xfd42a6400d801a 0x280c10840b98e1a 0x29ec70880c396ca) (w 0x2612077c24b0ff2 0x21cc3cf892905e6 0x379c6a589bf019a 0x38142a683e31846)) (q (w 0x21e43fc8a7b0e1e 0x1b0425382a901de 0x1e437186a10816 0x1094244832b0076) (w 0x21ea077c1990496 0x2d9404441018e1a 0xddc029810b1a3a 0x15341f183f50802))) (q (q (w 0x6641258e110202 0x1d603a887110f2 0x1baa044c34d1bfd 0x197402081d1047a) (w 0x21cc2fe8d070b0a 0x1b8c044844d0292 0x136403a41038c52 0x4c405389ef0206)) (q (w 0x108419880ef0ec2 0xec14486a10816 0x1d1c244832b09c6 0x13c427683a10eb2) (w 0x92c006831b00f2 0x21a203ac4d90332 0x29c43440ef8552 0xaa440b407580ea)))) (q (q (q (w 0x1d403c84f50076 0x21a42af81ce80eb 0xb24332816d13d2 0x1f4c14582cd05aa) (w 0x1a0c20586ab155a 0xc6c01d80790d42 0x153438687a0814f 0x59a081c19915e6)) (q (w 0x1e84708811b16ca 0xcac08184c5161e 0x1ea2081c199151e 0x2a3c081890f0566) (w 0x79c3c041038332 0x201c4078e11116a 0x19c19581031022 0x1f0c0a48c168207))) (q (q (w 0x18a432b83ef174e 0x11341bb83e30206 0x69c6708d9d00a6 0x2dc05e80c70146) (w 0x1b8c350840b0fa6 0x3fc18d803b00f2 0xcb419981990496 0x136419683850662)) (q (w 0x29c18d84f509c6 0x13b4278800d00ea 0x356c047410380f2 0x40c45c87d3018e) (w 0x138c26c803b014e 0x1e427884ed09ea 0x205a047c075001a 0xec03c8aad059a)))))))) (q (q (q (q (q (q (q (w 0x1534386882c814f 0xddc3d883e307de 0x36743c2805300d2 0x1f4c05e80c70146) (w 0x2074417831b0076 0x29c3e980c7134a 0x136401d8075011e 0x1e427684f509c6)) (q (w 0x11cc01d400d801a 0x3603c84e3001a 0x2a5203ac6050c61 0x21ca006c03b001a) (w 0xd4c434408f83b6 0x23e17982a5011e 0x31641ce837910d1 0x37140858053011e))) (q (q (w 0x32402187270552 0x111c05b80bd018e 0x1a0c2058acb0856 0x3401d80790d42) (w 0xe52047c0ff000a 0x56c40240a38b66 0x335c4b1872702a6 0x2f406380c90086)) (q (w 0x2b2c2158447016e 0x1a0c20584430842 0x3401d80790d42 0x2ac04780ff000a) (w 0x102c0448a7a811f 0x111c1548869084a 0x3401d86a10816 0x1a44545408f811e)))) (q (q (q (w 0x29e62a85b50bc6 0x11d2055c7490ee5 0x196c62c866102ae 0x109c19687710642) (w 0x111c02181a7017a 0x102c34184290d42 0x111c0218ca301de 0x1400680791596)) (q (w 0x1a0c21486a11422 0x3601d808f0816 0x21d201dc39d06e5 0x23e2021c7e9055a) (w 0x16f40e681db0b02 0x2e6447740798b7e 0xa8a047c1af037e 0x1704332807904ea))) (q (q (w 0x3434185bf0816 0x664087400d8d42 0x326542859080f3 0x267a081c3071999) (w 0x45e14f81f50446 0x7f208dc191151d 0x6ec516411d9b02 0x54e30a8590823f)) (q (w 0x55e10889f70605 0x33920aec18f1425 0x186c324416789ca 0x5b64e686d504d2) (w 0x15c20e3c70d18a9 0x8420e7c5e30b6a 0x28b4108423d8492 0x95e1d783468493))))) (q (q (q (q (w 0x273443f8ad10491 0x9260fd81ff0486 0x9ee03380610f41 0x15d4145c8410ae1) (w 0x36c50d82928567 0x9260df82488593 0x15d42b880351081 0x2540a08168806b)) (q (w 0x364a0a0c26700fe 0x19744b441698ba6 0xc0e57189cc85ab 0xca20b6c3f502d9) (w 0x9240e7806700c2 0x9260df88a30b6a 0xc8625884c11c11 0x249c1eb84f90239))) (q (q (w 0x76c52a80a30506 0x1d612d80748147 0x1e3a08ec3530a41 0x18741b5433980c2) (w 0x352c37982a486ab 0x63c1f9435b83b6 0xdee540832486bb 0x25e21bec19105dd)) (q (w 0xfec2a843818c06 0x6c60d88978872b 0x2d0c1cbc7491ae9 0x6ec13681f4873b) (w 0xa921e0c0690f02 0x76c6a5814904a2 0xa0c536892687e7 0x99c1084401853e)))) (q (q (q (w 0x19b4666442b84da 0x71c33781ce888b 0xbe44d7444d8d22 0x12461f6837688cb) (w 0x1b6a251c6a51229 0x13346ca44ab93b6 0x14863528b7a898b 0x1ad437f83db16a9)) (q (w 0xc6e18d865a8aaf 0xb522afc6a71a0d 0x1bbc37686050c06 0x187c2c842d585f6) (w 0x15f612387828ad3 0x23b2064c0c90b25 0x2232315c8f30b42 0xd1c1d483af1106))) (q (q (w 0x15640e7856f0382 0x21c443985e30d22 0x16b42d585a510f2 0x17ac29b46318b32) (w 0x15a229bc6111992 0x21a22b4c211141a 0x18c600684210c62 0x3432bc5ab10d1)) (q (w 0x21cc2d288688cb7 0x6fc2b885590cc3 0x166432d88710bc6 0x18c4332c695001a) (w 0x21e42d688688c63 0x18c600686310d87 0x191a391c1bb1371 0xea4378861504d2)))))) (q (q (q (q (q (w 0x15bc0e08347075e 0x1fe42ac811f039e 0x21a42d28a4710e6 0x16642108da50bc6) (w 0x1a444248631001a 0x34361865b10e2 0x21c42ce896a8cb7 0x1996332865a8d87)) (q (w 0x15642b886d30269 0x16844388873037e 0x1a5433288790b4e 0x342cc86310cb6) (w 0x196e2f582108c63 0x121a332c26b14c9 0x48e33586670246 0x3322333cab10421))) (q (q (w 0x1bc64ed82e90c32 0x19bc35c8be10421 0x1cae3118a368e4b 0xe02399cb650ee9) (w 0x2d9433343818c0a 0x226a333c6df0be2 0x155c39543ad875a 0x1cae15a82ea8aaf)) (q (w 0x113a1d6c3ad0dad 0x17d64ed82110bea 0x312a39ac19b0215 0x33c451e47398bfe) (w 0x121420f473d8612 0x37440c40b38166 0x1d062868d20890b 0x36ba3a7c27d1a01)))) (q (q (q (w 0x1c2401b476188ba 0x1da63868b7c806f 0x27a23b6c69d12a1 0x1a440e747718cfe) (w 0x1de618f8b4c839f 0x294a3bec6a71a11 0x1a8c6e847858d16 0x1e263438a9c8f0f)) (q (w 0x31020abca1b02ad 0x1c1c6fb47978d16 0x1bc638386f08f87 0x2ada3e3c6891855) (w 0x14142e847d38d4e 0x5600a80848ba3 0x5a2042c2050e41 0x16ec2e741698b76))) (q (q (w 0x836351820c8b9f 0x2e72390c5bd0e71 0x1a342e147398ce6 0x28e2d980a28b87) (w 0x31620b6c70d02d9 0x1b9c3724819863a 0x16e635385b88dcb 0x2a0a333c6910ccd)) (q (w 0xcdc53b46e78d02 0x2e0c0078c2c866f 0x1b7c33c843f0ada 0x1a5426582970ce6) (w 0x15b617380e90526 0x9223bec59f0ef9 0x11842e842498d22 0x561c780148ba3))))) (q (q (q (q (w 0x2062420c0cd15e5 0x276c33348199766 0x1b9e2d386e68ccf 0x2e3243fc33114f1) (w 0x32fc404488387d2 0x1ae432d488d91c2 0x225e4ed86db089e 0xa9a44ec4f508c9)) (q (w 0x142c19d48b58ce6 0x23965b989588677 0x37aa307cdc70c1d 0x141c27e88950032) (w 0x23ee33b82a0912b 0x16643c182510ee9 0x1c1c29b4905801a 0x13e44f985688a6f))) (q (q (w 0x23dc2ce8900922b 0x24a64af88e0923b 0x17ec15382f30ddd 0xd342c985950cee) (w 0x18c22cac4e313aa 0x3459c893b8552 0x256622180a2927b 0x213a391c7231069)) (q (w 0x25644adc8590b4a 0x37ea49dc93b001a 0x1f0c66483db08fe 0x257e5f1870717b6) (w 0x33241ed847f1789 0x257c2ce8bdb0f86 0x2474685870717c6 0x1a5413e8bef0ab6)))) (q (q (q (w 0x1f942ce87e68f87 0x24ec3e1800c92bf 0x258e5f7893a8f87 0x2944446859d100d) (w 0x18c465f82ad12be 0x1f0c49d800d1252 0xc0c09a47c392c6 0x842181c93b0f86)) (q (w 0x1f0e34a89cd16e2 0x22362d5859d1161 0x223445785a511d9 0x24ec0068bef111b) (w 0x6400983289253 0x2aec0b68963802e 0x73c25884c10cde 0x1c3449481bf089a))) (q (q (w 0x18aa0b6c93b0606 0x2fbc49e41cf9656 0x73e006816d039e 0xc0e0ed899f0801) (w 0x2162200c2510291 0x522226c85f0b42 0x342cc89050606 0x342cc8559023e)) (q (w 0x11320a4c1cf02da 0x5b400681490552 0x6a414f41498c62 0x1b4c36a87c303a6) (w 0xb9413e81bf0ae6 0x1a0c2058a2f026a 0x340a481cf0b32 0x5260e781491c26))))))) (q (q (q (q (q (q (w 0x22c20b6c0610645 0x27c20d4c8b70b42 0x226422041cf8912 0xe0a205c6930d6a) (w 0x39c0a7438385ee 0x91410840e780da 0x18c6154886a8c57 0x1b4e25a84c71c05)) (q (w 0x31ec36ac2ab1091 0x15640e08a389133 0x17ec49382a6920b 0x197c49086e905e6) (w 0x22222cac4e30b2a 0x352a444c329064a 0x2cdc4d944018802 0x2d4a494c6730cf2))) (q (q (w 0x267c419493b80be 0x226463d87d69067 0x24f62d9885e9133 0x12ae34984cb0955) (w 0x18ba4b4c34d06e9 0x64191496b8b5a 0xcfe1a2833f002e 0x2fd400c8327087d)) (q (w 0x16524b8c0170026 0x16cc2cac6a503b6 0xe6e1cd83749323 0x38224cdc1791029) (w 0xbaa4d2c4b5098e 0xb404b49b98572 0x2c724dfc3490062 0x365a4e4c71d01f6)))) (q (q (q (w 0x127c4bc49d18326 0x27ce54d844693d3 0x280e43e84f5102d 0x27ce49089f30ddd) (w 0x281e06880e110cd 0x1b7c4988a6b05d5 0x10041918c2d00c2 0xa0c65d8a4b136a)) (q (w 0x29544d582a50ce6 0x76c23184bd0d26 0x29ac1394931921a 0x11cc498889884e7) (w 0x284449888549423 0x1ec04b49319132 0xc9c19189b4812f 0xfec00b80130032))) (q (q (w 0x12f42a88b250132 0x24c2508c70d08c6 0xd244da493192b2 0x24c4154885092b3) (w 0x524498886b0292 0x28be2058834945b 0x10ec13c80d102d9 0x1da0b6c4371976)) (q (w 0xadc33d40778092 0x564205855b05d6 0x1f6428d84b5082e 0x192215bc6b50d26) (w 0xada175c5eb0446 0x12d430c86db0956 0x1ad4349851b146e 0xbae1e782ea856f))))) (q (q (q (q (w 0x315405386b7067d 0x12ae6868b64814f 0x110444d83b10279 0xada220c6b50d26) (w 0xbac4e242b7933e 0x3342175c6171992 0x2a7c554451b89fa 0x226e15488548bd7)) (q (w 0x28de4758e1510de 0x47c27c8cff0421 0x16d42f1866f0d72 0x1f9c3be87dc8d73) (w 0x10e42f48970948f 0x151a21cc0990d26 0x2de4291c52307f6 0x28440cc8099145e))) (q (q (w 0x2d524b8c4bd08c6 0x102c4cf8c3509fa 0x25c425e87f11832 0xaac68749718886) (w 0x1f6a529c971149f 0x38c21c4a65855a 0x2dd221cc4bd08c6 0x28440cc80990a46)) (q (w 0x21ca291c4bd08c6 0x16cc2fd8a6d8efa 0x1f5a3b4c7690c92 0x110c2918a798daa) (w 0x298402d45238dc6 0xa443cf81f50092 0x74c1a4843f01ae 0x16e43480f51a4a)))) (q (q (q (w 0x2d94148c9850f3d 0x121c0938d2514c3 0x1b6c02d881709fe 0x1a4c1c586b7082e) (w 0x34343e182690c52 0xfec3b4405b897a 0x1f5c02d8b750bd2 0x9a4438843910d2)) (q (w 0x12f42918d0d0f86 0x2604586887c80b7 0x257227fc4bd08c6 0x13fc52787f105d6) (w 0xd22175c4bd0d26 0x38c62986791646 0x13fe25e8463126a 0x1de1f0807706dd))) (q (q (w 0x1c0c05c81a3049e 0xe3c1c385070676 0x34343e1861b07ea 0x16e42388b1c8173) (w 0x1e943ce875901e6 0xcd4197860d0f36 0xd4c2b18cb91266 0x1fc448086810aaa)) (q (w 0x23dc48588a51176 0x172c2cc85b30172 0x9a430d86490c96 0x18a422187c3046a) (w 0x34341fa83b90d42 0x12f41758aa309fe 0x19c40b640b9870e 0x9a46b681d30db6)))))) (q (q (q (q (q (w 0x2562079c693040a 0x5b625e86931976 0x19c433c8ccd1931 0x28c43980f302da) (w 0x110c2318a11033a 0x21c443484bd0d26 0x1da079c38714f2 0x1de1c783870106)) (q (w 0x1102041c6b9014d 0x29e25e846301c6 0x26e20d1c3271369 0x105c67b89351496) (w 0x118c34984bd12ba 0x1f449a872a85d7 0x151c0ce83d119f2 0xcbe2838463164a))) (q (q (w 0x6a219dc4bd145d 0x1cac15041a991fa 0x29c494844101ba 0x1a4c205895d08c6) (w 0x35b42ab43e1897a 0x257420581450e56 0x1f0a0a2c4bd0d26 0x2e5440944719a1a)) (q (w 0x132c36988130a32 0xc7418f84468b73 0xc7e07189de863b 0x128e533865f0945) (w 0x272230dc0e3087d 0x3362325cb1d01f2 0x1e9a1dbc4cb076e 0x26fc02e843f0832)))) (q (q (q (w 0x1fc038806d013a 0x3746cb826b0136 0x204c41887cd0996 0x2ecc485407f8d26) (w 0x9ae5a8885e8137 0x1ae606e819b076d 0x2b4c0e68aeb1241 0x1da627186d38fa6)) (q (w 0x182e37482410c15 0xd4c3318b430891 0x123c29847a595a6 0x248456948a589b6) (w 0x1d1c3bb84ac91fb 0x12b656987a50822 0x16e62dc840b1c2d 0x1dde4c886d310e5))) (q (q (w 0x10443a487870ee5 0x2ecc56987a50cbe 0x1e1e4c888268e93 0x1e1c67089910f89) (w 0x16e638385b88f0f 0x218c383840b056d 0x24a6521884e856f 0x1ffc4acc0dd19c1)) (q (w 0x25dc4e747bb8f76 0x3543cf49b590be 0x1fe406e811b05de 0x33843f9411b902e) (w 0x20404649b98f5e 0x65c0348a4915fe 0x28c42c408d8c8e 0x18a43bb89368c8f))))) (q (q (q (q (w 0x26fe0518900926f 0x24de3fc84cb126d 0x38406881d90035 0x1fcc3d789b90782) (w 0x1ddc29b887c8783 0x1b04256887910e6 0x21ca3bbc6a10292 0xe143a680a30f4a)) (q (w 0x1ddc247887510f2 0x14cc2988d4507ca 0x14350844318d6 0x264442c477781fe) (w 0x149422182b70e92 0x252c56e89be9393 0x23b419a85670cba 0x1dcc3a6864b0f4a))) (q (q (w 0x14221808f070a 0x23b2047c1af01fe 0x23c329868115a6 0x28cc444408f8d42) (w 0x23c329c5b3121a 0x273c52e8a2504d2 0x27240718d2504fa 0x3fc00286a10d26)) (q (w 0xf946a287770552 0x54429884890a66 0x2b7448c82b6811f 0x52422186c1095a) (w 0x259c0a884890a4a 0x524047848f08de 0x14cc3bb82a90d42 0x2fbc2db408f8a62)))) (q (q (q (w 0x1a413381d303fa 0x52442f87c9136a 0x1d343d28858856f 0x110c42d83850146) (w 0x1e92237c0ff000a 0x20a441383850e9a 0x9a40e986530f02 0x38c4e78d25040a)) (q (w 0x11be07f800508de 0x42c03f8537182d 0x2b4c4b385c50f0e 0x5242378411091e) (w 0xfb415b808f01fe 0x35141f183eb07ca 0xaa435085330a62 0x37466f407f8eee))) (q (q (w 0x5f43fc87b5011f 0xade03f816f02ea 0xbcc1a6898310f9 0x7644c2893b128e) (w 0x338407080d10f3e 0x11be0c388170f6a 0x46c15b86a100fe 0xade03f816f056e)) (q (w 0x2054247cce10f65 0x259c4dc84ad8ada 0x5fc0c4818f0552 0x1fe0a4807f056e) (w 0xd2a15bcc6b10f1 0x31ac329c85f12ee 0x236138808c8f0f 0x14c424486d31b15))))))))) (q (q (q (q (q (q (q (q (w 0x1b0431482490c8e 0x1e1c154855d0886 0x1fc0a487770552 0x157436089368493) (w 0x1fc124817f02ea 0x5fc43c46478292 0x2d1a323c6470492 0x1fe426580dd0112)) (q (w 0x5fc0ba864707d6 0x1fc12486a10d26 0x5bc237811a8113 0x46e04482490d42) (w 0xaa44b384ad0781 0x22408d8189031e 0x1fe0a4807f0492 0x1a04457408990d2))) (q (q (w 0xbec58c83168237 0x207417985551756 0x22940d788b11176 0x29544a58781054a) (w 0x74c3ff82c514ba 0x264c13e8205046a 0x213c4b789cf0ada 0x143498149115e)) (q (w 0x46c04482a901fe 0xd2a08dc6a100fe 0xaa408d884f12de 0x22603f81490112) (w 0x6240c787bb1039 0x1fc044886902fe 0x16f43be88f880ff 0x16ec2de888e8113)))) (q (q (q (w 0x205407189ce8237 0x1d6411f8c328493 0xbee044877d1552 0xddc1b980210679) (w 0x13643838de0867b 0x76c536446f89ca 0xc2451e82a50bf6 0x21f435a8871102e)) (q (w 0x1fc27284e309b2 0x37541cb8d10895b 0x2aa42aa860106ee 0xe5e1f583530efa) (w 0xe5c3e281970e79 0x136407f80050112 0x191e15484ac8113 0x1c1c5ca8bdb1029))) (q (q (w 0x92413e80848da7 0x33ec0444085902a 0x28f415285fb03b6 0x136459a88570612) (w 0x12b458584e504d6 0x191c04286d30d6a 0x22603f84d909ca 0x26fc17d85551ba9)) (q (w 0x1422186290146 0x19cc666424981fe 0x1ccc52a82a5040a 0x14d4480848903b6) (w 0x244438983eb072e 0x242c47b86810492 0x1a4c22180891a56 0x138c07f80050a4a))))) (q (q (q (q (w 0x22603f84db09c2 0xe8419e87671ae9 0xaa4042424986e6 0x1fc27284d9102e) (w 0x1b4c1548de0810b 0xa0c67a426b8e0e 0xa844ce81db1482 0xc2451e82a511f6)) (q (w 0x1a4c35a808504d6 0x21603f84e509b2 0x1f32124c2490a69 0x9241f183ed011a) (w 0x178c05189bf06a6 0x3fc00281490b6a 0x34ac271890b0aba 0xd4c68f408d8886))) (q (q (w 0xfac488426b869a 0x140a4808d0492 0x9ac485855d01fe 0x1fc044808509c6) (w 0xd4c60082fa8113 0x18a43838cd1104e 0xc2c0a0408d8d6a 0x132c06e83b713a2)) (q (w 0x3fc4048c170f8a 0xd6c5ca41418d6a 0x12b440b846f0e7a 0x5bc03f84e509b2) (w 0x2912124c6b50112 0x17cc133862104a6 0x1ae403482e913b6 0x20940468bd90fe6)))) (q (q (q (w 0x1ad407f80050a4a 0x15ec39e408d8312 0x25240a0425389b2 0x136404685b904a6) (w 0x139426d84e109c6 0x62435a852b02de 0x337c5ec408d831e 0x63c1e080dd02de)) (q (w 0x2341e084ef0312 0x13641248189031e 0x236044807f09ca 0x50603f84e310fa) (w 0x63c40989590f99 0x23469581410312 0x22403f84e30886 0x22404288ba8113))) (q (q (w 0x1f6a03fc07f09c6 0x1f5a042c0d7130a 0x236154808980fe 0x156c5208b2f1a15) (w 0x27320a0c6b50d26 0x92613e82e51102 0x6dc0ed899f053d 0x92409a8a0b0282)) (q (w 0x50613e8d250d26 0x1a843a4849f0a61 0x273c06b87da84a7 0x3494152899d03b2) (w 0x2a1c167831684d7 0x18242998d4504be 0x35dc49086ef122e 0x2ed4129826b05e6)))))) (q (q (q (q (q (w 0x1f3c04487e9000a 0x1f540a087f10ada 0x1f9a129c07f011a 0x1fc43f682531322) (w 0x1fc04687d50282 0x94c29080fc84a7 0x2343ea81410fe2 0x31ec044408d80fe)) (q (w 0x21446340fd80fe 0x1f4418480fd1a4a 0x23427184e50fe2 0x3f2042c07f0d82) (w 0x2140c487cf0ada 0x2262042c07f0112 0x156c685407f80fe 0xa5c09a86db085e))) (q (q (w 0x1a4c5db827d0492 0x17dc40b40898d6a 0x1b74434408d81ea 0xab403f8085011a) (w 0x35c148408d810a 0x205c6928a770612 0x138c27282ad10fa 0x236042807f011a)) (q (w 0x21ca07acb651309 0xab403f8bef011a 0x16843f6407f810a 0x167443840858fce) (w 0x195c438408d90e6 0x506330807e81fb 0x1fc2cc859510f9 0x1fa0a0c1410a6e)))) (q (q (q (w 0xaa44ad4253911a 0x7da0a0c14100fe 0x273427c829183a6 0x5040df813505be) (w 0x28c03f859904a6 0x168443941418886 0x2b4076425390f2 0x5040d4807e815b)) (q (w 0x21e42d3887081db 0x504594807e859f 0x26144cf84008617 0x15641eb811f06d6) (w 0x3b41858d4b16ba 0x110c03f85990282 0x2b7427a8c4680ff 0x50603f886e81db))) (q (q (w 0x29c1d681450aa1 0x1a4c35a87090882 0x105c28840a7897a 0xc2e4b987f0828b) (w 0x3694079852312e1 0xe1c21c435b80fe 0x1fc6d2835b09fe 0x21f21adc1410fae)) (q (w 0x29c1cbc869023a 0x118c1ad887910e2 0x294a1adc7d70282 0x1fc6d280f30a46) (w 0x21c182825481e7 0x21f4589805b102e 0x3cc23882690112 0x1df455485fb039a))))) (q (q (q (q (w 0x1fc6d2862910d2 0x21c41ad8141097a 0x21e14486d480b7 0x257404382491091) (w 0x1fc43784bd0d26 0x16c4388879072e 0x7343c0405b86b6 0x22b40768aa91046)) (q (w 0x215407189cf040a 0x237c51b807f0552 0x1fc02d87e300fe 0x20c408e881c810f) (w 0x2e44b84089905a 0x3ac3ed40b98e1a 0x20746248aa881e7 0x95617982f9104a))) (q (q (w 0x313c2f484ff109d 0x3b456e82a90d52 0x5b21adc4bd0d26 0xfec00c8013165e) (w 0x23f426c854707ea 0x1c3425e8099103a 0xd6c508819908c6 0x66402d825500b6)) (q (w 0x3b43ee416d9422 0x316c255826a84ab 0x1c3425e82550fa2 0x21c02d80b902da) (w 0x218c18589de82db 0x118c05382a90d26 0x5b4043805b0292 0x33242fd8a46814f)))) (q (q (q (w 0x1f943f887090816 0x29e04384bd014e 0x3b644e80ed116d 0x1843c8811d0f51) (w 0x1e4550811301a2 0x118c37180890332 0x34419c408981da 0x66403c8aa10226)) (q (w 0x22bc25184f5104a 0x226231808911e6 0x1f943f685fd148d 0x16c0b680a70112) (w 0x16e02d82ad010e 0x20e25e8083038d 0x504043c33b10f9 0x226154807f1b72))) (q (q (w 0xcbc175833f18a5 0x1a4c4ae870908c6 0x29e50b85f1097a 0x38400b833f0345) (w 0x29c19782eb01a2 0x1a4c4ae870908c6 0x285c2f885ef097a 0x3b66d28082814f)) (q (w 0x21a41a98de510f1 0x1fc02d80ed0d42 0x4760a0808905e6 0x1bac32e855f10d1) (w 0x3b435088790bfa 0x50408e807f00b6 0x20a044c2a90112 0x175c57740838e1a))))))) (q (q (q (q (q (q (w 0x35543a382610eb2 0x298c2c2804103a2 0x21dc35083530796 0x3b617b82f50bfa) (w 0x6a42d280831159 0x5b646b855e823b 0x1f8c42a80e3138d 0x16c08e80890aba)) (q (w 0x36e404341a380fe 0xcdc424408780fe 0x128c26c8a030332 0x21c371887910d2) (w 0x20c03f811d0112 0x218a043c05b0346 0x118c349830b1072 0x5b62fe816c83a3))) (q (q (w 0x25bc0df87f51269 0x16fc0764255909e 0x194c0b685fd0abe 0x21c05381d104aa) (w 0x22400286930292 0x20c25e807f023a 0x1f42043c05b0346 0x1fc425184f501ea)) (q (w 0x35c17282490fb6 0x1f741a58d25026a 0x20c04387ed0faa 0x1fc08e80890346) (w 0xab40a0408780b6 0x21f412481348113 0x16c04382ab1092 0xb94530881681db)))) (q (q (q (w 0x349409a84f501ae 0x21e442484a30696 0x21a415580890106 0xab402d808701da) (w 0x20e439805b810e 0x20a043c70907c1 0x31941c440838552 0x26dc62986790682)) (q (w 0x2164071893509fe 0x1f9c23184bd0106 0x22602d807f11c2 0x6fc49a867914b9) (w 0x1f9c044808310b2 0x1fc02d88e1097a 0x16c15688728107 0x2fbc42a405b8106))) (q (q (w 0x16c03f81410552 0x1b8c05c80868107 0x1fc516808301fe 0x11c2043c05b1132) (w 0x2fbc02d40898416 0x76c6de4087810e 0x226405389308173 0x20c043805b00fe)) (q (w 0x249c12381f880ff 0xc8c5068211158e 0x1fa041c28104fe 0x19ea053c0870696) (w 0x1b8404185710da2 0x15642d8811f037e 0x24140538431026a 0x1fc2d886930dc2))))) (q (q (q (q (w 0x1eba02dc05b010e 0xb5203fc189031e 0xf5c31140839352 0x22d422d824d0b1a) (w 0x21e38087030ce2 0x29e2d483311811 0x21d2076c47d099d 0x2fbc42d40f58552)) (q (w 0xfac08d40f581ea 0x3d447c411b9206 0x4766e482a481eb 0x36c40e6869f0b0d) (w 0x211c1a685bf0b7a 0x3ac57041418a06 0x5c009878c8347 0x33f43358ccd0982))) (q (q (w 0x2d5435a8d6115d2 0x2d541eb83070a06 0x2b542818c3f0e12 0x7e63cb885a83a3) (w 0xa9415183070889 0x35cc477420b8d6a 0x7342c08a7d0b42 0x1a7c2df85bd0416)) (q (w 0x91e0bf88748417 0x91c26c8bfb0415 0x310a105c5171052 0x1bd448182a50d3e) (w 0x16fc2de820b0e0e 0x91e08d88b28417 0x216a124c9030b42 0x82c1248bdb0552)))) (q (q (q (w 0x742105c90b10ea 0x242c10588e308c2 0x506230814083a3 0x11646d8834d0121) (w 0x24634f85bf0b7a 0x1264462883d03f1 0x16ec0bf85310912 0x145c41488750b82)) (q (w 0x238c483809109b2 0x1a243ae40918282 0x24422f88c50932 0x744483814111c6) (w 0x235448580f50086 0xe3c1ec812c8123 0x13ac414837f1b92 0x115422d846111c6))) (q (q (w 0xa1433c82a509b2 0x1b8c04d82a10506 0x16f42e08a0f0d3a 0x136437740f58d3a) (w 0x4b61528db105e6 0x10a0a0c41d18c1 0x10e46a809101ea 0x1aa048c40908b5)) (q (w 0xe8c2ee41d1874e 0xef4331844683f3 0x2b0c68e420b985e 0x1c24609424983b2) (w 0xe3c04c840684ab 0xab443540998716 0x16c16ac7df04d7 0xab43f042eb8292)))))) (q (q (q (q (q (w 0xbac67e830b90da 0xbae258854b0332 0x18f40e98bcf03ed 0x1f0c36b85cb0c82) (w 0xaa44298d0d0d2a 0x22ac46885ab0662 0x101c0e38cfd10da 0x1adc1c5838f0342)) (q (w 0x524258854b0a8e 0x524185432f8d06 0x2f0a185c32f19fa 0xaa4428808915c6) (w 0x68404c840710d6 0x152c35b838b071e 0x22618584b10a8e 0x21b204cc09905a9))) (q (q (w 0x4a216ac86b00b6 0x336c429848705be 0x12c435b805b082e 0xcbc15687de865f) (w 0xb5435b873b0db6 0x12c42a582eb0112 0x1f7a175c30b19fa 0x2b4243432f8556)) (q (w 0x1a4c20b8cdb1976 0x67c1758289065e 0x151c35b80890132 0x22618584b10a96) (w 0x266428814910a5 0x2b602d81490f25 0x23720cfc331175d 0x52439642eb8d3a)))) (q (q (q (w 0x5c1b6430b97ca 0x13ec044432f879a 0x1a0c3428850866f 0x2d644bf86d68673) (w 0x1b3432786ce8677 0x139c30186ee8683 0x51625b814486b7 0x163a1cbc5a318f1)) (q (w 0x1e421d3c61d06c2 0x228c0df874f1a36 0xeb62cc8bef111a 0xb1e16882c71a81) (w 0xade43482b710dd 0xaa44278c6b10bd 0xc3428182b71136 0x36c40b7816109b2))) (q (q (w 0x13e40f9827d0226 0xa8c14182a5048a 0x58c1ee808a83e7 0x14422881f28117) (w 0x22c3c580611a36 0x91415182830856 0x19c68c408b854a 0xf541b6832503e6)) (q (w 0xa943c5828508a2 0x22e04582a30506 0xa8c12282830619 0x1ad43894163854a) (w 0x2ec20f9c44f0dbe 0x338a027c85d009e 0x1dea1dbc66d0cf2 0x32b212cc25904b6))))) (q (q (q (q (w 0x1b1a12dc69b01d2 0x21b216dc34105b6 0xb5616a83c1801a 0xb141698967052d) (w 0x9446a443dd8512 0xf8610281e10eea 0x102e35786ad02d1 0x2b4a217cc2912f1)) (q (w 0x353221cc41109da 0x2222220c3870752 0x76c0fd8d1b00ce 0x16c45f4445921a) (w 0x1434704446f8292 0x16c04c449f8a26 0xe8401d409990a6 0xe8649c84f68077))) (q (q (w 0x2582255c503187d 0x12241a044ad85f2 0x31c422b44ef827a 0x13de22f841503d6) (w 0x13be195856109dd 0xd46617835106e5 0x13fe35a87071575 0x5ac1ec83df1089)) (q (w 0x7b605e81ec87bf 0x6a288c18717fd 0xf341b6452385ae 0x154650f84288a6f) (w 0x158619685d3123d 0x303a2b6c2ad0f3d 0x12fc09e4587891a 0x19fc05f85508b2b)))) (q (q (q (w 0x129c50f8ac88b53 0x154634185508b73 0x269a12dc4bf04b5 0x118422b45bf88c2) (w 0x118453245c1986a 0x175e193832508a6 0x141440d81770b81 0xe3419283930bae)) (q (w 0x21322e0c3270712 0x1aa4244898d0552 0x2acc3d089750a5e 0x1e9c389879107d6) (w 0xc9422d84d90a2e 0xe241c68d59064e 0x206c70186290726 0x17046ac817f0312))) (q (q (w 0x17061c4838d0726 0x26cc2278aa713b5 0x17f42e587a1106e 0x355c31a84890932) (w 0x1e441f585ad0a5e 0x380c22f87930e26 0x35640c68189186a 0x116c22b84d90a0a)) (q (w 0x18a43d382f91036 0xe241c683250726 0xc4e2e08313064e 0x5fc40d851708b5) (w 0x170469e8d588b83 0xe3419283930626 0x1e42189c3270712 0xbe455945c198d6)))))))) (q (q (q (q (q (q (w 0x11842e08d588baf 0xe241568c350626 0x116a189c393071a 0xc4a2e0c327064a) (w 0xc9422b845b09b2 0xe4c1c68b75064e 0xc9422b43138712 0x93431245ef864e)) (q (w 0x28ea126c5930b1e 0x302c21f45f78d56 0x187634d84890942 0x2b5a310c27d0cf5) (w 0x15b43ed46238442 0x10446ec84468adb 0x118c242813c8c7b 0x123424a8d591c06))) (q (q (w 0x148c42646418912 0x118c21b8acd097e 0xfac26d852e8c8f 0x2f1434b86471ab2) (w 0x1ab43208a3b0d96 0x1e4c33f83270646 0x2b43d085ad001a 0xe241c6831317ca)) (q (w 0x19062b687910726 0xcf41a985b1106d 0x35d434b89cb0ece 0x1b1c2978bc50ba6) (w 0x1e3419486291476 0x1e4c33f83230632 0x2b43d085ad001a 0xe241c6831317ca)))) (q (q (q (w 0x191e3c883eb0726 0x17ec3908d7d106d 0x1e3c2e6862f1b5a 0x1e14242843f0d2e) (w 0x1874250884d1c06 0xfac3238489093a 0xc9419183190652 0x343c9867f064e)) (q (w 0x2f9405687a10b5a 0xe4c1c4838d0626 0x1876320856d0f22 0x1e3c00d82d71109) (w 0x10dc09e869701ba 0x2b3442680ad0f42 0xc9c30e8d5908c6 0x16b400687930ada))) (q (q (w 0xe341898be50f22 0x190619183930712 0x122425f85230d95 0x118c566884d0c82) (w 0xc9c191861d1ab2 0x16b400687930cfe 0xc4c5f280ad0f42 0x1e441c98389071a)) (q (w 0xaa45ba45238ada 0xe4c1c4838d0c3b 0x165623185948c83 0x2e7c11d831505b5) (w 0xb6e362862f0c6a 0x8d42bb81c502ad 0x172c2e6840b178a 0x139440d82db0682))))) (q (q (q (q (w 0x14d4297813109c2 0x118c6ac84d307d6 0x1a6c56680e3087e 0x1e341948641109a) (w 0x19fc19383230632 0x1e442d6800d0f26 0x148c35587a70ada 0xc4c5f280ad0f42)) (q (w 0x2b61c98389071a 0x21320abc69b0c35 0x2b424481570c3a 0x16b400687930ada) (w 0xc9c1898be50f22 0xe4c191838d0712 0x8d6336897a815b 0x5628481990029))) (q (q (w 0x1aec35e89150b1d 0x334430885b30cde 0x7640fa42db8e16 0x22638480888627) (w 0xc5634f8bef11a5 0x200c2538c8f1155 0x236c08b81d30592 0x19c0d588bd0526)) (q (w 0x234413e8d25037a 0x1f8415488530696 0x37344554117855a 0x229c4688be311b6) (w 0x22f4467827d1146 0xc644bd87aa8633 0x246c46d431984fa 0x208417c89df0d2a)))) (q (q (q (w 0xaa442983151a56 0x2bd2270c6e3119e 0x64446d88030932 0x13844f18cd7139e) (w 0xaa442982ad0fc2 0x1eaa270c8bd119e 0x1384284c0cf01be 0xaa442982ad0fc2)) (q (w 0xaa4429827d12f6 0x1f8406f811689c3 0x45e1548853055a 0x126c4e786e711b5) (w 0x2b8c0db82c91006 0x2364468827d114e 0x1eac18c80cf1146 0x138446e8909022e))) (q (q (w 0x214c15687e1117a 0x297218cc8cf0552 0x692270c27d1c3e 0x29441b483cd00ee) (w 0x93c12888db1316 0x34ac108878b1566 0x1e0417982b50a3a 0x7640308985151e)) (q (w 0x6dc34d8297119e 0x138446e827d14ba 0x2e4203bc0e317de 0x15945d58c7716ae) (w 0x15543408ab3062e 0x34ac410817f0b3a 0x8444ce89e305e6 0x1dc3d58c5d0572)))))) (q (q (q (w 0x138446e8bef11a6 0x6bc0db88d1058a 0x1a6c692834b052e 0x233c18c80e314ba) (w 0x214c18a827d110e 0x1de15687e10552 0x1422127c0e31909 0x9f414a8293046a)) (q (w 0x74c4c388d8846b 0x129c4018a1b110a 0x236c35588ab191e 0x1d3c03381ab11a2) (w 0xb1413e8a5d117a 0x36c00541ab846a 0x33c12487aa8017 0x2b7a124c27d14ba))) (q (q (w 0x2c124810b0332 0x129c4014249846a 0x2b8c46d8a211436 0xa6446886950662) (w 0x1843d580cf1146 0xb140d588ab0492 0x9f452e8235117a 0x79c15141ab91ba)) (q (w 0xcc445e423584fa 0x92629284631286 0x38c45e8cab1155 0x159c11a82490222) (w 0x2fbc469859d0aaa 0x6bc0df88d10d02 0x1f8415488530356 0x3bc077055a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,548888),(4,77077544427631691666178181),(5,1013409432498020488),(6,6980034645),(9,119860593524869),(10,8301967165713808564359),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(20,96768164536453),(26,73753035317191154599231637),(27,1148557009375469775),(29,468425493705203782),(33,876630),(37,113260906135695),(38,126457663250575),(39,1148550411634647175),(45,16980287575),(58,4685981960860726730799),(59,139652338729025),(60,1013428674085724308),(62,1153061708313116883),(63,702640713217089569),(65,1416257952659979366083489745467263343189590047),(66,1080990364607520792),(67,9445881515600565166270),(68,9408979012007554146520),(69,8228216240207631270041),(70,126459138875456),(71,959354692097482897),(72,122060220710995),(75,62870046294216368882516103),(76,139102583685172),(77,139645896450142),(81,16175128790),(83,4612194980717128228937),(85,10884056434532395089986),(86,80273342496881),(89,117661972979867),(92,15503704245),(97,8191138089630942093469),(100,76775645027646455489609894),(106,117108659953811),(115,66498779238544706290983045),(118,9298167940976408625307),(119,589877),(121,64381978300462753186365464),(122,118207768682603),(123,309522188201359284755134529580),(126,15301681216),(128,1157557610485874752),(129,77380661434362020107092159),(139,1148535561649832001),(141,1080922741421121609),(142,126457663250622),(143,1139538264443338925),(144,628937015609960920239196766355),(145,9039904516195933970589),(148,837758051981418645),(150,972895728153124974),(154,15369470133),(158,990910679573102740),(160,8486515702584237514889),(162,1148538315798208669),(164,16979255381),(169,8892375605650314879142),(170,140199679279263),(171,8117526774614708363417),(172,1148557009375502556),(173,725165861937872949),(174,436899746289295377),(177,139649856356510),(179,436899747228819487),(180,309519165997544756919495245870),(182,38387564205356126590017598),(197,436899746758729745),(207,35062833733975160203681865),(209,1031441424804364421),(211,15089819494550180372486),(212,16108011625),(214,572004985794191385),(216,17614319690372888063741565640496234533),(218,1315079681447600132),(225,99517413433477),(227,9335178533710396661980),(231,995357646566006816),(232,9887945740058032709636),(244,562997787881611289),(245,122060220833945),(246,14647097636781151133702),(249,76473561182726933536538812),(252,13429734148748914237484),(257,1769972931565568044),(260,4538430527368699109414),(261,35667149065317488052002886),(262,4685981958661636603942),(263,508963938873499696),(264,12483674284),(267,20605326119329653072614739004164243522),(268,4280113054993776877613),(278,999917878961578119),(284,572024230804594735),(286,105015844110503),(291,131948576833633),(293,122057536045215),(294,76775645027646455489872070),(295,959370086871089305),(297,131956831232064),(298,77078356133924276428062926),(299,121510263562372),(300,17614096561584327188257083269163917359),(301,1013428127954018461),(303,1248986025796747394734326425294449235749904430),(309,14227767321),(313,9372026958370261155984),(316,72844422252376046773010564),(317,1134991228535906428),(325,604184865318429938479120285828),(328,127555161415844),(329,103366241058964),(334,1556661),(344,572022030170824763),(345,73753035317191154599231620),(347,1080987062179987488),(352,1153061707239088283),(353,75564874335436931207626906),(355,21104029996757999467943174895263260718),(356,815247201072816281),(359,131956697014336),(362,139102583062592),(365,1148550411634614494),(368,68915413068368538411614260),(373,139652338999382),(374,138551150149788),(375,87971467567237),(376,9224471039423098011795),(381,313080715180081920597080500675855549800514),(385,140203303690412),(389,9335034403677772824780),(393,96768030212231),(397,262470492295739760873408970758),(398,64877494984771),(399,1144048460066365593),(400,9335065932723052249140),(401,108311694327940),(402,109411205955716),(403,116008275722372),(404,124804368744580),(407,1035947775090065607),(411,9445872500154771898583),(412,14228553845),(413,77380587570808037050081478),(414,802216581217963559589350285382),(415,1031444175731146949),(416,68726725247036),(419,116561924366468),(420,125358017388676),(421,15369412756),(424,35667149065323535231688772),(426,9408915964910768808070),(429,572019281593229374),(430,6815166954715201037145109479039009),(431,12027736550504854511622),(436,126458200178887),(437,117661570228358),(438,126457663250566),(439,126458200121478),(445,109413353537668),(446,87421711753349),(447,1892542),(448,2576145827664243249198766473297964),(449,4686022498755535183919),(450,15053020595190753755202),(452,112709740839044),(454,113809252466820),(456,436899746759057437),(457,120406322233476),(458,77380144799410672119685280),(459,4169428079254102941764),(461,3837287601237500936200),(462,1315888263718934519317765975056380345352470551),(464,2150173131189928875084353894891550),(467,9408884439714182652111),(470,99516070830152),(475,972894631259168916),(480,117654724190272),(482,38387453479846891496267846),(484,1148522920487919764),(485,572019280922140745),(494,604169449632333145829630550077),(495,77077212323189069018562719),(496,15571148975),(499,118761685827716),(505,139654084747493),(512,1144046262251462847),(517,37783470270965980770877486),(527,981902380739747986),(533,12483698833),(534,50583239688212),(535,1393940871913751135491817438233121715793543212),(540,572013783632502857),(544,5152328797761643523429053203087534),(546,127558852313241),(548,51682885550102),(549,572004986935042073),(550,1080990366486569012),(551,1153060608667254972),(562,4685981958111276572703),(567,139103254085719),(568,9445872508950931742894),(569,15033172021),(578,707149264137011284),(583,6641544022998762553360),(584,3837359656632313847816),(591,9408843898519966613556),(593,4685981958111276752969),(596,2150173130585465956269840052797468),(597,1148557009174143191),(598,572025879535296543),(609,68010268680583500598075549),(610,1139532215585316928),(616,1135030266232471708),(619,14757530380152145592326),(624,140202028212377),(631,534854477731978009061391564837),(635,1035946126090641542),(636,16174760113),(639,1148557009375502524),(644,7896021699202881994838),(648,436900845800628241),(653,77380661420846272550281435),(655,9371954918371362455710),(656,4685981958661636603991),(667,126457864577158),(668,96768164429861),(669,87971199090821),(674,4169432579004164341805),(680,563000536660934676),(683,77380661434356521609183406),(685,15436906723),(687,4058752127208774099017),(688,37783212016539603458170953),(692,9408884439714182414508),(694,83572682702980),(697,1062977070777794724),(700,10200981528),(702,1044962122512343215),(707,563013732344275035),(714,8301994207652605010068),(717,4686036006804967432240),(724,4612100396326376939545),(732,562996686692261908),(735,1013428126947205273),(736,999917324575228036),(737,3837377684775725842509),(738,725163654659670032),(739,35062686146501874832449572),(740,945843343459516563),(743,279807395833728110513388732462),(744,1040455223410417817),(747,572025878461554719),(750,13429734148748914294828),(751,13429788193594314162220),(752,4612235521359776063533),(757,801697365299486793),(759,972895726811005060),(761,1148555359906676908),(762,77380587498742194661343389),(763,572025879736918108),(764,1135039063399170220),(773,7423676388583081296061343298338879),(774,13503584177088541343790),(775,311994441502579288907440308268),(784,1126034062429536437),(785,9003042556542897758381),(786,1144046262788145326),(787,1144045712428294318),(789,105015844151468),(790,37480722203630075017445425),(792,14227767349),(798,37783285817035493674246214),(800,80273342496821),(805,982960057972650308992139255812),(808,54432000286740),(812,9408812373322977894598),(813,1139543212782207150),(816,15435898944),(818,72845455265533977341075592),(819,76473782494107422701117597),(820,124806717800596),(863,9003029041897000100018),(865,125356473131072),(878,463922444504735766),(880,127008962543797),(882,8194407951708271570803958917775410),(887,69826371108926),(888,1148557009375174813),(907,1751936540138848260),(908,436900846605959197),(909,1769950938648330244),(910,1787965337157812228),(911,563017029805318204),(912,279808000370424893023302664236),(913,1148550411701756040),(914,9335183037310225408172),(915,1842008532686258180),(916,945855437886095507),(917,860291444757594268),(918,981901280825409620),(919,3350797),(921,15503556767),(922,707149264069992584),(923,118760477499525),(924,137997233078366),(925,139104663273524),(926,77078245453459833968918687),(927,3350811),(928,140202431144134),(929,3252517),(930,3350821),(934,3350823),(935,125906229338245),(936,14352044320389790793794),(937,1783483730447679532),(938,14905541226988472623148),(939,1842030525603495980),(940,14499618272979467206722),(941,14794766178158820032578),(944,1139534415213011077),(946,3219781),(948,4685941425714831745097),(949,3252551),(950,69827377872990),(951,14942340130748496445506),(952,69827377856604),(953,14610298737421724516418),(956,32039670540121858879045636),(958,495452590638293065),(959,3318097),(961,1071984270167023791),(964,4612194982366663966756),(965,105015844151461),(967,1026900988382969956),(968,80273342496840),(969,954843394345042004),(975,80273342496832),(976,1134987379439861884),(979,1143994578694602878),(980,1080944183911415920),(981,963850593599782998),(987,815235655193903188),(988,657604719426961424),(995,563003285440069692),(997,1134986279256858705),(1001,3837386689776091471910),(1004,1148557009375518910),(1005,684627416702812184),(1013,572025879938302012),(1018,1098994319703179412),(1021,1040453574210543748),(1022,9003042556542897651821),(1030,4612235521360380043309),(1036,123315119605163336223219774),(1037,711649014467035166),(1045,123155503644737),(1049,140200283308198),(1050,2089132),(1051,1035908187637710950),(1053,9335097462319832539309),(1055,4021858626415561875526),(1056,67103500276667713489936531),(1057,563003286044024861),(1058,9408911456363406213310),(1059,1148541614467629209),(1062,810728206269186100),(1070,1148550411634647238),(1075,1008886589873487968),(1087,454910297112125460),(1089,20605305834442053353213813935374352428),(1090,563017031214735420),(1092,1044962116941955204),(1094,15436906601),(1096,9298244506566039666836),(1097,15053034108739421585474),(1098,9408852910117267865652),(1099,77380587606848379209236637),(1102,4685981958110806810655),(1103,1148555905836744852),(1105,125906229338259),(1107,17114218668),(1138,77380661434362020106969276),(1144,1099005318040944804),(1149,1859774),(1154,1044962122512638085),(1156,1482887),(1158,1892499),(1165,572025880072405054),(1166,1144040764491153513),(1168,69825297276990),(1169,1153061709319479477),(1170,9445881522748330311837),(1172,140192564805662),(1173,118211593625671),(1174,572025879938170940),(1175,8744567407048492089396),(1177,4353927054535982620742),(1178,8302025742199402438809),(1181,891803996355960967),(1182,1049465718850846772),(1183,1148536666665402527),(1184,65288635654557348558962718),(1186,7969682565358747648030),(1187,17114120351),(1189,17114243244),(1190,17114218655),(1191,6678405983748827086872),(1192,572025880072536158),(1193,1013428127752511641),(1194,1458239),(1195,572025880072536126),(1197,126455917649972),(1199,1035953268822188056),(1201,124809201172684),(1202,1004372544080191591),(1203,689132662241525788),(1204,896273505350877192),(1205,508967238280806473),(1206,42041906573270440252408935167459459104),(1210,69827176415294),(1212,262470492037476332793191841836),(1213,1458311),(1214,1098995419684708499),(1216,9408924968811891458255),(1218,1556615),(1220,7010294233245779025990),(1221,108861181722759),(1223,7969709598505209856136),(1224,1085494512312918103),(1225,134153036538004),(1226,7969961829217642086432),(1227,9445872508949925167261),(1228,1080989265095893016),(1229,6641539488606366998553),(1230,1556655),(1231,17114325164),(1232,4280113056093489889316),(1233,725165861937872960),(1234,9335047913926496256052),(1237,1728678),(1238,9335052421375286984858),(1239,572019281996005438),(1240,968391031027835033),(1241,1153060608667254963),(1244,5756073283106241740816),(1245,572025879535558743),(1246,995364245313847356),(1248,711652310518341665),(1249,887266306565939270),(1250,1153061709319880926),(1251,1008887687103119412),(1253,623995533130310267332200071364),(1254,139100905971886),(1255,139100369043604),(1257,309520072839564499570345345060),(1258,572010484829143110),(1259,1139531116677685405),(1260,851216067862069280),(1261,139100905914525),(1262,3984965149814021595204),(1263,139654352773268),(1264,139100368904339),(1265,1433759),(1266,139100368904325),(1267,572010484829167686),(1268,17614238568165740544017971682778382365),(1269,4280059003001081602077),(1270,436895898602479645),(1271,125350030385216),(1272,508960090381426720),(1273,571996608583544968053508464702),(1274,9445818464106941382829),(1275,140204578291884),(1276,4612235521361185349677),(1277,508960090515300369),(1278,454914145604223049),(1279,810733705034899477),(1280,114905475416096),(1282,1026919676791791668),(1283,8265100695865148883040),(1284,9002984002601855647813),(1285,134153036538020),(1286,127006076666023),(1289,436899746289025041),(1290,9408938480159858057363),(1292,4538421519069932724292),(1293,103915996954781),(1294,851279847052804124),(1295,68725651431484),(1296,563000536661000252),(1297,4169419070955336572998),(1298,1098977826827509908),(1299,1044931881580273797),(1300,6641530481409864146996),(1301,79172421296209),(1302,9372085527155850346583),(1304,85768416796697),(1305,127555161235591),(1306,4280081520999218651204),(1308,8560320698775009263749),(1309,563017031214735452),(1310,1148555359906676895),(1311,62870636653085369849487502),(1312,1126034062429560979),(1318,436900847075713053),(1319,1474585),(1320,139100368904345),(1322,1892530),(1323,702630265642000437),(1324,76171329507116654844412052),(1325,572025877991792671),(1326,959366238378950809),(1327,9445818464106941358256),(1330,684627416702812225),(1331,572024230469492830),(1332,562996688168853533),(1333,139650795937950),(1335,4685981958109867147281),(1336,1013430327178879174),(1337,118761685827731),(1338,3837377677628094578708),(1340,12080840768),(1341,1026867449788104724),(1343,4686036008453026578461),(1344,13356122247),(1346,1144046262788087982),(1347,314470321470415540720478142508),(1348,4686036001307006525513),(1350,972869339471618183),(1351,87971199090823),(1352,8818075149170712821798),(1353,38387748713329811161399358),(1354,1245237),(1355,77380144799408473029337248),(1356,88860401641707632669016070),(1360,118757994471557),(1363,127005539819679),(1364,463926292795432998),(1365,8818075149170713051206),(1366,69827377725500),(1367,549710364953677121268910669862),(1369,69827377741886),(1370,572025877991768095),(1374,1013428124397019272),(1375,8855473099851636269140),(1377,1482918),(1378,463918595878494230),(1383,572025879736934494),(1384,124807187701924),(1385,463922444504809545),(1388,508966136420106257),(1389,15503605895),(1390,572024228724351007),(1392,1031423832416747653),(1393,1482927),(1394,139105066721452),(1395,11946500231),(1396,1148541614534877394),(1397,1359935),(1398,516135),(1400,9003029036947452944562),(1404,56631627399206),(1406,6567833611745679736967),(1409,73752444949314401467441285),(1410,1153061708514443436),(1411,9298194926832661831741),(1412,1134992872836702269),(1413,17114243231),(1415,1135032458745126981),(1418,563003286043746333),(1419,4612194980715517452305),(1421,1035926876180766772),(1422,982960057972650308992139182084),(1423,8855473082259450224692),(1424,10201071669),(1427,125354929627166),(1430,810733703222796349),(1431,14161166468),(1432,138553766846531),(1434,15302295669),(1436,125356406022196),(1437,138553766936681),(1439,1148550411634237606),(1441,88860401641707632467689495),(1442,140203907670245),(1443,332152148205239737023341769194789487059014),(1444,1098981675319574661),(1445,4612172464368527310884),(1447,3726656680789190877209),(1450,1153061709319749822),(1451,572022030372397118),(1453,436899197338517535),(1454,15504023750),(1455,968371786755506323),(1456,968373436022988947),(1457,968373436358566035),(1458,12819202207),(1459,9371954918370355814558),(1460,522470889196527684),(1461,572010485097168925),(1462,572010485097603104),(1463,1080994217999442092),(1466,119860593524800),(1467,62870636594536924620849285),(1472,4612194981816908292169),(1474,572025879736918076),(1475,563013731270271035),(1476,563013731270221853),(1478,307042983687519092713074475052),(1479,563007134804648013),(1481,1148557009375576286),(1484,522476387627212836),(1485,1148557009375445182),(1488,468429892288651341),(1489,563007134804615245),(1490,1004420922859847710),(1491,4353900032388126400519),(1493,35667149065323536439697440),(1494,77380661380308928101482672),(1495,4280131071041889673284),(1497,69826908086366),(1498,69825297129531),(1500,1157494381789184064),(1501,1106912743459423043588),(1502,134702322122836),(1503,801724306354634776),(1504,123314344747336099095494722),(1508,76170185763930494244798588),(1510,118761685827679),(1512,122060287959219),(1513,959366238379032733),(1514,118761684983879),(1515,572022031244599355),(1516,711647912471830561),(1517,1148557009375445173),(1519,2271899778577775274351287710793772),(1520,1085495069049110703),(1522,981902380337037398),(1523,522468140417458244),(1524,549710667369599468961901895718),(1525,73752887684684622807072900),(1526,515036254945552998896938057792),(1527,1892533),(1528,4949442797771027061301771655233544),(1531,122408425186410819356295234),(1532,119688342092277903713206338),(1534,1080987069898653895),(1537,122060220809287),(1538,1153061708312854651),(1539,1040450275608510599),(1542,959376134184804486),(1544,77380661420845722727334094),(1545,77380661434356521609445582),(1546,8486213912474090856478),(1548,9445881522748665798861),(1549,1130472233732112444),(1552,53198639737299335484866695),(1554,3837359659931050475552),(1555,562996688168656921),(1563,436893149621911583),(1564,12752142511),(1565,1148538315999994054),(1570,436900846606229533),(1579,1139532208202579996),(1583,3837377677628094857224),(1585,8892375604549394137252),(1586,972875386315767943),(1587,8744279165676485886020),(1588,1728702),(1589,508960090515644448),(1590,118761685827750),(1591,16912449561),(1593,8486475169637500248198),(1594,972864940955279495),(1595,4685981958111477899295),(1597,12080840769),(1598,9224471041622993944754),(1600,4685981954811332132895),(1601,436899747228942367),(1603,73753367372096930460377261),(1605,436896997979717663),(1606,436896997979987999),(1607,6678284360167790911561),(1608,720662262310903941),(1609,572025878461734974),(1610,118761685950662),(1611,752157769398411337),(1613,9445818464107209556049),(1614,9445818464103182475345),(1615,436900847075713049),(1616,436900846605934617),(1618,307042983687519092713074475045),(1620,1153061707239014572),(1621,35062686146509021792247844),(1623,9445872506202488479932),(1624,1031423832416821381),(1625,454914145604149268),(1626,4280153591239049781284),(1627,522469789684899860),(1629,9003002018649834406021),(1630,725165861937610782),(1635,436899747228540957),(1638,77380587633871626241040558),(1639,125906699329684),(1640,9445881521099398504670),(1641,436900845800644625),(1643,8265105231901107626132),(1645,9335065929974743187604),(1646,118761685926095),(1648,87421443276945),(1649,9002984002601856114836),(1650,436900847075991583),(1651,999917878962151559),(1652,1139528917520195737),(1653,1013431976379072665),(1654,572025879736934462),(1655,77380144857966262831538351),(1659,9408852908469007302810),(1660,1153061706366836926),(1661,4169459613796873543697),(1662,122060489294039),(1666,8486515706432528638086),(1669,9408979022453182972082),(1672,161631296610313),(1673,1360019),(1675,1134976383651840030),(1677,127554355929223),(1678,954862087519248519),(1681,972877036053012627),(1682,14295670917),(1683,572025878662840349),(1684,563003284634443793),(1686,4169401057655868620831),(1687,12080840756),(1688,711654512695975969),(1689,131947905556497),(1690,2007271),(1692,981897982155816976),(1693,563003286044188752),(1694,1148541614467727558),(1696,2576128491667288936085707345477676),(1697,119688268305299409180672066),(1699,963832449174519889),(1700,130857454854310),(1701,15973802213),(1703,1458351),(1704,16980598956),(1705,118757994471569),(1707,4169459613798484222000),(1708,1008926177124515936),(1710,17046683701),(1711,3837359664329499680836),(1712,122060287959187),(1713,17047535735),(1715,67103352950413652806238343),(1716,8191327264457878454404),(1717,38387896309805347112812623),(1719,1044962122311327879),(1722,119687567288493311217205314),(1725,4612122919273994133535),(1726,130857387704518),(1727,1004372544281559102),(1728,117661570228361),(1729,21104030009139818081447655068085469228),(1730,9482765963555997745204),(1731,572010485164728400),(1733,66497561474192870334038068),(1734,134705074331846),(1735,436895898468089885),(1736,71335183677927803335647252),(1740,720662262310830213),(1741,9408979020803512574109),(1745,65289336770480575704268934),(1747,4685981954812607651913),(1748,508950743257497668),(1749,7342313103625336520777),(1750,563013732343963701),(1752,122060287959206),(1754,1153061708313116795),(1757,950323299224297492),(1759,563013732344225877),(1760,972895731106242695),(1762,1013398437112578076),(1764,126457663250599),(1766,6678284360168126455881),(1767,722992045628808589561739771908),(1771,1393940870584360860621218334683927534438301740),(1774,436895898468458528),(1775,18777495598732707710884520403124232236),(1777,37783433390990833404936269),(1780,8117540287059636330629),(1782,815237302916988956),(1784,563009332753956893),(1795,9371513498529012818002),(1796,981897982156111924),(1797,9003096603039176081581),(1798,1099010815599329453),(1800,132506520682669),(1804,70125519875978382674264217),(1805,140754602934431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236c0d5c4a7191d 0xf244e788ab1006 0x228c1508ae311a2 0x13843d588bd019e) (w 0x9f403b8909022e 0xab415487e110a6 0x18403387aa80ef 0x1a342e38426822f)) (q (w 0x27c1e98094846b 0xa562f2856e8493 0x76c10882bf054d 0xc565f082851482) (w 0x115c23b83d5067d 0x116218cc4150ff6 0x2d2270c3d707b6 0x12ec1ca40b58ce6))) (q (q (w 0x14762ac8592872b 0xb6616c85d50681 0x33f2291c1911081 0x3742ca45c789f6) (w 0xcc05783248b2b 0x186e2828d688bab 0x2eb230ec19d021d 0x4cc36546478e16)) (q (w 0x14c420886ad08ea 0x4ce2508d750ee6 0x26443088431091 0xb4c42444758886) (w 0x1b3c10f806a8c9f 0x1cbc08c864f026e 0x139429583850e7e 0x2e24694847509b6)))) (q (q (q (w 0x26443083e50942 0x1ae425885b0886 0x8c39f81190271 0x357c2b38385004a) (w 0x6244244023866a 0x128408cc535004b 0x212c011806a843f 0x29409b402390b6)) (q (w 0x5d45dd406b8276 0x60c58e80a90272 0x1c0e8806b0a56 0x331c01140038006) (w 0x4cc1c2872f0006 0x17642ed821f07ca 0x1b2c367865d0d5a 0x1a8459c8d291712))) (q (q (w 0x215c343885b1096 0x16b442740038942 0xf3c1d58e088047 0xfdc704406b88ee) (w 0x131c21b40a587fa 0x4ce1fc8e088153 0x4de1fa83fb1c11 0x191209cc26514dd)) (q (w 0xd9c64a413b98ce 0x87e0ba87f683a3 0x19ea1e7ca3b10ad 0x2be05784550902) (w 0x2bc21d83190879 0x2be2ac8697082a 0x143c09380b5090d 0x105421a8433067e))))) (q (q (q (q (w 0x21347058314816b 0x1a5c093cd6f120a 0x16b42cc855910be 0xc5659c895b109e) (w 0x217a18cca150ad1 0x4405740238046 0x10f401988f0815f 0x2bc0e8884d068a)) (q (w 0x2132057c697082a 0x16c42b743fd980e 0x382419f8437076a 0x156434b8415015e) (w 0x266a057c41519ba 0xf6c3128c6b0a2e 0x11442c9858f03ae 0x16c442f855909b2))) (q (q (w 0xcfc35d8a40876b 0x1a5c18c81bb0aea 0x218a18cc5b10ab2 0x10ce0bc885f1902) (w 0x156420a83a70631 0x1afc70443198b62 0x283419e82870732 0x17ec38b85910ec6)) (q (w 0xddc4b5805900aa 0x157418a84211096 0xd34050885f07d6 0x15bc2e588f10376) (w 0x105422d8361016a 0xed418c8433102a 0x117c3ea845d10aa 0x35bc482884d109e)))) (q (q (q (w 0x16c434b8559015e 0x1a5c2d781268143 0x1152050c5590142 0x22c51940af893e) (w 0x7ac1f384f71b82 0xd14050845f082a 0x16402a871c8143 0x214c006885080b3)) (q (w 0x49e2308463016b 0x2c7c2f8823d0b2d 0x16b4213862f140a 0xce4428884f10be) (w 0x63c424423d8b96 0x8f418cc3f90f66 0x19ac20486750db2 0x116c0a182bd0ce2))) (q (q (w 0x12241f1816502d6 0xf341e8816f00d6 0x117c229414387a6 0x1ad451e423d882a) (w 0x50a1a2c06b07a2 0x1fdc1fc84cb0e26 0x14940c781890f66 0xd1442488630132)) (q (w 0x50e24483e30a6a 0x21541a2c53f08b1 0x2641e6806b0286 0xf3403583448287) (w 0x5fc29a43458132 0x215424483e31092 0x50c40a4345868a 0xf8c08c4143868a)))))) (q (q (q (q (q (w 0x382425c87f70912 0x50c19088550756 0x21542448a008233 0x6360c688488287) (w 0x50e42a81430faa 0x2ce21a2c1790a69 0xeac201895b168a 0xbbc4868888876b)) (q (w 0x10144ad83670336 0x218c6c3885308b6 0x1ac24483e3076a 0x50c1d588550b32) (w 0xeac267838f08f2 0xdaa0a1c11909a2 0x256c59c885d009e 0x2ab21dac403009f))) (q (q (w 0x12cc43183d3965a 0x16b442f813705b6 0x21840358489109e 0x21240a1895b0232) (w 0x12bc09b80228287 0xf446a542db8286 0x2ce44ad83ab1c12 0xed46c3886287cf)) (q (w 0x12241f183e7071e 0x214c16d88550756 0x14d20a1c143062a 0x1154429418d831a) (w 0x12bc23c8851001a 0x50c1d5806b1c12 0x98c21742db8a7e 0x197435686af04ba)))) (q (q (q (w 0xed62e68a3b0c6a 0x212c1da8d4b10ad 0xf441dc83e310b6 0x122416d83f70f66) (w 0x464430885f0286 0xc2467c42db909e 0x369c40a88630e2a 0x213c24483e31906)) (q (w 0xeac16d840310aa 0x214a1dac11910be 0xe3c26783b5047a 0x1ac16d840317fa) (w 0xb6e69781190756 0x2ab41dacb2d1091 0x12cc66883e790c6 0x12242a0813708f6))) (q (q (w 0xb6c08c886100d6 0x33406c839287ef 0x5941b38093028e 0x14bc275881508b6) (w 0x66c23e8aad058a 0x215423c845508d2 0xf8c244806b10c2 0xeac267838f080a)) (q (w 0x24e1fb811909a2 0x14d40bf8a3d1029 0x18441f1848910aa 0x11ec04988631092) (w 0x4641d583f7099e 0x1152049c06b05b6 0x1fdc0c187d508be 0x1f520c1c415096e))))) (q (q (q (q (w 0xfe411e87b30316 0x1ac24483e3079a 0xb6c04983f710aa 0x38240c185348317) (w 0x12241f180930316 0xfdc42a83ab00d6 0x12dc01287f68127 0x9418c8e08804b)) (q (w 0x214c00688510a6a 0xeac24483e30126 0xfdc42a82db0286 0x24e0be8534804b) (w 0x60e24483e30319 0x116c29b807b02c9 0x11e4424817f102a 0x1ac1fc8e0908fa))) (q (q (w 0x9429a816f0756 0x133a0b2c48907c6 0x10141c783cd047a 0x14940c187d502ca) (w 0x59608c83ab00d6 0x11520c1cd1d1acd 0x1ac29f813708f2 0x19420b2c16510aa)) (q (w 0x14dc2bf818313fe 0xf9a0c1c69f069a 0xb6439081831876 0x21443fb85611712) (w 0x212c23584af0966 0x50c33f806b0912 0x2164427816510be 0x150c08c8861004a)))) (q (q (q (w 0x1f603e86588307 0x218c58f8cfb1091 0xcbc1e887b300fa 0x15040c18e09014a) (w 0x217c0a183ab00d6 0x1f6012884f02ca 0xe3c267841508a5 0x1ac03e840317fa)) (q (w 0x1f608c81650756 0xe3c267841508b5 0x1f429f840317fa 0x4641d5806b02ca) (w 0x205423d873c80fb 0x14d464184d302de 0x59631484890a4a 0x36d20c1ccf91c11))) (q (q (w 0x2cb470486cb07a2 0x12242a084bf095e 0x3442883ab00d6 0x19fc0a1807d10a6) (w 0x62e424811910c2 0x205425b83090305 0x215438a8c8302ca 0x12241f186290316)) (q (w 0x9408c83ab00d6 0x1f4429800d10a2 0x514099406b8286 0x62440a87b30fee) (w 0xf8c29a8c83031e 0x3442883ab0912 0x217c0a1807d10a6 0x12bc09b413380d6))))))) (q (q (q (q (q (q (w 0x21540998848828b 0x2144035885f028a 0x50c03e8853001a 0x18cc12e8d4080d7) (w 0x2e243d98a670ba6 0x1fdc052885f163e 0x215425f84af028a 0x2ab43b8821d1b0e)) (q (w 0x214403588630d56 0x216403e8853001a 0x218433f8143004a 0xf8c42d884b0232) (w 0x6846a940258912 0x1f663d846300d7 0xe2c314838f080e 0xe2c1c7840310a2))) (q (q (w 0x7ac63d41198c52 0x154442389fe8267 0x214c25382d30262 0x27fc2a84143801a) (w 0x19e40048e08828b 0x49c22a85c71ad2 0x28141b383610a06 0x51450f867f084e)) (q (w 0x2ab443181430262 0x3442982d3094e 0x1ab4390857e8013 0xb645c386cb0cba) (w 0xd3400488590d3e 0x2ab4431884b0286 0xb4c50f8427065a 0x2642784a70cfe)))) (q (q (q (w 0x2442a83eb0721 0x213a004c4a7109e 0x12840a2c53507d6 0x16d432141658312) (w 0x1aa42fd81c7004a 0x212417c89750dde 0x1b6a0c1c8610bc6 0xa9a0c5c6df0c6e)) (q (w 0x1454704418d84a2 0x13ac64f41a18a1e 0x7345e882a6838f 0x8f6549858505e6) (w 0x25b212ac50304a9 0xb661f8826513b2 0x14c216dc1a108b1 0x2d9a10fc4cd043e))) (q (q (w 0x48c32d4319870e 0x382425c8897089e 0x25d2091c9db132e 0x144c5c9432f9432) (w 0xcb451a43918c2e 0x212417b8756879b 0xf0c37786e90d66 0x139c1f2879906e6)) (q (w 0x216c4258b8d0bbe 0x1b04427869d0c52 0x14bc495837287a3 0x170c24b8ba10812) (w 0x32ac2b1821b07a2 0x213c2d58b690132 0x149c30586ec87a3 0x32c003835f06e6))))) (q (q (q (q (w 0x1d64398876b0f36 0xdca003c7510ee6 0x139c1f286e90786 0x7c1af83748197) (w 0x1dcc003876b0002 0x27f443f849b0196 0x19743318555079a 0x212c5028b6907a2)) (q (w 0x18a404c844310b6 0x2cd442b85ab0d3a 0x17404b4001909e 0x5d40c388150f66) (w 0x86c5c68b6b02de 0x15545d783510ace 0xe641d483b310b2 0xcac1a483fd109a))) (q (q (w 0x10dc65d80d112ce 0x105422f89a50876 0x212c00088510e76 0x26442b884f0b56) (w 0x1a7407f8629166a 0x29546e440078d82 0x17a44d982a30676 0x49c19083371c12)) (q (w 0x16ac00388551b0a 0x18a404c8857109e 0x22409b8546800f 0x26409383210a06) (w 0x1c643fb40898e0e 0x24fc40a817f124a 0x26435a86d70cd6 0x19ac424845509b2)))) (q (q (q (w 0x17a460c86d710a2 0x215438386b50132 0x16ac00388630112 0x33f204bc857109e) (w 0x26404b8e09093e 0x277204bc00710c6 0x14d41f483e5171a 0x84410988490312)) (q (w 0x212c23589ad0582 0x19ac42786290b56 0x2e4c30c8b9b199a 0x126c36087070d6a) (w 0xc5c5b4862c8197 0x62429a83e513ba 0x17a422782c51092 0x1fdc24d80cb1c12))) (q (q (w 0x2e6c30c82f30246 0x1c1c2d5884b1726 0x1c62065c6c1109e 0x136428b881502fe) (w 0x1fda0c3c0991092 0x17a422781870de2 0x214450280cb093e 0x26459a809708be)) (q (w 0x218c04488550e0e 0x215c42785ab000e 0x127c10f8814812f 0x218c04c84d90a2e) (w 0x2da465241878912 0xef41f489dd046a 0x21240c485310a6a 0x2e4c30c81230fee)))))) (q (q (q (q (q (w 0x26944288a05030e 0x22442a80970912 0x212c00388630e0e 0x2cd442b884f0b56) (w 0xd7a003c6290d82 0x2261b98379007e 0x25e27383e50a5d 0x152a032c06516ed)) (q (w 0x109a012c54f004a 0x34ba060c0c10ef2 0x38458141238336 0x86e0708de8830f) (w 0x336c43085d71091 0x12ec10d884d01a2 0x13ec2828e09102a 0x10540f584d90a02))) (q (q (w 0x218a10fc06108be 0x117c20a821f15d2 0x21340688bf0843f 0x145416d822d069a) (w 0x2694263884f030e 0xc5402984150d26 0x11520c3c45f102a 0xb0622f84150342)) (q (w 0x2ab416084c90769 0x110c4a088150912 0x61c430845f0842 0x13646728848830f) (w 0x115a160c48903d6 0xb6e09e832b12d2 0x105442680d10582 0x213c18a805308be)))) (q (q (q (w 0x1ecc26c8cd28583 0x213c22f805d045a 0xfb40be8994845b 0x8b416080630f66) (w 0x8b622f8415109e 0x8b6116821f10a9 0x1442160c41505b5 0x31d402487b3179a)) (q (w 0xb044b380d1109a 0x215442781870436 0xc541168815043e 0x61e029845f0842) (w 0x86424480f71475 0x3de19584ef027a 0x259c0ba8c6b109d 0x108422186e31282))) (q (q (w 0x115426c8ae910aa 0x32d210dc41508be 0x21842e68baf01ee 0x17fc10d8ce30d26) (w 0xe6418a885b1096 0x155422f8415015e 0x80c5c3884881ef 0x123436586c7043a)) (q (w 0x18343cd87590d5a 0x5bc5d5885b1096 0x80e34f8399021a 0x21841018b1512cd) (w 0x8fc07b885f000e 0x1a7c2aa893315f2 0x25040578315030e 0x337421084430dc6))))) (q (q (q (q (w 0x115426c8ae910aa 0x105422f8457069a 0x1c42f40f78aba 0x14cc25083eb10c2) (w 0x368c3fb81750a62 0xd9c4278cd30f66 0x61c2ae80f710b2 0x108422186e31282)) (q (w 0x2ba442a8cdd08ae 0x105422f845509b2 0x259c2448a4c81ef 0x1a5c19f843d086e) (w 0x1b8c4a080f710ae 0x215466e84210886 0x115428684d915d2 0x2a207bc41508be))) (q (q (w 0x19fc59a8861067e 0x337428680f70cfa 0x117c20a8455015e 0x2be50987b28153) (w 0x1c21b85b50141 0x117c20a8693134a 0x218c26c85d68143 0x1fdc4b3898e81ef)) (q (w 0x80c1698d268407 0x61c21080f7102a 0x337405088611092 0x218c0f5845f082a) (w 0xbe448d40f78152 0x21544a9821b902a 0x284430884901ee 0x10540f58cdd09b2)))) (q (q (q (w 0x2a4431869d08be 0x1a746bf81ea8143 0x3de054886305f2 0x141410ec1990049) (w 0x2054101816510aa 0x117c210870f01ee 0x28442f80a9030e 0x10da07bc8490d82)) (q (w 0x2f34244834d1386 0x6241f58c6b0a6a 0x217c18a845f082a 0x1fdc42786930142) (w 0x212407b886119d2 0x80e20a8952830f 0xbe45498bd508c9 0x80c1fe881510b2))) (q (q (w 0x21543b08cdb01a2 0x3dc4308849030e 0x218c34e80a110be 0xc5422f84150152) (w 0x2a625d8e088143 0x34ba07bc12516bd 0xb4417e41258142 0x254412082b112f2)) (q (w 0x1dbc3af86ab0dda 0x26bc576820c830f 0x83633f87ea8407 0x306210fc6bb1821) (w 0x9444e2422d8e0e 0xb0635a8701199a 0x2a2168c3e5186d 0x94431240a9895e)))))))) (q (q (q (q (q (q (q (w 0xc41d9834684a3 0x1ffc06d87dc8063 0xeec10542db909e 0xad4111862a8417) (w 0xbae35082ea85fb 0x1dc4106863d1bad 0xbea18ac67f0d42 0x1a1c2c342fb8af6)) (q (w 0x111c3318b428677 0x6343c1435f8892 0x714159418d83c2 0x264a159c6990ab2) (w 0x1a64058829d056a 0x19ec15f829c8163 0x1a6413e85590162 0x21ac16988008163))) (q (q (w 0xa6c06b82b28753 0x8440e28571045e 0x1a6413e855903c2 0x4656180b10022) (w 0x7142b8822f0535 0xd457040b18d32 0xe32117c6990392 0xdec2c9824d03c6)) (q (w 0x4413e8559045e 0x1e9c4f38866849b 0x2bc21d9c7930f56 0xe3c14d8211083e) (w 0x15c41b580350bce 0xed634c800f0392 0x15641178adb0765 0x15ba1d9c01104fa)))) (q (q (q (w 0x178c392818b04ae 0xd940c68625139a 0x9f40f185930b22 0x62e2ac883b0d32) (w 0x62c2f183230add 0x9f42ac822f049a 0x206a0c5c0110d32 0x1e843cf87a7095a)) (q (w 0xd342c981e3045e 0x4413e85590766 0xacc399424d8316 0x9f42ac824d045e) (w 0x17e416f8210845f 0xd41a180b10536 0x7241da85750ae2 0x163c3c181e3064a))) (q (q (w 0x1a6413e85590b22 0x2734161424d8022 0x1ad430f899f0166 0x156441d818b1a16) (w 0x2ce126869904fa 0x272c2b881c9068d 0x19ec20f838b0bf2 0x1a6413e855913ee)) (q (w 0x93430880b30022 0x71401a80b08317 0x95e34c827d0ab2 0x15640f18a810b25) (w 0xace008888904fa 0x4c23f84790a8d 0x184c31b86390cf6 0x8bc23385f90576))))) (q (q (q (q (w 0x15c401a83430536 0xacc3a781c90aea 0x9f42ac82110316 0x2cc12685fb0d32) (w 0x2ce13e818d04ae 0x5a0c5c699190d 0x19ec20b833f052a 0x16341b582a7057e)) (q (w 0x62c108869904fa 0x184c059855917c2 0x15d451c83228317 0x62e0c58b5c845f) (w 0x78c19281c9045d 0x1a642ac85910b1e 0x1ea2126c0b30022 0x8bc0e480ad815a))) (q (q (w 0x10c42ba42958d32 0x267c33d81c50162 0x6341538a850dee 0x156414a81e30b26) (w 0x2cc008869904fa 0x2c6126818b049a 0x156400881bf045d 0x1b442fc40b38d32)) (q (w 0x84433d81e102a6 0xa6c00986bf0836 0x15d42b880350686 0x9f412b83250392) (w 0x35bc05980110d32 0x2c45ae83610ab2 0x442c58ac28023 0x462d880108163)))) (q (q (q (w 0x9f451288a713bd 0x129c16985508167 0x62e25385a882a7 0x63606980e50159) (w 0x7163e0817b1045 0x1e2a0e4c33113b9 0x3ca0f0c1fd0506 0x75c50d40f381ae)) (q (w 0xd466788910b22 0x16cc2ac8699037e 0x334412289f683af 0x1c2416041e38c8e) (w 0x306060842c845f 0x1aa432e8aab0e09 0x215c2e7832e848b 0x180c3588d4b140a))) (q (q (w 0x25d442c85fb0c0a 0x205417c84650dde 0x212c26c8505176a 0x936092833910a2) (w 0xec3b8839f107d 0x95e34d897c8077 0x3ca07bc28701ed 0x1a2c6d640f381c6)) (q (w 0xa563448dbe850f 0x317a159c4cd0be9 0x1a340cf42bb8b56 0xafe28c83de833f) (w 0x11020b6c5a302d9 0x1a9c10542c38762 0x8d619882348417 0x192a16fc6a31525)))))) (q (q (q (q (q (w 0x80412c431d863a 0x96626c85c08403 0x97a192c5b50e45 0x2ecc0c342018402) (w 0x20e5cc8082830f 0x1f4212fc3ad109d 0x169447f432f94b6 0x2fbc59c43399172)) (q (w 0x346c41b434796ba 0x2234451874f037e 0x97c2d2834710b2 0x6ec41a43478b32) (w 0x1f9c00887e486cb 0x31ec3ee85a50b56 0x2a043c7436b855a 0x9f4222890d037a))) (q (q (w 0x16ac2cc8b39111a 0x28c42f438b84be 0x6fc68d40b18162 0xe2c058836f10b2) (w 0x166412f85a50b5a 0x110c154836b068e 0x97e3eb80b1801a 0x7a450e82690521)) (q (w 0x21ec008813504a6 0x6fc00685990292 0x3412f86c30162 0x7a60588a790162) (w 0x6ec18180a307e5 0x110c07e8661088a 0x2c40f4800d0b32 0x6ec70c8e108163)))) (q (q (q (w 0x1c2c35d851a83d3 0x27dc121859084a7 0x16b448742438cde 0x6fc145425f9172) (w 0xa2e2ac86990dc2 0x15c4016863b03fd 0x1b840df828b03ae 0x5a20ebc5590d32)) (q (w 0x13c4276820d0706 0x1b2a0b4c6a10d56 0x2302145c6ad08da 0xfa46ee42918292) (w 0x21ac058886c8607 0xdae3868cae868f 0x2a8408980490c35 0xdbe2df84610332))) (q (q (w 0x234c0a4805b1185 0xe2e15488728707 0xeb61df83bd0ed9 0x26741d8ce0d0421) (w 0xa0c1d843b391f6 0xa0c1d943b18cee 0x5f464543b38542 0x2c3c1bc43b587e2)) (q (w 0x37c06787a08777 0x1a6c18f43bd9212 0x38c13e8a25114e 0xef4059431f8d36) (w 0x37c067837a8787 0x220c29a43d184fa 0x137c27489f10392 0x1a6447a8b3b0a62))))) (q (q (q (q (w 0x229c10988a10786 0x1b8c1448d1702fe 0x9f418f88cb10f6 0x204406d83c88393) (w 0x232c13e82a10936 0x72445c43c3863e 0x75c19c41c98786 0xc7c2cc825f1676)) (q (w 0x36c0cd814a83af 0x14cc40884890f96 0xc7c4658c450a62 0x29ac10882bd056a) (w 0x54413e82a115c6 0x244c275887b02fe 0x19ac3fa414b8392 0x57c241812a8393))) (q (q (w 0x1ca415c813f08aa 0x2c446d811104f6 0x724149831f1196 0x454691827a827f) (w 0x228c1dd4115827e 0x14c034827b0f96 0xc7c46588b903ae 0x363c408413f8216)) (q (w 0x5bc67081910f96 0x57c0a5882e82bf 0x4fe09f831f1196 0x4540a5c46111d2) (w 0xc7c46580b111b6 0x4440f38d12822b 0x1e8409f88e908c2 0x2c446d8115037a)))) (q (q (q (w 0x44208ac31f1196 0x236c08a80610296 0xef418f88cb0162 0x1034207831a822b) (w 0x2ba209fc42d0852 0x1de20a5c461083a 0xcc4216887f074a 0x72657c885682bf)) (q (w 0x75e2ed82190419 0x259a049c3f10125 0x8662978b470942 0x1dbc3d18a890c19) (w 0x86410583eb07d2 0x198c208855f047e 0x212c42d8ad30fa6 0x82e353835310a2))) (q (q (w 0x2644308aeb1565 0xd4c2c181cd0886 0x8662d286630d3e 0x1d6402c839b06ed) (w 0x166306879b0f3a 0x15438d87471a21 0xefc1a883770042 0x212c42d821900b2)) (q (w 0x15fc11f84130822 0x198c34f83530b06 0x1d6c26b40218b4a 0x169401d860715ba) (w 0x104c208865f06a6 0x664285802480ab 0xe5444a802480b3 0x9bc41a42198e16))))))) (q (q (q (q (q (q (w 0x15fc2e585fb0c92 0x2b4c32f86630d92 0x19fc350870b06a6 0x97e2d98642847f) (w 0x17b4364899f1809 0x2164308825f0b96 0x14f426c870b047e 0x214c28384fd1c12)) (q (w 0x21840ce8b2d0cfe 0x212442a85030132 0x140c283884f009e 0x27d40f1404f90aa) (w 0x18441298703026e 0x78e2cc895b0e16 0x1c5c109879503f1 0x9c58280390682))) (q (q (w 0xdb44fe8a210176 0x2cb40a18551143e 0x212c1c384c110c2 0x213c3fb870b0c52) (w 0x339c70440278912 0xdb453840bb8b8e 0x13544c041439c12 0x2ec0a1838f006e)) (q (w 0x1c2c012819d0142 0x1bf45968c1a806f 0x185c0ce88490912 0x49c38582191302) (w 0x50e42a88610cfe 0x33ac423824d10c5 0x20520fcc8610132 0x19ac22a423f9af6)))) (q (q (q (w 0x97e35583ce849b 0x14c213dc6871019 0x177414a42b99256 0xc5214ac799070a) (w 0x213449d834d0076 0x1ecc0ca80d501ce 0x12241628b2d00ea 0x17dc44285cd162e)) (q (w 0x2c4428884b10b6 0x27e41e585ad10aa 0x33aa03ac6ab0cfe 0x141410d40e78a02) (w 0x324a10dc69d09b2 0xc5627182a505e6 0x352c6a4825f1279 0x126417986eb0bf6))) (q (q (w 0x214c0508851054a 0x1f5434e86ab062a 0x97e43181db149e 0x16cc00083e10761) (w 0x34d4050885110c6 0x293c3ea809914aa 0x116c1ed8250862b 0x215c511834d1afa)) (q (w 0xc5442f840107d6 0x295415289ab0cee 0x26442780a110a2 0x293c3ea825f10c2) (w 0xa4088425183b6 0x58c1b3884d00ce 0x76c48685d118da 0x1f541288855024e))))) (q (q (q (q (w 0x1d440a4029949e 0x2acc42b84f51092 0x28c179885f0802 0x9440ed82a5109e) (w 0xa404c886110a6 0xec459c402990c6 0x34d452a83e10046 0x1112014c0290b32)) (q (w 0x213203ac5b10376 0x11140dc82211466 0x10fc16989668147 0x1e2432e832b110a) (w 0x17345a584890aca 0x26405a800d10c2 0x1bec22d416390a6 0x58c1b382219afa))) (q (q (w 0x21240d781b9109a 0x215c011885f0052 0x1b7a011c075166a 0x118438a8855039e) (w 0x1ecc6d886fd02f6 0x9b411182250116 0xd9c426806703ea 0x205433982210b12)) (q (w 0x213c424885f128e 0xa1459f80230146 0x26ac151866d0cee 0xa441a81db054a) (w 0x1a421581f48117 0x2644308b170f66 0x1d442b80230116 0x26ac1528835109e)))) (q (q (q (w 0xa1433b866d1092 0xa8c59f885f0506 0x212463d81db0052 0x214c16980028047) (w 0x2052001c09910c2 0x136428b853302fe 0x145c11f88548053 0x151a03ac4d90a06)) (q (w 0x4dc0ce8037004e 0x11840f185c7004a 0x9e011870b18f6 0x6743fb8b2d14fd) (w 0x218c3418b2f1542 0x118422a8d61004e 0x15bc0f88576804f 0xcac502892f0c92))) (q (q (w 0xc84270842713fa 0x361442785470912 0x102433a802710c2 0x171c22a81370cd6) (w 0x1494314868308c2 0x60c003402798f6 0x18a410d88611b0a 0x218c28084d90a4a)) (q (w 0x1e0138c7b0a06 0x1bc42681d904f1 0x194085809f019a 0x31ec091827100d2) (w 0x14cc3fb87b307c6 0x213c0bf871919a6 0x3842013c00710aa 0x32cc21688570656)))))) (q (q (q (q (q (w 0x8d41928856806f 0x48c3fb80c5036a 0x1a401b80b70216 0x84c1f685270f66) (w 0x366c3fb4037906a 0x122424c849b10c2 0x31ec41a80370a6a 0xe4419880ca806f)) (q (w 0x122424c88611b16 0x19643186290d06 0x9c275803710c5 0xc0c16883850e8a) (w 0x5fc427895b16b6 0x212c42d800710aa 0x2c442940078046 0x12640a24007800e))) (q (q (w 0x9e003885f02fe 0xdec0ce84611541 0x52c42384550cf2 0x9c42a8c7b08c2) (w 0x1fdc21080b500ea 0x1c226885f0012 0xf5c12a40098046 0x113442f84ab03f2)) (q (w 0x7ca013c8610046 0x17ec2f982e90be2 0x288c50282170d22 0xa435a884b06e6) (w 0x2d442a885f07d6 0x213c0118421089a 0x66c0a6403790c2 0x4bc0f987b30462)))) (q (q (q (w 0xbcc18082e905b2 0x8c22687050be6 0xfac29a84890d6a 0x1d642a885f109e) (w 0xb0403a86f30541 0x116c3358679083a 0x54401b834d0e82 0xa4168830316b6)) (q (w 0x217c1f585350912 0x2d4013885502fe 0x1c2108023089a 0x28a40048861109e) (w 0x21540bf83eb0a6a 0x113405a885f004e 0x213c0118421000e 0x2152004cc7b0012))) (q (q (w 0x31dc1a684d919d6 0x8c42c82df135e 0x244318c7b05f2 0x1c42f844d016a) (w 0x8f2003c4210046 0xd3439e8863163e 0x14140cc85bf0ce2 0x18a434f846112a6)) (q (w 0x2601188590b42 0x21642d0869f1311 0x9e0118629163e 0x80a014cc6908b5) (w 0x8c42c85a109b2 0x355c1e68dde806f 0x2d5c1ad8213109e 0xa404882f316ca))))) (q (q (q (q (w 0x2154341884b10b6 0x10842d080b50012 0x20543148b1f17ae 0x8c42c869f000e) (w 0xbcc0134029806e 0x1684014834d05be 0x1eca013c02310b2 0x28f40cb85fb19f6)) (q (w 0x1c5435a884f0e7a 0x218c1848517010e 0x168405a8009004e 0x108401188590c52) (w 0x2ba004c007102a 0x2532013c16f032e 0x185c1b6845b0cf2 0xdb442240298a2e))) (q (q (w 0x1ecc03d8029057e 0x194013816b02ba 0x145c184800910be 0x8c003881510c6) (w 0x1c2c230821c804f 0x9c42740298a2e 0x2054431802910aa 0x9e004885f000e)) (q (w 0x67c1b987111939 0x1b8c42b8a050002 0x7a2000c84f10aa 0x42da8e110586) (w 0x216417f8b6509f2 0x189c1a680ff0842 0x601189e30dc6 0x19b40e683b10391)))) (q (q (q (w 0xd3400082a1054a 0x64f1802310b2 0x1fdc706849b05c1 0x2cbc150837d16ca) (w 0x19e42048675083a 0x1a0c000845b0cd6 0x205442a8421016a 0x9c004885f000e)) (q (w 0x215a000c421016a 0x1dc4015802d0ffa 0x213406c810d13fa 0x19ac261884f0176) (w 0x12244a986750812 0xf4c23081990a92 0x1c342a488610912 0x6640128d61026e))) (q (q (w 0x205400084610b8e 0x9c004885f000e 0x213a000c421016a 0x960c7853307da) (w 0x1c41388069013d 0x64401287b307fe 0x68442a8c450fee 0x2d400084d90a0a)) (q (w 0x217c00388150842 0x31ec011895b0012 0x29409c87b28003 0x6542a68119109e) (w 0x5b2003c851097e 0x213c251816905ea 0x214c4258007165a 0x2144092809910c2))))))))) (q (q (q (q (q (q (q (q (w 0x2184355885912ca 0x49404c870f10be 0x26ea003c6e310a2 0x227440a4009963e) (w 0x217c0048855000e 0x264430885310b2 0x2622003c851024a 0x1bac179895b1636)) (q (w 0x1aac42988590d3e 0x2144092809910c2 0x152004c0230002 0x2b4c3318021174e) (w 0x1a7c425885b0dba 0xddc6888aa88043 0x6642a483e3067a 0x122452787d5024e))) (q (q (w 0x1d44496874b0ec6 0x136427682c70ede 0x256c58d803b0042 0x19fc425885b109e) (w 0x218452d88150c52 0x214409288530132 0x216430386090002 0x400380090046)) (q (w 0x10402a40078046 0x2c6c36e87d313aa 0x8c42c884f12b6 0x138c42d884b055a) (w 0x49404c886110a6 0x138c4a8800110a2 0x214c01188590d3e 0x2144092809910c2)))) (q (q (q (w 0x1c42a40098002 0x59442f40078012 0xc34b83b28043 0x2644308021109e) (w 0xc2400088510142 0x213c0ae848e8007 0x218c40a800312ce 0x8600087d5000e)) (q (w 0xbec105869710ad 0x214c42583e50a4e 0x2184246849d0912 0x9642880a10132) (w 0x1a5c0aa8c9710ad 0x9e01188590cda 0x82c195852706e5 0x9c0108489087e))) (q (q (w 0x259c427895b1636 0x8c42c88150006 0x2184429800710c6 0x442880a10132) (w 0x9464640038faa 0x13942d28c6b02ce 0x5fc42880a110a6 0x21643ea8003109e)) (q (w 0x293c00380010046 0x12f4117400390aa 0x8ec2c240218e76 0x2cb44de4025846e) (w 0x1a5c2058595086e 0x83c42b86010656 0x2c5c67d83730c6a 0x113442783ef04ca))))) (q (q (q (q (w 0x19fc42c884b10be 0x4cc4298b1b08c6 0x1364010886118f6 0x1ecc011800710c6) (w 0x4428800300fa 0xcac094813c804f 0xf8c09b837319ee 0x2a41038547109e)) (q (w 0x50c10c8b0500b2 0x2c6c013870b03c6 0x31ec099846310a6 0x136401085250046) (w 0x214400388630006 0x13c10c40218002 0xdda013c4630a4a 0x1d1c1f1871b00ae))) (q (q (w 0x3e4054835f0a8e 0x205436e814301f6 0x9c02c884f03c6 0x216434f884b0e16) (w 0x84292800710c6 0x2644298b1b08c6 0x1ecc0118c7b0142 0x4428800300fa)) (q (w 0x1d1c3b2833c800f 0x2b641af85cd0ba6 0x1134427826507de 0x2c6c3d9800710be) (w 0x214c04c886100fa 0xc0108c7b0142 0x214401188590d3e 0x19c08840038002)))) (q (q (q (w 0x1064597800781c2 0x118c00088510006 0x8663d800110a2 0x55451e81cd1521) (w 0x218c26c84e5102a 0x16941a9800915a6 0x19c401188590d3e 0x105442984090cf2)) (q (w 0x215400088510006 0x1b1a000c84f0042 0xe24e852f073e 0x242000c0011091) (w 0x26511887f069a 0x132010c38f043d 0x35c5e4402387b2 0xa624d88ca804f))) (q (q (w 0xa42016c66b0165 0xfac69d403780b6 0x13660380ac8083 0x2972027c89f0001) (w 0x2c4465405584fa 0x1434010405791b6 0x16c0a488c88043 0x1962868cfc80b3)) (q (w 0x2c1202cc059121d 0x1a7c46940718a06 0x2c440040758d42 0x2c4396407d9006) (w 0x2c4461408b97ca 0x154204cc8d30123 0x36ec22a40a185ae 0x29608a87ee8147)))))) (q (q (q (q (q (w 0x2a624c84a11001 0x2342057c46f119d 0x12746c14037806e 0x2ee1a18012816b) (w 0x3162e6868713a5 0x207a065c0ed028d 0x1f1a076c14900b6 0x34cc3e440f9858a)) (q (w 0x436273813e81f7 0x151c2a7819d09a9 0x2a1a08cc38f070e 0xf5c4e241238596) (w 0x2092c5130cb2 0x12429b41279692 0x8c0378a3f012a 0x4a612d80008047))) (q (q (w 0x1bfa074c0e90001 0x2097c61919de 0xa0400040db81b6 0x4de2d085208267) (w 0x209cc2e30001 0xa64000413d836e 0x5160e180008287 0x20a3c29d0001)) (q (w 0x38c000414d852e 0x55614d800081c7 0x20b1c2930001 0xa2407840e581ca) (w 0x34e069800081e3 0x2067c0cf0001 0x37c00040d781ae 0x3ae075800081bf)))) (q (q (q (w 0x20b2c6950001 0x1a6400041698d36 0x5b60de800082d7 0x20c1c27d0001) (w 0xb74000419584fe 0x6d60df80008343 0xbb20dbc2890395 0xb9c00041b98512)) (q (w 0x6fe1728000837b 0x20e1ca0b0001 0x279400041c9943a 0x73e50d80008397) (w 0x20f1cb0b0001 0x289400041e99362 0x7ce52c800083e3 0x20fcc9cd0001))) (q (q (w 0x248c000420b93be 0x8664a58000841f 0x210dcae30001 0x19a4000421d95a2) (w 0x8be5b18000843f 0x2118cbbd0001 0x2f4c000423d97b6 0x94649a8000847f)) (q (w 0x212dcb610001 0x1edc000425f9962 0x9e652e800084cb 0x213ec7290001) (w 0x348c000427f8696 0xa4664780008503 0x3472149cc0d0001 0x349400042978512))))) (q (q (q (q (w 0xa6e3a780008533 0x214ecdcd0001 0x294400042bf95ca 0xb1e56180008587) (w 0x2165c28913fd 0x2fbc00042d1929e 0x4d609a800085af 0x216cc3c90001)) (q (w 0xb2400042dd9bda 0xb7e4f080008593 0x293a127c24f0001 0xa2439542e18512) (w 0xa261448a2c85c7 0x205cc0b90001 0xf7400042e588e2 0x2e005800085cf))) (q (q (w 0x2174c6210001 0x2424000415782ae 0x95e12b800085db 0x2059c0b30001) (w 0x63400040f381e6 0x68e0d18000831b 0x2008c0110001 0xf440004115822a)) (q (w 0x6ae0d5800085f7 0x202ac0550001 0x142400040a5814a 0xb60168000862b) (w 0x192000c0270001 0x170c0d8402788c2 0x248434185a70106 0x181430186ed0cba)))) (q (q (q (w 0xb142a840658dde 0x28625380a08107 0x16020d8ccb70741 0x297c4b1431b8cc6) (w 0x6840aa431f8b22 0x87c2ba4155832a 0x686231861c832b 0x24b2104c6550411)) (q (w 0x143437e421f8912 0xb8416b43218d76 0x364066838885c3 0xce60da8572864b) (w 0x21b219ecd470a69 0x38c088434380ee 0xd6e154886c8697 0x40a1bec2a91289))) (q (q (w 0x1c9a081c6b50dea 0x118422a403f807e 0xcb41f48372870f 0x8e411b8208865b) (w 0x107422d42098d46 0xc41d780ca846f 0x7b409f40cb89a2 0x140c11e41ed8d1e)) (q (w 0xf402282ba8473 0x38c0168250808b 0x1b645b786da847b 0x10642ad82e884a3) (w 0x3cc3ed827f009e 0x60c05c829f03b2 0x3ca05cc29902d2 0x5a405c81f312f6))))))) (q (q (q (q (q (q (w 0xafc17840b98306 0x49c2ad813d0fb6 0x5940fc81350386 0x86c0c1897b14aa) (w 0x2dc2a887ee8577 0xb443ef82d3094e 0x60c4bd80b301e6 0x1f5c15482bb0fde)) (q (w 0x2dc0a982d0857f 0x1f72178c2a902a7 0xe560e787cf0356 0xaf4108813d02c6) (w 0x1f7c3f282f104fa 0x107415f816902d6 0x86c0c182a112f6 0x1f5c15482bb0fde))) (q (q (w 0xe540a9816284fb 0x289a0a9c16d0fca 0x4d413f85b505fa 0xa640b687df02a6) (w 0xaec3f7827d0fb6 0x60c4bd82a10436 0xa920a9c7d70552 0x3cc0ec81f705fa)) (q (w 0x6d42da80b10fbe 0x9f6154813504fe 0x13c43b7874b1531 0x2ab4559803b092a) (w 0x1fc417987dd06a6 0x7643e780b9054a 0x1407980e90072 0x1f943f3869f0fd2)))) (q (q (q (w 0x343ef805b0fde 0x60c52a827d12be 0x1f5c0a987e10552 0x1f7c0b480b3058a) (w 0x295413e895f001a 0xaa40a987e10306 0x2d9419740b98fae 0x229c0ec87f1054a)) (q (w 0x70c0a6813d01e6 0x16c0b487ef0172 0x9f44af800d0fbe 0x60c52a81530fc2) (w 0x2efa05cc7d70552 0x60c0fc81d31a26 0x1fba0a9c2a90532 0x3403b85b90576))) (q (q (w 0x4d452a82c5010a 0x2dc3ef80b90306 0x9f63eb82a905a2 0x1fbc2e682d31be1) (w 0x266400680770576 0xaa4168827d0fca 0x1f7c05c87ed0fae 0x214008899884fb)) (q (w 0x1fbc5c087dc8023 0x1f9416b87e70576 0x1dc4bd827d04fe 0x1fb40c187df001a) (w 0x1f5c15480b90022 0x6bc06287ee810b 0x50c3f282c502a6 0x1fb40c1827f029a))))) (q (q (q (q (w 0x2140b480b90022 0x3ca008c7d70552 0xaa4042801105da 0xbdc6a040118fae) (w 0x33b45678de317ae 0x21635589f90bfa 0xeb430384f10789 0x77c18282a681e7)) (q (w 0x77e162821c82a7 0xfa0cfc59f033d 0x7e1bc8373003e 0xa605480291021) (w 0xfe466814911b9 0x5262c883550b25 0x318a065c0cb029d 0x50a05dc0130176))) (q (q (w 0x3ea099c0cf0266 0x381c46640fb9456 0x53e5568a1f11ee 0x23344648abf1aad) (w 0x9f60b4820a843b 0x208c40281710f81 0x168400641719a62 0xa9e0c18ada8533)) (q (w 0x8620d0c0dd0341 0xa7440e41398272 0x93c0b5881f104a 0x78c0c18139029a) (w 0xb7416180a501b6 0x78c4e041398dc6 0x4e60c4817f0272 0x1f3c16882d9028d)))) (q (q (q (w 0x9b409e8312849f 0x76402f829f133e 0x5cc0bd87ad049e 0x93e0c181e30fa2) (w 0x20140068abd1005 0x2af441042bb9002 0x5cc411881f001a 0x9e416485990576)) (q (w 0x814136813d03fe 0x864034816f0306 0x9e612781e30272 0xaee0b780df0a75) (w 0xafe3dc817b1035 0x2cc16c816900f9 0x11840b842d1828e 0x33c08782d905a2))) (q (q (w 0x5bc15d82bf028e 0x1ec20b8c2ed03c6 0x9e40b8818502e6 0x207a0b8c24f03c6) (w 0x1fca127c8210162 0x5c40c0817703c6 0x514069881a8303 0xa8c10c82d903b2)) (q (w 0x60c0c08147129a 0x6a0b8c17102ee 0x1fca0bbc8670312 0x206a0c0c18902fe) (w 0x37c067801b02e6 0x1f40b9824e84f3 0x43a127c46308c2 0x2a3416342bb82de)))))) (q (q (q (q (q (w 0x5bc12782bb04f2 0x1efc05887bc849f 0xaee0c18ae684f3 0x61413c807b1315) (w 0xaec08580e300fa 0x5456d836f06d2 0x56127816f0306 0x118415fc0b10629)) (q (w 0xb46085811304ca 0x41c13285ef057d 0x9e2083c0df019e 0x118403e818519c2) (w 0xb44083807908c6 0x560b7824f002a 0xbbc0588a8f0f25 0x118c005816f022e))) (q (q (w 0xb42e4807908c2 0xb22005c01501b6 0x60c10d82a303ce 0x2084593800c80fb) (w 0x1a413c817b103e 0x1184231800b04fe 0x5bc00a80db021e 0x5406d816f0216)) (q (w 0x565ec81c48017 0x1fc3e081851009 0x18c015821b0592 0x2c0b780df0216) (w 0xaec2e488668057 0x18e06d810b005a 0x20140c28ce10f81 0x2c0b7802b00c6)))) (q (q (q (w 0x45e1148afc820f 0x41c067897b02ed 0x5bc0c1882300c6 0x45a031c02b0016) (w 0x2d9417f81c30f16 0x5940a9814703f2 0x43455941078306 0x3fc0a382db05e6)) (q (w 0x36c01c880b016e 0x45401489670d06 0x1fc4098177020e 0x36c07180cf0302) (w 0xac005817102de 0x6244dc407f8312 0x41e031807f031e 0x41c0c1821b047d))) (q (q (w 0x1e9c12c8ab2821b 0x86c0a382f30242 0x42c0c1805d19ae 0x1761618115005a) (w 0x5415d85c90f71 0xb4083810d00ba 0x18c0c7807f0216 0xac005817102de)) (q (w 0x36c03e810a802b 0x540b9817f100a 0x42005c16f0016 0x2e0058015855a) (w 0x67a015c6b511c9 0x117c2f7405d82be 0x29943d0805b0f56 0x66c64840638f3e))))) (q (q (q (q (w 0x1c6385807080fb 0x65203fc5bd0c1d 0xb34173410782d6 0x45e34081d6821b) (w 0x8220a9c5bb17bd 0x1954122415f8476 0x486142812082e3 0xd7a079c35901e5)) (q (w 0x1a8c04241738d4e 0x5de23085ee810b 0xe241c683930616 0x6a0bdc7a100c6) (w 0xc2c1618259188a 0x1e7c1c4838d0726 0x1e8403187930c82 0xe341c9817b1ab2))) (q (q (w 0x6e3cf8a650712 0x15d2031c5b50159 0x19040bdc16b036a 0x18e03183230652) (w 0x1e7a0c2c10b0fb5 0x1a40c2419583b2 0x5740b38d390b8a 0x134c3c888670262)) (q (w 0x10f40ab84630912 0xc9c1c48393071a 0x38c0f4879f0f56 0x1b04191864102d2) (w 0x5ea0abc0ff0036 0xa443c8415d8b6a 0x1e3c00d81570f26 0x2b4191832902ba)))) (q (q (q (w 0x219c0bb808a815b 0x55c3c980ad0932 0xe341c983890036 0x1f1c1468cb28117) (w 0x2b61988499046a 0x1e44031878f0b56 0x1904045401b8036 0x20a045c56d00c7)) (q (w 0xd4c0b94083816e 0x576689808a82af 0xaa443d416780ce 0x5de0ec808a82e7) (w 0x19c03081ef02b9 0x255c60a882c82f7 0x16c3ef4185956a 0x19dc4f941c58fde))) (q (q (w 0x76c15282a305e6 0x13d40f3c69d03af 0x7be030808a83d3 0x7a615481e9102d) (w 0x13d455982f910e5 0x209c221838311fe 0x16c45441e983d2 0x161457681848413)) (q (w 0x3b4417881d06a6 0x18a434e813709ea 0x7a42d085fd0af6 0x325466e811c830b) (w 0xaa41a5411d882a 0x8d60b6805483d3 0x3252062c1af0189 0x7345f4423b98e6)))))))) (q (q (q (q (q (q (w 0x17f4101812d09b2 0x91614184f8825b 0x3722127c2a303fa 0x5b40b1425987aa) (w 0x105411d427981be 0xa360248c948477 0xa8a15dc1db02cd 0x1520f0c2a503c2)) (q (w 0xafe46f82a9036a 0xabc1bb84f91935 0x2a642fd8a87007a 0x1aac554877d04f6) (w 0x172c15f82af86a6 0x1c4445f82d3041a 0x10e41c2874d0dc6 0x22b41a9803b01e6))) (q (q (w 0x238c445808511ce 0x23a4006867f0d42 0x54a106c443015e 0x1dc42f085cb055e) (w 0xe143a6820d0952 0x22b41a984390076 0x1c44079800d0d56 0x222c04288e70dc6)) (q (w 0x23a433f88e30d42 0x2164378443015e 0x2140a9c5a51159 0x21416b88e0810b) (w 0x1840b3408588e6 0x38c05888be841b 0x76c2d981fc855f 0xb0e2398182857f)))) (q (q (q (w 0x281c5548473138d 0xa8c0ed81d911c2 0xb0e00688bf0586 0x16cc30881db1a91) (w 0x21bc15482c685a3 0xb640e682c285b3 0xd940ff42c3915a 0x76c0a988e085b3)) (q (w 0x54c10681fc82a7 0x23aa0a9c2c30b32 0x54c1378085106a 0x11cc157827e810b) (w 0x434062415391be 0xaa40b4818300aa 0x54c2d3800d117e 0x23a4437808511ce))) (q (q (w 0x20ac02ac443015e 0x2be02f8c20810b 0x7da062c1e103f5 0x4ba0a9c29f05fa) (w 0xac36b81f90756 0xae0b286b50bd2 0x7e45ba86190641 0x3642015c3910056)) (q (w 0x31c113812f8b6a 0x12d45aa886b05c6 0x1fe424485e30a1a 0xac1c88159098a) (w 0x20cc27c41e189fe 0x4bc32681bb03ca 0xeac43580c70b6a 0x178c0f08b75045a))))) (q (q (q (q (w 0x56426287f90912 0xae27f802b0722 0x67c4d083511949 0x13e418f412f8aaa) (w 0x184418085b303b6 0x184419083910fb2 0x84409e81fe82b3 0x7da023c1d5008e)) (q (w 0x9646b041d5827a 0x59c04581e194e6 0x42603080670212 0x22a0b3c5b317c1) (w 0x4e00980170032 0x2f9a00bc4c10962 0x4ea00cc12f0926 0x18540b382690aa6))) (q (q (w 0x19ac69e413b8b66 0x7240a281c306f6 0x59e10281830ff2 0x7240b380d302c5) (w 0xfd408c41678ff2 0x7962da83388233 0x2be20b3c20502cd 0xd44060804506ae)) (q (w 0x27bc4388555171e 0x169434f868910ea 0x17940f2404590d2 0x27d412140c1867e) (w 0x7da0fdc6110c8e 0x2a5c0094047808e 0x1b7c4ed87f883ef 0x1cf2106c4890936)))) (q (q (q (w 0x8c22d42278a2e 0x1364204826d0ff2 0x14bc21487b502ea 0x8341f580930a6a) (w 0x21ac4348879102e 0x20d410286b50552 0x17c405b84730d0a 0x20d40bd82270216)) (q (w 0x1c542db86910d6a 0x4d410d81f882f7 0x5ee38a85b702f6 0xa8c37a81cd155d) (w 0x19dc33a855311f6 0x19c32042438d3e 0x8ac0ff406180c2 0x69c02e4225844a))) (q (q (w 0x30941ab88930366 0x5f44fd80931342 0x1ed44f78a23033e 0x21a443c881710e2) (w 0x89c07d82a910d6 0x6a441a811f0d6a 0x12c04a405d8d0a 0x7fc0fe82290492)) (q (w 0x11ca025c06904da 0x1ad4113804b00ba 0x6a4121817b106a 0x10c07f80050e2a) (w 0x27c2025c38b0886 0x21ac4348879041a 0x81435a82a900bb 0x20d42f8869102de)))))) (q (q (q (q (w 0x24e2db84730e2a 0x288c26c866b1805 0x21c415b805d07d6 0xaa4435886910f2) (w 0x90c08f82050d6a 0x20d411287150352 0x4240b7809308e6 0xb52025c04b0716)) (q (w 0x6a4025805d8552 0x4f40e1404b8e2a 0x86c10c81f90127 0x33c059409582ca) (w 0xb1c06f817681f7 0x59406fc0fb0166 0x12e38a804b023f 0x17e0ec805f03e9))) (q (q (w 0x24a025c04b1529 0x252049c165037e 0x3632025c7150096 0x271460982c107ae) (w 0xadc29a84d90912 0x5de434887907d6 0x9b4037824916e9 0x1fe43da82b300d2)) (q (w 0x5dc0b7817502fa 0x81c1028021102e 0x8142ab83090552 0x174239804b106a) (w 0x145c70d405d8352 0x8dc02f879e82ef 0x1364136807d0046 0x5f402087f90f6a)))) (q (w 0x14d40dd816f02ea 0x126405383eb10e2 0x21ac4348879102e 0x20d40bb82a910f6) (w 0x106239805d0096 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9298118361792853803060),(1,4612235521360111845453),(2,548888),(3,118761551241349),(4,549710361374932199328688185364),(5,4362502177),(6,6980034645),(8,1245208),(9,14631420108),(10,1245249),(11,139103322218702),(12,11327953591190840475725988886535497305615761948701),(13,5387052824447534407733),(15,1012666387158558897180176982034),(16,9445881515601102069975),(17,69520577224711166858862737),(18,4353900032386247565359),(19,1148541614736203929),(20,1135023664799686749),(21,77380661434357071298093120),(22,14161182772),(24,14228693133),(26,73753035317191154599231637),(27,139103523487844),(29,4686036001855420047430),(31,1144053407936053374),(32,631421964071232016383688777781),(33,876630),(34,68913383867973635204972569),(35,8560127016499953066036),(37,9482775003748521214164),(38,72544072545535535401287812),(39,1148555904158957620),(42,123155570753623),(43,138552828133500),(44,131949717749847),(45,16980287575),(47,96768030285959),(48,84122438541365),(49,84122438516868),(50,11601985144105999387971564487996430128260393115679),(53,123709554892945),(56,1148550411231879340),(58,15436791927),(59,14362001473),(60,1013428674085724308),(62,86321931624581),(63,38085258954455229361668140),(65,851262251578654805),(66,123151745474625),(67,9445881515600565166270),(68,807168341448901064183173947460),(69,9798992004),(70,126459138875456),(71,959354692097482897),(72,126458065109079),(73,16979959860),(74,17114832948),(75,572010485164662857),(76,126458200227942),(77,139645896450142),(80,562996686222499860),(81,67103352950389459456270356),(82,138546787024920),(84,954848891298914397),(85,10884056434532395089986),(86,37782769240641387679522869),(87,6493974577307047788679),(88,712789),(89,16375775284),(90,2576175538225075449395465035399212),(92,16174481432),(93,72846340952475784269037701),(96,72846230222468997331918900),(97,8191138089630942093469),(98,15570616456),(100,76775645027646455489609894),(101,5111721881338158100702951367671948),(103,84122639949876),(105,86321663205428),(106,117108659953811),(107,117107988783156),(109,86321931657268),(111,16375816244),(113,117108257234996),(114,86321663090740),(115,1013428127551504537),(116,117108525670452),(117,117107988668468),(118,139098824826910),(119,589877),(120,7822122130718134927413),(121,572025879065714767),(122,118207768682603),(123,968376734893375635),(124,851249055560015940),(125,134150687449140),(126,15301681216),(128,1157557610485874752),(129,9408979022452981727423),(131,8560320682279046381620),(132,1035946122600980617),(134,73751042726502088359551037),(138,138548733771828),(139,4686036001857030864941),(140,5192920853160710126721501322928281),(141,1080922741421121609),(142,1035946675981164734),(143,16979796020),(144,76774538038323107482206355),(145,21104030009139817823116671344592650269),(146,77380661434343326463181007),(147,1098981675117879348),(148,1013428127953821748),(150,65289926931163701987573863),(151,11327953591190840475725988886720005280399106801730),(153,1098968479300739124),(154,15369470004),(155,572019281996005463),(156,9408276362493344096280),(157,633898146417930437923384893508),(158,11611185204),(159,287234129043011769866463117318),(160,8486515702584237514889),(161,1098976176620339252),(162,95118292983860),(163,1556532),(164,77077581330138584218648710),(165,1148541614467260563),(166,1098981675118002228),(167,9371972926716114599996),(169,1044939029345517732),(170,9002853371271070253108),(171,10847153946333620658249),(172,9445881522748665946327),(173,725165861937872949),(174,11141169284),(175,572014334193311791),(177,103365100077108),(178,16980549684),(179,631417430045776427684521738268),(180,16443416628),(181,16443547700),(182,11074052148),(184,77077212210552893074104390),(185,16912449589),(192,711654509541597217),(193,1466420),(194,711638567696916533),(195,21104030026468258290026874974685863966),(197,562996686692261913),(198,1080950232232017972),(202,91819019894848),(208,123709353599129),(209,1031441424602669108),(212,16108011625),(213,4612140928723895877661),(214,572004985794191385),(216,157908632469606153735387795772670807883796),(218,15369281588),(219,1026915284114505781),(220,138551149953077),(222,139100905775156),(226,684615318920396824),(227,572010485164269593),(228,851275991380033564),(229,139098758094900),(231,103915527053364),(232,1040450275608535175),(234,1044931882184392756),(235,1040401340830564439),(239,124805576106036),(240,1035946675980787859),(241,17114062900),(242,1085497267937902644),(243,127002116603991),(244,972894627769155649),(245,122060220833945),(246,8052379083746471807875246555832326),(247,84122438541444),(248,1098976177224319028),(249,76171329507115004100509748),(251,633898146196763218805878522016),(252,139100905914420),(253,633902378396466153429483135184),(256,152464114477142015958780081212701322723377),(257,572019282063188062),(260,139094060073032),(261,139654352502836),(263,1153061709319479348),(264,12483674284),(267,20605326119329653072614739004164243522),(268,17114169396),(269,1433652),(270,5152326320067437785970676999987248),(271,995365345026801724),(272,77077544414126391080566975),(278,1148557009375371469),(279,968361341596360756),(280,134698496589876),(282,117108257103924),(283,122060220711059),(284,9408979020803848462388),(285,1035946675981164678),(286,1013430876732858420),(287,959364588843016244),(290,16174702769),(291,131948576833633),(293,122057536045215),(294,134705074340055),(295,132506721763464),(296,633901773896676373164203671724),(297,1148550411634614491),(298,77078356133924276428005582),(299,117110606028852),(301,968358592548855860),(303,1031422181739896884),(306,689132665597231156),(309,14227767321),(313,9372026958370261155984),(316,103364361756724),(317,563017030409134125),(318,139652272128052),(319,15369142324),(320,972865490711109684),(323,68726724976693),(324,9372085527150213128245),(325,563013731471810620),(326,972895731307323527),(328,4612140932572992053300),(329,959376132037197876),(330,67793163363561775000773786327532978220),(331,954848892909838389),(332,62129319895125),(333,125904350126132),(334,4612140935321771122740),(339,15503253556),(344,572022030170824763),(347,1080987062179987488),(348,7933045760949343543328),(349,127003861786758),(351,132506654736520),(352,9445881522748867199196),(355,1359924),(356,783716505653289012),(357,702645110458195989),(359,131956697014336),(360,17114734823),(363,1892404),(364,1148545463697670280),(367,139098758209588),(368,1892377),(369,860291444220592181),(370,9445872508950931685428),(372,1126034062429536308),(373,17047404663),(374,1105972),(381,109411675840564),(385,436895898267099168),(396,1144037465621373086),(397,4353927054535982473254),(398,119990241451739539671605252),(402,923324245542609030),(406,3837359663229853835334),(411,9445872500154771898583),(413,563009333828001883),(414,7895715423638069624864),(416,68726725247036),(417,1753174),(418,436899746758778905),(419,14363033664),(420,125358017388676),(424,35667149065323535231688772),(429,14362001461),(430,6815166954715201037145109479039009),(437,9335137998564702724284),(438,126457663250566),(446,7969682565358747557918),(447,1892542),(448,2576145827664243249198766473297964),(449,139103657705574),(450,15053020595190753755202),(451,1013431976379170969),(453,15435874357),(456,1148557009375387855),(459,4169428079254102941764),(462,1315888263718934519317765975056380345352470551),(467,9408884439714182652111),(468,954848891298807869),(474,508960090045538321),(475,972894631259168916),(480,117654724190272),(534,50583239688212),(540,572013783632502857),(549,572004986935042073),(569,15033172021),(578,707149264137011284),(584,3837359656632313847816),(635,1035946126090641542),(636,16174760113),(654,1044962122512515238),(655,9371954918371362455710),(657,8191345248066774179987),(668,96768164429861),(674,4169432579004164341805),(685,15436906723),(697,1062977070777794724),(700,10200981528),(702,1044962122512343215),(717,4686036006804967432240),(732,562996686692261908),(738,725163654659670032),(739,123709756735703),(744,1040455223410417817),(746,896314743211597958),(757,801697365299486793),(785,9003042556542897758381),(792,14227767349),(800,80273342496821),(808,54432000286740),(816,15435898944),(818,72845455265533977341075592),(819,76473782494107422701117597),(882,8194407951708271570803958917775410),(887,69826371108926),(908,436900846605959197),(911,563017029805318204),(915,1842008532686258180),(922,707149264069992584),(923,118760477499525),(924,137997233078366),(928,140202431144134),(929,3252517),(937,1783483730447679532),(938,14905541226988472623148),(939,1842030525603495980),(948,4685941425714831745097),(949,3252551),(950,69827377872990),(958,495452590638293065),(959,3318097),(979,1143994578694602878),(995,563003285440069692),(1036,123315119605163336223219774),(1050,2089132),(1057,563003286044024861),(1094,15436906601),(1102,4685981958110806810655),(1166,1144040764491153513),(1168,69825297276990),(1172,140192564805662),(1181,891803996355960967),(1187,17114120351),(1194,1458239),(1212,262470492037476332793191841836),(1213,1458311),(1218,1556615),(1224,1085494512312918103),(1227,9445872508949925167261),(1231,17114325164),(1232,4280113056093489889316),(1233,725165861937872960),(1237,1728678),(1259,1139531116677685405),(1261,139100905914525),(1265,1433759),(1268,17614238568165740544017971682778382365),(1269,4280059003001081602077),(1270,436895898602479645),(1271,125350030385216),(1272,508960090381426720),(1278,454914145604223049),(1284,9002984002601855647813),(1295,68725651431484),(1304,85768416796697),(1312,1126034062429560979),(1322,1892530),(1323,702630265642000437),(1325,572025877991792671),(1332,562996688168853533),(1333,139650795937950),(1338,3837377677628094578708),(1341,1026867449788104724),(1344,13356122247),(1347,314470321470415540720478142508),(1348,4686036001307006525513),(1354,1245237),(1360,118757994471557),(1363,127005539819679),(1364,463926292795432998),(1366,69827377725500),(1369,69827377741886),(1375,8855473099851636269140),(1378,463918595878494230),(1385,463922444504809545),(1388,508966136420106257),(1404,56631627399206),(1411,9298194926832661831741),(1412,1134992872836702269),(1418,563003286043746333),(1424,10201071669),(1432,138553766846531),(1442,140203907670245),(1447,3726656680789190877209),(1454,15504023750),(1458,12819202207),(1460,522470889196527684),(1462,572010485097603104),(1466,119860593524800),(1472,4612194981816908292169),(1474,572025879736918076),(1475,563013731270271035),(1476,563013731270221853),(1479,563007134804648013),(1488,468429892288651341),(1489,563007134804615245),(1490,1004420922859847710),(1500,1157494381789184064),(1504,123314344747336099095494722),(1515,572022031244599355),(1525,73752887684684622807072900),(1526,515036254945552998896938057792),(1531,122408425186410819356295234),(1532,119688342092277903713206338),(1555,562996688168656921),(1564,12752142511),(1579,1139532208202579996),(1586,972875386315767943),(1589,508960090515644448),(1590,118761685827750),(1591,16912449561),(1598,9224471041622993944754),(1610,118761685950662),(1616,436900846605934617),(1620,1153061707239014572),(1625,454914145604149268),(1630,725165861937610782),(1640,9445881521099398504670),(1641,436900845800644625),(1646,118761685926095),(1651,999917878962151559),(1653,1013431976379072665),(1654,572025879736934462),(1666,8486515706432528638086),(1673,1360019),(1686,4169401057655868620831),(1697,119688268305299409180672066),(1701,15973802213),(1703,1458351),(1704,16980598956),(1710,17046683701),(1712,122060287959187),(1713,17047535735),(1717,38387896309805347112812623),(1719,1044962122311327879),(1728,117661570228361),(1740,720662262310830213),(1748,508950743257497668),(1749,7342313103625336520777),(1752,122060287959206),(1762,1013398437112578076),(1767,722992045628808589561739771908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xaa402ec3c110d5 0x15446740a78352 0x10602080a682ef 0x83c049813504a1) (w 0x47e020811e814f 0x19c13c822303fd 0x16dc095825b0116 0x81c09e816b0592)) (q (w 0x86410d82ed01be 0x12c010812b83c6 0xcf446c40218082 0x207a0bdc00d0932) (w 0x22a446488bd1a5a 0x78c005817702f6 0x47c08a802100ba 0x21a010c1a90082))) (q (q (w 0x2a52020c5170612 0x59405340878042 0xfac1a240a78d6a 0x21e43eb88170932) (w 0x5443d886b10d2 0x201208fc1e3014e 0x9fc162818d0316 0x23a45c088df026a)) (q (w 0x238445688e70fc6 0x29c176811f117e 0x860258021010e 0x7e05e8425003d) (w 0x23b2025c2150a89 0xd040b885cb03ca 0x136429a83710d96 0x109c19589fd0a62)))) (q (q (q (w 0xc3c3418499143e 0xc5a043c2a905e6 0x1d5c1a682d3004a 0xa5422d88ed100e) (w 0x4f4164866b02d6 0x86410d80df0426 0xf945c3853109b2 0x18a414e853507d2)) (q (w 0x10c07f80050d06 0x25408a80870932 0x96154800d00ee 0x4f41648b070e3d) (w 0x195434f82190436 0x25408a8499004a 0x13a410040258552 0x210c14583171746))) (q (q (w 0x1ffc58488af1712 0x4f416482f302d6 0x86c29a82a101be 0x9449481830432) (w 0xaa404a81150932 0x3fc00286830c52 0x96010800d0086 0x9407f82a90271)) (q (w 0x21e0b580de804b 0x96012888d0552 0x41c0b1832b01f1 0x32a05ec5b5036a) (w 0x1f1c21682c5016e 0x32e24c832b0062 0x252012c0250029 0x2a415c40f98552))))) (q (q (q (q (w 0x73433582c915f2 0xb1c46080df027a 0x21c10c821b0016 0x7fc033808a8017) (w 0xb240aa8269008e 0x5ac09985b501b6 0xaa40054047836a 0x9446180f91196)) (q (w 0x60c2f588c08017 0x22f41548067810e 0x22a4461800b0153 0x1d02005c015004a) (w 0xe641968b75069a 0x27bc4388b69025e 0x1b0438383910056 0x1a0c43280210c52))) (q (q (w 0x21cc2d2805d0d3e 0x96005886910d6 0x1ed4138806905b1 0x16d424c853507da) (w 0xae2d280ad10e2 0xc406581b90465 0x9bc2f381bb0ae6 0xac0b788350b6a)) (q (w 0x169401080ad10e2 0x9443d886910e6 0x16e2015c00b10d6 0x1fe405b803503be) (w 0x6d40b58047017a 0xac14e88710b6a 0x21ec434886b0042 0x2f2015c00b004a)))) (q (q (q (w 0x2a5424c81350106 0x126401587d7008a 0x21ac439802510f6 0x2012005c0210016) (w 0x237c09e81ab0592 0x45404382190436 0x21bc00a8473012a 0x2e00588bf115a)) (q (w 0x122462b840913d5 0x95412682c1024a 0x21ec28184610e12 0x2c29282a9068e) (w 0x29a46e240218d06 0x11841c381130812 0xd1c281814b00c2 0x2a5400580210552))) (q (q (w 0x96013812a8043 0x2c0588077002a 0x943eb40278042 0xc638480a68057) (w 0x1fe4176818d04fd 0x21ec5c0818b10e2 0x21cc43c802b0062 0x2e0409a88708057)) (q (w 0xac162803110f6 0x9c1a3887310f2 0x22aa013c0210016 0x21a40108015004a) (w 0x86013800b0162 0x8443582a90049 0x8443580150016 0x21ac0338014804b)))))) (q (q (q (q (q (w 0x22f443582a91186 0x8601088a9004a 0x9633c8a8106d9 0x11841c38ceb0232) (w 0x5404a8114804f 0x1c2c013402b8552 0x1b0400585030042 0x1da015c0150056)) (q (w 0x92018c02b0162 0x9c1c38ceb0722 0x52012c5030e16 0x22a4461802b0152) (w 0x9401040278062 0x96013800b068e 0xae1a382ab0471 0x129c16281350089))) (q (q (w 0xaac09e81670316 0xac43d887300e2 0x21ac1a380250fae 0x2e0058021004e) (w 0x8632080611b31 0x172012c0c70141 0x9e43488790b5a 0x35bc0ed82bb0189)) (q (w 0x882015c5b10ab2 0x26ac33b88711b56 0xfac151802b054a 0x21a443c886f0fae) (w 0xaac00581db0552 0xc415480268063 0xc61548346804f 0x1f5a01ac4611b61)))) (q (q (q (w 0x140c01a82a905c2 0xc400581db004e 0x1160058b45004f 0x1b8c43d8bb902b1) (w 0x21c42d580ad0c52 0xaa4434886f008a 0x21c2022c00b004e 0x17443485ab168a)) (q (w 0x2c01380450552 0xe9c1fd8012808b 0x140c668866f03f6 0x11401882530e16) (w 0x9e00580270b66 0x64c037826d013d 0x2e16b800a808b 0x77449d4027804e))) (q (q (w 0x2bc242404786ce 0x9e013863080bb 0x14740a480490189 0x1260ed85590b62) (w 0x752005c0270015 0xa7c180899f09f2 0x9e2d9818303b6 0x472020c7150081)) (q (w 0xa340f4406788be 0x1c600584f708be 0x20e07481f11951 0x2c82038c0710029) (w 0x1c404a800b03d6 0x60c0b48082810f 0x27c425087f90556 0x21ec020881702f2))))) (q (q (q (q (w 0x7ac3eb80870e2a 0x21bc43c88690016 0x5bc15b404180e2 0x13dc22f828d0226) (w 0xada041c00b0fae 0x13645d2808302f2 0x1b8c038886f0082 0x2c0f58a948083)) (q (w 0x21e1b6845a80e3 0x1982050c2a90ff1 0x405940a78552 0x116a000c2ed02d2) (w 0x5a420a80b30526 0x1c6005807105da 0x20a031c0e100c5 0xaa428184d906fe))) (q (q (w 0x131c081822d0556 0x1c4289850d0026 0xaa443d800b0d26 0x20c04a80008107) (w 0x2c543fc40018016 0x1c689804c8107 0x2a54020845f03b6 0x1c4281800b082a)) (q (w 0xedc632823a809b 0x2a5422f82d101ba 0x144c28680130016 0x20a026c04d00e2) (w 0x403884d90552 0xaa45d24001809a 0x11cc03886e30002 0x102000c0710a06)))) (q (q (q (w 0x1c4000850305ae 0xba437c81468083 0x10406080270ab6 0x144c2868013082a) (w 0x2c000816900e2 0x9e1668a568003 0x6043fc8175102d 0x13ac4eb88168083)) (q (w 0x415b887d10f6 0x27c2026c2a90a4a 0xaa443588790932 0xac412404d809a) (w 0x2fe43b580890662 0x15ec221881f092e 0x1c627584e707d6 0x27a2041c49b0141))) (q (q (w 0x20040af826117ae 0x87443588c3157e 0x46c6ae84e70106 0x358c1f5853518d6) (w 0x136401c8086812b 0x31c38c8097027e 0x2324488880f0936 0x408d841b071e)) (q (w 0x11ac00080950d0a 0x14d40418630812b 0xac47940a987d6 0x203c24d80c71966) (w 0x13404a80a91192 0x1fbc4eb87ce809b 0x13ac24c849b0fa2 0x1fb41f58c6b0a6a))))))) (q (q (q (q (q (q (w 0x402687df0fe2 0x26ac22d404d800a 0x1e9a04ac36303b2 0x8da056c0cd01b2) (w 0x14c0308377069a 0x2f60008d5c815f 0x3062fe8009042d 0x209a063c3eb10e6)) (q (w 0x13ac23684d90182 0x7c63584970932 0x3061f585351782 0x2f04154801f018d) (w 0x13641dc8499092e 0x14d408d80bd08da 0x143188c6b07d6 0x116c1ed85968197))) (q (q (w 0x76c15189ab0cee 0x21e2065c0cb06c2 0x4c06580df8552 0x25400d404d809a) (w 0x134077409581b2 0x1c4060404d8556 0xfac29a8c6b09ce 0x3061cc80c680e3)) (q (w 0x42c39380390649 0x108c10b86e504ee 0x15ec04480090666 0x1c429180610182) (w 0x13ac26c8443197a 0x1dac5fb82a90912 0x14d400f849917f2 0xe6426e838507d6)))) (q (q (q (w 0x143428c6b09ce 0x2f412382a90fae 0x37c154886b009a 0x14d2004c0ef0556) (w 0x2a406f404d8106 0x182004c0ef0012 0x76c12780719a26 0x25408540838b66)) (q (w 0x21ec4eb85230026 0x126424484d9102e 0x21c2009c4eb197a 0x8cc0d781bb14ea) (w 0x276c061826f00e6 0x21ec00985e90496 0x126465e84d9102e 0x7c15480af09d6))) (q (q (w 0xc0c5b68005070a 0x3d429a84e709b2 0x84406680f68027 0x9c40228bed0cca) (w 0x171440b87b500d2 0xf8c15480458262 0x15e4275801307da 0x6da009c0bd0012)) (q (w 0x17c12780738b6a 0x42c066801b032a 0x226138819b00d2 0x9c404f806d00de) (w 0xf8c3da80690336 0xfb415487d70a66 0x18c400480130a66 0x1fe2009c0ef0556))))) (q (q (q (q (w 0x204043406d8936 0x65c04e8409057e 0x205c4f6806904e2 0x13ac26c87f90f6a) (w 0x7b401c82a90fae 0x1341f183ed0a4e 0x139c181800517f2 0x10c0048013017a)) (q (w 0x1c6405040098886 0x18c415580130012 0x9b4011400981de 0x26140ec805116ca) (w 0x42c056804700f6 0x63c41887cd00d2 0x43f8816f02fe 0x4c000887c8027))) (q (q (w 0xa8414280208027 0xe400d4021930a 0x2dc06680d9027e 0xac438401b8d0a) (w 0x21e4101806510e6 0x1bb435980010136 0x84179848b0d3a 0x2440b852902de)) (q (w 0x84c35983808047 0x2d9437686ef10f2 0x5bc011802105e6 0x125c24582a9000a) (w 0x1a7400085290136 0x222011c0090026 0x843da8a6b00fa 0x5bc000881702fa)))) (q (q (q (w 0x199c4908a7a8073 0x8439c82f3060a 0x20641b9404790f6 0x8400f842505e6) (w 0x140b78039008e 0x122415480130d3a 0x126400485290a5a 0x42a00fc023092e)) (q (w 0x13642958023815e 0x544022404782de 0xfb41f588790072 0x6c023852f07c6) (w 0x4c04b84430086 0x1f5c1548009003e 0x4e15580ef0552 0x1bc136805d0215))) (q (q (w 0x207c3de8b6500d2 0x21ac0b7817f031e 0x243ef816f0042 0x21f2009c2ab0026) (w 0x6e00088130312 0x160c4f7802b10e5 0x116c1a68377007a 0x10a4216813f0812)) (q (w 0x1a1401180b70ca2 0x11a416580a2803f 0x1a740b78525003e 0x14ac27384d90d0a) (w 0x2400d82a90a52 0x21a400984430086 0xa144aa401f8552 0xbc21480f11242)))))) (q (q (q (q (q (w 0x1a4085809f016e 0xf8c3da887904e2 0x1b429783eb07da 0xaa400f868502de) (w 0x1f5c00480130036 0x28c415488690552 0x21aa00dc0130012 0x4c00d88010312)) (q (w 0xac33040098012 0xaa43eb800901fa 0x29ac17140098556 0x21bc24c887a8027) (w 0x344030401b90d6 0x86351812c803f 0xd9c08885d503e9 0x15d2011c06104e6))) (q (q (w 0x19ac33a87370382 0x339c66e8d610116 0x182015c4610a02 0xbe089810f019a) (w 0x18a01cc0610215 0x35401c403d81a2 0x44a01cc0dd0322 0x66403c801f803e)) (q (w 0xd74297404388c6 0x11e1c188fe808b 0x136439899110dd 0x14643e800110d9) (w 0x12741b983a30681 0x4468405d87d2 0x2c01f406391ee 0x19610488aa807f)))) (q (q (q (w 0x1b645580011175 0x712037c00b1199 0x20c54a40798162 0xe2c03ec0df00f7) (w 0xbe0178a948103 0xa8c63680230549 0x76c2e88d1300d6 0x18a454a84610002)) (q (w 0xaa4439835b0102 0x2061668b848047 0x15a011c02308e5 0x10c40b40838512) (w 0x5440c24087952a 0xaa454a8055010e 0x20a044c07d0046 0x8c37184430102))) (q (q (w 0x1f404488c1068e 0x1f601180b10886 0xc72040c07b059d 0xd3c2798da9066a) (w 0xa1c317875300fe 0xfbc56c825d04c6 0x21ec3da88690b9a 0x1a84035887110ea)) (q (w 0x21e4040808708c6 0x1bc154805b00f6 0x8c02a807d0162 0x15f40fe4055952a) (w 0x2d7406483d71b02 0x15642d881db1a96 0x7c08740498092 0x1ec024401f952a))))) (q (q (q (q (w 0xe2c011844300aa 0xf415d81108093 0x10201ec45f03a2 0x31ac3da816f011e) (w 0x21e440b84e5076a 0x21a40ed82d1128e 0x12454a82a910fa 0x10615480510af6)) (q (w 0x12402084e303cd 0xf443640418af6 0xf654a82a90082 0x75a020c00b1ab9) (w 0x138c01e800b05d6 0xf4020857b0092 0x12401e800906b6 0x12443da403d8af6))) (q (q (w 0x10654a805300d2 0x1ed2024c03d0715 0x205c2728cd30e6a 0xe654a80dd0072) (w 0x2b4c562865d0739 0x128402e8a1f0d96 0x10401c87f9004e 0x2a5407f8875000a)) (q (w 0x1a1401e887306a6 0x1060388a948073 0x16dc27c8539051d 0x4440628301016e) (w 0xf43428a95054a 0x73402082a304ea 0x2822020c55d1552 0x18408283750832)))) (q (q (q (w 0xe5a029ca9500a6 0x188c43c832b07de 0x3140fa86770b6a 0x6ec06881950546) (w 0x1a5c41a8111000e 0x104438869700a6 0x1ed400f89a3004e 0xe40bb846300d6)) (q (w 0x198443e886906a6 0xf403a8a9510e6 0xd6c02d81730552 0x10654480ee8073) (w 0x125407980ab02ad 0xd4c27a803b155a 0x21d443480871b8a 0x67401380ff000a))) (q (q (w 0xaa454a8463003e 0x169452d881c804f 0x5dc02180270cc2 0xe401e80490082) (w 0xd6c02d8173152a 0x16943b440278062 0x8601088788063 0x694133856b00bd)) (q (w 0x10dc06e830d0692 0x31433682830632 0x2a040b0851f0222 0x1c66e810903b2) (w 0x13dc03381eb192a 0x2422f8415003e 0x2a54000803d0a4a 0x29ac0394007804e)))))))) (q (q (q (q (q (q (q (w 0xba004c1f5018a 0x7e0038a9502b6 0x3c0ec80091309 0x11ca004c0270002) (w 0x1c54a800f88c2 0xdaa00fc027003e 0xa5c06280130c7e 0x40ec89850012)) (q (w 0x34146364013804e 0xac05d402f806a 0x129400c402b8b6a 0xac4f78871085a) (w 0xbc0f080f10066 0x21ec00984f710d6 0x358c07f80050d0a 0x110c011803d0002))) (q (q (w 0x1c43487f90b8e 0x9c08880b70c52 0x9141514013952a 0x4a004c1d90012) (w 0x2427b886b004a 0x1fe4013803d152a 0xf40a080608013 0x22009c027152a)) (q (w 0x11cc00981510552 0x82004c007003e 0x110c01180090552 0x11cc2308007004e) (w 0x260038027152a 0xdf200fc00708e5 0x1c54a801f0026 0x2a54003800f0012)))) (q (q (q (w 0xaa40284007804e 0x1e0138443000e 0x1e003803d014d 0x263be8439150d) (w 0x9fc0d180d70115 0x3e003818305da 0x4e00380e304f9 0x51200fc0070285)) (q (w 0x1c0a34021800e 0x96003814c8047 0x33a013c00702c5 0x1c06b402b800e) (w 0xce00380ea805f 0x5a201ac00702c9 0x1c0b54039800e 0xf600381828077))) (q (q (w 0x722020c0070379 0x1c0e54043800e 0x14600381ce8093 0x7e2029c00703e5) (w 0x1c10d4055800e 0x17e003822e80bb 0x8c2027c007009d 0x1c11f4061800e)) (q (w 0x1a6003812680cf 0x97a035c00704b5 0x1c1404071800e 0x1d6003829080e7) (w 0xa7203dc0070535 0x1c163407d800e 0x206003820a80ff 0xb7a041c0070591))))) (q (q (q (q (w 0x1c1724087800e 0x23e00381288113 0x2ca04ac00704ad 0x1c6e74097800e) (w 0x27600382fa8137 0x29204fc0070355 0x1c01640a1800e 0x28e00380d2805b)) (q (w 0x36a052c00704c9 0x1c07140a7800e 0x2ae00380e48153 0xa9a056c0070369) (w 0x1c0b640af800e 0x2de003823c8167 0x4ca05dc0070279 0x1c09a40bd800e))) (q (q (w 0x30e003827e8183 0x3ea062c00704f1 0x1c04940c7800e 0x32600382ec8127) (w 0xb5a065c0070469 0x2ac0454007800e 0x33618d8c268157 0x152067c00b11b9)) (q (w 0x2f404540d19a9e 0xee056803b00f6 0xf403880a30115 0xec00a40718186) (w 0x62c43d407b8192 0x21ac3fc805d00aa 0x32401d80710fae 0x1ec06082c5001e)))) (q (q (q (w 0xee01f8056801f 0x1b8c01fc0130029 0x1ee062808a80e3 0xad415e806b0192) (w 0x8c02e8a6b0422 0x2f600a86e3015b 0x30601780330115 0x232c01483a9029d)) (q (w 0x17405d80930106 0x1b8c0118b65001e 0x20e05e8071002a 0xcc00fc0b3003d) (w 0x20c03b40bd8072 0x22c01780968107 0xe401e80c9017a 0x20c01f88be805f))) (q (q (w 0xbc435403f8dc6 0x1ea01fc03f0107 0x29c016812100a2 0x1b8c00a802300ba) (w 0x2ec108407b8192 0xac0358027057a 0x53a015c0c50116 0xb1402a80a10052)) (q (w 0x54011805d0056 0x108437180c900f6 0x845b24029801e 0xf402f82a10116) (w 0xab401440218192 0x27c0504029807e 0x22b40288055100a 0x8c46f80c90056)))))) (q (q (q (q (q (w 0x17e00787e300ba 0x12604380490115 0xfc01482ad00bd 0x15403e80a08053) (w 0x21c4064802b10d2 0x3c3eb805d0046 0x205c00d81c680d7 0x21bc21080210092)) (q (w 0x48c066401b8192 0x14d443d8ba10316 0x21cc04682130126 0xa840e681db16ca) (w 0x13ac26e881700fe 0x28c43fc849b1942 0x2194437806b0036 0xfc34e802910e2))) (q (q (w 0x6e1a1800f007a 0x22c01980b3004d 0x28c0554029812a 0x2c401880648067) (w 0x295402340318886 0x284221803d0062 0x2a2445740318036 0x114298403f801e)) (q (w 0x1d5405a80090efe 0x16f430381170006 0x1554559876d05ea 0x19fc35584e30b3a) (w 0x22a004c005007e 0x23b405780cb018e 0x19a01fc00f0072 0xa7a022c03d00ba)))) (q (q (q (w 0x202401e81db00a6 0x1b0401c80a9008a 0x23b2022c4e31086 0x3c27186a503ae) (w 0x1a940eb809080a7 0x24008804509c6 0x11654488688013 0x2402281d710e5)) (q (w 0x6c01884e30d4a 0x9ac02d8c6e8013 0x75c02340318162 0x76402a802880cb) (w 0xc4004402983a6 0x11402640318036 0x2415688790036 0x16c43d40098062))) (q (q (w 0x3c01b88f48063 0x110c09b8064806f 0x6c00484e30d4a 0x1f9409b803e808b) (w 0x21a201fc00f09c6 0x25e413d804b07d6 0x2e1419d82b10006 0x2acc3b682410b7a)) (q (w 0x138c35285a71ad6 0x173434380050d56 0x114004801b007e 0x19c55388ec800b) (w 0xf409b8825100e 0x138c43881ad1086 0x198c225403f801e 0xc4bc8187022e))))) (q (q (q (q (w 0x16f45c2833b0562 0x35ac559876d0482 0x138c3528b310b4e 0x173434386ab0d82) (w 0x6c002803f001e 0x14a001c0450012 0x1600788c10532 0x343b681d7157d)) (q (w 0x18a427186a50b4e 0x6c0228003000a 0x21443740038012 0x5a001c01b0006) (w 0x204044809d01ce 0x1c3401a86e300ba 0x5443840058006 0x23cc47a88d1000a))) (q (q (w 0x110c01b4005801e 0x29c0874005800a 0x129c4034009833a 0xac1628051029e) (w 0x230402e80230192 0x1f9400786e30026 0xab400788d1000a 0x21c2009c00f10e2)) (q (w 0xb4c10f4017855a 0x1f940d08807016e 0x2304002867f10e2 0x3c00980030162) (w 0x7ba002c00f002e 0x66403981131542 0xcdc0fb401388c2 0x1040ce89970e1a)))) (q (q (q (w 0x223200bc70d08c2 0x31f200dc00f000e 0x10746898d5103b6 0x32404980690116) (w 0xae0078035007a 0xd6435808f0ff1 0x5e05080170021 0xab443d80c90091)) (q (w 0x11840044017802e 0x572004c003002a 0x10c04d81d3003a 0x6bc6a180270e86) (w 0x1a1c2aa89a106a2 0x76064886510ea 0x22c0598153004d 0x21cc2d981db1a26))) (q (q (w 0x21a44f78075003a 0x1a7401e80c90066 0x4c400b8009006a 0x2e2004c00f0006) (w 0x21ca00bc6e3015a 0x15409d84a50032 0x21a401589ef169e 0x2194001810110f6)) (q (w 0x1a7400286810106 0x27c4344019801e 0x143fc80830032 0x140048017055a) (w 0xf1c5c781b08013 0x645598873019a 0x2fc0e681db05e6 0x20c15180230ff2))))))) (q (q (q (q (q (w 0x21d4432803d0042 0x1a7434080150022 0x4c0a880050a4a 0x6c1a180090006) (w 0x5e00980ac8013 0x2446c80030dc6 0x1fb415688788033 0x292004c0090032)) (q (w 0x1545b28025130a 0xf402b80610126 0xc4435401993c6 0xb45f5401b8162) (w 0xe405c80a908c6 0xab4007803d017a 0xf42f5401d8006 0x262010c009000a))) (q (q (w 0x22a4010802394aa 0xf400484430162 0xbc1a3401d803a 0x7400484430043) (w 0x2dc086821e803b 0x1a0402c803d004b 0x2c44648039000a 0x5400e80090006)) (q (w 0x52002c01d10f2 0x1dc00186e3002e 0x5e67680048013 0x1400b83110b35) (w 0xac02e8054802f 0x21a200ec00910f6 0x7400288711702 0x7600780090106)))) (q (q (q (w 0x2400e800710e5 0x3b2004c00910da 0x1e402d8019113a 0x110c00280b10142) (w 0x2400d82ad0012 0x6600d8008800b 0x31c052801f0115 0xf400c8015015e)) (q (w 0x110c0308005008e 0x92002c0090162 0x2405888c10072 0x5400180050cfe) (w 0x8a001c00f007a 0xf4001801700e2 0x8400280090886 0x1fc2001c0090886))) (q (q (w 0x600187e10002 0xaa002c02900fd 0xf4002803b01a2 0x17a002c0030142) (w 0x2b4009806d00fa 0xbc037800b019e 0xc00280630002 0x13c5204001801e)) (q (w 0x2a404b40058116 0x32004c0390022 0x24037800b123a 0xc007857b0002) (w 0xf41838c388003 0xe40608004801b 0x61568000800b 0x2f4033897b0009))))) (q (q (w 0x2a002c00d007a 0x295400189010012 0x21f400082ad007a 0x156c00240018006) (w 0x3c000806f000e 0x108400540038006 0x10006 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h60 h64 h75 h81 h84 h91 h96 h100 h123 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3950,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1052 21),Z2057,Z2813⟩,⟨⟨Z335,(R Z4080 u100 100),Z335,Z335⟩,(R u121 Z1271 121),(R u101 Z2316 101),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z566,Z4153,Z566,Z566⟩,(R u91 Z1592 91),Z2413,(R Z3260 u123 123)⟩,⟨Z789,(R u37 Z1879 37),(R Z2616 u179 179),Z3742⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3971,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),Z2117,Z2852⟩,⟨⟨Z406,Z4099,Z406,Z406⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2345,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z650,(R u37 (R u1 Z1678 1) 37),Z2433,Z3323⟩,⟨Z821,(R u37 Z1910 37),(R u60 Z2652 60),Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4006,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1144 21),Z2169,Z2901⟩,⟨⟨Z474,Z4116,Z474,Z474⟩,(R u85 Z1493 85),Z2369,Z3158⟩,⟨Z705,Z1756,Z2475,Z3488⟩,⟨(R u84 Z925 84),(R u37 Z1969 37),(R u37 (R u21 Z2720 21) 37),Z3909⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4048,(R u84 Z175 84),(R u84 Z175 84)⟩,Z1197,Z2256,(R u57 Z2925 57)⟩,⟨⟨Z500,Z4134,Z500,Z500⟩,Z1536,Z2387,Z3210⟩,⟨Z760,Z1808,Z2560,Z3613⟩,⟨(R u91 Z980 91),Z2009,Z2778,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3954,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1064 85),Z2064,Z2824⟩,⟨⟨(R Z349 u69 69),Z4084,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1288,Z2329,(R u57 Z2952 57)⟩,⟨⟨Z609,Z4159,Z609,Z609⟩,(R u91 Z1598 91),Z2417,Z3293⟩,⟨Z793,(R u101 Z1890 101),Z2626,Z3752⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3975,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1108 85),(R (R Z2140 u44 44) u170 170),Z2859⟩,⟨⟨(R u1 Z417 1),(R Z4103 u100 100),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u60 (R u28 Z1407 28) 60),Z2351,Z3105⟩,⟨(R Z665 u69 69),(R u101 (R u65 Z1704 65) 101),Z2439,Z3328⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1932 101),Z2659,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4035 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),(R (R Z2192 u44 44) u171 171),Z2909⟩,⟨⟨Z479,Z4120,Z479,Z479⟩,Z1507,Z2373,(R (R Z3180 u64 64) u190 190)⟩,⟨Z719,(R Z1761 u100 100),Z2483,Z3501⟩,⟨Z929,(R u37 Z1974 37),(R u101 (R u85 Z2746 85) 101),Z3914⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4067 u96 96) u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1215 84),(R (R Z2275 u100 100) u124 124),(R u121 Z2932 121)⟩,⟨⟨Z504,Z4139,Z504,Z504⟩,Z1546,Z2391,(R (R Z3232 u64 64) u191 191)⟩,⟨Z774,(R Z1812 u100 100),(R Z2567 u178 178),Z3644⟩,⟨(R u84 Z1019 84),Z2022,Z2793,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3959,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u57 Z2076 57),Z2837⟩,⟨⟨Z372,Z4088,Z372,Z372⟩,Z1331,Z2335,(R u121 Z2977 121)⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4164,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,(R u28 Z1611 28),Z2424,(R (R Z3313 u96 96) u124 124)⟩,⟨Z804,(R u101 Z1896 101),(R Z2642 u123 123),Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3980,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),Z2152,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u65 Z441 65),(R Z4107 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1449 21),Z2358,(R u57 Z3117 57)⟩,⟨Z671,Z1726,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3412⟩,⟨Z901,(R u101 Z1937 101),(R u84 Z2677 84),Z3897⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4039,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1170 85),Z2201,(R u57 Z2916 57)⟩,⟨⟨Z489,Z4125,Z489,Z489⟩,Z1515,Z2378,Z3193⟩,⟨Z724,Z1771,Z2487,Z3519⟩,⟨(R (R Z957 u20 20) u27 27),(R u101 Z1987 101),Z2766,Z3919⟩⟩,⟨⟨⟨Z288,(R Z4071 u96 96),Z288,Z288⟩,(R u84 Z1227 84),(R u37 Z2287 37),(R u121 Z2940 121)⟩,⟨⟨Z510,Z4143,Z510,Z510⟩,(R Z1552 u96 96),Z2399,(R (R Z3236 u64 64) u191 191)⟩,⟨Z779,Z1819,Z2589,Z3663⟩,⟨(R u84 Z1028 84),Z2031,Z2797,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3967,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1081 21),(R u121 Z2100 121),Z2841⟩,⟨⟨Z402,Z4093,Z402,Z402⟩,(R Z1338 u92 92),Z2341,(R u121 Z2981 121)⟩,⟨(R Z644 u5 5),Z1659,Z2428,Z3318⟩,⟨Z810,Z1905,Z2647,Z3817⟩⟩,⟨⟨⟨Z88,(R Z3993 u100 100),Z88,Z88⟩,(R u21 Z1131 21),Z2165,Z2888⟩,⟨⟨Z463,(R Z4112 u100 100),Z463,Z463⟩,(R u85 Z1481 85),Z2365,(R u121 Z3138 121)⟩,⟨(R Z696 u142 142),Z1732,Z2465,Z3427⟩,⟨(R u84 Z921 84),Z1958,Z2700,Z3905⟩⟩,⟨⟨⟨Z156,Z4043,Z156,Z156⟩,Z1190,(R (R Z2221 u75 75) u123 123),(R u57 Z2921 57)⟩,⟨⟨Z496,Z4129,Z496,Z496⟩,Z1520,Z2382,Z3206⟩,⟨Z743,Z1782,(R u121 Z2516 121),Z3555⟩,⟨(R u91 (R u84 Z970 84) 91),(R u101 Z1997 101),Z2770,Z3926⟩⟩,⟨⟨⟨Z305,(R Z4075 u96 96),Z305,Z305⟩,(R u57 Z1254 57),(R u101 Z2307 101),(R u121 Z2944 121)⟩,⟨⟨Z525,Z4148,Z525,Z525⟩,Z1563,Z2406,Z3253⟩,⟨Z784,(R (R Z1844 u44 44) u164 164),Z2593,Z3670⟩,⟨(R u84 Z1038 84),Z2047,Z2803,(R Z3946 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3951,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R Z1059 u5 5) 21),(R Z2058 u100 100),Z2814⟩,⟨⟨Z336,Z4081,Z336,Z336⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2317 101),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z567,Z4154,Z567,Z567⟩,Z1595,Z2414,(R Z3262 u123 123)⟩,⟨Z790,(R u37 Z1882 37),(R Z2618 u179 179),Z3743⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3972,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1104 85),Z2122,Z2855⟩,⟨⟨(R u1 Z408 1),Z4100,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2346,(R u57 Z3010 57)⟩,⟨Z654,(R u101 (R u65 Z1692 65) 101),Z2434,Z3325⟩,⟨(R Z824 u96 96),(R u37 Z1911 37),Z2653,Z3824⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4009,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1156 85),Z2170,Z2906⟩,⟨⟨Z475,Z4117,Z475,Z475⟩,Z1496,Z2370,Z3166⟩,⟨Z707,Z1757,Z2476,Z3491⟩,⟨Z926,(R u37 Z1970 37),(R u101 (R u85 Z2736 85) 101),Z3910⟩⟩,⟨⟨⟨Z178,Z4049,Z178,Z178⟩,Z1198,Z2262,(R u57 Z2926 57)⟩,⟨⟨Z501,Z4135,Z501,Z501⟩,Z1543,Z2388,Z3211⟩,⟨Z770,Z1809,(R Z2562 u178 178),Z3632⟩,⟨(R u91 Z982 91),Z2011,Z2790,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3955,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1066 85),(R u57 Z2067 57),Z2829⟩,⟨⟨(R Z350 u69 69),Z4085,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1294,Z2330,(R u57 Z2953 57)⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z4160,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,Z1599,Z2418,Z3298⟩,⟨Z795,(R u101 Z1891 101),Z2630,Z3753⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3976,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),(R (R Z2141 u44 44) u170 170),Z2862⟩,⟨⟨(R u1 Z420 1),(R Z4104 u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u60 (R u28 Z1410 28) 60),Z2353,(R u57 Z3106 57)⟩,⟨(R Z668 u69 69),Z1712,Z2444,Z3352⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1933 101),(R u60 Z2661 60),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1167 85),(R (R Z2193 u44 44) u171 171),Z2910⟩,⟨⟨Z480,Z4122,Z480,Z480⟩,Z1510,Z2374,(R (R Z3181 u64 64) u190 190)⟩,⟨Z720,(R Z1762 u100 100),Z2484,Z3505⟩,⟨(R Z934 u81 81),(R Z1983 u167 167),Z2753,Z3916⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4068 u96 96),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1218,Z2276,(R u121 Z2933 121)⟩,⟨⟨Z505,Z4140,Z505,Z505⟩,(R Z1547 u96 96),Z2392,(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z775 u75 75),(R Z1813 u100 100),Z2583,Z3645⟩,⟨(R u84 Z1021 84),Z2028,Z2794,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3960,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R u57 Z2080 57),Z2838⟩,⟨⟨Z383,Z4089,Z383,Z383⟩,(R Z1335 u92 92),Z2336,(R u121 Z2978 121)⟩,⟨⟨(R (R Z616 u75 75) u92 92),Z4167,(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,Z1614,Z2425,(R (R Z3315 u96 96) u124 124)⟩,⟨Z805,(R u101 Z1898 101),(R Z2644 u123 123),Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3983,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1128,Z2154,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u65 Z450 65),(R Z4108 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1458 21),Z2359,(R u57 Z3118 57)⟩,⟨Z674,Z1727,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3420⟩,⟨Z903,(R u101 Z1938 101),(R u84 Z2680 84),Z3901⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,(R u85 Z1171 85),(R Z2217 u123 123),(R u57 Z2917 57)⟩,⟨⟨Z491,Z4126,Z491,Z491⟩,Z1516,Z2379,Z3199⟩,⟨Z730,Z1773,Z2488,Z3521⟩,⟨(R u91 (R u84 Z967 84) 91),(R u101 Z1988 101),Z2767,Z3920⟩⟩,⟨⟨⟨Z293,(R Z4072 u96 96),Z293,Z293⟩,(R Z1232 u96 96),(R u37 Z2290 37),(R u121 Z2941 121)⟩,⟨⟨Z516,Z4144,Z516,Z516⟩,Z1553,Z2400,Z3246⟩,⟨Z780,(R (R Z1839 u44 44) u164 164),Z2590,Z3665⟩,⟨(R u84 Z1034 84),Z2034,Z2798,Z3940⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3968,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1083 21),(R u121 Z2102 121),Z2842⟩,⟨⟨Z403,Z4094,Z403,Z403⟩,Z1339,Z2342,(R u121 Z2982 121)⟩,⟨Z645,(R u37 (R u1 Z1666 1) 37),Z2430,Z3319⟩,⟨Z814,(R u37 Z1906 37),Z2648,Z3820⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3995,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1133 21),Z2166,Z2889⟩,⟨⟨Z466,(R Z4113 u100 100),Z466,Z466⟩,(R u85 Z1482 85),Z2366,(R u121 Z3143 121)⟩,⟨(R Z697 u142 142),Z1735,Z2468,Z3428⟩,⟨(R u84 Z922 84),(R u37 Z1959 37),(R u37 (R u21 Z2710 21) 37),(R Z3906 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4044,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1191,(R (R Z2222 u75 75) u123 123),(R u57 Z2922 57)⟩,⟨⟨Z497,Z4131,Z497,Z497⟩,Z1521,Z2383,Z3207⟩,⟨(R Z745 u143 143),Z1785,(R Z2537 u81 81),Z3560⟩,⟨(R u91 (R u84 Z971 84) 91),(R u101 Z1998 101),Z2771,Z3927⟩⟩,⟨⟨⟨Z331,(R Z4077 u96 96),Z331,Z331⟩,(R Z1256 u27 27),(R u101 Z2310 101),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z530,Z4149,Z530,Z530⟩,Z1569,Z2409,Z3257⟩,⟨Z785,(R u37 Z1873 37),Z2594,Z3689⟩,⟨(R (R u84 Z1039 84) u92 92),Z2051,Z2806,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3952,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1060 85),(R Z2059 u100 100),Z2815⟩,⟨⟨Z344,Z4082,Z344,Z344⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2320 101),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z602,Z4155,Z602,Z602⟩,(R u91 Z1596 91),Z2415,(R Z3263 u123 123)⟩,⟨Z791,(R u37 (R Z1888 u5 5) 37),(R Z2619 u179 179),Z3746⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3973,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1106 85),Z2135,Z2856⟩,⟨⟨(R u1 Z411 1),Z4101,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2347,(R u57 Z3011 57)⟩,⟨Z656,(R u101 (R u65 Z1698 65) 101),Z2435,Z3326⟩,⟨(R Z827 u96 96),(R u37 Z1913 37),(R u60 Z2655 60),Z3825⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4013,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1157 85),Z2188,Z2907⟩,⟨⟨Z477,Z4118,Z477,Z477⟩,Z1500,Z2371,Z3167⟩,⟨Z709,Z1758,Z2480,Z3496⟩,⟨Z927,(R u37 Z1971 37),(R u101 (R u85 Z2742 85) 101),Z3911⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4065 u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1202,(R (R Z2270 u100 100) u124 124),(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z502,Z4136,Z502,Z502⟩,Z1544,Z2389,Z3225⟩,⟨(R Z772 u75 75),Z1810,(R Z2563 u178 178),Z3633⟩,⟨(R u84 Z1016 84),Z2016,Z2791,Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3956,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),(R u57 Z2070 57),Z2830⟩,⟨⟨(R Z352 u69 69),Z4086,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1305,Z2332,(R u57 Z2954 57)⟩,⟨⟨(R Z613 u75 75),Z4161,(R Z613 u75 75),(R Z613 u75 75)⟩,(R Z1603 u96 96),Z2420,Z3304⟩,⟨Z796,(R u101 Z1894 101),Z2639,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3977,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1110 85),(R (R Z2143 u44 44) u170 170),Z2875⟩,⟨⟨(R u65 Z437 65),(R Z4105 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u60 (R u28 Z1413 28) 60),Z2354,(R u57 Z3111 57)⟩,⟨(R Z669 u69 69),Z1723,Z2450,Z3357⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1934 101),(R u60 Z2664 60),Z3895⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4037,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1168 85),(R (R Z2194 u44 44) u171 171),Z2911⟩,⟨⟨Z486,Z4123,Z486,Z486⟩,Z1513,Z2375,(R (R Z3182 u64 64) u190 190)⟩,⟨Z721,Z1765,Z2485,Z3506⟩,⟨Z936,(R u101 Z1985 101),Z2764,Z3917⟩⟩,⟨⟨⟨Z284,(R Z4069 u96 96),Z284,Z284⟩,(R u84 Z1220 84),(R u37 Z2278 37),(R u121 Z2934 121)⟩,⟨⟨Z506,Z4141,Z506,Z506⟩,(R Z1549 u96 96),Z2394,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z776 u75 75),(R Z1814 u100 100),Z2586,Z3651⟩,⟨(R u84 Z1022 84),Z2029,Z2795,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),(R u121 Z2093 121),Z2839⟩,⟨⟨Z400,Z4090,Z400,Z400⟩,(R Z1336 u92 92),Z2339,(R u121 Z2979 121)⟩,⟨(R Z617 u92 92),Z1620,Z2426,(R (R Z3316 u96 96) u124 124)⟩,⟨Z807,(R u101 Z1901 101),(R Z2645 u123 123),Z3810⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3987 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,Z2158,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z455 u75 75),(R Z4109 u100 100),(R Z455 u75 75),(R Z455 u75 75)⟩,(R u85 Z1475 85),Z2361,(R u121 Z3132 121)⟩,⟨Z678,Z1728,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3424⟩,⟨(R Z904 u20 20),(R u101 Z1939 101),(R u84 Z2686 84),(R Z3903 u96 96)⟩⟩,⟨⟨⟨Z150,Z4041,Z150,Z150⟩,Z1180,(R (R Z2219 u75 75) u123 123),(R u57 Z2919 57)⟩,⟨⟨Z492,Z4127,Z492,Z492⟩,Z1518,Z2380,Z3204⟩,⟨Z731,Z1774,(R u57 Z2490 57),Z3524⟩,⟨(R u84 Z968 84),(R u101 Z1995 101),Z2768,Z3923⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4073 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1235,(R Z2299 u173 173),(R u121 Z2942 121)⟩,⟨⟨Z519,Z4146,Z519,Z519⟩,Z1557,Z2401,Z3247⟩,⟨Z781,(R (R Z1842 u44 44) u164 164),Z2591,Z3666⟩,⟨(R (R u84 Z1036 84) u92 92),Z2045,Z2799,Z3941⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3969 u100 100),Z35,Z35⟩,(R u21 Z1085 21),(R u121 Z2106 121),Z2849⟩,⟨⟨Z404,Z4095,Z404,Z404⟩,(R Z1340 u92 92),Z2343,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z647,(R u37 (R u1 Z1672 1) 37),Z2431,Z3321⟩,⟨Z816,(R u37 Z1907 37),(R u60 Z2649 60),Z3821⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4001,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1140 21),Z2167,Z2897⟩,⟨⟨Z469,Z4114,Z469,Z469⟩,(R u85 Z1487 85),Z2367,(R u121 Z3144 121)⟩,⟨Z698,Z1737,Z2470,Z3430⟩,⟨(R u84 Z923 84),(R u37 Z1960 37),(R u37 (R u21 Z2716 21) 37),Z3907⟩⟩,⟨⟨⟨Z172,Z4045,Z172,Z172⟩,Z1192,Z2250,(R u57 Z2923 57)⟩,⟨⟨Z498,Z4132,Z498,Z498⟩,Z1532,Z2385,Z3208⟩,⟨(R Z748 u143 143),Z1788,Z2541,Z3598⟩,⟨(R u84 Z972 84),(R u101 Z1999 101),Z2776,(R Z3928 u100 100)⟩⟩,⟨⟨⟨Z333,(R Z4078 u96 96),Z333,Z333⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2311 101),Z2946⟩,⟨⟨(R Z533 u27 27),Z4150,(R Z533 u27 27),(R Z533 u27 27)⟩,(R Z1574 u27 27),Z2411,(R Z3258 u123 123)⟩,⟨Z786,(R u37 Z1875 37),Z2606,Z3690⟩,⟨(R (R u84 Z1040 84) u92 92),Z2052,Z2811,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3953,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1062 85),(R Z2060 u100 100),Z2823⟩,⟨⟨Z346,Z4083,Z346,Z346⟩,(R u121 Z1280 121),Z2325,(R u57 Z2951 57)⟩,⟨⟨Z606,Z4158,Z606,Z606⟩,(R u91 Z1597 91),Z2416,Z3292⟩,⟨Z792,(R u101 Z1889 101),(R Z2620 u179 179),Z3749⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3974,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1107 85),(R (R Z2138 u44 44) u170 170),Z2858⟩,⟨⟨(R u1 Z414 1),Z4102,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2348,(R u57 Z3013 57)⟩,⟨Z657,(R u101 (R u65 Z1703 65) 101),Z2437,Z3327⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1915 37),(R u60 Z2658 60),Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4015,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),(R (R Z2191 u44 44) u171 171),Z2908⟩,⟨⟨Z478,Z4119,Z478,Z478⟩,Z1504,Z2372,(R (R Z3179 u64 64) u190 190)⟩,⟨Z718,(R Z1760 u100 100),Z2482,Z3500⟩,⟨Z928,(R u37 Z1972 37),(R u101 (R u85 Z2745 85) 101),Z3913⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4066 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1214 84),(R (R Z2273 u100 100) u124 124),(R u121 Z2931 121)⟩,⟨⟨Z503,Z4137,Z503,Z503⟩,Z1545,Z2390,Z3228⟩,⟨(R Z773 u75 75),Z1811,(R Z2565 u178 178),Z3635⟩,⟨(R u84 Z1018 84),Z2017,Z2792,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3957,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1073 85),(R u57 Z2074 57),Z2832⟩,⟨⟨Z363,Z4087,Z363,Z363⟩,(R Z1313 u154 154),Z2333,(R u57 Z2956 57)⟩,⟨⟨(R (R Z614 u75 75) u92 92),Z4163,(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,(R u28 Z1607 28),Z2421,(R (R Z3312 u96 96) u124 124)⟩,⟨Z797,(R u101 Z1895 101),(R Z2641 u123 123),Z3769⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3979,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1111 85),Z2150,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u65 Z440 65),(R Z4106 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1447,Z2356,(R u57 Z3112 57)⟩,⟨(R Z670 u69 69),Z1724,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3380⟩,⟨Z883,(R u101 Z1936 101),Z2674,Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4038 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1169 85),(R (R Z2195 u44 44) u171 171),(R u57 Z2915 57)⟩,⟨⟨Z488,Z4124,Z488,Z488⟩,Z1514,Z2376,(R (R Z3184 u64 64) u190 190)⟩,⟨Z723,Z1770,Z2486,Z3517⟩,⟨Z955,(R u101 Z1986 101),Z2765,Z3918⟩⟩,⟨⟨⟨Z287,(R Z4070 u96 96),Z287,Z287⟩,(R u84 Z1221 84),(R u37 Z2284 37),(R u121 Z2939 121)⟩,⟨⟨Z507,Z4142,Z507,Z507⟩,(R Z1550 u96 96),Z2395,(R (R Z3235 u64 64) u191 191)⟩,⟨Z777,(R Z1815 u100 100),Z2588,Z3661⟩,⟨(R u84 Z1025 84),Z2030,Z2796,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3966 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),(R u121 Z2096 121),Z2840⟩,⟨⟨Z401,Z4092,Z401,Z401⟩,(R Z1337 u92 92),Z2340,(R u121 Z2980 121)⟩,⟨(R Z643 u5 5),(R (R Z1630 u64 64) u160 160),Z2427,Z3317⟩,⟨Z808,(R u101 (R Z1904 u69 69) 101),(R Z2646 u123 123),Z3816⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1130 21),Z2164,Z2887⟩,⟨⟨Z459,(R Z4110 u100 100),Z459,Z459⟩,(R u85 Z1478 85),Z2362,(R u121 Z3137 121)⟩,⟨(R Z695 u142 142),Z1729,Z2462,Z3425⟩,⟨(R u84 Z920 84),(R u101 Z1941 101),(R (R Z2694 u100 100) u124 124),Z3904⟩⟩,⟨⟨⟨Z154,Z4042,Z154,Z154⟩,Z1182,(R (R Z2220 u75 75) u123 123),(R u57 Z2920 57)⟩,⟨⟨Z495,Z4128,Z495,Z495⟩,Z1519,Z2381,Z3205⟩,⟨Z736,Z1775,Z2511,Z3525⟩,⟨(R u84 Z969 84),(R u101 Z1996 101),Z2769,(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4074 u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1245 57),(R u101 Z2304 101),(R u121 Z2943 121)⟩,⟨⟨Z521,Z4147,Z521,Z521⟩,Z1562,Z2404,Z3252⟩,⟨Z783,(R (R Z1843 u44 44) u164 164),Z2592,Z3668⟩,⟨(R (R u84 Z1037 84) u92 92),Z2046,Z2802,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3970,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1086 21),Z2112,Z2850⟩,⟨⟨Z405,Z4096,Z405,Z405⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2344,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z648,(R u37 (R u1 Z1677 1) 37),Z2432,Z3322⟩,⟨Z818,(R u37 Z1908 37),Z2650,Z3822⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4003,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1142 21),Z2168,Z2898⟩,⟨⟨Z472,Z4115,Z472,Z472⟩,(R u85 Z1488 85),Z2368,(R u121 Z3150 121)⟩,⟨Z700,Z1755,Z2472,Z3449⟩,⟨(R u84 Z924 84),(R u37 Z1961 37),(R u37 (R u21 Z2719 21) 37),Z3908⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4046,(R u84 Z173 84),(R u84 Z173 84)⟩,Z1196,Z2253,(R u57 Z2924 57)⟩,⟨⟨Z499,Z4133,Z499,Z499⟩,Z1533,Z2386,Z3209⟩,⟨Z754,Z1791,Z2547,Z3611⟩,⟨(R u91 Z979 91),(R u101 Z2000 101),Z2777,Z3929⟩⟩,⟨⟨⟨Z334,(R Z4079 u100 100),Z334,Z334⟩,(R u121 Z1268 121),(R u101 Z2313 101),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z565,Z4152,Z565,Z565⟩,(R u91 Z1591 91),Z2412,(R Z3259 u123 123)⟩,⟨Z787,(R u37 Z1878 37),(R Z2615 u179 179),Z3694⟩,⟨(R (R u84 Z1041 84) u92 92),Z2053,Z2812,(R Z3949 u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

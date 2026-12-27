import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2756114 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375485) (lf 286725) (lf 286725)) (lf 125906229502117) (lf 8486430125394151096454) (lf 66527500509225)) (node (node (lf 918828892453732493) (lf 136349911810076) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906218149) (lf 1712209) (lf 1153052362329948336)) (node (node (lf 1302675) (lf 109963242962996) (lf 1302675) (lf 1302675)) (lf 1564851) (lf 119311307448473) (lf 3326211)) (node (node (lf 10671579279) (lf 15772336214) (lf 10671579279) (lf 10671579279)) (lf 106115691307167) (lf 69825364353055) (lf 3195205))) (node (node (node (lf 11074084997) (lf 105562780467216) (lf 11074084997) (lf 11074084997)) (lf 15503581351) (lf 8560262138234951729288) (lf 136904835899561)) (node (node (lf 7674638256168252850312) (lf 10604077086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11745419407) (lf 123709085556881) (lf 2039929)) (node (node (lf 10805780629) (lf 125357211287616) (lf 10805780629) (lf 10805780629)) (lf 68723570860061) (lf 9224371956933029675162) (lf 3424537)) (node (node (lf 53330676293663) (lf 15301853284) (lf 53330676293663) (lf 53330676293663)) (lf 869299194305052832) (lf 1585320401457250336) (lf 3211601))) (node (node (node (lf 40133852209159) (lf 92369177608216) (lf 40133852209159) (lf 40133852209159)) (lf 8560081976655523119240) (lf 1679437) (lf 13429788191944845393964)) (node (node (lf 46731190542357) (lf 14362001443) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783057) (lf 186922681532436) (lf 208915598639164)) (node (node (lf 981886983952621714) (lf 15435874371) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021045) (lf 105181121531399715726983196) (lf 3506473)) (node (lf 106113677910161) (lf 55531042086981) (lf 57731139018789) (lf 3211615))) (node (node (node (lf 92919001391241) (lf 86871887822876) (lf 92919001391241) (lf 92919001391241)) (lf 1433763) (lf 15906480269) (lf 16040911023)) (node (node (lf 99516339626117) (lf 1335422) (lf 99516339626117) (lf 99516339626117)) (lf 12148170899) (lf 14564384967) (lf 17249050849)) (node (node (lf 6936696433977169445004) (lf 136352864600136) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9298010295745849426076) (lf 121510330736797) (lf 3522869)) (node (lf 1351843) (lf 8412670170696942895236) (lf 127008828350631) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (lf 8412490009117514285188) (lf 44535120437257) (lf 128108608659657)) (node (node (lf 87420906365063) (lf 10940039198) (lf 87420906365063) (lf 87420906365063)) (lf 8707709976289488437388) (lf 53331750363153) (lf 2056403)) (node (node (lf 14429708423) (lf 125356405981236) (lf 14429708423) (lf 14429708423)) (lf 4094124059) (lf 136904298930329) (lf 3514795)) (node (node (lf 14966841503) (lf 125359358771296) (lf 14966841503) (lf 14966841503)) (lf 1581121) (lf 123710025162911) (lf 3408201))) (node (node (node (lf 11074183301) (lf 123154966773776) (lf 11074183301) (lf 11074183301)) (lf 26940786663433) (lf 630851) (lf 15638012073)) (node (node (lf 10403094675) (lf 11274616867) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715618958) (lf 14027399313) (lf 17181909224)) (node (node (lf 972865490711117960) (lf 136352327729216) (lf 972865490711117960) (lf 972865490711117960)) (lf 35738221912093) (lf 53332555816989) (lf 3244315)) (node (node (lf 35736342732817) (lf 138553901154406) (lf 35736342732817) (lf 35736342732817)) (lf 1153027620231053472) (lf 123710025113761) (lf 3391829))) (node (node (node (lf 40133852274697) (lf 13087473688) (lf 40133852274697) (lf 40133852274697)) (lf 385069) (lf 5436448781) (lf 16980484301)) (node (node (lf 46732801187861) (lf 15301640227) (lf 46732801187861) (lf 46732801187861)) (lf 97318390276241) (lf 121510599237829) (lf 139105067180221)) (node (node (lf 51131384569877) (lf 16644595832) (lf 51131384569877) (lf 51131384569877)) (lf 139101174472885) (lf 139103322218715) (lf 3244331)) (node (lf 106113677893785) (lf 117111747322053) (lf 1603338648727093284) (lf 3440993))) (node (node (node (lf 7379382255801213173892) (lf 98966515908636) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053944579064430754) (lf 7449747535) (lf 17248936173)) (node (node (lf 6641530511650192507012) (lf 109962437656616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 169328817643556) (lf 119311441764553) (lf 17249018049)) (node (node (lf 8117414155484147122316) (lf 123159530176596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 69823350956091) (lf 9298167940976811278492) (lf 3309885)) (node (lf 1351717) (lf 56630151028807) (lf 1044962122311188646) (lf 3309935)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (lf 56628003282983) (lf 12101532530700077023240) (lf 15638257833)) (node (node (lf 927828394321764486) (lf 10603749406) (lf 927828394321764486) (lf 927828394321764486)) (lf 3288719375) (lf 14027448521) (lf 1728691)) (node (node (lf 1253401) (lf 138550545711156) (lf 1253401) (lf 1253401)) (lf 16845873339) (lf 1794139) (lf 3195149)) (node (node (lf 18144022470673) (lf 136354475212896) (lf 18144022470673) (lf 18144022470673)) (lf 1441187619047702560) (lf 1843297) (lf 3539273))) (node (node (node (lf 1122439) (lf 15771762704) (lf 1122439) (lf 1122439)) (lf 10920688686960707141640) (lf 1695949) (lf 1941739)) (node (node (lf 1728659) (lf 12885426211) (lf 1728659) (lf 1728659)) (lf 35737416605737) (lf 14295916691) (lf 16980599003)) (node (node (lf 10404369013426366930962) (lf 13423370312) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723570810909) (lf 68725987057749) (lf 3359007)) (node (node (lf 53328528744465) (lf 16912449643) (lf 53328528744465) (lf 53328528744465)) (lf 1614019) (lf 9445746397716005191840) (lf 3539285))) (node (node (node (lf 110510650499207) (lf 123155503644696) (lf 110510650499207) (lf 110510650499207)) (lf 483375) (lf 7315496973) (lf 139104127590573)) (node (node (lf 99516339626131) (lf 1925155) (lf 99516339626131) (lf 99516339626131)) (lf 11879686289) (lf 990910679573217428) (lf 1153060609606910140)) (node (node (lf 88521223397525) (lf 1597566) (lf 88521223397525) (lf 88521223397525)) (lf 103915996946589) (lf 139103053766813) (lf 3178801)) (node (lf 123708011454621) (lf 117111478853765) (lf 128108474179749) (lf 3391845))) (node (node (node (lf 42333143965709) (lf 109961632350236) (lf 42333143965709) (lf 42333143965709)) (lf 7315267629) (lf 14027448519) (lf 17248936113)) (node (node (lf 7822230220957885309060) (lf 125355600674856) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1387141674136010772) (lf 136904298930391) (lf 3162371)) (node (node (lf 10551816850933027127310) (lf 15772319828) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 69823216705567) (lf 69825498701915) (lf 3375425)) (node (lf 55528088969221) (lf 127007486189767) (lf 66527500755045) (lf 3408249)))) (node (node (node (node (lf 2483134469) (lf 85771570872336) (lf 2483134469) (lf 2483134469)) (lf 127005338443943) (lf 119311039013001) (lf 16712016101)) (node (node (lf 6493974569610265067656) (lf 117658348077086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702695) (lf 123709085556937) (lf 991319)) (node (node (lf 153933775577108) (lf 109964048269376) (lf 153933775577108) (lf 153933775577108)) (lf 1548349) (lf 14967087323) (lf 3260687)) (node (node (lf 35736342749209) (lf 15301697636) (lf 35736342749209) (lf 35736342749209)) (lf 106115691421857) (lf 53332555735073) (lf 3260747))) (node (node (node (lf 1630343) (lf 85772107743256) (lf 1630343) (lf 1630343)) (lf 10920940892388331913224) (lf 1794255) (lf 1941613)) (node (node (lf 29138736029715) (lf 13422362659) (lf 29138736029715) (lf 29138736029715)) (lf 11215908654132681342992) (lf 1744981) (lf 2072701)) (node (node (lf 120407060603027) (lf 14362894422) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187765) (lf 68725987057693) (lf 3326247)) (node (node (lf 88521357631633) (lf 16644030584) (lf 88521357631633) (lf 88521357631633)) (lf 1613893) (lf 15504023779) (lf 3277149))) (node (node (node (lf 92918464454789) (lf 15771828248) (lf 92918464454789) (lf 92918464454789)) (lf 1433773) (lf 14027432077) (lf 69826438291503)) (node (node (lf 117108525703317) (lf 16644333688) (lf 117108525703317) (lf 117108525703317)) (lf 12953460881) (lf 1761367) (lf 1720444884026638398)) (node (node (lf 103914654638229) (lf 125357748158536) (lf 103914654638229) (lf 103914654638229)) (lf 7084401006900703232156) (lf 139103322218701) (lf 3391797)) (node (lf 8264866511433774596240) (lf 125907840311429) (lf 1062975421309026468) (lf 3539301))) (node (node (node (lf 95118293082253) (lf 125354795368476) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 16040714439) (lf 15906513073)) (node (node (lf 14429708441) (lf 138549740404776) (lf 14429708441) (lf 14429708441)) (lf 103366241173652) (lf 136903762043033) (lf 3252619)) (node (node (lf 10551960982613844549646) (lf 123159664394326) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 12953575611) (lf 53332690001951) (lf 3506497)) (node (lf 125905692598437) (lf 127007083520135) (lf 57731273269289) (lf 3506553))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436549) (lf 8486466157489704943750) (lf 13282196222757368004680)) (node (node (lf 1171471) (lf 138548935098396) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 53331750412361) (lf 1153052362061512880)) (node (node (lf 14429708435) (lf 116560312827956) (lf 14429708435) (lf 14429708435)) (lf 1564839) (lf 136903762026649) (lf 3350935)) (node (node (lf 12819095707) (lf 136353804124246) (lf 12819095707) (lf 12819095707)) (lf 12819325087) (lf 105785658223678075989245982) (lf 3227973))) (node (node (node (lf 13221568645) (lf 109960827043856) (lf 13221568645) (lf 13221568645)) (lf 15503515783) (lf 8560262142083443769480) (lf 128108474212521)) (node (node (lf 7674638256168252833928) (lf 136350046027806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 14027432081) (lf 25233924200)) (node (node (lf 14563877013) (lf 126456722931776) (lf 14563877013) (lf 14563877013)) (lf 35738221977645) (lf 1810525) (lf 3473689)) (node (node (lf 18143888220177) (lf 15435915366) (lf 18143888220177) (lf 18143888220177)) (lf 1153027620231151792) (lf 1585320401323032608) (lf 3244369))) (node (node (node (lf 22541666164741) (lf 98966247473176) (lf 22541666164741) (lf 22541666164741)) (lf 1044928033423917192) (lf 5436448837) (lf 16980484325)) (node (node (lf 29138736029701) (lf 14362632278) (lf 29138736029701) (lf 29138736029701)) (lf 12953460911) (lf 1531274456545656852) (lf 1711436585126035516)) (node (node (lf 1286173) (lf 15436636262) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 105181121517887267174711324) (lf 3522857)) (node (lf 123705863954577) (lf 55531042021381) (lf 59930162274341) (lf 3318163))) (node (node (node (lf 110512261177481) (lf 10469269532) (lf 110512261177481) (lf 110512261177481)) (lf 1532079) (lf 8707854109071898083468) (lf 16040714415)) (node (node (lf 117108525670533) (lf 98967321215016) (lf 117108525670533) (lf 117108525670533)) (lf 1532083) (lf 14967038151) (lf 17249050817)) (node (node (lf 8117288054694580748428) (lf 138551887888456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9298023808193998979228) (lf 139103053717661) (lf 3178813)) (node (lf 1368227) (lf 8412670172895966150788) (lf 131407143297191) (lf 3342701)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (lf 8412526037914533249156) (lf 57729259970569) (lf 128108608659625)) (node (node (lf 96216999387271) (lf 92369580261406) (lf 96216999387271) (lf 96216999387271)) (lf 1433647) (lf 12396576851988690042896) (lf 2056371)) (node (node (lf 1761439) (lf 126455917625396) (lf 1761439) (lf 1761439)) (lf 4228341787) (lf 136903761928345) (lf 3547567)) (node (node (lf 8191210140627843104910) (lf 126458870415456) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738356260913) (lf 122610245099679) (lf 3424585))) (node (node (node (lf 13221666949) (lf 125353990062096) (lf 13221666949) (lf 13221666949)) (lf 26940786647049) (lf 745549) (lf 136904835670185)) (node (node (lf 12013707411) (lf 11275624488) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 15101206673) (lf 17181909208)) (node (node (lf 17044376608787) (lf 138551351017536) (lf 17044376608787) (lf 17044376608787)) (lf 68723839311917) (lf 68725718605909) (lf 3326235)) (node (node (lf 53328528777233) (lf 15436071014) (lf 53328528777233) (lf 53328528777233)) (lf 1153027620096835744) (lf 123709890961569) (lf 3424597))) (node (node (node (lf 40134926016521) (lf 109961363914776) (lf 40134926016521) (lf 40134926016521)) (lf 483373) (lf 6241755205) (lf 16980484269)) (node (node (lf 83418980840616371454885892) (lf 15302156388) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879686313) (lf 121510599237781) (lf 141304224522429)) (node (node (lf 85837127537679366701088780) (lf 16912449603) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 106115557073053) (lf 123709890977949) (lf 3260715)) (node (lf 123705863938201) (lf 125907840344261) (lf 13134568226422339960868) (lf 3490145))) (node (node (node (lf 7379454317793297612932) (lf 105563585773596) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1417261) (lf 5436465167) (lf 16040960209)) (node (node (lf 7822122132367603810436) (lf 116559507521576) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 169328817643540) (lf 136903762043093) (lf 141303956119745)) (node (node (lf 8117414157133615890572) (lf 125358553464916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738356146207) (lf 9298154428528259072156) (lf 3244351)) (node (lf 29140078370853) (lf 56630687899719) (lf 1071984270166769830) (lf 3342703)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 56627600613383) (lf 12101532530700077006856) (lf 136904835915977)) (node (node (lf 927837191354310790) (lf 13087522846) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449485359) (lf 15101206735) (lf 137454121795762)) (node (node (lf 18143619751945) (lf 12080627764) (lf 18143619751945) (lf 18143619751945)) (lf 16845889723) (lf 6376104027) (lf 3326221)) (node (node (lf 35736342749213) (lf 138553498501216) (lf 35736342749213) (lf 35736342749213)) (lf 11806208975238779502624) (lf 53332690051153) (lf 3162443))) (node (node (node (lf 13355786375) (lf 136349106503696) (lf 13355786375) (lf 13355786375)) (lf 10920940892388331929636) (lf 1679555) (lf 1958123)) (node (node (lf 14161240211) (lf 12886237248) (lf 14161240211) (lf 14161240211)) (lf 35737416605713) (lf 14698602707) (lf 16980598971)) (node (node (lf 87421711769747) (lf 14227767363) (lf 87421711769747) (lf 87421711769747)) (lf 68723570745373) (lf 53332555767837) (lf 3522847)) (node (node (lf 53330676293657) (lf 1032299) (lf 53330676293657) (lf 53330676293657)) (lf 1630403) (lf 9445746397716005126304) (lf 3359063))) (node (node (node (lf 110511187370119) (lf 125354526933016) (lf 110511187370119) (lf 110511187370119)) (lf 876591) (lf 14027432133) (lf 9298226494919463764140)) (node (node (lf 117108525670547) (lf 1335403) (lf 117108525670547) (lf 117108525670547)) (lf 106114751733905) (lf 972894631594852500) (lf 1153060609606779068)) (node (node (lf 103914654638235) (lf 116561655005256) (lf 103914654638235) (lf 103914654638235)) (lf 139100905971885) (lf 123709890928845) (lf 3211569)) (node (lf 123708011454617) (lf 125907571875973) (lf 1062977070778040516) (lf 3424613))) (node (node (node (lf 9887797121270329483268) (lf 116558702215196) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315365933) (lf 14966989007) (lf 15906709713)) (node (node (lf 1253523) (lf 126455112319016) (lf 1253523) (lf 1253523)) (lf 103915996995749) (lf 123709622509721) (lf 3187075)) (node (node (lf 10551960966121102983182) (lf 136353669906516) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 69823216607263) (lf 53332690034719) (lf 3408193)) (node (lf 55528894341157) (lf 113812943986823) (lf 57731273498697) (lf 3424633)))) (node (node (node (node (lf 4630683653) (lf 86871082516496) (lf 4630683653) (lf 4630683653)) (lf 11342766215) (lf 8560262142083443769540) (lf 15638241481)) (node (node (lf 7674566190327676371080) (lf 123155906297886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819243183) (lf 14027432137) (lf 1040487)) (node (node (lf 153933305774088) (lf 116561118134336) (lf 153933305774088) (lf 153933305774088)) (lf 35738222026805) (lf 16846135515) (lf 3277077)) (node (node (lf 53328528793625) (lf 15772450916) (lf 53328528793625) (lf 53328528793625)) (lf 106115691323553) (lf 1585320401457348688) (lf 3293515))) (node (node (node (lf 13356032135) (lf 86871619387416) (lf 13356032135) (lf 13356032135)) (lf 92919941079177) (lf 1925327) (lf 68726792429645)) (node (node (lf 46730922074131) (lf 13423108168) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783081) (lf 51132995510293) (lf 68726792364093)) (node (node (lf 120409073885339) (lf 15033983072) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187741) (lf 68725718556749) (lf 3408169)) (node (node (lf 106113677910173) (lf 16912466044) (lf 106113677910173) (lf 106113677910173)) (lf 55530505183301) (lf 8634112179769926238370) (lf 3293533))) (node (node (node (lf 110510650499205) (lf 136349643374616) (lf 110510650499205) (lf 110510650499205)) (lf 1417379) (lf 14832738501) (lf 69826438094895)) (node (node (lf 99516071190661) (lf 16912449571) (lf 99516071190661) (lf 99516071190661)) (lf 7084346957107568115856) (lf 188022797295686) (lf 17249050873)) (node (node (lf 121506840682645) (lf 126457259802696) (lf 121506840682645) (lf 121506840682645)) (lf 9298023808194401697964) (lf 123709890863261) (lf 3424565)) (node (lf 1335331) (lf 125908377182341) (lf 1062977070777794724) (lf 3228009))) (node (node (node (lf 112710479126669) (lf 126454307012636) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 13893165199) (lf 1153052362330144976)) (node (node (lf 1253511) (lf 11275321384) (lf 1253511) (lf 1253511)) (lf 99517749035156) (lf 123709622493385) (lf 3260675)) (node (node (lf 10805829787) (lf 125358687682646) (lf 10805829787) (lf 10805829787)) (lf 106115691405471) (lf 69825498701903) (lf 3522881)) (node (lf 99517145063557) (lf 127008023109831) (lf 66527500738633) (lf 3539321))))) (node (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (lf 6641602578041397330052) (lf 1646665) (lf 15638257893)) (node (node (lf 17043571204103) (lf 10470015004) (lf 17043571204103) (lf 17043571204103)) (lf 15906349229) (lf 53331750412305) (lf 1153051262549885104)) (node (node (lf 1761427) (lf 117659824472116) (lf 1761427) (lf 1761427)) (lf 12752142502) (lf 136904298930377) (lf 3416479)) (node (node (lf 12819095695) (lf 138552827412566) (lf 12819095695) (lf 12819095695)) (lf 12819226783) (lf 123710025195735) (lf 3293509))) (node (node (node (lf 11074117765) (lf 116557896908816) (lf 11074117765) (lf 11074117765)) (lf 8486285992611741450374) (lf 8560262142083443753096) (lf 16712016073)) (node (node (lf 1812111379) (lf 138549069316126) (lf 1812111379) (lf 1812111379)) (lf 12819226767) (lf 15101206729) (lf 141303956185305)) (node (node (lf 14563942553) (lf 12885778496) (lf 14563942553) (lf 14563942553)) (lf 35738221977629) (lf 53332555817045) (lf 3490073)) (node (node (lf 35736342732825) (lf 15772467302) (lf 35736342732825) (lf 35736342732825)) (lf 1153027620231151776) (lf 123710025212121) (lf 3260753))) (node (node (node (lf 40133852209157) (lf 105563317338136) (lf 40133852209157) (lf 40133852209157)) (lf 1044931881915957384) (lf 6241787981) (lf 15906676941)) (node (node (lf 46730922074117) (lf 15033172003) (lf 46730922074117) (lf 46730922074117)) (lf 11879702673) (lf 119311307530389) (lf 1711436585126035516)) (node (node (lf 51129237069845) (lf 1597547) (lf 51129237069845) (lf 51129237069845)) (lf 106115557138605) (lf 105181121531399715324264476) (lf 3162411)) (node (lf 123708011454623) (lf 97926090784102505085681668) (lf 1603340847951945796) (lf 3375457))) (node (node (node (lf 110512261243017) (lf 10940022812) (lf 110512261243017) (lf 110512261243017)) (lf 1925295) (lf 1695823) (lf 1076488969238724782)) (node (node (lf 117110136348821) (lf 105564391079976) (lf 117110136348821) (lf 117110136348821)) (lf 1466515) (lf 999917878962176198) (lf 141304224555201)) (node (node (lf 8117414157133615939732) (lf 13422805064) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 139103053652125) (lf 3195197)) (node (lf 1466531) (lf 1630279) (lf 1071984270166999238) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (lf 8412526040113556504708) (lf 12101532530700077023300) (lf 16712016103)) (node (node (lf 96217938927759) (lf 98966650126366) (lf 96217938927759) (lf 96217938927759)) (lf 3288719399) (lf 12396644407632502292496) (lf 1859795)) (node (node (lf 1761415) (lf 12080472116) (lf 1761415) (lf 1761415)) (lf 12819341499) (lf 9150593986187843240136) (lf 3383707)) (node (node (lf 1318945) (lf 15033262176) (lf 1318945) (lf 1318945)) (lf 11806208975238779502624) (lf 122609976598687) (lf 3457353))) (node (node (node (lf 13221798021) (lf 126453501706256) (lf 13221798021) (lf 13221798021)) (lf 57727649128485) (lf 745551) (lf 893035)) (node (node (lf 1269907) (lf 12080021539) (lf 1269907) (lf 1269907)) (lf 35737416622121) (lf 14430150867) (lf 16712007896)) (node (node (lf 32437673631771) (lf 12885934144) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311901) (lf 51133398294557) (lf 3490077)) (node (node (lf 53330676293661) (lf 16643981419) (lf 53330676293661) (lf 53330676293661)) (lf 565315) (lf 9445746397716005191888) (lf 3473749))) (node (node (node (lf 40134926082057) (lf 116558433779736) (lf 40134926082057) (lf 40134926082057)) (lf 876589) (lf 7315497029) (lf 15906480301)) (node (node (lf 99516071190675) (lf 15435874339) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766673) (lf 119311307415701) (lf 139104127525053)) (node (node (lf 85837127663781805736280084) (lf 16913031292) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139101174472877) (lf 139103053766869) (lf 3309867)) (node (lf 106113677893777) (lf 112713432342661) (lf 125909316706469) (lf 3514795))) (node (node (node (lf 15944059559941) (lf 10469531676) (lf 15944059559941) (lf 15944059559941)) (lf 3288703013) (lf 7449731143) (lf 16040960177)) (node (node (lf 7822230220957885309074) (lf 117659019165736) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 169328347742228) (lf 119311441764505) (lf 17248821441)) (node (node (lf 1302559) (lf 126458065109076) (lf 1302559) (lf 1302559)) (lf 69823350956079) (lf 1826911) (lf 3277119)) (node (lf 55528357437477) (lf 47833655336967) (lf 1071983720075411622) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 10847144907794593103878) (lf 114912455614601) (lf 136904835915945)) (node (node (lf 1187857) (lf 109961766567966) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 123709085573265) (lf 1040505)) (node (node (lf 1261025489527668744) (lf 12885450816) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16845856923) (lf 6241869851) (lf 3162383)) (node (node (lf 53328528793629) (lf 15033417824) (lf 53328528793629) (lf 53328528793629)) (lf 1441187619047604256) (lf 53332690051105) (lf 3195211))) (node (node (node (lf 1171591) (lf 138548129792016) (lf 1171591) (lf 1171591)) (lf 10920940888539839889416) (lf 1794253) (lf 1925347)) (node (node (lf 1220629) (lf 1597475) (lf 1220629) (lf 1220629)) (lf 35737416572945) (lf 14430134419) (lf 16846119099)) (node (node (lf 102815008792731) (lf 14228676692) (lf 102815008792731) (lf 102815008792731)) (lf 95507501207548606221221916) (lf 68725987057741) (lf 3162407)) (node (node (lf 53330676293649) (lf 1925246) (lf 53330676293649) (lf 53330676293649)) (lf 1728707) (lf 9445746397715736690848) (lf 3178845))) (node (node (node (lf 110512261111943) (lf 126454038577176) (lf 110512261111943) (lf 110512261111943)) (lf 876603) (lf 14832771277) (lf 1957999)) (node (node (lf 117110136283283) (lf 1925283) (lf 117110136283283) (lf 117110136283283)) (lf 12953460905) (lf 990909030104334484) (lf 1139548160517701820)) (node (node (lf 121506840682651) (lf 117661166649416) (lf 121506840682651) (lf 121506840682651)) (lf 139100905971869) (lf 139103322218709) (lf 3244337)) (node (lf 123708011454609) (lf 125908377247941) (lf 1062977070778040484) (lf 3457381))) (node (node (node (lf 86321394720901) (lf 117658213859356) (lf 86321394720901) (lf 86321394720901)) (lf 7315234829) (lf 16040730831) (lf 17248919761)) (node (node (lf 14429659283) (lf 11275165736) (lf 14429659283) (lf 14429659283)) (lf 103915996881045) (lf 136903762043081) (lf 3195139)) (node (node (lf 10551960982613844549658) (lf 138552693194836) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 11732696719620923932718) (lf 53332690001999) (lf 3440961)) (node (lf 99517413531813) (lf 127008023060679) (lf 57731273498665) (lf 3449251)))) (node (node (node (node (lf 9463472261) (lf 10939924496) (lf 9463472261) (lf 9463472261)) (lf 15503532199) (lf 7969930299079227113608) (lf 15638241449)) (node (node (lf 7674638247921714299016) (lf 125354929586206) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040468655) (lf 114912724066449) (lf 1040471)) (node (node (lf 153933775577096) (lf 117660629778496) (lf 153933775577096) (lf 153933775577096)) (lf 68723839311931) (lf 16846151899) (lf 3375385)) (node (node (lf 35736342749201) (lf 136354743648356) (lf 35736342749201) (lf 35736342749201)) (lf 106115557105825) (lf 12986944728738600452128) (lf 3342667))) (node (node (node (lf 1122313) (lf 10200834072) (lf 1122313) (lf 1122313)) (lf 792726454291169416) (lf 1794243) (lf 68726792429613)) (node (node (lf 46732801122323) (lf 14227767331) (lf 46732801122323) (lf 46732801122323)) (lf 97318524493969) (lf 186923151433796) (lf 208915598770268)) (node (node (lf 837756402579759250) (lf 15301640259) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472891) (lf 51132995575837) (lf 3424553)) (node (lf 123705863954589) (lf 55531042054213) (lf 1876069) (lf 3342685))) (node (node (node (lf 110511187370117) (lf 138548666662936) (lf 110511187370117) (lf 110511187370117)) (lf 1532077) (lf 15906480325) (lf 13503516619794991923246)) (node (node (lf 117108257235077) (lf 16912769148) (lf 117108257235077) (lf 117108257235077)) (lf 1482931) (lf 14564384979) (lf 141304224751841)) (node (node (lf 121506840682637) (lf 13422649416) (lf 121506840682637) (lf 121506840682637)) (lf 9298023808194401697948) (lf 139103322218653) (lf 3473717)) (node (lf 303139) (lf 7822338331541218279556) (lf 1892455) (lf 3178861))) (node (node (node (lf 112710479093893) (lf 10469859356) (lf 112710479093893) (lf 112710479093893)) (lf 12684992677) (lf 14966972559) (lf 1153052362330144944)) (node (node (lf 14429659271) (lf 105565196386356) (lf 14429659271) (lf 14429659271)) (lf 846776247694688404) (lf 136904298930389) (lf 3285391)) (node (node (lf 10805829775) (lf 126458199326806) (lf 10805829775) (lf 10805829775)) (lf 12953575599) (lf 53332689936415) (lf 3547567)) (node (lf 125906229469349) (lf 127008023044231) (lf 66527500738601) (lf 3187075))))) (node (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (lf 8412526040113757855906) (lf 57729796874311) (lf 136904835916005)) (node (node (lf 9961593105863934074886) (lf 10603487262) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906218125) (lf 53331750395977) (lf 2056419)) (node (node (lf 1302663) (lf 123157382692916) (lf 1302663) (lf 1302663)) (lf 4228358203) (lf 123709622395033) (lf 3449251)) (node (node (lf 14966579343) (lf 14362329174) (lf 14966579343) (lf 14966579343)) (lf 864796144299262110) (lf 123710025162959) (lf 3342661))) (node (node (node (lf 13221601413) (lf 117657408552976) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 647245) (lf 16712016041)) (node (node (lf 1220755) (lf 10604232734) (lf 1220755) (lf 1220755)) (lf 16040583343) (lf 123709085524113) (lf 140754200363224)) (node (node (lf 14563877001) (lf 15772155968) (lf 14563877001) (lf 14563877001)) (lf 68723839311925) (lf 68725987057755) (lf 3522841)) (node (node (lf 53328528777241) (lf 136354877866086) (lf 53328528777241) (lf 53328528777241)) (lf 9445602264933595480224) (lf 123710025212065) (lf 3293521))) (node (node (node (lf 22541666230281) (lf 10201096216) (lf 22541666230281) (lf 22541666230281)) (lf 1044931881915941000) (lf 7315529805) (lf 15906676909)) (node (node (lf 46732801155093) (lf 15033720928) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766697) (lf 117112149942421) (lf 139105067180253)) (node (node (lf 51131384569883) (lf 16643981379) (lf 51131384569883) (lf 51131384569883)) (lf 106115557138589) (lf 123709890978005) (lf 3195179)) (node (lf 88521223381137) (lf 97926681079912863791333380) (lf 1603340847951945764) (lf 3408225))) (node (node (node (lf 6198790635083801870468) (lf 92369446043676) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1532067) (lf 6376005711) (lf 16040960233)) (node (node (lf 117110136283269) (lf 13087604776) (lf 117110136283269) (lf 117110136283269)) (lf 1482805) (lf 123709622509781) (lf 17249018081)) (node (node (lf 8117414157133615939724) (lf 117661971955796) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738356244511) (lf 8265136760400524181660) (lf 3277117)) (node (lf 1859747) (lf 47834058006599) (lf 1071984270166999206) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 12101532526851584983048) (lf 15638257865)) (node (node (lf 113810124972175) (lf 105563719991326) (lf 113810124972175) (lf 113810124972175)) (lf 4228259887) (lf 123709085573321) (lf 1859763)) (node (node (lf 963857191877623942) (lf 136351522422836) (lf 963857191877623942) (lf 963857191877623942)) (lf 12685107355) (lf 8265118743802991411352) (lf 3178765)) (node (node (lf 18144022470681) (lf 15772418144) (lf 18144022470681) (lf 18144022470681)) (lf 1441187619047702576) (lf 1008928926708908190) (lf 3490121))) (node (node (node (lf 7231862348606289805445) (lf 9664552976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 57727649128457) (lf 12175328519692063703106) (lf 909419)) (node (node (lf 1466515) (lf 12080930868) (lf 1466515) (lf 1466515)) (lf 35737416622097) (lf 14698586323) (lf 140754200363224)) (node (node (lf 50029859676187) (lf 13422362691) (lf 50029859676187) (lf 50029859676187)) (lf 68723570810925) (lf 53332555767885) (lf 3522845)) (node (node (lf 35736342700049) (lf 16644923512) (lf 35736342700049) (lf 35736342700049)) (lf 581699) (lf 8302034753247350751392) (lf 3490133))) (node (node (node (lf 92918464454791) (lf 117657945423896) (lf 92918464454791) (lf 92918464454791)) (lf 385059) (lf 7315628109) (lf 139104127590605)) (node (node (lf 117108257235091) (lf 15436374118) (lf 117108257235091) (lf 117108257235091)) (lf 12953460909) (lf 990910679573217476) (lf 1153060609606910172)) (node (node (lf 85837127663781805736230924) (lf 1032259) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139101174472861) (lf 121510733455517) (lf 3326251)) (node (lf 123705863938193) (lf 125908377215173) (lf 130307766132901) (lf 3539297))) (node (node (node (lf 24740957921293) (lf 13087506460) (lf 24740957921293) (lf 24740957921293)) (lf 4094042157) (lf 7449731087) (lf 17248936145)) (node (node (lf 7822230218758660702340) (lf 123156577386536) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387141674136010772) (lf 123709622509769) (lf 1157563659344150720)) (node (node (lf 52231030431771) (lf 14227955796) (lf 52231030431771) (lf 52231030431771)) (lf 69823350956063) (lf 53332690034775) (lf 3350935)) (node (lf 55528894308389) (lf 118211393167559) (lf 1908841) (lf 3252619)))) (node (node (node (node (lf 873787397950718084) (lf 83572547584016) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745435815) (lf 119310502125705) (lf 128108608430249)) (node (node (lf 97317584773261) (lf 116558836432926) (lf 97317584773261) (lf 97317584773261)) (lf 7449468967) (lf 14027448465) (lf 991335)) (node (node (lf 1261025489527668744) (lf 13087801408) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 9224227824150620029082) (lf 6376087579) (lf 3244303)) (node (node (lf 18144022437905) (lf 126459138850916) (lf 18144022437905) (lf 18144022437905)) (lf 1441187618913386528) (lf 53332689952801) (lf 3244363))) (node (node (node (lf 1368199) (lf 9664708624) (lf 1368199) (lf 1368199)) (lf 10920940892388331929608) (lf 1695939) (lf 2056427)) (node (node (lf 15944596496403) (lf 1597603) (lf 15944596496403) (lf 15944596496403)) (lf 11215841098488869093392) (lf 8043744303020015894674) (lf 1135045110511911098)) (node (node (lf 120407194837147) (lf 14362001475) (lf 120407194837147) (lf 120407194837147)) (lf 95509714816837451367415836) (lf 53332555702301) (lf 3211559)) (node (node (lf 88521357631641) (lf 138555109113976) (lf 88521357631641) (lf 88521357631641)) (lf 1859779) (lf 9445746396616225063072) (lf 3244381))) (node (node (node (lf 84122371432581) (lf 10201423896) (lf 84122371432581) (lf 84122371432581)) (lf 10994736881380318609442) (lf 15906513101) (lf 69826438291535)) (node (node (lf 99516339658901) (lf 16643981347) (lf 99516339658901) (lf 99516339658901)) (lf 11879653521) (lf 990910679573102740) (lf 1153060608667254972)) (node (node (lf 88521223348365) (lf 123158724870216) (lf 88521223348365) (lf 88521223348365)) (lf 139100905906333) (lf 123709890928797) (lf 3309873)) (node (lf 7084274890716363292816) (lf 117111747289221) (lf 1044961022799544484) (lf 3506533))) (node (node (node (lf 95117487743109) (lf 123155772080156) (lf 95117487743109) (lf 95117487743109)) (lf 11879686309) (lf 14027448463) (lf 17248919729)) (node (node (lf 1302681) (lf 136350717116456) (lf 1302681) (lf 1302681)) (lf 103366241173668) (lf 119311441666201) (lf 3227907)) (node (node (lf 86441664369572614550798350) (lf 14228111444) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 11732696719070832476190) (lf 69825498701911) (lf 3473729)) (node (lf 95119098552453) (lf 118210990497927) (lf 66527500755017) (lf 3473785)))) (node (node (node (node (lf 10000343173) (lf 98965710602256) (lf 10000343173) (lf 10000343173)) (lf 127004935774343) (lf 8560226109437932765320) (lf 136904835899593)) (node (node (lf 7674638256168252850316) (lf 126454441230366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 15101206733) (lf 843863)) (node (node (lf 1261025489527668744) (lf 123158187999296) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723570860085) (lf 14698569883) (lf 3408153)) (node (node (lf 53328528793617) (lf 138553766936676) (lf 53328528793617) (lf 53328528793617)) (lf 141300197728417) (lf 1585320401457348640) (lf 3178833))) (node (node (node (lf 22541666164743) (lf 10939990040) (lf 22541666164743) (lf 22541666164743)) (lf 1044931881915957412) (lf 1053962173398220994) (lf 13429720636300764741676)) (node (node (lf 29139004497941) (lf 14228414548) (lf 29139004497941) (lf 29139004497941)) (lf 11879702697) (lf 186923151433748) (lf 208915598770236)) (node (node (lf 981871590655615122) (lf 15302418532) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665309) (lf 68725718556701) (lf 3457321)) (node (lf 88521357598865) (lf 55530236715013) (lf 59930430971941) (lf 3162463))) (node (node (node (lf 110512261111941) (lf 10201579544) (lf 110512261111941) (lf 110512261111941)) (lf 1925293) (lf 13758931085) (lf 16040911055)) (node (node (lf 117110136316053) (lf 1032227) (lf 117110136316053) (lf 117110136316053)) (lf 12550840499) (lf 14967054551) (lf 141304224751809)) (node (node (lf 103914386137229) (lf 15772221512) (lf 103914386137229) (lf 103914386137229)) (lf 9298023808194401632412) (lf 139103053717709) (lf 3506485)) (node (lf 319523) (lf 8412634141899923931268) (lf 128108608413863) (lf 3195245))) (node (node (node (lf 918828891648401540) (lf 15771861020) (lf 918828891648401540) (lf 918828891648401540)) (lf 11611185293) (lf 8781650092566125265038) (lf 1071986469257216176)) (node (node (lf 1761433) (lf 13087703092) (lf 1761433) (lf 1761433)) (lf 103366241058964) (lf 136903762026697) (lf 3293443)) (node (node (lf 12819112095) (lf 14362173526) (lf 12819112095) (lf 12819112095)) (lf 12953575583) (lf 69825498701855) (lf 3178821)) (node (lf 125905424130181) (lf 7896134315035445444742) (lf 57731139051561) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26f639087f50f91 0x9fc0b049bf8b3e 0x20143e849c184fa 0x1c343d984da8fa3) (w 0x15e44e1c11d0e3a 0x271e2bc84da938b 0x1eca4e4c0c705d5 0x201440149cb9022)) (q (w 0x1af44e7c7c7139b 0xac1ef49d18b3e 0x1b3c26784d10c86 0x4f24e9c4af0d62) (w 0x502054c1510152 0x5460b1816b061e 0x134401580d3002d 0x36c00b49d5899e))) (q (q (w 0x204440749d7819a 0x694060811493b3 0x27761e884d293b7 0x2fc17549df81ce) (w 0x24224f1c32513c3 0x9a24f2c9110c86 0x255a1bdc37b0702 0x25821c0c50b0a12)) (q (w 0xe061c089910a0e 0x216c425850510a1 0x20143b943818702 0x26ec36f892c8a0f) (w 0x27a63ff879493cf 0x1f124f5c4a50b59 0x168440789ed9022 0x27c63fa875a93df)))) (q (q (q (w 0x1ea24f9c62b0d5d 0x27de3e389f5900a 0x174a4fcc6430ba5 0x27b43d949fb8c46) (w 0x27f610e85e893db 0x1de43e5c7cd0f95 0x1d62500c5a113ff 0x1d641764a038a0e)) (q (w 0x281e3fa87aa940b 0x1c62504c3c9099d 0x20443b846fd8dfa 0x1dd44f882f08e33) (w 0x1aba506c38d1417 0x7d41344a0f8c4a 0x284e16382689423 0x1b5a50ac3c909ad))) (q (q (w 0x1c243964a178c86 0x244c06f89768e13 0x1d343e1879a8e5b 0x258250cc257085e) (w 0xb8417c4a1b8d56 0x5a50fc0d5143b 0xd243694a2181aa 0x95c381874e9447)) (q (w 0x289625684d08e9f 0x26e2513c3550da5 0x1acc1344a298d3a 0x28b62b184d09457) (w 0x28be2a78561087d 0x9a2518c2dd05f1 0x20143ac4a3384ee 0x23644a48016946b))))) (q (q (q (q (w 0x28de32486d69293 0x1f343af4a398aca 0xbb451ec7af1477 0x142c4c14a3f8982) (w 0x13e44aa44f789ee 0x1eb227bc4f712c2 0x17aa520c7d50fda 0xd5417c4a43843a)) (q (w 0x203a523c0e5148b 0x1f343d747198e32 0x203e16a82468f5f 0x29263ba87f50fe5) (w 0x1482525c6430cf5 0x15642d64a4d8d62 0x1d363a68256949f 0x294630b821f0489))) (q (q (w 0x19ea529c6ed0d05 0x224c00b4a5588ba 0xb7452248939112 0x295e16a8244948b) (w 0xfc44aa4a598c52 0x27c44034a5b87f6 0x1b0452ec2eb13e3 0x298629c833114bf)) (q (w 0x28bc4ea4a63817e 0x28be3fa880693ab 0xbc4532c9f10d81 0x28860738a2094cf) (w 0x1b02534c5df0d59 0x38c26b4a6b8a72 0x10fc00b85610792 0x29b64ea84af0962)))) (q (q (q (w 0xe5a50ac5611429 0x2472537c2ab031a 0x18e433f4a718dd2 0x29d62ea896a94e7) (w 0xe44283c5071005 0x1d64402873a94ef 0x1cf43fa877494f3 0x29f61e785d694f7)) (q (w 0xba253fc6b50d25 0x2a06198853914ca 0x217a541c4ff0d59 0x1b6c3534a858d3a) (w 0x1b0405a8a5c950f 0x29c00b4a8989a2 0x146c26784d10056 0x68441d4a8b895a))) (q (q (w 0x2a3e542884e951b 0xecc1ff84ad13a9 0xe52548c03b03c6 0x2a560d08a9386de) (w 0x1f243c5c7f50f15 0x2a660258816952f 0xc3a487ef0ded 0x2a761a982689537)) (q (w 0x2a7254fc7f50e79 0x2a7617c83418682 0x213a550c6390d7d 0x29a42758aa38d3a) (w 0x1c1440186c0954b 0x273e4e786c0954f 0x284417d4aa98b46 0x2aae3f787969423)))))) (q (q (q (q (q (w 0x217a556c2dd05f5 0x20143c44aa5954a 0x27dc25e4aaf8f52 0x4dc2a885209563) (w 0xd0c1ab82689567 0x2ad60f785c886af 0x1e4a380c7030e01 0x1c0e217870f0ffa)) (q (w 0x1c3e38287a90979 0xbe407080d1002d 0x210c41c82dd156f 0x2ae618c8327065a) (w 0x1ad455dc2e30d25 0x10fc1348abd8966 0x214c2e986450c8e 0x12f442c83b9077a))) (q (q (w 0x1b0440387070f56 0xec0f183b31572 0x213c1fd85e10bbe 0x2a14552884d0a62) (w 0x1b6c42e86e9108a 0x34450e4aa58442 0x2afe0688a44943b 0x2a3a560c0e11489)) (q (w 0x2a96552884b07ea 0x2b0e29980c9097d 0x1aa2562c1e905d9 0x2a965528ac78bbe) (w 0x201c38387ab0979 0x2b2619387ab8d82 0x2b2e0f785ff0b91 0x2462566c3790749)))) (q (q (q (w 0x174a567c921077a 0x29dc3604ad18c8a 0x2b4e501839094ef 0x273c2cf4ad585d6) (w 0x1a0c13d867a95af 0x2b6e27586a695b3 0x2b6633d8ad90ca5 0x1c7a56ec5070d7d)) (q (w 0x2b7e08f86c5139a 0x1d043c7c7cd0f1d 0x1c9a571c41115c3 0x87447547278e16) (w 0xea41a5837a95cb 0x8d2573c1bb0756 0x12f2571c5ff15c6 0x3044344ae9877a))) (q (q (w 0x2bb6503880695d7 0x18e41dc86bd0986 0x2722577c5d50bae 0x24b4578c32714ca) (w 0x2bd63d784be95e7 0x2be63608af79016 0x2bee0638531064e 0x1bde37c86f70005)) (q (w 0x1d7a37cc32714bd 0x2bf61768af595ea 0x2bfe16c81cd0755 0x2c0614f82990745) (w 0x103a4dfc9bf023d 0x18e435e4b038bfe 0x2c1e34e8904960b 0x472584c3190d81))))) (q (q (q (q (w 0x114c1ee4b0b808e 0x2c362ea867f005a 0x174a53fc4b314fd 0x1345814b0d961a) (w 0x24041de89089607 0x219c0268870961f 0x177c27086ac9623 0x2c5605a84c29627)) (q (w 0x1d0a58bc2dd05ed 0x1ba447e47438e16 0x2c6e06382ec9633 0x95a385c70b0ec1) (w 0x2a5c2d14a9b9536 0x2c7e0d9811c963b 0x238a590c6e91259 0x95a591c8e515e2))) (q (q (w 0x2bdc35e47498e92 0x2c96026840e95ef 0x9a23cbc797085d 0xcfc1344b278672) (w 0xc44508435186a2 0x1032508c6370d16 0x26ea594c5a3152e 0x1a2c17e4b2b8db6)) (q (w 0x47a596c355144e 0x190c2ea4b2f807a 0x2cce402871e9663 0x1f443c44b358eb2) (w 0x2ce63e8873a966f 0x1aa59dc02905f1 0x9f417c4b3d8042 0x1e363f6878c967f)))) (q (q (q (w 0x31c5754b418e46 0x2d0e5a0811e95d7 0x168a5a2c7750729 0x17525a3c11f137a) (w 0xee42604b498ca2 0x2d3636d86a89697 0x69c4354b4f8bbe 0x27d438f4b518366)) (q (w 0x1bcc378800296a7 0x47c5998a048de3 0x281606386f383de 0x2cce38287a9097d) (w 0x2ade16e8351156d 0x1cfa5aac0b10d25 0x2d5e391873f8fda 0x26145acc69d1375))) (q (q (w 0x24aa5aecb1316b7 0x2bc45904b5f8dd2 0x2bc45384b618d3a 0x1c1438f811896c7) (w 0x3043d4c4bf0f52 0x244c55b8885034e 0x12fa5b2c531136a 0x8845b24b6796a6)) (q (w 0x1a7401d83b303c6 0x2da60ee8b1a96cb 0x2d862988b6116c9 0x2b1c5b0853116c5) (w 0x1ea25b1caa51626 0x88455b8875034e 0x14c401d81e30766 0x2d845b189051302))))))) (q (q (q (q (q (q (w 0x2a945898b5d158e 0x78c1108ab696cb 0x2d940608875156f 0x2d844c08b63120a) (w 0x2c4c552803b0766 0x27125aecb5d158e 0x1fd439049c58336 0x4645b1c77516c3)) (q (w 0x2dae171831696cb 0x229a5aec6db16b9 0x1aa25b6c987138e 0x23ea5aec5df16ba) (w 0x1a744bb4b6f8d3a 0x2b8e0f78ae296e3 0x2dce05a852309a1 0x2a760f182dd1539))) (q (q (w 0x13ac5bacb6f11d9 0x2dde10e85df0d5a 0x4725bcc3db0bad 0x2df61cb8b7b96c6) (w 0x2dfe4aa891d009a 0xe5c0268a7b0461 0x4725c0c92d12ca 0x1a745c04b83809a)) (q (w 0x194c33f82ab16fe 0x1a4c25880170406 0x9a419c831116a2 0x10c421d8471156e) (w 0x13ac27f831907fe 0x1ab417c81e904fa 0x2ddc11082dd155a 0x83c0f183b31442)))) (q (q (q (w 0x17842f185df0076 0x259a510cb4f154a 0x2d745108b711626 0x29d60f48a749443) (w 0x2dc255bc0c3023d 0x2b8c4b54b1396ba 0xecc33f8b0d0902 0x8d2571c95307ca)) (q (w 0x472586c1ef0bfe 0x2dde40187050e3e 0xc9c02686390d7e 0x8c25bfc6e91236) (w 0x1c1c39e8b0d14ea 0x2b8c15583970eea 0x246c0d9832716fe 0x177c107804d0dd2))) (q (q (w 0x240c55285e10bc6 0x2d3c4ba8ac71442 0x2c4c4b383f512a6 0x8c65ae8ae516ba) (w 0x275649389d510d5 0x29b253ac69d1309 0x78c1d983ff09fe 0x1e404f4a6d8076)) (q (w 0x1c143ac82ea95c7 0xfd42758a908eb3 0xaac5394a9194da 0xbaa539c3970d7e) (w 0x168251dc7251476 0x4724f6c4db13da 0x1a744964ae59682 0x2d063748b13923a))))) (q (q (q (q (w 0xcc408f8aa70e3d 0x1345a880bf0a72 0x12b448c8a9113aa 0x2d041fa83fb09d6) (w 0xecc374892711ca 0x8c4552803b03c6 0x27565a78b5f043a 0x2caa548c3db09ad)) (q (w 0x2d765a78b4194ea 0x2d745afc4eb0d59 0x29a25aec2310bbe 0x2212534c23109d6) (w 0x18dc53688750d3a 0x2dfe155867e94db 0x1c1c401877514e5 0x46438f87210e0a))) (q (q (w 0x29b423883270366 0x8c44ea8b5d14d2 0x2e062ef85e3154a 0xe5a5c2c16910c1) (w 0x1c84383877516fe 0x25c0b247218366 0xc4416d8b1102d2 0x19fc35b825d062a)) (q (w 0x148c31c8721023a 0x6cc1c486c10d7e 0x13444540978c6e 0xdbc5b64315912a) (w 0x9743294721862a 0x2dfe31b867f0d6e 0x7a41744b8787b6 0x5c5c38b7f0bae)))) (q (q (q (w 0xe5c15587210202 0x1dcc3ad811d0722 0x1c1438387b30e3e 0x200440188070e1a) (w 0x6cc1f283b3012e 0xfc45c080b5064e 0x29b4218843908e2 0x178c2ef803b03c6)) (q (w 0x8741188b4f0bc2 0x27545ae8aa50442 0x2004539409794d2 0x174a382c3270ee2) (w 0x1cf458689a11542 0x1dd440287f51006 0x1c1e02683270ee6 0x27c050801d002d))) (q (q (w 0x20dc15581b90202 0x2b7a386c397056a 0x1c3444280bf0a72 0xe5c155867f0c72) (w 0x25945b6804d0e0e 0xc9c0f1820f11f6 0x6cc38288110f66 0xfec5c189548e0b)) (q (w 0x1c7c55281b307e2 0x18e435f8803100a 0x11c42ef82ab0cfe 0x23b45ae83270bc6) (w 0x6cc19383970d3a 0x11ec1fd83f10e0a 0x17842f18aa508e2 0xf941d9803b0bbe)))))) (q (q (q (q (q (w 0x1a74476470796ba 0x1c860268b0c8e1b 0x1c3434e895512f6 0x1cf435f86390ba6) (w 0x1dd440287f51006 0x83c38287070ee6 0x177c01d83b307ca 0x11ec23885e30bc2)) (q (w 0xc9c55283f107f6 0x15dc47d470596ba 0x15dc4b2470791da 0xba2386c3f114b6) (w 0x1c34026840f045a 0x20343be87610e0e 0xaac33f86390d8a 0x1e243e383970b3e))) (q (q (w 0x178c2ef83e50ee6 0x2a940d983fb08e2 0x1c141dc8b5d064e 0x8b65ae8327154e) (w 0x178e25882e50d25 0x1345818ae11619 0x25ec2bb89c28e0f 0x1c1e02687071342)) (q (w 0x296c386c69d12c9 0x1c1c5ba473d87e2 0x178c00b83db0e7a 0xee41168539012e) (w 0x78c1078b5d0e0a 0x178401d83b307ca 0x2a940d983fb0462 0x8b634e8912812f)))) (q (q (q (w 0x288404b8705920a 0x275458c409787f6 0x25e10e8a21012e 0x2b1a383c21d11c9) (w 0x2d7c1ff4097812e 0x177c11880970766 0x8c42ef8a830076 0x8c64ff85a2812f)) (q (w 0x177c39ec4f90d59 0x1b6c5a0875b812e 0x1ab23d9c5df0d52 0x142c35648018a06) (w 0xcc40648a5e9007 0xc9c0d08ad6900b 0x27fe34e891c93ab 0x684510cad305d1))) (q (q (w 0x29a634e896694b7 0x29b6198819515ad 0x13e434e80f71131 0x29ce04b85df0d5a) (w 0x259c29889d514e1 0x25c2ef88010d3a 0x1cf4539857f0f66 0x2752538c0970bbe)) (q (w 0x3dc4538b210af2 0x25dc27c8531130e 0x177c53888010d5a 0x1f023d9c7b3012e) (w 0x1f062c1842f13d2 0xe5a1adc30f06b5 0x2ac42cf49d5856a 0x1ecc3ad870493d3))))) (q (q (q (q (w 0x29c61a28b268f67 0x12da539c27d06bd 0x9a418886930162 0x78c16e8aad04fa) (w 0x28c411085e10766 0x142c1ff843b0872 0x20043d989d70d5a 0xec1d981e30eb6)) (q (w 0xd8a04bc0970bbe 0x2b1a1aec35d04ba 0x16242d74097812e 0x175c22e85d486c7) (w 0x177e37389948b5f 0x134a2f0cb65072d 0x14fc402475b895a 0x1df43b082ec8f67))) (q (q (w 0x201629f8af88ec3 0x43a4ebc6250d59 0x12fa550c013001e 0x18643544aa58a7e) (w 0x2b1e27886aa9563 0x1b44345827705ed 0xb0c1d44ad384f6 0x4b40978a1895bf)) (q (w 0x2be65a9811695c3 0x1aa258cc4fd0d55 0xe1a593c60d0dce 0x17a25a0c25904ba) (w 0x2d763038b4f8b72 0x2db60038005021d 0x82c104827d1461 0x104a5bacb6d1542)))) (q (q (q (w 0x2be42604aaf955e 0x2e0651787d296ff 0x13925c3c30d06bd 0x2cec58b4b898b0e) (w 0x2b1a5c5c2dd1677 0x16142724b8d8dce 0xef42604b8f8966 0x2e4e08289489723)) (q (w 0x2e5602680471045 0x2e5e19d834b04d1 0x45a5ccc2cf04d1 0x1ffc3c04b9b96ce) (w 0x1ab25cec7a10f03 0x2e862828b9f8c3e 0xbda5d1c6e70d55 0x2e9612e82df0412))) (q (q (w 0x2c5c05380291291 0x103a5d3c2dd05f2 0x196450c4ba9966e 0x129421246578cae) (w 0x2eb62828a0e9757 0x1aba5d7c6130d59 0xcc41774bb18dce 0x2e5a5dac0c91767)) (q (w 0x2ede1d483ab06fa 0xb0c1348b971599 0x29c2566cbb7059e 0x12642db4bb98586) (w 0x2bb43614bbb8ab2 0x1f4e3fa87d2977b 0xdea3ebc7cd0fad 0x1fd61d283ab059e)))))))) (q (q (q (q (q (q (q (w 0x16d25dfcb0f0981 0x161c2da4bc18b12 0x156c2db4bc38926 0x16142a585b0978b) (w 0x2f263128952978f 0x2ed2361cb810d85 0x1fb43ea4b818eba 0x2f2e30386ac976b)) (q (w 0xbec17c830d14e5 0xeac166837a94e7 0xdf45cc4bcd874a 0x2e661d283ab06f2) (w 0x2e043f687d51595 0xc123eac1ef077a 0x28bc3f947ed8442 0xde413447f38d82))) (q (q (w 0x7c01082fe945f 0x2e0632186d09597 0x134a519c29b1465 0x2f462568bcf81be) (w 0x2b82380c7010005 0x6440a6814f00de 0x16e430285e880df 0x2f4e02584128323)) (q (w 0xeac1d4837d14e1 0x2f5e04480a097ab 0xbea1afc26306bd 0xa8c1824bd98406) (w 0x2cfe59f82fa97b7 0x28a3bdc77d0ef5 0x1bac3554bdd8956 0x1294307842297bf)))) (q (q (q (w 0x1f5e3eb872497c3 0x13425f1c0370609 0xdf456f4be58aaa 0x2b7e1a6833d04d2) (w 0x2f9e1a6833d04d1 0xd825f4c0c91549 0x17921b0c25904c6 0x1df43994beb8b72)) (q (w 0x28a634c8a288e67 0x21ea5f6ca490729 0x1e0a5f7c9a9065a 0xf1e1e3842f1556) (w 0x2aae5ea8bb91731 0x2ee636786870bb1 0x784012827f0411 0x1ade31b86b697ab))) (q (q (w 0x100a332c6330cc9 0xecc20044038766 0x16ee1db85ba8803 0x12da1ffc3b307fd) (w 0xec41f144b7876a 0xf761d883dc87c7 0xf821efc3b107bd 0x78c11243e18762)) (q (w 0x194e3188652844b 0x812104c1e10411 0x784105420583c2 0x8360f0820c8417) (w 0x2f42103c1e1040d 0x7845194bd189da 0x2eb63738bac9467 0x18fa320c62d0c81))))) (q (q (q (q (w 0x77c10a463f8c5a 0xf161d683c4842b 0x294232ec62f0cb9 0x13d43564a5180aa) (w 0x2b4e1a98ad297e3 0x2f325d2c2671749 0x10f44e94bcd8382 0x2a2e21e8a8a93a7)) (q (w 0x195a536c53914d9 0x212455c46578c5e 0x1bfe37f80029573 0xa37ac6f50005) (w 0x1d1412b40038df6 0x1d163a382568df7 0x10ba12bc74b04ad 0x1e5421747478f26))) (q (q (w 0x1e4e3cc842e8e97 0x10ba3cac79b085d 0x2044398442f8f3a 0x1c963e687248e63) (w 0x1c52397c77d0e5d 0x1ff439a47158ffa 0x1df63fe87be8e6b 0x1d1a37dc7fd0df5)) (q (w 0x1ffc38847478ffa 0x1d963ff87648e23 0x1bd23ccc7ff0fbd 0x1ffc3a246f58ffe) (w 0x1d2e3ff874a8e8b 0x1f6a3c1c7ef0f05 0x1f9c3d2479b8fde 0xe3f380028f3b)))) (q (q (q (w 0x1e4a12bc7e704ad 0x1f0c3c247938fce 0x1e963e187a68f0b 0x1bfa3d3c7c30f75) (w 0x1f0c3ca46ff8f86 0x1cae3b7872a8f2b 0x1c4a39cc76f0e71 0x10dc00b47138ede)) (q (w 0xed61da8016886f 0x5a1d8c3b1002d 0x251400b476f916a 0xece1d980168f77) (w 0x5a1dbc3b7002d 0x10f400b44338866 0x1efe4738016887b 0x5a3e1c93f002d))) (q (q (w 0x24d400b47cd9262 0x1f7e48b80168fb7 0x5a3f3c94d002d 0x24e400b47ef92a2) (w 0x1ffe4a180168ffb 0x5a408c849002d 0x23fc00b48499276 0x5e4378016916b)) (q (w 0x10fa00ac015087d 0x2c21f486f916e 0x46008843e8017 0x16ea21fc8d510dd) (w 0x76c3b745bb83ce 0x1eee46987ba8edf 0x1efa1dbc1e7076d 0x232c3e147bf9156)))))) (q (q (q (q (q (w 0x1f3645d87cc8f87 0x1f7a3edc8bf0fb5 0x23743f347df9166 0x1fbe47087ee8fcf) (w 0x1ffa3fec8c30ff9 0x20fc40847ff919e 0x212646388489023 0x5a437c8af1169)) (q (w 0x10d44e9401790ca 0x22d641f8ab89157 0xba245bc1ef05d9 0xc9c44148d583de) (w 0xf3c21248e7864a 0x245e25288ff8c36 0x2522498ca3511a9 0x26bc0058011002a))) (q (q (w 0x24e63e885c6926b 0x286249dca490721 0x17243168271089a 0xef44b2444d8b8e) (w 0x7ec17d493f9342 0x26824a2c2dd1287 0x16b24a6c9650bf6 0x8742f349518926)) (q (w 0xb041668a2e93a7 0xea2517c3ab074a 0x2f9c1608ab986fa 0xee426a4bf3945e) (w 0x2fde18c839697eb 0x2e9416f802905ed 0xbfc5ea816a974b 0x2fee06084c297f3)))) (q (q (q (w 0x130a5a1cb430825 0x2ffe08f8bfd96a6 0x104a600c5330182 0x9ec5154b1d963a) (w 0x1aaa13dc6d70da6 0x84c54d4c0389d6 0xa0410442118422 0x1a2c17b82f90052)) (q (w 0x8ca602c6d70da6 0x2c5c18281e9041e 0x2e9417c4c0785ba 0xb041344ba585be) (w 0xf405142cd859a 0x89c0f48bd50472 0x302e2b9859e9813 0x30360ef81dd0465))) (q (q (w 0x1ac42c584b31565 0x303e393811c9567 0x14cc608c0c1097d 0x2e9e0868ba69827) (w 0x1fda60ac10b1145 0x303435187f78e7e 0x15c42cf4c1791ae 0xdfc4534c198a4a)) (q (w 0x30762928c0a9837 0x1f1a60fc0bb0231 0x148c610c59f1666 0x2d40f482fc9847) (w 0x1724613c2dd184b 0x30a61d6893d0982 0x1d9a615c6b30da5 0x8e2616c33704ae))))) (q (q (q (q (w 0x2a7c5b0811f184a 0x30be04483b0984b 0xec2001c0030e35 0x82238dc2e10212) (w 0x1c6c17e8c0904ee 0x12b411384d307a2 0x1c6e27487fb0e86 0x17142e381f10789)) (q (w 0x30c605a81189813 0x52a619c2dd05f2 0xb41ef414b816e 0x1a2c274845d05fa) (w 0x1b4c36b84d109aa 0x30d6256856301ca 0x30de2b180e509a1 0x134261cc55f1411))) (q (q (w 0x162c49a4c3b81ce 0x543ef4c3d8b1a 0x104a61fc00b0022 0x1fba620c04d077a) (w 0x310e4da800b0022 0x311603a805b0145 0x224a5ebc05117ad 0x21845608abf021a)) (q (w 0x31261bf83a0988f 0x2322625c03f0239 0x223a626c1dd0b8e 0x4343f74c4f8216) (w 0x314e085886098a3 0x168a62ac1a70336 0x6040b04c578a62 0x316e34b89a898b3)))) (q (q (q (w 0x135422f802707bd 0x134262ec0e502d6 0x31860728c5f89d2 0x318e256886b1232) (w 0x8e42e580430789 0xc8619086c098cb 0x319e6228bd71291 0x31a608181091291)) (q (w 0x12f25c9c10d1725 0x31246234c6b875a 0x311408487ee988f 0x229c08188370952) (w 0x6341558c498d2a 0x31b662a81b10336 0x1e94637cb0b0915 0x111c23386410fc2))) (q (q (w 0x1f9a638c5a30b3e 0x40c2548c4517ae 0x31ce44188a5106a 0x1c9c1388c6d18e1) (w 0x1a8c3fc87cb0ff6 0x6346244c6d880a 0x312662a81b10336 0xbf4638c0b5023d)) (q (w 0x113416e81e90456 0x1e843a5825504a6 0x1fc43e887fb0e4e 0x1fec3938c6f04ab) (w 0x31d616e82fc98df 0x171a63bc7271895 0x12fc05a8c7503d2 0x31b43e889f506aa))))))) (q (q (q (q (q (q (w 0x221263cc6a30fe2 0x95463dcc191826 0x1fe43e587f113ea 0x15fc62942558692) (w 0x11c08f80c1110a 0x1fec39382550916 0x3040a7425588ce 0x1d2c126887d00e6)) (q (w 0x93624587a10e22 0xad408f80c110d5 0xc641264c53808e 0x27d4635872f18de) (w 0x1fec3938c530fe2 0x119c63c825518f6 0xaac62485a30b3e 0x27d463587f90f96))) (q (q (w 0xf043e88c4d080a 0x1fc4636870f0786 0x6c4639424d8d46 0x9560c681a70336) (w 0x15fc624c10b1149 0x93412a859f1376 0x1a8c3fc87cb0556 0x19043cc8752849b)) (q (w 0x24fc3874c4d8572 0x314e35187f10d2a 0x31b63a387dd0c81 0x8d2126c24d18a5) (w 0x18b46364c538086 0x311e1a48c4698db 0xd2444b86e31869 0x69c0c68c46986b)))) (q (q (q (w 0xdec1d34c6f8336 0x158c6314c738c96 0x6cc0d3891b16a2 0x31be12a840518de) (w 0x66c62a810b1869 0x158c1aa8c5c986b 0x30d448d8b51095a 0x8d261ac1b3031a)) (q (w 0x1bec3a84c7983d2 0x30d46244c7b8572 0x934155819b18de 0x31be3a3879e986b) (w 0x1e046044c7d8916 0x139263fc48b0f42 0x9c43204c8187ea 0x1e843cc8c7f1907))) (q (q (w 0x1f4420284670916 0x111c2e24c858fe2 0x1fc43e88c850886 0x1c043c34c858d46) (w 0x6e1d6801b078a 0x1fec3938b0b1909 0x30d42cf85a3049a 0x93635187f90f96)) (q (w 0x1c061d783ad1605 0x1fec3938b8312c9 0x30d412686950d46 0x43408287e6849b) (w 0x12b427489df1607 0x321634a89ba986b 0x24b460d83470741 0x66c0d9818d18aa))))) (q (q (q (q (w 0xaac644c695190f 0x323631686bc9917 0x323e0ef81dd0469 0x1af431d8ae90915) (w 0x119c15c87570f4a 0x324e13786c49923 0x1e742454c958c7a 0xcd425e8767077a)) (q (w 0x119c4e686c11826 0x27d43fc87cb0b46 0x1c3a609c6a30fe2 0x9446094c978782) (w 0x273464a89f51922 0x325c3fc87cb0b46 0x1c3a609c6a30fe2 0x1e942454c91877a))) (q (q (w 0xc7425e874d077a 0x32662338c8d0d82 0x168a64dc31d0d81 0x304c15688df1932) (w 0x1f2c4e68c9513ea 0x1a8c3f88c970ff2 0x1a8c3fd87271616 0x32665c1848a9827)) (q (w 0x1d5c3d286bd0c76 0x32543fd87270572 0x168c23387f1139a 0x327635187f90f96) (w 0x1c9c08f8c270469 0xcd264fc7fb0e86 0x1d9437a80730296 0xfc24587a10e22)))) (q (q (q (w 0x327c0a5c04d0086 0x1f0436085170632 0x32343fd872f05ce 0x119c35187f1139a) (w 0x1e7c64c4335929e 0x1c9c19a85730e8e 0x1fc44e68c8d0ff6 0x1f2c2d1894f08ce)) (q (w 0x1af219ac6a30ff2 0xa3419a47118c76 0x1c4464a8c9d04a2 0x1a8c3f889cd1916) (w 0xf143c28756866b 0x323c2e482b9009a 0xcd400081dd049e 0x1c4464a87fb0e86))) (q (q (w 0x1a8c3f887d1139a 0x1d343d28c98849f 0x119c64687fb0e4e 0x1fe43e585a30e22) (w 0x1a8c3f889cd1936 0x1d5e5ce848a866b 0x323c2e4804d078a 0xab419a800103ba)) (q (w 0x32543fd8743049e 0x322c2d1871108ce 0x1f444e687f90f96 0x32a000c6a30fe2) (w 0x2c2c00040038006 0xb9c64586951826 0x1a8c12687fb0e4e 0x4644859e8003)))))) (q (q (q (q (q (w 0xaac35187f90f96 0x32e08588a68003 0x31602180c5023d 0x220a126c22b0239) (w 0x28c2127c349068e 0x1c9c3fd47658692 0x2e7622183c48f0b 0x1f74378824d18a5)) (q (w 0x314e1a48b169827 0x11ac0434c899376 0xae4125837502f2 0x32563b587170eaa) (w 0x1db415c824b06e9 0x21c38a86fd0ea2 0x2940ba817308d6 0x4640218c950dee))) (q (q (w 0x122a37ecc4b023a 0x24b238ac42d0856 0x1db41ba4c899912 0x5e40b9830b04ae) (w 0x92c2278c6c8617 0x172a636c44d0b8e 0x150a227c44b089e 0x1ee464ac0bb016e)) (q (w 0x32663cb87930dee 0xc12626c2711899 0x12b462f4c9d85ba 0x302425d85c498bf) (w 0x31ce63986d6993f 0x1f8a650c68b0da5 0x1b8c4964ca38e9e 0x32260f48c88994b)))) (q (q (q (w 0x46200dc4bb0035 0x26ea653c5131932 0x31342e34ca5994a 0x1654393811d008e) (w 0x1f44644844f0ff6 0x32a654c6a30fe2 0x8d40218ca70afa 0x31dc2278ca9051a)) (q (w 0x1c9c2ca89b31912 0x1fc43e887fb0e86 0x329e46f894f0d46 0xbfa631cc631235) (w 0xa440bc4ca9849e 0x1e143514cab851e 0x28c2656c11d0f0b 0x14a4657cc63049e))) (q (q (w 0x32ba658c5230a4a 0x32c464c852f0a6e 0x134021803f016a 0x3266291811d0232) (w 0x11c04282150469 0x1f741858c4d0e6a 0x32c1388c831956 0x1cfc22786970b8e)) (q (w 0x1c7439187d10e62 0x3122042c9b30e3e 0x150a185c92d0eca 0xf1405b87830f6e) (w 0x5d200dc4bb0036 0x92c1ba81318262 0x1dac39487550572 0x32ac29980bb0dee))))) (q (q (q (q (w 0x258c62f897486eb 0x246c62f89188e53 0xdd4394c7290eca 0x6c2e487d90e66) (w 0x2d4213842d0616 0x134021803f008e 0x21408e81191932 0x329c64485231366)) (q (w 0x253c00086951916 0x1792042c69511be 0x320c64f430b87ea 0x122c3d087810f32) (w 0x1cd625684d486eb 0xd9c1c8830902ed 0x5de62586f70e92 0x1a8c3fd87270499))) (q (q (w 0x31b2126c0850366 0xdd42d047558a26 0x113c3fc87cb0eaa 0x13408c87f10fa2) (w 0x1a8c3fd8727023a 0x304c3d38c9486eb 0x6c2e58c830fc2 0x10c1148375085a)) (q (w 0x1c9c08e8119009a 0x113c3fd8c770e86 0x6e35187f10fa2 0x183c1fa84a9083d) (w 0xee44b289ab106e 0xc641c842298982 0xad4156801a86eb 0x214000824d0366)))) (q (q (q (w 0x6e34a88df129e 0x172a042c04d0821 0x1dfc15c83c50c7a 0x18b42e3424d8ea2) (w 0x18f413786be8573 0xf161b4839084df 0x24bc3aac4ad18c1 0x1dae380893310da)) (q (w 0x1e0625680e517e9 0x77445e88630b92 0x1c9c645811c8f07 0x8ae11586a30ff6) (w 0x21823ccc02d0761 0x1ede44a88970eaa 0x1eda3eec04d023d 0x14c429c886d8216))) (q (q (w 0xd9c1c84bf58a46 0x11ac0b94c13863a 0x304c50c857d0b42 0x10c00180a517ea) (w 0xb9c08e8119009a 0x1c9c3bd85270a6a 0x1e3c3b587cb0e66 0x14c429c87830ff2)) (q (w 0x1fc43e882b90a46 0x1a8c3fd81b318ee 0x6c11582ad0562 0x1bf42d041738002) (w 0xae412687470afa 0x4740238043009a 0xa3c1488170849b 0xc43680a5049a))))))))) (q (q (q (q (q (q (q (q (w 0x47408c804d0086 0xaac1738c8718ee 0xe3c187330e4e 0xa052c4890825) (w 0x1dac34a822b02e6 0x1fe43e8878f0f96 0x14e435187fb0fe2 0x6c29885350a4e)) (q (w 0x2682000c0010a46 0x13a462e40038d2a 0x12b41aa8c370372 0x600080028037) (w 0x1f0a00dc5630035 0x5ce00580150022 0x31d2115c2711925 0x7a4442897701ca))) (q (q (w 0x9361b682950466 0x1f4437d877f1811 0x13412686a30fe2 0x1d0c6068727023a) (w 0xcac1ca83070632 0x1a8c3fd877b072e 0x21f43c085c48dfb 0x14e435d86fd12de)) (q (w 0x1fc43e885230a6a 0x1a8c3fd877b072e 0x85439c87868dfb 0x10c11c477f98ca) (w 0x2dc08c478383e2 0x1d343b186ff066e 0x1343bf40b78df6 0x8cc11c844f0d2e)))) (q (q (q (w 0x312c05b81ed04e6 0x30343f887d10e4e 0x1dec1cb8395060e 0x1a8c3fd87430f06) (w 0x2d43ee895c816f 0xee42678c7509d2 0xae42e284ad03d2 0x1682119c62d12de)) (q (w 0x168215cc5130e2a 0x150c21384450b06 0x1df43ce87a70572 0xcdc3b187670ed2) (w 0x25d461a89628573 0xae40a48118889f 0xa5411b804d008e 0xb9c124836d06d6))) (q (q (w 0x1fe43e587430e4e 0x1dec1cb8395060e 0x19020a4c6a30ff6 0x1dac2e283291946) (w 0x52405b83ad0852 0x148c17386fd0466 0x1e3c3f887d10e4e 0xc643a18c0d0ff2)) (q (w 0x1dec1cb8395060e 0x171a05bc6a30ff6 0x1f4461681ed04e6 0x1d0c1838c0d0fe2) (w 0x14cc29886a30ff6 0x171425d81188293 0x1c9c17381490c5a 0x1a8c3fd87f10fa2))))) (q (q (q (q (w 0x1bc405d82288293 0xf4026803f008e 0xcdc60786970ec6 0x30a40a4824906da) (w 0x1fc43e889f505ce 0xe541838319181a 0x1d0c3c1877b072e 0x14cc29886a30ff6)) (q (w 0x259205bc001016e 0x1a5444289770eaa 0x1fec393811d009a 0x52629185390d46) (w 0x462114c7250231 0x13439480b50f0a 0x1fec3938c328467 0xae612782958d46))) (q (q (w 0x7a435187f70471 0x21ac1aa80e518ea 0x8e2183c92b1236 0x1fe2214c11f16ae) (w 0x13465644bb8f1e 0x148c1198cac8b07 0x31720a4c0b70292 0x13442748823039a)) (q (w 0x1f6a119c347095a 0x8ca378c1030112 0x309c11c423381ca 0x1a5449646fd823e) (w 0x1cec3e885c88e2b 0x2dc15c87148e53 0x2de0a485330a62 0x9a20a4c1bb0281)))) (q (q (q (w 0xae616c82c3103a 0x246c02687810825 0x6cc0d38b5118c6 0x311437880a08e2b) (w 0x20944a984a905b2 0x35461742338466 0x277c26884cf0142 0x13a425482d9095a)) (q (w 0x21c4432881910e6 0xf402687b70466 0x12b407284d48467 0x31541a38b168de3) (w 0x1c54119823903d2 0x6c42cc87f90f1e 0x148c0c681a70336 0x435187fb0e86))) (q (q (w 0x4243ef4233816e 0x40c1aa8bf901c2 0x6345a8888f1256 0x31ca38ac19b0366) (w 0x208c44a86e305b2 0x1d9e4b188bb12be 0x6c441a82d904a9 0x1acc15c8c4684ab)) (q (w 0x1b5c51386310c96 0x31540c6824f0dc6 0x69c127876704aa 0x9560c6819b0362) (w 0x8cc2988c410e2a 0x166435187f90f1e 0x2de1138523016e 0x1a8a119c1e10f31)))))) (q (q (q (q (q (w 0x1fea15cc3971492 0x1c9c08c4599981e 0x1d9e08588968e2b 0x1da60f48c3118e9) (w 0x1bf639387430df9 0x25923b5c927187d 0x1344274877d8d2a 0x1fec3938c31095a)) (q (w 0x1a544bb477f8d46 0x160e2c1877f0f03 0x122c05d86f70f45 0x31ac01f8047097e) (w 0x1e1e58486fc8eff 0x3144e68c970efe 0x1fc44fa87fb0e4e 0x1c3a3ccc4670d46))) (q (q (w 0xd54495479d8886 0x1bf418c82b910d6 0x304439380c50efe 0x167c23387990f3a) (w 0x1fe44fa87cb0b46 0x1a8c60b87fb0fe2 0x1e8e0268c0e8f33 0x1a8c3cc87b78ff6)) (q (w 0x1e662c180b70002 0x8e425e85c30d79 0x119c062877f0fef 0x2d40608ca8903b) (w 0x1dfc11c811f03d2 0x167c3ce8467103a 0x27343e580c50b46 0x1fe4393874313ea)))) (q (q (q (w 0x1a8c60b87fb0fe2 0x1e642c180b70002 0x1a8c38787f08f33 0x160c3cc881d877a) (w 0xc643f94583816e 0xc1c0728bf90d46 0x1341138b511236 0x69c0d9819b10da)) (q (w 0x306c64e4307831a 0x1d0c11b820f0336 0x1a5402686a30ff6 0xc1c0d3819b10da) (w 0xc1e00080b70b06 0x12fa08dc0b50235 0x66c62741138226 0x42c44a47998366))) (q (q (w 0x1d0c08987f68fe7 0x1fc44e689f50ff6 0xb6441b41138d46 0x1e6408982548fef) (w 0x42c18307103a 0x9343a24113816e 0xe5464d83190656 0x1d0c606877b0572)) (q (w 0x1fc44e68c8d0ff6 0xc6438d424d8d46 0x21ac36081b901ca 0x22cc48c8821111e) (w 0x1204000824d1236 0x2734388848b0f42 0x168c2cf84670fe2 0x2dc35187f90f96))))) (q (q (q (q (w 0x95619682b8849b 0x1d2c19985170295 0xc8412a89150d82 0x303439782e7049a) (w 0x323400087fb0e86 0x1c44023848b0f42 0x167c23387f1139a 0x1a8c3fc87cb0b46)) (q (w 0xdac1ca414b816e 0x18f448a8335049b 0x52c2b98c7f0e8e 0x1dec023848b0f3e) (w 0x43fd8743181a 0x1c44646859f08ce 0x27343fc87cb0b46 0x2dc35187f10fa2))) (q (q (w 0x27343c387fa8297 0x52a12ac6a30fe2 0x2dc0008255009a 0x2e7422187568297) (w 0x9543b485c884ab 0xae418c86fd008e 0x1e0c3f887d10e4e 0x95623387fb0e86)) (q (w 0x1fe43e585a30b3e 0x42421b42b98d46 0x13a43b589df0206 0x24ac256855f0a9a) (w 0x246c4598919111e 0x95435142b98572 0x415c857f125a 0x1f2c2cf85a30226)))) (q (q (q (w 0x52c05b86a30ff2 0x1a8c3fd87271706 0x1b0418c8c328227 0x1fc44e687fb0e4e) (w 0x18b42e2414b8d46 0xa541a4844e84ab 0x1c9c0898b830296 0x44e05b86a30ff6)) (q (w 0x1e74233877f181d 0x1f2c06285a30b3e 0x1fc43fc872713ea 0x1a8c40e8c170ff6) (w 0x2de08980b70002 0x9a2089c1b31259 0x1a54089414b974a 0xd1c6034113816e))) (q (q (w 0x1d0c0cd8c551836 0x44c05b86a30ff6 0xfec23f40018002 0x163404784970cbe) (w 0x634a8000816f 0x1af2089c0150765 0x1f8431f4295888e 0x1fac32e42b98f2a)) (q (w 0x60008002860f 0x3146258c1f1535 0xab43bd87271826 0x119c50c43218562) (w 0x167c60e8c9b052a 0xc843e7880d0b46 0xc8629882b1055a 0x2a6a199c5fd0005))))))) (q (q (q (q (q (q (w 0x312c60f836b0656 0xe541cb8c13018a 0x167c3e7877b0e4e 0xccc00043358a62) (w 0xcce4de811c8003 0x1a544c3444f8b3e 0x15ce34b897c88ff 0x1d3218ec31d0789)) (q (w 0x28621e2c2ad0562 0x160e1ca832b06da 0x1c6e33082210bcd 0x28c2000c00108fd) (w 0x1ff23abc34701ca 0x260400a800b0022 0x1dfe1be83a28ed3 0x3403580930139))) (q (q (w 0x10d441981b90282 0x96412e82770862 0x8241ef84810912 0x2f54016841302d2) (w 0x4445fc8c7515ca 0x13437883b9044e 0x12b426884e912c2 0x148c29c888101ca)) (q (w 0x429889731306 0x1e1e54b84128f07 0x2d8408e479d8b42 0x1e443bd831c8f3f) (w 0x164c2bd84131432 0x19723d0c5270a6a 0x276440ec6d90d36 0x1fa41b4831d0ee2)))) (q (q (q (w 0x1e7424187951432 0x2df415889b90f42 0x1e0c18c83510516 0xee42748961009a) (w 0x12b407286f109a2 0x14d429389731102 0x236429185310a72 0x251c4d789ad11ae)) (q (w 0x1bc600089291306 0x1e0e08181b918cd 0x141c60947a19146 0x30544c148219936) (w 0xdde3b6837690db 0xc723b6c0011371 0x8da48acc9b0a0e 0xe5a493c39514f6))) (q (q (w 0x15fc60a45838b06 0x258254bc9831493 0x11a423684a9010a 0x1a6c32a865d0d02) (w 0x20cc3a786d90fd6 0xaac15a82ad0716 0x21619589ad11ae 0x2141ca836f10d9)) (q (w 0x27643c586bd0c72 0x1f143e4877b139a 0x167c56b87cf0f8e 0x1db43778915152e) (w 0x24a435c85910de2 0x1d5444040858002 0x148c298853912e6 0x11b652489b88717))))) (q (q (q (q (w 0xad434284a91065 0xdbc60a46f18556 0x1bc43f5c3950eab 0x26e437786bd0c72) (w 0x1f3c3e3877b139a 0x1ae42c8846d0b3e 0x25841c585ef1252 0x260c042899d0bfe)) (q (w 0x277c5c940858002 0x1dec1c846f1895a 0x1dec5fb86fc90db 0x2a6e34d89a68dfb) (w 0xda41b683290e99 0x260a194c395072e 0x8d2236c00108da 0xc246164b7d841e))) (q (q (w 0x1dd40ba8391028e 0x1c745b0836f0e62 0x235c085811d1146 0x31c439a4309935a) (w 0x1e743e783b90e4e 0xac41844b9d8b42 0x258402689b9055a 0xca2184c2e71252)) (q (w 0x1e543da854316f6 0x2d12194c04d0e8e 0xd544518c2506de 0xca429488810036) (w 0x251c4d688d70972 0x1344ce85ff136e 0x7b413985ca8037 0xe541cb8369066e)))) (q (q (q (w 0xd543b18c250eea 0x14941de88810e8e 0x20cc00d89730a66 0x168422284890906) (w 0xc2437e87cf0fb2 0x26dc4a389ad05ce 0x2584026899d0bfe 0x6e49489b905ba)) (q (w 0x2072139c04d089d 0x1d2c50c87e506d2 0x11b400d82728613 0x44b080851306) (w 0x52e1a0814a8037 0x9ce5b087750721 0x1bc2194cb63023d 0x11bc36c433789d2))) (q (q (w 0x1dec1b78c1f02ee 0x27643e787330e4e 0x1e8415882ad0f8a 0x251c4d688d70556) (w 0x28ac36a446f9102 0x1dec23787ea8a53 0x10c19b89730f9e 0x172e02388330952)) (q (w 0x20543bd873302ed 0xab40218c1f0db2 0x1b62378c36f0562 0x1bc438e86fd93b2) (w 0x235c15587a106de 0x11c4198947135a 0xe5438c86d88de3 0x11a423586f10e33)))))) (q (q (q (q (q (w 0x20cc25485cb0b42 0x14cc4408755008e 0xc22378c33712e6 0x27641ca82ad0562) (w 0x16843e787c50ef6 0x14bc3aa86f118fa 0x251c4d688d70a4a 0x11c19b8973080a)) (q (w 0x15942a889348de3 0x6e40bb88a28e97 0xab415880a3010e 0x1c5c41989ad0556) (w 0x1fac46b89470dee 0xd5417e85cb17aa 0x2d405d80c11102 0x1dec39387331842))) (q (q (w 0x12a4378859f0f9e 0x10c01f80471066 0x2a5c16e89b7007a 0x24a404282271372) (w 0x260c00d833712e6 0x1c9c06240878002 0xad441987cf08de 0x31460f81768177)) (q (w 0x20543bd87270e66 0x1e0c451836f0db2 0x2ec2d0846908d6 0xab415888330952) (w 0x26b446b82ab056a 0x1b5205dc881128e 0x19dc29441778d66 0x1e0c16882c504f6)))) (q (q (q (w 0x1c64419836f1146 0x16842408469090a 0xd5405d8c0f0f9e 0x236429185331102) (w 0xcdc4b989b7135e 0x27bc18440bb889e 0xad415682b118fa 0x1e7c3ba87ea88d7)) (q (w 0x235c292852f08d6 0x2ec2278947135a 0x2a5c19b8973010e 0x24a44c180851372) (w 0x6e00d84050002 0x216391878d0825 0x2202043c3fb0bd9 0x14c429c89730eae))) (q (q (w 0x6c23680bb889e 0x11ae0008961009a 0x11be4db8349174d 0x6c000898308d6) (w 0xb640e083a688d7 0x26dc1c589e88a53 0xb417f438b8dc6 0x19841f18a710056)) (q (w 0xe2c342868308ba 0x183c1fa841f0772 0x2a6c4b989af11b2 0x12a416c803d066e) (w 0x11ba19bc0471066 0x320205dc3370176 0x2ea19bc4e9095a 0x6c3b6898308da))))) (q (q (q (q (w 0x308200dc46b0002 0x108a05dc5330182 0x11ae307838b87ea 0x11b6248849b1269) (w 0x260c00d819b1829 0xc8419a40018002 0xc52190c57f0037 0x258c4b283210216)) (q (w 0x1aa45af86db12a6 0x257445c82270c1a 0x2e2a19ac04d125e 0x2a2c1d986b70622) (w 0x1394349810d020a 0x300c25684eb0db6 0xc844b2446f85ba 0x134497895d1172))) (q (q (w 0x2d461186d68b97 0x2e2c17c82090502 0x4622f6c2dd162e 0x2c443ba80c116c2) (w 0x17b418c83550722 0x1b6c4b2857f06de 0x89c18a85cb12c6 0x254c085804d1232)) (q (w 0x246419a85bb08de 0xcd6026895f1176 0x147435b83111749 0x1b6c30685bb0d26) (w 0x172e60184ad16be 0x1b6c26fc4df0d55 0x246418a801b12c6 0x15b4497895d1172)))) (q (q (q (w 0xb7419a85cb12a6 0x42c026822712be 0x134c22d83de8037 0x1c06a831589a2) (w 0x15a40dc809a866b 0x1bc621c808f092e 0x238bc6b30da1 0x16ec237401b8036)) (q (w 0xb745af85cb0c1a 0x1dd45b089da8ec7 0xc641aa839110e2 0xc844b186db0bda) (w 0x22544b2857f06de 0x24bc4ae88b91232 0x22ec4af876312a6 0xc123b6c10b044e))) (q (q (w 0x9841338387870e 0x18d4237478383c6 0x15fc4bb446f8ec6 0xb743c1846f112e) (w 0x2d45ff4763844e 0x31040f48593155a 0x1c8c39f878d046a 0xb74182820f023a)) (q (w 0x1dca3cfc3bd0bfe 0xbe418c83910e1e 0x1e862988bff016a 0x1f96452857f1375) (w 0x2d42e487d7023d 0x82458b47d783d2 0x22123f5cac106aa 0x1f943f588610afe)))))))) (q (q (q (q (q (q (q (w 0x1e7c1b287a11682 0x89c3b183bd1802 0x1dd41ba476385ba 0x4743ed8b611716) (w 0x25dc1b7810d020a 0x1e0c23787a1912e 0x2caa3c1c22705ba 0xac429285310612)) (q (w 0x8dc380859f055a 0x1e343e48255191e 0x2d843e889d90e7e 0x47438f871d0e46) (w 0x120c16e8305041e 0x17fc1de879d090e 0x2c5c5c582088f3b 0x276e33085ea903b))) (q (q (w 0x27a630686ad09c2 0x28ae18c8b7b0721 0xd94545cb41103a 0x26ea3cec2270f3a) (w 0x149429886c90612 0x120c243859f0d02 0x1c0434982b10902 0x95464782371882)) (q (w 0x1e343e4881d0b76 0xa643e889d90e7e 0x964132828b0546 0x1c7c38e872316c2) (w 0x1374107811d044a 0x89c1b28305021a 0x1aac1de85ff05ba 0x207212ac6a90c1a)))) (q (q (q (w 0x2d8412c877506ea 0xc14086811d044a 0xb74354860d044e 0x1e0c3ce82551516) (w 0x268212ac2270ec6 0x266436d899f0642 0xe52151c93d1192 0x1a6c4d043758652)) (q (w 0x1aa4306899709bb 0x2274237896b0546 0x95611382551196 0x952364cb570469) (w 0x31437b42558216 0x12f2062cc4b183e 0x14c43b1cc0f0f62 0x6c12a876c8f07))) (q (q (w 0x31e455642558002 0x1f7c39180e10e7e 0x434082820f023a 0x2b5a465c2dd060a) (w 0xc6449689d98afe 0x14c45ff80b505f2 0x2d043f54a8b85ba 0x21ac4478a8b1256)) (q (w 0x21ac465810b1802 0x246c56787eb9802 0x248445985ff08de 0x6c3b6822704aa) (w 0x18d434942558002 0xb7425685cb0c6e 0x11bc3d0891a88df 0x137a237c2270216))))) (q (q (q (q (w 0x172e237856d0f3a 0x172c44e82a309bd 0x1faa151c10b08de 0xa8c4908acf0bfe) (w 0xa8e3b6822708de 0xf7a237c0110465 0xa8c12a44df8016 0x29da00dc01b0002)) (q (w 0xe4212ac539065a 0x15c43ca42a395ba 0x27d426045cb8af6 0x1db653d838c8c6f) (w 0x1ca60ee8729191d 0x1e764da80151885 0x1f123d0c6c90239 0x148c58e47eb8dfa))) (q (q (w 0x12b427584d09197 0x1b6c1aa8a389517 0x2b3e5ab811c952f 0xb74182820f046e) (w 0xe440a3859e95bb 0x1cc43ba87c902ea 0x26a0a3c71d16c2 0x2ea0bfc18502fe)) (q (w 0x7344b28b110afe 0x257c45d87f31556 0x1ba460186a91792 0x167a588c227172a) (w 0x1f244b18b1d8a62 0x4741d18b610692 0x30825abcadd0556 0x2d44b18b7b8a62)))) (q (q (q (w 0x2d5c1cc8a310bda 0x15fc35485ef044e 0x22ec3f98aab12ca 0x1aa46018bc912be) (w 0x400d8b110dd2 0x2c5c3eb8a308bdb 0x24fc6008885068e 0x1342f789771342)) (q (w 0x257e34d896c8faf 0x1ba4354860d1806 0x93c2988ad69623 0x1e7c15583a30632) (w 0x300435485ef15ba 0x2dfa127c04d077a 0x9a23cfca31016a 0xd1c1a2887f10ca))) (q (q (w 0x93c1be83790f3e 0x93e02683bd1802 0x1e7e16782c304d1 0x265a127c6e9049d) (w 0x1f5c588824f0d36 0x1ba4354860d1806 0x7940f082f6849f 0x6c12785ec8faf)) (q (w 0xd1c442401b8002 0x47c4de85a0849f 0x1e1e3c3859a8bdb 0x21fe07280e7002d) (w 0x6c00086e90f31 0xd1c16c83aa937b 0x20c256ec8611036 0x1f5c1d587f505b2)))))) (q (q (q (q (q (w 0x20c41a38c549063 0x66c0d3818d15ba 0x6c4de87990362 0xfbc1fb81128037) (w 0x1e66162809e8227 0x1392283c507072d 0x21fa418c3ef0b1a 0x2d845a2487f81aa)) (q (w 0x1442548422937b 0x16ee31a85ba95bb 0x108e21180230835 0x134a588c3e30835) (w 0x13d44eb4b4581aa 0x6e000801b16af 0x16c1e6849d0839 0x2e9e28d86b6974b))) (q (q (w 0x27a5e4c07b02d5 0x2ab25fac2c5011a 0x95443a80e516ea 0x261c48e889906de) (w 0x2dd61c287ec84ab 0x2fde072835105f1 0x14e45bbcb770d81 0x1b225fcc1b3065a)) (q (w 0xc1408e86c9841e 0x301e556838503d2 0x1340d983bd0f05 0x2fdc0728c068f07) (w 0x21d43c1896704aa 0x2604113811117f2 0x13448e81b31186 0xb744bd89550bfe)))) (q (q (q (w 0x51c08e42558036 0x6cc44c857f06de 0x24744c38955009a 0x1cfc5be41478036) (w 0xe143918783860a 0x2cfc0f4814b023a 0x52e16e8227155a 0x35407381070ff9)) (q (w 0x291c43a81470296 0x261436d86ab0a1e 0x164408882dd04aa 0x6cc46189810002) (w 0x25542ff804d123a 0xe5a0a3c01b12f6 0x1dec3e9828b089a 0x15ec2b88097044a))) (q (q (w 0x107c182880d100e 0x8cc0bf86c115ae 0x4040f48bd50632 0x230455682f9020e) (w 0x14c448a82dd126e 0x52e4bd8a8312ce 0x201c2d1871118f9 0x12fc4fa8a070f8e)) (q (w 0x2d4610857b0ae2 0x14c419088990296 0x89c54189670952 0x6cc4bf89371182) (w 0x51c4c28987080a 0xf4000897b123a 0x189400d8047104e 0x21d20a5c001028e))))) (q (q (q (q (w 0xc641a885e10182 0xb74461898105f2 0x201c388858284ab 0x12fc3d88a070ef6) (w 0x2d4610857b0ae2 0x245444c8b7504aa 0x25f44b385310642 0x17bc11785f51506)) (q (w 0x25fc49b88c10296 0x51c4c382dd0366 0x2614000897b123a 0xc645bb414b8036) (w 0x2e6a117c2dd05f2 0x6cc298822f016a 0x9563128a82845f 0x26140a5822f12ce))) (q (q (w 0x400d8147123a 0x15fc1b787188297 0x43128146845f 0x51e000814b169a) (w 0x20a5c4ff0d4d 0x1a6c4c343218d52 0xc84306844d92fa 0x6c00081470dd2)) (q (w 0x6e02480a48003 0xf7a052c3e509c9 0x2734388414788ba 0x28400e809e8643) (w 0x160e2be85a0813f 0x2a922f0c2170609 0xc9c35f471193ea 0xc4e18986b6922b)))) (q (q (q (w 0x1aba4c0c4f90d55 0x2dde3128a478dd2 0x16825bec4ff141d 0x16d25fcc1b10912) (w 0x1b743554c07891e 0x11f401a80929813 0x11f637086ce8127 0x1b3a606c5091811)) (q (w 0x2b7c5cc4c0f8c86 0x1eae1de87aa95bf 0x176a5d1c5091745 0x19143424c118c72) (w 0x308e38582ee982f 0x2b5a612c6db0d55 0x29b2613c5390662 0x192c36b4a6d8afe))) (q (q (w 0x2b7e3718ade9853 0x1ab2616c0570251 0x14c1da4c2f8c1a 0xb42e882089863) (w 0x30d630c88009867 0x82261bc0310251 0x175261fc2fb167e 0x1aa2620c6470402)) (q (w 0x25c2f34c438c1a 0x16e42ea4c478bca 0x1eb45da85c89893 0x181c2dc85d29897) (w 0x26262ac639189b 0x2f6a62ec08d0532 0x3443df4bdb854e 0x2d761118b5c98c3))))))) (q (q (q (q (q (q (w 0x2ac25f1c2dd17c5 0xef45fd4c638db6 0x89601b822497f7 0xb3619d82cd15cd) (w 0x319630385b9188d 0x1aa2633c6070d51 0x12b42674c6b8c4a 0x31c630f8bf098db)) (q (w 0x2eba166c2cd1799 0xf3c2674baf89ea 0x139c5124bcd89f6 0x31d62aa86d698e7) (w 0x2fca63bc4a50d09 0x3845ec4bf383aa 0x31fe1de84c298f3 0xe5a630c0e118c1))) (q (q (w 0x1a4a115c32b0456 0x8a43af4c818b72 0x1342641c2eb0453 0x3002643c4cf0056) (w 0x2ff408c4c01834e 0x322606081a70a66 0x16b2645c1a70b45 0x14cc2614c938dce)) (q (w 0x1a744a74c958182 0x129427785ac992f 0x38c1e884d69933 0x1b8425585b2993f) (w 0x329e1f885e49947 0xbaa654c4bb081d 0x18042074cab8192 0x8121d7c3ad075e)))) (q (q (q (w 0xd3c36b4caf8502 0x32ce1a786d29963 0x18041d784bb0d45 0xf3c26943af809a) (w 0xfd42528422996b 0x32e62748420996f 0x1924588c4231621 0x32ee63b84a509de)) (q (w 0x16d255ac3ad1569 0x1c2c3ec4cbd892a 0x134a660c2ed197f 0x912661c4d108b6) (w 0x20343604cc585ae 0x33260d0859e998f 0x332e0f785f50b91 0x3302666c60d0d4d))) (q (q (w 0xe42724cc183de 0x334625684eb199f 0x175a669c4f11761 0x127c2db4cd587ba) (w 0x33660de85b099af 0x336e1d680c70981 0x3376321864907bd 0x30e266fc0490239)) (q (w 0x28b261cc4ad09d2 0x338625684ed01b2 0x167a671c4910849 0xc6451c4ce58336) (w 0x33a61fc842099cf 0xe42675c689199d 0xf3c26b4ced8332 0x12c42684cef81be))))) (q (q (q (q (w 0x1c5e321871699e3 0x2932679c4b11969 0x333c1d94a4d8b0a 0x33de34486ce99eb) (w 0x33e62298457099e 0x1ab267dc3f50bd5 0xc9c1744cfd8c2a 0x27be4f786d899ff)) (q (w 0x2a2a680c6db141d 0x1ec0514d0381b2 0xf3c20d4d058946 0x341e1f784910c36) (w 0xe42684c6630cf9 0x15e42cf4d0b835a 0x343e20084e49a1b 0x2892677c50119dd))) (q (q (w 0x31b2512c0df09da 0x1a342e94c6d879e 0x175c65785d29a23 0x90a689c68d195f) (w 0x33c6794d15843a 0x33ce3708a16819f 0x24da68bc5030d55 0x133a64bcc9701fe)) (q (w 0x37c17d4d198aaa 0x34763738b189a37 0x345a68fc6271001 0x18345a64d218dd2) (w 0x34962858b9e9a47 0x2ab2693c27f0409 0xebc4234d2983fa 0xc9c1c843af992e)))) (q (q (q (w 0x34b602d841c9a57 0x106c211845d07c5 0x2c00a87da9a5f 0x1f6a4b8c9710022) (w 0x1cf2698c0cd01b6 0xaec5094d338c32 0x34d629889d09427 0x9f469bc02d0409)) (q (w 0x1a1c2ea8d398ba6 0x1b6c3218a170d9e 0x34f61aa886a9a77 0x2a3269fc5b913f9) (w 0x1b8c36b4a8d8366 0xd5c0bb4d41869e 0x14c4387417784d2 0x4400a88109a87))) (q (q (w 0x293242cc8590016 0x8f2526c5490966 0x8f200ec025003a 0x29aa6a2c029003e) (w 0x67c2d04a6b8662 0x182c69f4d478912 0x1a1c1a786d09a7f 0x28262a98a089a93)) (q (w 0x23026a5c1dd19fd 0x353e27c8d4d8d3a 0x237c6a8c0ff1a99 0x355634e88de9aa7) (w 0xcb456b4d579182 0x29c3b74d598a72 0xd046adcb8b05f2 0x76c5f18305042e)))))) (q (q (q (q (w 0x25126aec2dd11a2 0x1a7c46649459a8a 0x91446086151a8b 0x35326afc031021a) (w 0x25146af876f020a 0x357e34e8000928b 0x358636e8ac71a99 0x23146af8d511079)) (q (w 0x25144548c631ac2 0x251614f829b11be 0x29c3b7810d1a99 0x2e2c16e8d4d85f2) (w 0x76c46889450682 0x354627e8c08928b 0x23124a2c94511bd 0x142c282883d1abe))) (q (q (w 0x357463188df1152 0x357e36d86ab128a 0x22a40268acf191d 0x17bc4a28d5d191f) (w 0x357c45c86db0d52 0x3fc34f88c09abb 0x35760d28d5c9abf 0x218c4668d5f107a)) (q (w 0x2a7452288b10442 0x234416e83050eca 0x35744584a45928a 0x2e2c560834910c6) (w 0x29c091876f107a 0x2f8c36d86ab148a 0x3843b74945928a 0x6944438863020e)))) (q (q (q (w 0x355a522c0a70332 0x29c070876f021a 0x9ce1398118953b 0x218c1968a45016a) (w 0xd944a288db153a 0x1c4438f4d5d97c6 0x1dbc07388bd0232 0x291454e88631aba)) (q (w 0x251446d80b5014e 0x1341de87288e23 0x185430388a91192 0x22f445c8d450bde) (w 0x2b1c58c85051182 0x1ca637386a90d56 0x6cc2f78627191d 0xc4455d4a45918a))) (q (q (w 0x8843b782690162 0x2f8c18282030b72 0x17e41b288c9119a 0x1de411a83910bfe) (w 0x47439187250e7e 0x23440ed81df009a 0x23140d98b3f03ba 0xb7417c83190e52)) (w 0xefc711155a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,15301812324),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(13,99135754568056224505602065),(14,792726454290980997),(55,25942836127355921462632720756362311845709443399697),(66,10367538587771379154952),(67,8781690634858913194150),(73,122607224733839),(75,1121523314164293729),(79,7674638256168252850309),(82,999917878962176071),(84,837758051981418645),(91,1040449725315408017),(93,3579091735396017741849),(98,983009019136208714960434626585),(101,14429437982),(103,8449581680389965160595),(137,579421832775745762476176982148),(141,153941627314184),(152,47525620721578902731620967879989755922),(163,1067478469435760772),(164,65893578449967793822720146),(165,1153058409375506633),(168,544759509646406076895413289100),(185,8634103167071704154212),(187,626468995135826796303411855517),(191,7674705809612907577480),(200,127008962560166),(239,75262310321163858660843545),(258,810742502202318980),(259,1026919682631073957),(260,1026915284316102788),(261,1026919682362613892),(262,1026919682631049348),(264,17614360195764927671581866039235985412),(266,1324114368627269638),(274,126455515512999),(276,169876694179860),(277,114859759342597481028755488),(278,12080308276),(279,38387453493345593602605087),(280,1445708812874547232),(281,108312969494662),(294,11806208967541325561887),(295,869298644079067164),(298,16711852233),(299,14794766160564486242338),(311,1711436584655921197),(313,2398355985746635202580),(317,633901773306272447823716139170),(330,1711436584052203597),(337,4612172442925433061408),(348,269902968788186869195566759980),(358,77379886400846562447302801),(387,1837529677708247086),(388,4259615213975922570278424086425014243451830306),(389,8781695141208057897161),(393,138555311210687),(394,68916741670855888258367620),(398,11806488233050628382752),(400,1878069770868981837),(404,1445673074249859080),(409,194065949990920),(410,68916741670855888258637971),(411,1040453574143418569),(416,9335106447525834768546),(424,8633927506343123763357),(427,9335106447525364908189),(429,9298023808193998979227),(430,1135012671898681500),(431,9298023808193663434908),(432,1135011022027219100),(433,68010194893611054251901087),(442,19647332181193240051089416),(443,14757962747159198941214),(445,8633945526239057166495),(448,977347096280104984),(451,7084387491703371907230),(453,70126220906306276918108296),(471,66525352976425),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(482,122105418783587037975224354),(483,2150183033198643116711202311913476),(494,954875284611965060),(495,1026932878649892996),(496,1026937276696404100),(497,1026937276964839556),(511,963883583378350214),(512,1035941177416278150),(513,1035945575865442438),(529,8560262142083443769477),(532,257506036793989633953746812936),(535,15053020595190753755202),(537,923326993851793540),(539,932334193106534532),(542,986377388634980484),(543,119860593524899),(550,15436791894),(551,3579091739244308406280),(565,8523368657784785150088),(566,1117012568382709880),(567,70730204155725630730969234),(574,1139548160517742812),(575,14362288214),(603,981902380739747986),(605,3088713),(622,15301664868),(623,70730573144651400432124101),(635,977365239832690760),(643,1715907196182986784),(660,9445602264933595340945),(697,126458199482454),(705,12986944721041146249247),(716,207260089524232),(727,1044961022799618212),(733,15436906723),(741,122408425186410819356295234),(751,141303955308640),(752,104465551450281),(753,137454121820307),(758,29319919473846178935898120),(795,229253879201812),(799,1639370194458083372),(800,1639378441399271468),(809,1135037413527748780),(811,2576140873485644109582156943425570),(814,1648378493358686254),(818,131407076245678),(859,138555311210682),(865,1607853793696514108),(868,10367822327739895283720),(888,5111721884058610201774384678535304),(889,30527332484806378459922440),(890,14499438098204019703812),(891,14647012050793696116740),(892,563000535318700052),(893,14352044302795457003554),(894,1860056472475123774),(895,14942159955973048942596),(896,12101519016052501323801),(897,9924825742699498405954),(898,14362771508),(899,1040437078246555688),(900,3514653),(901,3547445),(902,13422485576),(903,229254349103172),(904,9187293782157889396761),(905,3350797),(906,238046415101972),(907,1153060608197230779),(908,38387453479834795660148768),(909,127558852821167),(912,89464237222577360865640473),(914,3514649),(915,3547417),(916,136904297439257),(917,3350811),(918,689132665060360244),(919,3547421),(920,3383583),(921,3547423),(922,990910129817288852),(924,3350823),(926,136904768675993),(927,3481897),(929,3547433),(930,14499618255385133416482),(931,14352044320389790793794),(932,14610298719827390726178),(933,9335169515514481582200),(934,14905446625006743552034),(935,15089914065743839068194),(938,9150553404306864218175),(939,117110941851805),(940,229252201357332),(941,972895731307806868),(944,238047824478228),(945,3394583752916427022344),(946,139101174407316),(947,118211727753246),(948,981902380337037398),(949,981897982156210240),(950,10957658747848140128288),(951,80273342496803),(957,3547457),(958,13422764104),(959,1153027620096835759),(960,14228070484),(961,128455378898500270470496264),(962,18858582120),(963,257520848090887012944982867976),(965,3449161),(966,3481929),(967,3514697),(969,14794766178158820032578),(970,14942340130748496445506),(971,14610298737421724516418),(972,7674633752568625479820),(973,3252585),(974,119860593524862),(975,1053948428160475298),(976,31433584114150981922660360),(977,1950098773577564185),(978,3318097),(979,3318109),(980,414377897109954580),(981,4612140932572992053308),(983,3514709),(985,68725181423645),(987,1697897194444816409),(989,80273342496875),(991,756685010740740136),(992,2555846082063747991168796903096350),(993,1026900988382969956),(997,3514721),(998,900800198816596040),(1000,3416421),(1001,3449189),(1002,37782658488106155097006109),(1003,12617949347),(1005,954843394345042004),(1006,10330505466592283009044),(1007,864771401797632064),(1010,1134993975838253151),(1011,1134987379439861884),(1013,1589840494832894014),(1014,127006345150639),(1015,80273342496894),(1017,118210922348574),(1018,77379886400860856299815071),(1019,106114751381520),(1022,963850593599782998),(1023,1035908187637710950),(1024,136904768659609),(1025,136904768561305),(1026,562996686692261908),(1031,1044941227764777096),(1032,684627416702812184),(1038,1026924081281597608),(1040,4612100385331193577503),(1048,7969961829225025052831),(1060,1008886589873487968),(1068,981897982155882520),(1078,1950094376940568608),(1079,810728206269186100),(1087,959366236432547868),(1097,711649014467035166),(1109,77380587498749893256323272),(1114,5608413749481610649624),(1115,1387164214124421140),(1125,547200933014476740270535999496),(1130,1387164214594281513),(1139,1134992872366907445),(1151,8449581680390435315848),(1162,1711436585125814325),(1163,8449622214436684636296),(1171,257511175503540295367743766536),(1176,1878056573977665577),(1178,1117012568181407864),(1180,1878060425221546020),(1181,1697892797807820832),(1183,1026930674659663941),(1185,815249400431542405),(1186,139104932503587),(1188,1116972980930379896),(1190,1026930674659958889),(1192,9445746397716005191887),(1199,126458065313876),(1208,981901280825409620),(1216,140754200223897),(1246,1265547233580154912),(1247,29319919527889374464344072),(1248,6383316631413488566420),(1249,3468379737510031597576),(1250,3579060201952221798408),(1251,1540284404713701407),(1252,1387155418501259289),(1253,3383639),(1254,3416445),(1255,194072191664188),(1256,4612172460519766851616),(1257,1071984270166999209),(1258,11806208974137992675345),(1259,16711876809),(1260,38388006895682649101434911),(1261,1044962120431952038),(1262,7969952822025367224453),(1263,7969952822025367494789),(1264,1387141674135953433),(1265,1387144422915022873),(1266,1067452076055625780),(1267,1157562001888608320),(1268,1121523315238101158),(1269,9445746397716005191881),(1270,3579091736498750930976),(1271,38387453493361538668937248),(1272,3121461),(1273,1153058408301666473),(1274,3416405),(1275,2892117),(1276,1139538264443338948),(1277,8707894651363880632489),(1278,1044962122311188649),(1279,117660630114368),(1280,1445708813008764960),(1281,2629941),(1282,30528513130475239671799816),(1283,3449173),(1284,8302007727800893153481),(1285,1445688469291827220),(1286,160950945671151468505186172948),(1287,140754200232137),(1288,75867068865325044331724948),(1289,8633945523490613698722),(1290,7969952819276588228756),(1291,1153060608197492924),(1292,2150158270771006118241827568320546),(1293,1153040265285402696),(1294,103366241001619),(1295,117110606307475),(1296,2398355985748044578848),(1297,9445872513898734166197),(1298,990910129817165977),(1299,9445872513898734067869),(1300,2031703),(1301,6973162027924997742600),(1302,9335025395928627650708),(1303,77379886400860856299815057),(1304,12617949332),(1305,1053947328648847525),(1306,3416373),(1307,1153060607593390268),(1308,1153060606586618013),(1309,154485410668564),(1310,2793781),(1311,382843355278901268),(1312,2924885),(1313,1071984270166769833),(1314,75264229462595467844280345),(1315,136904768684225),(1316,9150553404306864480351),(1317,9445872507302470000848),(1318,1139534415481462938),(1319,77380587521269540660576461),(1320,1040442026653720711),(1321,8781695137908314874032),(1322,9445804950007913750725),(1323,1044941227764793480),(1324,905329639316308104),(1325,29318849481640505531203615),(1326,209460992057364),(1327,563000534983155732),(1328,563003283292266516),(1329,563003283292266521),(1330,169882935853116),(1331,4612100382582011887636),(1332,117661972291668),(1333,1711436584387518493),(1334,4686035998005518393373),(1335,1441249198342676540),(1336,8633945525140149616802),(1337,76169411045732989051043988),(1338,138552827437180),(1339,4612100385331395133472),(1340,2531625),(1341,2629929),(1342,8560320698775009566884),(1343,1017933926738911410),(1344,563003283292323869),(1345,136904768659657),(1346,10201260056),(1347,139104932921560),(1348,544758907139085310978716827701),(1349,1121517267924459668),(1350,711652310518341665),(1351,14362542104),(1352,8449599696438547349637),(1353,11806488200064138477599),(1354,11806488217657465503775),(1355,1139547608681193629),(1356,5608458756888971116553),(1357,136354877923448),(1359,3449129),(1360,117658684211352),(1361,117657945759768),(1362,1531292598487195668),(1363,229256563753020),(1364,4612122918174146920480),(1365,9445786914167115235488),(1366,12148048020),(1367,12581147876616525348872),(1368,17181909221),(1369,1139531116677685405),(1370,13134550210372281212969),(1371,10330415389651463372805),(1372,1153027619291521184),(1373,137454121795771),(1374,124259512541371),(1375,139100368904339),(1376,139100368904325),(1377,1531277205324603421),(1378,169335864074260),(1379,140754200305879),(1380,4612100396326914105397),(1381,103366240837765),(1382,9445786914165840150685),(1383,163279624413192),(1384,1044961022799618244),(1385,1153060604975915181),(1386,2398355985748044546068),(1387,4612122919274463854624),(1388,633901471222454571343560704204),(1389,1153058409375523029),(1390,8560262138234951311495),(1391,1139539361538523296),(1392,17613853160286055090968586459025743899),(1393,62870636653085369849487502),(1394,180871810457608),(1395,77379886400854259230040221),(1396,1531279404817883209),(1397,810733700538114069),(1398,3121493),(1399,574473397570256365454703108116),(1400,4612100396326712680473),(1401,58033088484009311853781017),(1402,169880721203220),(1403,563009333223923732),(1404,1535745066797269000),(1405,4612122914324849532953),(1406,414377898519330836),(1407,1153027620096680081),(1408,1153027620096827559),(1409,138552894587004),(1410,208923115102300),(1411,117659824807988),(1412,208919893876828),(1413,1261030437799796753),(1414,89464237222577360865640456),(1415,8412616116498780954676),(1416,574473094970082798742581878982),(1417,14362869824),(1418,1531305793096949828),(1419,12617949348),(1420,140754200305877),(1421,1387155418031357977),(1422,12987070831177568526368),(1423,1261061226339966984),(1424,141303955308608),(1425,475423382946137693177195593753),(1426,99135754459968184181399577),(1427,16711999713),(1428,257520848017045989606124191776),(1429,141303955308668),(1430,77380587498728999045275796),(1431,1261083214357930004),(1432,1139538264443338916),(1433,229254349103124),(1434,2531609),(1435,2924873),(1436,2924841),(1437,103366241173637),(1438,7379454324941129851014),(1439,99517749108884),(1440,105565935476894),(1441,257515709381282286892631621640),(1442,7969952822025031950483),(1443,29319845686869884097691656),(1444,9335097462319832473764),(1445,186930197864468),(1446,16980582632),(1447,1044962122512515238),(1448,864776896871931929),(1449,2793753),(1450,137454121533587),(1451,16711868617),(1452,16912449623),(1453,16913186940),(1454,1121523316177813639),(1455,136904768676053),(1456,3449113),(1457,2629913),(1458,176473763946516),(1459,154487558414356),(1460,1387155418031349785),(1461,1126004373065261210),(1462,117658348617861),(1463,11275001896),(1464,14227791956),(1465,972894631594008597),(1466,127005539819679),(1467,136903694819521),(1468,8560320698775009263749),(1469,4612122919273993863188),(1470,140754200207561),(1471,3136252754899148898312),(1472,1153060609606852796),(1473,1261048030589878297),(1474,544750442628953971534915158044),(1475,9298023809294114586780),(1476,8302007728900404797638),(1477,12617949317),(1478,16711950551),(1479,1013430327178879174),(1480,1531279404348022804),(1481,136353871331448),(1482,900799093062967305),(1483,8633945525139679756445),(1484,9445786914167584997536),(1485,3394583733124747919368),(1486,299484210213223333887750577621363996172296),(1487,136904567357641),(1488,136904567431369),(1489,16711950489),(1490,7969916788280344584325),(1491,138555311235258),(1492,13171443683126738976776),(1493,8560302678878136598664),(1494,16711950537),(1495,136904701567177),(1496,136904768757976),(1497,11363757328497979400212),(1498,3481957),(1499,77379886400854259230048413),(1500,77380587570812985120686244),(1501,77380587521266241387438240),(1502,1535796199658586172),(1503,102767107283359978630840340),(1504,77379554463065167451390111),(1505,9445746394417134690464),(1506,77379554463061318959366301),(1507,77379554476576516559077533),(1508,66498484090639526938181777),(1509,136904701681880),(1510,8449622216635707965641),(1511,7969952822025031950489),(1512,968391031027835033),(1513,99135754491495030840434705),(1514,125355601207437),(1515,62871559003799854343397511),(1516,1031423832416747653),(1517,16040476847),(1518,8301827554674377588872),(1519,136904298922177),(1520,8523409190730717511816),(1521,12752167047),(1522,9335065929974743187604),(1523,9335106449725394895010),(1524,1531292598487392285),(1525,1071984270167023814),(1526,1697892797807722528),(1527,9298194926832661831741),(1528,136904768676041),(1529,77380587561803585030471825),(1530,7674633752569565028492),(1531,70730019575680607756501149),(1532,12986944728737324933137),(1533,102762421323924269040902169),(1534,1265562078530797588),(1535,27808430103891370167140360),(1536,3579051193653321211912),(1537,140754200223957),(1538,77380587534779238151790760),(1539,77379554490087314904653984),(1540,139104932864216),(1541,12986944727639021322271),(1542,139104932864153),(1543,1153060609606852828),(1544,1044961020786016365),(1545,11806479192865621934111),(1546,136353871233054),(1547,9445777926760882086064),(1548,12987079838376621940768),(1549,106115690905630),(1550,12986944727088862855199),(1551,1261054627055607827),(1552,3579091739247865233428),(1553,1950091627557322772),(1554,16980582616),(1555,4612122919271846379549),(1556,1153060607593250989),(1557,1153060607593251003),(1558,7969714099905478402181),(1559,16711999704),(1560,63778253305456582278062212),(1561,1049447026616762533),(1562,136904567333017),(1563,972865490711117959),(1564,1139528917520589001),(1565,8117540287063797440645),(1566,9150589481488032718968),(1567,8412530547011919970436),(1568,1044961022799421613),(1569,17181909223),(1570,62871559003799854209179781),(1571,9187550532977523703905),(1572,1062977070912282788),(1573,1535784654316535844),(1574,1121526065091354820),(1575,118210385412126),(1576,118207298961534),(1577,139101174407332),(1578,1121523316177797229),(1579,12987070831176964505632),(1580,56825417196149820615680140),(1581,138553901154425),(1582,52896666541324006669254792),(1583,990910129817329812),(1584,6678478045741919027240),(1585,16980582629),(1586,1121527164602982497),(1587,140754200355045),(1588,1117010915759259768),(1589,17181909193),(1590,8449599696438682099913),(1591,12433582936723997425730),(1592,136904567349449),(1593,1013430876867567764),(1594,9445872506202488479932),(1595,9445795942809799827632),(1596,1031423832416821381),(1597,262462633281657466569179283472),(1598,262470492148165809933201719312),(1599,12544240884268099248148),(1600,1126026915805282482),(1601,270245116848054292),(1602,16912449657),(1603,990910679573217413),(1604,436895897662758937),(1605,12986944727638283100185),(1606,208915598762076),(1608,1878056576125411401),(1609,9187491980684071469264),(1610,12544222866020157857817),(1611,1253443),(1612,9445746397716005183689),(1613,1711436584052072507),(1614,12752167078),(1615,8117540287063193264261),(1616,1153060607593250995),(1617,9335065933273747423377),(1618,141295700901952),(1619,8781695141208057831625),(1620,13909313446075121041416),(1621,1387155418501259293),(1622,544992731664162824),(1623,70126147164355531113824388),(1624,9445872506202152771741),(1625,9445872513898734166173),(1626,8449581680390569533588),(1627,70126220946839223790018693),(1628,70125630596977422077821064),(1629,42540427889220127107676789650604212400),(1630,77379554490087314904318097),(1631,2924853),(1632,1607840595865575444),(1633,972894631594926228),(1634,1044928033423761544),(1635,237502900961340),(1636,12986944728738600329247),(1637,13134545706772720951337),(1638,140754200355032),(1639,999917878962176135),(1640,1121518367436087431),(1641,136904768757975),(1642,574473397570472581674774593668),(1643,9445746396616225038496),(1644,77379554490089514531545245),(1645,1531270607046877209),(1646,1139541011276013700),(1647,1261048029985841169),(1648,1139528917520195737),(1649,8560262141533687939208),(1650,12986944728738600050713),(1651,1153060606586363965),(1652,70126220906298579530875015),(1653,1130525566757953671),(1654,11806208975238779363353),(1655,8449599694788474871961),(1656,990910679572709523),(1657,1139536614907412668),(1658,549710667370013849059780083844),(1659,1153060608667254995),(1660,77380587498748243787522253),(1661,8781695141207319584934),(1662,136904701575337),(1663,1387177409069359140),(1664,139104932790473),(1665,9187469458837173674137),(1666,7563957791726800871560),(1667,8449581681490282537161),(1668,9445795942808591663279),(1669,11806353092076257116189),(1670,12986944727638752886815),(1671,569519521424225367597751271558),(1672,1062977070777917636),(1673,70126147096801536703266948),(1674,1044962118485704840),(1675,140754200207513),(1676,9335065929974743187652),(1677,959366238378950809),(1678,16711950549),(1679,136903493230745),(1680,136903493427353),(1681,16980582631),(1682,136904567234713),(1683,810740302977540228),(1684,125906229469332),(1685,11806479192865823432736),(1686,65289669010057028514750597),(1687,586853704731496090487578239174),(1688,7822234722908043788372),(1689,136904567349401),(1690,4612172460519766794272),(1691,887308094182588581),(1692,584377824689863841435209760933),(1693,76473745614135025053630632),(1694,9334917296341484306460),(1695,127008962560169),(1696,1139540462862344349),(1697,1878069770600489028),(1699,12986944728737324982289),(1700,9445872506202622533789),(1701,1387177409069359139),(1702,6936791021112739749923),(1703,1121515614495563811),(1704,139104932864213),(1705,1253411),(1706,712739),(1707,1753123),(1708,4612122919272651685917),(1709,846776247694442531)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756114,get4 s2756114 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756114 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9145b0803d0239 0xc341c88a330eea 0xb74468830506ca 0x16ec5aa4a9d8632) (w 0x85c10e876f1422 0x34a40fd8a9d006e 0x6cc0ed81df1152 0xbe43948a45118a)) (q (w 0x77e16e8711155a 0x189435684f51aad 0x27120efc1df1172 0x30822ddc04d07d6) (w 0x30446f87118afe 0x42c2758887117a 0x2f7a394c539034e 0x1ca4355488789e2))) (q (q (w 0x230444388c50dd2 0x218c11088cd0d3e 0x23440ed834714e2 0x77c458894511b6) (w 0xde16e80371ab6 0x237c5388b8b1a99 0x76c01b830506fa 0x77c45882dd11a2)) (q (w 0x233434d88de806f 0x11c15a837483b7 0x2840ab809c83bf 0xdd62bf859e82af) (w 0xdc41e8d4f0d59 0xde0ed860d11be 0x235a0edc0e71285 0xde46f80370d2a)))) (q (q (q (w 0x1ca60ee83bd0b91 0x233646b869511bd 0x23460fd801f0485 0x47a46bc3f50321) (w 0x1a4417d48df808e 0x12b42748cb49287 0x28462dc830a928b 0x1ab2522c45d07b9)) (q (w 0x14c425f4a9d8c4e 0x323e24485a296ab 0xffa4edc21913b5 0x22b2694c5e708f2) (w 0x34326a2c0371a96 0x18344004d0d8336 0x22e439488c89a9b 0x29065208ae89a9f))) (q (q (w 0x22b45b48d531079 0x15743694d53806e 0x11ce23985b69aaf 0x1ca26adc4450a85) (w 0x29bc2db47298bfe 0x1c2c6a24a6f98ee 0xc9c29886c1101a 0xdc45686db11b6)) (q (w 0x23043138cd3118a 0x351631386a91aaa 0x22e406381b30fb9 0x13e427a88c5107a) (w 0x22b46aa88c109e2 0x18946a74d5d806e 0x357435385ef0c32 0x1d743af8bb50e4a))))) (q (q (q (q (w 0x20f26a2cd451152 0x35145b4883d9302 0xdc4568d551182 0xc9c2988cc69a8b) (w 0x354c46d88c50e16 0x22b46a286db0dce 0x4343b74d45806e 0x148c5458c8701a6)) (q (w 0x2a0440688630d82 0x23141938d4b0e16 0x77436d86e711b6 0x351445e84eb095a) (w 0xdc4568d551182 0x23046a288bd1806 0x189c35441dd9aaa 0x22c4431c6e90edf))) (q (q (w 0x1ba435448c583ba 0x2a060ee88b111b7 0x20f401b8b691159 0x22e439487d90e16) (w 0x2a0430c86251192 0x22c43748d551182 0xde46288a903ba 0x1ba401b8c031179)) (q (w 0x355446081dd1162 0x7762988a5e806f 0x19f434284750cc9 0x1ca62558bc088eb) (w 0xf7201bc0371199 0x127c342483d805a 0x139c5f248a98c92 0xd3c51c48ad895a)))) (q (q (q (w 0x211e64b88469163 0x211a049c1870125 0x37c698418799b6 0x22f62748c6c9173) (w 0x22c2067c501019d 0x13ec48b48b18dc6 0x1c06380884689f7 0x341a460c45519f1)) (q (w 0x18444ed48c589d2 0x22ae2a688aa9193 0x1a9a190c53b0641 0x68411748cd8dba) (w 0x245e3728bf2845f 0x1bc20efc1af03bd 0x69c05d46f18862 0x276e3708cba8177))) (q (q (w 0x3b6076800701e1 0x34ea078c4b10669 0x14ec14a43358c32 0x23dc0318832852b) (w 0x23dc02a89489503 0x2f060fa8c5296d3 0x2fce292852f085d 0x212a237c01508dd)) (q (w 0x8d254ccb951532 0x1a1201fc213007e 0x289a109c64b05a2 0x2d32513c6b10aa2) (w 0x1a1c2ea4c6d8c4e 0x1e943f04c979702 0x248c34d892c8fc3 0x1b5a66dc60d1977)))))) (q (q (q (q (q (w 0x336c354445d88ba 0x116c41e4cdb8db6 0xbb465f85c899f3 0xb42e883de9a0f) (w 0x34ee34f89a69a63 0x266c0b94d458d32 0x192c1a986d682e7 0x3f407a87ee86a7)) (q (w 0x266e2fe88fa81fb 0x21ea616c0db1859 0x1a7c4d44d4b8d3e 0x1a544da4d4f930a) (w 0x15e44c349af935e 0x15dc4534d538afe 0x229a6a9cd531132 0x1a544ca4d558d2a))) (q (q (w 0x357e34c89789abb 0x6ae40d81ab10c1 0x6ac0ca819f1031 0x6ae23985b0833f) (w 0x11ce24f855b0b65 0x2e3a6b0c4e71a31 0xf446964d6387ea 0x128424a800a9a5b)) (q (w 0x359e34684d49acb 0x167a6b4c1990239 0x2b82222c5a1088a 0xdc0374ae1806e) (w 0x195e01b865680df 0x1bd2108c0370421 0xdc37b46f5806e 0x1bfe01b86fe8def)))) (q (q (q (w 0x1d3a3a6c0370e99 0xdc3a4474f806e 0x1bee01b86fa8e93 0x95a3a2c0370e89) (w 0xdc1844257806e 0x286601b8a188613 0x31ea1e2c0370789 0xdc0624c7b806e)) (q (w 0x3162408684806f 0x33b26b5c4831431 0x18843564ced86de 0x216c27689829adb) (w 0x13ac281884e9adf 0x13e44264d6f9ade 0x1e4c3dc4d7192ce 0x5160a281748f27))) (q (q (w 0x5146ad80bd0261 0x10bc3a3872b0f6a 0x167c2d0844508d2 0x1f2c3b887310c5e) (w 0x182450840bd8ef2 0x51630d8a7c8263 0xace63e82b31431 0x1cae3508d6f1ae1)) (q (w 0x185435684e10bd5 0x25ac0f788eb043a 0x1cc6545896d18ca 0x7bc47686151699) (w 0x26144be8c6512f6 0x1f2c2cf85230e62 0x288405a83910ef2 0xdbc36c86550342))))) (q (q (q (q (w 0x1cc634d869d0afe 0x254a3a3c36f14b5 0xf941fa803d081e 0x18543c585eb0486) (w 0x1dd42e185bf043a 0x7bc1c882a311d6 0x31944b5874703d2 0x1b6432a8a8b12da)) (q (w 0x148c05a869b06de 0x6842bf873115ae 0xf420789548ee3 0x17ac1218a8307ca) (w 0x16fc10e86150f16 0xa8c47687750b86 0x28840f481ef0722 0x25f44b38c6512f6))) (q (q (w 0x19540d087310ee2 0x1a742bf836f0db2 0x8c66e440f8d36 0x1a0c120867f0dde) (w 0x2fe441982d70c22 0x13446b784e912c2 0x12b42c8821d0e6a 0x35ba2dfc4811306)) (q (w 0x4c426889611706 0x16fc47b81ef133a 0x1f2c2cf85a10a46 0xe443ba877916c2) (w 0x25cc256874703d2 0x2d42078983134e 0x1b6432a81a10712 0x1a6c34e857f06de)))) (q (q (q (w 0xdbc0d08ad50d2a 0x103e0638ad48263 0x2f412582510611 0x1684222853108d2) (w 0x1de43e58c1d0b3e 0x1b64317839115aa 0x15fc098840f108e 0x179a05ec36f0342)) (q (w 0x4c62dc821d0c16 0xdbc05e886d1029 0x5040b440bd8342 0x92e0038029004a) (w 0x3022128c62b17e1 0x15dc610430989e2 0x2c00888488b7f 0xe9a2e1c98f002a))) (q (q (w 0x116c22e46ef839a 0x1b5c358856688bb 0x8411f47318da2 0x1a2c3674747848a) (w 0x1e2e34b89aa8ee3 0x2fc43947b58d2a 0x2ea42e247b9818e 0x964131835890db)) (q (w 0x87c1fe85e886b3 0x1976149865c843f 0x202508c0db17b1 0xc946554081850e) (w 0x296e2988cc8850f 0x1fea5a6c0e709a9 0x7bc11c47618ec2 0x179c01d85e49753))))))) (q (q (q (q (q (q (w 0x26d201dc6350c66 0x32ae4d28bf98d36 0x343e66884ad1a1d 0xc126adc1ef05e1) (w 0x184c3574225844a 0x16da6b8cbf9134a 0x18344d24d7383aa 0x13c43574d7597f2)) (q (w 0xffc4c786eb1aef 0x35d42f2803b188e 0x269431a843b0c66 0x14146b8403b97f2) (w 0x184c623898f0dd6 0x269431a86330076 0x1d3c183403b97f2 0xee01d89ae860f))) (q (q (w 0x10ee2ea8d370ba5 0x263c37384ab0cf5 0x18d43188633188e 0x99412f82db135e) (w 0x2fb4351403b8076 0xec30689ae84bf 0x18d431989d28077 0x274e2568d6084cb)) (q (w 0x2fb62aa84ad190d 0xee01d861104c9 0x99618d83230e9d 0xe3a4d2c69b1349) (w 0x1b9c4c7438f9406 0x6cc0268926931f 0x2fe60d98394924f 0x19f201dc03b1955)))) (q (q (q (w 0xee01d86310c66 0x18d43198c471349 0xee01d898f136a 0x1d62318c1e905e1) (w 0x2cdc2064633818e 0x35d401d46358b8a 0x263e53d82388077 0xef45ff49a5872e)) (q (w 0xee01d89ae936b 0x8e24d7c6ff0789 0x12320f6c1ed0562 0x112c2d1448d98de) (w 0x1d4a53dc4870826 0xadc02280410dea 0xd8e2778362966f 0xffa637c04d0825))) (q (q (w 0x6cc6954cab8072 0x358629785a29a57 0x35c61b683690e99 0x32c26bac37f0751) (w 0x2a426bcc6e50aba 0x24ec3514a9181c6 0x35ee2428a189277 0x32426bec61d0419)) (q (w 0x15745964d7f8a62 0x18f435f4b2d8dc2 0x34f61a48d3c9b03 0x8d411c828d0429) (w 0x152c2ad876a842b 0x314c01480ea8ed7 0x1b946024d838eca 0x74444d4d858692))))) (q (q (q (q (w 0xc941784d878376 0xcac6c04d8983de 0x183c252841a9b03 0x3636307841a9b17) (w 0x363e321861b0d09 0x8526c8c2230bd1 0xc8c17847378e6e 0x157443c41eb83d6)) (q (w 0xc7c1744d939312 0xd9c1b58748863f 0x22942ae88609b2b 0xc643188bb89b2f) (w 0x349a318c643142e 0x78c1824d27804a 0x1a1c2e94d9983ca 0x367630285d29b37))) (q (q (w 0x36726cfc6510409 0xec1344d9d8b72 0xdee01d837a84d3 0xd5a573c03b15cd) (w 0xec1a843578076 0x29c601d8a7086a3 0x2b625cbc03b172d 0xec5db4ad98076)) (q (w 0x1fd601d87f4976f 0x28ca555c03b1555 0xec5cc4a338076 0x2f9e01d8be69733) (w 0x2a1a0c03b0681 0xec517400b8076 0x9ee01d827a945f 0x52008c03b0021)))) (q (q (q (w 0xec26f40158076 0x2fde01d8bf689bf 0x2b7a3cfc03b0f3d 0xec5664adf8076) (w 0x44e01d8112959b 0x245a166c03b0599 0xec50949178076 0x5de01d81769427)) (q (w 0x11ba6b2c03b1ac9 0x1bb4555403b8076 0x368615583a088df 0x328a437c00b10dd) (w 0x443ff4da38386 0x21826d2c00b002a 0x361e6c38877038a 0x21ba6d3c03d1735))) (q (q (w 0x284a437c0150022 0xde45094da9867a 0x2ae26d5c3ab074a 0x36ac19e8be71426) (w 0x20ec063888c9573 0xc6c191874c9b5b 0x214406389069b5f 0x36ce0d788189b63)) (q (w 0x36d60f281e105f5 0x2bac41c80c91085 0x36e606388529b6f 0x6fe0db81bf1031) (w 0x6fc43081c71035 0xafc1658268837f 0x1e409a82689b77 0x5961ab816b02ca)))))) (q (q (q (q (q (w 0x223e0de81d1111d 0x9a26dec1fd162d 0x26aa1c1c3850706 0xd3c6d54dbf9a7e) (w 0x36a46ba4dc183a2 0x5400880169aeb 0x9f436b4da98016 0x34407088109b87)) (q (w 0x2f9c1d14dc59072 0x37261bc82689b8f 0x27f26e5c5331109 0x23726e6c68f0c22) (w 0x36aa6e7c1e118a6 0x1b946e04d759aea 0x1b940e28d749b83 0x37261be8dc89aeb))) (q (q (w 0x35f611e8d7d0489 0x374608081071091 0x374e42e8d751089 0x16ce37084930b65) (w 0x374a6eac6ed1599 0x2f9c1d24dd3907e 0x18743218d9a9baf 0x370441c4d9b981e)) (q (w 0x8fa6e0c85d107e 0x19926ecc747041a 0x1e7c1d34ddb8922 0x37560e88dd49bbb) (w 0x36ac5db82bb172d 0x14fc1988bbc9b57 0x2ab44574bbd97d2 0x4044a44ddf83c2)))) (q (q (q (w 0x34a42f44de1820e 0x216a6f1c6151a53 0x1ffa6f2c8810182 0x30442f4de78d3e) (w 0x40400b4de9910a 0x37b619688049bd7 0x16fa6f7c69d0fdd 0x41c3f745bf8a62)) (q (w 0x37ce373876e9be3 0x3aa6fac69f1355 0x37de053800501f6 0x37e617c834114e5) (w 0x1aa26abc6dd1aad 0x7e45a44dfb8c2a 0x37fe33085e69bfb 0x16da647c1b5191d))) (q (q (w 0x1a02700c6e10956 0x1b846074e038cc6 0x190c30e85d49c0b 0xe860e683a09c0f) (w 0x382628486271761 0x2ba2705c2d7106d 0xac52249f793ee 0x9a2522c5d70baa)) (q (w 0xbe417f82df03ea 0x1ea2707c3511c1b 0xd3c47e4e118a62 0x26f408e4e1390d2) (w 0x216042811c937b 0x3362651c1cf1945 0x14245ef4cd98aba 0x36ae0e88daa9c2b))))) (q (q (q (q (w 0x385e32283cb0bb5 0x108421284710805 0x24541dc8c109c33 0x378e10e8de29823) (w 0x332270dc69d1329 0xe41d94cc98af2 0x28f651e82869c3b 0x19c43a34ac39586)) (q (w 0x31561dc8c549c3f 0x2fa2710c6330e3d 0x1a12711c75f0f5e 0xca41c84e258936) (w 0x389e2ad88588653 0x256a714c69f113d 0x34bc63b4e2b8d3e 0x34be09b816298ef))) (q (q (w 0x312716c53f1071 0x78c11f40c58c72 0x124c3324e2f83c2 0x1ec438589c89c63) (w 0x912719cbe90662 0x38d610e89fd082e 0x24a26c3cd870749 0xaf41344e378dc6)) (q (w 0x156449a42bd8592 0x192c13442c98a92 0x38ee6ff82689c73 0x192c71ecdc90745) (w 0x7847034e3f85aa 0x283e2858a0e9c0f 0x28fa720c29b04f5 0x2bf2721c1ef077a)))) (q (q (q (w 0x148c19a4afd83de 0x12245e94e45897e 0x183430c89969c8f 0x1aa43068df49c93) (w 0x16f44f24e4b8d3a 0x392e36d8e4a93cb 0x237a585c1b11615 0x22ec48b4e4d8362)) (q (w 0x31aa5cac04d172a 0x36646eb4e4f8dbe 0xc1458082249baf 0x394e35886d29ca3) (w 0x1a0a2e0c5c10981 0x392c5144e558cbe 0x174c6cf85d69c97 0xf4c10185d69b3f))) (q (q (w 0xec24886849caf 0x174c358879f0796 0x2e0438b86870baa 0x266c4d0403b8c86) (w 0x53c038806e9337 0x1c63598b6a80df 0xc1272cca35116d 0xa41054e5b9b92)) (q (w 0xee30d803a9cbb 0x363a5e0cbc11b91 0xdec6ee4d8f894a 0x397e01880689bbb) (w 0x5400580110f99 0x398e1bf8d989cc3 0xbc26ecc2171bb1 0x19845f34b35966a)))))))) (q (q (q (q (q (q (q (w 0x1c5c3cf4e658cfa 0x8046e483a30e2f 0x39562488e549ccf 0x1b4a4c7c2b5131d) (w 0x10fc1344e698aa2 0x1acc62386610cbe 0x192432586870d62 0x39b632f879c9cd7)) (q (w 0x171a653c65f194d 0xad450645c78bea 0x39be0d28876941b 0x39c621d82770ba9) (w 0x39ce35885510da9 0x18d273ace6d188d 0x18d6240863907ca 0x1acc73bc71b04d1))) (q (q (w 0x69457c4e798d0e 0x117441e4e7b897e 0x2e0434385d30baa 0x2e0630c86430db6) (w 0x10a2624c6051891 0x1b3a214c047035e 0x17b273ec64f0aca 0x16da73fc1b3009a)) (q (w 0x2d220e5c5090396 0x12da5a4c6511b86 0x2aec18b80b30a3e 0x118404040b385c6) (w 0x12de2778d628103 0x2fb2508c2dd1421 0x186c70b4abb89ce 0x22a637088a897db)))) (q (q (q (w 0x363a6b1c1e71c0d 0x183c6534d8f8dc2 0x343e2758d0e994f 0x38326e1cdb51c1d) (w 0x183473547d78fae 0xeb61d683c69c0f 0x38fa1e3c6171c69 0x363c4ed4e0d8dc6)) (q (w 0x36d66da8df893b7 0x30226fcc03916b9 0x15746024c098a0a 0x1acc71c4e0f86aa) (w 0xd5c70bc6d30dae 0x6bc024811e9c6b 0x38fe2ae8e349c73 0x4c469f84791955))) (q (q (w 0x2d2e5a585d29a7f 0x39ae0d681b31071 0x26f2740c69d11c1 0x107a4dec047035e) (w 0x1b6c6664e83807a 0x1ac4653879c9d0b 0x16e469c8c48994f 0x26842f889aa9a73)) (q (w 0xd0461582688be3 0x5400583b69857 0x1a1c3694e878022 0x3a2e72c871e9d13) (w 0x2422746c04d0de5 0xbb2747c8e30bfe 0x34e467942298452 0x28b2748c6050c86))))) (q (q (q (q (w 0x32c2749c0d30962 0x19843414cb18ac6 0x3a5e01484d69d2b 0x47a74cc3db16f2) (w 0x13430087858f0a 0x38d416183a69d37 0xc6c1e24e9d869e 0x6046b2809a9d3f)) (q (w 0x15644b84ea1826e 0x182453e4ea38a92 0x39041d54ea58b72 0x1ae45954e41874a) (w 0x378c01c89fc9d4f 0x95c1bb4de38c2a 0x15342af893484af 0x3aa614d826886ef))) (q (q (w 0x2b52703ce070da5 0x38343424eab86de 0x157c6d44ead85aa 0x21ca2afc5630a9a) (w 0x27f26d4c5550aba 0x9a2757c3b70766 0x6f47504eb184fa 0x114c1ef4ea180ea)) (q (w 0x2a867318aa09d67 0xe5a731c0d31291 0x9b619182f104da 0x21aa75ac6131505) (w 0xad411c488f911e 0x4400a83b09d6f 0x3ae61ed83d5087e 0x137c00a83b509a9)))) (q (q (q (w 0x137e21f80110016 0x3aee0f182211c69 0xfb602083ed1385 0x39024e1cd7117f1) (w 0x1bd439b4ebd83a2 0x16443728d868deb 0xd3c3728ebc8e6f 0xd3c7038cb09b0f)) (q (w 0x337a703c6db0ac6 0xda41e24ebd835e 0x59275fc3970722 0x22404d41658372) (w 0x1acc3258ddc8113 0x34626eec6d30dae 0x29e41784ec187be 0xe3e1c788d494f3))) (q (q (w 0x380a761c31911a9 0x3b165f386cd073a 0xf3c30d8d111969 0x12bc2674d118c86) (w 0x2fc6414ec78a9a 0x28ee51d811e9d93 0x181469c4ecb809a 0x3772766c6431a73)) (q (w 0x20da6eec5630376 0xe8a767cc1b0a52 0x1244b04ed185aa 0x1c2c46a4ed39066) (w 0x192c13c86809dab 0xed407484d49daf 0x10fc00a800b0022 0x31ea76cc64f1d72)))))) (q (q (q (q (q (w 0x16ec4b2428d851a 0x47a2ddc8a710be 0xc9405f8b35966a 0x3b6e2b18cb298f7) (w 0x3ae2208cae50821 0x2b966078d9b0d62 0x380a65fccbf05e1 0x366e19e8be70f3e)) (q (w 0x82276ec04d1ad1 0xd2416e8c531676 0x3b8606f82f89dbf 0x1722771c4971051) (w 0x7c62ff81f1077e 0x9a21dfcbe71c2d 0x1acc6fe8dbb1a12 0x172630e86430d0e))) (q (q (w 0x18a45b68e5f1af9 0x35d448b8dd9042e 0x3b02684c25905aa 0x2b926bec555190e) (w 0x123c2d645c98b92 0x36ee05380e895cb 0x37660d281ef18f5 0x34626fec6650d01)) (q (w 0x155475c8ed919ee 0x385e21f83b499ef 0x2a443448e7d0022 0x3ae467b8d191d26) (w 0x74c56f4cf78aaa 0xd4e1a98c2a9a33 0x168a615c34f1bb9 0xe5229bc4870a6e)))) (q (q (q (w 0x12c75b4ddd855a 0x39563078e549cbf 0x9a26eec36d1bb9 0x34f47094e7d858a) (w 0xf3c28084ce9a7b 0x3ade11183049c27 0x150a760c5011969 0x10c55b47938f26)) (q (w 0x3b6668984ce8087 0x17aa141c28304d1 0xdcc36c4ee58446 0x188c1e7841e86e7) (w 0x2f043718ed09dcf 0x3543f74bc18692 0x37c60808df09da3 0x17de4d585f712c9))) (q (q (w 0x344a1f5c3eb1649 0x941024b2581ba 0x1094019841a9dd3 0x3bae396885e8067) (w 0x1a445f383990bc1 0x124424d800a8bc3 0x3bbe06186fe9ddb 0x358c2aa85c91c09)) (q (w 0x358e23d818a8b93 0xd4a5b5c37916d5 0x32721a9c26704c6 0x1b6c71b4c9d843a) (w 0x3bc634e89aa9c6f 0x17a246aca0311a9 0xa8a501c3f50c2e 0x14c457b42a3864e))))) (q (q (q (q (w 0x31c40004af7818e 0x3bd663689b09de7 0x3bde25684e709c9 0x268a77cc4f91849) (w 0x1a544d64efb8d36 0xe745ed86809dfb 0x192436b877117ce 0x3c0634a89b29dff)) (q (w 0x26b25f5c65f17d5 0x25fc4d98695171a 0x6641b782a29e07 0x41408687ba8547) (w 0x3c1e6318efc9e0b 0x25bc43e83bd1911 0xb7478281db1582 0x3c1c4cc800111ea))) (q (q (w 0x322642b897f131a 0x66c2bf8d3512dd 0x42c78288a103b6 0x25fc316800111ea) (w 0xf6c5a641db85ba 0x27444b78523095a 0x22840cd857f1a6a 0x76c316810b1e0a)) (q (w 0x25fc4c68c891362 0x94447a41db90ae 0x257477e897f1de6 0x76e4c6885703b6) (w 0x2284291819b089d 0x1eec085856d190e 0x13ac082810d09ca 0x27d4722444f895a)))) (q (q (q (w 0x34d477a47bb8e3e 0x18b43138b5f12de 0x391608588a09913 0x66c7224ef38afe) (w 0x32267798c891c8b 0x21f449286e90599 0x69c0d988a1105e 0xb36469819b0362)) (q (w 0x148c29883351361 0x47c38f89f5097e 0x31c7218999059a 0x23d4026844f12de) (w 0xb364d6890d1912 0x390c08f87bb1331 0x257463688f5009a 0x113e486896f018e))) (q (q (w 0x34c1d883fd1df5 0x13ac5458c87099e 0x148c4b7887d095a 0x18b44e88d350a72) (w 0x13ac74247bb91a6 0x26c434d89a3089e 0xb347228ef30f76 0x462166c9ad12ba)) (q (w 0x2ebc4d1444f818e 0x3c044d682cd0d36 0x215c781898d03b6 0x76e4bf89b301fe) (w 0x133a3ddc6e71325 0x1ca417c4d7164a 0x1384655445188a2 0x215e2f385e90cbe))))))) (q (q (q (q (q (q (w 0x4f219cc3390f3d 0x5ec056830f02a6 0x228625288aa90fb 0x2932455c54913d5) (w 0x16c4725898302f6 0x19cc54348d38a92 0x23d635885490d9e 0x234a486c6730d4d)) (q (w 0x234e2a485ad11ea 0x24962a4817b0b61 0x1a644928a4d08fd 0x99c09e48d391a6) (w 0x392c07f847e924b 0x1c6c0f1826892ff 0x139466784010bce 0x1b5c32586730cd6))) (q (q (w 0x293409d81531d12 0x16b42d884390966 0x392c23f41538a92 0x16c40eb81530ce7) (w 0x12ac4bf88ab11a6 0x1e224c6c5490b5a 0x383420688411cb2 0x139443e83e50dae)) (q (w 0x12cc52685fb077a 0x20fc42788531086 0x392c2d684811096 0x288c6db8e051156) (w 0x16c44c681d10d62 0xe8a206c97f0a92 0x4f436b83790cf2 0x16b452680ad10fa)))) (q (q (q (w 0x15242d881d111a6 0x17ec1de8b428cf3 0x209c4bd89550092 0x7446db840d0cf2) (w 0x3814255898d1446 0x12042d8818d0d62 0x25fc72585490b5a 0x19e40eb440d9156)) (q (w 0x15242d685b10956 0x16b20a9c15311a6 0x23d44c145fb921a 0x392c2a485ad02a6) (w 0x15242d684a5081a 0x3fc355898282a7 0x54e725840d02a6 0x1ac4526887d0da5))) (q (q (w 0x259a206c5490b62 0x15242d688a10d32 0x2472206c40d02a6 0xc3c05446798d32) (w 0x1ac42578be50a42 0x17ec36740a98a92 0x103436980a912e6 0x234c2a485b10d62)) (q (w 0x1a6423f40a982a6 0x103634a88e082a7 0x1486725810b08fd 0x17ee0f281e70d25) (w 0x21f60d781991035 0x1b4a450c0131249 0x4f6358813d061e 0x4f2187c34d1851))))) (q (q (q (q (w 0x7140e8813d815a 0x22ae3728a4d0a92 0x1b942a4813d1499 0x192c6e483a6827b) (w 0xd3c6bc813b0f3e 0x1b94526810b027a 0x5ac651807e8277 0x3bc29088a1069e)) (q (w 0x96c009800911b2 0x152451184350276 0x13cc2788a4d0d62 0x1b942c280a909ce) (w 0x392c482407f9156 0x8f42e7820c81df 0x154087413b848a 0xc145b682e50276))) (q (q (w 0xe641ce8be7042e 0x288c36986cf069a 0x2fc0238a3a8277 0x21d4413884f11da) (w 0x7540c68a23120a 0x1fc0e281d30276 0x152437286d30632 0x47a09dce4b0d62)) (q (w 0x259c18c813d9c42 0x1a544c18d510da6 0x255405f8049130e 0x241443a8827109e) (w 0x1ac403f85491446 0x74c0ea818d0dca 0x1a6446141c59c96 0x714604813b11b2)))) (q (q (q (w 0x1a544c1413b80fe 0x1fc4618ade838b 0x230a03fce4b0276 0x1524659413b9c96) (w 0x1fe372807f0d62 0x1b945e08d09077d 0x1b942e4425b8aaa 0x17266a88a288a43)) (q (w 0x2dc22e7ca130745 0x1b943b745c98b92 0xd243728e669143 0x22ae35c8dcf18a6) (w 0x259c469c1051b05 0x22ac7078d850aaa 0x25ca47ac5c90dca 0x1c7c08a490d8f02))) (q (q (w 0x2fc0d186f2924b 0x11c6c3887512ff 0x23b4413897b0aaa 0x4144828967109e) (w 0x263648b88f50b92 0x24324ccc3ef09c9 0x17243728967158e 0x2aec0748be493d7)) (q (w 0x25fa511c4ad09ce 0x209c4bd8875008e 0x288c482884f11da 0x26344f585551b0e) (w 0x25fe47a85c9122e 0x74422e81ab087d 0x274c5118555069e 0x4c46188bf09ce)))))) (q (q (q (q (q (w 0x11fc4c1498d8dca 0x2c962c385b2949b 0x172447a898d12fd 0xd34774497f80fe) (w 0x193c23186d71772 0x193e37284990796 0x2e4a572c58715c9 0x33d25a1c9831576)) (q (w 0x33dc2c38ef7020a 0x2ee625684e71576 0x2ee46a8847f1685 0x25fc4f586e500fe) (w 0x172403f88f5131a 0x96a290c52108ff 0x14842e4847f1186 0x1ae46e78bc084b7))) (q (q (w 0x36ac0828a228a43 0x1b9412d8521131a 0x96e23f85c900fe 0x96c4b383091219) (w 0xc042e7425b8b92 0xc5c509430185c6 0x369c11e43178746 0x37241cd83030502)) (q (w 0x1b443698523062e 0x36ac09f8ab9031a 0x1b94180807f1aea 0x7dc00e82888603) (w 0x16ac36384e50766 0x1e7218bc6890b4e 0x172649a847f8d2a 0x37241818317077d)))) (q (q (q (w 0x1acc50983a306fa 0x36ac5758ab90602 0xc06082810d0dca 0x2c23d84790551) (w 0x169c2d584e50766 0x115c00543178ab2 0x169e27285ad08e2 0x1df22e7c695106d)) (q (w 0x1b1e76985cf0092 0x169c2c386490015 0x10dc21985c88b4f 0x169e18b83090b4e) (w 0x172617589e5177d 0x172247ac3bd0b89 0x45c38f8a3513ea 0x1dc42d384ef0d8e))) (q (q (w 0x178410b8305062e 0xc641cc839d17ce 0x2bac082810d0602 0x2ae448b818d11a6) (w 0x1fc37286b91b56 0xc06184825b0972 0xc24180840d11b1 0x284c1ce80708603)) (q (w 0x383414440718736 0x760fb883f003a 0x721cdc4790d01 0x1c41d18dc90606) (w 0x20443728ab9027e 0x374c082883f021a 0xc046e081430712 0x5c200ec07f0d72))))) (q (q (q (q (w 0x14b45708a1906e2 0xbbc03781f30a7a 0x1f64399870b0e5e 0xaa447a84650106) (w 0x199c425885310b2 0x18e4314861d0c92 0xc143a387710bde 0x17841458217062e)) (q (w 0x7418c839917ce 0x217c4238e4b1e06 0x205c0c68db71076 0x4fc0388843122e) (w 0x43440886e51572 0x12e44698105107e 0x50c1c48dd304b6 0x1fc35c83011b82))) (q (q (w 0x261c45081c4803b 0x28ea00ec01d1c96 0x2414575806f8346 0xc641a7834910ea) (w 0x16ac65040719c96 0xdf458083a5060a 0x16ac13d40838dca 0x20c37283a31bae)) (q (w 0x3964328897a8107 0x16ac56f413f8dae 0x24120b8ce4b1186 0x1b5c09f86511b0a) (w 0x1c7c0b888ed0dca 0x1c40418dc9023e 0x30245ca8917104e 0x1aac00e884f11da)))) (q (q (q (w 0x96c72588c30dca 0x31c3b289048107 0x10ea09fce4b016a 0x29320b8c5d504fe) (w 0x392c427813f0106 0xdfc39b408384b6 0x65c0d180711132 0x302448b8b95104e)) (q (w 0x23b404186731306 0x96c72588c3109e 0x365c7204071803a 0x1ae40c681970346) (w 0xdf45f3837f0dca 0x4fe3728e3e8107 0x7161be86e5077d 0x26746298e59121d))) (q (q (w 0x26620f9c6510502 0x243a177c58709de 0x267445585d9158a 0x1a241778961077a) (w 0xee40f986d10d0e 0x71429182c917fe 0x379408f871f146a 0x1b940418ac7027e)) (q (w 0x2f9c6e4807104b6 0x2b1a041c04706fa 0x68c5cd413f8dca 0x11c291855d1102) (w 0x2c0418241a3818e 0x1b4c1d1868b04f6 0x1be023806e838b 0xc640378349121d))))))))) (q (q (q (q (q (q (q (q (w 0x361c4408de5038a 0x1c409f825b0dca 0x2b4c1d1406f8106 0x243c1a488ab1dbe) (w 0x96c372806f0346 0x4fc4198083003a 0x31c721406f80e2 0x68e0638b9a8107)) (q (w 0x4fc46c891700dd 0x4fc00e88f700e2 0x108c1da406f80e2 0xfbc177810d020a) (w 0x216a0e2c4ef091e 0x1be038813f00de 0x1c2c34a88b71225 0x4fe57584c30f62))) (q (q (w 0x1c412d84b911a5 0x4fc34a893e83e7 0x1a5447d413f8006 0x217a09fc13f04f7) (w 0x7cc09f83018d2a 0x148c037801d04b6 0x390c4b2413f8aba 0x1bc0f9c6951226)) (q (w 0x4fc6c2825b1b6e 0x9ec0378003003a 0x5ca001c01d00de 0x74403f8b251472) (w 0x1c409f8003069e 0x96c13d81f30dca 0x7409f8d8500de 0x2164063886e82e7)))) (q (q (q (w 0x2d40b58461164a 0xd3c6bc81d102e6 0x1fc09f8d850006 0xe038801d04b6) (w 0x22ac0378e910f69 0x244a09fc01d0006 0x63c45341738d2a 0x42c34a87a9110a)) (q (w 0x36dc291806f00e2 0xc455813f0aba 0xe037830104b6 0x1ea209fc5590c9d) (w 0x11fc2778ae50a46 0x22ac6db813f03e7 0x1c400e807f0dca 0x634037825b0006))) (q (q (w 0x1d94575413f83a2 0x39644d04317816a 0x47c34a871f1226 0x361413d85cf008e) (w 0x4fc18b81f30ab2 0x1b940c681d503a2 0x1c4001801d00fe 0x301a09fc06f04b6)) (q (w 0x11fc0f9c4ef0b0e 0x1fc372813f1776 0x1bc038800309de 0xec40898d8a80df) (w 0x4400a800b1b4a 0x126477f413f89de 0x13bc37285591776 0x1c4037883f0006))))) (q (q (q (q (w 0x18e466085c6862f 0x3b1430786d110aa 0x214a1b8c83f03de 0x36dc42183710c36) (w 0x4142ae86891b06 0x123c17781f3038a 0x210418b885915ca 0xc277806f107e)) (q (w 0x96c25c801d00e2 0x3464001c07f0dca 0x1be7258768803b 0xc00e80ff0275) (w 0x11c400884008007 0xecc1da84e4803b 0x10fc1d889d280e3 0x35944b88011002a))) (q (q (w 0x161c65e407f8942 0x2a62c280a88277 0xec20f9c04d0665 0xc5e086825b820a) (w 0x26921b8c33113c1 0x11860d982b10656 0x31f223fc527085d 0x394639448f855e)) (q (w 0x14f60e187288a5b 0x2f22d3c6e91555 0x308c40645c9864a 0x176630385d68b9f) (w 0x444617869d0e55 0x1ba456645e192ee 0x199e19380bc8c9f 0x25b407f869f12cd)))) (q (q (q (w 0x1db411c45e18bc2 0x193a025c2b50096 0xb8c3cf41c98392 0x1b1e11283a90ce7) (w 0x1aaa372c0a7021d 0x6bc4ea47298dd2 0x1db630a8d148e6f 0x1dc63a382cb0705)) (q (w 0x203a3d4c32705d5 0x194c33f480f8c4e 0xbec365830d1466 0x272c26d890505f2) (w 0x2d046a9859f0f8a 0x319435283050a46 0x2bc23883e51886 0x31941ef84d5012e))) (q (q (w 0xffc218800708f2 0x2c405384ff0072 0x4042818a8d0712 0x238c7478c6e812f) (w 0x2be4818b0f1202 0xffe0f181e70bd1 0x333226dc8c307ea 0x1864657467f8dce)) (q (w 0x1b2e16a8e2e8d4b 0x20fc07f8e811185 0x211e3218c488f8b 0x79c0f1800f1a51) (w 0x228634a87ee90b3 0x1752455c60f09b5 0x512469c1e703c2 0x29aa0a2c1e703c2)))))) (q (q (q (q (q (w 0x15b4052490d93e2 0x10e428e8d0e814b 0x1ba4507451d8d6e 0x25c634b8948922f) (w 0x16be0f381e10b5d 0xbf24bfc5cb1ae1 0x1ada43fc8af10fe 0x99c68785fb0872)) (q (w 0x136c467498d895a 0x26962ab84d69333 0x99c4c685850d6d 0x16da4c6c4ad0bf6) (w 0x28a22ec45d02b2 0x114e1ee845f08a6 0xc64193832d10fd 0x21fe0f0800f03ca))) (q (q (w 0x16c62c285470b61 0x14b24f0c1af11bd 0x13c4272452d8aae 0x27ae29586c093cb) (w 0x27c616e8a7105f1 0x333a507cb531721 0xf9c23f4a138b0a 0x15e44e38d0d088a)) (q (w 0x1bb42558d7287cf 0x15e606e84d288ff 0x271e07980fb0ff9 0x320a044c0510111) (w 0x1b9c0a54a23818e 0x1dcc4e686c48297 0x52e312814a9477 0x29ae6618d3109a5)))) (q (q (q (w 0x6d44ea4ac585fe 0x2e40f7822893ab 0x2b4e29889ba8453 0x18945624aeb9c96) (w 0x140c77086910d5a 0x261c6a68df48d23 0xbcc61f802d17a2 0x30cc35646918d22)) (q (w 0x347c61a8690958b 0x1a4648989770e5a 0x261a396c6271989 0x2c962758b018d3e) (w 0x2fdc6da4b4392ee 0x17ac08b8bdb016a 0x27b43e783e50e4e 0x66c16e84891a8e))) (q (q (w 0xc404b87ee822f 0xaf45ed82450bd6 0x185427e899504d2 0x24b410e82dd09d6) (w 0x23844898c9d1b92 0x1fbc027872c857b 0x98c18687d701aa 0x259408b8837057a)) (q (w 0x87430a898709fe 0x23844898c9d1b92 0x37c445384eb1aa6 0x91208bc4fd132a) (w 0x45c01e80491c16 0x185427f8965043a 0x7d454e8b431356 0x217c489897703f6))))) (q (q (q (q (w 0x265208bc9b90d22 0xe0c3c141f5964e 0x47426c810f0e46 0x8240008007000a) (w 0x7a447085bd0bfe 0x23ec02682f304fa 0x178c3f742bd90be 0x9a46da831117c6)) (q (w 0x31945ed89f117ee 0xaf44d082030b72 0x3ad44b282f304fa 0x7d44dc82f511c2) (w 0x269444241f59372 0x24b435681a51866 0x24b215ec6eb09fa 0x93e0d981a7049e))) (q (q (w 0x93c4ca82bd1631 0x9f442f89b903ea 0x12b458041f585ea 0x9f417a8ac509a6) (w 0x26e40fa89ab164a 0x93e6fa898683eb 0xaf651880e71be1 0x168439c84070429)) (q (w 0x272c39f87cf07ce 0xfb438e87230e4e 0x1ba44968d69138a 0x183469186a91376) (w 0x23ec026894f1366 0x354c4ca819b1356 0x261c59282bd114e 0x13f42758965132a)))) (q (q (q (w 0x85642f81e909fe 0x11d215ec3fb17d5 0xbce12c82770502 0x2d7a1f3cc2f1355) (w 0x261c00084078c32 0x178e6f885ba88eb 0x2e2c35683e70c4a 0x85447d885f08ea)) (q (w 0x244c348811703ea 0x24b208bc9771372 0x34744ca41f58e52 0x45e4bb89b9022e) (w 0x85601685d10415 0x82a23ac1a518f5 0x2c7c0fa45d1879e 0x2d417646918e3e))) (q (q (w 0x26ec1938aa68dd7 0x148c23a88850ac6 0x1340f481f50e5b 0x217c4eb896511f6) (w 0x23ec02686911372 0x265442f89d712ca 0x17420fac9b91a3a 0x135a2e8c4cf190e)) (q (w 0x1a4610a861f1cba 0x344a39cc02d1d2d 0x17443488783879e 0x5022e8c7390416) (w 0x22140b4816b02f6 0x1a9c374892d08ea 0x217c25884af098e 0x6cc1938b34898f))))))) (q (q (q (q (q (q (w 0x1a44523892c8d23 0x3b6426384d1016a 0x13419a86191376 0x97413e827f12ca) (w 0x1ce410582050ba2 0x23ec17381e903ea 0x26e468e899510be 0x31342f189aa83eb)) (q (w 0x82c1028281098f 0x26541738029099a 0x13fc27589871a3a 0x186417945d191f6) (w 0x13ac26389868bc7 0x1cda263c28109fe 0x6e43c888370ef6 0x217c2fc85bb07d6))) (q (q (w 0xf945ae43eb92ca 0x4dc3f788a7138a 0x4de6238e6d0272 0x265419383eb1356) (w 0x24b442f8965009a 0x24b423a88851656 0x4e642f8965009a 0x5a409c81370bc5)) (q (w 0x8542e683d502d6 0x9fc26383b90992 0x2654173820504fa 0x174427589871a3a) (w 0x7a44968475110a 0x217c27f8965009a 0x263c39b413791f6 0x23c24b809a8273)))) (q (q (q (w 0x16ec09c88370372 0x2c73a89ab0bf2 0x359c25785d30c8a 0x217c4b2804d09aa) (w 0x229a04dc61907b6 0x35a441b82158de2 0x1dcc38f800b13aa 0x26c396854f0ac2)) (q (w 0x22144ca86b9064e 0x217c4b2804d08ea 0x26ec2b183348137 0x4dc01080250136) (w 0x13ac4c38d1d05ce 0x24b423a88850ba2 0x13fc4b2804d03d2 0x502012c8fb10be))) (q (q (w 0x5ac0b484af0372 0x35a410a409b89aa 0x153c2b0871f0016 0x4e441b809b0e5a) (w 0x1c010802d064e 0x17fc4dd825d04fa 0x2f5472582070416 0x11d444280251342)) (q (w 0x347417381e9125a 0x259402684eb130e 0x174447d885f09fe 0x28c23b8098804b) (w 0x39b433e409b839a 0x28e140827705e6 0x183457385bb1355 0x153c2b086e90146))))) (q (q (q (q (w 0x13ac4c384ff11c2 0xcc459a40a384ee 0x221405f81a7026f 0x392c10389bb0146) (w 0x34744ca82e703d2 0x259402684eb130e 0x9447d885f09fe 0x122476788a68147)) (q (w 0xcc44f385a31a1a 0x28d43e782f10632 0x69c08f871f0e4e 0xe2442f804d017e) (w 0x5063748ab08273 0x2b42051c0250146 0xb045cb42158c32 0x4e629c813884ff))) (q (q (w 0x5ac26a851f0291 0x9f4003802d02d2 0x2f54103820b04ba 0x26ec09c88850282) (w 0x265447d82e703d2 0x261c27f89651a3a 0x28c01285d109d6 0x7d427589871c96)) (q (w 0x1a7c1f340079372 0xb426984ad130e 0x32d2012c50301ba 0x186410540a38f06) (w 0x9640082e7004a 0x288206ec1b702d5 0x8c44ea4139864e 0x3bb421241498912)))) (q (q (q (w 0x26e4012800682d3 0x1c68f89b8800f 0x1c590876e804b 0x6cc2ef41b79372) (w 0x8c62ef876e83eb 0x26ac10e87471be1 0xb0631389870d3e 0xb04179c4eb1539)) (q (w 0x2cac19383970556 0x1dbc0fa8a350ee6 0x1c01281b710be 0x7d64bb89b9022e) (w 0x7a47538cff1375 0x1c0db876f03ea 0x6de4bb89b9022e 0x7d60038c6d1371))) (q (q (w 0x37d2160c62b1505 0x9ac5b6820d1a7e 0x30c37b81391b2a 0x259464183ed0172) (w 0x2d7c16089871aa6 0x7a44a789b30c4e 0x229c42f819905ce 0x26ec431892d064e)) (q (w 0x1c4dc81f50462 0x25dc08b81b7004a 0x9634c8986800f 0x1e7208bcb7305e1) (w 0x12b4504854705de 0x29c3f7413989d2 0x25140dbc029021a 0x16e410f88fa83eb)))))) (q (q (q (q (q (w 0x25942f785f70c02 0x23ec0ff87ee843f 0x87e4b28601043e 0x25dc35181f5020a) (w 0x69c08c41f5800e 0x7a41768eea8463 0x9ae4bb8945016a 0x244c07282311109)) (q (w 0x9ac09c89950dd6 0x7d43fd87270e16 0x251405a88bd03d2 0xdec6d0413992ee) (w 0x1d0c453892d0472 0x1fec0c6818f034a 0x7a447081f51d36 0x4e44b2804d000e))) (q (q (w 0xbd447d8885043e 0x7f410080e501aa 0x1c09c80b512ee 0x244c3b081f4843f) (w 0x2d40f4885f043e 0x3f20fac02901fa 0x12b427684d3005a 0xc5a10fc1f512ee)) (q (w 0x134c118c02d11c2 0x7d64bb81f5095a 0x1a135c0410239 0x41462842c18d2e) (w 0x7d42708dbe85eb 0x1b242f443358582 0x229c0cd8605023a 0x23ec300804d0216)))) (q (q (q (w 0xb044d585b9066a 0x7d4273899509c2 0x4e44b2821f10be 0x4e64bb800703d2) (w 0x7d60268acf1619 0x244c0fa8cb912c9 0x229c01080010336 0x42c17a823310be)) (q (w 0x83c11180ff020a 0x23ec4d084d90bd2 0x153c04d800a83eb 0x221441b892d0ac2) (w 0x32b40d381b10366 0x134c2748965009a 0xb401482771ace 0x410582070042))) (q (q (w 0x2f5447d84ad09b2 0xa4269409b9336 0x217c27680fd005a 0x2a04dc4ad0136) (w 0x221407ec5610a9e 0x82c39c8cad034e 0x3fc42f8001009a 0x13841fa83fb12ca)) (q (w 0x23ec26c809b03ea 0xfd4535409b9336 0xa404d84ad09c2 0x136447d80010416) (w 0x20dc0c680988137 0x1c9c3e58b0b0b3e 0x148c35187fb0ff2 0x139439c856d0126))))) (q (q (q (q (w 0x229a049c021095a 0x66c04c888518b2 0x32b20fac18d034e 0x32b210fc04d0362) (w 0x13410f883703ea 0x26c04984e912ca 0xa412c827704fa 0x410582070042)) (q (w 0x266c5ea88fb09b2 0x26e07f885e8127 0xfec5c440938126 0x154c2a3800a83eb) (w 0x139c0fa82f50e72 0x1ed42568093132a 0x24e09c8977000e 0x359a0fac02d062d))) (q (q (w 0x1fbc5018519014e 0x84018823b0f3a 0x106c21084910936 0x17c427483f5066e) (w 0x335a103c5ef129a 0x6dc269421f8aa6 0x6de4bb8231095a 0x22144dd856309a9)) (q (w 0xba44f180b5064e 0x1a8c3fd870b05da 0x3734182427d925a 0x7dc489827d1b92) (w 0x87427082f503f6 0x12b40f488e10f6a 0x81c0db84ed10be 0x1c09c80930462)))) (q (q (q (w 0x354c56b409392ee 0x6de05f8bb28273 0x122a103c4b11689 0x8c62d1859f08ce) (w 0x1e00380930049 0x24e0b1835b02d5 0x324a0b5c1ef1a0d 0x16e42ec427d8926)) (q (w 0xba62c58eb88583 0x15e219ac3f51b15 0x364442435b87a2 0xf562a784d086f7) (w 0xeca1f3c4f51a01 0x812055c0290156 0xf1412643eb9382 0x121c24187951432))) (q (q (w 0x326c11585a3183a 0x1c9c4e687790f9e 0x2e0c298871f0e4a 0x5cc487424d8366) (w 0x37742e5874c82e7 0x11de3268e2487db 0x131e21884390ad1 0x2a276c57715ad)) (q (w 0x1682089c11307de 0x1a6c489451f83e6 0x16ee1b78a768af3 0x16ea2e6c69b1215) (w 0x13460045d1865a 0xa9e15382688bb3 0x21ba2efcc6d1221 0x73440f45e38aa2)))))))) (q (q (q (q (q (q (q (w 0x24441f380ee8be3 0x13e467e40ef9202 0x42408180708d23 0x238c0268af880e3) (w 0x2c3a364c0ef0bbe 0x24443648c9518c6 0x36dc0d380ef080a 0x3a2364c8690222)) (q (w 0x15e448546eb800a 0x1b2448184eb1d0a 0x1b26488822d120a 0x210a18acdbb0629) (w 0x241448886c91df2 0x2ce411b46c9845a 0x18e4155820f0b8a 0x183433d86830bd6))) (q (q (w 0x38d42b285e2846f 0x178e457865f0cc2 0x17ac24088cb1d75 0x138430686db046e) (w 0x10144848e8f161e 0x238c02684eb1206 0x13e442181b30bbe 0x1b2436d85e31d0a)) (q (w 0x2444077822d120a 0x1b2436d85e318ca 0x120405746f19222 0x1c3c1f28789046e) (w 0x3a2431c852310da 0x3a3c5878c471a92 0x2e042f189031212 0x34f42028e070c1a)))) (q (q (q (w 0x210c02686c90286 0x1bc447e86df1302 0x3bc11689051222 0x244c2e685df11c6) (w 0x24142788e84815f 0x241c2bc890b1c96 0x2fea057c911015e 0x33342e640ef95da)) (q (w 0x66454942379226 0x1a0c14282a68af3 0x166a153c30d0d0a 0xe9a2efc531139e) (w 0x19cc1d143a7972e 0x19ce394890e8bc7 0x2c1a364c863121d 0x2c1a36fc90109ea))) (q (q (w 0x243c339891309d6 0x1fd41618b968de3 0x22320ddcae70376 0x15fc482872d8216) (w 0x193a3a6c9130aee 0x1e1c43484890be2 0x238c457804d0bb2 0x1b2474780af0a62)) (q (w 0x240c4878141161e 0x17663a684050de2 0x210c2f8c4f9160d 0x19cc489890f0bb2) (w 0x19cc48789130dbe 0x2edc13f8a2e8bb3 0x13c43068a4684ff 0x244c2ec89070b9a))))) (q (q (q (q (w 0x17664898b07121e 0x193e1618be70e2d 0x36722cdc4850b35 0x1b2675c86738c8a) (w 0x10602280410ded 0x69436087151019 0x13ac25684e4808b 0x1b8c5f3803a8dbf)) (q (w 0x1b5433486d28de3 0x15fc1b786d88dab 0x193e371864e8def 0x30c238bc695121d) (w 0x1f4231405d80ba 0xb64377407d879a 0xaf630282bc879b 0x1bbe02a83f31dcd))) (q (q (w 0x1b7c66880a70765 0x1d3661785cc8dbf 0x1c5a3c1c57f19c9 0x3437547878e9a) (w 0x1bae2a78d2e801b 0x1c5a3c8c1b119bd 0x1cd238bc78709d6 0x1c5c489478787b6)) (q (w 0x321c36f8a8a8e2f 0x160a3cec4ad09d6 0x35bc26845838906 0x1fd61e883168faf) (w 0x9e013845f07b9 0x9e618682791d51 0x87430a88d11559 0x1274044481f83f6)))) (q (q (q (w 0x127630086a28113 0x12720d6c1ad1ab1 0x21b60cc88698b32 0x1bee1b583670df5) (w 0x10ae2a2842b0a81 0x28c21fcc3f91b21 0x2c43498311014e 0x9a2058c2dd0b72)) (q (w 0x4c2dc82211882 0xa1417e45418162 0x260a2a2c2010baa 0x22364dc886f8d3a) (w 0x38ea457c69d12f1 0x2c42a080a70a8a 0x2c616e85b90026 0x80c72b8a4517b1))) (q (q (w 0x22f66f787fc8a83 0x211a465c6991309 0x22844a448d183c2 0x243e34c894891c7) (w 0x234446e498f8ffa 0x29141fc83b09337 0x8042a285d70056 0x80605882dd0b72)) (q (w 0x16e411180390bd1 0x16e42a080b1117a 0x51442c403985ba 0x151632f8caa8a83) (w 0x21661118203131d 0x22f62eb8b790761 0x22f433486a910b1 0x2c42a285e90446)))))) (q (q (q (q (q (w 0x174c01c85410b72 0x17a411188bd0466 0x150405885b90a8a 0x80c45e45458072) (w 0x179c2f282230766 0xe42a080b10b72 0x19a4354890e90b3 0x395c1e787fd0ba6)) (q (w 0xe442c854507f2 0x163a01cc0b10b72 0x10f421b810b1b16 0xf3c26d84e9066e) (w 0x16e41fc8e5707ea 0x136e01c84d90162 0x1aa42a2c6951291 0x179442cce6d0cd2))) (q (q (w 0xecc219843d0ba6 0x2c445e82030466 0x32a424e48bd8b72 0x1efa487c04d0c02) (w 0x20fc46c890f047e 0xf941dc8a250d52 0x179c5d386690cda 0xffc46888bb0bae)) (q (w 0x7840f1826711a6 0x1a4c05888bd0012 0x16e416e8039095a 0xff46c844db89b6) (w 0xf6432f800a87fb 0x10cc42c47bf8762 0x1efc2eb85d30406 0x884100826914fe)))) (q (q (q (w 0xb742f485e507fe 0xe41fe84db0162 0x29fc73b43ff8b72 0x80c2eb83d90016) (w 0x2c416e82010766 0xfec2dc83fd09b6 0x3352058c03907fe 0x2c400481e10b5e)) (q (w 0xff426d83ff07ea 0xe630285b90072 0x2182058c70d12a9 0x392c42742018332) (w 0xf6675c85d28407 0x24144c287b310e9 0x392c4c143ff92ce 0x133c2a7800c89b7))) (q (q (w 0x28622d7c4af09a6 0xe44362828f088e 0x8ae1158c9b072e 0x190c6ce8cf9108d) (w 0x2d3476884d4851f 0x1752386c9771226 0x79c0f086430c36 0x1efe34b88ce83cf)) (q (w 0x167c2d085271ad5 0x1a6444c4445888a 0x151c2a9893490b3 0x234609a818a917b) (w 0x1142469c5551d45 0x3fc4e3445184ea 0x2ae0f080aa931f 0x2b924d2c55d1945))))) (q (q (q (q (w 0x18145f549c189de 0x12ce2598a12938b 0xea19ac4ef0669 0x1b8c1df403b8dc6) (w 0x271e3718c2a877f 0xa9a03fc49500fd 0x18bc18342a784f2 0x12563718d9a860f)) (q (w 0x4fa317c687194d 0x17d40b5413f887e 0x10a615a842882d7 0x3ab221fc2b51379) (w 0x1b8c74e49bd8dc6 0x94e129848e9397 0xaca0a4c1b50291 0x134436425384a6))) (q (q (w 0x123e06386368567 0x2442115cc8d0455 0x19ca31bc85d018e 0xee474146738796) (w 0x244652a8ad890db 0x4fa464c8c91b85 0xcd415e84b70796 0x9641af43358bba)) (q (w 0x12de28986c086bf 0x24a2289c4871ac1 0x1ec04446798cf2 0x273e3708c748113) (w 0x334a4eac0d319e1 0x12ac3cc49d78c32 0x16dc5e3807e8f33 0x380203fc1cf0aba)))) (q (q (q (w 0x26aa4f3c55d039e 0x13c44f6c9a70d2a 0x279e725897d13ce 0x11724f8ce4b12f9) (w 0x2a2c2c38da51182 0x157446789d30f3a 0x27c427886dd0152 0x16b400e89e488bb)) (q (w 0x766d285871382 0x355c36b86890c92 0x13c4054855d02b2 0x3692460c6dd13e2) (w 0x23042db81ab093e 0x13c436e80a90aba 0x2b40b141ab93e2 0x5462c485a902a2))) (q (q (w 0x544675840113c9 0x116424c86cf0d12 0x1b74054855d08ae 0x28320a8c43109e2) (w 0x189c4798e4903de 0x31c44f89ab06de 0x16dc42a818d037a 0x279c416855d0396)) (q (w 0x27c436e84f10d4e 0x242c1a789230632 0x58e22e896d06aa 0x369413ec58704f9) (w 0x2a42ae816302a2 0x6ac4f884f10dba 0x1924278801c82a3 0x5446ab86d70d12))))))) (q (q (q (q (q (q (w 0x157436e84f10152 0x254200ec9ed13e2 0x123c38f41518b0e 0x6ae3128cd282c7) (w 0x2ea222cc69b1375 0x116c588445d8bfe 0x20c4cf44998836 0x2c9c2788d4e8b53)) (q (w 0x16443dd86aa8d13 0x1a6c4d446898d12 0x6645b285789183 0x2f32485c10b114a) (w 0x215a4a8c4af0a8e 0xd421e3c21d078e 0x30fc17c8b6d16ea 0x184e309880290af))) (q (q (w 0x2612401ceed0839 0x47a4e0cb5901fe 0x14ec24649e5941e 0x1344f2448d8a56) (w 0x14ee01c897c8a57 0x26fa4f2c21d14ad 0x28ec1cb49bf809a 0x18f6158832b0c7a)) (q (w 0x315a38bc7171205 0x14c438b49e78366 0x1b9c27882368e2f 0x27b61eb84d6846f) (w 0x2f12501c2d11cf9 0x8dc4824a09837a 0x1c5c057422d845a 0x296a11bc22d120e)))) (q (q (q (w 0x8453e471793ee 0x3602482c68d1a26 0xcae19582b10a0e 0x17c4283c74d1225) (w 0x1f1c28945f19226 0x1af462a89088e9b 0x27d44e68ae9097a 0x141c2758903046e)) (q (w 0x15fc3964237815e 0x2c7411b87c6897b 0x23f411689070366 0x13ac48186a10bb2) (w 0x241c25e80af0a0e 0x24043828913045a 0x1d32057c5f11086 0x2bc2e6422d8642))) (q (q (w 0x120c1f48b28815f 0x2be0578912846f 0x141c05784f50e09 0x14e464540af82e6) (w 0x1e5c020811c82e7 0x30742898583183e 0x12a45eb43218336 0xce41d443e985b2)) (q (w 0x301219cc6e9074a 0x1a5c29d44bd942e 0x1b8452545079306 0x173653880ae8a77) (w 0x25d22d8c4e70b61 0x1b8452745d98a66 0x1af625580a08be3 0x118a14bc297060d))))) (q (q (q (q (w 0x1082382c4a30c92 0x154c4f6472d8fea 0x210e16e8d1a8e9b 0x2aaa47ec91712c9) (w 0x23f2092c6e9024a 0x1ca435084f70d3a 0xe7c09082f891fb 0x169a090c6ab05ba)) (q (w 0x169a1cfc4f51542 0x23f4394839f1176 0x2ac400088e8873f 0x255c28784d910c6) (w 0x236a2d3c84b0dd2 0xe7c05746ab8c4a 0x187e30f86a6873f 0x3ac2353c0e313b9))) (q (q (w 0x106452c880f053e 0xea41d5830d054e 0x1ba416a86cb13e6 0x6c4412429f8c4a) (w 0xffa186c9ef0bbe 0xd94173830d0aee 0x5b460d430d96b6 0x288c764887287ff)) (q (w 0x195418683ff033e 0xd2c1a682850cfa 0xa9c24084a91b92 0x18941d483ab0632) (w 0x2ddc27a86e916fa 0x77606381dc833f 0x21cc2bb81b1184d 0xa9e0ee8967104a)))) (q (q (q (w 0x2d6c15381dd12ed 0xe9418c833d0676 0x67c3cf82d906f2 0x2ddc27a86e916fa) (w 0x23f45bb84f51542 0x29b44b2419f873e 0x258c363837f112a 0x2b7c621887106c2)) (q (w 0xb9c5668b990ede 0x39c2153c8bb0dd2 0xa9c1cf430d8cda 0x1a6c4ad419f833e) (w 0xcee5bb884a854f 0x212c19d84f5151d 0x67e47e819f0677 0x1a84425838116ed))) (q (q (w 0x21dc71181b6867b 0x25a447781ef159a 0x2eb44c98989118e 0x1ba4727814116fa) (w 0x67c47e833d053e 0x7bc0db429f873e 0x38c433e434b91d2 0xb543138dfb0d0a)) (q (w 0x1ec431c870b0696 0xd844a98be9177a 0x2c644b1895910e2 0xc0a08acd1732) (w 0xcf414f88bb12ae 0xe7c17386e9033e 0x38ac4aa419f91fa 0xa7e3748c031886)))))) (q (q (q (q (q (w 0xcf614f87b312a5 0x2ac438f8e5912b1 0x7344ab88231c9a 0x31c19e887103a2) (w 0x23a4374829f12a6 0x113a14fc19f10c6 0x255219ec0c71d16 0x254a1a5cc031c96)) (q (w 0x5044ac834b067a 0x218c474829f12c6 0x67e374819f031a 0x67a14fc0c71c21) (w 0x1a6c4be419f8d56 0x1a146ed867c867b 0x23f40cf833a8697 0x1aac6218e2a833f))) (q (q (w 0x300c2d3433b8dd2 0x1a844aa8a1b110e 0x2bc19d8c6b0dd2 0x67e47e86e9033e) (w 0x106a19dc90d036d 0x27d45aa434d87e6 0xe062f18e5086c3 0x108a1cfc60f0f69)) (q (w 0x12943da860f07ea 0x1a5c43d43a989de 0xffe34b885487e7 0x11da20cc6990ae5) (w 0xea40a942cf859e 0xfc61f88d8a8753 0x12062da85190b6d 0x21d22b9c0c70ec1)))) (q (q (q (w 0x2aac05745a78d32 0xc5c1d9841a8b6b 0x13bc2efc10d020a 0x178c34b89988bc7) (w 0x1ffa355c4d9094a 0x41430786c78d2e 0x178e08684a50bc6 0x1efa365c5851931)) (q (w 0x54c2f186ab0c1e 0x19346fe43a98752 0xde46e4837d0f3e 0xea43be45e38862) (w 0x1aae3ab80ae8753 0x1b8c29083490979 0x122c3f0863e8693 0x270442e4447888e))) (q (q (w 0x14c429c88728917 0x37243f687b4897b 0xd1416e81e314e2 0x14844708e5a8a43) (w 0xbd2290c2dd068a 0x148416e81531676 0x178a290c0af0d2a 0x11de24d84770c1e)) (q (w 0x12a43b480ff03b1 0x2b7c1cf86850922 0xde43cf847706fe 0x158c34c86d10d62) (w 0x1b8c6e4864b0dae 0x2c72a87b4873f 0x2b7c0ae82890416 0x1b44358839f0e62))))) (q (q (w 0x1e7c23b837d0de2 0x372432586d706f2 0x31c25f439f8dc6 0xea41cf447793ea) (w 0xe7e3be852105ce 0x10542f48d4903b1 0x12a44f2821d00ca 0x18a455c89bd0696)) (w 0x37243cf864b073e 0xde4371877d0752 0x10345f3837d06fe 0x34b86fa)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412530502476195242009),(1,16980385985),(3,11073994836),(5,119860593524869),(6,810733705035423879),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,99135754568056224505602065),(14,1139537164662710374),(18,14362329209),(19,116561655931021),(25,8560262142083443753095),(27,119996218156275477900427289),(28,15504023733),(29,9335083936125573103778),(31,89464348038143194538647559),(32,14647043593583743614985),(33,10330415394599735599109),(34,37782326356633687341342740),(37,2109551357672841624852033526038545),(46,7785431311701242953865),(55,1139530566855147724),(56,8191327264454925869188),(62,71334740861516989435453573),(63,633901772974213054940499288148),(64,130302598054029),(65,3726625148993387438105),(66,31435023117832310411698184),(67,8781690634858913194150),(68,61964864567030738534408327),(73,5111711971772587458231506138464396),(75,41376907142754612520412621080069939252),(77,14429437976),(79,7674638256168252850309),(81,4706086069875033720009534223843460),(82,972895731105652807),(84,9445872500154771898583),(85,896314743211597958),(87,1474612),(88,14362935368),(89,75566202618122521378521275),(91,1040449725315408017),(93,436900846605934617),(94,4685909879624235917343),(98,1153049059767722065),(101,14429437982),(103,1031441426146336915),(110,66497856770734982083805324),(118,954862087519273109),(119,115153910974974218081640473),(120,8412688192242479177875),(126,995412629462950021),(137,8043748802220925706402),(139,762636354053312221766629105700),(141,153941627314184),(144,9187451432341888835737),(146,9187455935941516214425),(152,130857387729065),(155,309501029416764667001105973256),(156,64683361083513238974857248),(157,77379554463065167384281233),(158,25691887514808089223266312),(159,68010121102126211715899494),(160,16711983297),(162,125908377215139),(163,1067478469435760772),(164,29319845655362830996938769),(165,136904298897609),(168,9445746396616225120463),(169,1753209),(171,62870636581021727692275848),(177,1265558229099126809),(178,626464157218677831915835392145),(180,70125741290952663082532997),(181,3800484180133484503060),(184,71335183677961894102368397),(185,12987070831176628543513),(187,76473265944715673285705885),(191,7674705809612907577480),(195,186922681524277),(200,127008962560166),(207,16711688264),(209,3394583744670089814024),(213,136904298913993),(214,563003286044024861),(219,11363757328497979400217),(221,1153027618351866013),(223,725163654659670032),(226,8560302678328783478946),(228,1121502420960256153),(229,77380439947315850935247001),(237,876630),(238,4612122914324513988633),(239,2398355975300804935697),(243,139103590490275),(245,11363487112520941248532),(246,89464348029149190027550728),(248,1603336997580382213),(249,1589810803387924505),(250,118210721783970),(256,5829873724570430832665),(257,139102583455768),(258,810742502202318980),(259,972894630655205523),(260,1026915284316102788),(261,1026919682362613892),(262,1026919682631049348),(264,2150190453584585897409895756611588),(265,9445872504002324045969),(266,1121522216464916676),(271,9445746394417000456352),(274,1035932379846656168),(276,3726481016211716120595),(277,517282369375186869726752533728843304239136),(278,37782658542155949306093600),(279,4685968444011913281567),(280,871611341004838065631303827472),(281,108312969494662),(283,257522661590296898781246423072),(293,544759510679549850211432243333),(294,20771337609743357579739415999789916185),(295,15436791934),(296,136903627710633),(297,17614096561584327188257083269163991089),(298,16711852233),(299,38085074311363110877102110),(301,968382232652726404),(303,4464580475937247068192),(306,15089914069593136472110),(308,102266259734690),(309,1261048029985841159),(310,96725429056282854917668884),(311,1711436584655921197),(313,2398355985746635202580),(316,105016045478050),(317,11275280424),(318,9187491979584291397839),(319,9445602249538553487505),(321,851282595832676493),(323,1387155418836803613),(326,32038895664264827327799312),(327,9335092958719869878472),(330,1711436583582441549),(331,4095636594410358407207),(335,4612122914324044054553),(337,38388006945207401125765145),(339,126457260007496),(345,4464440864347389157401),(348,269902968788186869195566759980),(350,127008962699471),(352,1121523316177797284),(356,9335169517714511872120),(358,532374669825094139331352469529),(359,9445777913566272692397),(372,69219231389185426411004063),(375,1013428127752904905),(377,136903627808937),(378,14429487230),(384,10201538584),(387,4095636594410358423596),(388,139104932864215),(389,8781695141208057897161),(390,72241878042672865983471784),(391,1153060607593291949),(393,138555311210687),(394,4624924244112600568747583270486148),(395,118210721759364),(398,11806488233050628382752),(399,1387177408666705956),(400,7140101458947501073167453675315225),(404,19647332235236435579535368),(405,4612140917726900461600),(409,194065949990920),(410,1040457423105220809),(411,1040453574143418569),(412,9187347847901191880864),(413,4612122896730717134873),(414,126458199531606),(416,1139514621721690274),(420,139102986444981),(421,1139516821415600200),(422,70125667467950870096281735),(424,851279847053607069),(425,1153060607593242805),(427,1139514621251829917),(428,864795044384989340),(429,7969952822025367265413),(430,1135012671898681500),(431,1135012671898640540),(432,1878069770600488980),(433,68010194889103605864071327),(440,1387177408263856153),(441,14093884489946221633567),(442,12987079838376688615455),(443,9335169515514951745656),(445,959350843269693468),(448,77379738826909367879925922),(449,105014904504479),(451,7084387491703371907230),(453,70126220906306276918108296),(455,30527775301255134706008105),(461,9445795929614452318384),(464,7121298999746992775313),(467,633883637795466583818462560413),(468,15100485704),(470,262473514794756239832910438404),(471,66525352976425),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(479,1139531664957227170),(482,14905446628855839596585),(483,8560329705974532538537),(486,9445602264933595324561),(490,8080646798916378140820),(492,71335183677961896652873934),(494,954875284611965060),(495,1026932878649892996),(496,1026937276696404100),(497,1026937276964839556),(499,139104932782281),(500,7416460400330923974791),(501,445709195115306919975552450692),(502,3568292112821534112498423335988793390680842272),(504,8523409190731120189636),(505,126454307168284),(508,1044962122311213191),(510,1044962122311327879),(511,126454038732824),(512,1035941177416278150),(513,1035945575865442438),(515,136904567349461),(518,1335417),(519,25692072022796618007052313),(520,31435023117833409923325960),(524,15436791929),(529,8560262142083443769477),(532,31434469571377318393446417),(533,12839492374438441811996),(535,15053020595190753755202),(537,923326993851793540),(539,932334193106534532),(541,71335183677961894102401192),(542,986377388634980484),(543,292768063391211537),(546,479138343962291102634094280808997119688736),(547,32946918298147842523758608),(550,15436791894),(551,1261054628464951321),(552,1207024624592855044),(553,524947030216791854562606645380),(556,16912449639),(558,89464237222577361335427080),(560,2535558721303479567159450793091080),(565,8523368657784785150088),(566,1117012568382709880),(567,1013416031178473632),(569,9445746397714998100125),(570,2398315440155648008200),(571,1878051627853062169),(574,1139548160517742812),(575,1013430876934512785),(576,9445746396066469249184),(581,16912449560),(582,2535563672762438451610998977085456),(583,1878047778421514265),(586,76473265890690621108625570),(588,574473095154568256077478568134),(590,206716306792489),(601,1013430327178879111),(603,1711436584253612092),(605,3088713),(606,954848891298914397),(611,1135030266232430748),(621,139104865665144),(622,15301664868),(623,564567156877952006079993413780),(630,38388006895682650913603616),(635,977365239832690760),(637,1031448024021803144),(643,1117018616032043094),(649,12986944723789791436832),(654,623997649082526971363319152826),(655,29319919473868719998107673),(656,12953002036),(660,9445602264933595340945),(661,30528513220547232219209748),(662,1013428127954018461),(667,12986944719391476154397),(669,9335124485567065891024),(670,9445746394417134297233),(672,8560329707623598956707),(674,1116972980930379903),(687,1139532216055480348),(697,1697903792319922201),(700,11806488200064138469401),(705,12986944720490987782175),(716,207260089524232),(717,12986944728738600443921),(723,117658214146076),(724,623990693146725068796143673369),(727,66196658576715274691739783),(728,9445746396066402181280),(729,9335065933273747808416),(730,1153027618351874100),(733,38388006873149807557607455),(735,38388006895679902000087060),(736,12544258903614410760212),(737,1008926177124515936),(739,13134568225872583925796),(740,4685909879623765975069),(741,122408425186410819356295234),(742,869298643609600052),(743,1715904446934056980),(744,38388006873149805678551069),(748,9298113844446847803421),(751,70125667499476617243410564),(752,136903425990740),(758,29319919473846178935898120),(760,9335065933273479381197),(763,1035937873914699881),(765,16778936483),(777,136904701452441),(783,1153058409174204617),(791,9335183031810787975294),(792,762648444787333532176175505428),(793,1878047777884643353),(794,71636566447463096423882820),(795,9297969744653746610197),(798,37782658519626953905217568),(800,1639378441399271468),(807,1139536612759576738),(809,1135037413527748780),(811,314470321470415540720478142508),(814,1648378493358686257),(818,131407076245678),(819,4686035998006323879967),(825,127008962617545),(828,136353804714048),(831,136904701649112),(836,138555177050236),(840,1121523315238051993),(850,75264081897717705106325636),(851,7969952822025367298181),(853,117110941655092),(859,138555311210682),(862,8301827554674377605256),(865,1607853793696514108),(867,1035908187637710969),(868,8523427206229543993549),(869,9445746396616426447049),(874,1139548160719028412),(879,75263823593770421912248452),(882,963857191877648518),(885,66196547657539709675143308),(887,69218862422775455957721223),(889,30527332484806378459922440),(890,49183545467200383874201322732220628996),(891,14093884489946423107615),(892,563000535318700052),(893,14352044306644888551455),(894,1860056472475123774),(895,1823994134176776196),(896,1477236208014221353),(897,9924825742699498405954),(898,9335043405928150999180),(899,1040437078246555688),(900,3514653),(901,3547445),(902,66498668594094765320601652),(903,229254349103172),(904,38386973855492673059938324),(905,3350797),(906,238046415101972),(907,2535551293664313977727450777919519),(908,38387453479834795660148768),(909,127558852821167),(912,89464237222577360865640473),(914,3514649),(915,3547417),(916,16711876801),(917,1121515609998917656),(918,574469468155734966458572357768),(919,3547421),(920,633901773380077451713015414940),(921,3547423),(922,990910129817288852),(923,11806208974137992618001),(924,990910679572848773),(926,136904768675993),(927,3481897),(929,3547433),(930,1769972931565568044),(931,1044931881915957381),(932,1783483730447679532),(933,9335169515514481582200),(934,8302007727800557142149),(935,1842030525603495980),(938,9150553404306864218175),(940,229252201357332),(941,972895731307806868),(945,3394583752916427022344),(946,139101174407316),(947,118211727753246),(948,981902380337037398),(949,8302030241949530955840),(950,1121523312151003272),(951,17181909161),(952,70124744955084256545333381),(957,3547457),(958,13422764104),(959,1153027620096835759),(960,14228070484),(961,12987079838376688607257),(962,4464580457792821952520),(963,8449599695888791535749),(965,15436071033),(966,3481929),(967,3514697),(968,1261061226876837905),(969,2515281262251981731506388558430236),(970,14942340130748496445506),(971,14610298737421724516418),(972,8301823051074750234764),(973,3252585),(974,9187478468785342161058),(975,106115355779234),(976,31433584114150981922660360),(977,1950098773577564185),(978,3318097),(979,3318109),(980,1387177409069359124),(981,4612140932572992053308),(983,3514709),(985,68725181423645),(986,1884281),(987,1697897194444816409),(988,954848886466486293),(989,1157563659410440288),(992,2555846082063747991168796903096350),(993,1026900988382969956),(994,1335320),(997,3514721),(998,900800198816596040),(1000,3416421),(1001,3449189),(1002,37782658488106155097006109),(1003,66498779337617298539855896),(1005,954843394345042004),(1006,10330505466592283009044),(1007,864771401797632064),(1010,1134993975838253151),(1011,1134987379439861884),(1013,1589840494832894014),(1014,127006345150639),(1015,80273342496894),(1017,118210922348574),(1018,968391031363510434),(1019,106114751381520),(1022,963850593599782998),(1023,1035908187637710950),(1024,136904768659609),(1025,65894427067769522454855813),(1026,562996686692261908),(1032,684627416702812184),(1038,1026924081281597608),(1039,1121523312956350597),(1040,4612100385331193577503),(1047,4706086071084070274140598082797721),(1048,7969961829225025052831),(1054,954875284611965093),(1057,117110136406169),(1059,139103724937380),(1060,1008886589873487968),(1067,38386083297572125686231992514846589076),(1068,117658348363806),(1073,16711688361),(1076,4464440851152645595144),(1078,8560226109437931724809),(1079,136353804181624),(1086,711647910324084761),(1087,959356339216719933),(1091,136904298913985),(1094,16644751480),(1095,8301899612812734611484),(1097,711649014467035166),(1104,80273342496889),(1108,1139538264174731440),(1109,127007083225174),(1110,1139534415213011092),(1111,123159664648288),(1112,139101979811997),(1114,5608413749481610649624),(1115,1387164214124421140),(1116,815235655193903188),(1118,9150598491986426708088),(1120,138553901179004),(1122,1031442526463713481),(1124,8523287574297177202836),(1125,138552827412601),(1126,1139547610493493464),(1128,67102393593621030745907342),(1129,1139534415615606868),(1130,1445711009750097961),(1131,1040457422434017446),(1133,16712007873),(1135,10330361346455935025169),(1137,136349240836228),(1139,1134992872366907445),(1146,13134568226422340100169),(1151,8449581680390435315848),(1154,4706086068968265568331064403099785),(1157,623986764248667421680668450836),(1159,4464440867097980248089),(1160,77380550686333686760734917),(1162,1711436585125814325),(1163,136902688120985),(1170,1873515038850056200),(1171,2109610781212689651809977171755033),(1176,1878056573977665577),(1178,1117012568181407864),(1180,1878060425221546020),(1181,4464580475937247166496),(1183,1026930674659663941),(1185,116010624778388),(1186,1031442526463664276),(1188,1116972980930379896),(1190,1026930674659958889),(1192,1031448024424554697),(1199,126458065313876),(1208,1116972980930379879),(1215,2576128492272046993798201755557932),(1216,140754200223897),(1222,623997043918618371249631985827),(1223,10268737622),(1229,127008962273404),(1234,1139534415682314385),(1239,2150098845719447346883892655210500),(1242,250091696365773224897927086088),(1247,240188780772654411993527296020),(1248,16912687228),(1249,8194885799887723414043628885344281),(1250,127008962633926),(1251,9335011874131408052381),(1252,1387155418501259289),(1253,76472675527316920062967965),(1254,3416445),(1255,1139540463198052540),(1256,4612172460519766851616),(1257,1139534415213011140),(1258,990910679572783251),(1259,136904567431383),(1260,38388006895682649101434911),(1261,626467785877943291241995747504),(1263,7969952822025367494789),(1264,10330469437794794242065),(1265,1387144422915022873),(1267,106390084249001693230407705),(1268,1121523315238101158),(1269,1711436583985127484),(1271,38387453493361538668937248),(1272,139103657705574),(1274,3416405),(1276,1139538264443338948),(1277,8707894651363880632489),(1278,1044962122311188649),(1279,117660630114368),(1280,1445708813008764960),(1281,102266460979345),(1282,30528513130475239671799816),(1283,3449173),(1284,77379554463061318959358109),(1285,1445688469291827220),(1288,125906229338245),(1290,7969952819276588228756),(1291,1153060608197492924),(1292,262470492037476332793191841836),(1294,103366241001619),(1295,117110606307475),(1296,2398355985748044578848),(1297,382838957232357401),(1299,1153060607526084765),(1300,2031703),(1301,6973162027924997742600),(1302,9335025395928627650708),(1304,12617949332),(1305,105015844151461),(1306,3416373),(1307,1153060607593390268),(1308,1153060606586618013),(1310,1535774206540029981),(1311,382843355278901268),(1312,1607840598483181641),(1313,1071984270166769833),(1314,70126147164364328548991125),(1316,9150553404306864480351),(1318,16644751446),(1320,1040442026653720711),(1321,8781695137908314874032),(1325,106390084249006641368277023),(1326,209460992057364),(1327,563000534983155732),(1328,563003283292266516),(1329,563003283292266521),(1330,169882935853116),(1331,4612100382582011887636),(1332,117661972291668),(1334,4686035998005518393373),(1335,435603969741889489191269949444902269493308),(1337,76169411045732989051043988),(1338,138552827437180),(1339,4612100385331395133472),(1340,1337602078234935316),(1341,871608923411475771952847912968),(1342,8560320698775009566884),(1343,1017933926738911410),(1344,9150490359409638965264),(1345,136904768659657),(1346,10201260056),(1347,139104932921560),(1348,544758907139085310978716827701),(1349,1121517267924459668),(1350,711652310518341665),(1352,8449599696438547423365),(1354,11806488217657465503775),(1355,1139547608681193629),(1356,900803498021822473),(1357,136354877923448),(1359,3449129),(1361,117657945759768),(1362,1531292598487195668),(1363,229256563753020),(1364,4612122918174146920480),(1366,12148048020),(1367,12581147876616525348872),(1368,17181909221),(1369,1139531116677685405),(1370,13134550210372281212969),(1371,10330415389651463372805),(1373,1139534415213011077),(1374,124259512541371),(1375,139100368904339),(1376,139100368904325),(1377,436895897461628957),(1379,140754200305879),(1380,4612100396326914105397),(1381,103366240837765),(1385,1134976381840236629),(1386,2398355985748044546068),(1387,4612122919274463854624),(1389,1153058409375523029),(1390,8560262138234951311495),(1391,139101174251680),(1392,2150128559605231334346751075393563),(1393,62870636653085369849487502),(1396,1531279404817883209),(1397,567506885604466773),(1399,574473397570256365454703108116),(1400,4612100396326712680473),(1401,58033088484009311853781017),(1402,169880721203220),(1403,4612172460519162552345),(1405,4612122914324849532953),(1406,3726656680787848798228),(1407,1153027620096680081),(1408,14362329191),(1409,138552894587004),(1410,208923115102300),(1412,208919893876828),(1413,1261061224729354257),(1417,14362869824),(1418,1531305793096949828),(1419,12617949348),(1421,1387155418031357977),(1422,12987070831177568526368),(1425,475423382946137693177195593753),(1427,16711999713),(1429,141303955308668),(1430,9335065910730000933012),(1431,1261083214357930004),(1432,1139538264443338916),(1433,229254349103124),(1434,18135842811238431282331656),(1435,12130544221903226470881691335905116169),(1437,103366241173637),(1438,7379454324941129851014),(1439,99517749108884),(1440,105565935476894),(1443,29319845686869884097691656),(1444,77380587552798587014054061),(1445,102767402575407293557022740),(1447,1044962122512515238),(1448,864776896871931929),(1450,1531292599292960788),(1451,16711868617),(1452,16912449623),(1453,16913186940),(1455,136904768676053),(1456,3449113),(1457,2629913),(1458,176473763946516),(1459,154487558414356),(1460,74960817064825511073480744),(1461,1126006022332702874),(1462,117658348617861),(1463,11275001896),(1464,14227791956),(1466,127005539819679),(1469,4612122919273993863188),(1470,140754200207561),(1471,3136252754899148898312),(1472,9335174023512558469308),(1473,1261048030589878297),(1474,544750442628953971534915158044),(1475,9298023809294114586780),(1477,12617949317),(1478,16711950551),(1479,1013430327178879174),(1481,136353871331448),(1486,299484210213223333887750577621363996172296),(1487,136904567357641),(1488,136904567431369),(1489,16711950489),(1490,7969916788280344584325),(1493,8560302678878136598664),(1494,16711950537),(1495,136904701567177),(1496,136904768757976),(1498,3481957),(1505,9445746394417134690464),(1508,66498484090639526938181777),(1509,136904701681880),(1511,7969952822025031950489),(1513,99135754491495030840434705),(1518,8301827554674377588872),(1519,136904298922177),(1520,8523409190730717511816),(1521,12752167047),(1523,1139516821281816738),(1526,125907840344228),(1527,9298194926832661831741),(1528,136904768676041),(1529,123314344747336099095494722),(1530,7674633752569565028492),(1531,7859128224801036189853),(1532,11806353092076257017881),(1533,102762421323924269040902169),(1534,1265562078530797588),(1537,140754200223957),(1541,12986944727639021322271),(1542,139104932864153),(1543,1153060609606852828),(1544,940904556003774102237438550069),(1545,11806479192865621934111),(1546,136353871233054),(1547,9445777926760882086064),(1548,12987079838376621940768),(1549,106115690905630),(1550,12986944727088862855199),(1552,3579091739247865233428),(1554,16980582616),(1558,7969808679346279424133),(1559,16711999704),(1563,972865490711117959),(1564,1139528917520589001),(1565,8117540287063797440645),(1566,9150589481488032718968),(1567,8412530547011919970436),(1569,17181909223),(1570,62871559003799854209179781),(1571,9187550532977523703905),(1572,129757876101284),(1573,1535784654316535844),(1574,1121526065091354820),(1575,118210385412126),(1577,139101174407332),(1579,12987070831176964505632),(1581,138553901154425),(1582,52896666541324006669254792),(1583,990910129817329812),(1584,6678478045741919027240),(1585,16980582629),(1587,140754200355045),(1588,1117010915759259768),(1590,16980582569),(1592,136904567349449),(1595,42540001948714023081895227262575886512),(1596,1031423832416821381),(1598,262470492148165809933201719312),(1599,12544240884268099248148),(1600,1126026915805282482),(1601,270245116848054292),(1602,16912449657),(1603,990910679573217413),(1607,12986944727637813633041),(1608,1878056576125411401),(1610,12544222866020157857817),(1611,77380587570814634992042148),(1612,9445746397716005183689),(1614,127006345175209),(1615,8117540287063193264261),(1618,141295700901952),(1624,9445872506201683009693),(1626,8449581680390569533588),(1627,70126220946839223790018693),(1629,15436611648),(1631,1607818055877165076),(1635,237502900961340),(1636,12986944727638753157151),(1637,13134545706772720951337),(1641,136904768757975),(1644,77380587521269540660175005),(1645,139104932593728),(1646,1139541011276013700),(1648,1139528917520195737),(1649,8560262141533687939208),(1651,1153060606586363965),(1652,70126220906298579530875015),(1654,11806488200064943775769),(1655,8449599694788474871961),(1657,1139536614907412668),(1661,8781695141207319584934),(1663,1387177409069359140),(1665,9187469458837173674137),(1666,7563957791726800871560),(1669,11806353092076257116189),(1671,75264118773201901591314632),(1672,9335083944373252595860),(1673,70126147096801536703266948),(1675,140754200207513),(1678,16711950549),(1680,136903493427353),(1681,16980582631),(1682,136904567234713),(1683,98967322140813),(1685,96718677692073663508422681),(1686,65289853509024612403519621),(1689,136904567349401),(1691,887308094182588581),(1692,8707903660211597377704),(1693,136354877866071),(1696,1139540462862344349),(1697,1878069770600489028),(1698,16644882519),(1701,126454306889756),(1702,136904701550745),(1705,117658348167263),(1706,10604191774),(1709,11363649245956354154516),(1710,15033376864),(1711,123159664599136),(1713,67103020836979225140650138),(1714,1013429776952729733),(1716,1261043631872221192),(1718,136904567357609),(1720,14905541226988472623148),(1723,1153058409375604951),(1725,17614238560735380151424580822902341649),(1726,626466576952128180762808254664),(1727,15385147562959034818633),(1732,93091014645392451370721300),(1734,8523368653936024666308),(1735,1139536614907257008),(1737,9335079443514820132892),(1740,1556643),(1742,129757876101316),(1743,626467786025566774630070681732),(1745,9335065933273747415185),(1748,1139534415614607388),(1750,6641539518845151330325),(1751,14905446628856040955950),(1752,8264952076524132671509),(1753,5756032705080064180249),(1754,58035486812987758201766036),(1755,810733705034899477),(1756,8412399899736201928725),(1757,810733705035423876),(1758,125906699329705),(1762,6678405983748827086872),(1763,77380587377136757714043042),(1764,106115691282594),(1765,702630817612669013),(1768,123155973701728),(1770,123708011462813),(1772,30527775260712291088408584),(1774,11806488200064071442464),(1775,10939957300),(1776,136350113235064),(1777,9187519004480456163497),(1778,9150287705672744869909),(1779,1035908187637710935),(1780,702645113209921557),(1781,716158111652544540),(1782,562996687027806228),(1783,80273342496855),(1784,10671390846),(1785,16711950505),(1786,15436070999),(1787,116558702747783),(1788,136904701681799),(1791,1044962122311000230),(1793,9445795929614452129967),(1796,136904298537113),(1798,9335119960524209856674),(1800,4612122914322634711060),(1801,8449599694789079015577),(1802,136904298733721),(1803,65894242622850078675615876),(1804,574473699433001609407595872390),(1805,15033172055),(1806,109412279795844),(1807,9482702941752342659205),(1810,9445795942808457650352),(1811,68010231796101449700802584),(1812,126454441107486),(1814,5756068766866458976280),(1817,562996686222499865),(1818,9445872497402972487837),(1819,141304223694912),(1820,10330505479785952739345),(1822,9445602263833278513314),(1825,3726625148993387438100),(1827,99135754568056224505733137),(1828,136904834859108),(1829,2072663),(1830,10330613552982870097937),(1833,1153060607593504956),(1834,1153048512093036720),(1835,8560320698774204096645),(1837,869292596161462434),(1839,89464347903048400192700433),(1840,981897982156275784),(1841,74961259836229473207877752),(1842,5192923327529889717900547305373858),(1844,9445872513898667016349),(1845,702645111263600673),(1847,8264843959344669401113),(1849,1139540462795194525),(1852,9335183032362355490978),(1853,27808430090378922017587208),(1855,240188780329932567419241570324),(1859,124809201172684),(1860,1153060608063275196),(1861,1265567024185417748),(1862,30528070408617470642561044),(1865,1139529467276009619),(1866,9445777927860393476271),(1868,70126147164368727669645445),(1869,4464440851152645595156),(1871,122105418783588687511167017),(1872,68007944125088694094856325),(1874,1040457422299799716),(1877,38385793119739175386734612),(1879,70126220694607953212260484),(1881,1026935627428962436),(1882,136904701550793),(1883,127006345150599),(1884,1031444175731146949),(1885,9445872503453373489309),(1886,1261048032200433681),(1887,1000352270494106844473351020576),(1888,8449568167941815607444),(1889,1387212595857367081),(1891,1139531116745236676),(1893,22065110055969149971275796),(1894,9335092958717722132648),(1897,9150485859658302169097),(1898,1950114168015593513),(1899,9445872507300859060397),(1901,9445872513898264404125),(1902,10330505479787026571289),(1905,1008921229388414992),(1906,1071984270166769799),(1910,119860794826885),(1911,122406174444903459155230726),(1912,15435874391),(1916,139104932782233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756114 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17921bcc0ff02a5 0xfd436b8e890cda 0x5ec0ec810f02aa 0xb8c5b580ad1d6e) (w 0x2b7c1d182d90f3e 0x43e1bc860f0dc6 0x39e416786950c5d 0xea43da860f021e)) (q (w 0x43e3be86e30696 0x5f401a84a90121 0x88472a82a90d06 0x1b8c56f860f0cc2) (w 0xd2c3be87b50586 0x246206810f17ce 0x39fa087c5cf1229 0x37741f68a190906))) (q (q (w 0xc6c4e441558366 0x144c60c815502f7 0x28d43bc87cf03d6 0x47c38f87250e4e) (w 0x55602681b3018e 0x5f66ee8daf1d7d 0x5544ba84eb14e9 0x2d6a0f5c9b11296)) (q (w 0x2d6a154c96309ea 0x181c2dc83f904b6 0xff44c2425b9336 0x153c4ea82330d3a) (w 0x554441897507b2 0x197c02681eb08ea 0x7a44dd89b11296 0x1754016825b12c6)))) (q (q (q (w 0x311c63386690ba6 0xe405786070b72 0x13e45ad415591f2 0xf1c6b641eb8d5a) (w 0x19c40f5885d02aa 0x16e43038c4718ce 0x96e33883c682ab 0xb0e2dc86070ede)) (q (w 0x225c0d684c91709 0x29c08080ad1aa6 0x199c6fc83b1020a 0x34e40b8802d000e) (w 0xb0c33485d30baa 0x2bec30385b9188e 0x2b66338039015e 0x2b445f84eb0a81))) (q (q (w 0xe4057860715f6 0xb3e2818a84815b 0xb3c1a5c5e11099 0x37444242cf8e56) (w 0x116c664869d114e 0xb46a183dd0f8e 0x175469c81710772 0x349463386690ba6)) (q (w 0x12e42dc8607188e 0x14c452f80b50f66 0x2a1401c80af064e 0x5c6085883a81bb) (w 0x2bc42f884f0cce 0x2b401c82cf01ba 0x181c2dc8c470586 0x6041f5439f82aa))))) (q (q (q (q (w 0x10ec5718899005a 0x209c0df85d30baa 0x524334866f0cce 0x319c4c3887511da) (w 0x3741cf84f909ee 0x14c43d98a5f016a 0xb0c18680ad059e 0x16e43038c470d42)) (q (w 0xe40578155064e 0x2172056c6070d5a 0x318c05640dd83d6 0x31b47668b80815b) (w 0x12d464041498072 0x16e41fe823305ca 0x10d435b89ff0c0e 0x10ec01683dd04ba))) (q (q (w 0x319c33485d30baa 0x16e44968607188e 0x5260a081490072 0x27fa0aac2c31ad9) (w 0x5245e5892d09d6 0x181c2dc8c4702aa 0x27fa0a4c141015a 0x504496814918e2)) (q (w 0x13c405440ad815a 0x1a244c941498dba 0x6fe70d89788303 0x22ba0f5c4fd09d6) (w 0xbc46d8825d89f2 0xc9c48a880d0e16 0x2bc48f899512d2 0x1a7476e885e8587)))) (q (q (q (w 0x2dbc3af87250162 0xa8c4c340b199fe 0x43a058c0b1109e 0xc9c05888971b5a) (w 0x2712058cb13015e 0x24c3b585a51ac6 0x1ecc435888f026a 0x4d60b680af1236)) (q (w 0x2344005847b1389 0x1ad405942a38a96 0x1694151835d0ad6 0x2ce01c85b90b56) (w 0x2bc1938db7021d 0xa8e0de8092821f 0x23ac4a9804d08e9 0xa8c0878873109a))) (q (q (w 0x2c41c181350166 0xb0c282850909e2 0x7a4693802904d2 0x85431c864703c2) (w 0x2bc62682c10d4a 0x181c38d81410072 0x7ac63181810b72 0x2ce5b889668163)) (q (w 0x2c9c4bc8b271c35 0x29143238092821f 0x2cf422940938baa 0x24c69b802d04ee) (w 0x1cdc08f8829031a 0x1d6402687730e3e 0x21446d88957004e 0x43c69983fd09ea)))))) (q (q (q (q (q (w 0x1ecc43b8ac90a46 0x23bc48f8969064e 0x7ac05883b9164e 0x50401c80af0c0e) (w 0x9e63181810b72 0x191c2e981f50ba9 0x170a049c5b90c0e 0x9a432282e314fe)) (q (w 0xe415e80930876 0x231c2dc86070e36 0x265445780270cfe 0x9e05680270cfe) (w 0x9e01381550261 0x1a3c4fe84e11bc5 0x1854356821d060a 0x2b65b28bf88127))) (q (q (w 0x16da058c1ef1271 0x2e1c40e410f8942 0x4c65f181071682 0x336209ac4fd17bd) (w 0x392c43a41558b12 0x246c041891883d7 0xdf43f641f59242 0x9de2b18a8a842b)) (q (w 0xa8e438808310f1 0x13428f80a50821 0x15fc5008a94814b 0xb0e00080ae8583) (w 0xe3a167c5c910e1 0x2122172c31b06d2 0x20a456e84a90846 0xbc451a87730e6e)))) (q (q (q (w 0x13d40c08105064e 0x31c4ab83e707ea 0xc360f7860d0106 0x1834186873d10a1) (w 0x33b4085889a861b 0x24c41c7c77306bb 0xc9c4ca880110a2 0x13ac5438adb0f76)) (q (w 0x9c4c4830d12d2 0x282c39b430d8c1a 0xc340df439f818e 0x247c3748c42861b) (w 0x18cc1c7430d861a 0x2d7c4b4869110a2 0x6044ca83270c1a 0xc3447781bf18da))) (q (q (w 0x6fc431891e837f 0x179a0dfc30d11de 0x387212dc21d04b6 0x9e45218a31014e) (w 0x22ba186cc9d0ce2 0x91401883b7020a 0x87440f825b061a 0x1aa44ca86ad118e)) (q (w 0x55c414438f8c1a 0xd42f581df0cde 0xdbc11181310062 0x226c4248e1d10a2) (w 0x374405a80a70246 0xb744638027187e 0x247c4ca86ad1a46 0x23bc30686a90dd2))))) (q (q (q (q (w 0x48e0df80af071e 0x21dc4b4853f0089 0x36c07080e710a2 0x42c4574045816a) (w 0x694139836f1136 0x17fc02687a082af 0x3044b48a8312ae 0x21420abc1a502ae)) (q (w 0xc14107815704ba 0x2654356887714e6 0x183435486e9123e 0xc641c788ef1a46) (w 0x55e55681e905ba 0xd4411089e9115d 0x2e2c18c804502ae 0x1ba448f88c70246))) (q (q (w 0x1eec4ca80271312 0x2bc691860d0d52 0x38747724123837e 0x231c61f80a71092) (w 0xd440ab422185ba 0xc6413c80450fda 0x48c33882211716 0x1ba43dd891f071e)) (q (w 0x2bc16e86a91a46 0x9c4638989037e 0xa8c41c40458c1a 0x55e0fa88448247) (w 0x217a0dfc36f0095 0x1ff20fac9650106 0x55c47242218d3a 0x116593804482af)))) (q (q (q (w 0x2454291863914dd 0x1c2c3b9880d0d82 0x88e19384a5146a 0x16da12ec1991d55) (w 0x3bb2139c4811c4e 0xe3e2118c870a32 0x37742228a7b0b95 0x1340d9846102fa)) (q (w 0x25dc3338896878f 0xfae0d98a0487bb 0xfb619389310e3d 0x17fc135c26b0de9) (w 0x28d418f43f9809a 0x197c1fd85ea8823 0x30fc5ba8b6c87f7 0x108e16e80e517ee))) (q (q (w 0x1ba43068b5f13fd 0x136428744359886 0x55c05780010d5a 0x16443068027086a) (w 0x44462186e9008a 0x1ab20abc227080a 0x1142c8860d0a1e 0x3abc70f8a428877)) (q (w 0x414356810d09c2 0x239438384350876 0x22cc306840502ae 0x55e0888c430dd2) (w 0x55c48c8baf13fd 0x24720abcc430dd2 0x55c422869d0e7a 0x55e62186e90c1a))))))) (q (q (q (q (q (q (w 0x226221ac60d0e79 0x14c407b8d530e2e 0x255421a804502ae 0x114e013843512f6) (w 0xb0a21dc4b90875 0x22d43d5445b95f6 0x14c4013845b021a 0x42c4454475808a)) (q (w 0x3184433447b93b2 0x11ec18c832d05f2 0x2c8c0d982dd021a 0x310c37484751082) (w 0x11d6022853102ae 0x1ab408683b704b5 0x414621860d103e 0x199c57d817084b7))) (q (q (w 0x55c022825b015e 0x23c422d885282e3 0x10ec0b8847508f7 0x9c022815708a6) (w 0x212c22d88e888eb 0x114c21d817108ea 0x5c60ab8045004e 0x18344aa8b5f12a5)) (q (w 0x1c041fc443b82e2 0x7bc38f873b0f12 0x1f2c3bb83c688a7 0xfe43a0873f0f1e) (w 0x1f4418f8ab507da 0x2e40618453146a 0x6cc2ff81ef166a 0x25aa1e3c327009a)))) (q (q (q (w 0x405783c716be 0x76c30680270bba 0xfe6022815702e2 0x18341fc8b5f11d5) (w 0x2d7c1a543f982e2 0x10ec0b8860d07f2 0x23b41e382c287f3 0x17741fc897b109e)) (q (w 0x76c0ab8045004e 0x232453943c78876 0xc475780d5012e 0x230c059830d048a) (w 0x207c64e825b0d5a 0x11430680af05ba 0x87462186e90db6 0x24c3b88eae812f))) (q (q (w 0x230c44c8101020e 0x1d9a059c21d0c1a 0x25c33380b316be 0x5c40ab80450c1a) (w 0xf1c6a685e0812f 0x25d204bc171012e 0x4057808316be 0x2174013899f0c1a)) (q (w 0x1b6c4b18985086a 0x1d1a000c0451886 0x31c757890b0556 0x4140578975021a) (w 0x23e410e825b16be 0x261421a885d0002 0x1b6c306809711ba 0x634e81571886))))) (q (q (q (q (w 0x116c3fe881f11d9 0x259c4278101020e 0x9c0d685771aa6 0x3ad45ad8157008a) (w 0x25e62186db0002 0x1a743fe80e110e9 0x2a3458e40b3814e 0x202c3e58b751aa6)) (q (w 0x39ac276887482e3 0xc64360817106a2 0xb7417382f91bbe 0x2a3461041718a62) (w 0x2d405981071aa6 0x25c534853102e2 0x2ebc75a861316b6 0x55c62186db008a))) (q (q (w 0x13dc35640978002 0x2bec34e86a1109e 0x2032059cb5b14d2 0x11ec36088411daa) (w 0x9c193853115f6 0x55c21a84d9008a 0x11ac254883482e3 0x23e41f5803d008e)) (q (w 0x9c0b8899f01ba 0x310c36d80450c1a 0x2bc000825109ea 0x1d9a06ec157012e) (w 0x3744ba81718cce 0x1b6c022860d0166 0x420281571886 0x475a8097015e)))) (q (q (q (w 0x2bc12d88fa8003 0x1140138afb08b6 0x1ba4000892d1656 0x229a04bc4d91886) (w 0x27d43e38cc901ee 0x261c4b28aeb15d2 0x353421a850b0bc2 0x24b401389a1008a)) (q (w 0x310c61786e90002 0x2d442b8de88167 0x25c05782dd1c22 0x9c59588e115f6) (w 0x24b411380450366 0x4059885f0dd2 0x131438640dd9886 0x2ab409884cd0996))) (q (q (w 0x1b6c01382e70846 0x89c05988e10dd2 0x3744bb84eb000e 0x4c66178c430002) (w 0xab4229841104ad 0x34ac1cb8ab71ad2 0x8a446a83ed08c2 0x4c4057832703de)) (q (w 0x13fc4b2804d0bfe 0x26cc2ee80dd12ee 0x30bc01389a11656 0x24b4059885f0366) (w 0x11462186e90002 0xe0c5b68068804f 0x24c16582d70062 0x13fc275823f0eda)))))) (q (q (q (q (q (w 0x18344708977000e 0x23ec10e80b3185e 0x37a2034c001004e 0x2dec37284171192) (w 0xc346a98a51048a 0x143c057881f1be2 0x1a425c8afb012e 0x6cc01388fb043a)) (q (w 0x24b461780b310be 0x1ba400088e11656 0x183402285911886 0x392c5aa8b588003) (w 0x1161428652804f 0x1a602d80510fdd 0x24e25684eb099d 0xf5204bcc910f11))) (q (q (w 0x68416040b3895e 0x4c60058e1681bb 0x30ec07387391285 0x43e0e7810e82af) (w 0x2fe2098c0110261 0x1fac2cf42298ef6 0x95e32d89ee84a3 0xc6c56a425b8906)) (q (w 0xb063738222850b 0x38e2186c19f1231 0x1afa1e3c0c70e3e 0xf5605f833114ba) (w 0xfae44e858912f5 0xfb64ad869b12c9 0xdc61988a6506e1 0x36ca1fcc00112bd)))) (q (q (q (w 0x1a6c4914411834a 0x2d62211c001082f 0x43a21ace4b154a 0xd1c057410f8ab6) (w 0x23cc34d88fa868f 0x125c24a443b8002 0x116e75c84ce88a7 0x2ba177c4ad05dd)) (q (w 0x9ec47b44619676 0x183c67d427b8876 0x28404f806a8877 0xf5c37584de88d7) (w 0x3f403a87350f0e 0x12dc11544758372 0x14041e7882e8457 0x120629680ae88f7))) (q (q (w 0x17c2072c0e5015d 0x35c0574495893e 0xb8617080ae81af 0x262250c52715ad) (w 0x2ba04cc18b04f2 0x1b8c187418b9716 0x69405f826c861f 0x1ec5fa8356896b)) (q (w 0x331c397814e896f 0xbdc05744c58a7e 0xbee17d80ae85ef 0x2ba17cc2f9015d) (w 0x37c0574345868a 0xbf617e80ae81bf 0x3a217fc2ff015d 0x38405740e985ce))))) (q (q (q (q (w 0x34606880ae81c3 0x2ba066c0cd015d 0x36c05740d581aa 0x39e07380ae81b7) (w 0x2ba0fdc1fb015d 0xb7c05742dd85ba 0xcfe19f80ae85bf 0x8120fec1fd015d)) (q (w 0xb9c105420585ce 0x836173820c8417 0x2ba1aac355015d 0x2b0405744c9962e) (w 0xd461a880ae8997 0x2ba26fcaad015d 0x2f3c05744e19596 0x13de59f80ae89db))) (q (q (w 0x2ba1a0c341015d 0x314c05744fd8eca 0x141654b80ae8a07 0x2ba078c0f1015d) (w 0x2f8c057450b93be 0x150667780ae8a5b 0x2ba2a5cc79015d 0xb9c689455b9172)) (q (w 0x15de51380ae8ad7 0x3b22d2cc2d015d 0x284405740ed85ce 0xd6617383588b57) (w 0x36c22e7cb2d015d 0xb9c6db45dd85ce 0x17966e280ae8bc7 0x2ba2f3cdb5015d)))) (q (q (q (w 0x36f40574607943a 0x11be23780ae8c1b 0x2ba309c2e71b3d 0x395c0574615957e) (w 0xd4e1a980ae8c5f 0xb3231fc2e70d49 0xb9c6dd42cd85ce 0x197e61f80ae8ca7)) (q (w 0x2ba103c207015d 0xb9c18a4669943e 0xe601c80ae862b 0x16ba31bc2e70c6d) (w 0xb9c00645af85ce 0x19b61738904801b 0x2ba337c843015d 0x48405745078a0e))) (q (q (w 0xce619c80ae8243 0x28a1a4c349015d 0x49405740a385ce 0x2be0ab80ae824b) (w 0x25b20abc2e708f5 0x1ff2173c9730002 0x3a6a23dc1070202 0x13bc1c54671831e)) (q (w 0x139c256845a8717 0x19fe3ee896088b7 0x1712348cc9f1cc5 0x97442d45c58d86) (w 0x321a352c9b91146 0x151235ac4ad09de 0x43435a87ef0356 0x1a5c09f46b5820a)))))))) (q (q (q (q (q (q (q (w 0x154c0d582ef117a 0x44a09fc6b50a8e 0x11ca177c5490ab2 0x33744e94473837a) (w 0x1ad609f89cf1576 0x220235bce4b16b1 0xe469d45a78b4e 0x74e0e9846e8d7f)) (q (w 0x216a0cac19506e9 0x29b44dc437581fe 0x1b46255846a8d87 0x1b965e182c90b6d) (w 0xf2c322861b0ba5 0x1916000844c8797 0x2932222c5cb0889 0x1bae34d897d0002))) (q (q (w 0xcf20b4c61b02d1 0x1bd64c186f18002 0x12241de809717a5 0x1bae3758986812f) (w 0x261a090c1250241 0x1a8428341258dea 0x3647604507824a 0x17428088fe8e03)) (q (w 0x55a383c0cf028a 0x124409841578c36 0x12bc383870d88aa 0x4c20abc157019e) (w 0x27ec210845708e2 0x1a3428083cf0c46 0x33c0a2805d095e 0x150202ec1570e0e)))) (q (q (q (w 0x12bc383805d0e1a 0x1824674405d819e 0x106c02983b282af 0x19431f4457884a) (w 0xecc4a483b70842 0xf3c27680cf028a 0x186c280805d06b6 0x34946a281248a83)) (q (w 0x14c0ab842107ee 0xf3c280861b0a82 0x10841fb84188a83 0x150430d805302ae) (w 0x184a029c3cf0a02 0xedc210856900ca 0x129402983b3087a 0xd6c30d845708aa))) (q (q (w 0x17427687011c26 0xf3c0a280cf0a02 0x3a1c32183d880a7 0x298c427405d8ad2) (w 0x194a032c875130a 0x1742578cb5003e 0x106c22a84a50922 0x186c02983cf0842)) (q (w 0x32d40558c80819f 0x19cc2b484af0a36 0x2ae26384031d4a 0x55e0298a6307fd) (w 0xf3c61c8ec700b9 0x316c1adc8c50c36 0x16441fa83f302ae 0x190c6ce841882af))))) (q (q (q (q (w 0xf3c34c815700ca 0x357a032c0cf00a6 0x2ac06741578aaa 0x1062055c06502ae) (w 0x25441e7876907e2 0x2ae05585530d32 0x17c00f866d1969 0x1a5c4c54157879e)) (q (w 0x194055813f07ea 0xf544404065819e 0x19d456d885b136e 0xa421285db0c72) (w 0x186c02983cf003e 0x298c44040ab928a 0x1b7c42d89b71322 0x251402981450156))) (q (q (w 0x7a419d40ab827e 0xd6c28c856917da 0x26dc4408991027e 0xd6c0558b9f10b6) (w 0x2ae0328053027e 0x19605580651119 0x131c32186db0cf5 0x100c20a84790296)) (q (w 0x2ac03280011c32 0x19630d83cf019e 0x1541e584fb0ad1 0x32d468880a30d1a) (w 0x194002800d0b5e 0x1630d8053079e 0x1a342588e9901d1 0xf3c00284cf09ae)))) (q (q (q (w 0x42002c61b00a6 0xed41e5805519c6 0x275434684af0ad6 0xf3c0a284cf1522) (w 0x1bba006c0050c36 0x4c42b583b50922 0x186c1e781450962 0x44248834c80cb)) (q (w 0x2ae36389488147 0x19c11d8b7d0bd6 0x174c254866b0cea 0xedc210841b14fa) (w 0x19465a80d30766 0x153c0518053028a 0x186c002800d0ac2 0x55c0b44053879e))) (q (q (w 0x14006854f00a6 0x10da002c61b079e 0x1a3409880a30c5e 0x39450a8cb50166) (w 0x14103861b028a 0x129402e400d879e 0x10dc1da841b099e 0x186c0a283b30866)) (q (w 0x341e78005040e 0x28c24d8032801b 0x18bc346850a8067 0xf3c019800c80a7) (w 0x3630d800500a6 0x51430d80531c39 0xce1e78005040e 0x10f401980310841)))))) (q (q (q (q (q (w 0x81c0a28053001a 0x161e7861b000a 0x54a006c0b50f09 0x2232019c00509d2) (w 0x1427f803309d2 0xe5c1388914800b 0x15845e44033864e 0x1a8c25d801a80a7)) (q (w 0x1760638e388037 0x1002032c0c71695 0x19e2788b8f0966 0x19a051c6e11931) (w 0x8aa033c0010872 0xbf2059c467064e 0xd5436b40cf962a 0x1aec26140e58dc2))) (q (q (w 0x52e2ac8a368263 0x312a0abc5851269 0x5a663f83bd0be6 0x1d6a103c0e308e9) (w 0x1a6c42a422b803e 0x183413d423b8002 0x13c409d827284e3 0x2a8c0e786e70956)) (q (w 0x23d209dc85b10a2 0x176444142738be6 0x392c4c3434d897a 0x203460884c086b7) (w 0xbac3af870b0f5e 0x21ba1e5c327018e 0x1b6c64b43cf89e6 0x9ea1eac6430c32)))) (q (q (q (w 0x10e42b343d998da 0x15ec2cd43f18862 0xfde374898087e7 0x1baa123c24704f5) (w 0x1a544c843ff81fe 0x100e34782f88803 0x9ea16ac2d504f5 0xb8417d41fd83fa)) (q (w 0xb7c5194415819a 0x20ca16fc3ab074a 0x17fc04b43a58b4a 0xeae51483fe812f) (w 0x1a20ccd6d04f5 0x108628684b90d3a 0x11561ff82ff09b2 0x115461b80f311c5))) (q (q (w 0xb7a22ac2ff0042 0x4a216fc2f90dd2 0x136416f84550842 0xeaa16fc2ff07fe) (w 0xbfc0f082df0242 0xb7c48b83aa85bf 0x74e17f81e103a6 0xd146e481210671)) (q (w 0x8546a2412183a6 0xffc16e8ddf0b9a 0x4866ef812103a6 0xffa0e9c34b12e5) (w 0x38541d542df8d3e 0x65407b889e8673 0x10d44fa87c70a7e 0x27c44e0896d016a))))) (q (q (q (q (w 0x35c43d84d901be 0xce44c583ff0242 0x26ac1d5800105be 0x48616f83ab0002) (w 0x4820cac62704f5 0x382413d42df8f66 0x7240008d4a8673 0x37d20e4c1110f8a)) (q (w 0xb7c0e4434b8002 0xb7e1fb81248393 0xb7a0e4c6a10392 0x72635081c90d6e) (w 0x178216fc6e91805 0x45c36041c98392 0x72669081c8822f 0xfde0f78a7908b9))) (q (q (w 0x10ea121c24304f5 0xac43a743ff8cc2 0x9941c8839706d2 0x8541c043919bba) (w 0xc3c1df8e0d1b92 0xe060608804842b 0x3664182821706a1 0xd7c112442185ba)) (q (w 0x213a21ac2dd08c2 0x228a22ac10b0d3e 0x252222bc8990d32 0x64c41d43a5874a) (w 0x80441c445d834a 0x664428420188ba 0x214222eca8d1136 0x115a23ace6b1cde)))) (q (q (q (w 0x115e27985a70326 0x33400b81931125 0x142422b40cd81b6 0x6a402b881a81b7) (w 0x206222bc8611126 0x64c0ce801700ae 0x30dc09480f308ae 0x37dc0664017831a)) (q (w 0x5e06d801701be 0x33641386991065 0xe9200bc0f7002d 0x36e0c688a3033a) (w 0x216206fc699131d 0x37c02b80cd033a 0x3cc0938ba301b6 0x15e07b80ff01f6))) (q (q (w 0x14241bc83cf1371 0x5c06b80570252 0x68470d4017831a 0x47144057802e) (w 0x3dc02b88a301b7 0x357202bc0ff024a 0x216400b80570342 0x5e07f80f700ae)) (q (w 0x221202bc69b1315 0x5c18040df8d2a 0x582079cd550332 0x3de03a84e11d42) (w 0x1d407b8bf506a1 0x1a6423d88c301c2 0x1a840c680cd0956 0x5c18081af01e6))))))) (q (q (q (q (q (q (w 0x20a2066c0f30216 0x2142079c8170366 0x117207dc1af036a 0x49e00b80cd0216) (w 0x49c18081b31abd 0xc12066c017019a 0xe0c1a8802118ba 0x13dc17c82fb00ea)) (q (w 0x1f142f28811024f 0x49a094c14305ba 0x6cc4638dd101c2 0x3cc08381010252) (w 0x63416e845d01f6 0x1d43cc40f3802e 0x2eb436840fb811a 0x85c14c80fb1bc2))) (q (q (w 0xe14182808d020e 0x38407b408d85ba 0x1bc189822481ef 0xedc0008df30d26) (w 0x10f41da8433086e 0xb741a880f71bc2 0x3de08081070216 0x1dbc112806b02fd)) (q (w 0x1b9c00084c902be 0x23646ef84ab175a 0x23407b800903c2 0x2222035c2dd020e) (w 0x2262046c83f0332 0x181c449810d01b6 0xd4406681991146 0x216a06dc017011a)))) (q (q (q (w 0x1af207bc8a30332 0xd4018852d1466 0x181c06d889304c6 0x1ac0cc818b0992) (w 0x5c066818d01e6 0x284018846a806b 0xa6c6f984ab175a 0x36e00b818d054a)) (q (w 0x29c32f8ba10da1 0x3592053c2dd1126 0x27c5b684a700ce 0x108414c82a1014e) (w 0xd4406d852d060a 0x23416e8199006a 0x634079806b01ee 0x4ea01ac017019a))) (q (q (w 0x3cc01a885f0b22 0x20ea01ac017019a 0x40ce885508aa 0x33400b885b102e) (w 0x1a7c416406b806a 0x20cc0858001104e 0xd403581af10fa 0x69442d4035819a)) (q (w 0x41c100406b9102 0x37a046c017006a 0x5c1808035034a 0x1dc00f8098813f) (w 0x179c0c48183030a 0x80c21a835f0706 0x40440884611be6 0x20e40d488170216))))) (q (q (q (q (w 0x6341c482dd0f8a 0x404684750402 0x5c01a809f00d6 0x1dc00f8bdc8133) (w 0xd7c1c185e704f2 0xe2416e8461086a 0x37cc6f5800110ca 0x694208810b03d6)) (q (w 0x23404f806b0132 0x63401a820108ea 0xb441444017802e 0x157432580e4806b) (w 0x2361d7892e80ef 0x27e204cc6e10295 0x26341f0409f8c3a 0x1b1a053c00113ae))) (q (q (w 0xec426c80cd9156 0x1894332891081b7 0x36c46c86e707ce 0x22ac13083e30862) (w 0x129409f83b109b2 0x36c4eb897081b7 0x13641d888ab0ffe 0x37e4eb88e281b7)) (q (w 0xec435c80a711c5 0x16241c340a781b6 0x29c46e80030be2 0xf841ef8eb309ce) (w 0x78c0f280db01be 0x8841d8826704c2 0x1fba053c3b111c2 0x43ff80db8d36)))) (q (q (q (w 0xf8406683b081bf 0x3366f780df1292 0x2024459887f022d 0x1f645da87290e16) (w 0x9ec1618ccb03de 0x29c42483b905e6 0x43ff84eb0f86 0x228446c80cd095a)) (q (w 0x2372072c3b10ffa 0x236427580e5184a 0x1ff406683b11142 0x1a64066c3b10f8a) (w 0x3ce0008de681cb 0x3341d880e511b2 0x2d406382fa819b 0xec40f287c515de))) (q (q (w 0x29c42487db0a62 0x8cc0668b310fce 0x14742fd40a7876e 0x3960008267095a) (w 0x51407280f30ff9 0x18641db82331662 0x186405383b1019a 0x10344a440a7819a)) (q (w 0x1ff2053c3b1014e 0x42a240cd9c96 0x36e06d87ef119e 0x3932072c0bf1d19) (w 0xb0c13d40f39d16 0x1f9c07f80cc81f7 0x133c2b180e8819b 0x186431380fb09a6)))))) (q (q (q (q (q (w 0x3a636d8adb09d6 0x2d405f855f09a9 0x45e20485a081f7 0x274c42480e911c5) (w 0x3344088def0ffa 0x29c3f380db076a 0x49e1f3854481d3 0x1ba094c62904f5)) (q (w 0x39843f787e7024e 0x36c21e8433086e 0x4ee1de848e824f 0x228449a808307b1) (w 0x10dc21987e7087a 0x3a43ed812701b6 0x18fa066c0cd1022 0x3343e1409f813e))) (q (q (w 0xedc4508935013e 0x10cc3f3843d014e 0x212204fc0db086e 0x204435b83090586) (w 0x31b413d86db1302 0x10dc219843d00de 0x1be3f3809f01b6 0x343a009c01301b5)) (q (w 0x79c01d409f8002 0x3360e083e88077 0x1ada044c1b90111 0x10c436440db8b7e) (w 0x49e0e6827e81d3 0x396a0a2cb7b0d6d 0x4fc4ed414b85ba 0x58631682b882bf)))) (q (q (q (w 0x2b20bfc5310919 0xb1c13d40ad8366 0x616165827a8307 0x9ea0c4c1f704f5) (w 0xb4c13d418b8576 0x696310827a833b 0x9ea0d4c62b04f5 0x182c13d41cd8c3a)) (q (w 0x796311827a83c7 0x9ea0f3c61104f5 0xb5c13d41eb8c2e 0x80615f827a83ef) (w 0x9ea030c06104f5 0x16413d406380c6 0x13e027827a80b3 0x9ea02ac05504f5))) (q (q (w 0x85c13d41fb83f6 0x85e10c827a8407 0x9ea10cc21d04f5 0x7fc13d41f983f2) (w 0x17e02f827a83ff 0x9ea10dc21b04f5 0x8f413d421d847e 0x896122827a8443)) (q (w 0x82211ec24104f5 0x89c1024209844e 0x82e113820a840b 0x238a113c22705b5) (w 0x18644b8406f80de 0x190c6ce85d30ffe 0x1f9c05383b700de 0x8fe2938c0a80df))))) (q (q (q (q (w 0x2ae30c86050155 0x106a120c1fd0bad 0x91627a861f0cea 0x1ffa130c10b1125) (w 0x98e3f780390d36 0x174c2eb82810409 0x29c055826304cf 0xb541124263876e)) (q (w 0x27c14f87da84f7 0x25242c7843700de 0x10f4408819b1142 0x1014130816d086e) (w 0x29c05582410b22 0x275c2e18263076e 0x1f342198437087a 0x25241db85d3048a))) (q (q (w 0x1cf405383b30156 0x17a204fc0ab1292 0x228404f40ab8432 0x5b607f87fc813f) (w 0x5b2120c40d013d 0xb04424416d9bde 0x189427a87df15f6 0x5b4408806f033e)) (q (w 0x20c45b89710f9a 0x9160b68811018e 0x1f0c4b8861904cd 0x9161db80a7048a) (w 0x1ffc00082411291 0x17f42b986a28483 0x44a4826183de 0x5b440882450ffe)))) (q (q (q (w 0x98c12087c284c7 0x7842eb4241848a 0xedc05381cd013e 0x4c4319409f8482) (w 0x27d406383bd04e6 0x31420940a78fa2 0x91c5da803d04e6 0x1e240f487ad018b)) (q (w 0xef4053816918fe 0xb540cf86e90be6 0x1bc57d85310fbe 0x6540b68811018e) (w 0x2122037c0010ffe 0x27c3e1806f19a6 0x22844a48241032a 0x27e0ca8b5e80df))) (q (q (w 0x8e411a826f0519 0x37e06f8948814f 0x69c74d41319142 0x7dc0e78bdc82db) (w 0x79c11e407580ea 0x4c20f0c1f70432 0x906010823d820a 0x90c18281891b91)) (q (w 0x24741f38918848b 0x39a2131c19f1256 0x2fca133c6b1069e 0x9be2d185a10af6) (w 0x442a81c91245 0x61410082688393 0x9fe71b8a16830b 0xa0629f83bd0b89))))))))) (q (q (q (q (q (q (q (q (w 0xa364db83270d49 0x1a420abc58702ad 0x158c2748a2d021a 0x113c4b94299895a) (w 0x26dc40a87270532 0xa6e2e488810cce 0x12b41eb80e309a9 0xa7e218874b12e6)) (q (w 0x225a13ec4f104f9 0x882150c9670b12 0x2e417642a58312 0x3f607e8c9e8573) (w 0x64e0c98ae10299 0xaee0f583f50e59 0x1d6a15fcc870ca5 0xb8c12242c187b6))) (q (q (w 0x60c0c5820d04d2 0x7ac10c82250486 0x8360ca86ae8307 0x43406f42458db6) (w 0x3a4c07180de858f 0x8c115427784ee 0xb2e0ca88008457 0xf52168c69b1329)) (q (w 0xbb44c9831903d2 0x137a169c7a905d6 0x79c11242d783fa 0x78c5a742db8432) (w 0x37b443b41e38432 0xc1413c821c85c7 0xbb6238839a85d7 0xd142e682030295)))) (q (q (q (w 0x2400780128297 0x3242998afc8013 0x285c01d828e801f 0x193c30286431cca) (w 0x12e400789a10f16 0x79c10b8dfe801f 0xee0948e248027 0x2c00880150261)) (q (w 0x462ac85490017 0x174c59888a91079 0x303c1888687030a 0x7343218009142e) (w 0x19f431a8682802b 0x85c33082010bd6 0x89c34042f383ce 0x1392113c6651dae))) (q (q (w 0xb410242ed85da 0x643818450840b 0x660a6814f025e 0x4be0e681fd0bb5) (w 0xbe64ba85a910b9 0x1a02182c1d1074d 0x2a188c49f0c9a 0x139c5e185b1043e)) (q (w 0x7e43238c48843f 0x19440fc85d48627 0x23e047800a83f3 0x1f2c3fd87270641) (w 0x12941b143458ff2 0xd8e196838086bf 0x17541dc868f019d 0x9e411040cf8bb6))))) (q (q (q (q (w 0x6741d042798606 0x24846bf892a833b 0x127c00543799232 0x15402f87ee8707) (w 0x80410b8224870b 0x3a7c49d420183ce 0x414037421784be 0x2e92028c05b00a2)) (q (w 0x160c3ca406f89c6 0x61a12fcc1d0a26 0x97c10b438793ea 0x61c3fc87cb0342) (w 0x85e35187f113ea 0x2cda1cdc19b0f6d 0x119400543a18092 0x38e0718786874b))) (q (q (w 0x1bec3a88ebd056d 0x1c9c4e683970066 0x1fec3f8836b0ef6 0x66419386a31276) (w 0x264c67088768067 0x36321d3c327064a 0x73460b43af87ea 0x25dc14388848763)) (q (w 0xece3fd870b125a 0x2821dacdcb12ed 0x1a5404d408f811e 0x315c55989ba8143) (w 0xede23284830016 0x149426087c1022d 0x6e468283b7097e 0x20dc1a281f7114e)))) (q (q (q (w 0x27d40c384d91366 0x1f2c28980c70fe2 0x1a54024803d0ff2 0x45e35180c70f0a) (w 0x23e0dc8d05011d 0x61e371834f0799 0x45e05081170f01 0x1df21dbc1f7011d)) (q (w 0xed425f4117822e 0x1a8c3f889f50d2a 0x1e0408b80a10f72 0x23c24b800a822f) (w 0x2acc1e6c1f71a0a 0x1a54065406180c2 0x45e08b80a10336 0x5da1e7c2410439))) (q (q (w 0x1c6c147864303f2 0x17dc4a689bb0b72 0x2bec34a80090bde 0xf3a050c0a1022e) (w 0x16e416a827b07fa 0x17dc496894d0432 0x2840fcc6950bde 0x2b0c44240a1822e)) (q (w 0x45c05081f90d2a 0x20c41540a18f02 0x36bc1cb4117902e 0x97c1b58367078a) (w 0x1fec3bd82170342 0x32c35187f90f96 0x26ea0fcc4d903b6 0x306c41b818716aa)))))) (q (q (q (q (q (w 0x217c06383451c9a 0x2340fc892d01fe 0x1fc44fa87fb0e4e 0x13640ed80a10d46) (w 0x16541c88bf283f3 0xe4421742178af6 0x97e2b884870b2e 0x28621a2c10b1139)) (q (w 0x7e21b3c65706e6 0x159400541f98d2a 0x7e60fc877c86d7 0xa1c4dd8ca5001d) (w 0x1c2c44283b30f66 0x1a5400486a30ff6 0xc82007c0a103f2 0x1de45b081f98f96))) (q (q (w 0x6a45f842878eea 0x1f3c393844e8353 0xdd2190c1b30b42 0xe9450c43738352) (w 0xe4618c83231472 0xe9601e81b90799 0xc6418d8e530721 0xe460048e350516)) (q (w 0x228a12dc57b04b5 0x6d40d0883300c2 0xe944194061831a 0x9ba0d0ce39023e) (w 0x9b450c874f0906 0x1c9c51a87790f9e 0x2acc0d0871f0e4a 0x26b41b4836f1146)))) (q (q (q (w 0x1dca0d0c0c7128e 0xadc11441b58c66 0x17b42d080490f9e 0x1d142e584830ea6) (w 0x103c1918daf1432 0x251c4d681a1050a 0x1c9c0fc41a1818e 0x197436c88151026)) (q (w 0x42c4518287072a 0x6841b68a490d36 0x251c3ca87e91372 0x149429783d9135a) (w 0x26e40d0836d04b6 0x149429783d912c2 0xa4439981788343 0x19641b38719102a))) (q (q (w 0x6841ba41798492 0x18442d41a187b2 0x23c41940618366 0x1d544dc408f9502) (w 0x99456a41f987b2 0xadc117422997e6 0x228c1908469090a 0xc8c3a287530216)) (q (w 0x26b4114857b15aa 0x7e414289b9128e 0x1840d08373018e 0xabc047422987b2) (w 0x2b4047c46d0556 0x10ea056c0c71566 0x269c11782190caa 0x15fc190817904a6))))) (q (q (q (q (w 0x14bc29280ad1146 0x10144dc8947135a 0xdcc0638061050a 0x228c559808e815b) (w 0x196c36c87190536 0x7e411480ad0af6 0x26e403081a106e6 0xedc419406187b2)) (q (w 0x212047c46d1502 0x2acc49a80b71da6 0x2f460a40ad92c2 0x9946b8825682f3) (w 0x1ef43d381790646 0x1e4c2a1857b0906 0x2e720bcc947135a 0x25844198ed30912))) (q (q (w 0x24d414f8b928343 0x79c0fcc21907f6 0x26e4288869b134e 0x92634d89b88453) (w 0xc6c12bc293060d 0x2f406e89ef0646 0x96e451857f06de 0x121c12489a7015a)) (q (w 0x5e421384410896 0x50c35c89610452 0x26e4670885b0366 0x96a114c06112e6) (w 0x8641fd89351566 0x11042438249134e 0x17bc4b089b9084e 0x216c0d982990452)))) (q (q (q (w 0x96e030897319c2 0x144412481f9134d 0x8a42f7825b02f2 0x1ae44dc829912c2) (w 0x338442d81b30286 0x1861ec806112e6 0x5e64dc85c91829 0x1861ec80611102)) (q (w 0x7e642d80d90fad 0x26dc4dc86671829 0x2f44dc422980c2 0x9960d286a884b7) (w 0x8a4298809f12ed 0xa1634d82e684df 0x14c4114826f013e 0xa1e00088c084df))) (q (q (w 0x184114826f1376 0xaf4074893480c3 0x8a65b08b8281d3 0x5f46ee82b10889) (w 0x1dd43e4831d072e 0xc9c0d989b90452 0x7e44b08947135a 0x228a0bec4ad09b2)) (q (w 0x13a464f825b18d2 0xc9c4b9888102fa 0x7bc65f8cca82fb 0xfb40d98eca83f3) (w 0x41938a8b016a 0x8a429889768453 0x8a4173869b0a46 0x14c429c853502fa))))))) (q (q (q (q (q (q (w 0x4c2114c52300c2 0x199c44280d3021a 0x229c34d889e81a7 0x20c42c5800a84b7) (w 0x321c1e480d304b6 0x12b43ce80931516 0x34e00484f50002 0xb9c137c69b12ed)) (q (w 0x5f411480d30523 0x18429885390a6a 0x36442a40d38a46 0x36443c422990f6) (w 0xdec42f429b90a6 0xabe2c682e88557 0xabc41d80d910c1 0x7e414d82ab0cce))) (q (q (w 0x2a2c1dc80b50452 0x4193879d0126 0x5f406981d30012 0x148c29885390a6a) (w 0xf1406e40d380c2 0x1e4c2a184830f4e 0x27bc12b80dc81b3 0x3761b78427090e)) (q (w 0xdbc1178297124d 0x2054399817482fb 0x5d60be82570dee 0x25840d9899d0bfe) (w 0x2f418d832306de 0x14544d380e91372 0x37406c842d0a22 0x26b405e83230636)))) (q (q (q (w 0x26e425c81b3128e 0x1844b080d30ada 0x2d45fa816482fb 0x2cd40dc807b0946) (w 0x26742ff81ef0342 0x258402681b301d2 0x1c120b2c0091566 0x6e403d8053099a)) (q (w 0x17fc074899c80a7 0x30f414f8c6881d3 0x220425c817d1146 0x26dc14c80d3136e) (w 0x5d20bec88101a6 0x10b4288851501d2 0xc8c18d80dd01b2 0x26e42bf80bd06de))) (q (q (w 0x6cc4a389ad01a6 0x5f419b89610972 0x14a06cc061134e 0x81c0b280710632) (w 0x6cc0d080b70016 0xcdc4b08ab301d2 0x112c05640538012 0x164c2bd87930882)) (q (w 0x3a44dc80530ae2 0x258406c88a31566 0x148c4d3817d066e 0x6cc4a389ad00c2) (w 0x220406989b70972 0x5dc105803480a7 0x924029403586ae 0x7a4423899c80a7))))) (q (q (q (q (w 0x25840268b351bb2 0x1c605f83250366 0x2b662f84e9057d 0x50c256811100e2) (w 0x1c412489a680e3 0x26dc030852300a6 0x190c032405381a6 0x27d4032c5b90c0a)) (q (w 0x19fc041871f133a 0x1c606381b312c2 0x7bc51f886d0de5 0x267206cc0c70366) (w 0x2e4c06c841f07a6 0x77c41984a900a2 0x183c1fa80c706de 0x2fd401a405180e2))) (q (q (w 0x24d4324807b00fa 0x10a441981b9016e 0x2acc23685bd03de 0x271400540358012) (w 0x2acc01a899d0ce6 0x144451403587ea 0x1c44dc80c7006a 0x59c09980de806b)) (q (w 0x192403d808900fa 0x12a455981b9126a 0x19cc739800a80a3 0x3644ce89c50c86) (w 0xc640ef88330952 0xfd406380bd06de 0x35ea03dc9b90c1e 0xb9419185ed06da)))) (q (q (q (w 0xad41cf804703be 0x1f60f780c70366 0x1440dc84b70015 0x24559846d016e) (w 0x12143cd879680a3 0x11c03e85ed0c06 0x1ec45180511066 0x31c0d98947135a)) (q (w 0xd403889b9080a 0x27844194035934e 0x1dd44518b6100a2 0x26e401a82170afe) (w 0x14bc2928947135a 0x1c42998881018e 0x26dc0298973134e 0x924291806101a6))) (q (q (w 0x1b6c601403586ea 0x31c07c885480a3 0x21ec1c880bd113e 0x14bc4a085250a66) (w 0x148c4d589a30db6 0x8142e940538002 0x190c60786871662 0x390c4cb8e4900e3)) (q (w 0x21ec71a825900a6 0x256c02882e70a66 0x148c4d486db07ce 0xd400080d300c2) (w 0x5ac4d040518012 0x2b6c1dc80b50c32 0x2cac4bb80931516 0x144291869b00a7)))))) (q (q (q (q (q (w 0x1ee03080d3006a 0x1f6275810d04ed 0x12b427582bf1515 0x1acc5a482688113) (w 0x186460783590d0e 0xf9c044896b1702 0x25d205bc0090db6 0x1c205bc0b70112)) (q (w 0x1374038c6db0c32 0x148c36d8e3504b2 0x7d206cc4590012 0x1bca06ec3e70d36) (w 0x5ac1dc8425007a 0xaa441a86250952 0xbe40d9842912c6 0x17d406e863710ba))) (q (q (w 0x12e406c85bd03de 0x1a6c1da40d981fe 0x14403d84b901b2 0xd603080d3006a) (w 0x22b410f81590d69 0x7e2028c98912d6 0xee41ef80b519ce 0x24c2758a8b190e)) (q (w 0x96403883e7095a 0x18600486db1c6a 0x12540d781bf0541 0x9f403f800b104a) (w 0x21346d7806709e2 0x1844b7896912a6 0x1ae426c80530bea 0x1440f7828b07ce)))) (q (q (q (w 0x1b6c71a825900e2 0x744c540538012 0x1ee68185e0803b 0x2b6c069ccd312d1) (w 0x1b6c03d8053032a 0x10ac3d38001003a 0x50c01a85230d72 0x974157889a80a7)) (q (w 0x1ee19388511312 0x3661f5825d10a5 0xc9c26c807b13ae 0x26544eb89a080f7) (w 0x397c416407b80f6 0x1cfc4ad85ef039e 0x6ac66986e7043e 0x7e4178898b0eba))) (q (q (w 0xee405a807b03de 0x43ce80931516 0x19a03dc009064e 0x15e206ec6e70d96) (w 0x8e44bb873f0eee 0x225c41282b5008e 0x2c24f8a09021e 0x25ac0f785f501ba)) (q (w 0x275c278827d0dce 0x1ec1738969109a 0x72c06e838280f7 0x25a406fc27d0dce) (w 0x27c06940e99a06 0x1ee074807b032a 0x362074c1f91341 0x1ec0c040d9864e))))) (q (q (q (q (w 0xd4291805300f7 0x1c4041898880a7 0x4168801c81f3 0x596063813c8267) (w 0x7bc025836f10bd 0x212c429883b102e 0x16dc54c818d02ca 0x282408783190396)) (q (w 0x2c2f78a39093e 0x9f40a488cd048a 0xf9c09989d709e2 0xd429181338db6) (w 0x402b416580a6 0x5ae01a899502cf 0x206a06ccdb901b1 0x28820bac83b073e))) (q (q (w 0x3640f7817506de 0x31c21440d9864e 0x20dc42f85f503de 0x63406c89ab1342) (w 0x43c2d68a090b6e 0x1b9c06e800b093e 0x148c26c89d704fa 0x97206cc4f10002)) (q (w 0x3640c04175818e 0x5ac029803502ca 0x14e0b5852301be 0x14c27881951761) (w 0x1acc141405382d6 0xee423e835908c6 0x7e4324849f0132 0x52413e80b70016)))) (q (q (q (w 0x24044884d0f72 0x22443983250712 0x3660448290816f 0x1b3c30c86871691) (w 0x3e4041864b1312 0x37e36d83e712ae 0x214429f818107b2 0xc4207cc52310ee)) (q (w 0x1acc13486651406 0x26423e8359044e 0x9f40058649093e 0x240a486dd0002) (w 0xe2429181810293 0x88c6ad416581f2 0x1b9c15188790c4a 0x14fc19384f113ae))) (q (q (w 0x178c0b2853f1072 0x9140c0416581f2 0x3e60b280f909e2 0x40b2c69b10f5) (w 0x36407c853f110a 0x36602980350a46 0x262c0fc84071311 0xb2c1dc83a70002)) (q (w 0x25a40498a8b016a 0x5ae1c4814881f3 0x5de1b78d170541 0x2d434d8a8b12d9) (w 0x16dc0c6817715aa 0x374005849f0b5a 0x426c827d0dce 0x3e40b588e709f2)))))))) (q (q (q (q (q (q (w 0x2d475c80e882d7 0x2a2c2c385850772 0x26ac192879d0126 0x40b5888512ee) (w 0x3e419c800901f2 0x186472189888127 0x13e41f38a8712ae 0x60412281810192)) (q (w 0x32627c88770a7e 0x5240c0853f02c9 0x32400083890a46 0x14fc606818081d3) (w 0xce406480e9110a 0x14c06c80930192 0x87a029c0350a46 0x22b435a86e102b2))) (q (q (w 0x14c4c889730127 0x2d426840c9806a 0x228c07b836f15aa 0x139c19385230216) (w 0x14c4c88973095a 0x14c06489b7006a 0xe32064c0531372 0xc6441982b5036a)) (q (w 0x24d41b78a39021e 0x2a40a888a301ee 0x366370885b02aa 0x6f423985b30015) (w 0x4f2074c6e10b12 0xc6435880e901ee 0x20c4ce8cf3181e 0x3642778961009a)))) (q (q (q (w 0x366370885b018e 0x26744b0813b078d 0x20cc0c283b10076 0x192424f810f0686) (w 0x2a40a889351472 0x2cba01dc0090dc2 0x16240ab8d0501ee 0x20cc4d281cf03ee)) (q (w 0x3e642d80c700ba 0x544ce83bd02c6 0x36401d84ef12c2 0x36625c885b0dc2) (w 0x32401a89910a46 0x42c352410f80a6 0x324193885b018e 0x26e4029810f136e))) (q (q (w 0x228a064c0ff00a6 0xc942c489b904ba 0x43e440885b017e 0x125405481510015) (w 0x42c146413d8dc2 0x220442d80bf027a 0xd44c880c9021e 0x5d20acc52300a6)) (q (w 0x368c45189b9064a 0x18cc38f805d1066 0x25cc4b0853f136e 0xc940ac84e709de) (w 0x324087888110b6 0x148c02980351322 0x14e15f84d0806b 0x39201ac0ff0069))))) (q (q (q (q (w 0x1ca420b40c9834e 0x24aa072c0350002 0x8320acc91f0a62 0x1a2c10a41638dd2) (w 0x241a78d410da6 0x48e299812282cb 0x1cac4b580c910e5 0x13ac03881650246)) (q (w 0x1ae41318e3709ea 0x148c18784d9006a 0x214406f89688193 0x148c21183d90192) (w 0x32607284eb006a 0x147a091c1591235 0x13ac14241598912 0x14c40a082f882cb))) (q (q (w 0x5960cf84eb02ca 0x25a404181411311 0x48c0cf816510a2 0xd407284eb0192) (w 0x5ae0ca86a882cb 0x32409186e902ca 0x32601a80e509d6 0x222072c6e902d5)) (q (w 0x2684041897700c2 0x24b44d5830f00e2 0x1ae400084d904c6 0x217c1ec80350a46) (w 0x1c6569897680c3 0xd4030892d05be 0x18606489950192 0x148c494834f04fd)))) (q (q (q (w 0x171c3d187d88193 0x269c75d80868247 0x24d40cd86630246 0xefc4e388b11146) (w 0x18e41a78e8904ce 0x267414c89611962 0x3244ce81ef0012 0xd449489910a46)) (q (w 0x18c41ed83168193 0x1c7c51a80090a46 0x144b0804d023e 0x2b474689608247) (w 0x69c05f8123133a 0x264429180c91102 0x32603084ad10b6 0x322056c4ad0159))) (q (q (w 0x1dfa064c0351c6e 0xd3c10a41238316 0x2476d868b1962 0x38dc01a89290a46) (w 0xc646414165806a 0x2fc4c881a70246 0x216c06481651102 0x24a429183bf1c6e)) (q (w 0x326004803500c2 0x60c082805f16d1 0xb5471e41658012 0x5d6004830f069e) (w 0x37240c380f31065 0xc3c13f899d02ea 0x216c06385231c6e 0x25cc2998881069e)))))) (q (q (q (q (q (w 0x18449489910192 0x2e4a064c009006a 0x8410e40f381c6 0x269c0f3821905b6) (w 0x865c982d50d36 0x327a0bac0351252 0x5620bbc96109d2 0xc7c05341598362)) (q (w 0x28d44e6873f014f 0x5645c1871f0e46 0x26b401a804d0bfe 0x26740f788a30336) (w 0x25cc2918177136e 0x26dc29c88810a62 0x220429180f31726 0x292429889730a72))) (q (q (w 0x264442d810b02ea 0x26e403080c9136e 0x161c22d406180c2 0x12b402940c98b0a) (w 0x220429f897309ce 0x18400189b70a46 0x3752029c0351252 0x18402980f38012)) (q (w 0x2492029c0351252 0x38b442641599262 0x25ac198815882eb 0x2a640c689d710e6) (w 0x11fc0b1819f080a 0xc34481750f72 0x127c2db81d10112 0x13c413e80dd0016)))) (q (q (q (w 0x148c02980610dce 0x56429f82a282b3 0x224001868902ea 0x58c0cf81d1080a) (w 0x2c24f85b713ae 0x13c4291827d01ba 0x32ec03080530dce 0x3fc01a80530002)) (q (w 0xddc3668452806b 0x884014802d0e6a 0x16416a8be70406 0xa92014c0091726) (w 0xa41d18dc90606 0x38dc16a8b9300b2 0x1cc2014c0090712 0xfc433286810946))) (q (q (w 0xdf41cc830f0c96 0x2672029c0091b92 0x8840e681e902d2 0x2e4c1018059044a) (w 0x258402983a317ce 0x7640148973134e 0xb541c48e370216 0x371a014c00915be)) (q (w 0x9ec10982031b92 0xb5409484a900c6 0x42c0ec80290012 0x241c48e3715be) (w 0x42c36188a28053 0x2fc4c88029136e 0xa601a885b1102 0x8740ec804f0481))))) (q (q (q (q (w 0xb5410c82db15be 0xa4085800903ce 0xa453089b68053 0x264442d8881017e) (w 0xa240c48b928053 0xc3c325815d009f 0x38dc56f83a31b92 0xa416a8389069e)) (q (w 0x153c00540538012 0x15fc2f640618ac2 0x122408588a30336 0x25844dc88331da6) (w 0x372403c804e80c7 0x13e00482d5033a 0x25ca03cc1651535 0x18c03c80051842))) (q (q (w 0x15fc4e88639009e 0x66c4dc89d90632 0x18e01a810b1146 0x226419879112c1) (w 0x25cc044800500f1 0x1c9c0278063018e 0x274418c87cf0c72 0x66c01a89d90f06)) (q (w 0x26e408588a30afe 0x10e41f78802809f 0x18e07e805f07a2 0xa4029804f136d) (w 0x25fa014c99110b6 0x12d4685859f0a6e 0x1c9c51a87790f9e 0xc940d9871f0e4a)))) (w 0x9f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,16980385985),(2,15369674953),(3,11073994836),(4,163),(5,14631420108),(6,5497674726697110544392),(7,532378297340395715772730220597),(8,139103322218702),(9,127008761045032),(10,633901773121827542679292543016),(11,4362502177),(12,212523987742980980700956184073507477238047535863595024),(13,36573843402999164714557457),(14,1139537160098857056),(16,9150553440591218147368),(18,14362329209),(19,1531277205459083284),(20,614085967264416265577876070440),(25,20771641868176075459571279448559050777),(26,118205553811509),(27,119996218156275477900427289),(28,15504023604),(29,23112760238990208571626855210353581412289586987033),(31,89464348038143194538647559),(32,14647043593583743614985),(33,10330415394599735599109),(34,1135037413527748797),(37,2109551357672841624852033526038545),(39,382498484063743524635001208446674190704665),(40,633901773084888983893466415188),(42,110510113611816),(43,126458870620256),(44,79723788017704),(46,84627943648315083336130577),(47,110510113595432),(48,121510330744989),(49,65289927318518902627016744),(50,102768029760202190591795225),(51,1121520016971981000),(52,905303799182205054),(53,9150287705672744706081),(55,67405584405342052332740741),(56,1135023662786420829),(58,8301741978034516303912),(59,1139534412393979956),(61,41875732731974762103595216420435664949),(62,9335174015816043831416),(63,633901772974213054940499288148),(64,130302598054029),(65,3726625148993387438105),(66,31435023117832310411698184),(67,8781690634858913194150),(70,109959283499049),(71,614084153359024889931694931984),(72,139101173915720),(73,1139534415213011101),(75,30528956027997586175893521),(76,139103322087612),(77,14429437976),(79,136903627808808),(80,64987585124560023427915816),(81,9335065933273747873993),(82,35893517124223765827742313507539124249),(83,34714098604284611795319531371762158008762554777608),(84,9445872500154771898583),(85,1044962122311188520),(86,66498853138133531734769717),(87,990910679572586548),(88,15385071003414905135145),(89,63144820480370397701593152072028954656),(91,23112771389362807816509937938915752949627658608681),(93,436900846605934617),(94,4685909879624235917343),(98,38824794912302362696009505385084183970498824667176),(100,8449622218285445210325),(101,14429437982),(102,905329638645047431),(103,6896603643066257636832965005320244),(104,86321663205428),(105,9187523502032634511444),(106,117107988783156),(107,86321931657268),(108,2821381865111109442285259161529045948752732213),(109,4685909891720541372436),(111,42041886241352910198979972898488655897),(112,86321663090740),(113,8449599695888791609477),(114,16711688232),(115,117107988668468),(116,76472860116370243817037981),(118,954848893111279669),(119,115153910974974218081640473),(120,8412688192242478899252),(121,15101075613),(123,9150296712871999447073),(124,25579100035155912076451119256542970342274922618920),(125,626462042926857258339456458773),(126,7969952819826344042629),(135,5030594722128839932375007329001525),(137,8043748802220925706402),(139,564546602408323900595048357904),(141,153941627314184),(144,12953264180),(145,1153027620096827432),(146,14362280022),(147,1153027618351849617),(148,15638011944),(151,1062975419294580776),(152,9798992004),(153,5132066190362289622509777815347253),(154,136904298897601),(155,309501029416764667001105973256),(156,64683361083513238974857248),(157,15385039467770274029593),(158,9335065933273747882199),(159,123709488275657),(160,16711983297),(162,3579091736499086163988),(163,1067478469435760772),(164,5132066191873631625730361089499177),(165,869298642803392552),(168,9445746396616225120463),(169,1753209),(170,77380587521266242058182813),(171,9150598493086072537208),(175,76473118393303623680966832),(176,32946918338680239438708780),(177,136903694753832),(179,136904231084128),(180,31133566511757490439618580),(181,17181909032),(182,36573585040478146920652820),(184,532378294647189091560481890357),(185,12987070831176628543513),(188,74961333456543989899894813),(189,11363577191111498047513),(191,309517049787042104611669819408),(192,138555176222816),(193,571997214338024122295244988456),(194,102266460979240),(200,127008962560166),(201,25942836127355921462632722268036149248402267545620),(202,16712015912),(207,16711688264),(209,3394583744670089814024),(210,136904835899432),(212,136903627710504),(213,136904298913993),(214,563003286044024861),(219,11363757328497979400217),(221,1153027618351866013),(226,8560302678328783478946),(228,136896043286552),(230,15638241320),(237,876630),(238,4612122914324513988633),(240,1040421683607961640),(241,127008962560040),(242,128108474212392),(243,15638257704),(245,128108608430120),(246,89464348029149190027550728),(248,1603336997580382213),(249,1589810803387924505),(251,11879456808),(252,31133566403657354145243156),(253,90718635196456),(254,125905154768936),(255,125905155432488),(256,127005338173480),(257,11745419304),(260,1026915284114505769),(264,2150190453584585897409895756611588),(268,15503515688),(269,11208286248),(270,1044931881714614312),(271,1153045214095122592),(277,972895731307323525),(278,37782658542155949306093600),(280,871611341004838065631303827472),(281,108312969494662),(283,257522661590296898781246423072),(285,136899399245848),(286,14429503620),(287,12987070831177366765599),(288,118208574070918),(289,1044926384022028328),(290,139104932790312),(291,1044931881580167208),(293,544759510679549850211432243333),(294,20771337609743357579739415999789916185),(295,15436791934),(296,38387453493361539474243616),(297,17614096561584327188257083269163991089),(298,16711852233),(301,15436333086),(303,3568292112821534112499934936021202642653323305),(304,4464566976132877197337),(306,140754200338472),(307,1153060607526183069),(308,102266259734690),(309,27040902536523912050843964428528338762505075621892),(310,96725429056282854917668884),(311,14227923028),(312,125906698272808),(313,13134568225872584286281),(316,7047507506657447968808),(317,1044941227563221032),(318,1121520017039089871),(320,309517654655852341340592898077),(323,138555176247420),(327,9335092958719869878472),(330,1711436583582441549),(339,126457260007496),(345,4464440864347389157401),(348,1387137824704372755),(349,571993588077164205906357977128),(350,127008962699471),(352,8449581681490282053765),(353,8412152194057900466201),(355,118207298961528),(356,9335169517714511872120),(358,532374667869707735173251375129),(359,495223168507026963970325389343),(360,15033229408),(361,762646328281682904860412256276),(362,12953460776),(363,125904013918248),(366,1466420),(367,136903627808961),(368,12013690932),(369,67705601845572966847881236),(373,70124671208640358487703592),(374,633896634928799228327806754992),(375,76472860120872193237770402),(377,633895122037026301273017188392),(378,14429487230),(379,103366039732276),(380,623990696393653794982947364905),(381,97867541938228),(382,846774597487591476),(383,103365100077108),(384,10201538584),(386,633893309312767016789217656989),(388,139104932864215),(389,8781695141208057897161),(390,136902620020800),(391,139102986444973),(393,127008962355240),(394,4624924244112600568734388862353461),(399,1387177408666705956),(404,19647332235236435579535368),(405,4612140917726900461600),(409,194065949990920),(410,1040457423105220809),(411,1040453574143418569),(413,4612122896730717134873),(414,126458199531606),(415,103916399468596),(416,1139514621251829812),(418,125358754791454),(419,106115556941876),(420,139102986444852),(421,16711139415),(422,1135023664799686749),(424,851275997957562420),(425,1153060607593242676),(426,139100905775156),(427,1139514621251829917),(429,16980295806),(430,792349332921213756797926998041),(431,8302025743298309914783),(432,1878069770600488980),(433,562996687027806233),(437,1139532216391024797),(440,563000534513197081),(442,136353871233048),(444,1032518163503258994000532250688),(448,562996686692261913),(450,905303798645243944),(451,229253879193653),(453,70126220946838673564442760),(455,574471583812812785155051143301),(461,13909281920875782987801),(464,1480779323962796200058800211902473),(468,15100485704),(469,2031769),(470,262473514794756239832910438404),(471,8523368657784785150148),(474,954848891366023261),(479,1139531664957227170),(482,14905446628855839596585),(485,574473395282684437937206501401),(492,16980582440),(494,64078898173705923850674229),(499,139104932782281),(505,12987079838376689000465),(507,250085953045702788528489005064),(508,136903425777748),(509,1044962121573064870),(511,1040449724912885926),(512,136354475270240),(513,124807187431476),(515,136904567349461),(522,90170222338100),(523,126456723136576),(524,136904567357480),(529,136902083600448),(541,1071983719337238694),(543,292768063391211537),(547,32946918298147842523758608),(550,15436791894),(551,1261054628464951321),(556,16912449639),(558,1008893188150665249),(560,103366039478324),(567,1013416029903388724),(571,1878051627853062169),(574,1139548160517742812),(576,1013428127953821748),(581,16912449560),(588,574473095154568256077478568134),(590,206716306792489),(592,4612122919274396745760),(610,37782068079683264107937804),(612,12617809972),(613,139098758094900),(621,139104865665144),(622,15301664868),(623,11007066164),(624,103363288014900),(638,139101174136884),(641,139101174267956),(642,1139547608680996916),(643,125908443381812),(656,12953002036),(660,9445602264933595340945),(661,30528513220547232219209748),(662,12751790132),(669,9335124485567065891024),(670,9445746394417134297233),(677,1031422181739896884),(685,689132665597231156),(699,1153060607525888052),(700,11806488200064138469401),(716,207260089524232),(722,7969714099905276977204),(725,125904350126132),(730,1153027618351874100),(733,38388006873149807557607455),(736,12544258903614410760212),(739,13134568225872583925796),(740,4685909879623765975069),(741,122408425186410819356295234),(742,869298643609600052),(743,9335065901383682261044),(744,38388006873149805678551069),(750,8264825944947502260245),(751,70125667499476617243410564),(753,702645110458195989),(754,5608481308422950846488),(778,139098758209588),(793,1878047777884643353),(795,9297843628468399939605),(798,37782658519626953905217568),(800,1639378441399271468),(802,16711860310),(818,131407076245678),(819,4686035998006323879967),(820,117110606028852),(823,117108995465268),(824,36572699452641923228180500),(828,136353804714048),(831,693321382779867144933582512148),(836,138555177050236),(851,7969952822025367298181),(853,117110941655092),(858,1139534415213011132),(859,1015895),(863,1117018609723039796),(874,1139548160719028412),(882,5192923331156408854785504388055160),(885,1753174),(888,136903559995478),(890,117656267980886),(892,563000535318700052),(894,1860056472475123774),(895,1823994134176776196),(900,3514653),(901,3547445),(903,229254349103172),(904,38386973855492673059938324),(905,3350797),(906,238046415101972),(912,89464237222577360865640473),(914,3514649),(915,3547417),(919,3547421),(923,11806208974137992618001),(926,136904768675993),(929,3547433),(932,1783483730447679532),(934,8302007727800557142149),(938,9150553404306864218175),(945,3394583752916427022344),(947,118211727753246),(957,3547457),(961,12987079838376688607257),(965,15436071033),(966,3481929),(971,14610298737421724516418),(978,3318097),(981,4612140932572992053308),(983,3514709),(985,68725181423645),(986,1884281),(988,954848886466486293),(992,2555846082063747991168796903096350),(997,3514721),(1001,3449189),(1002,37782658488106155097006109),(1010,1134993975838253151),(1017,118210922348574),(1018,968391031363510434),(1019,106114751381520),(1025,65894427067769522454855813),(1040,4612100385331193577503),(1048,7969961829225025052831),(1059,139103724937380),(1076,4464440851152645595144),(1086,711647910324084761),(1091,136904298913985),(1094,16644751480),(1108,1139538264174731440),(1110,1139534415213011092),(1112,139101979811997),(1120,138553901179004),(1125,138552827412601),(1129,1139534415615606868),(1131,1040457422434017446),(1133,16712007873),(1135,10330361346455935025169),(1159,4464440867097980248089),(1176,1878056573977665577),(1183,1026930674659663941),(1190,1026930674659958889),(1239,2150098845719447346883892655210500),(1242,250091696365773224897927086088),(1247,240188780772654411993527296020),(1249,8194885799887723414043628885344281),(1253,76472675527316920062967965),(1254,3416445),(1257,1139534415213011140),(1259,136904567431383),(1264,10330469437794794242065),(1265,1387144422915022873),(1267,106390084249001693230407705),(1269,1711436583985127484),(1274,3416405),(1283,3449173),(1297,382838957232357401),(1301,6973162027924997742600),(1306,3416373),(1308,1153060606586618013),(1310,1535774206540029981),(1311,382843355278901268),(1312,1607840598483181641),(1316,9150553404306864480351),(1318,16644751446),(1321,8781695137908314874032),(1325,106390084249006641368277023),(1329,563003283292266521),(1330,169882935853116),(1331,4612100382582011887636),(1339,4612100385331395133472),(1347,139104932921560),(1348,544758907139085310978716827701),(1357,136354877923448),(1359,3449129),(1363,229256563753020),(1364,4612122918174146920480),(1367,12581147876616525348872),(1368,17181909221),(1369,1139531116677685405),(1370,13134550210372281212969),(1373,1139534415213011077),(1374,124259512541371),(1379,140754200305879),(1387,4612122919274463854624),(1389,1153058409375523029),(1391,139101174251680),(1396,1531279404817883209),(1400,4612100396326712680473),(1401,58033088484009311853781017),(1402,169880721203220),(1403,4612172460519162552345),(1405,4612122914324849532953),(1407,1153027620096680081),(1408,14362329191),(1409,138552894587004),(1410,208923115102300),(1412,208919893876828),(1413,1261061224729354257),(1421,1387155418031357977),(1422,12987070831177568526368),(1429,141303955308668),(1433,229254349103124),(1434,18135842811238431282331656),(1443,29319845686869884097691656),(1448,864776896871931929),(1451,16711868617),(1453,16913186940),(1455,136904768676053),(1457,2629913),(1459,154487558414356),(1471,3136252754899148898312),(1472,9335174023512558469308),(1473,1261048030589878297),(1478,16711950551),(1481,136353871331448),(1493,8560302678878136598664),(1494,16711950537),(1498,3481957),(1505,9445746394417134690464),(1520,8523409190730717511816),(1527,9298194926832661831741),(1533,102762421323924269040902169),(1534,1265562078530797588),(1545,11806479192865621934111),(1546,136353871233054),(1548,12987079838376621940768),(1552,3579091739247865233428),(1563,972865490711117959),(1564,1139528917520589001),(1570,62871559003799854209179781),(1575,118210385412126),(1579,12987070831176964505632),(1585,16980582629),(1592,136904567349449),(1595,42540001948714023081895227262575886512),(1598,262470492148165809933201719312),(1599,12544240884268099248148),(1602,16912449657),(1607,12986944727637813633041),(1610,12544222866020157857817),(1612,9445746397716005183689),(1627,70126220946839223790018693),(1629,15436611648),(1635,237502900961340),(1637,13134545706772720951337),(1641,136904768757975),(1645,139104932593728),(1654,11806488200064943775769),(1678,16711950549),(1686,65289853509024612403519621),(1689,136904567349401),(1697,1878069770600489028),(1720,14905541226988472623148),(1723,1153058409375604951),(1726,626466576952128180762808254664),(1727,15385147562959034818633),(1732,93091014645392451370721300),(1735,1139536614907257008),(1737,9335079443514820132892),(1742,129757876101316),(1748,1139534415614607388),(1764,106115691282594),(1772,30527775260712291088408584),(1778,9150287705672744869909),(1780,702645113209921557),(1782,562996687027806228),(1786,15436070999),(1793,9445795929614452129967),(1817,562996686222499865),(1827,99135754568056224505733137),(1830,10330613552982870097937),(1853,27808430090378922017587208),(1860,1153060608063275196),(1861,1265567024185417748),(1862,30528070408617470642561044),(1866,9445777927860393476271),(1869,4464440851152645595156),(1881,1026935627428962436),(1884,1031444175731146949),(1885,9445872503453373489309),(1889,1387212595857367081),(1891,1139531116745236676),(1897,9150485859658302169097),(1905,1008921229388414992),(1911,122406174444903459155230726),(1912,15435874391),(1916,139104932782233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756114 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1f3c2cf80b30b45 0x1c9439389cd0ef2 0x1c543e740538e3e 0xd460a81b30f06) (w 0xa4c1d0811c80f3 0x1f3c3bd87270af2 0x15fc3c1832304a2 0x30540d980bd06de)) (q (w 0x251c01a80790172 0x26e44b089911252 0x24a203cc85b0052 0x18c5c9408982f2) (w 0x18e044888109d2 0x110c2e582531385 0x167c2d18c1907e6 0x1f3c136817b0986))) (q (q (w 0x1c9c51a89f50ef2 0x31c0d9871f0e4a 0xd4559808f089e 0x10140d98947135a) (w 0x228a047cafb136e 0x31c4dc808f0e22 0x6cc01a806312e6 0x1e404488811252)) (q (w 0xa6014899110b6 0x1f3c4dc87831829 0x2584026811f0e4e 0x26440d38029006a) (w 0x2672031c85b017e 0x2e4a03cc0051d16 0x2b42a681131a5a 0x45402388330952)))) (q (q (q (w 0x26440d3802900f2 0x30e4274885b017e 0x11e004888100c6 0x26dc1988a65036d) (w 0x144ce81ef008e 0x216c01a888100c6 0xdfc29440478052 0x20c407e813080c7)) (q (w 0x13a42568101021a 0x66c0f9878280f3 0x42c45189b90113 0x1e0a047c03512c2) (w 0x2a6a056c19b0666 0x3f41e88491075e 0x23c27489b91726 0x1dec12f408f9322))) (q (q (w 0x2aa456b880d0906 0x11a059c3270d82 0xa6014885b011e 0x1f1a023cb670cfd) (w 0x228c4dc878308ee 0x25cc4c880350216 0x9a2014c85b0052 0x241ab408f8012)) (q (w 0x3f6004835081bb 0x16d2080c0090b99 0x241a041158012 0x5760048ade82b3) (w 0x3722089c0090225 0x2423741658012 0x5de00483be82eb 0x7120bcc0091395))))) (q (q (q (q (w 0x24093417b8012 0x5f600487f4824f 0x177a0c3c0090375 0x2417741898012) (w 0x67600483048317 0xaea0d0c00904f1 0x240c141af8012 0x61600481848307)) (q (w 0xbaa0a5c0090295 0xdc444040098012 0x24a400189b7006a 0x24a4079885b0052) (w 0x8cc5d541b58052 0x4a4098805f048e 0x6e655d8314836f 0xa44b984ad09ce))) (q (q (w 0x6fe57889728377 0x139c2aa80c90279 0x1a140fb88328193 0xb2438f849300ba) (w 0x3244b980150c66 0x6d401486e10c86 0x7160e6896110b6 0x1ac01a85bb1829)) (q (w 0x26e40da8881064a 0xc940e281cb936e 0x2fea0e2c1b51102 0x73e42d8961147a) (w 0x26740e781bb0395 0x6d401a8881038a 0x24c37080148377 0x155c54441c58aba)))) (q (q (q (w 0xa401a84ad09ce 0x26dc0df81b5064e 0xa401a81c5037f 0x7160dd885b036a) (w 0x31c1de8bfd01f1 0x216c01a809312e6 0x26740df81b50052 0x6d401a81bb038a)) (q (w 0x25ca07cc96110b6 0x43c09e4047808e 0xa427381b50aaa 0x1ac05f80470396) (w 0x3e40da80351102 0x3644dc404790b6 0xa42ae809312e6 0x11c0df8047036a))) (q (q (w 0x11e42d81b5006a 0x10942ed84a70101 0x17c1e981ff005e 0x3b42778b9303ca) (w 0xbe0148047027e 0x2a4454811302bd 0x1262040c4ef0dc2 0x162405180ed8316)) (q (w 0xbc04081f703ae 0x1b8425281290dca 0x13bc09f81b50712 0x26da017c029008e) (w 0x25cc440802f1c66 0x11c42d8029027e 0x216c2ae803a805f 0x4fc4b984ef036a)))))) (q (q (q (q (q (w 0xbe0178029008e 0x26da01dc1bd06bd 0xd401780f98df2 0x4fc4b980c7036a) (w 0xbe42d8029008e 0x14ec14e817b0cc9 0x12946c7861b066a 0x1ca0afc029008e)) (q (w 0x19043f1871311be 0x171c1e083c304ea 0x31c30789a71996 0x43c051407383de) (w 0x53c039817b0592 0x1d7c5da87250e12 0x57c4ce8d890eba 0x25cc06380350d72))) (q (q (w 0x216c0148047027e 0x2204192806b005e 0x362017c1cb036a 0x4fc4b981b50aba) (w 0xa4023802f1372 0x4fc4b980c701f2 0x216c01481b5008e 0x97a014c0ff006a)) (q (w 0x2abc261402f96c6 0x1ce1678894808f 0x39ea06ccaf312ed 0x2bec4bb40f9818e) (w 0x50465d410f9376 0xf64495414f8002 0x236c491415f81ca 0x3120c5c1950002)))) (q (q (q (w 0x5a43d681e90f1a 0x25dc06383bd18fe 0x13742f9869b10be 0xb540cf86e916be) (w 0x1e0c62740c5832a 0x2d7c48d83790f8e 0x62c0628845125a 0x53c0ca815f0d72)) (q (w 0x262a062c0350052 0x57e278814f85a2 0x465d800102c6 0x25b2062c029018a) (w 0x7240b1c9970106 0x20c137418b8002 0x6ee16f8028836b 0x15fc24481f30b39))) (q (q (w 0x61c0938897104a 0x5740c68e8d0f72 0x225a0dec08305f2 0xcec43981870112) (w 0x7bc0418977037a 0x2260cf86e909ba 0x5a408b81270bc5 0x7bc044884d012e)) (q (w 0x6ec044c18b09ba 0x67c06280350c32 0x22208bc0290dd2 0xd408b8adb0282) (w 0xa4374819f018a 0x62c0da84dc8113 0x20c4b44117833e 0xb7c08b41279312))))) (q (q (q (q (w 0x3cc41c41878c32 0x213400186890faa 0xb7c0c3885110a6 0x45a0c3c19f0c32) (w 0x45e3748adb0282 0x61c08b8d7710a1 0x31401486e90112 0x22601480011976)) (q (w 0x25b457d83d91351 0x5c406c40c58002 0x3141ec845915f6 0xb4a06cc4070712) (w 0x60208bc9d715ea 0x177408b417195e2 0x275c20380d912d2 0x215434d885e81b3))) (q (q (w 0x36600080d9022f 0x25044d580b31351 0x26fc017811e8167 0xbe241804d0366) (w 0xbc05a82c11605 0x13640ed894b1376 0x62e0298b82830f 0x2940c3869b129e)) (q (w 0x12b400080b30bf2 0x76c30c84eb150e 0x1fca052c1b309b2 0x2944b289630cce) (w 0x36430c84eb150e 0x20343bd835c814b 0x26540c083270d82 0x275c2758a87014a)))) (q (q (q (w 0xbc5a340a58c32 0x25044b680c7005f 0xba0c3c04d0366 0x1d9a017c04d0366) (w 0xe1c49941b5818e 0x6d408f802f0e3e 0xc6402681b3017a 0x68c4bb41b59702)) (q (w 0x36402681b3036a 0x68e26c80a503b6 0x68c087869b030d 0x36400084d903b6) (w 0x2f43f94187814a 0x2bec4b18b810632 0x2940c3896512a6 0x174771867a817b))) (q (q (w 0x2ccc005871f0cc6 0x37c06e85650aa2 0x186436d8b810c86 0x255c02680f910ee) (w 0x17740b889d712d2 0x275c05280bd12d2 0x176000811701b2 0xf64087869b0189)) (q (w 0x57c12240a5813e 0x34a05ec0a50002 0x2f40c08af1032a 0x217a04fc0a5013e) (w 0x13a04fc09f0476 0x2e0c05688611122 0x42c03981b3009a 0xd404f82cd00fa))))))) (q (q (q (q (q (q (w 0x2ca027c0890052 0x401a82cd0d36 0x1bfa039c0290366 0x2e46b8873b007e) (w 0x299c53b8aa70186 0x7bc2fa863d064e 0x25744ad895912c6 0x40278073125e)) (q (w 0xd4014809f00ba 0x26ea027c0890366 0x3764442807d0316 0x253c4b289a1009a) (w 0xa404f805d009e 0x13e04481b3006a 0xbc06380ad0ecd 0x20c49e402f809a))) (q (q (w 0x174166802f1266 0x2240278035013e 0xa400082a70052 0x25dc04189a0805f) (w 0x13c017807392ca 0xa4044809f00ba 0x376443d402f806a 0x2da00ec997003a)) (q (w 0x2624028804f8aaa 0x14636d86b90972 0x1f6014807d10ed 0x1f4027c093009d) (w 0x400e80511bb2 0x7601486b90972 0x842028c10b113d 0xc7c15c81f1156a)))) (q (q (q (w 0xd140f7872103da 0x1f4c67680510bf2 0x76c3bd87430e16 0xc9c360880d100e) (w 0x1364026801d0302 0x760148001006a 0x13e25c86b9009d 0x13c0c083270b75)) (q (w 0x87c0c6810b112a 0x744ad89570dce 0xa404f805d0002 0x760178089006a) (w 0x12e4014855700f5 0x221405f813680a3 0x7bc0c6818100a2 0x134373821f009e))) (q (q (w 0x26ac4b289951342 0x27c02e8001003a 0xbc04480350052 0x21e46c98132803b) (w 0x12a027c96b01f2 0x2c1b780990632 0x544412889710fa 0x21cc6d4807f02aa)) (q (w 0x70c0c988968097 0x11945e188250e12 0xab415882b50ebe 0xfdc6c488d30776) (w 0xc9405f814903f2 0x20c499804b0286 0x76c0b1804f03de 0x13c40338cd30bde))))) (q (q (q (q (w 0x426c804d024e 0x1b6c04f805d0712 0x12c00082a68097 0x209429e88968097) (w 0x49c27886e715e2 0x13c4373853c809f 0x13c4ab8823112a 0x20343bd873719da)) (q (w 0x12c0c083270d82 0x174017801d00e6 0x22401a8029013e 0x760148001022e) (w 0xa40cf84231259 0x3082017c01d080a 0x6cc4ba86370fca 0x12c57d83dc8097))) (q (q (w 0x220c3538b028097 0x13d44dd88a50b92 0xae4777404f895a 0x1d0c3858a67007e) (w 0x20340f785f51ae2 0x2274448889f0656 0x6cc3338a770d82 0xfc4d74051864e)) (q (w 0x1cec05c83971826 0x17d449881190ee6 0x229c029804303de 0x1444d5894f1342) (w 0x76c085804f064e 0xf9c00084d9000a 0x12a01fc1b30352 0xfe1f3803f0216)))) (q (q (q (w 0x265444d845d0b75 0x604193813f0216 0x2bc44b4404b87ce 0xfc0c0804b0356) (w 0x741f38035005e 0xa400081170052 0xe140c1401d81fe 0xbe00e888c8053)) (q (w 0xd63768e950339 0xd4342864702c9 0x4c201ac6ed0c0a 0xba01fc05f00aa) (w 0x744c3801d0de2 0x2a025c69d003b 0x15bc250404f8946 0x12c1a5802e80a3))) (q (q (w 0x3c4bb401d803a 0x2fc0b6402f803a 0x46c456404b803a 0x1a5400e4053809a) (w 0x17634c801c80ab 0x47a03dc1b10b31 0x3a203ec0490362 0x3c4c3407f9566)) (q (w 0x3e00e8977132a 0x9ec10e810d0481 0x20e10c81e705aa 0x101406480930371) (w 0x782044c4ad09ce 0x1f408f8837007a 0x78401182f4807b 0x3ec1dc801b106e)))))) (q (q (q (q (q (w 0x1c49681b3007a 0x12b41fd89bb132a 0x1a8c3fd87270106 0x12e410c81e7003a) (w 0x10144d5800f130e 0x25dc09d89a08037 0x1b840448011002a 0x8644c389bb07f6)) (q (w 0x15400d89ab03ce 0x7435187f1080a 0x1a1435981848037 0x3240a38eb308fa) (w 0x1b844e985551576 0x8e2f784050dd6 0x56370828f0029 0xf64a68007108d))) (q (q (w 0x12e41ad80a11329 0x7420289bb007a 0x8c00a894c807b 0x744d5803d1376) (w 0x7400d8695080a 0x64200ac01d0d32 0x8d4487820f07ca 0x211c6ce81e90772)) (q (w 0x1d0c02686010c86 0x21a00dc49d0ff6 0x3a2475d800b0cc2 0x99c458834f02ee) (w 0x21e449085630dc6 0x1804021826a8047 0x1c9c0268405011a 0x1c2c0f782b90e86)))) (q (q (q (w 0xf600e849d0ff6 0x218440c8ec300c5 0x5e418781648087 0x313c37180430ac6) (w 0xf40c6819b0362 0x12743fd870b0046 0x6cc025801d0036 0x6c4ca89a1007a)) (q (w 0x15400789bb1356 0x101400e80150c02 0x1ca007c055130e 0x1c9c202801b00a6) (w 0x261c00e849d0ff6 0x1544d589bb001e 0x4c2007c05d002a 0x18407181090206))) (q (q (w 0x20c4c34015857a 0x8e024807a8037 0x29a00dc01b1259 0x5401189a103de) (w 0xe6c0178885114e 0x261c4d984050096 0x1c2c3a1804d0c02 0x12743f889cd0ff6)) (q (w 0x19c200ac01d0036 0xd2011c01d017e 0x65c41b87f70956 0x1cc4bb80c71d36) (w 0x8c44281d1043e 0x2654376810b114e 0x24b44c3801b002a 0x1544d5800f080a))))) (q (q (q (q (w 0x42c4c34015803a 0x23c55e8eb88047 0x25dc00383130bae 0x16e400982bd03ce) (w 0x2cd42058a3e8027 0x4c06383cb03d2 0x261c4d98033129a 0x79c01188a70332)) (q (w 0xc9c00e89ab080a 0x15406589868027 0x7400a80130566 0x7434c8055001e) (w 0x139c2aa813c801f 0x7434b800e8027 0xbb2007c01d0602 0x5600580450b0e))) (q (q (w 0x2594011c1050051 0x6c4d54029930e 0x15441b5401b80aa 0x1a1c44280dd0daa) (w 0x278c1fd83ff0876 0x25941fa82190156 0x79c35187fb0e16 0x26ec4c3801d1356)) (q (w 0x6e007801b00aa 0xfd449681e30051 0x1544d5800f12ca 0x13a41c782f48053) (w 0x2c6a017c3f5066e 0x1c7c51a89f50b82 0xbc4bb844f018e 0x78c05589a10d1a)))) (q (q (q (w 0x6c2f780290366 0x26ac007896507ea 0x41401f402980aa 0xa44ca84a50716) (w 0x17bc02a89ab12ca 0x261a00dc00f0036 0x1a6400d802980aa 0x17c17a401b803a)) (q (w 0x24b2017c4e9035e 0x200a019c01d0122 0x5f417a822b1d8e 0x268201ac3f509d2) (w 0x1fe435185fd00ca 0x7438f872513ea 0xf40d98118807b 0x259401a8977018e))) (q (q (w 0x1a45f0403f9356 0xfc4ca84ef020a 0x31c01e89e1106e 0xfd4019803512ee) (w 0x3c02a89ab12ca 0x321400e401b8036 0x1541ad401b8036 0x7400d88cb0036)) (q (w 0x265409f89768037 0x3114098403392ca 0xd60e082d9019a 0x6e00e86970035) (w 0x261c10c88d70045 0x3c4b289ab125a 0xbc4bb402380aa 0x25940118afb130e)))))))) (q (q (q (q (q (q (q (w 0x15400d800f1356 0xd2011c01d0d32 0x1a5c011402f8952 0xb545294023803a) (w 0x13bc1fa8c76806b 0xcd425286ed027e 0x25940f5898705aa 0x8c4ca892d001e)) (q (w 0x1a6400e80550f16 0xcc4c3403d803a 0x174011800f00aa 0x4fc4c34033818e) (w 0x26540078965007f 0x10e011805d00aa 0x6c02187b312ed 0x664511404380aa))) (q (q (w 0x1be4291803b114e 0x221401f8977130e 0x1544b289950086 0xf4193805d0066) (w 0x8e00d800f0046 0xce00783a90039 0x298c4428079130d 0x98400e403b914e)) (q (w 0x20dc082802e807b 0x24b423b871f1c9a 0x261c03880c715f6 0x1ae4453803b12ee) (w 0xbe531888512ca 0x168c2be8b0b18f9 0x2c435d863b0b3e 0x1c9c3e5823f1262)))) (q (q (q (w 0x1a8c3fd87f10ff2 0x26cc00289a10bfa 0x66c00e8965129e 0x15f42234005805e) (w 0x1f1c6108e4d18ae 0xf419784770e3e 0x1c406381dd15ee 0xbc0cd800512ee)) (q (w 0x3c01989950d72 0x1a6402a80230036 0x3fc00e8301003a 0x1600e86990052) (w 0x1afa007c55d00fd 0x14283401b800a 0xb8406a82fa803b 0x1a6400e4023800a))) (q (q (w 0x86c0188242803b 0x1ed2017c1cd0053 0x260a019c0050072 0xe454d401b8036) (w 0xee4dc80050066 0x1a7c226403d8066 0xf4000861916be 0x2d7c000844d1de2)) (q (w 0x33a01fc03d0c32 0x144fa89cd160a 0x11633b82468087 0x71c61b85a50261) (w 0x1912024c00501ae 0x1417b404b8d6e 0x15600282fa80a7 0xbfa02ec00505f9))))) (q (q (q (q (w 0x1406a405f800a 0x18e00280e680c3 0xcfa032c00505b9 0x141aa4069800a) (w 0x1e600284c880e7 0x3f203dc0050995 0x1426f407d800a 0x20e002810080ff)) (q (w 0x452043c00509c1 0x140ac4089800a 0x23e00284fc811b 0x1412048c0050a05) (w 0x14078409f800a 0x29600282c28143 0x1182053c0050a59 0x142a540ab800a))) (q (q (w 0x2c60028576815b 0x173a059c0050b55 0x142f240b7800a 0x2f600281748173) (w 0xd4a05fc0050c29 0x1424040c3800a 0x31e0028668818b 0x19ba01cc0050071)) (q (w 0x1429040c9800a 0x33600283488197 0x342067c0050d55 0x142ad40d1800a) (w 0x2be00280ae81a7 0x38206ac005068d 0x140fe40d7800a 0x376002812081b3)))) (q (q (q (w 0x100a03bc00500ed 0x140fd40df800a 0x5e002801681c3 0x9c2071c0050829) (w 0x1416b40e7800a 0x3c6002812e81d3 0x10a002c0050295 0x4c2021c9cd1612)) (q (w 0x1b9c13240d781ae 0x3ee278841881f3 0x106202cc05900e9 0x26da03ac03f0a1e) (w 0x221c4d340fd8302 0x12c26d41019246 0xbc069404b96b6 0x3a406c803f109a))) (q (q (w 0x80c0e6800881a7 0x1942458103811a 0x25d2084c0e701b2 0x364032803f0206) (w 0x40c4db410f81ce 0x40e07380d900ca 0x220c08587e50175 0x80c046807d1326)) (q (w 0x40c07d81a50012 0x39c06c80650066 0x12a081c10f0212 0x4c2025c1030066) (w 0x2ce06c80b301c6 0x38e01c810d022e 0x36442d802f0165 0x2cc6f680b8805f)))))) (q (q (q (q (q (w 0x7401781a50052 0x2d406c80d301c6 0x25b200ec04b01d2 0xbe01c803f04de) (w 0x94a05cc0391535 0x4ac1c9811d0082 0x2e43e0816f025a 0x119c22485170f2e)) (q (w 0x1cbc0b98b1d029a 0x331c3b9871f0f8e 0x22042988361098a 0x2d418c89471322) (w 0xbc00e801701d2 0x13640ed80330096 0x734004820300fa 0x106073806501b2))) (q (q (w 0xac00f804501e1 0x104354810501d6 0x734004820300fa 0x39c06c8065007e) (w 0x7e00e811101d2 0xcc00f80fb0075 0x325403683ac803f 0x201c2248a0718fa)) (q (w 0x1b042338571098a 0x2b5c0ed893710ea 0x16f406d85311552 0x3a405a80e70632) (w 0x7c017801d002e 0x3a405a82e30096 0x1f40888075080a 0x7c00d80090406)))) (q (q (q (w 0x12c00e802f0066 0x39c0e6806501b2 0x1b1413a81608077 0x15d44f3880b0892) (w 0x51426287c70f5e 0x22141b0802700a2 0x253c4ca8987076a 0x24101807d0076)) (q (w 0x19401f85bd039a 0x2d4073831901b2 0x7c025801701d2 0x4c200ec01d005e) (w 0x3a403280ad01a2 0xcc00f801a804f 0x87200dc01d01f2 0x7616a80830406))) (q (q (w 0x9c422838110d5 0xc6408680050166 0x12c017801b01ce 0x2d4406d892c803f) (w 0x7448e891f108a 0x73401480b3004e 0x3a405a80e701b2 0x9e00f802f0036)) (q (w 0x73407c801d0cf1 0x7c00d80e701b2 0x125c027401b804e 0xa54118401d813a) (w 0x1c9c4e687cf13ce 0x1d243d280370e3e 0xac41568531078a 0x14c4410824d056a))))) (q (q (q (q (w 0xe46998116803f 0x23045954027807a 0xf401c8ab118c6 0x250434d894e8053) (w 0x5c00f814e8067 0x6c01384d903b6 0xe401780290066 0xde298814e803f)) (q (w 0x7a402685f90471 0x1e0c021898b12ae 0xf4638802f0072 0x9344ca403b8036) (w 0xdc01d403f92ca 0x1dd43bc8a9f0f96 0x7c01f85790ee6 0x76c01c86190066))) (q (q (w 0xbc01e8c7109b2 0x6e014801b004e 0xe400d810b04b5 0x29a00dc03d13ae) (w 0xe419e401f86ca 0x2c02013c69d0036 0xe44d580270036 0xe420b801b804e)) (q (w 0xf40a0801b125a 0x31c05581308037 0x1840318130804f 0x18c07080548053) (w 0x216c0528b93005f 0x19434a897301fe 0x8f2019ca4d0036 0xde032810d005e)))) (q (q (q (w 0x4c2019c0330801 0x258201cc0bf00f6 0x37c57481e70616 0x2d418c89f5134e) (w 0x2b5c3e3869b0caa 0x296c29882511842 0x228c4db836f0afe 0x267400b810b0072)) (q (w 0x2ea01cc01b021a 0x29401c88811492 0x1a54494899106ea 0xce526801b0066) (w 0x1940868005004d 0xe606880d6804f 0x260c4c880a50041 0xcc06e869510b6))) (q (q (w 0x56c06640218036 0x8f2019c08f02ba 0x43401c807f01c2 0x8435086f50077) (w 0x25ac1b18878807b 0x35fc3e3403f8036 0x6b42cf887310e2 0x21ec07786c08083)) (q (w 0xfe43f9869b17de 0x8ec01f80410afe 0x13d41a68001002e 0x202c5848078807f) (w 0x2fec0b487af03d2 0x2114186886b0182 0xfc49089231236 0x1ab41a684f5050e))))))) (q (q (q (q (q (q (w 0x6540008b5f0e7a 0x191400d803d0042 0x59c010403d8042 0xf601083d9007a) (w 0xf601e80e50041 0xf401080a50475 0x9ca01ec01b01fe 0xf402b403f9482)) (q (w 0x8432280210002 0x29c01440218d3a 0x4a40768c98807b 0x4c37084ef094a) (w 0x4406140418036 0x20402081850b0e 0x2dc12582088083 0x1a545c6899c8087))) (q (q (w 0x1a7400d802112f6 0x1b342498e02808b 0x4604686e10022 0x157404f827d0015) (w 0x42005c1ab00ce 0x216a008c08d058a 0x1a5409280ff171a 0x4a401a404b8042)) (q (w 0x2ac11e4035894a 0x102027c065021a 0x1a402f40418dc2 0x6dc098818501c2) (w 0x622028c1050072 0x1294277860f196e 0x13bc086805080af 0x4a402040518042)))) (q (q (q (w 0x28e40ab80a28083 0x186370855d00e6 0xc404582c50039 0x23422f802903ae) (w 0x274c456821f1afa 0x1b8405484ad0d6a 0x14aa00ec4e70036 0x4444b08de500d6)) (q (w 0x1a666d892880cf 0x25cc1de82f31535 0x25840278037011a 0x1b8402283090082) (w 0xde010859101fa 0x1074016802b00b9 0x2a425280990226 0x55a015c6e109de))) (q (q (w 0xac00880a300de 0x1840eb8b9300b6 0x6ac27784a50dca 0x1942c880fd0dc2) (w 0x2d402140118216 0x3dc1de804d16fe 0x2c44b980c312c2 0x157403980770016)) (q (w 0x6c37081110126 0x11403389728017 0x2c00e802b958e 0x164407e86e1008a) (w 0x4441c48011006e 0x4c015400b8042 0x440058589001e 0x1b840888389006e))))) (q (q (q (q (w 0x2e010859101fa 0x164407e80030021 0x2c0018068801f 0x164434a80fd0096) (w 0x90400440038042 0x269c04682010432 0x17fc2f9804f021a 0x334c007896100ca)) (q (w 0x3f409280030bde 0x44402280210b22 0x28aa001c6950096 0x38402c805f1da6) (w 0x1443aa80391726 0x84079810d1252 0x8402b8a9a8017 0xdbc21f804a801f))) (q (q (w 0x5fc23486fc8023 0xef408e80850e3a 0x4e1b7804d008a 0x4c2c0817f0109) (w 0x12c02689470022 0x11434a8961077a 0xef4025804d0ec6 0x3c022869512c2)) (q (w 0x3cc49480f70016 0x44401080c512e6 0x228c0ed80030096 0x48c33240118d2a) (w 0x4a40bd8005006a 0x1601086ed00ae 0x139c268810d0051 0x148c29f8973095a)))) (q (q (q (w 0x26d2009c0210ba2 0x4444b98de50a7e 0x151c00a401d9102 0x18c057874d073a) (w 0x139c05082c70156 0x754769801d095a 0x4c49486ed017a 0x22040c7800f12c2)) (q (w 0x8445180650022 0x1ae434a804b008a 0x845c6801b0006 0x15c4d3400f8216) (w 0x2c2ff85f512c2 0x24a4025811101ee 0x84022800f01e6 0x72005c10b0d2a))) (q (q (w 0x1401389611da6 0x1601080bd03aa 0x17d44b080570201 0x4c49480050bfe) (w 0x220401088a3031e 0x1a54025800b0216 0x334c00780450006 0x1bd4010800f0bde)) (q (w 0x5aa001c69d0d2a 0x1a5c4dc40058dce 0xc4d5400b8006 0x90c0048086801f) (w 0x2610c806501c2 0x79c00482f502a5 0x26005800f0006 0x14c09880310341)))))) (q (q (q (q (q (w 0x26e2005c0650046 0x2652004c0030012 0x2c02007c003175a 0x44d589650352) (w 0xf2008c0030012 0x1c017807f0016 0x2e001806512ee 0x202c00c89eb0f81)) (q (w 0xa0466387af0e5e 0x217c1968bfb02d2 0xec39e88851bd2 0x323c2cf869f130e) (w 0x8b46a182370f8e 0x6541ec89bb00e2 0x253c4d984b9002e 0x17cc0058405127e))) (q (q (w 0x268400480011356 0x2e00d80030022 0x2c4ca80050011 0x16001892d0006) (w 0x1600280e50011 0x217c4bb80070191 0x1a6405240098006 0x26e2005c01b000a)) (q (w 0x2594004800b04aa 0x4fc012400b8006 0x26e2008c00312ca 0x2c4ca8011001e) (w 0xc4bb800312ca 0xa400f83288017 0x1e403f8319016a 0x32442f804d002e)))) (q (q (q (w 0x4e2007c0050006 0x69c29c810d020e 0x22144dd83190052 0x33c048807900aa) (w 0x32442f800f125a 0x2c003899500ca 0x3e00189770006 0xc42f80dd1259)) (q (w 0x5c02688688023 0x34744dc4013800a 0x3c00589770026 0x32009c0030012) (w 0x2f402a89b9031a 0x1c49685ff026a 0x13400789a112ee 0x194009800b0012))) (q (q (w 0x1e00d80050006 0x6c00180a51329 0x12e40034009800a 0x261c004809a8017) (w 0x2600189b90d32 0xc4b280570f69 0x1fec39380171706 0x241d5885f0d46)) (q (w 0x26e42fe8699130e 0xc00289a1125a 0x1eac00340098036 0x20dc0248885065a) (w 0x3d438787891c8e 0x1c45ab8965127e 0x217c77c84f91376 0x26ac2fa84d9014a))))) (q (q (q (w 0x1400189a10002 0x36005801b000e 0xc0068b8d1329 0x360018009125a) (w 0x240068001049d 0x361c480098006 0x1a007c0dd0011 0x340084013807e)) (q (w 0x26e40658008801b 0x600080118006 0x2bfc0388097106d 0x1ba44d0803301aa) (w 0x440018005000e 0x5600d80090016 0x1cbc03c83190031 0x1ec40f48483090e))) (q (q (w 0x5a40238013012a 0x22141da81d918fe 0x229c0c680151bd2 0x17fc08586e90112) (w 0x26844d58995127e 0x10144c381db129e 0x1c008819f009a 0xc004800d001e)) (q (w 0x400d80050016 0x1600180011bea 0x1400488870021 0xc000824e800b) (w 0xa 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h75 h91 h92 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756114 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,(R u1 Z6 1),(R u1 Z6 1)⟩,Z927,Z1814,Z2667⟩,⟨⟨(R Z297 u69 69),Z3958,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1109 85),Z2011,(R u120 Z2909 120)⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z4038,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,(R u91 (R u75 Z1379 75) 91),Z2264,Z3327⟩,⟨⟨(R u75 Z761 75),Z4128,(R u75 Z761 75),(R u75 Z761 75)⟩,Z1587,Z2402,Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3903,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z980 91),Z1868,Z2688⟩,⟨⟨Z404,Z3975,Z404,Z404⟩,(R u85 Z1167 85),Z2052,Z3052⟩,⟨⟨(R u75 Z592 75),Z4071,(R u75 Z592 75),(R u75 Z592 75)⟩,Z1510,Z2325,Z3434⟩,⟨⟨Z787,(R Z4147 u127 127),Z787,Z787⟩,(R Z1653 u92 92),(R (R Z2460 u44 44) u64 64),Z3690⟩⟩,⟨⟨⟨Z150,Z3922,Z150,Z150⟩,Z1038,Z1905,(R Z2777 u56 56)⟩,⟨⟨Z472,Z3997,Z472,Z472⟩,Z1216,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z670 u69 69),Z4089,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1533,Z2352,Z3514⟩,⟨Z811,Z1729,Z2557,Z3752⟩⟩,⟨⟨⟨Z184,Z3940,Z184,Z184⟩,(R u85 Z1065 85),(R u101 Z1941 101),(R u120 Z2839 120)⟩,⟨⟨Z502,(R Z4016 u127 127),Z502,Z502⟩,(R u121 Z1271 121),(R u75 Z2205 75),(R u120 Z3304 120)⟩,⟨⟨Z718,Z4111,Z718,Z718⟩,Z1551,Z2373,Z3570⟩,⟨(R u85 (R u65 Z862 65) 85),Z1762,Z2636,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,Z932,Z1831,Z2676⟩,⟨⟨Z331,Z3962,Z331,Z331⟩,Z1128,Z2029,(R u121 Z2940 121)⟩,⟨⟨(R u75 Z556 75),Z4042,(R u75 Z556 75),(R u75 Z556 75)⟩,(R u21 Z1455 21),Z2268,Z3337⟩,⟨⟨(R u75 Z769 75),Z4133,(R u75 Z769 75),(R u75 Z769 75)⟩,Z1606,Z2415,Z3653⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3909,(R u65 Z69 65),(R u65 Z69 65)⟩,Z995,(R u37 Z1874 37),(R u120 Z2692 120)⟩,⟨⟨(R u65 Z437 65),Z3981,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1180,(R u120 Z2056 120),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z617 u92 92),Z4076,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1514,Z2333,Z3445⟩,⟨⟨Z791,Z4152,Z791,Z791⟩,(R Z1657 u92 92),Z2470,Z3708⟩⟩,⟨⟨⟨Z159,Z3927,Z159,Z159⟩,(R u21 Z1044 21),(R u37 Z1909 37),(R u120 Z2793 120)⟩,⟨⟨Z478,Z4001,Z478,Z478⟩,Z1220,Z2154,Z3193⟩,⟨⟨Z690,Z4098,Z690,Z690⟩,Z1539,Z2358,Z3521⟩,⟨Z815,Z1749,(R (R Z2565 u49 49) u58 58),Z3760⟩⟩,⟨⟨⟨Z189,Z3944,Z189,Z189⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),(R u120 Z2887 120)⟩,⟨⟨Z506,Z4022,Z506,Z506⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2251,(R u120 Z3308 120)⟩,⟨⟨Z722,Z4115,Z722,Z722⟩,Z1557,Z2379,Z3603⟩,⟨Z883,Z1771,(R Z2644 u123 123),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,Z943,(R Z1843 u44 44),(R u120 Z2680 120)⟩,⟨⟨(R Z348 u69 69),Z3967,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1132 21),(R u120 Z2043 120),(R u121 Z2944 121)⟩,⟨⟨Z565,Z4048,Z565,Z565⟩,(R u85 Z1482 85),Z2276,Z3373⟩,⟨⟨Z779,Z4138,Z779,Z779⟩,(R (R Z1629 u28 28) u64 64),Z2435,Z3660⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3913,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R Z1010 u28 28),(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3987,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1193,(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨⟨(R Z643 u5 5),Z4080,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1519,Z2341,Z3460⟩,⟨⟨Z795,Z4158,Z795,Z795⟩,(R u101 (R u65 Z1692 65) 101),Z2484,Z3715⟩⟩,⟨⟨⟨Z174,Z3931,Z174,Z174⟩,(R u21 Z1050 21),(R u37 Z1915 37),Z2797⟩,⟨⟨Z491,Z4006,Z491,Z491⟩,(R u120 Z1224 120),(R Z2166 u122 122),(R Z3206 u122 122)⟩,⟨⟨Z698,(R Z4102 u127 127),Z698,Z698⟩,Z1543,Z2365,Z3545⟩,⟨Z819,Z1753,Z2583,Z3776⟩⟩,⟨⟨⟨Z262,Z3949,Z262,Z262⟩,(R u21 Z1080 21),(R u101 Z1985 101),(R u120 Z2894 120)⟩,⟨⟨Z511,Z4026,Z511,Z511⟩,(R (R Z1314 u28 28) u58 58),Z2255,Z3317⟩,⟨⟨(R Z745 u11 11),Z4119,(R Z745 u11 11),(R Z745 u11 11)⟩,Z1569,Z2385,Z3614⟩,⟨Z899,Z1797,Z2649,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3896,(R u1 Z41 1),(R u1 Z41 1)⟩,Z969,Z1862,(R u120 Z2684 120)⟩,⟨⟨Z400,Z3971,Z400,Z400⟩,(R u85 Z1156 85),Z2048,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z4067,(R (R (R Z588 u11 11) u28 28) u44 44),(R (R (R Z588 u11 11) u28 28) u44 44)⟩,Z1500,(R u101 Z2304 101),Z3386⟩,⟨⟨Z783,Z4142,Z783,Z783⟩,Z1635,Z2450,Z3666⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3918,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R Z1015 u28 28),(R u101 Z1895 101),Z2753⟩,⟨⟨Z462,Z3993,Z462,Z462⟩,(R Z1206 u56 56),Z2117,Z3158⟩,⟨⟨Z651,Z4084,Z651,Z651⟩,Z1527,Z2345,Z3506⟩,⟨⟨Z805,(R Z4166 u127 127),Z805,Z805⟩,Z1712,(R u121 Z2516 121),Z3746⟩⟩,⟨⟨⟨Z179,Z3935,Z179,Z179⟩,(R u85 Z1060 85),(R u101 Z1935 101),Z2824⟩,⟨⟨Z498,Z4012,Z498,Z498⟩,(R u120 Z1228 120),Z2170,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z709,Z4106,Z709,Z709⟩,Z1547,Z2369,Z3564⟩,⟨Z825,Z1757,(R Z2592 u122 122),Z3783⟩⟩,⟨⟨⟨Z287,Z3953,Z287,Z287⟩,(R u85 Z1104 85),(R u101 Z1996 101),(R u120 Z2901 120)⟩,⟨⟨(R u75 Z545 75),Z4032,(R u75 Z545 75),(R u75 Z545 75)⟩,(R (R Z1337 u92 92) u122 122),Z2259,Z3322⟩,⟨⟨(R Z749 u11 11),Z4124,(R Z749 u11 11),(R Z749 u11 11)⟩,(R u91 Z1580 91),Z2389,Z3618⟩,⟨Z922,Z1801,Z2657,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3874,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z929,Z1817,(R Z2668 u56 56)⟩,⟨⟨Z300,Z3959,Z300,Z300⟩,(R u85 Z1110 85),Z2016,(R u120 Z2910 120)⟩,⟨⟨(R u75 Z551 75),Z4039,(R u75 Z551 75),(R u75 Z551 75)⟩,(R u91 (R u75 Z1384 75) 91),Z2265,Z3328⟩,⟨⟨(R u75 Z762 75),Z4130,(R u75 Z762 75),(R u75 Z762 75)⟩,(R u91 Z1591 91),Z2408,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3906,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z982 91),Z1869,Z2689⟩,⟨⟨Z405,Z3978,Z405,Z405⟩,(R u85 Z1168 85),(R u120 Z2053 120),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u75 Z595 75),Z4072,(R u75 Z595 75),(R u75 Z595 75)⟩,Z1511,Z2329,Z3436⟩,⟨⟨Z788,Z4148,Z788,Z788⟩,(R Z1654 u92 92),(R (R Z2461 u44 44) u64 64),Z3691⟩⟩,⟨⟨⟨Z155,Z3923,Z155,Z155⟩,(R Z1039 u92 92),(R u37 Z1906 37),(R u120 Z2790 120)⟩,⟨⟨Z473,Z3998,Z473,Z473⟩,(R u120 Z1217 120),(R (R Z2143 u44 44) u58 58),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z671,Z4090,Z671,Z671⟩,Z1536,Z2354,Z3515⟩,⟨Z812,Z1732,Z2560,Z3756⟩⟩,⟨⟨⟨Z186,Z3941,Z186,Z186⟩,(R u85 Z1066 85),Z1957,(R u120 Z2842 120)⟩,⟨⟨Z503,Z4017,Z503,Z503⟩,(R u121 (R u91 Z1274 91) 121),(R u75 Z2214 75),(R u120 Z3305 120)⟩,⟨⟨Z719,Z4112,Z719,Z719⟩,Z1552,Z2374,Z3598⟩,⟨(R u85 (R u65 Z868 65) 85),Z1763,Z2639,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,Z933,Z1834,Z2677⟩,⟨⟨Z332,Z3963,Z332,Z332⟩,Z1129,(R Z2034 u56 56),(R u121 Z2941 121)⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z4043,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,(R u21 Z1461 21),Z2269,Z3339⟩,⟨⟨Z774,Z4134,Z774,Z774⟩,Z1608,Z2421,Z3654⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3910,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1001,(R u37 Z1875 37),Z2693⟩,⟨⟨(R u65 Z440 65),Z3982,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1182,(R u120 Z2057 120),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z619,Z4077,Z619,Z619⟩,Z1515,Z2335,Z3449⟩,⟨⟨Z792,(R Z4153 u127 127),Z792,Z792⟩,(R Z1658 u92 92),Z2474,Z3710⟩⟩,⟨⟨⟨Z160,Z3928,Z160,Z160⟩,(R u21 Z1046 21),(R u37 Z1910 37),(R u120 Z2794 120)⟩,⟨⟨Z484,Z4002,Z484,Z484⟩,(R u120 Z1221 120),Z2156,Z3200⟩,⟨⟨Z693,Z4099,Z693,Z693⟩,Z1540,Z2359,Z3522⟩,⟨Z816,Z1750,(R Z2567 u58 58),Z3762⟩⟩,⟨⟨⟨Z191,Z3946,Z191,Z191⟩,Z1076,(R u37 Z1962 37),(R u120 Z2888 120)⟩,⟨⟨Z507,Z4023,Z507,Z507⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2252,Z3309⟩,⟨⟨Z723,Z4116,Z723,Z723⟩,Z1561,Z2380,Z3609⟩,⟨Z894,Z1773,(R Z2645 u123 123),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,Z946,(R Z1844 u44 44),Z2681⟩,⟨⟨(R Z352 u69 69),Z3968,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1133 21),(R u120 Z2045 120),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z576,(R Z4049 u127 127),Z576,Z576⟩,(R u85 Z1488 85),(R u37 Z2278 37),Z3380⟩,⟨⟨Z780,Z4139,Z780,Z780⟩,(R Z1630 u64 64),Z2437,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3915,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1011 u28 28),(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z450 65),Z3988,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1196,(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨⟨Z645,Z4081,Z645,Z645⟩,Z1520,Z2342,Z3467⟩,⟨⟨Z796,(R Z4160 u127 127),Z796,Z796⟩,(R u101 (R u65 Z1698 65) 101),Z2485,Z3716⟩⟩,⟨⟨⟨Z176,Z3932,Z176,Z176⟩,(R u21 Z1052 21),(R u101 Z1932 101),Z2804⟩,⟨⟨Z492,Z4007,Z492,Z492⟩,Z1225,(R Z2167 u122 122),(R Z3207 u122 122)⟩,⟨⟨Z700,Z4103,Z700,Z700⟩,Z1544,Z2366,Z3546⟩,⟨Z822,Z1754,(R Z2588 u122 122),Z3778⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3950,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1085 21),(R u101 Z1986 101),(R u120 Z2897 120)⟩,⟨⟨(R u91 (R u75 Z541 75) 91),Z4027,(R u91 (R u75 Z541 75) 91),(R u91 (R u75 Z541 75) 91)⟩,Z1319,Z2256,Z3318⟩,⟨⟨(R Z746 u11 11),Z4121,(R Z746 u11 11),(R Z746 u11 11)⟩,Z1573,Z2386,Z3615⟩,⟨Z901,Z1798,Z2650,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3897,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z970 91),Z1865,(R u120 Z2685 120)⟩,⟨⟨Z401,Z3972,Z401,Z401⟩,(R u85 Z1157 85),(R u120 Z2049 120),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4068,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,Z1501,(R u101 Z2310 101),Z3417⟩,⟨⟨Z784,Z4143,Z784,Z784⟩,Z1640,(R (R Z2456 u44 44) u64 64),Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3919,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1018,(R u101 Z1896 101),Z2770⟩,⟨⟨Z463,Z3994,Z463,Z463⟩,Z1213,Z2135,Z3178⟩,⟨⟨Z654,Z4086,Z654,Z654⟩,Z1529,Z2346,Z3509⟩,⟨⟨Z806,(R Z4167 u127 127),Z806,Z806⟩,Z1724,Z2537,Z3747⟩⟩,⟨⟨⟨Z180,Z3937,Z180,Z180⟩,(R u85 Z1061 85),(R u101 Z1936 101),Z2826⟩,⟨⟨Z499,Z4013,Z499,Z499⟩,Z1229,(R (R (R Z2192 u11 11) u41 41) u44 44),(R u120 Z3301 120)⟩,⟨⟨Z710,Z4107,Z710,Z710⟩,Z1548,Z2370,Z3566⟩,⟨Z830,Z1758,(R Z2593 u122 122),Z3795⟩⟩,⟨⟨⟨Z288,Z3954,Z288,Z288⟩,(R u85 Z1106 85),(R u101 Z1997 101),(R u120 Z2906 120)⟩,⟨⟨(R u91 (R u75 Z546 75) 91),(R Z4033 u127 127),(R u91 (R u75 Z546 75) 91),(R u91 (R u75 Z546 75) 91)⟩,(R (R Z1338 u92 92) u122 122),Z2260,Z3323⟩,⟨⟨(R u75 Z751 75),Z4125,(R u75 Z751 75),(R u75 Z751 75)⟩,Z1582,Z2390,Z3619⟩,⟨Z923,Z1808,Z2661,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,Z930,Z1818,(R u120 Z2674 120)⟩,⟨⟨Z305,(R Z3960 u127 127),Z305,Z305⟩,(R u85 Z1111 85),Z2020,(R u120 Z2911 120)⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z4040,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2266,Z3331⟩,⟨⟨(R u75 Z767 75),Z4131,(R u75 Z767 75),(R u75 Z767 75)⟩,(R u91 Z1596 91),Z2409,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3907,(R u65 Z67 65),(R u65 Z67 65)⟩,Z985,Z1870,(R u120 Z2690 120)⟩,⟨⟨(R u1 Z411 1),Z3979,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1169 85),(R u120 Z2054 120),Z3095⟩,⟨⟨(R u75 Z598 75),Z4073,(R u75 Z598 75),(R u75 Z598 75)⟩,Z1512,Z2330,Z3437⟩,⟨⟨Z789,Z4149,Z789,Z789⟩,(R Z1655 u92 92),Z2462,Z3692⟩⟩,⟨⟨⟨Z156,Z3925,Z156,Z156⟩,(R Z1040 u92 92),(R u37 Z1907 37),(R u120 Z2791 120)⟩,⟨⟨Z474,Z3999,Z474,Z474⟩,(R u120 Z1218 120),Z2147,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z678,Z4093,Z678,Z678⟩,Z1537,Z2355,Z3517⟩,⟨Z813,Z1734,(R (R Z2562 u49 49) u58 58),Z3758⟩⟩,⟨⟨⟨Z187,Z3942,Z187,Z187⟩,(R u85 Z1068 85),Z1958,(R Z2858 u127 127)⟩,⟨⟨Z504,Z4019,Z504,Z504⟩,(R u121 (R u91 Z1277 91) 121),(R Z2217 u123 123),Z3306⟩,⟨⟨Z720,(R Z4113 u127 127),Z720,Z720⟩,Z1553,Z2375,Z3599⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,(R Z2641 u123 123),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,Z934,(R Z1839 u44 44),(R u120 Z2678 120)⟩,⟨⟨Z334,Z3964,Z334,Z334⟩,(R u21 Z1130 21),(R Z2035 u56 56),(R u121 Z2942 121)⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z4044,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,(R u85 Z1475 85),Z2270,Z3341⟩,⟨⟨Z777,Z4135,Z777,Z777⟩,(R Z1627 u28 28),Z2426,Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3911,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1002,(R u37 Z1879 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3983,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1187,(R u121 Z2093 121),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z621,(R Z4078 u127 127),Z621,Z621⟩,Z1516,Z2336,Z3456⟩,⟨⟨Z793,Z4156,Z793,Z793⟩,(R u37 (R u1 Z1666 1) 37),Z2482,Z3712⟩⟩,⟨⟨⟨Z161,Z3929,Z161,Z161⟩,(R u21 Z1048 21),(R u37 Z1911 37),(R u120 Z2795 120)⟩,⟨⟨Z488,Z4003,Z488,Z488⟩,Z1222,Z2158,Z3204⟩,⟨⟨Z694,Z4100,Z694,Z694⟩,Z1541,Z2361,Z3524⟩,⟨Z817,Z1751,Z2577,Z3763⟩⟩,⟨⟨⟨Z258,Z3947,Z258,Z258⟩,(R u21 Z1077 21),(R u37 Z1970 37),(R u120 Z2889 120)⟩,⟨⟨Z508,Z4024,Z508,Z508⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2253,(R u120 Z3310 120)⟩,⟨⟨Z724,Z4117,Z724,Z724⟩,Z1562,Z2382,Z3610⟩,⟨Z896,Z1774,(R Z2646 u123 123),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z962 u27 27),Z1851,Z2682⟩,⟨⟨Z353,Z3969,Z353,Z353⟩,(R u21 Z1140 21),Z2046,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R (R Z586 u11 11) u28 28),Z4065,(R (R Z586 u11 11) u28 28),(R (R Z586 u11 11) u28 28)⟩,(R u85 Z1493 85),(R u37 Z2285 37),Z3382⟩,⟨⟨Z781,(R Z4140 u127 127),Z781,Z781⟩,(R (R Z1631 u28 28) u64 64),Z2439,Z3663⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3916,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R Z1013 u28 28),(R u101 Z1891 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z459,Z3990,Z459,Z459⟩,Z1199,(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨⟨Z647,Z4082,Z647,Z647⟩,Z1521,Z2343,Z3498⟩,⟨⟨Z797,(R Z4161 u127 127),Z797,Z797⟩,(R u101 (R u65 Z1703 65) 101),Z2486,Z3742⟩⟩,⟨⟨⟨Z177,Z3933,Z177,Z177⟩,(R u21 Z1057 21),(R u101 Z1933 101),Z2806⟩,⟨⟨Z495,Z4008,Z495,Z495⟩,(R u120 Z1226 120),(R Z2168 u122 122),(R Z3209 u122 122)⟩,⟨⟨Z701,Z4104,Z701,Z701⟩,Z1545,Z2367,Z3547⟩,⟨Z823,Z1755,(R Z2589 u122 122),Z3780⟩⟩,⟨⟨⟨Z284,Z3951,Z284,Z284⟩,(R u21 Z1086 21),(R u101 Z1987 101),(R u120 Z2899 120)⟩,⟨⟨(R u75 Z542 75),Z4028,(R u75 Z542 75),(R u75 Z542 75)⟩,Z1331,Z2257,Z3319⟩,⟨⟨(R Z747 u11 11),Z4122,(R Z747 u11 11),(R Z747 u11 11)⟩,(R Z1575 u27 27),Z2387,Z3616⟩,⟨Z920,Z1799,Z2651,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3899,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z971 91),Z1866,(R u120 Z2686 120)⟩,⟨⟨Z402,Z3973,Z402,Z402⟩,(R u85 Z1159 85),Z2050,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z4069,(R (R (R Z590 u11 11) u28 28) u44 44),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,Z1504,(R u101 Z2316 101),Z3432⟩,⟨⟨Z785,Z4145,Z785,Z785⟩,Z1646,(R Z2457 u44 44),Z3670⟩⟩,⟨⟨⟨Z141,Z3920,Z141,Z141⟩,(R Z1036 u92 92),(R u101 Z1898 101),Z2771⟩,⟨⟨Z469,Z3995,Z469,Z469⟩,Z1214,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z665 u69 69),Z4087,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1530,Z2347,Z3510⟩,⟨Z807,Z1726,Z2541,Z3749⟩⟩,⟨⟨⟨Z182,Z3938,Z182,Z182⟩,(R u85 Z1062 85),(R u101 Z1937 101),(R Z2829 u56 56)⟩,⟨⟨Z500,Z4014,Z500,Z500⟩,(R u121 (R u91 Z1265 91) 121),(R u75 Z2200 75),Z3302⟩,⟨⟨Z712,Z4108,Z712,Z712⟩,Z1549,Z2371,Z3568⟩,⟨(R u21 (R u1 Z836 1) 21),Z1760,Z2594,Z3810⟩⟩,⟨⟨⟨Z291,Z3955,Z291,Z291⟩,(R u85 Z1107 85),(R u101 Z1999 101),(R u120 Z2907 120)⟩,⟨⟨(R u75 Z547 75),Z4035,(R u75 Z547 75),(R u75 Z547 75)⟩,(R Z1339 u122 122),Z2261,Z3324⟩,⟨⟨(R u75 Z755 75),Z4126,(R u75 Z755 75),(R u75 Z755 75)⟩,(R u91 Z1584 91),Z2391,Z3620⟩,⟨Z924,Z1811,Z2662,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,Z931,Z1824,Z2675⟩,⟨⟨(R Z323 u5 5),Z3961,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1112 85),Z2022,(R u121 Z2939 121)⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4041,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,(R u21 Z1449 21),Z2267,Z3333⟩,⟨⟨(R u75 Z768 75),(R Z4132 u127 127),(R u75 Z768 75),(R u75 Z768 75)⟩,(R Z1603 u127 127),Z2413,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3908,(R u65 Z68 65),(R u65 Z68 65)⟩,Z989,(R u37 Z1873 37),(R u120 Z2691 120)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R Z3980 u127 127),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u85 Z1170 85),Z2055,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u75 Z600 75),Z4074,(R u75 Z600 75),(R u75 Z600 75)⟩,Z1513,Z2332,Z3439⟩,⟨⟨Z790,Z4151,Z790,Z790⟩,Z1656,Z2465,Z3694⟩⟩,⟨⟨⟨Z158,Z3926,Z158,Z158⟩,(R Z1041 u92 92),(R u37 Z1908 37),(R u120 Z2792 120)⟩,⟨⟨Z475,Z4000,Z475,Z475⟩,Z1219,Z2152,Z3192⟩,⟨⟨Z681,Z4097,Z681,Z681⟩,Z1538,Z2356,Z3519⟩,⟨Z814,Z1735,(R (R Z2563 u49 49) u58 58),Z3759⟩⟩,⟨⟨⟨Z188,Z3943,Z188,Z188⟩,(R u85 Z1069 85),(R u37 Z1960 37),(R u120 Z2886 120)⟩,⟨⟨Z505,Z4021,Z505,Z505⟩,Z1288,Z2250,(R u120 Z3307 120)⟩,⟨⟨Z721,Z4114,Z721,Z721⟩,Z1556,Z2377,Z3602⟩,⟨(R u85 (R u65 Z875 65) 85),Z1770,(R Z2642 u123 123),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,Z936,(R Z1842 u44 44),(R u120 Z2679 120)⟩,⟨⟨Z335,Z3966,Z335,Z335⟩,(R u21 Z1131 21),Z2042,(R u121 Z2943 121)⟩,⟨⟨(R u75 Z560 75),Z4047,(R u75 Z560 75),(R u75 Z560 75)⟩,(R u85 Z1481 85),Z2271,Z3372⟩,⟨⟨Z778,Z4136,Z778,Z778⟩,(R (R Z1628 u28 28) u64 64),(R Z2432 u127 127),Z3658⟩⟩,⟨⟨⟨Z87,Z3912,Z87,Z87⟩,Z1008,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3984,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1190,(R u121 Z2096 121),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z622,Z4079,Z622,Z622⟩,Z1518,Z2340,Z3458⟩,⟨⟨Z794,Z4157,Z794,Z794⟩,(R u37 (R u1 Z1672 1) 37),Z2483,Z3713⟩⟩,⟨⟨⟨Z173,Z3930,Z173,Z173⟩,(R u21 Z1049 21),(R u37 Z1913 37),Z2796⟩,⟨⟨Z489,Z4004,Z489,Z489⟩,(R u120 Z1223 120),(R Z2164 u122 122),(R Z3205 u122 122)⟩,⟨⟨Z697,(R Z4101 u127 127),Z697,Z697⟩,Z1542,Z2362,Z3525⟩,⟨Z818,Z1752,Z2580,Z3764⟩⟩,⟨⟨⟨Z261,Z3948,Z261,Z261⟩,(R u21 Z1078 21),(R u37 Z1974 37),(R u120 Z2893 120)⟩,⟨⟨Z509,Z4025,Z509,Z509⟩,(R (R Z1313 u25 25) u58 58),Z2254,(R Z3313 u127 127)⟩,⟨⟨Z740,Z4118,Z740,Z740⟩,Z1563,Z2383,Z3613⟩,⟨Z898,Z1796,Z2647,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3895,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u91 Z967 91),Z1853,Z2683⟩,⟨⟨Z393,Z3970,Z393,Z393⟩,(R u21 Z1142 21),(R u120 Z2047 120),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R (R Z587 u11 11) u44 44),Z4066,(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,Z1496,(R u37 Z2291 37),Z3385⟩,⟨⟨Z782,Z4141,Z782,Z782⟩,(R (R Z1632 u28 28) u64 64),Z2444,Z3665⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R Z3917 u127 127),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R Z1014 u28 28),(R u101 Z1894 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z460,Z3992,Z460,Z460⟩,(R Z1205 u56 56),Z2112,(R Z3155 u127 127)⟩,⟨⟨Z648,Z4083,Z648,Z648⟩,Z1525,Z2344,Z3500⟩,⟨⟨Z804,Z4165,Z804,Z804⟩,(R u101 (R u65 Z1704 65) 101),Z2487,Z3745⟩⟩,⟨⟨⟨Z178,Z3934,Z178,Z178⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),Z2823⟩,⟨⟨Z497,Z4011,Z497,Z497⟩,(R u120 Z1227 120),(R Z2169 u122 122),(R Z3210 u122 122)⟩,⟨⟨Z708,Z4105,Z708,Z708⟩,Z1546,Z2368,Z3550⟩,⟨Z824,Z1756,(R Z2591 u122 122),Z3782⟩⟩,⟨⟨⟨Z285,Z3952,Z285,Z285⟩,(R u85 Z1103 85),(R u101 Z1988 101),(R u120 Z2900 120)⟩,⟨⟨(R u91 (R u75 Z544 75) 91),Z4031,(R u91 (R u75 Z544 75) 91),(R u91 (R u75 Z544 75) 91)⟩,(R (R Z1336 u92 92) u122 122),Z2258,Z3321⟩,⟨⟨Z748,(R Z4123 u127 127),Z748,Z748⟩,(R Z1579 u27 27),Z2388,Z3617⟩,⟨Z921,Z1800,Z2655,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3901,(R u65 Z63 65),(R u65 Z63 65)⟩,Z972,Z1867,Z2687⟩,⟨⟨Z403,Z3974,Z403,Z403⟩,(R u85 Z1166 85),(R u120 Z2051 120),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4070,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1507,(R u101 Z2320 101),Z3433⟩,⟨⟨Z786,Z4146,Z786,Z786⟩,Z1648,(R (R Z2458 u44 44) u64 64),Z3689⟩⟩,⟨⟨⟨Z149,Z3921,Z149,Z149⟩,(R Z1037 u92 92),(R u101 (R Z1904 u69 69) 101),(R Z2776 u56 56)⟩,⟨⟨Z471,Z3996,Z471,Z471⟩,(R u120 Z1215 120),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z666 u69 69),Z4088,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1532,Z2348,Z3512⟩,⟨Z808,Z1728,Z2554,Z3750⟩⟩,⟨⟨⟨Z183,(R Z3939 u127 127),Z183,Z183⟩,(R u85 Z1064 85),(R u101 Z1938 101),(R u120 Z2838 120)⟩,⟨⟨Z501,(R Z4015 u127 127),Z501,Z501⟩,(R u121 Z1268 121),(R u75 Z2203 75),Z3303⟩,⟨⟨Z714,Z4109,Z714,Z714⟩,Z1550,Z2372,Z3569⟩,⟨(R u21 (R u1 Z842 1) 21),Z1761,Z2630,Z3811⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3956,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1108 85),Z2009,(R u120 Z2908 120)⟩,⟨⟨(R u91 (R u75 Z548 75) 91),Z4037,(R u91 (R u75 Z548 75) 91),(R u91 (R u75 Z548 75) 91)⟩,(R (R Z1340 u92 92) u122 122),Z2263,Z3325⟩,⟨⟨(R u75 Z756 75),Z4127,(R u75 Z756 75),(R u75 Z756 75)⟩,(R u91 Z1585 91),Z2392,Z3632⟩,⟨Z925,Z1813,Z2663,Z3868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

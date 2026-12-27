import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2693017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 57349) (lf 57349)) (lf 8191210140627843072142) (lf 4228243487) (lf 15973802182)) (node (node (lf 756688309946753156) (lf 126454307012636) (lf 756688309946753156) (lf 756688309946753156)) (lf 30239321546759) (lf 7315496973) (lf 1666398938913718322)) (node (node (lf 117108525670547) (lf 131955623329876) (lf 117108525670547) (lf 117108525670547)) (lf 7449600047) (lf 119311441649815) (lf 3522833)) (node (lf 972865490711134356) (lf 12752183462) (lf 1826911) (lf 3375425))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (lf 53328528777233) (lf 1441187619047702560) (lf 68727060930661)) (node (node (lf 113809185431687) (lf 105564391079976) (lf 113809185431687) (lf 113809185431687)) (lf 1035923583082487942) (lf 7449731087) (lf 8389615707)) (node (node (lf 17044108140563) (lf 136354743648356) (lf 17044108140563) (lf 17044108140563)) (lf 35737416622097) (lf 136904298930329) (lf 3293467)) (node (lf 120407060603027) (lf 1548349) (lf 105784551419033653416149022) (lf 3293515))) (node (node (node (lf 4764852231) (lf 116557896908816) (lf 4764852231) (lf 4764852231)) (lf 123705863954577) (lf 1613893) (lf 7584211023)) (node (node (lf 7674638256168252850316) (lf 136351522422836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 483375) (lf 53331750395921) (lf 210014103650366)) (node (lf 87421443301523) (lf 97318390276241) (lf 1810525) (lf 3309863)) (node (lf 85837127663781805736230924) (lf 95509714830349899919622172) (lf 12986944728738600452128) (lf 3408215))) (node (node (node (lf 22541666164743) (lf 123155503644696) (lf 22541666164743) (lf 22541666164743)) (lf 55528894308389) (lf 117661570228358) (lf 13577312605488510795824)) (node (node (lf 46732801122323) (lf 126456722931776) (lf 46732801122323) (lf 46732801122323)) (lf 15906250925) (lf 6107619411) (lf 3227907)) (node (lf 6715326495144419672198) (lf 1482805) (lf 105181121517887267174711324) (lf 3506485)) (node (lf 52229017165847) (lf 9298023808194401697964) (lf 7315693667) (lf 3162467)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 35736342749213) (lf 106115691372719) (lf 7584145509)) (node (node (lf 86321394720901) (lf 92369580261406) (lf 86321394720901) (lf 86321394720901)) (lf 56628540137479) (lf 14832738445) (lf 2039989)) (node (node (lf 99516071190661) (lf 125358687682646) (lf 99516071190661) (lf 99516071190661)) (lf 11879702671) (lf 122060287959190) (lf 3162391)) (node (lf 1269787) (lf 1531963) (lf 53332690001999) (lf 3522881))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (lf 53330676293657) (lf 141300197744829) (lf 68726792429613)) (node (node (lf 113810124955783) (lf 123156577386536) (lf 113810124955783) (lf 113810124955783)) (lf 2751766537) (lf 16040730831) (lf 2072701)) (node (node (lf 30238650343447) (lf 138553901154406) (lf 30238650343447) (lf 30238650343447)) (lf 35737416572945) (lf 1117015867454570648) (lf 3359007)) (node (lf 120409073901723) (lf 68723570860085) (lf 123710025162911) (lf 3211601))) (node (node (node (lf 9597689991) (lf 126453501706256) (lf 9597689991) (lf 9597689991)) (lf 123705863938201) (lf 1459221259950268420) (lf 13503521126143398363182)) (node (node (lf 5570207763) (lf 117659958689846) (lf 5570207763) (lf 5570207763)) (lf 1532079) (lf 132506252353743) (lf 141304224555201)) (node (lf 100615985504407) (lf 132503030833297) (lf 68725718605909) (lf 3244331)) (node (lf 121506572230797) (lf 139101174472891) (lf 141302345474265) (lf 3391835))) (node (node (node (lf 9740061023700435124228) (lf 136349643374616) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 99517413531813) (lf 181425459019852) (lf 132507191877809)) (node (node (lf 29138736029701) (lf 1736788) (lf 29138736029701) (lf 29138736029701)) (lf 12684992653) (lf 51132995624981) (lf 3326211)) (node (lf 18143619768341) (lf 1387137825643986964) (lf 121510733455517) (lf 3424567)) (node (lf 86441664369572614550765582) (lf 35738356244511) (lf 7315693605) (lf 3342691)))) (node (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (lf 53328528793625) (lf 105015642808479) (lf 8121016361)) (node (node (lf 112710479093893) (lf 116558836432926) (lf 112710479093893) (lf 112710479093893)) (lf 100616656707719) (lf 5436465223) (lf 1876181)) (node (node (lf 117108525670533) (lf 138552827412566) (lf 117108525670533) (lf 117108525670533)) (lf 16040452263) (lf 136903762043093) (lf 3375385)) (node (lf 10404368998033204142098) (lf 4228341811) (lf 53332689936415) (lf 3293509))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (lf 88521357631641) (lf 141300197728433) (lf 132507057823917)) (node (node (lf 1187857) (lf 136350717116456) (lf 1187857) (lf 1187857)) (lf 97318121808009) (lf 16040845519) (lf 1711436586065559612)) (node (lf 47832447000599) (lf 91882494582086001678942224) (lf 6376087635) (lf 3178789)) (node (lf 981886983952629915) (lf 35738221912093) (lf 1008928926708973774) (lf 3227987))) (node (node (node (lf 11208351879) (lf 86871619387416) (lf 11208351879) (lf 11208351879)) (lf 106113677861009) (lf 125358017388676) (lf 131407143362735)) (node (node (lf 10403094675) (lf 131953610063926) (lf 10403094675) (lf 10403094675)) (lf 4094042157) (lf 123709085556881) (lf 141303419248833)) (node (lf 118209782161559) (lf 132504104607889) (lf 53332555767837) (lf 3457327)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 8302034753247350751392) (lf 3342685))) (node (node (node (lf 84122371432581) (lf 98966515908636) (lf 84122371432581) (lf 84122371432581)) (lf 125906229469349) (lf 14631420108) (lf 1085498367919390896)) (node (node (lf 46732801187861) (lf 1884262) (lf 46732801187861) (lf 46732801187861)) (lf 1433647) (lf 1531270608053633044) (lf 3514795)) (node (lf 1261025489527685128) (lf 1499191) (lf 123709890928797) (lf 3391803)) (node (lf 87421577519247) (lf 4362592311) (lf 1892455) (lf 3309933)))) (node (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 18143888220177) (lf 1581121) (lf 8121098281)) (node (node (lf 25840603766799) (lf 126454441230366) (lf 25840603766799) (lf 25840603766799)) (lf 127005875364007) (lf 7449731143) (lf 3080313)) (node (node (lf 7822230218758660702340) (lf 136354475212896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8781505959783715618958) (lf 136903762043033) (lf 3522841)) (node (lf 87421711769747) (lf 12819341499) (lf 6376087583) (lf 3162443))) (node (node (node (lf 1543577607) (lf 86871082516496) (lf 1543577607) (lf 1543577607)) (lf 88521357598865) (lf 1153027620231151776) (lf 1080994217999302828)) (node (node (lf 82209907429036952849072136) (lf 123157382692916) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 96768366002312) (lf 1712209) (lf 1153060608667254972)) (node (lf 47832446984199) (lf 106114751783057) (lf 14967087323) (lf 3326245)) (node (lf 51129237069845) (lf 68723570810925) (lf 53332690051105) (lf 3424597))) (node (node (node (lf 13356032135) (lf 105563317338136) (lf 13356032135) (lf 13356032135)) (lf 7084274890716363292816) (lf 1468229558850871302) (lf 7584211053)) (node (node (lf 15944596496403) (lf 116561118134336) (lf 15944596496403) (lf 15944596496403)) (lf 7315365933) (lf 1080978823360118928) (lf 1157563658807279808)) (node (lf 100615985488007) (lf 3557187603) (lf 51132995575837) (lf 3227955)) (node (lf 1302559) (lf 139101174472861) (lf 9445746396616225063072) (lf 3408225))) (node (node (node (lf 684626317392527492) (lf 116558702215196) (lf 684626317392527492) (lf 684626317392527492)) (lf 1026915284316102788) (lf 7315529805) (lf 1007667)) (node (node (lf 86321931657363) (lf 117661971955796) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 1540282755446358086) (lf 3178761)) (node (lf 119307280490633) (lf 1396146124410372118) (lf 121510330736797) (lf 3211583)) (node (lf 7010483411371519295630) (lf 4228341815) (lf 61029808365607) (lf 3309935))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 155653) (lf 155653)) (lf 1318945) (lf 96111964126363120197550110) (lf 15973802150)) (node (node (lf 1155085) (lf 131951865233436) (lf 1155085) (lf 1155085)) (lf 56628540153895) (lf 14027432133) (lf 2072825)) (node (node (lf 86321931657349) (lf 136353669906516) (lf 86321931657349) (lf 86321931657349)) (lf 91277957943850287122137102) (lf 122609976533143) (lf 3490067)) (node (lf 972861642219094152) (lf 12752183446) (lf 53332690034775) (lf 3408193))) (node (node (node (lf 78582687194285503361908741) (lf 3441021) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 53330676293661) (lf 1441187619047604256) (lf 68727060930637)) (node (node (lf 96217938927759) (lf 1376296) (lf 96217938927759) (lf 96217938927759)) (lf 1384489) (lf 100949364644900102929432590) (lf 8389615675)) (node (node (lf 30238247673875) (lf 138553766936676) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446959) (lf 1117015867454570708) (lf 3326235)) (node (lf 120409073885339) (lf 35738222026805) (lf 123710025195735) (lf 3342667))) (node (node (node (lf 2617434119) (lf 117657408552976) (lf 2617434119) (lf 2617434119)) (lf 123708011454623) (lf 55531042086981) (lf 7584210991)) (node (node (lf 7674638256168252850312) (lf 105565330604086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 163831125229612) (lf 62128917192721) (lf 141304224751857)) (node (lf 100615582834835) (lf 132503030833321) (lf 53332555817045) (lf 3522857)) (node (lf 103914654638235) (lf 95509714816837451367415836) (lf 1585320401457250336) (lf 3424599))) (node (node (node (lf 13745036271621) (lf 125354526933016) (lf 13745036271621) (lf 13745036271621)) (lf 55528894341157) (lf 126457663250566) (lf 132507192107217)) (node (node (lf 15944596496389) (lf 131954281152576) (lf 15944596496389) (lf 15944596496389)) (lf 12684992677) (lf 5839151123) (lf 3252619)) (node (lf 7895918115861830975622) (lf 33538661834773) (lf 123709890978005) (lf 3522869)) (node (lf 34636696870935) (lf 9298010295745849426076) (lf 6778806341) (lf 3195235)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (lf 53328528793629) (lf 106115691372703) (lf 8121016421)) (node (node (lf 95118293082253) (lf 100066161770526) (lf 95118293082253) (lf 95118293082253)) (lf 10847144907794660253702) (lf 15906480269) (lf 2072805)) (node (node (lf 117108257235077) (lf 126458199326806) (lf 117108257235077) (lf 117108257235077)) (lf 16040468655) (lf 118761685827734) (lf 3211543)) (node (lf 32437673631771) (lf 4228358203) (lf 6510338135) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (lf 53330676293649) (lf 106115691323553) (lf 13429734148748914294828)) (node (node (lf 113811198828687) (lf 125355600674856) (lf 113811198828687) (lf 113811198828687)) (lf 10920688686960707141640) (lf 14966972615) (lf 68726792364093)) (node (node (lf 47830836387863) (lf 136355548954736) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446953) (lf 1117015867454554264) (lf 3522847)) (node (lf 120409073868947) (lf 35738221977645) (lf 123710025097375) (lf 3244369))) (node (node (node (lf 10134560903) (lf 131951059927056) (lf 10134560903) (lf 10134560903)) (lf 106113677893777) (lf 117111747289221) (lf 132507192058063)) (node (node (lf 3422740499) (lf 123157516910646) (lf 3422740499) (lf 3422740499)) (lf 12483674284) (lf 123709085573265) (lf 141303956250849)) (node (lf 118208171548823) (lf 106114751733905) (lf 68725718605853) (lf 3260715)) (node (lf 88521223348365) (lf 103916399665309) (lf 123709890961569) (lf 3440987))) (node (node (node (lf 84122371432583) (lf 138548666662936) (lf 84122371432583) (lf 84122371432583)) (lf 95119098552453) (lf 1695949) (lf 132507057660081)) (node (node (lf 46730922074117) (lf 1753174) (lf 46730922074117) (lf 46730922074117)) (lf 15906349229) (lf 51132995510293) (lf 3350935)) (node (lf 18143619768329) (lf 11363464594523139899412) (lf 139103053766813) (lf 3506487)) (node (lf 88521357615255) (lf 4362592315) (lf 6778560549) (lf 3211625)))) (node (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (lf 35736342749201) (lf 864796144299327662) (lf 8121098341)) (node (node (lf 918828891648401540) (lf 117658348077086) (lf 918828891648401540) (lf 918828891648401540)) (lf 127005875314855) (lf 6376005711) (lf 1876149)) (node (node (lf 117110136348821) (lf 125359358771296) (lf 117110136348821) (lf 117110136348821)) (lf 12819226767) (lf 119311441764505) (lf 3408153)) (node (lf 10404369013426501156891) (lf 4228341787) (lf 6510338079) (lf 3227975))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (lf 88521357631633) (lf 141300197728417) (lf 139104396091597)) (node (node (lf 44533509398537) (lf 100067638165556) (lf 44533509398537) (lf 44533509398537)) (lf 792726454291169416) (lf 14966972559) (lf 14020088513050138345532)) (node (lf 47832446984211) (lf 106114751783081) (lf 6376087579) (lf 3195173)) (node (lf 981886983818403986) (lf 68723839311917) (lf 1008928926708908190) (lf 3277139))) (node (node (node (lf 13355835527) (lf 92369177608216) (lf 13355835527) (lf 13355835527)) (lf 123705863905425) (lf 1630279) (lf 131957436039342)) (node (node (lf 10403111059) (lf 136351656640566) (lf 10403111059) (lf 10403111059)) (lf 7315267629) (lf 132505178579089) (lf 1157563659344281824)) (node (lf 100615985488019) (lf 8855234388183685070992) (lf 68725987057741) (lf 3178801)) (node (lf 8117414157133615939724) (lf 139101174472885) (lf 9445746397716005191840) (lf 3211615))) (node (node (node (lf 92918464454789) (lf 100066027552796) (lf 92918464454789) (lf 92918464454789)) (lf 125905424130181) (lf 1679437) (lf 1153054011731607728)) (node (node (lf 46732801122309) (lf 1966192) (lf 46732801122309) (lf 46732801122309)) (lf 3288719399) (lf 1531274456545656852) (lf 3522821)) (node (lf 1261025489527668744) (lf 30239992635415) (lf 139103322218701) (lf 3522875)) (node (lf 122606218076311) (lf 35738356146207) (lf 7449927751) (lf 3342701)))) (node (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (lf 35736342732825) (lf 35738356260897) (lf 13282196226605658701864)) (node (node (lf 43432789811215) (lf 131951999451166) (lf 43432789811215) (lf 43432789811215)) (lf 127005338427527) (lf 5302181903) (lf 17249018073)) (node (node (lf 7822230220957683957892) (lf 138553498501216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1450033) (lf 136904298930389) (lf 3195163)) (node (lf 102815008792731) (lf 12685107355) (lf 6376054863) (lf 3195211))) (node (node (node (lf 2617319431) (lf 92368640737296) (lf 2617319431) (lf 2617319431)) (lf 106113677910169) (lf 9445602264933595480224) (lf 1135037413527748780)) (node (node (lf 6493974569610265067656) (lf 125356405981236) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 96768365985928) (lf 62128917192783) (lf 210014909087838)) (node (lf 84022336846697872777953286) (lf 132504104607919) (lf 14832853147) (lf 3162407)) (node (lf 51129505521685) (lf 68723570810909) (lf 53332555735073) (lf 3490133))) (node (node (node (lf 7305658333200028598407) (lf 1245208) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1351717) (lf 127008023109831) (lf 62129856946257)) (node (node (lf 29138736029715) (lf 117660629778496) (lf 29138736029715) (lf 29138736029715)) (lf 7315234829) (lf 5839167571) (lf 3162371)) (node (lf 118208171532423) (lf 3959873587) (lf 68725718556701) (lf 3375413)) (node (lf 18144022454295) (lf 103915996946589) (lf 6913040483) (lf 3440993))) (node (node (node (lf 756683911430455428) (lf 117658213859356) (lf 756683911430455428) (lf 756683911430455428)) (lf 1026919682631049348) (lf 6241755205) (lf 811091)) (node (node (lf 99516071190675) (lf 123159530176596) (lf 99516071190675) (lf 99516071190675)) (lf 3154436111) (lf 1540282755446358038) (lf 3326217)) (node (lf 119307817394313) (lf 1396149973036613654) (lf 139103053717661) (lf 3309887)) (node (lf 8191075032088930599054) (lf 4228341791) (lf 56631493189671) (lf 3342703))))) (node (node (node (node (node (lf 155655) (lf 3506547) (lf 155655) (lf 155655)) (lf 18144022470681) (lf 106115691405495) (lf 130857387475110)) (node (node (lf 24740957921293) (lf 136349911810076) (lf 24740957921293) (lf 24740957921293)) (lf 30239724199943) (lf 15906513101) (lf 2040037)) (node (node (lf 99516339658901) (lf 138552693194836) (lf 99516339658901) (lf 99516339658901)) (lf 11879702695) (lf 122060287959238) (lf 3178773)) (node (lf 972865490711134344) (lf 12282282134) (lf 6510338139) (lf 3440961))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (lf 35736342700049) (lf 1441187618913386528) (lf 68727060930605)) (node (node (lf 113810124972175) (lf 116559507521576) (lf 113810124972175) (lf 113810124972175)) (lf 26940786663461) (lf 14027448519) (lf 1007707)) (node (node (lf 47830433718291) (lf 131956831289446) (lf 47830433718291) (lf 47830433718291)) (lf 35737416605737) (lf 1008925627905638552) (lf 3490077)) (node (lf 102815008776339) (lf 35738222026781) (lf 123710025195679) (lf 3359055))) (node (node (node (lf 4764917767) (lf 123154966773776) (lf 4764917767) (lf 4764917767)) (lf 88521223381137) (lf 46734412128261) (lf 7449927759)) (node (node (lf 7674638256168252833928) (lf 1490998) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433773) (lf 12396716473473078771788) (lf 141304224686305)) (node (lf 118207768879251) (lf 106114751766673) (lf 68725987057755) (lf 3162411)) (node (lf 86322065875085) (lf 106115557187765) (lf 1585320401323032608) (lf 3490135))) (node (node (node (lf 22541666164741) (lf 126454038577176) (lf 22541666164741) (lf 22541666164741)) (lf 55528894275589) (lf 745549) (lf 132507192107185)) (node (node (lf 29139004497941) (lf 136352327729216) (lf 29139004497941) (lf 29139004497941)) (lf 11611185293) (lf 12470404365078758055954) (lf 3260675)) (node (lf 7896026202252887867526) (lf 1387141674136125476) (lf 139103322218715) (lf 3359031)) (node (lf 86441664369572614550798358) (lf 1564735) (lf 6778806309) (lf 3228003)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (lf 18144022437905) (lf 106115691307167) (lf 6913040425)) (node (node (lf 112710479126669) (lf 105563719991326) (lf 112710479126669) (lf 112710479126669)) (lf 100617059377319) (lf 8707854109071898083468) (lf 2072789)) (node (node (lf 117110136316053) (lf 131955757547606) (lf 117110136316053) (lf 117110136316053)) (lf 12819226791) (lf 122060220711062) (lf 3277079)) (node (lf 50029859676187) (lf 4094124083) (lf 53332690001951) (lf 3178821))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (lf 87046201075363972919820312) (lf 141300197744817) (lf 139104396091621)) (node (node (lf 927837190414786694) (lf 126455112319016) (lf 927837190414786694) (lf 927837190414786694)) (lf 92919941079177) (lf 16040714439) (lf 1711436586065690716)) (node (node (lf 30238247673863) (lf 138554572243056) (lf 30238247673863) (lf 30238247673863)) (lf 62126769446929) (lf 6376104027) (lf 3211553)) (node (lf 837756402579759250) (lf 35738221977629) (lf 122610245099679) (lf 3293521))) (node (node (node (lf 11208302727) (lf 136349106503696) (lf 11208302727) (lf 11208302727)) (lf 123705863938193) (lf 125358554316997) (lf 132507192058031)) (node (node (lf 82814444134824463330082835) (lf 125356540198966) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1417261) (lf 132505178595473) (lf 141303956250817)) (node (lf 100615582834823) (lf 132504104607913) (lf 53332555767885) (lf 3309867)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 141302345441489) (lf 3178845))) (node (node (node (lf 92918464454791) (lf 86871887822876) (lf 92918464454791) (lf 92918464454791)) (lf 125905692598437) (lf 1794253) (lf 1153054011731837136)) (node (node (lf 46732801155093) (lf 1835104) (lf 46732801155093) (lf 46732801155093)) (lf 15906218125) (lf 1531274456545771588) (lf 3416479)) (node (lf 1261025489527685140) (lf 1387141674136010772) (lf 123709890928845) (lf 3522871)) (node (lf 122606352326807) (lf 35738356211759) (lf 59930162274341) (lf 3228009)))) (node (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (lf 53328528793617) (lf 864796144299262110) (lf 7584129065)) (node (node (lf 918828892453732493) (lf 123155906297886) (lf 918828892453732493) (lf 918828892453732493)) (lf 127004935774343) (lf 7449747535) (lf 1745077)) (node (node (lf 7822122132367603810436) (lf 126458870415456) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040583343) (lf 136904298930391) (lf 3424537)) (node (lf 10404369013426366930962) (lf 8254873627) (lf 6376087639) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 83572547584016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106113677910173) (lf 869299194305052832) (lf 139104396091565)) (node (node (lf 82209907356971112272592904) (lf 1474612) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 96768366002340) (lf 16040714383) (lf 14020088513050138345532)) (node (lf 47830836371463) (lf 97318524493969) (lf 8255135771) (lf 3227941)) (node (lf 981886983952621714) (lf 68723839311901) (lf 1004422578034032798) (lf 3375445))) (node (node (node (lf 11208417415) (lf 98966247473176) (lf 11208417415) (lf 11208417415)) (lf 123708011454617) (lf 56630687948871) (lf 131407076245678)) (node (node (lf 84672462880915) (lf 138550679928886) (lf 84672462880915) (lf 84672462880915)) (lf 4094009381) (lf 132506252353681) (lf 1157563659344281792)) (node (lf 118208171532435) (lf 3691421747) (lf 68725987057693) (lf 3211569)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 9445746397716005126304) (lf 3318163))) (node (node (node (lf 92919001325701) (lf 105563585773596) (lf 92919001325701) (lf 92919001325701)) (lf 99517413499013) (lf 5436448837) (lf 1153054011597390000)) (node (node (lf 83417800140907063963435012) (lf 2031736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228259887) (lf 990910679573102740) (lf 3547567)) (node (lf 88520954929289) (lf 1396149973036711974) (lf 123709890863261) (lf 3178813)) (node (lf 122606218076303) (lf 4362592303) (lf 7449927719) (lf 3211631)))) (node (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (lf 53328528777241) (lf 35738221944865) (lf 1621357445350457384)) (node (node (lf 9961593105864873598982) (lf 136350046027806) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 127005875298439) (lf 7449862223) (lf 17181909208)) (node (node (lf 7822230220957885309060) (lf 126459138850916) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35737416622121) (lf 123709622493337) (lf 3244315)) (node (lf 120407194837147) (lf 12819325083) (lf 6376054815) (lf 3244363))) (node (node (node (lf 4764803079) (lf 100065222246416) (lf 4764803079) (lf 4764803079)) (lf 123705863954585) (lf 1153027620231053472) (lf 1957999)) (node (node (lf 7674566190327676371080) (lf 126455917625396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 385069) (lf 53331750412305) (lf 210014909087806)) (node (lf 84023517438318590189256710) (lf 132503030849681) (lf 14967070875) (lf 3211559)) (node (lf 85837127663781805736280084) (lf 68723570745373) (lf 1585320401457348688) (lf 3539285))) (node (node (node (lf 1122313) (lf 116558433779736) (lf 1122313) (lf 1122313)) (lf 29140078370853) (lf 127008023044231) (lf 62129856946225)) (node (node (lf 46730922074131) (lf 123158187999296) (lf 46730922074131) (lf 46730922074131)) (lf 11879686309) (lf 6107603027) (lf 3187075)) (node (lf 118209782210711) (lf 3691405331) (lf 68725718491165) (lf 3391797)) (node (lf 34636831121435) (lf 139100905971869) (lf 194620404039779) (lf 3490145))) (node (node (node (lf 756688309476966532) (lf 123155772080156) (lf 756688309476966532) (lf 756688309476966532)) (lf 1368103) (lf 7315497029) (lf 811059)) (node (node (lf 117108257235091) (lf 125358553464916) (lf 117108257235091) (lf 117108257235091)) (lf 7449468967) (lf 1540278906820018198) (lf 3244301)) (node (lf 720660063086346376) (lf 105015642742935) (lf 139103053652125) (lf 3326271)) (node (lf 8191210140627843104918) (lf 4228309039) (lf 61029808136231) (lf 3457393))))) (node (node (node (node (node (lf 141838207991812) (lf 3539315) (lf 141838207991812) (lf 141838207991812)) (lf 18144022470673) (lf 106115691405471) (lf 15503769766)) (node (node (lf 9887797121270329483268) (lf 138548935098396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628540203047) (lf 13758931085) (lf 2040021)) (node (node (lf 117108525703317) (lf 123159664394326) (lf 117108525703317) (lf 117108525703317)) (lf 12819243183) (lf 999917878962077846) (lf 3326229)) (node (lf 972865490711117960) (lf 104465886920854) (lf 53332690034719) (lf 3506497))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (lf 53328528744465) (lf 106115691421857) (lf 68726792429645)) (node (node (lf 96217938911367) (lf 117659019165736) (lf 96217938911367) (lf 96217938911367)) (lf 22542605918217) (lf 14966989007) (lf 1007675)) (node (node (lf 17044108140551) (lf 136354877866086) (lf 17044108140551) (lf 17044108140551)) (lf 35737416605713) (lf 1117012018962530456) (lf 3522845)) (node (lf 120407194820755) (lf 68723839311931) (lf 123710025162959) (lf 3178833))) (node (node (node (lf 4765048839) (lf 125353990062096) (lf 4765048839) (lf 4765048839)) (lf 106113677893785) (lf 55531042021381) (lf 7449927727)) (node (node (lf 1543675923) (lf 116560447045686) (lf 1543675923) (lf 1543675923)) (lf 1532077) (lf 12396716465226540220432) (lf 141304224686273)) (node (lf 87421443301511) (lf 132504104607917) (lf 53332555816989) (lf 3195179)) (node (lf 103914386186381) (lf 106115557187741) (lf 123710025179297) (lf 3539287))) (node (node (node (lf 22541666230281) (lf 131951596797976) (lf 22541666230281) (lf 22541666230281)) (lf 10773348923201055662084) (lf 745551) (lf 141303419363505)) (node (node (lf 46731190542357) (lf 138551351017536) (lf 46731190542357) (lf 46731190542357)) (lf 15906218149) (lf 1744981) (lf 3293443)) (node (lf 1253401) (lf 1387141674136125460) (lf 123709890977949) (lf 3408183)) (node (lf 86441664369572614550798350) (lf 35738356244535) (lf 7315693637) (lf 3309923)))) (node (node (node (node (lf 9798992004) (lf 3424633) (lf 9798992004) (lf 9798992004)) (lf 35736342749209) (lf 105015911309471) (lf 8121098343)) (node (node (lf 95118293049477) (lf 1294366) (lf 95118293049477) (lf 95118293049477)) (lf 127005338443943) (lf 1695823) (lf 2072757)) (node (node (lf 99516339626117) (lf 136353804124246) (lf 99516339626117) (lf 99516339626117)) (lf 11745419407) (lf 123709622509781) (lf 3326231)) (node (lf 10404224882845128286226) (lf 8254890043) (lf 6510338127) (lf 3227973))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (lf 87046201075363972919820304) (lf 106115557105825) (lf 132507057823949)) (node (node (lf 927837191354310790) (lf 131952670539816) (lf 927837191354310790) (lf 927837191354310790)) (lf 97318121824393) (lf 13893165199) (lf 1711436586065690684)) (node (node (lf 47830433718279) (lf 138555109113976) (lf 47830433718279) (lf 47830433718279)) (lf 91882494649641645491191848) (lf 6241869907) (lf 3293473)) (node (lf 981871590655615122) (lf 68723839311925) (lf 122609976598687) (lf 3162451))) (node (node (node (lf 13355786375) (lf 85772107743256) (lf 13355786375) (lf 13355786375)) (lf 123708011454621) (lf 116561924366468) (lf 132507191861423)) (node (node (lf 10134659219) (lf 126456051843126) (lf 10134659219) (lf 10134659219)) (lf 3288703013) (lf 132506252353741) (lf 141303956119745)) (node (lf 118207768879239) (lf 132503030800529) (lf 68725987057749) (lf 3326251)) (node (lf 8117288054694580748428) (lf 106115557138605) (lf 9445746397716005191888) (lf 3293533))) (node (node (node (lf 92919001325703) (lf 92369446043676) (lf 92919001325703) (lf 92919001325703)) (lf 99517145063557) (lf 1794255) (lf 1153054011731837104)) (node (node (lf 29139004465157) (lf 1867876) (lf 29139004465157) (lf 29139004465157)) (lf 8707709976289488437388) (lf 1531274456545771540) (lf 3449251)) (node (lf 1261021641035644936) (lf 103366241058964) (lf 139103322218709) (lf 3359035)) (node (lf 122608365609119) (lf 35738356211743) (lf 129757741613220) (lf 3178861)))) (node (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (lf 53330676293663) (lf 860289795624386718) (lf 8120999977)) (node (node (lf 918828892453707908) (lf 125354929586206) (lf 918828892453707908) (lf 918828892453707908)) (lf 100617059360903) (lf 6375989319) (lf 2039929)) (node (node (lf 7822230220957885309074) (lf 131956428636256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 16040452239) (lf 123709622509721) (lf 3490073)) (node (lf 10404369013426501148690) (lf 94905178124558541550665754) (lf 52232909938719) (lf 3342663))) (node (node (node (lf 1105927) (lf 85771570872336) (lf 1105927) (lf 1105927)) (lf 123705863954589) (lf 1153027620231151792) (lf 139104127590573)) (node (node (lf 82209907429028706310520840) (lf 117659824472116) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 92919873962120) (lf 8781650092566125265038) (lf 1711436585126035516)) (node (lf 47832447049751) (lf 132503030849705) (lf 104576584825608357357961242) (lf 3309861)) (node (lf 1286173) (lf 33538661785629) (lf 1843297) (lf 3391829))) (node (node (node (lf 13355901063) (lf 100065759117336) (lf 13355901063) (lf 13355901063)) (lf 123708011454609) (lf 56630687883271) (lf 1974385)) (node (node (lf 1220629) (lf 1572928) (lf 1220629) (lf 1220629)) (lf 7315234853) (lf 1008921229322190992) (lf 1157563659344150720)) (node (lf 118209782145171) (lf 3959857203) (lf 68725718556749) (lf 3309873)) (node (lf 8117414157133615890572) (lf 139101174472877) (lf 9445746397715736690848) (lf 3375457))) (node (node (node (lf 92919001391241) (lf 1277980) (lf 92919001391241) (lf 92919001391241)) (lf 1026919682631073957) (lf 6241787981) (lf 1007699)) (node (node (lf 83418980732527781374738436) (lf 2064508) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449485359) (lf 1761367) (lf 3383707)) (node (lf 119307280507017) (lf 1396149973036711958) (lf 139103322218653) (lf 3277117)) (node (lf 122606218043535) (lf 4362592287) (lf 61029808365639) (lf 3285391)))) (node (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (lf 35736342732817) (lf 1441187619047702576) (lf 1941613)) (node (node (lf 87420906365063) (lf 98967321215016) (lf 87420906365063) (lf 87420906365063)) (lf 819750800968704134) (lf 6375989263) (lf 1024123)) (node (node (lf 1237015) (lf 131956697071716) (lf 1237015) (lf 1237015)) (lf 26941189333009) (lf 136903762026649) (lf 3277083)) (node (lf 102814874558611) (lf 104466222637210) (lf 6375989279) (lf 3260747))) (node (node (node (lf 1543626759) (lf 1179664) (lf 1543626759) (lf 1543626759)) (lf 106113677910161) (lf 1153027620096835744) (lf 7584211047)) (node (node (lf 7674638247921714299016) (lf 131953475846196) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 483373) (lf 62128917192781) (lf 210014908956734)) (node (lf 84023517546408279781031942) (lf 106114751766697) (lf 122060556427418) (lf 3227943)) (node (lf 85837127663781805736280076) (lf 95507501207548606221221916) (lf 1585320401457348640) (lf 3359063))) (node (node (node (lf 13745036271623) (lf 117657945423896) (lf 13745036271623) (lf 13745036271623)) (lf 29139809902597) (lf 126458200178887) (lf 7584194641)) (node (node (lf 29139004465171) (lf 125357211287616) (lf 29139004465171) (lf 29139004465171)) (lf 12685025453) (lf 5704933395) (lf 3195139)) (node (lf 118209782145159) (lf 11289668611578937106450) (lf 105180088500219139439820828) (lf 3424565)) (node (lf 34636831121431) (lf 139100905906333) (lf 1876069) (lf 3514795))) (node (node (node (lf 756688309946753158) (lf 125354795368476) (lf 756688309946753158) (lf 756688309946753158)) (lf 30239724216359) (lf 7315628109) (lf 679987)) (node (node (lf 99516339626131) (lf 126458065109076) (lf 99516339626131) (lf 99516339626131)) (lf 4228243471) (lf 1540282755446259734) (lf 3293455)) (node (lf 7969714099905612644488) (lf 104465886920854) (lf 8265136760400524181660) (lf 3350935)) (node (lf 8191210140627843104910) (lf 4228309023) (lf 131407143297191) (lf 3482023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24c622a858909f1 0x24ce467860f11a1 0x43c13a83db06dd 0x43c137836e926b) (w 0x24e634f86be926f 0x136c27d493b87fe 0x24fe33b84ec927b 0x19dc35f49418d5a)) (q (w 0x25162c684fe9287 0xd544a3c0ed06cd 0x252e41587be9293 0x1c444a6c82b0ec9) (w 0x3b41aa816d06ee 0x25462c9893a929f 0x1f644a9c821103d 0x255e2df86ad12ab))) (q (q (w 0x5b24acc6270aa6 0x18fc35e495b8262 0x75c1cd81b492bb 0x252c388495f839e) (w 0x1afc33c837692c3 0x1bbc378882f0ed6 0x11c24b1c7c30f8a 0x13ea4b2c5ab0b4a)) (q (w 0xd541bb49678cfe 0x13ba4b5c13712d3 0x424007496d89b6 0x20ac414496f81f6) (w 0x1afc4b9c81d12e3 0x1a7c2ce89758d62 0x5040a3800e92ef 0x16744b184fa92f3)))) (q (q (q (w 0xd9a4bdc4db026e 0x4ac4a2497d81ca 0x25fe11e8184928b 0x101e203840d0595) (w 0x23a2206c23b0309 0x148447649818a3e 0x261642d898391ea 0x1a64414882b1015)) (q (w 0x1efc41587b4930f 0x262e41087829313 0x22524c6c81b0f35 0x1f5a4c7c2550476) (w 0x264e41489919056 0x200637b88010d01 0x265637b88290d7d 0x147447449978f02))) (q (q (w 0x20443af499991da 0x23b428b88ea9337 0x267e4a6875a933b 0x1f644d0c8210f6d) (w 0x1bbc40786989347 0x26464c887be934b 0x1bdc3ad49a789f2 0x1f763ef87dc9353)) (q (w 0x65a4d5c98b0eb9 0x1aea1cac535072a 0x26b625085358d3e 0x14224d7c8110f71) (w 0x19dc35d49b18b52 0x20c24dac4f91367 0x26943ed49b78de2 0x26e634f86bc8fb7))))) (q (q (q (q (w 0x1a7c4ddc3f10d7d 0x26fe4158780937b 0x1bb44e0c80d0d31 0x1e124e2c7b71387) (w 0x271e21189a5934a 0x1c6a4e4c60b1225 0x1e04211471b9036 0x21b24e5c8290dee)) (q (w 0x1c2c09d49cd848e 0x273e4a687808277 0x27463c2899b06d9 0xb2a4e9c70b0279) (w 0x270c3ae49d5867e 0x275e1aa83691387 0xbee17f82fb06e9 0x7ea4ecc3f10845))) (q (q (w 0xd541b449db8462 0x277e08688b493bb 0x43448149e191d2 0x18b435c410d9182) (w 0x1c96378872493c7 0x1e824f2c34d0cdd 0xb0c234874d0faa 0x1a3c34188c093cf)) (q (w 0x27a614883849183 0x23d44f5c6891169 0x126c25089b493db 0x1286134836e8937) (w 0x1d3e16186eb0e9d 0x26d63ae88211019 0xdfa4f7c94309f1 0xa4402d49f18522)))) (q (q (q (w 0x1c3e375870e80b7 0x1d724f9c2dd0595 0x18cc35c49f59042 0x1f7c3b0457d8afa) (w 0x146447549f78f76 0x14f42d949f991ea 0x27f6146837e93f7 0x1b024dfc9bf1051)) (q (w 0x9a415d49cb9396 0x1f7c3dd49ff867e 0x21ae2a7886a9403 0x2252501c34d0575) (w 0x203a502c2490462 0x28263c28a079022 0x1a6427889a11019 0x16a42834a0b89b6))) (q (q (w 0x283e35286be941b 0x173a508c6790d7d 0x19fc2784a138ae6 0x1d363a682c2942b) (w 0x285e1cc830d082d 0x19d250cc1a10a7d 0x13ea50dc6350686 0x4140c34a1d9286)) (q (w 0x5140074a1f848e 0x224a511c14f1443 0x702512ca2312f2 0x50c0074a278aaa) (w 0xae2515c14d1453 0xf6421f4a2d869a 0x116c4754a2f848e 0x28ce4e784209463)))))) (q (q (q (q (q (w 0xd9c4cdc99b1045 0x3942aa83bb0d62 0x28de4088822946b 0x108251cc99b0d61) (w 0x1bb43c18a3b87e2 0x28f61aa83670eba 0x1ac251fc5550d61 0x1d7c377869f1046)) (q (w 0x290e34f86b09483 0x1aba2e0c2210b81 0x25cc3574a458d3e 0xdd44a6881c948f) (w 0x292634f83f10d62 0xdd24bac69f12e9 0x18844804a4b87e2 0x153c46c88fd0d9a))) (q (q (w 0x10d2526c6b10d5e 0x3a527c30d060a 0x294e0818a5181f2 0x28ce1f88a3306e9) (w 0x10844c5c98b103d 0x293c123887894ab 0x61a52bc3a10776 0x14f42d84a598206)) (q (w 0x14f610081f90956 0x13e252dc6f5104d 0x1bdc3df8a5d8b16 0x298610b885094bf) (w 0x1924234898d0fe9 0x20bc3e289ee94c7 0x1da43b586ef0de2 0x27be1f8858b06ea)))) (q (q (q (w 0x20bc532c8110f85 0x19fc4dd84f914cf 0x27be2c589ef0cf2 0x29a610b83f70845) (w 0x296e3b68a5b0d5d 0x1da641788110ed1 0x1b82535c6bf06ea 0x11a4003879d1012)) (q (w 0x25564aa86b094db 0xd541b24a6f8b8a 0x29ce404879c94e3 0x14fa52fca5f0f69) (w 0xdd22b5c19d0ad6 0xf7c1654a7586aa 0x264c35f43cd879a 0x7ec1ce841287bf))) (q (q (w 0x1bac37444138402 0x1bae3ef87c48dd3 0x106c49c476b8ed6 0x207441785bf0d62) (w 0x1f0c37b86ef0fae 0x1a7c26d84f90f7e 0x1a7c3564a778a9e 0x29ee1f88a7494f3)) (q (w 0x13ba53ec3f114d5 0x29aa53fc55101e2 0x2a0634f859307fe 0x16fa541c4050871) (w 0x268c2df49a7934e 0x233431088d0950b 0x2a2626d84f8950f 0x1082545ca550d61))))) (q (q (q (q (w 0x2a3e1b38a8d9356 0x207437b876514e9 0x2a4e4aa85be9523 0x2a5633982e10cd9) (w 0x18ea54bc9910b7d 0x1aba54ac66d152a 0xebc5194a999316 0xde254dc3550452)) (q (w 0x1894357476b8ed6 0x1c6637a8718953b 0x10f454fc3d5080d 0x10e2550c235087e) (w 0xcfc1658407078e 0x23a2551c2351542 0x27945434aa58d0e 0x21c60738870950f))) (q (q (w 0x13ba553c9af1045 0x1eec3588aa98cee 0x1d8437786f11046 0x2a6c46246f18ebe) (w 0x1d263a482c28f77 0x2a6e00386e10dc6 0x2a441bc83fd025a 0xee41d48021118a)) (q (w 0x19fc26f836706d2 0x1d7c3dc84f309de 0x208c37b86ef0eca 0x23ca37bc0ed103a) (w 0x17fc31088d713ca 0x2a8c43f47658c3e 0x1a4f2c8df112e 0x2792370c6e30dc2)))) (q (q (q (w 0xa3c1aa8a810eca 0x1ab435883bb0f76 0x153c13e82930dee 0x2a1c46146e38d3e) (w 0x1bdc356861f0dc6 0x17fc13e869f0f76 0x27ac34282930a9e 0x1bbc3dc84ee8dc7)) (q (w 0x1ac41b388230cfe 0x297c27747658de2 0x149434e47bb89b6 0x279655284e70b6e) (w 0x10da52fc24b087d 0x21da543c30d060a 0x10fc24284d70496 0x135e2db86730cde))) (q (q (w 0x135c548c3470595 0x2a1c14f8383080a 0x16446b869d0a02 0xeec1d783a10bfe) (w 0x3b42a7869f0eca 0x116c552885b0dc6 0x19fc27744d793ca 0x18544774a8786d2)) (q (w 0x2aae4798aa38d0a 0x2a9437188a309ae 0x121431d44d790b6 0x7f231dc66f0ce6) (w 0x188447946e38336 0x19c0b84aad91de 0x162c2c98892955f 0x135e26b89ea9563))))))) (q (q (q (q (q (q (w 0x2ace07683af0ec9 0x1ab255ac74f0ff5 0x2acc4f54ab788fa 0x228a55cc69f0a9e) (w 0x2af64628abb8526 0x1d0a55fc0ed1169 0x1bd43b647438dea 0x2b0614782ca8edb)) (q (w 0x235a55ccab910b5 0x9844774ac38d9a 0x1ee4277867f06d2 0x1ab441186ef0ebe) (w 0x3b446b86cd155a 0x153c34f88b5157a 0x74a377c3710d0a 0x3b44ee41d38336))) (q (q (w 0x1bd637a87628ebf 0x1ab23b1c44711dd 0x23bc47986210dee 0x153c366869f04fa) (w 0x1bbc34288b511ae 0x135e55c84d710b6 0x19e4377c6f106cd 0x2acc1d780ed0def)) (q (w 0x1ab455384ee9567 0x13bc33b86ac9573 0x2b1e3da881d158b 0x2b2633c867f1571) (w 0x23ca3cec79d08d1 0x228c565c8ef0c2a 0x2b3e1e282ca959b 0xb2a26bc68909ad)))) (q (q (q (w 0x1ada1e5c3db0796 0x19dc35843db9316 0x1bb43db881f09da 0x1ff63ff87fc9317) (w 0x1c4a568c19d0a7d 0x21da569c75d1042 0x3b41b44ad581ce 0x4a41ff894e95af)) (q (w 0x21c60768870929f 0x75a56cc4c3107d 0x1edc2794adb8112 0x4a41bd4add8dda) (w 0x1b7436d800695bf 0x1b761ff8ade8db7 0x23da56fc40b0869 0x135e26b8ae18d06))) (q (q (w 0x1ede37687b709dd 0x1aea571c55109dd 0x29723e2c7c5136e 0x15442df49b789b6) (w 0x1dae3b584fc95cb 0x13fa53bc58b14ed 0x207c5214ae7823e 0x28ec3c18ae98dda)) (q (w 0x2bb60ce847095d7 0x1c563c288110e29 0x2ad23c2c58b134d 0x1afc180864907d6) (w 0xd541bc4aef8d76 0x135e26b88e895e3 0x5ca579c3ff12ed 0x8d421a4af581d2))))) (q (q (q (q (w 0x2be62c0850895ef 0xde41f2811f0a79 0x6640e8453d86ea 0x2bf6257846095f7) (w 0x1ac257fc08b0181 0x2c0e1b38b018cf2 0x1bb6376875d103e 0x1d7627f89910b85)) (q (w 0x21da4c8c12b111d 0x940074b058aaa 0x2c260cc80d4960f 0x1a1c26b4b0b8202) (w 0x1ace34f86b289af 0x1052586c67906cd 0x5f2587c199033e 0xd5453e4b11823e))) (q (q (w 0x25ee1ff897a94fb 0x61a589c19d03a1 0x8c40c04b158406 0x3c43774b1794a6) (w 0x80c0c046ef8776 0x1eec3c28b1981ae 0x114c13e876b023e 0x1a6c26d854f06aa)) (q (w 0x1dae57084d711d6 0x20843b38afd0a79 0x8ec02c827d103e 0x294c15781868a7b) (w 0x295c21a8879053e 0x14f452683a10776 0x236444883e50476 0x9f44f78a8114d6)))) (q (q (q (w 0x1a142db805908a6 0x162c34f83550d36 0x135c3b5868711f2 0x1dc14f42af95c2) (w 0xf940fc830f015a 0x344410882d0d7e 0x9c526800f103e 0x103443b81810776)) (q (w 0x1a1c34284190476 0x34602c869b162e 0x9f40688a7d11ad 0x52c28485810d3e) (w 0xfbc53a40d18d36 0xd5413e8a80853f 0xabc22d80d1111e 0x2a4a068cae109ae))) (q (q (w 0x2312157c3af042e 0x35c27740d181a2 0x16040f789430302 0x3c43b241ef87ca) (w 0x1ee40f7850910f6 0x208c4108811105a 0x153c53b86b1103e 0x88c54541ef875e)) (q (w 0x7bc1d788790aaa 0x114c46b83e5162e 0x102c34f869b0d0e 0xd920f7c1490706) (w 0x1eb4263453d951a 0x196c32487f90faa 0x11e410a8401092a 0x16fc2de86bf0d76)))))) (q (q (q (q (q (w 0x20743eb882f0d5a 0x1efc3e1882b1022 0x23ac2c9869f09fe 0x1dae0a8811f08a6) (w 0xe840c3802503ad 0xfdc46c8a4d048e 0x204440e882f0d7e 0x13fc3df87c31056)) (q (w 0x155443c88f914a6 0x28ac3b585410a9e 0x1a7c229811f02a2 0x2c1c0ea476b8b26) (w 0x10541ce839901aa 0x294c0c08183048e 0x15042a7855510f2 0xeec1058a9283ab))) (q (q (w 0x60412388d68f5b 0x1eb443b87b994a6 0x1a1c1c181d5055e 0x1dac2c9869f0d36) (w 0x1a6c34386850be2 0x207431086ac83ab 0x1efc366882b1136 0x29dc2c584ff111a)) (q (w 0x1a7c08f81511126 0x2b241b542af8a9e 0xeec07886210de2 0x1ee4366886d1136) (w 0xdae2a78897111a 0xebc5498b190ec9 0x9842a7869f06d6 0x1424449436b912e)))) (q (q (q (w 0xabc1b585810b16 0x75444888971112 0x344149829903de 0x114c34286870d36) (w 0x34657084d700b2 0x19220eac4ab08c1 0x125418081ef956a 0x24e416c865b0752)) (q (w 0x1ab435885bd0d76 0x204440e87d7105e 0x26dc3df87c31056 0xabe2c5854f0d3e) (w 0x1aba0eac50303a9 0x1f4a1b5c6250772 0x2ea281c469131a 0xe6c1f0469b861e))) (q (q (w 0x2b618780ac8de3 0x13e23b5c3290849 0x3444f547b98cee 0x1eee1e78ace81a3) (w 0x17c44fc82af1169 0x1a2447484530d2e 0x2b8426b86870d3a 0x267c1b340d181a2)) (q (w 0x7f42578aec89af 0x1742257c9650402 0x156c37747bf894a 0x16741fb86be8ddf) (w 0xeec2ad87648f87 0x1fe655386b08fa7 0x204633984850cdd 0x1492187c30f015d))))) (q (q (q (q (w 0xce43dd481f88b6 0x21ca4b2c43d0872 0x156c4b6498d81ce 0x1fe427749ef81ce) (w 0x18fc35d47f98ab6 0x295e2ad84ee949b 0x62e0c5818d13cd 0x63616282c70829)) (q (w 0x141220ac5a70a09 0x171c2854a7d8b46 0x262427745c78a1a 0x19c41f4989927a) (w 0xf1c1ea82ca9503 0x15c02c8384878f 0x2a3625686529517 0x2b26322864713cd))) (q (q (w 0x24ea567c04d0309 0x10241e34afd8b3a 0x2a0a583c43d087e 0xd1c19d82cb078e) (w 0x2a9c35a4a83960e 0x20a64d48828962f 0x10e421f8347080d 0x13242d385d69353)) (q (w 0x2c6e2ba85d89633 0x2c762d185670ba5 0xe0c182814d0541 0x2640c542a18702) (w 0x2c7e31086ae8317 0x602590c11f0709 0x1a72591c185004e 0x4141b74b258d96)))) (q (q (q (w 0x2ca6182843c964f 0x2cae1e787bb080e 0x10e421f8345080d 0xce40518318965b) (w 0xf3c3dd8b2b080e 0x47c1c14b2b965a 0x10245484b2f87ca 0x2a4621c843f080a)) (q (w 0x1ac4407ca37101d 0x2cc64a5880a946f 0xe7a599c4050595 0x299c49e4b358336) (w 0x2ce62878508966f 0x2cee013802906dd 0x74259ec63d0c01 0x18444784b3f8336))) (q (q (w 0x27ce18389f29683 0x4dc2ce8b3715f9 0x2d0e0278606966f 0x1a242c4850bb1) (w 0x156c57946e98dd2 0xe841f2843895e7 0x2d1e19d87ba968b 0x2d2630c8617123d)) (q (w 0x1eea5a5c29d0709 0x2d3621f843d0812 0x8025a7cb371139 0xc441c04b518146) (w 0xe0c186838496a7 0xcac194884a96ab 0x1e263c587888653 0x13ea5abc30506fd)))))))) (q (q (q (q (q (q (q (w 0x299e2ce87c314ce 0x101c21e4b598d3e 0xf241654b5b8486 0x114c59e4b5d87ae) (w 0x2d7e0788a56967b 0xf8e16282c907c5 0x2d5e2048b570879 0xdfa4c4c4db1311)) (q (w 0x1e2c3954b618816 0x291e52389388e57 0x271a3e1c69f0f85 0x29cc3c74b6387ee) (w 0x23ca3c7c44908d2 0x2d1c5484a738c32 0xd1c21f4b4d969a 0x167449c4b65879e))) (q (q (w 0xb4172827896cf 0xc3e028830e85cb 0x1f4a056c0510159 0x8dc25747d381e2) (w 0x2cb611f8b2c895f 0x1eb224dc59b0935 0x8fc59547ad8aaa 0x1b9e37380069657)) (q (w 0x1a36fc6df000d 0x1bcc01140078dca 0x33638180cc8047 0xb0a372c7450585) (w 0x1d2c16146f38e8e 0xc0e3a883028587 0xe5a1afc75906bd 0x1dc41cb47038ede)))) (q (q (q (w 0xe5e3b983968e8b 0x11a23a3c79908d1 0x1e7c234474b8f36 0x1d663d084688ea3) (w 0x128a234c7a308d1 0x1ec427244a38f4a 0x1dc63d984e48edf 0x14da272c7af09c9)) (q (w 0x1f2c29b47738f92 0x1e663f285dc8a6f 0x17723cdc7e90bb9 0x1f9c2ee479f8fc6) (w 0x17763f085dc8f43 0x1a023d1c8030d01 0x201434047a5900e 0x1ca641587288d03))) (q (q (w 0x128a381c82b0e05 0x20843a244a39056 0x1dce41087728e8b 0xc0a3d1c8210f45) (w 0x1f7c38b43038ffe 0x3363ef80cc8e2f 0x1c02393c78b0e4d 0x1e2c01147018f16)) (q (w 0xe5e3c583968047 0x1cea384c8190e11 0x2064372473b9032 0x1d1e40c87468dcb) (w 0x1772272c81909c9 0x206c39945dd9032 0x1b7e40d86de8e67 0x1d2a379c81b0de5))))) (q (q (q (q (w 0x206c3cf474b9036 0x1cd640487348f17 0x1e4a39fc8090e7d 0x20243f647939012) (w 0xd7e404835e8f3f 0x1e623b7c8090edd 0x1fdc00347999012 0xb0e3fb82c2800f)) (q (w 0x1bfa3a8c7f70ea1 0x1f5439046ff8faa 0x1cbe3ea872e8e43 0x1e523c8c7d50f21) (w 0x1f543e747958faa 0x1b9e3ea86e68f5f 0x1df23acc7d50eb1 0x1dfc39c477d8efe))) (q (q (w 0x1c8e3bf87228e73 0x1c1a37dc77f0df5 0xebc44347078efe 0x185c477477f875a) (w 0xd641ab8a9a8f63 0xdb41b3825f0f67 0x1f2e01482788f93 0xdda3e7c2930c0d)) (q (w 0x1f7e41987d58eda 0x4dc1aa83ff15fa 0x1f8e1ff896a8fc3 0x1f9634c8a090841) (w 0x1fa61d687e787ee 0x1fb6466861311a1 0x24923fbc61311dd 0x173a3ffc60b0c26)))) (q (q (q (w 0x62c0f448038992 0x26e0f4809b03ca 0x2cca0c5c2930c05 0x10fc21c8339068a) (w 0x2016204843c83d3 0x201e0f48b5d0672 0x20261b782e503ad 0x206626f84dd14d9)) (q (w 0x27d44d08a1506cd 0x1bde37b87649037 0xd161a283390595 0x10d23b2c1230dc1) (w 0x1614507482187ca 0x12ec25f84689057 0x161e2c385be92d7 0x3522b5c5ad0ad5))) (q (q (w 0x3fc0cc8a0982aa 0x1c36003870c941f 0x11f42794afd827e 0x37409686e89667) (w 0x2da60b9817101d6 0xdda5b5c9930b7d 0x2dbe0918b6d86ba 0x5745b8c40b0705)) (q (w 0x2dd62c285be96e7 0x4840b64b778a86 0x250c2774b7981ba 0x1f643eb89a112e2) (w 0x19fc1bb4b7b8b7e 0x1dde161877696fb 0x151c5ba43c38786 0x2dfe16e827896eb)))))) (q (q (q (q (q (w 0x2e061ff85930d81 0xdd206cc0d90dcd 0x22c05d4b838cf2 0x12fc2e24b85813e) (w 0x2e1e1fd86be897f 0xdda3b2c12d0ec9 0x1a7c58f4b898252 0x2e3648288fd1717)) (q (w 0x11421dfc775077d 0x1ac2228c487005e 0x254c53c47758d46 0x2e463108a78971f) (w 0x2e4e0aa815b001d 0x2e5617a82f70d79 0x2e5e17a82f70d81 0xbd41798b831729))) (q (q (w 0x131c3a387a69707 0xe441af87488f4f 0xbd4179837a86bf 0x2e6638c88168723) (w 0x235446186c711a1 0x2e7635386be9737 0x125435d4b9f87d6 0x10825d0c58f0b86)) (q (w 0xfa42104ba387d6 0xa641c343e9874e 0x2e9e2c985be974b 0xe1a5d4c3f50845) (w 0x1642864bab82ba 0x1eac2634bad870e 0x1eae2c786be898f 0x1af21f9c3f30845)))) (q (q (q (w 0x13340604baf8d4e 0x116c25b4bb1814a 0x16bc05284cd0c96 0x1d643f8862a896f) (w 0x2e8e1d38ba29767 0x2ed618e83250e99 0x2ede32682990c05 0x10825dcc7b111e9)) (q (w 0x265c2104bbb8f12 0x2e7e5cf89e6977b 0x25425dfc4dd09d9 0x29545214bc18ed2) (w 0x2dae5b5893894ab 0x164c5e1c69f1525 0x2a6654c8420978b 0x2f1e2c785850eb1))) (q (q (w 0x2f262c785850f39 0x2cac4b283150f75 0x16fa595c23f165a 0x13042e24b2d8a9e) (w 0xd1c19d82ca9797 0x2f3e2a788d4979b 0x21025e8c3d106dd 0x2ee25e9c8911656)) (q (w 0xcf40604bb98d12 0x1e044a6837697ab 0x2f6635086ac97af 0x13ba1edc3db0849) (w 0x1aea5edc5bf1346 0x3025eec5bf1326 0x24325efc33d0146 0xc841f94be18c2a))))) (q (q (q (q (w 0x11243c887f087e7 0xb6400f8be38c56 0x110c4a04be589de 0x25064a989a10c4e) (w 0x1b9c3b2828906f1 0x3025f3c74d0e92 0x10925f4c0c3004a 0x16442e14beb864e)) (q (w 0x111c07584f28b23 0x2fbe1d786ae97db 0x2fc62b6856308e1 0x18aa0eac05703a9) (w 0x15544ab4bf38fde 0x1b3434e4bf5843a 0x30c012809697ef 0x88c57240978182))) (q (q (w 0x46c006807a97f3 0x2fee5918181030a 0xf245ae8bcd1009 0x5440c04bfd9522) (w 0x169c027846297ff 0x26c2600c5090a16 0x2d0a601c5170296 0x18bc33a4b43809a)) (q (w 0x1f5c4a584fa980b 0xe140268182980f 0x301e60385be9813 0x22ba605c1510a11) (w 0x1eb2606c8ab0c26 0x2ff23d6c5930d3e 0x1c40c34bfd8d8e 0x304605181f8981f)))) (q (q (q (w 0x118a609c1510a15 0x142c2848c158956 0x8e40a38184982f 0x12c0c34c1980d6) (w 0x19dc6034c1b8302 0x1e342244c1d9526 0x344301478d8db6 0x16342e14c1f8c02)) (q (w 0x1c40be4c21842e 0xc545a94c238206 0x30960ac800e96a7 0xa743034c2782a6) (w 0xf7e1ef85be9853 0x128a615c6410d75 0x1a1c292449b8936 0x95c40344a38d3a))) (q (q (w 0x201e0af850a8a4b 0x7b60f681f3039d 0x160c0f9c4e1180d 0x261c35e4c2d8a8a) (w 0x14c42774c2f8d3e 0x4c427e4c318a5a 0x2cc659886989867 0x27ca61ac9c509d9)) (q (w 0x30de21f8439073a 0x1a6461cc94d1015 0xd5461ec3771877 0x31061aa8366987f) (w 0x2952621c3f106ed 0x156c10483ef076a 0x311603a8a5894ab 0x5b2623c21d0b89))))))) (q (q (q (q (q (q (w 0x15442794c4981ca 0xfc44b14c4b81ce 0x27dc1b34c4d8b16 0x16341058c0693ef) (w 0x31464058698989f 0xeb451dc2231475 0x1efe2d387be98a7 0x20324afc09112bd)) (q (w 0x3c41b34ae995d2 0x315e40a869898ab 0x1ae262ccb3109f9 0xd345174c5b87b2) (w 0x317e11d818098bb 0x1a6261bcc3706dd 0x1cd41334ae995d2 0x318e4e28a5698c3))) (q (q (w 0x142a3eac7d50f8d 0x26c2632c5090956 0xd545c449b18a2a 0x8e403b817c9713) (w 0x31a65eb842098cf 0x31ae29086cf0d39 0x2e22636c3550f45 0x93c2ea4b8987fe)) (q (w 0x141402b850898df 0x31ce0ad850c98e3 0x26f263ac28314d5 0x19e461e4c778b16) (w 0x31e62038434987b 0xdda63dc3bb06cd 0x12e42de4c7d87fe 0x320610885be98ff)))) (q (q (q (w 0x174a242c4850d71 0x31ea641c6c904aa 0x261c49c4c7b86aa 0x321e38b8c56990b) (w 0x83c2104c8982e2 0x1a7c4c389ba9917 0x51407d80d4991b 0x26964d28424991f)) (q (w 0x107a648c5a30a7d 0x9542eb4c9387e2 0x2a761d98a9c992b 0x4c4621c3551885) (w 0x1f4e34f87d2992f 0x3266269808d0189 0x17ba64dc61f0cd9 0x88c2104c9d84b6))) (q (q (w 0x32862318504993f 0x328e123810503a1 0xe12604c14d1811 0x13c6094ca58526) (w 0x329e2c085d09827 0x5f23f4c2090fd1 0x68406a4ca98492 0x32ae0d2839e8343)) (q (w 0xde2656c3af0841 0x40c0074caf92ce 0x29242dc8a6a9963 0x32ce1f8869f1466) (w 0x2752185c30b0ca5 0xcdc33749d58666 0xcde35c83cd0c9a 0x2a1262cc4db18b1))))) (q (q (q (q (w 0x2a162a88a7f0416 0x32d623f852d08d1 0x32de1fc83fd13cd 0x32e62a7869f12ad) (w 0x32ee2a7869f17b9 0x32f611582171071 0x1ba2530c22914c1 0x262a65fc0e101e6)) (q (w 0x1594648498b8a9e 0x6ce1ce81b29923 0x2534098896706ed 0xe641654cc19296) (w 0x31261028c489987 0x1abc00e86e91969 0x33161b286b106ce 0x9601680250565))) (q (q (w 0xc601880270565 0x7ea3d9c7b306cd 0xeec51f41b38366 0xee435841fb8d3e) (w 0x331e2918180947f 0xee41b282d70d6d 0xf82664c95313ea 0x13f2164c2c50592)) (q (w 0x1db44a58379008e 0xf8609c88171016 0x1922665c49108b1 0xed454947f58fea) (w 0x12c15c4ccd8aaa 0x334626d8b58999f 0x2fe06181cb017d 0x5ca0e5c15f13d1)))) (q (q (q (w 0x5b24f4c6991732 0x10244fe4b99990e 0x135412980c2990f 0x26ce4d984fa99a7) (w 0x61266ac06702e5 0x8ec21c4cd79826 0x336e61d837899b3 0xad23a8c7510ee1)) (q (w 0x1da435e4cdd84d2 0x10f2670c3f119bf 0x162c5264ce384aa 0x162c35d4ce58d3e) (w 0x18ac3574ce78d3e 0x25b62a7896c99d3 0x5ca675c23b18f1 0x12b42304ced8432))) (q (q (w 0x1bc0be4cef8c06 0x5a427f4cf1829a 0x122c176863899e7 0x122e2c585bc85db) (w 0x1082253c4a70bb1 0x11dc2b04cf587ee 0x162c11485be8ac3 0x124433b8a5c99ef)) (q (w 0x145434e4cf99742 0x33f603a818699f7 0x19bc33a84a90ca9 0x33fe26786748953) (w 0x15cc2424d018c66 0x15f61ec857c890b 0x75c27a869108a1 0x1b1c2be44518742)))))) (q (q (q (q (q (w 0x328e1e88ca28afb 0x305a4a0c5571281 0x84c1f94c17801a 0x1496364852487e7) (w 0x1fe03f80090101 0x20608b800b0239 0x45e30886171239 0x4762a1854d08d1)) (q (w 0x228a06cc0e301b1 0x2a0442d40e39682 0xbb617681d69503 0x32ba681c26506d1) (w 0x174a657c94d1296 0x258449e4d058a4e 0xe341ba496182da 0x4c40b74d078716))) (q (q (w 0x342e09284fa9a13 0x142c28484ab13f5 0x34004811a93f7 0x11a42a484ec9a1b) (w 0xde2687c6e90f1a 0x13b2688c13306ba 0x254c4d08557156e 0x1b6c38280f49a27)) (q (w 0x303e0848c0e9a2b 0x345e0a280fb0301 0x346628e8255030d 0x10f268dc5551789) (w 0x1fdc4794d1d93aa 0x346e1058d1a9a3f 0x4dc2ce83ff1439 0x348e0a0800e9a43)))) (q (q (q (w 0x349641c822110d9 0x34941058215106d 0x349e26188f29a4b 0x32ce1aa83af1965) (w 0x3452253c4a70ba5 0x34a609881330272 0x34ae26785750ba9 0x34b629785310b79)) (q (w 0x1dc2615c6771855 0x28dc34c4d2f8a62 0x34c61d986b0946f 0x107a5f5c22517d5) (w 0x2f5e1f8835517ae 0x74418982e91985 0xc4e0fe89db039e 0xddc1ba80430279))) (q (q (w 0x12c0278506827b 0x4ac2ce89b28a0f 0x4ac2cb84fa93b7 0x330e61e86bc8b2f) (w 0x279a699c79708b1 0x107a69ac5950b36 0x251a69bc8270f12 0x132c238494786ae)) (q (w 0x11dc2df4d3989a2 0xfdc64544778b86 0x34ee1d78a429917 0x34f603782910571) (w 0x164c5088217151d 0x1d041454d3f87ee 0xfc37447418dce 0x6e406f81e503ce))))) (q (q (q (q (w 0xfc0f341b981de 0x38465f819503ca 0x1c8c3e681b90ac2 0x11dc24a84690e8e) (w 0x1e0439485bf0b86 0x85c21087870fba 0x1a9c41589390d82 0x34fc1fb85930d7e)) (q (w 0x1e9c19389e6807f 0x6e65dd8832832b 0xfe10b83f7007e 0x79603486db0df1) (w 0x79e13386e70e6d 0x1b02193c59b0d81 0x337c53a45618b16 0x1be6143864707fa))) (q (q (w 0xad2394c26106d1 0x17625ddc2b90052 0x5fa66fc2550a2e 0x157a283c14f0a0e) (w 0x79a3e6c7470f9a 0x34fe1b28367003a 0xb8617582e10875 0x279c61782fd14e9)) (q (w 0xea42ab8549196e 0x1b7c09d4d418772 0xa5422e86068277 0x34560638d149a87) (w 0x35162c485830f39 0x2c0a6a3c2f70c91 0x254c4fa855b01e2 0x31561d68c549607)))) (q (q (q (w 0x35261aa813106ed 0x352e2ce812b09f5 0x203437a89a1150d 0x9f43014a87902e) (w 0x353e2da85d49a9b 0x11626a8c4530c09 0x31ca3c9c79d0f26 0x5441c24c7388ba)) (q (w 0x61406781869aa7 0xa0e1418a749aab 0x355e540820d02e5 0x25c44aec69f12b9) (w 0x24e42cc8ac89ab3 0x3b40b74d5b8d7a 0x357e38c816e9abb 0x61a6b0c10b1a31))) (q (q (w 0x1b3c67d4d638216 0x35960988cae99f7 0x34ca6b3c13109fd 0x114c5734d338dd2) (w 0x19fc6194ae7870e 0x138c3d14d6986f2 0x35b609984fa9ad7 0x60a567c055159d)) (q (w 0x6126b7c14501fa 0x7c6944d7182a2 0x14c2094d2989da 0x2c3c06a405380ae) (w 0x35ce2498a6c961f 0xdd26bac5710ba9 0x202c3b689711422 0x2df46194d77902e))))))))) (q (q (q (q (q (q (q (q (w 0x252c40b876d0262 0x14542304b7d9016 0xfdc10784229af3 0x35f60a4897e9af7) (w 0x279a6bfc14906fd 0x26ac20f4d818602 0x191465f8cb49357 0xd9c3578a430512)) (q (w 0x254c53a86bd1376 0x1e0c4a6897113ea 0xfc41aa841f0f02 0x2aca4ddc3af0d3e) (w 0x31c46504cb58a9e 0x274e36f89d29943 0x1ab239ac7350e91 0x118a6c1c6a10a92))) (q (q (w 0x153c69d405980b2 0x361618d89d89a77 0xd9c1bb80c71a7d 0x2c7c14483550506) (w 0x1a7c1d78a7b153a 0x254c41986f50eda 0xa0e1f8895d105a 0x2eaa54ec27d14f5)) (q (w 0x41c0c04bab8816 0x1f7e4b387de9b0f 0x4c44de8d8992c6 0x52c2844d8b87e2) (w 0x363e13083649b1b 0x2c7a6c8c3a10ded 0x26fc20f4d379a6e 0x36c5f34d9392ba)))) (q (q (q (w 0x1d943a44d9581d2 0x359e2c58d669b2f 0x1aea6ccc35706c9 0x17426cdc58f0c8a) (w 0x36762b885a90a1e 0x2c2a6cfc6e50fdd 0xa043704b0b82a6 0x4bc3744da18e92)) (q (w 0xea43574da3824a 0x15c2304da58d46 0x36a634f8a4c9b4f 0x282a6d5cca508c5) (w 0x8a46564dad8882 0xf401d8d689b5f 0xe4c0c94d698262 0xa2c379873c8327))) (q (q (w 0xfd41f5874c9b63 0x36d6205843c9b67 0x316a6dbc4db1a25 0xdea62dc6c90aee) (w 0x12544f34db984fa 0x2f2e2a98bca9b77 0x107c53a82a506c9 0xa963c4876d0dea)) (q (w 0x361a386c70d0279 0x19fc53f4d87848e 0x36ac2864dbd98aa 0x36fe07986e09b57) (w 0x3706030812f02dd 0x13e46e1c4990a69 0x125c6e14dc58b36 0x332e66584f89b87))))) (q (q (q (q (w 0x15246e3c6a1146d 0x372e31486ae9b93 0x37362b3857508e1 0x86410681930199) (w 0x1ba40348b6f06ba 0x35a423487230df6 0x3424618847b088e 0x125c27784f112b6)) (q (w 0x4c449e84db1866 0x1b242bb8d0480d3 0x1a8c67440cd849e 0x17e440041938fde) (w 0x8d412788948433 0x1bee1f886bc8bf3 0x1e32391c68f1245 0x643c7495b8032))) (q (q (w 0x13f627e816f092e 0x13f2674c01902e5 0x13c423d893d1862 0xf026e7c4db09de) (w 0x4943c643c18eee 0xecc6e54777825e 0x374624c87929b97 0x374e20284090595)) (q (w 0x1a9c5c34dd58706 0x375e3528468970f 0x2e726ecc40b0871 0xe2c35f4b9d87f2) (w 0x1d643d04ddb8d4e 0x155c2a4879c9bbb 0x23b42bb88769bbf 0x36661d48d989bc3)))) (q (q (q (w 0x76e0ef81db0e05 0x13bc278847b0f19 0x27617f809c83bf 0xdb217fc23d10d9) (w 0x1cda1dbc25d076e 0x3a224c4490f22 0x4cc5b64737829a 0x1e46063813a8267)) (q (w 0x263c430824310a1 0x91c12a887c931f 0x378e3688b4c96db 0x1d326f2c15906fd) (w 0x1b941df43ed87da 0x379e1a68db4877f 0x32fc6f4c35507c1 0xd345b28b5a9bd7))) (q (q (w 0x90c4364ded8da2 0x17ba2fcc5f910fa 0xaea6f7c26d0c62 0x21c26f8c44f00ea) (w 0x33627388b9019a 0x101c6f9c9d50869 0x37de1e489d49beb 0x27524e6c23b1399)) (q (w 0x37e621f8439080a 0xf245ae89d51009 0x6cc10048059bf2 0x215a054c1470152) (w 0x37aa0d9c8b301da 0xebc35b4deb89b6 0x37ee33c83648d6f 0x22e643080ed1171)))))) (q (q (q (q (q (w 0x22fa6fecdfb0d61 0x218a6ffc86701da 0xbfc43e4e0181da 0x1dc0c342ff940a) (w 0x380e05180ba940b 0x27c2702c05f02e1 0x4c46e749f1829a 0x66c165406980d2)) (q (w 0xf340eb81d10116 0x8dc127888c9b9f 0x104420782ca9c0f 0x93c1ec8df8881f) (w 0x36d66fb8db49c13 0x1e426f9c19b1be5 0x130c41e479181e6 0x215e4c68856907b))) (q (q (w 0x3a189c1990625 0x1dca4c6c0ff021e 0x1f3c48a47738d42 0xeac13183649bef) (w 0xf3459f82ca84c7 0x382e17c828a879b 0x11dc6d1849108d1 0x5a407585c316ee)) (q (w 0xa4c1c04e0d8b16 0x37d60cd8df49c1f 0xd2c0494e1183a2 0x38440e684350912) (w 0x1a26facdf5080e 0x1db438c89a11296 0x205c406880b102a 0x336066885480d3)))) (q (q (q (w 0x382242acdb51bf1 0x90c42a4db58d92 0x51c0be48558d92 0x5041894e0980de) (w 0x384619f84068627 0x2d6a66cccd9087e 0xf5c1e48e1393aa 0x385e3648cd91c2b)) (q (w 0x386606e80eb0dd1 0x3a70dc6430d79 0x103c6bf4e1d80ea 0x388620889fc9c3f) (w 0x388e3e78a8d0315 0x385a712c5ab08e1 0xb5c1b24e17847a 0x1af432e841e9c4f))) (q (q (w 0xebc357836b1b66 0x36cc6174e298d3e 0x1b1426485d49c57 0x38be3688a829c5b) (w 0x1b8e20786e30595 0x107a6f9c3c71be5 0xd345504e31972a 0x9ec15a4e338da2)) (q (w 0x1b1c62e4e359776 0x235c47b88f310ee 0x38de16a826698bb 0x37e45838333078d) (w 0x156c1dd8b169c73 0x8f40c04b1796be 0x33bc3034e3b8292 0x38f6546860299df))))) (q (q (q (q (w 0x38fe44280e710d1 0x390612485210301 0x1f7449e8e0d09f1 0xefa706c4db0dd6) (w 0xed43fc4e4385b2 0x53408a47f98d3e 0x37d208ac0cf0012 0x12861e889370942)) (q (w 0x2c2249bc64d0c05 0x13542ec40ff81fe 0x162c626893c9beb 0x3916113884c989b) (w 0x2c9a5c2c06d1709 0x51c4bf43dd87ba 0x50444b414780de 0xf2c1b7497f801e))) (q (q (w 0x1b846a24b27820a 0x391e18586009a8b 0x1f1a724c225107d 0x1b0c34e4d5f9abe) (w 0xd061a08b849c97 0x9ea5c2c211180d 0xae416e8cef0012 0x16345c242b7856e)) (q (w 0x393617e86bc970b 0x2c92727cd6902dd 0x93c71c4e518a42 0x14e629c857e9c73) (w 0x394e1658ac1126d 0x15ce2b2857308e1 0x3522718c3f51c61 0x267e1f88949133e)))) (q (q (q (w 0x2fba72ac63d0c09 0xa4c6774e578cba 0x3966207838299df 0x396e65f879b0f49) (w 0x3a72ec0211035 0x15244f34e5f9516 0x16ac0564e618aae 0x10d40fe81f90696)) (q (w 0x2d844fe83c71be6 0x20825b0c24f0816 0x367c31548218742 0x339c32d8ab89b3f) (w 0x16f42a784db0d3e 0x1ed44d089710fb2 0x162c2a784db09de 0x2ae626484708f6b))) (q (q (w 0x398e521897318ed 0xe1a665cccb0b79 0x39961498e230822 0x17625a7cb4f11a5) (w 0x27d462a4e67899e 0x33bc5a182b69cd3 0x6740e742b78526 0xade34282b69687)) (q (w 0x39ae098858b1311 0x1952736cbbb04f5 0x261434e4e6f8992 0x115c22a8a6c9ce3) (w 0x39562298e5494db 0x13c2734ce690ecd 0x26841b481df0042 0x10b469e4e7393ea))))))) (q (q (q (q (q (q (w 0xeac133442d93e2 0x24f24f8c36706d2 0x1cd413347d58faa 0xf9e1f383ec8e6b) (w 0xf5c1e484071a39 0xe1a1f6c23b19b2 0x133c2384cd9881e 0x34f600b836c9a3b)) (q (w 0x10da73ac2d50781 0x39de1a686351ba6 0x10e273cc76d1885 0xc545ae4e7b880e) (w 0x12e421f843d0ce6 0x39f65ed85bd0406 0x2a84708ce110871 0x384421f4e7f846a))) (q (q (w 0x38561218e151c23 0x2aba708c2431c21 0x8444b04aaf844e 0x89c66a4e818256) (w 0x357e6af893c9d07 0x4ac2ce820512c1 0x16741ff87d49d0b 0x3a062c68e808fab)) (q (w 0xdb23e4c3b70f91 0x17ac2784e878dea 0x1bd44d0875f1d13 0x4c449e87c70f82) (w 0x1f52745c0ed09b6 0x8ec6ec47d5826e 0x1f561aa87d49bb3 0x10ea746c68311e9)))) (q (q (q (w 0xccc21b4e8f96ba 0x332c65f87969d23 0x1802665c4db09de 0xf94101843b0cca) (w 0x126424883270b86 0x15342a186b90f26 0x114c0228ccb0a82 0x25c43ee8a5d127a)) (q (w 0x202c40a89a11296 0x136c2c58699101a 0x3a5634587b09d27 0x271453f4e979146) (w 0x22a430b89129d33 0x3a7674b8e8c9d37 0xf941018e470875 0x126424883270b86))) (q (q (w 0x15342a18793091e 0x24f422980451996 0x252c4b887dd14ba 0x203440588151342) (w 0xc9e26d858b0d32 0x228a5a4cb491819 0x1f544654c0d94e6 0x5d4652498f931e)) (q (w 0x263a723c2930572 0x10fc12a8e471d26 0x18b413d498f869a 0x193415a8bbb0cde) (w 0xf5c1e48b5d1582 0x263e1b0834d131e 0x347a723c9d50571 0x3a744c78e938d16))))) (q (q (q (q (w 0x263e478885b1d1a 0x227a74fc25511d9 0x22d244fc8bf0c32 0x263e4c78ea18d1e) (w 0x24f2751c3d31169 0x1b1c7494b319662 0x22ea4c7c98f1d1a 0x21fc4898a850e46)) (q (w 0x954447859d0d16 0x136c1a68a2f087e 0x228c47983ed0d52 0x1b1c479472390b6) (w 0x1844307860b0e46 0x2d5a391c98f1d1a 0x21ba45dc23b0292 0x2a161ec86a918ba))) (q (q (w 0x154453f89a31cf9 0x268e07884db0b16 0x9543ea88051189 0x228c1f688ed111e) (w 0xf244798bcd1346 0x1844391885b150a 0x22d44c78e8d0c1e 0x245a1f6c72307a6)) (q (w 0x1b2444188bf1d32 0x3a3430783ed0d8e 0x136c39183d907a6 0x38f430343ed931e) (w 0x22fe6e983808e47 0x268456b835903bd 0x19403082a90dea 0x24f46af87c70f82)))) (q (q (q (w 0xaa6076861709b6 0x11142a18dd10d75 0x77c277867914ba 0x2684739894b12e2) (w 0x1a64505880d1016 0x4c459841df89b6 0x263e7068c56888b 0x268e4518e771189)) (q (w 0x22bc4418e7f1135 0x150409886b91346 0x26844a584ef127a 0x3a0434c880d1016) (w 0x263c45a84db1d32 0x2eec0258078931f 0x149465282b90097 0x23c455e88c511da))) (q (q (w 0x268e1a681671d16 0x268c53fc68b11dd 0x19d42b28ab89347 0x3404477862d13c6) (w 0xd344d1860b11da 0x226a316ce951d2e 0x36d442a88831d0a 0x3a2c345891e9347)) (q (w 0x22bc48b89a311a2 0x22d474a80ed0c5a 0x18b63478e95131e 0x3a424c7c68b1155) (w 0x6cc45e8e230812 0x24ca0d9c16701da 0x2582193c8b3064e 0x1c6467448b38406)))))) (q (q (q (q (q (w 0x1a6450588170f1a 0x22cc09781250f1b 0x20141018bdb0a9a 0x11140d984db064e) (w 0xc9e32b860f0c26 0x1fb6222868b0fd9 0x1e3440685590f6d 0x17e42acc4db0d32)) (q (w 0x258409781250256 0xc9c3f688050406 0x183c32b898f0366 0x18b434784450c26) (w 0x38dc4a441b39d2a 0x3b406643278ebe 0x17ac50540cd82ce 0x1e3645a862d93ae))) (q (q (w 0x15942038ab91435 0x34041218d050876 0x228c476888f069a 0x3a540b384f709ce) (w 0x6cc2c5859d0b02 0x245c708889a8f6f 0x167474a87b7115e 0x1a623dbc1b30b16)) (q (w 0x3844465406980d2 0x4942ac47ed9116 0x205c38c816d025e 0x201410185f90d32) (w 0x334034898f0fda 0x16742c08e9509ee 0x1edc30981b30b16 0x1a0c1f68e8d0d1e)))) (q (q (q (w 0x6ce1468e34819b 0x27540d9878d1189 0x156643885df1146 0x1e3634581b31199) (w 0x1e323dbcad306d9 0x156445189d500d2 0x21c41e483d716ba 0x33474a83d307b2)) (q (w 0x77a066ce8d07da 0x1c641548dc1024a 0x245c6ff88170b16 0x1864308889f0d32) (w 0xaa60b382a30c2e 0xaa45a485df131d 0x2e6c2058e0e8793 0x37fc74080691136))) (q (q (w 0x59c30987ff122e 0x11142c588b88ab3 0x232a034c16700d2 0x1aec2f981df1bee) (w 0x4942298e730cf2 0x136c49e84f9025e 0x202c4b8894b101a 0x329448a41df8d32)) (q (w 0x245c27e860f023e 0x77c2c585951196 0x26844a584ef08f6 0x205c406880b0e32) (w 0x22d426d86991416 0xaa403483c9157e 0x1aa415483c90ab2 0x1b243638e8d07da))))) (q (q (q (q (w 0x2472034c68f019a 0x18b2066c91f0c1e 0x1a446b41df81da 0xaa64df8a1080d3) (w 0x39521e4c21b10f9 0x185443f43ed84fa 0x15660a4818489fb 0x5c23c6c3f71115)) (q (w 0x9242ec406180c2 0xd5462a47ed8a42 0x227e12e836490e3 0x2a3a459c10315b5) (w 0x26ac1b342a98552 0x302a45cc35507e2 0x1b1468048bd8a26 0x247e2898d6e923b))) (q (q (w 0x165a499c2371b39 0x93c717459789c2 0x1e46076879092c3 0x39c2054c00d0151) (w 0x1b1c73b498f8d2e 0x278e11a8df29347 0x343a04dc2070135 0xf44ad4a119032)) (q (w 0xd06119834092b7 0x2a250dc3bb1605 0x90c6f640a988de 0xc4e07c8312950b) (w 0x3852250c2350941 0x4ac5c24abf8d92 0x2b6e34288ee95a7 0x1f3c65284ad1b4d)))) (q (q (q (w 0x18fc6994b038316 0x2d443714b318c82 0x86c0b64b51881e 0x2e6e0ce81fc970b) (w 0x108262bc25f06d1 0x2cf436042a98552 0x88c114884e98bb 0x3406038817e99d3)) (q (w 0x175256acad510b5 0x132c2ea4d0f846e 0x21dc07888b49abf 0x299e0958a669adf) (w 0x233209dc4570275 0x1ec44514d9d8c12 0x222430b88969b4f 0x22ac30588ac9b6b))) (q (q (w 0x184448a4117822e 0x162c70648a99152 0x37466d38e8c915b 0x1e4420dc41b1619) (w 0x30842e186bb0d82 0x205c37a84910932 0x11440a87dd12e2 0x252c2c584fb14ba)) (q (w 0x2c3626d86991016 0x332c2a685430f25 0x2c3426d84fb008a 0x268426d858b14ba) (w 0x1f74405894b101a 0x1b022a1c699102a 0x162c52e8d7707da 0xfb640589711296)))))))) (q (q (q (q (q (q (q (w 0x1a6426d854307e2 0x167462e84f88a87 0x114c62c4b0d87ee 0xa4c66c87cf023e) (w 0x317630588f09843 0x272448a4ccb9d1a 0x17c42a188ec9393 0x297422986068a87)) (q (w 0x150c45a4ded9296 0x30822a1ce8d00d2 0xdb41d086b90c6a 0x282c27785eb0a82) (w 0x205c37a8e9d09b6 0x3a3434c880d1342 0xcdc31a8e1e8bd7 0x3b46b78de110b6))) (q (q (w 0x1b142db85eb01e2 0x150c45a8e9d0526 0xbc431a83cc8bd7 0x1d0411e8de1066e) (w 0x35c07880f31ade 0x18b46f4813310b6 0x23141f881df14f6 0x17c474e82a309b6)) (q (w 0x1db42a186c50b6e 0x1a42f58699102e 0x77e47788b51d1a 0x252c4b88b0d111d) (w 0x1a426d86991016 0x23bc66581df1d1a 0x17cc27c40698d16 0x1a6347806883bf)))) (q (q (q (w 0x33219bcc5d11dd 0x347c74640cd8ffe 0xc54711406980d2 0x150e30788f0879b) (w 0x1a2c03445eb91e6 0x18b608f8c4280d3 0x13ea3ffcaa511e9 0x36cc2104b0d825e)) (q (w 0x332e34688e89843 0x33e42e14de980d2 0x37ce30c890099f3 0x3a6c0c4991b01) (w 0x1a44744df79696 0x22408881d69c2b 0x7c469c80bc9c3f 0xb9c13d41f1833a))) (q (q (w 0x13e2711c2b51776 0xc1c16547c58f8a 0xaa61fb82a8860f 0x1504717c7db0b7d) (w 0x18f457386049c6f 0x19dc4a186bb07ca 0x25c44a5858b1bda 0x62e1e6818a95cf)) (q (w 0x7c6044823703e1 0xf361d283b10e99 0x165427086a50a6d 0x1a961ab83668a6f) (w 0x25c427f8e551365 0x35445be4ded9296 0x25c466186990c7a 0x4c44a68db90262))))) (q (q (q (q (w 0x330e271874096fb 0x35a416a838b1b61 0xde46848c4105f2 0x1c6437a894b1a92) (w 0x1a6440b880b0eda 0x3426098835513ae 0x330a57dc10115f5 0x330465784fb07fa)) (q (w 0x1092660c1311296 0x330e1d5836d059e 0x202c4b8894307d9 0x11c27f43ed8b16) (w 0x354609c8379008f 0x21d26b4c3510ce5 0x303447a4db99c0e 0x38f60cc800e981b))) (q (q (w 0x3302030c12f00c1 0x252c0988caf008e 0x330627084fa808f 0x1c1407b4e718b2a) (w 0x138c6b640f78db6 0x373e1198dce9adb 0x39ce1fe827f14e9 0x2f273bc1431949)) (q (w 0x9545fe4e7d813e 0x26ae4d58d8e9cff 0xc62740c0fd001d 0x259c1b3464f8c9e) (w 0x1c4c38889f51296 0x312609580e51892 0x3a1616282c7082d 0x2972745caaf107d)))) (q (q (q (w 0x1edc0b94e918cfe 0x31262ce8c488f6f 0x3522749c0e51881 0xcec5ae44d789ae) (w 0x258c3ef8a1c9d33 0x25a3efc3ff026e 0x80204bc0c105d2 0xcf416542e992f2)) (q (w 0xb861708638867b 0x212a4b1cd6d01ed 0x16743ef484b9a4e 0x25c44a58cf88fbf) (w 0x1aec1808648943b 0x33e633b89430c93 0x13e427d80450f25 0x3a7606587a29a4f))) (q (q (w 0x3a02752c4010d81 0x1a4c45a4e818216 0x3a406d86e89d4f 0xfb61f686988dd3) (w 0x1a2c19b4ea987e2 0x238430588de9d57 0xd6409781e69d5b 0xd9c0b68cc306da)) (q (w 0x1c643c483ad01ca 0x79e34c88170dea 0x3940f38d3d02e5 0x205c37a8719075a) (w 0x10141c041e78d32 0x3641e64d3d9c8e 0x4bc22b84fe81b3 0x342e2718d0a879b)))))) (q (q (q (q (q (w 0x35d20f3c21b03cd 0xfc45be4d758b56 0x26564ca880a96fb 0x3da6f2c29d1bc9) (w 0x88c29e4e47818e 0x18344584eaf875a 0x8ac41b48b19242 0xe8c1b24eb18446)) (q (w 0x1d0439e82650de6 0xddc09c82630516 0x1db437a8a750266 0x1a6c159426586aa) (w 0x2241378b27066a 0x2a6219ac077048a 0x1464285469b875e 0x3ace28785048e7b))) (q (q (w 0x31ba75ac64b0c01 0xfdc34d4c6f8da2 0x3b40b6469b841e 0x3ae63108cb89d6f) (w 0x2fba13fc27f1b41 0x18f44e54da18c3e 0x377c2a580f69397 0x1af207bc6e10f3a)) (q (w 0x1bd44b888271cae 0xd541b388b90eb6 0x12040434e578d3e 0x12063688de6810f) (w 0x142428585af08c5 0x140454584609bcf 0x180c30383850c96 0xd9c4cd86b48a03)))) (q (q (q (w 0x2a2e1dd80f10ab6 0x2d944d48b4716b5 0x3a345a7892e96b7 0x3c44fb8b5e969f) (w 0xc361868b2893ef 0x34c1cd81c30359 0x1424475439b83d6 0x174c6f4853f03d6)) (q (w 0x184c48641eb8aca 0x22d41aa8cda9653 0x198c301827d118a 0xe6c0a886b90d1e) (w 0x32446508509023e 0x173c2e9825309b2 0x23ac236856508de 0x2edc165466380d2))) (q (q (w 0x1414638816108c6 0x70c35c86350a12 0x174c2378c910346 0x70e2b28a1903d6) (w 0x70c5b2c06911d5 0x198c0f585d304b2 0x336e2b285cf09aa 0x1ae4202866b086d)) (q (w 0x34c1cd8161035a 0x173c648850918e2 0x15942e9824f03d6 0x1a466d88eb02c3) (w 0x1a2c31c46638cc6 0xe6c0d686b9058e 0x2d94648850901a6 0x11bc33184d9049a))))) (q (q (q (q (w 0x15942e985cf08da 0x58412c466383d6 0xb1c345863909aa 0x34c1cd81ad0d72) (w 0x173c2e9846d0a12 0x58664881eb0aca 0x58412681c309b1 0x173c2e9846d08de)) (q (w 0x58603488eb0aca 0x310a0e1ce51121d 0x221446983551cd2 0x54459288c111ca) (w 0x13640e18509023e 0x584641824904a6 0x11b423780690cc6 0x332c2b285cf0ba6))) (q (q (w 0x2ee05780ba82c3 0x27f20e1c20f0fcd 0x7ae2138b5d0736 0xb1c0d680d31b55) (w 0x268c34581cb0c72 0x2eb20f5c1eb0d72 0x9dc01a800f02be 0xe7404a868b089a)) (q (w 0xd623681ad058e 0x2566e98ba50595 0x1a2c31a8d1f11e9 0x118c04a83d70d72) (w 0x3406981ab0a1a 0x2040f5807f006a 0x11bc1218257049e 0x32442b2868f08da)))) (q (q (q (w 0x58428785170a2a 0x1ae20d6c6c90b46 0x2540f5c63507ae 0x34c0d5850d08c6) (w 0x136403f8035001a 0x1a3c040846d08de 0x143c28b8c910a4a 0x168c2b285d502c2)) (q (w 0x3a3a006c6c9100a 0xe1a01ac0a3068a 0x5741008035015a 0xd623781a90816) (w 0x2f3431a8dd30875 0x102400480ba80ff 0x22c1a28119004e 0x136417682e10c72))) (q (q (w 0x316c0d1868b00fe 0xd40068a1907b2 0x3244347846d08de 0x17540b0850f0a2e) (w 0x6b42d185650d92 0x23fc30888a4801b 0x37a400688ea806b 0x229473f8df2801b)) (q (w 0x25630b890280ff 0x6c2056c1571ba9 0x55c1c180d5080a 0x249c304892a8177) (w 0x18dc4d180cd1242 0x169c28485cb0d72 0x201434185c700b2 0x37541c284270d92))))))) (q (q (q (q (q (q (w 0x1b244028ca50706 0x10dc1cf89d48233 0x9ac01282ee8347 0x1a2c7114025801e) (w 0x374c215837d004a 0x2ec0d788050346 0x3442a86c91c72 0xae2012c11902be)) (q (w 0xa3403ccbbb00f2 0x57c012842f16ba 0x149434780810232 0x139c3648e39100a) (w 0x2d9466540259996 0x966e880250103 0x386a05dca811145 0x1a2c01241198802))) (q (q (w 0x1a0c03f8902804b 0x39fc486407f804a 0x1a0c453890f0c32 0x5442da41a3804a) (w 0x12145ae88bb16ae 0x174c25385d909b2 0x39fc12a800d0d92 0x2672006c0250a4a)) (q (w 0x2014006807f00d2 0x9412a86c90b6e 0x1fc28e800c80ff 0x1a40d1400d804a) (w 0x9412a86c9100a 0x342b78e1511f2 0x145c0a88bfa80ff 0x2014292868f00fe)))) (q (q (q (w 0x954006856f0aee 0x23d2006c6c9004a 0x3002012ce9718d6 0x46c0a28d550c06) (w 0xc3428b868f0d1a 0xccc21e8315145e 0x1fe12a80250d92 0x1fc0c08c1b1441)) (q (w 0x33f203fc2550a2e 0xccc186807f0062 0x9428b82550d92 0xc62d18160804b) (w 0x1b2428b8b5d0909 0xc4012847104aa 0x1412012c5170d92 0x169c12a85d7094a))) (q (q (w 0x963648517004a 0x3a4a03fc11f18f9 0x52c62f411b8776 0x68e475899d02c3) (w 0x382467e8d2318bd 0x37ac3cd8c6c8353 0x183c3098699101a 0x23cc46281ab8d3e)) (q (w 0xd846b78e3316c2 0x136c4478e1711ee 0x1a4c5428d1e835b 0x5040d688b504b3) (w 0x6ac47941ad911e 0x96445a8d6f1c66 0x1d40be8149118a 0x261426d81ad001e))))) (q (q (q (q (w 0x68c47b81a91332 0x8f406b8e171c12 0x68e42d88ed111e 0x6a629a8e5509f1) (w 0x6ae0b8801502d9 0x6b61d983a71a69 0x227a12cc3d7080d 0x6440c42778772)) (q (w 0x5cc27984ef0072 0xc8c3d342e182da 0x30e41c842ed8642 0x2a6a186c9c70d32) (w 0x6ac0b8835b0076 0x1c64186837706f6 0x1a6440b876d16de 0xc864c38b82861b))) (q (q (w 0x34da1bec5151649 0x231a1c3c3f10d3e 0xfa1c8c8c900d2 0x3441c2439b875a) (w 0xf663668a8281a3 0xf62204c3af007d 0xebc20f43d9848e 0x10ae30488fc884f)) (q (w 0xada217c32b1b25 0x8943b542b78d12 0x12061218480889b 0x96c33c8da10bdd) (w 0x12161d7836d06ce 0x1f32252c35509ad 0x140c2d044a788fe 0x22f460a850a89af)))) (q (q (q (w 0x1c32281c51302a2 0x14961aa80e101e6 0x13ba2b2c0e11b7d 0xad22b7c0e109be) (w 0x35643c045a1869a 0x171e1fc8bae8b6b 0x20322e5c54517b1 0x254c5624637971e)) (q (w 0x18e634c880d1342 0x158c2e946638a9e 0x3352364c5a30cd7 0x1654586470d844a) (w 0x36c2af86e709c2 0x1ebc07480ed01ca 0x145c0a58a0c8f9b 0x20162a486b08fcf))) (q (q (w 0x20661aa83af18d1 0x215606e80eb0dcd 0x181c30083110ca5 0x10e44f9843e8623) (w 0x22961088eb6913f 0x2a245dc679146d 0x31c2054c5ab047a 0x41465448bd8b46)) (q (w 0x254c5808d8e9183 0x8ac3b549a393ea 0x27d44a98dfc8ed7 0x27de1dd89f693e7) (w 0x12a24fec45b1d69 0xb9e16282dd05ce 0x14f2254c339078d 0xcac213453d875e)))))) (q (q (q (q (q (w 0x18042588504884f 0x105622d8414941b 0x117414a8ccf0a15 0x28862b68e669433) (w 0x2a1616c82d31349 0x33e06780d30399 0x2b1607283bb06d9 0x9fa0dac53b0369)) (q (w 0x125c3c9427f8752 0xc4e1188312892f 0x14ee0e786f103ad 0x173a378c5a30a11) (w 0x1212580c4c90d96 0x205c40686f512a6 0x86c0728a8e890b 0x127435e4b0d86aa))) (q (q (w 0x10c4b880f7137a 0x15743c0801d01be 0x108429e8a8f18d2 0x1a7c1aa8a3315d6) (w 0x3de1da83f1161a 0x364a575c58b1785 0x15d44af4b0d87e2 0xc5c057495f88da)) (q (w 0x105e1cc8416862f 0x37d25abc6411cc1 0x3e47204b6184a6 0x2e3e18a82ca96cb) (w 0x2e3a5d2cb930a11 0xe6433a867305d6 0x2ce60ae8b38971f 0x201a0f0c1e109ad)))) (q (q (q (w 0x136c5ed480788ba 0x25542de4bad8a9e 0xefa5e1c54f175f 0x38d25ecc3f907fa) (w 0xe845754bdb858a 0x30566c4893897f7 0x30e64d4833b078d 0x305262dcaa1046a)) (q (w 0x7a2638c58b0262 0x13e20f4cb070952 0x1432254c535167a 0x12d418b4b3d82ba) (w 0x2f661f88bd8862f 0x29e263ec5191b19 0x279a641c4ed0bce 0x130c2e049319262))) (q (q (w 0x1a6461e89948987 0x1b022e0c3ff0252 0x1e3a4cac59307ee 0x28c04b4c3d803e) (w 0x170a04bc339047e 0x1702648c5930422 0x29423845c18b26 0x192632486be9953)) (q (w 0x1d42667c06b1cf9 0x142a064c5310192 0x55c1c2453188ba 0x153c26d8ad282af) (w 0x6960d28a088ea3 0x100a569c5931901 0xc046ed89e70766 0x1dec34f86bf0a6a))))) (q (q (q (q (w 0x1b44510477b8eb2 0x2b462b48ad09903 0x74a5a1c5691685 0x74e19c8345078e) (w 0x924005810312bd 0xbc243844e8673 0x21dc082885a868b 0x162c50e444f916a)) (q (w 0x257e30588fc890f 0xc1e1cc82df060d 0x2bd4074801713ad 0x2ee05d816e8733) (w 0x329250ec2231999 0x49c3704af582ba 0x117461441218242 0x18de31b86989853))) (q (q (w 0x333642282131129 0x22dc48886ef10f5 0x1bbc43b48b791f2 0x243a66ac8e911ee) (w 0x1dca66dc90300d2 0x298a3b9c4dd0a92 0xbdc32e849d0a5a 0x1e2420f86bf0d7a)) (q (w 0x11fc4058971102e 0xebc521869f17de 0x390a69bc80d12a6 0x3946764d598716) (w 0x11ac23685b099db 0xddc70583788b63 0x351c1908ab49b13 0x107c16986ae956b)))) (q (q (q (w 0xc0429a4d478766 0x14842ac4d8d9272 0xb6c0434559847a 0xb6e2d48b38810f) (w 0x22ca2d6c5ad18f9 0x8ec7044245848a 0x1cf60a8873c9167 0x2e3a506c45b1419)) (q (w 0x53466b4307860e 0x2d461198b509673 0x2d6a0d9c2c50365 0x92c0e94b5b8da2) (w 0x2ee0b380ba83a7 0x2ba0cac2ed0329 0x2f606280bd0612 0x10146e989d519b9))) (q (q (w 0x37ba176c2931c1e 0x3162184c26d1be2 0x205c38c816f12b6 0x20344d084ef08f6) (w 0x101650584db0d32 0x3b4242cdad0909 0x121434c495b8d32 0x27cc30f8c9c890b)) (q (w 0x254c22084eb0d6e 0x30f427744eb875e 0x2f945df4b8f89da 0x11942a48dc91b06) (w 0x20344a989a109b6 0x169468744658d32 0x159c6374be58ace 0x2b240d68192987b)))))))))) (q (q (q (q (q (q (w 0x254c71586470e8e 0x64e3ac8699101a 0x2faa0d6c1df0a69 0x179c5df41df8766) (w 0x26842a48d8308ca 0x2efe34c880d12a6 0x34dc5f786291b65 0x2fae34f880d12a6)) (q (w 0x2e3c4a989a11905 0x111c5054c6f9342 0x31f60978da31c32 0x320e68f87d31d4d) (w 0x327668f83551d4d 0x1d646ef818f0a6d 0xfe43d087990e42 0x344464e83750f46))) (q (q (w 0x17c42ef84db04fa 0x1db4503880d0d3e 0x231459b8699102e 0x1a5c60684f719de) (w 0x1a447b85eb1a3e 0x14de6ee87a2831f 0x63c0d48595193a 0x303427b8cef118a)) (q (w 0x17ac2f88d1f0bbe 0x20346db86971906 0x252c4b88dc50d3e 0x1a447b86991016) (w 0x564732418f89b6 0x22d429b8355118a 0x16742ca888f0d26 0x37140c782950352)))) (q (q (q (w 0x202c6db894b12e2 0x17c434f8699101a 0x347c2f588f70bbe 0x136c34b8069181a) (w 0x1c8627b8b02831f 0x23123ccc5950eb1 0x37143cc47218e42 0x252c4b887a10352)) (q (w 0x20344058db70f46 0x17c426d869f0d32 0x1e8603488f68f33 0xd5414a85df0f32) (w 0x1c8634988b50e42 0x5402982ab1111 0x108c3708203003a 0x18143ce82f105fa))) (q (q (w 0x351c31e81ef156a 0xdc2f883f10df6 0x14dc1ad869f06e2 0x37146db85810b2a) (w 0x17c426d869f0352 0x254c3a1878912f6 0x202c4b8894b101a 0x205c3b683f10266)) (q (w 0x63c32b88d70d32 0x2d6a029c06911ee 0x63c45a888f0486 0x14dc1aa80530267) (w 0x177c2f881a90b2a 0x371434f880d1b6e 0x1a64405894b12e2 0x1c8447b8b3709b6))))) (q (q (q (q (w 0x3cc099405380d2 0x36dc4d080371422 0x25c46e2869f101a 0x136c34c880b1296) (w 0x1e6603488f7166e 0x80c15584131111 0x1b84211801d002a 0x16541ad879d156a)) (q (w 0x1bec6a38a4b0b02 0x1e6446b83f1137a 0x154028829b1a22 0x63c32b805304fa) (w 0x1e242ef80370be2 0x254c40b87430eda 0x371434f880d1b6e 0x1a64405894b12e2))) (q (q (w 0x23dc59b837109b6 0xaaa00ac0690e42 0x8400c8bb506e6 0x284446b875918b2) (w 0xd7445181330f26 0x152429b835506b6 0x2cdc00a8a0b09de 0x1d0c2ef80370be2)) (q (w 0x20346db89a1102e 0x252c4b88dc50d3e 0x1c8447b86991016 0x379200ac4db00d2) (w 0x1674462888f0816 0x25c424288d70952 0x23dc34c880b1296 0x14675384db00d2)))) (q (q (q (w 0x1fec324859508d1 0x3a9c0288cbf00a7 0x252c4b88dc5002a 0x1a64406880b1b6e) (w 0x63c32b84db0d3e 0x1a447b80370be2 0x369c06b8e08802b 0x178c74e86e080a3)) (q (w 0x8dc0288a0b0ec6 0x156c63e887710b6 0x31bc3ce846918b2 0x165444788ef0f26) (w 0x25c40d48dc50b3a 0x20344058db71296 0x23dc14a869f0d32 0x1a401b80151b4e))) (q (q (w 0x316200ac5f109b6 0x1e743c986e10196 0x4e465288c480a3 0x8b202acda7023e) (w 0x20c05b80b5083a 0x40c12281d7107e 0x5bc42d8313001e 0x15462c8041007a)) (q (w 0x29143d183a100a2 0x282c3b185e70bc6 0x205c38087190be2 0x1cb42a088ef12a6) (w 0x223c637855b10ee 0x2efc3a587a9098a 0x195c34f880d1b6e 0x202c4a589711b8a)))))) (q (q (q (q (w 0x136c03488f70d32 0x3d45f588d68083 0x2d600080050346 0x1f3c46b8b7d1189) (w 0x2d40b38d050da2 0x13dc02a8c5908a6 0x1d644778da709ce 0x1043a387050a82)) (q (w 0x31bc2ad8877046e 0x16042ce888f0d2e 0x20346db85f11a4e 0x371432b8bbf0d3e) (w 0x1a64405894b12e2 0x5426d806911ee 0x3a02ac5b7031e 0x345405ac3130022))) (q (q (w 0x32fc70c8c5910b6 0x8dc02080550f26 0x16042ce8877111e 0x349c23485410ab6) (w 0x195c2db8bbf18de 0x36dc00a85f1031e 0x25c46e2869f101a 0x23dc34c880b1296)) (q (w 0x1b8a020c4db00d2 0x5245db8055859a 0x31b452288c50c56 0x3d417f888f06c6) (w 0x282c33e87ef10ee 0x1c1c2ad85810b3a 0x349c3c785370e8e 0x37146db8053171e)))) (q (w 0x25c4232885b0d3e 0x202c4d089531296 0x136c2db8699101a 0x177c2f8818f0cae) (w 0x3d600080050082 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(6,139103321989303),(10,8523409146195126968405),(17,130868728892618215167950853),(18,1139534415212847257),(24,9445872500154771898583),(26,1035944473803038804),(31,436884902009806879),(32,8523422706472032329813),(35,1022569303526504009374862876676),(37,53198971810221708677349513),(40,20106642464881929392296207159186735108),(41,1010274528974153514628198023244),(42,549700692219143812352968933421),(44,126457663250599),(45,59848580340445931772117127),(48,10330568516987066195975),(52,16979255381),(60,6494015113552454615174),(63,1396198901304147999),(64,2072790),(67,1207024624592855044),(74,1117009262599110697),(75,515044718680813029445344657553),(77,5801001902343641559859117187842065),(78,9961593115210722435078),(84,8301967165713808564359),(86,968380035039068307),(90,67103500272163014082347013),(93,10330933365181262250004),(94,515045321926098099812703469702),(95,62870636581021727692275848),(100,28715161434176124608938005),(102,131956832239737),(103,6936696433976968110220),(104,9187518989634968404065),(108,19647295278696244109811718),(113,15436415097),(122,571996304839430011711232606215),(123,4611978782643293782045),(127,815238954265788563),(134,9150274193224595308596),(138,7822243731756700311687),(139,126459139391609),(140,1720442135448510495),(141,11363757329598631878681),(142,1837521980522930254),(144,1787946096174227460),(157,2089303612203383391475212316983300),(158,6288235297788053268561628361850898),(163,8302007703608214364295),(171,118209782268051),(176,7969961819875954598036),(197,1080990916981219497),(198,105565935476894),(199,131949516218453),(201,1393961290185034957357020174155176724824334380),(202,277325772619590373231521382449),(208,986374640124461203),(210,968376734893375635),(213,1261025489527685125),(214,115465033909150088096833618),(217,8412539555311223431337),(218,995397782834733202),(220,1724914395572043808),(225,544971293066518553),(229,118209782292615),(233,66498041319241612252029068),(234,14966907031),(237,1022575346901097381969671741463),(239,11806479192864682352657),(240,237713202851810145945258303511),(242,1475820599486753849348),(243,299611715862578624195939508249),(244,9445602261083425579153),(245,9445872508950931841197),(246,67405731727066671241920652),(247,33854018585804027250196524),(248,557121078272726585324201902213),(249,29319919527921814218211350),(253,1711436584387518493),(268,124826092380720636409298983),(300,1139516821416157343),(305,11363649248705133297709),(306,71946534327728328561881216470743367720),(315,11363757328498919055401),(319,2535452245765937192140834678652932),(321,4612194981814492127285),(335,11437274089915827929119),(336,8486358058452787724441),(338,1072075721353374567144484126761),(340,28412155107918484695408660),(343,37782695435645196773670965),(347,1121523315171057833),(353,220455974060076),(356,1135012671898681519),(365,1013428127954034847),(368,6896712539471997906047565113270292),(370,125355601207437),(371,1153054011194450085),(372,67102393472023290648313988),(374,1040437629077069993),(381,1396146124410445839),(385,128452426897000134244352014),(387,1153054009718202557),(388,596756317761064548367097733273),(389,131957436039345),(390,299601136839274751560570314774),(391,113260906135695),(392,131956899168454),(395,131402243891334),(400,1396182408629723183),(403,6247705145133938837241673724141572),(404,1080943079768596521),(410,6678482549341814923397),(411,15436906617),(412,8301958157964865118341),(414,1085469776657350801),(416,6383334645262242160775),(418,14228693133),(431,19042574141505591390339090),(437,14020088513050473570349),(446,136905372737751),(451,37783101282017120587538480),(456,1139528367697477686),(458,1270082716897075218),(459,130870721258093759498174490),(460,84629271732816998652125189),(461,436884901539864605),(475,11363433064927097757716),(479,19345063877848428137775132),(480,37479061866046405432672284),(481,37478951172067865758367772),(483,106115557081245),(484,8264843959344669401113),(485,103915996954781),(486,12618036868861837647879),(492,9187564022332707283097),(493,37782916774043986845630496),(494,1139510222534189209),(495,4501442454832206561312),(496,13909236889828251287559),(497,1135011022027219100),(499,1819489987813892140),(500,11806479192865621934111),(502,8522940750940877602871),(505,1441187618040832017),(514,299611715862668680794116096018),(515,106115691282591),(516,563003284097769503),(518,7969862721992052097160),(519,105015642783903),(522,1040455223477985487),(523,860291444891828382),(525,93091826302137192954470420),(531,96718677764131257546350633),(533,1026937270857162836),(534,9482495749231448629383),(535,37783101291024319976538153),(546,4464535452037144829977),(548,1319609671501783044),(550,11806208974137992618001),(551,81917106159640),(552,66498890031599139232579645),(562,37783396479481139375562837),(564,224306412503116),(571,1585320401457225760),(576,8892344059559316627615),(578,567014321389071048804407877652),(579,15238595925285077114912),(581,1585320401323090000),(587,3763563682484472832006),(589,8377581055865370199753447348756550),(592,7121258456903845126292),(593,1153058408838643864),(594,26296424243129542303227924),(595,32946770778245046251143196),(599,68009604521225754697244822),(603,8892371093253319286929),(607,12987016787981905797152),(609,106389641527148872808505361),(611,14610325754071686414352),(619,29017724957496355706208286),(626,14351972260597132320786),(629,1032511208379248949119349596181),(638,1026906484531077148),(640,1085494518353420454),(641,8486470664936548933766),(643,67103352950413652806238343),(658,51509329334359951176778211917119528966),(664,1040450275608019079),(666,210015110414430),(667,8458066892923630353929916713107506),(668,8265145769249046364316),(669,5111711971772587458231506138464396),(670,37781330218939061262123040),(673,15436030065),(684,9187491959239500570760),(688,1720435537305329726),(690,1787975784867209222),(693,1139531116677685405),(695,1531274456545533971),(697,139103322218702),(702,1139543210634780829),(707,12986944727639021322271),(712,12986944721041146249247),(715,1540281106178498585),(720,1085473624411127972),(726,1121516718168203417),(728,123160269340877),(730,1445724207446810686),(736,544988884917018649),(739,210014103363639),(741,1711436585126076507),(750,213861857525859),(757,16108011641),(764,869283245211238428),(790,1396198901975277621),(795,68727597793372),(796,4612231013362102345748),(797,77380550699847784177467564),(804,115465919339359775612452942),(807,72845418439608621499465870),(817,4612231013362437890068),(821,77379554490088964776173728),(832,1927607717301207090),(845,37783433354935644281102361),(850,1387141674538803220),(857,1711436585126035516),(859,14020088505352482988085),(868,77379554476576516559511712),(877,213856219611140),(878,1396146123605008409),(879,216055242866692),(880,218254266122244),(882,213858904293420),(883,222652312633348),(884,1842001386330562566),(885,3514711),(886,15385147558008749203476),(887,562996686222671901),(888,1013430327178879126),(889,216057927548972),(890,3547445),(891,4612100396326377136148),(892,549495783079452719),(893,1720442135247331383),(895,3318031),(896,3547409),(897,124826092160020613624643610),(900,3186967),(902,10330469437794794242065),(903,3350807),(906,2629913),(907,3514649),(908,3547417),(909,3219739),(913,131956898906278),(914,3514653),(915,3547421),(916,11363649242107862130708),(917,3547423),(919,3318049),(921,3219749),(922,30225285519868054475153412),(923,824242854582960260),(924,3350821),(925,3186983),(926,1121514518004293785),(927,3252519),(928,30829305680793252013326340),(930,126035017979635242799349786),(932,217707194990636),(934,222105241501740),(935,224854020571180),(936,4612122915425703157785),(940,222657145061452),(942,29319919505397767626555414),(943,11363577185613537116185),(946,1787959290313760772),(948,3137847),(949,11806353092076122742801),(950,3547447),(951,14647120165776485146642),(952,14757800630218742456338),(953,15385147559110341468186),(954,1711436584052031547),(955,30226355566146061338861572),(957,7748189982017836973216184568037406),(958,3350847),(959,1134992872366907445),(962,3579082729299630407712),(964,3547457),(965,216060880781411),(966,819741997962616886),(968,25691666153878105062809606),(970,3318087),(973,224307217989731),(974,217709342736460),(975,3252585),(976,8322211925),(977,1878068121400131634),(978,1945622115810689074),(979,4132476041012858945552),(981,1720442134375030846),(982,563003283292282909),(983,3318109),(984,15301812265),(985,762589200042650530362150666244),(986,4612194978517433884692),(987,18135842811238431282331656),(988,1540298698834763846),(989,106115557138606),(991,68010194893611054185111712),(993,1720443782971269151),(994,4501501001627026997318),(996,762589200042650528713487319046),(997,1026915284316102793),(998,8215222669483448878810430521417749),(999,127006882062505),(1001,68725181423645),(1002,391859900516835359),(1005,2891897),(1006,3514721),(1007,5838921759),(1008,562997785868541983),(1009,1396163716932083743),(1010,544971293200973856),(1011,1013428126947205273),(1012,544971292596756509),(1014,77380439947315850935247001),(1018,14462751817976295047214),(1019,15301812337),(1020,4612068869480053448724),(1022,3481969),(1023,983124),(1024,1860053722890649650),(1025,77380144799411771899838671),(1026,14020088513048997437500),(1027,1040450275608289415),(1028,564567155771003225575670390932),(1031,3121529),(1032,1153054011731583152),(1036,37781330218940160975044630),(1037,15384967400829514850324),(1039,69823731201487537983512728),(1040,869291495843684413),(1044,3137845),(1045,210013231210558),(1054,6715263423305535332406),(1061,1080943082923106385),(1066,1824004580007124998),(1067,6715317487940734992405),(1077,9297843613625530097688),(1080,11363577191111229612061),(1103,9445602263833949544608),(1106,84628386424209449347653654),(1108,1035951070872805472),(1110,15827743312241110491157),(1112,1117018063188721767),(1113,7121204408210355814535),(1115,76170222797047273213313074),(1116,2398346975800010866708),(1117,563016480049299507),(1118,1013430327178879111),(1119,106115154411686),(1120,8301850071023783952520),(1166,1139543211977056432),(1167,968391028141875336),(1176,56826586148181901351099326660969087020),(1177,8302003224201131188381),(1178,99517413433477),(1179,132506654728358),(1180,210015110283326),(1181,1720443783440949279),(1182,1540282755446382614),(1183,1531291499445788740),(1184,1878069770868924493),(1185,210013029818430),(1186,12618009843414641926169),(1187,11363577188362718978073),(1188,11363577188362450542617),(1189,3383639),(1190,3383607),(1191,3136194219649335025689),(1192,1720443783642275871),(1193,3416445),(1194,1589839396126556220),(1195,37783433354953239219109920),(1196,37783433323428041827393568),(1197,567014321389071048804407877657),(1198,1720443784716410942),(1199,1026937271394033748),(1200,1085491218207924381),(1201,56826403581734853130793640006887981060),(1202,9445602264933125587089),(1203,1540282755446104086),(1204,1396149973036736534),(1205,1837530776884428881),(1206,12544348973408069525524),(1207,99516071190662),(1208,3383679),(1209,3137917),(1210,563001636642340924),(1211,4612100397426023039007),(1212,87421443301508),(1214,11363464594523139842073),(1215,68914417101837637952241694),(1216,136903761535060),(1217,119307280253024),(1218,119305065463832),(1219,3137657),(1220,3468402264857574031380),(1221,15385147560759206117436),(1222,99516339626118),(1223,140754199248920),(1224,86867257270295),(1225,3137889),(1226,1720435537305149471),(1227,176479804309566),(1228,119307280056404),(1229,3121461),(1230,119307280056406),(1231,26297272815877679992971289),(1232,3416405),(1233,126035128835757662777286697),(1234,544971293066657824),(1235,29319919527919614859722784),(1236,9445818439364976574623),(1237,250083535267882063511752671273),(1238,1720443783441145871),(1239,3449173),(1240,1121520016703086742),(1241,14094852763866106617878),(1242,3088693),(1243,1540284404713824326),(1244,210015110414398),(1245,37782732275078052023017520),(1246,1720443783441031223),(1247,3137857),(1248,3407993),(1249,2531449),(1250,2793593),(1251,544971293200875552),(1252,1035953273654157408),(1253,8817967041336427544608),(1254,869283249036443676),(1255,2629943),(1256,1445688469291827220),(1257,25993012034457986477899780),(1258,106115355779241),(1259,544965795038658580),(1260,1441187618577842208),(1261,14094852763865636397081),(1262,1387138925356941332),(1263,117108257234996),(1264,84122639433780),(1265,58337681342873121875796123),(1266,1153058408167047265),(1267,3320765255823988736044),(1268,544953148775759880),(1269,2039860),(1270,983092),(1271,12544348967910376710169),(1272,6247705145133200958469876819853316),(1273,15385147558008749203492),(1274,3416373),(1275,4612068869479248314397),(1276,119307280253014),(1277,8265114240749495607446),(1278,132506655056079),(1279,869294245496037512),(1280,3514709),(1281,1085473624411111560),(1282,7969754636150751002769),(1283,3449209),(1284,968361341395042451),(1286,127008090284239),(1287,968373436358566035),(1289,77380587521269540660576461),(1290,1531270607113969684),(1291,860291444891771038),(1292,8523368657782637404295),(1293,1878069769794920477),(1294,4612235510914549817373),(1295,7969862734086948462728),(1296,77380144799408472895103136),(1297,118207768879236),(1298,689133764974657566),(1299,703187724824897537175839735820),(1300,824242854582861956),(1301,100615582834820),(1302,1085473624411127944),(1303,9445872482559699689625),(1304,127007486173270),(1305,2398346975799809458208),(1306,37783433305389451108917273),(1307,563017031751532604),(1308,1391681012522254396),(1309,11806353092076122857501),(1310,2398346975800010735636),(1311,14020088513049064284205),(1312,169882935853116),(1313,208915598639164),(1314,208915598770236),(1315,4612235516961863745596),(1316,37782326356633689086378022),(1317,1396151622304153638),(1318,1720442135448969310),(1319,869298093920936096),(1320,707149264137011332),(1321,86321931657350),(1322,4612068860133533540381),(1323,12544348966810663755796),(1324,7969714102104837128325),(1325,1400688211777126460),(1326,1540284404713799750),(1327,9445602263833278390417),(1328,711652310518341665),(1329,33854018585810625662386222),(1330,3449175),(1331,4501397412237050896409),(1332,1441205211434975263),(1333,4501428926438655279142),(1334,31133160660864922755940356),(1335,37783433305410893599178784),(1336,1387141674270367780),(1337,16107118633),(1338,1396149973036736550),(1339,4612122915425703477313),(1340,208915598770268),(1341,1396151622304178214),(1342,1013430327178879174),(1343,2072676),(1344,83572547723273),(1345,9445818439364641030301),(1346,544995482657988640),(1347,13909259409475521249300),(1348,1540282755446382662),(1349,37783433354946639397535773),(1350,131957435981998),(1351,19647332235247982129446932),(1352,9445818439364976763040),(1353,37783433305411993916112928),(1354,77380550699847784177729740),(1355,1544788004811014176),(1356,37783433354935644885319712),(1357,2140029502323630850052),(1358,1396207698068299829),(1359,869299744127836317),(1360,1153027619291390109),(1361,16711032873),(1362,2039892),(1363,3121493),(1364,1531291499445788692),(1365,16712073257),(1366,131956697178221),(1367,10330613552982870114321),(1368,117658348167263),(1369,4612100396326712680473),(1371,14020088513049064480837),(1372,1085491219885859020),(1373,127005875298344),(1374,127004800630824),(1375,1139534413736255647),(1376,1040433780048076967),(1377,141303956250688),(1378,11363757328497979400217),(1379,15200680126069894455316),(1380,4095641104608263618604),(1381,16107995177),(1382,16107995304),(1383,972869339471618183),(1384,999919528094982301),(1385,1585320401322631193),(1386,85772108210197),(1387,11363577184513824161817),(1388,79172421296209),(1389,2039908),(1390,1878051627853185044),(1391,7121289989798958989471),(1392,2039932),(1393,12544222866021097381908),(1394,12986944728738130296861),(1395,15238051037014467027031),(1396,68727597662268),(1397,4612122918174616682528),(1398,927853684095951003),(1399,945823066384058867567972327468),(1400,1396146124611698710),(1401,37782141979264944538116125),(1402,1040449723704877215),(1403,7121298999746992791709),(1404,118761685434463),(1405,66498779238544706425299091),(1406,25993897505195122300600324),(1407,62870636653085369849487502),(1408,75264524615086170844102863),(1410,85770296369245),(1411,9445602261084499345565),(1412,716158662482231443),(1413,959367336615452819),(1414,37783101291024319842279472),(1415,58035486781451014327402643),(1416,720660062952030231),(1417,66499000599473590939918484),(1418,972861642084778017),(1419,37783433354946641343717405),(1420,77380144799408473029337248),(1421,77379554463061318959366301),(1422,77379554476576516559077533),(1423,14020088513050473963580),(1424,12282282007),(1425,972865490711134341),(1426,136905372737752),(1427,815247201072816281),(1428,1080981566434091094),(1429,1153027619626934417),(1430,12987070831177568526368),(1431,12281438231),(1432,4169464099250867585028),(1433,12544276913065118244884),(1434,855787295844065437),(1435,562997787881824287),(1436,7969961814378463568007),(1437,103366240837765),(1438,999917328065290399),(1439,66497856896837421320347796),(1440,15436029993),(1441,66196547657539709675143308),(1442,1153027618216861757),(1443,1085473625753428145),(1444,131956697530489),(1445,127005875159175),(1446,9445818439364641202336),(1447,9150404802561591402581),(1448,67102135271649454511538321),(1449,16040517807),(1450,12282355862),(1451,309519166071345247860969291820),(1452,4612077876679308206102),(1453,8892344059559182336159),(1454,139101174472878),(1455,12544348966810663952413),(1456,77380144799410672119259281),(1457,544971292261220383),(1458,9187491944945446731923),(1459,1720443782971244575),(1460,123622995615113317506555912),(1461,4612122919274463871008),(1462,869283249036984348),(1463,1396149973036507155),(1464,106115154305174),(1465,118210453495967),(1466,1585320401255530525),(1467,1585320401255964704),(1468,10330559504839942021139),(1469,29319919527918514005606420),(1471,1026918033095172228),(1472,1720435537305067551),(1473,1720545485649223727),(1474,10330469431197724491796),(1475,210013029621791),(1476,1396146124611641369),(1477,1711436585461653564),(1478,114857251049340192068108348),(1480,1711436585461653596),(1481,118208171532420),(1482,210014908588079),(1483,210013029539887),(1484,544953148775776276),(1485,67103463518288104782012566),(1486,210013029621815),(1487,945814603091556729632995000364),(1488,14094897806459651350560),(1489,1441220604597854240),(1490,999917878961758340),(1491,1585320401322639391),(1492,1441187618108071968),(1493,968380035039019167),(1494,37782510954693660795731988),(1495,37783433305411993916276796),(1496,72845418376549429549342860),(1497,33853944789827131569438764),(1499,132506654793903),(1500,15302303785),(1501,96768366002309),(1502,4501428928088392564768),(1503,4612231015561058508885),(1504,1400688210098970655),(1505,37783433305411993446514748),(1506,4612122918172804513823),(1507,222657614962764),(1508,217709812637772),(1509,12987070831176427241489),(1510,132504104681649),(1511,9297978721614351212598),(1512,869294244891959444),(1513,77379074744117759553290256),(1514,72845455265533976401526924),(1515,2398346975800010866710),(1516,2324564503104732889116),(1517,8412526042313250906278),(1518,4501501003276764282912),(1519,72845455265533977341075596),(1520,1080981565091790889),(1521,33853944789819434383802372),(1522,9445746396065931976861),(1523,51509674068472335329081600336944316420),(1524,7674638256168252850309),(1526,12544240884268098854917),(1527,14020088513050138124341),(1528,123709890928846),(1529,14315177864286972772396),(1530,37783433354953239218593817),(1531,136905372664001),(1532,12986944728738130567197),(1533,6973432263148120498208),(1534,1139543209829392544),(1535,7969961814378463568020),(1536,8486515702584237539465),(1537,123709487833241),(1538,9445818459157528420528),(1539,29319919527919614859411478),(1540,972878135094837383),(1541,999917878961954969),(1542,16644964520),(1543,7969808679346279424133),(1544,57430433512784046031290513),(1545,7969961814377993674887),(1546,4612109404625277739030),(1547,1035946675980648595),(1548,972864940955279495),(1549,972865490711117959),(1550,309514329740872988338164072470),(1551,136905171460193),(1552,14906410399176231059488),(1553,5903665252851260727429),(1554,824246153117843588),(1555,100615985488004),(1556,127008022913159),(1557,1720437186371412047),(1558,4612122917624860639254),(1559,68727597809726),(1560,1531276106215890964),(1561,12617964804669589348377),(1562,544986138151632964),(1563,77378373745324965554774164),(1564,77380144655271840785359005),(1565,2547833),(1566,72846082666534104833990813),(1567,544969643463712790),(1568,1387141674270367764),(1569,1396151622304178198),(1570,7969754636151019479173),(1571,12986944727638283100185),(1572,3210003713942242959385),(1573,12544222866020157857817),(1574,3579060210200840953878),(1575,29319845718422569682706454),(1576,3375225),(1577,11806353092075787296797),(1578,11363577191111095369757),(1579,11363433067675876753413),(1580,544983389372465174),(1581,1153054008711307421),(1582,15436030053),(1583,7969862721992052097172),(1584,14647165178680061501444),(1585,4612231000717047078932),(1586,118761685901462),(1587,6235715653377287422097),(1588,19647332235249081641074710),(1589,136904298733721),(1590,15385134050509878386741),(1591,1032479775090476386691347759180),(1592,4612122915424159850521),(1593,1040453574142976135),(1594,36876037950897827520856105),(1595,14093875475599671697463),(1596,7121289985950399856799),(1597,11363757329598631878676),(1599,1585381974309847132),(1600,72846082639509208333557920),(1602,68727597678654),(1603,869295345141883030),(1604,544953148775776264),(1605,1441187618913247257),(1606,563016480183558199),(1607,968373436022988947),(1608,1585320400517324825),(1609,1441187618913443888),(1610,77379554490087314971697305),(1611,11437373174605322559513),(1612,72845344589573134576918664),(1613,1153054011731607661),(1615,11806353092076257116189),(1616,1035949974583173326),(1617,8117436686676624883865),(1618,127005875314838),(1619,8302025743848535490655),(1620,981896879624298639),(1621,855787295844065427),(1622,11806479192865823432736),(1623,15237433991081509568534),(1624,707149264137109638),(1625,4612122903329062166566),(1626,4612122914324849532953),(1627,3320765255824324354092),(1628,4612172460519766794272),(1629,4612181467719021535264),(1630,711647912471830561),(1632,1540282755714834454),(1633,96725429056282854917668884),(1634,517280375533267470266346813816649917022214),(1635,614085967227608350223638904980),(1636,15385147558008279416877),(1637,2072660),(1638,8264852992934283845665),(1639,62870046294220767264604295),(1640,4612077878328575647766),(1641,72846082459332233862955144),(1642,1135023664799326258),(1644,824253300950163606),(1645,1139547059529613432),(1647,77379554481079565961142425),(1648,1400686561704026167),(1649,9445746381771072995481),(1650,14093875484396838723671),(1651,1720443784515035223),(1652,702645111263600673),(1653,7121289985950399848601),(1654,10330415388002196004872),(1656,6752269527285920596103),(1657,103366625956788304536084501),(1658,1441187618913255455),(1659,12986944727638753157145),(1660,115465919294318281243648078),(1661,136904298913985),(1662,7969754636150751002757),(1663,9445818463006959968432),(1664,65287897906426778783719557),(1665,11363649242107861958661),(1666,5192910944804581875748044407046296),(1667,1396149423549374502),(1668,299612320325443395514253123604),(1669,1540282755445891091),(1670,954862087519248519),(1673,15385147574503101579341),(1675,7969961813278951940243),(1676,8301994206003069091976),(1677,563003283762044957),(1678,1085491219885859022),(1679,16107995257),(1680,1720563079982800927),(1681,716156463525970052),(1682,711654512695975969),(1683,846781817947993538733074399308),(1684,56494056017969720086927536568496480277),(1685,77380144799411770892746909),(1686,1585320401255948368),(1687,14757823148216879308818),(1688,14020088513049064382509),(1689,3763487110841554223108),(1690,3505273228957730586668),(1691,13909408037609878831157),(1692,123709689569425),(1693,14020088499304699273269),(1694,869295344739205256),(1695,6247229764068414440926157362839558),(1696,6287856498715276697081468565250101),(1697,127008022798471),(1698,29319956398883712532529156),(1699,114859759342613973703311405),(1700,11437373172956055117849),(1701,1540278906819698713),(1702,15973802023),(1703,5192853998051469872759626200776862),(1704,103374594981762691779411975),(1705,118209782268057),(1706,972865490711109768),(1707,693292366493805267709329571857),(1708,32945590051500394952376348),(1709,7748189990480797316849609201778719),(1710,10330559516384411435016),(1711,77379554490089513927573649),(1712,8301994206003068993669),(1713,7969952794534355206277),(1714,15237433991081509568537),(1715,12618009843414642122777),(1716,9445818464105330647185),(1717,15385134050510213890067),(1718,1540282755446136851),(1719,98966516178965),(1720,7969961814378463568008),(1721,28715308994614063085436932),(1722,633893310050717861572383072413),(1723,1697908740726382630),(1724,9187491977934352736390),(1725,1441187618107940889),(1726,8302007711304795758728),(1727,855784545655709849),(1728,33551012250551835888664620),(1730,1441249191900143648),(1731,7969952812676565639318),(1732,767611684168060962188527058950),(1733,4612109404625479065625),(1734,210015110283311),(1736,6973432260398871388180),(1738,51509674068472335439780080278497861653),(1739,17531453733450004876681220),(1740,1387177408666705956),(1741,1720442134777831503),(1742,1026920778182746166),(1743,33853944789819433645621292),(1745,1842020078028251140),(1746,1711436585125765173),(1747,15302197369),(1748,1720443784716410974),(1751,96718677692073663508422681),(1752,30829748429675369062522886),(1753,222105711403052),(1754,1026913084621398046),(1755,15385147574503235821645),(1756,8301899612812734611484),(1757,33551012273072582468943916),(1758,102770058298488782395449373),(1760,10330568516986596392967),(1761,210015110160455),(1762,14094852772111974023247),(1763,563016480049553468),(1765,14020088513049668362285),(1766,123709890871453),(1767,76472675441731484377055377),(1769,106115691372716),(1770,106115154411670),(1771,224308627095628),(1772,9445602263833748168857),(1775,1783494178157273166),(1776,139103052759068),(1777,8892344059559316725920),(1779,8486475169634077294726),(1780,2072663),(1781,123626574292487310632460309),(1782,15238051027663786270742),(1783,1085493417432424617),(1787,1040432129304051844),(1788,9445602263833748250784),(1789,1387176309222187044),(1791,8855247886883912065045),(1792,8412399899736201928725),(1793,53199193144132843315757192),(1794,10330320810210796642311),(1795,1013398437381013534),(1798,129660873245405478073344021),(1799,127006345191593),(1800,9445746381770938720415),(1801,77379554359466430687420575),(1804,1842018978516606982),(1805,1720442135448633391),(1806,761192459464155270),(1807,66498779238544706290983045),(1808,824254950418931862),(1810,1013432526336262303),(1811,11363685274753373192237),(1812,1000371018179327175831755169845),(1814,76473450434700800018735264),(1815,544988887534764064),(1816,14094753691269427855407),(1819,995362044612689952),(1820,9445746381770603176093),(1821,8302007711304795758740),(1822,716158662817661060),(1823,9150287705672744869909),(1824,9187491944945446731924),(1826,9150233644883486449689),(1827,25388475337674377253666820),(1828,79169199546393),(1829,139104932995288),(1830,1720442132025958439),(1831,6937351691901245574964989965533191),(1832,136905372737689),(1833,1085494516272955561),(1835,309519164374105167747145441300),(1836,100616857968790),(1837,71780786478927096936621061469066403846),(1838,126033652911562739270451205),(1839,109413689081988),(1840,37782363340203724858834988),(1841,37782510945686460199043127),(1845,29319845718424220560728084),(1846,68915413338628502156787877),(1847,8892407130297883828398),(1848,188022595969046),(1849,1396146124611772457),(1850,37479061866046405432614940),(1851,1040432130579177619),(1852,1950094376470749206),(1853,9445602263833009979551),(1854,62870046294216368882516103),(1856,117108257235078),(1857,10330613552982870097937),(1858,105015575683230),(1859,1950091627557322772),(1860,12544240880419606929428),(1861,10330825252952755871766),(1862,2072696),(1864,1540284404713701427),(1866,16979533865),(1867,16979918969),(1868,1139543209829441713),(1869,1026943871618064480),(1871,106113677860960),(1872,2072628),(1873,139101174472756),(1874,1720435537103675423),(1875,1876020),(1876,8522940750940877627447),(1877,16980426873),(1878,1035953271506673728),(1879,29318849481636657039179805),(1880,702640713217089569),(1881,1013431976379195590),(1884,37783101282034715055530016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693017,get4 s2693017 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693017 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4bc20280ed1d4d 0x1042ef800501ea 0x381c36885d281eb 0x1674753848511ae) (w 0x349c2a08e190b02 0x37146db8c6f08d2 0x136c23288770d3e 0x177c2f8818f0cae)) (q (w 0x59c29380f50082 0x25c44a584f709ce 0x20344d089ef1016 0x223a099c6970d32) (w 0x16740288877016a 0x14dc2a0855b0b02 0x37146db8c6f1a4e 0x25c4232885b0d3e))) (q (q (w 0x1a64406880b1296 0x195c26d80f50266 0x177c00a85f1031e 0x375c02940158082) (w 0x1a400a88f68083 0x22d44ad88d6802b 0x59c68286d10d26 0x150419b84e709ee)) (q (w 0x167444782370b02 0x156c43b88f1035a 0x371434f8db718de 0x1194405894b12e2) (w 0x20340c7865718ba 0x23dc34b84db0d32 0x64a028c01500d2 0x52446b8e2100aa)))) (q (q (q (w 0x8dc2c080e30902 0x23c40d6859d111e 0x36dc637855b10ee 0x252c4b88dc50d3e) (w 0x195c62e84651016 0x136c34c880d031e 0x216c00a806911ee 0x35041b3405180a2)) (q (w 0x1bd43b683551bd6 0x252c4b88dc5102e 0x3a9c26d86991016 0x31bc2348051118a) (w 0x252c4b88dc508ca 0x1a64406880b1b6e 0xcdc62e88f70d3e 0x136c0c78657002a))) (q (q (w 0xb5c538401580d2 0x205c37a83b9148a 0x28da028c80d12a6 0xe8457440538a9e) (w 0x2d603488fc80ab 0x26fc64540f59212 0x52466341338f86 0x236400a88da8327)) (q (w 0x179c31c41a391ca 0x27140db8ad509e6 0x8b60848cfc8353 0x25f2122c221107d) (w 0xe2c1bb429b8776 0x4241b742ab871a 0xc4e30488ee85ff 0x4c4619849709f5))))) (q (q (q (q (w 0xdce1f888d686bb 0x2f521c6c7df111d 0x1a3447f440589aa 0x265c67a441380d2) (w 0x124c29a441d87ee 0x14434c4465892a 0xebc10987e480a3 0x12561188b9a890b)) (q (w 0x281224bc5a50cd5 0x18f437d44a984a6 0x159c29f44c58c06 0x17f44d94537833a) (w 0x140614985008a7f 0x10f22b3ca51198d 0x1b344d445e3869a 0x32dc387813c8cd7))) (q (q (w 0x19fc26e84df08d2 0x1b8e1498d3c8cfb 0xc941d9862907b5 0x1c162c58d8c87b7) (w 0x362a383c12f10a9 0x112c27a470f8b16 0xcf61a4833c8897 0xf7a1a4c2371635)) (q (w 0x1c861fb82170b26 0x1cb62a784db09d9 0x311a3a1ca851489 0xd1417747478aaa) (w 0x1d8e0818d008e97 0x1ab23c7c1ab14d9 0x11e62a985bd08f2 0x25140958d0b0f1d)))) (q (q (q (w 0x13fa3c7c58d0422 0x370c53147938256 0x1ea62c58c8c8f33 0x120c17784291809) (w 0x9b46f78309068a 0x1e62184c34d0c62 0x326c53c434589c2 0x2d1c21e44298c7a)) (q (w 0x36ea241c6cd0872 0x2e1c23b85c305a2 0x33d44ca8b971056 0x20543c489710fba) (w 0x85c4e388171016 0x3c463d479987ee 0xa86150843c8fcb 0x2ada3ddc7bb1169))) (q (q (w 0x158c55c447b88f6 0x256e34688f68ac7 0x2412364c50f0d91 0x1b14509497b8aa2) (w 0x2d634680b492fb 0x26563f2855b1481 0x380a4cbc9c31291 0x248a0e9c3c703a6)) (q (w 0x2c4a05ac0b50f52 0x30441e349238ad2 0x39820e3c233038e 0x24e435e8b95093a) (w 0x20743c48971083e 0x386c5d949c3904e 0x24e435e849d13ce 0x279c1918bb293df)))))) (q (q (q (q (q (w 0x166c3bb893c8647 0x24844d889090646 0x299420f80210d32 0x20bc3c4881b140e) (w 0x2fbc4f78833105a 0x32d448989471386 0x2eca191cab30aae 0x107c5f7849d0cba)) (q (w 0x1e0c41389390d7a 0x1d6c4fa86f512e2 0x1ddc191836c8eef 0x302191cab30aae) (w 0xdbc45a477798fe 0xa4c0c5838086df 0x112e2b6844a8317 0x349a298c14f0a61))) (q (q (w 0x35ba4e1c58b1b8a 0x10f4241833b078e 0x120e366823b1352 0xf644c086891add) (w 0x1a240fd88b4940b 0x28142778a01104a 0x23cc26d83d910ee 0x27e403488f70a9e)) (q (w 0xf664c086971306 0x13ba502cc391541 0x12e44d783070906 0xe843588bc31046) (w 0x2cdc447823b1352 0x1b3426d858b0d3e 0x1a447b854f11e6 0x260434b898313f2)))) (q (q (q (w 0xc1c1ec88c4860f 0x3562183c8f317ee 0x305435686b10e0a 0x262470688251062) (w 0x17f46b343d98b16 0x20962a784ee8907 0x39aa503c69f148d 0x2092505c0ed0a9e)) (q (w 0x364421f4a118cfe 0x153c07686cd069a 0x1a1c474868311ee 0x28fc2c78cb69427) (w 0x1af429a84dd0886 0x18f441284f30d3e 0x307c4b88a01104e 0x23c43ad87610dea))) (q (q (w 0x153c076860d0ebe 0x1f4c43b4a3f84c2 0x228c51f88c51506 0x23a447b88ef1426) (w 0x1b3434386830d0a 0xc1c42d88f313d6 0x262607689889427 0x27dc4478a0510ed)) (q (w 0x1a426d87d511ee 0x146c28a88e911d6 0x23b459283550d9a 0x146e4f588f31426) (w 0x1f5645182611589 0xadc33a8e6f0cdd 0x187c37a87d5069a 0x136c5af8b170f7a))))) (q (q (q (q (w 0x1a7c5fb851511d6 0x23bc43b83e311d2 0x2a0c548868711ee 0x146c462800d0d0a) (w 0x1b34509885b11da 0xc1c4f5836111e6 0x1674095898887c7 0x90c1be888f11d6)) (q (w 0x223a28dc68711d2 0x23b42518b73178a 0x1a1c474855b0a36 0x80c1dd8c41118a) (w 0x146e57080e50d9a 0x295c33b85e70d69 0x1a1c474855b09e6 0x209c34188f70776))) (q (q (w 0x146c3b086f51402 0x2dea28dcadb01ca 0xf1c21b83e50b26 0x1a144a788c50366) (w 0xd8447480ed0a9e 0x23dc47686cd069a 0x8d444786870d06 0x80c28d8877049e)) (q (w 0x1a1c3e988e88367 0x268450887288a37 0x1a1438988ef13ea 0x92c476883f1d06) (w 0x3b428d8877049e 0x6cc451868711d2 0x2e220d9c30707c6 0x6cc57043e39782)))) (q (q (q (w 0x146e2c58bac8367 0xea418080451535 0x38407983df0772 0x1a7c5758cbb180e) (w 0x136c2c5851b0f0a 0x6cc42d46b58a9e 0x23cc0d9c9eb060e 0x14de2d285368f0b)) (q (w 0x191c1438b830605 0x2e22143c3fd05f6 0x1da449d42fb9876 0xbe473a43039712) (w 0xbe61bc83770556 0x17b43dec47d17c5 0x254c66489f30d66 0x19dc40680f3186a))) (q (q (w 0x153c02986990dee 0x17b45f147d586aa 0x275c31c84f30042 0x262634c880d1342) (w 0x1f941dd855b1471 0x11d40968d728fcb 0x5cc26f84dd0032 0x312c572816d0b8a)) (q (w 0x8742a880e715c6 0x20344d088170e32 0x39e34c88150fba 0x22ea066c2ed0199) (w 0x22ee14d83bb0aaa 0x124401e878f1a65 0x30b44a285c308ee 0x1f74405894b0b1a))))))) (q (q (q (q (q (q (w 0x1c640d58171102a 0x2d2201ec211102e 0x26d445d40cd819a 0x11ec5f141ab8d32) (w 0x2a1c279872904be 0x19fc33b8cc90d5a 0x205c37a88250a9e 0x1ca640689531342)) (q (w 0x12ce0fe84b303f1 0x1842df80c71a89 0x89c5578bcb1d06 0x1b6c23f8bf280c3) (w 0x290c1db8a4504c2 0x3941dd8ac51b82 0x2b141ac825f116a 0xd646b543b78536))) (q (q (w 0x22ee4c38b668f1f 0x21e24a2c2611d0d 0x23fa4c3c87b002a 0xcda502c90b002a) (w 0x1b44071834d180a 0x1b446a74a11899e 0x15b4267846d08d6 0x228c5408c8888db)) (q (w 0xa4c0254a1390b6 0x284c1a68ca50dc6 0x95412b885b0256 0x223c508846d0406) (w 0x1b446b4404b91d6 0x33b44b0887688db 0x18f4236883f1502 0x202c38c89710a6a)))) (q (q (q (w 0x160442d8699102e 0x2d342ea851d116a 0x120412188a31442 0x3447b86d10096) (w 0x12e479856d099e 0x22d2236c3bb1891 0x23dc236856d8d2a 0x21dc447885b001a)) (q (w 0x23ac12a824f0486 0x16841718dd288db 0xd346fc8293087a 0x102c624888e8b43) (w 0x2a4443b83a10702 0x1b445a688b512c2 0x223a508c8eb10b6 0x22ee1f2840b1176))) (q (q (w 0x9dc509cdc303dd 0x276c6c6896709fe 0x1bd4095859d170e 0x202c4b8894b102e) (w 0x2f340888b3e84ef 0xf1c585843b001e 0x21da51cc6d10ae2 0x223c51c83b7876e)) (q (w 0x168445185f104ee 0x22ec508829d0532 0x1b445a688b510b6 0x11b400688f711d6) (w 0x205c37a871911e6 0x21da13bc80d12a6 0x20fc5408ced15a2 0x169445185d509aa))))) (q (q (q (q (w 0x1b445a688b50902 0x17cc27f429990b6 0xa76095859d13b6 0xa6423884c91ae9) (w 0x228c1db86d10ae2 0x23c414e888f0902 0x1bd44a9894b12e2 0x203440582770e32)) (q (w 0x23dc42d8699102e 0x2d3445a88eb001a 0x23cc368804b08da 0x26418f80b88097) (w 0x3c03788a30f92 0x60402e80d701fa 0x47c09a8b23030a 0x20fc25c82070136))) (q (q (w 0x1bd43808b610bb2 0x20cc2a0855d0e56 0x223c2ce893912ee 0xf946e9840b059a) (w 0x2d3445a800d11ee 0x21dc2db84e71332 0x1b4454883a112c2 0x37540ea86008133)) (q (w 0x17642e986690542 0x178c2db84e71332 0x26e368843d068e 0x12c4255860101c5) (w 0x26c5f884c90bae 0x12c4cc80990bc6 0x1b442db88eb08da 0x11c2025c4e711e6)))) (q (q (q (w 0x143c58c8a210d92 0x286414980788133 0x1a446d3834d066e 0x143c04c825504ae) (w 0x12e47986d10096 0x2eca03cc55b0351 0x13bc279847b09ba 0xb644d0895304c2)) (q (w 0x18e451b880d150e 0x17542a0869f0d32 0x23dc24784c90b4e 0x23a400a88eb001a) (w 0x1b445a688b50096 0x12bc447409b91e6 0x5cc08f820d0a1a 0x135441f8a810176))) (q (q (w 0x1b446958471187a 0x2e6451824f10b6 0x2ee42d8d57107d 0x18f405d83511021) (w 0x16a429a8471111e 0x1b4405c85810b46 0x25c440b87191146 0x11c205cc6991016)) (q (w 0x2ec69584d5187a 0x102c49c888f0b02 0x1c644b880b907ca 0x26c34c88171016) (w 0x2d3445188b501da 0x23cc368824f1c72 0x54475800d11ee 0x26e02588e910b6)))))) (q (q (q (q (q (w 0x23dc349807911dd 0x1f4c45a4079801a 0x26c43b80790173 0x12c474800d11ee) (w 0xd1c1758cfe80f3 0x2a443788dd508e2 0x9540a885171632 0x23a400a88eb00f2)) (q (w 0x12e47986d10096 0xf5c1e780b911ed 0x1a7c34788f680f3 0x164c5bd83df1ade) (w 0x10dc447820307ca 0x21dc2a88dd9087e 0x1e643b834700f2 0x313a04dc0b910ed))) (q (q (w 0x524475888f09b6 0x2e62a8811f02a2 0x1f4c05dcea71b4d 0x1b8c2168e1c826b) (w 0x23dc09a81a99cee 0x21dc6ea80790d8e 0x4d6184833680f3 0x1e46ea84e70706)) (q (w 0x21dc05c807901c6 0x3114515856680f3 0x139c29180e3085a 0x4d421a40b9848e) (w 0xd3464383c71baa 0x2e40a880e3048e 0x1e41238a8309ce 0xd1c21a40b991da)))) (q (q (q (w 0x4d620581491cb2 0x16f4200846503dd 0x223c2c989390a6a 0xee44b887dd026a) (w 0x28dc40588150752 0x369c75380550d32 0x2ff447b869f0a9e 0x17c44768079048e)) (q (w 0x1e14479804b0172 0x91c54180b90352 0x23b4479878500f2 0x22ec47540798096) (w 0x6a65158df68173 0x7340eb81350369 0x6d6163808f07aa 0x13fc23c834509f5))) (q (q (w 0x23ac558870519ce 0x375408f81510292 0x1f740fd8877036a 0x20544a9894b12e2) (w 0x17c434c880d1016 0x23dc34f804b11da 0x1e4474810b17fa 0x23a40d4856d11e6)) (q (w 0x144c05c410b80f2 0x50c07e81810706 0x23dc03c88e90216 0x23da05cc8f317fa) (w 0x8ec447868d0f5a 0x1a5445a824710ee 0x23a402588ed0172 0x15b447440b980f2))))) (q (q (q (q (w 0x6a634883368217 0x1e603c88e90172 0x223c2c983e51909 0x38dc35c40b98816) (w 0x23dc363863507ae 0x223c10885930172 0x3a5a05ccdd30816 0x216c05c8eab1c1e)) (q (w 0x3b466541b591da 0x8365db80e283ab 0x28614b80a10c9d 0x291412bc2d706d9) (w 0x3a0c45142778772 0xa4e1a8834d107e 0x23ba14cce0f18b9 0x23a414c829d8d22))) (q (q (w 0x23dc47680b90a9e 0x216c479804b036a 0x1a446d3429980f2 0x23dc2a788e90532) (w 0x12c47688f3036a 0x22c745429980f2 0xbc438282cb15fa 0xee438c89710e9a)) (q (w 0x28dc40b880b0752 0x7440cd86990d3e 0x1b9c447823503ae 0xc6432680e28543) (w 0xa841e38297014e 0x223c45180b906e2 0xf1c59f40a7806e 0xa5e11a833b179a)))) (q (q (q (w 0x16bc055815d0401 0xb2c27a84710a52 0x23c01780910336 0xbe0eb81d11246) (w 0xbc047c20d078d 0x23a458580a7001e 0x216c05c80ed01b6 0x8d40da88f711da)) (q (w 0x11c2053c88f052e 0x22c04682cb0142 0x3a0c017883f001e 0x205c394871911d2) (w 0x66c0ce81990d32 0x29c04781d703a2 0x2e44478235052e 0x1e1447981b511ee))) (q (q (w 0x1e442d804b11da 0x2b4a017c8a30532 0x28634c88150fba 0x216c02588ed005e) (w 0x216a017c29900f2 0x16bc23840a78142 0x22c0468b510a52 0x3a0c220883f09ea)) (q (w 0x1ca438c802311d2 0x3c34c8159102e 0x744041819d0332 0x223c11a808f03ae) (w 0x3a4032825f014e 0x6d447b802f0022 0x12c476878511e6 0x228c14c807910b6)))))))) (q (q (q (q (q (q (q (w 0x7142c087768047 0x27c0ac81f90402 0x2c2c088883f001e 0x1f7447482931d06) (w 0x205c40a87290e32 0x29c44782350d32 0x6d447b80b901ae 0x216c02588ed11e6)) (q (w 0xbe451829900f2 0x72403e81590965 0x2945d880c317d2 0x15e4238807d899a) (w 0x3a0c474883f1246 0x216c47987290526 0x205c38c82351146 0x1e8c2f08bb28107))) (q (q (w 0x2f2c2df80c90b0a 0x216c41f822700c2 0xd4403e40618d3e 0x15e4238848f00c2) (w 0x3a41b188e91246 0xee453c808301da 0x1c644a987dd0742 0x205c4068815146e)) (q (w 0x23dc05c86990d3e 0x12c47688f3036a 0x228c14c807910b6 0x223c11a802f0046) (w 0x216c02588ed0142 0x2bda011c29900f2 0x2b4c51b888f0742 0x1a6440a87dd0d3e)))) (q (q (q (w 0x6ac43b8023069a 0x23dc42d80b90532 0x23b44798079036a 0x22b44b640238096) (w 0x223c4d08b7311d6 0x1a64050880d102a 0x23b434a88e90a9e 0x6d447b8023116a)) (q (w 0x12c479807910b6 0xbe13a82fe8047 0x1862a7855510f1 0x100a03cc4131215) (w 0xd9203ec6f30ef2 0x20bc37a8a651d22 0x251a041cce71066 0x36c69f408f8746))) (q (q (w 0x19e45f740a586ce 0x2ae34f869a814f 0x13fa05cc99b17dd 0x62c46240c9952e) (w 0x66e34f8a988317 0x22820cec4d10bb1 0x185445141b58c2a 0x1d3a0e4c18b038b)) (q (w 0x2b2c45541d18766 0x62e0c586850392 0x23ca053c0a706cd 0x2f1447b418b8316) (w 0x22d20e4c3a107a6 0x11459841f99772 0x162c4db8ce7127a 0x3b44e8844c8403))))) (q (q (q (q (w 0x11ac2648a94841b 0x1b2c34286011af2 0x7b213ac18b164a 0x11c469585750122) (w 0x217a048c537046e 0x252c4b8816f1366 0x2a04413881d0e32 0x187c33280bf17de)) (q (w 0x15d4246858103ee 0xcc01384cf1a56 0x235c23880d70056 0x258429b82370122) (w 0x18f432588e90136 0x2c9428a816304ea 0x2c08f86871ca2 0x22d434f86a90012))) (q (q (w 0x23140c586cb0d12 0xadc451402795c2 0x62c0138b250a2a 0x39441be8164804f) (w 0x24005818b004e 0x136c5ac888e8017 0x9c0d988d6804f 0x309c013c8e90cae)) (q (w 0x23dc28a88eb023e 0x2c4628683164a 0x2e476818b0d0e 0x152441989450645) (w 0xb341d78ab30d7a 0xf945b88e5911ae 0xae076869f0706 0x23dc0158991004d)))) (q (q (q (w 0x1a0c5a582750c7a 0x2c9428a88e911d6 0x1a2445a86870016 0x2614342818b11da) (w 0x23b40c58b250d2e 0x2e0058ca51146 0x2312013c20f0551 0x140434e400b8016)) (q (w 0x20b2015c18b118a 0xce67383af13e6 0xca048c9e50015 0x23bc46b89f904c2) (w 0x23a40d9854f1146 0x1a1434b869d0122 0xac34488b50cae 0x62c0058c1f0c7a))) (q (q (w 0xae341868711ee 0x216a019c6570365 0x23a401988d7196a 0x22d4005869d0a32) (w 0xac0c586870d12 0x23da015c68311ee 0x116c30240818102 0x2b0c01540918c96)) (q (w 0x34439e409b8316 0x23ac462800b02a2 0x34665a81f8817f 0x102465a8af510a1) (w 0x23140058689116a 0x34445141638136 0x2fc475816310b6 0x2a9404d800b0d0a)))))) (q (q (q (q (q (w 0x34636188f6817f 0x2fc015c18b0056 0x12444168aee817f 0x2f0c45182cd1346) (w 0x329472c854f14ee 0x216c343814911d2 0x162c46286570be2 0xebc34f818b017e)) (q (w 0x1024447868511de 0x2fe005802b0136 0x2c05f8cb51549 0x2e4f5802b0136) (w 0xae6d789bf1271 0xd72022c0450f21 0x25344a587171c9e 0x1d6c3b085570a92))) (q (q (w 0x4c407689491566 0x1a447b83af09b6 0x1a44b688f68137 0x58e2c18cc0817f) (w 0x59614783330569 0x44e45a811317a1 0x35b4276801f0401 0x208c4a58971135e)) (q (w 0xbcc132418b903a 0x37c4e941ed883e 0x10c7578a8f003a 0x13120fbca3318d2) (w 0x292440e827d12e2 0x62a100c69f1486 0x162c3da84db0a9e 0x122c4c98ce68317)))) (q (q (q (w 0x62c356865f0cb2 0x2a942a7800b0d3e 0x1e1434188f711d6 0x216c63588ec84eb) (w 0x27da13ac2750527 0x243214bc00b06aa 0x2d9214cc85f1ca2 0x31140a3800f0282)) (q (w 0x220c59b82491136 0x51e00585211ca2 0x1e0c4168e3104c9 0x136c1aa8c6d0f4a) (w 0x9961f8869f075e 0x17942f080b914e1 0x2e61d7869f04ca 0x31b42cd882d1379))) (q (q (w 0x1e7c100878b1bbe 0x99605c861b0fd6 0x51c42c83af0d3e 0xa8c2f88697052e) (w 0x2c34488b506aa 0x9d414c8aa509b6 0xd541d78264828f 0x2c15185f10d2e)) (q (w 0x23744f5869f09b6 0x9d45528147120e 0x1aa436c898e828f 0x9960a3865704ea) (w 0xebc00583550401 0xa8c2f880b8852f 0x2e645a800b154a 0xcb406b84a91085))))) (q (q (q (q (w 0x14841f883871cae 0x2e41d7800b10be 0x2e645a814704ca 0x25fa14cc68510fd) (w 0x311460d811f16b2 0x35c1248e410d0a 0x1a1443142a189b6 0x3c414c82a10553)) (q (w 0xaa2078caa5116a 0x2422078c0f10a42 0xfc472b42998d0a 0xebc00580f10543) (w 0x99405c8299116a 0x9d446b8689028e 0xebc10040b995c2 0x1a2445a835511b6))) (q (q (w 0x1a0c47b854f0016 0x1db454e88d681e3 0x339c22988330c0e 0x1a0c47b80f1055e) (w 0x1a2460f88b50c7a 0x9d4552800b0be2 0x10c29240b98172 0x310c53d836901e3)) (q (w 0xd541f8876d0dea 0x3134694896c828f 0x398c41683af1342 0x9962a784db18ee) (w 0x310a13ac3b51cc5 0x160408f86c10ed2 0xa661f885050a16 0x209c3b680f11885)))) (q (q (q (w 0xfc4659803f1486 0x3c41ba42a9875e 0x1432078c35506ee 0x17fc5ed42b7823e) (w 0x298a16bca8d0616 0x38c437d865d093a 0x1e044198bef083e 0x1d9c4a6876d12a6)) (q (w 0x180c13e8a7b14d6 0x1a7c2ab854905ae 0xc4447b83af052e 0x1a1445a83550be2) (w 0xa5e00583f10d06 0x3114175ca230a11 0x29ac43e82030b02 0xebc377869f1466))) (q (q (w 0x307c30188f704fa 0xfc428c868306aa 0x6842d942ff8016 0xda40ec877f01ae) (w 0x20cc37a814706ca 0x51428485810d82 0xad45dd825b001e 0x18f433382990bfe)) (q (w 0xfc414b86cb05fe 0x1a743418d43141a 0x22d41aa885b0a32 0x13dc552800b0d12) (w 0x2fdc46b41a18172 0x68405c885b0a32 0xa6616b8310852f 0x1a143448c1f052e))))))) (q (q (q (q (q (q (w 0x2e442d8519141a 0x6860d088d6852f 0x68416bccfb11d9 0x238a05cc0b9052e) (w 0xdcc00541a19ca2 0xd5415242978526 0xc744d5862a854b 0x1d6453187f1057a)) (q (w 0x1af4296847f093a 0x20cc52186af137a 0xd5434f82a5104e 0x14cc38142bd875e) (w 0xbfe24e81ef14c6 0x2c184c5f10579 0xc4614b868311ee 0x23b41888e51115d))) (q (q (w 0xc464f580b910b6 0x80c3b6862d0301 0x188458f8a99104e 0xebc72b80d70d3e) (w 0x19041408cc48633 0x27d44de86fb14f6 0x209c41980c7129a 0xa945eb87810f06)) (q (w 0x22ac18ec32b084e 0xd541d78e570632 0x14843428689116a 0x23dc34f800b0622) (w 0x216c14b88ed0d06 0x1a7c18e42978172 0xc461d78e5706aa 0xa4c05c82970369)))) (q (q (q (w 0x216c47682970342 0x1a1446f41a18526 0x68614982970342 0x2b320dac3b904fd) (w 0x9fe5fb86850172 0x164c1ff820b07bd 0x153c0c58b908527 0x27e434288ef052f)) (q (w 0x2c34b89810f0a 0x9fc57088d70342 0x3cc0da427f91ae 0x9fc42d41b581c2) (w 0xc6611c8cce84ff 0x229a18ec3f10579 0x2c32b80b90612 0xfc4005430984fe))) (q (q (w 0x27aa191c27f063f 0x229c5f083230612 0x712184cadb0172 0x23a2196cadb0172) (w 0x1e240f6433b8a9e 0x31dc65982bd1066 0x68400585f1075e 0xcb41848adb04fe)) (q (w 0x225a0f6c9eb0646 0x226c44486150d0a 0x188445543098172 0x281c3428311065b) (w 0x2e4175858107e2 0x146413f83af0016 0x1a1427e42eb83da 0x80c05c876310de))))) (q (q (q (q (w 0x14640d0827f0446 0x1a14423434583da 0xbac1a2883b0c2a 0x8ac0f680b90296) (w 0x22d442d827f0342 0xaf445a42eb8d12 0xbac45783f10d12 0x2e400585f10612)) (q (w 0xc7445a42eb84fe 0x22bc13f800b0be2 0xcb454c43098172 0xfc434f86850622) (w 0x1a2445a8309075e 0xbac13f800b0172 0x68420488b485d7 0xbae344827f05d6))) (q (q (w 0x3c0fa80f91411 0x23428483190182 0x52c238876309a6 0x21bc04885190b5a) (w 0x9f442988891076 0x7b42f88cb3057a 0x85c1018c9f0cae 0x107c18d84210456)) (q (w 0x1a2445a83af0342 0x2e413f82eb0646 0xbf417f41f58016 0x24e435e826308e6) (w 0x16b44b889f508e2 0x22243c087830122 0xaf40fa827d10a6 0xebc34f803f1966)))) (q (q (q (w 0x17c434488b506aa 0x9fc0d0800b0172 0xbac191865703da 0xaf434288aa8343) (w 0x2e42f88689116a 0xc8c32b827f0016 0x1a0c47b81a105d6 0x676126819c8173)) (q (w 0x2bb40e7808909b1 0x236403488da8343 0x160c2a381f283db 0x7d66f488f683e7) (w 0x1c8a126c3a3151d 0x17c413e8db105e2 0x9fe10d80f684c7 0xaf634f8ce11885))) (q (q (w 0x1c38f83951469 0x4a4091812d0026 0x5cc0b68a27037a 0x15543b087170e4a) (w 0x2c1aa829b0776 0x2e410e89eb01ca 0x223a003c68311ee 0x4a447588ed1362)) (q (w 0x1c5c072816f023e 0x1c47b829b0ec2 0x2c4f583550d06 0x1d0453a40138172) (w 0x21c160839300ce 0x70437e871d032e 0x4b40b58765037a 0x25341dd80e50252)))))) (q (q (q (q (q (w 0xa6c3b087250eb6 0x18843c2406786aa 0x19c5c288d711de 0x137c00c8a8b0d0a) (w 0x27dc279867709ba 0x1c5c07285f10ab6 0xd5414d87611402 0x19e05c800b13d6)) (q (w 0x23e467d827f11b1 0x23dc009806711f6 0x2c4f58683000e 0xa62003c6870172) (w 0x32d446b4013941a 0x19e57089eb0172 0x21e033868711b1 0xd5429e85e90335))) (q (q (w 0xebc05c82290016 0x1a1c47e831f13d6 0x2b8403380870d0a 0x23bc0e2878480cf) (w 0x2fdc0098c1e810f 0x4e4f58361010e 0x3b42a78aad158d 0x278c11a81fe82d7)) (q (w 0xf940b588791122 0x25343b688330d7a 0x1d220b5c3e30d3e 0xadc1bc41978772) (w 0x1944303827d02d6 0xa6440f84b1096a 0x16dc1aa836102ce 0x39b40b2416b8c7a)))) (q (q (q (w 0x2e40b5800a82cb 0x4c3438ae113d6 0xa3c19981648027 0x4c60f4165858a) (w 0x19c34280870066 0xd2c52f4013800e 0x150410185d280cf 0xebc1f882011032)) (q (w 0x253c6dc408786aa 0x23646e685d30406 0x1054284811f010e 0x16a4181888e810f) (w 0x2c36580870b02 0x21dc28a89eb0172 0x3b472b88f2810f 0x39e20b5c3f1075e))) (q (q (w 0x2e3454c882702d2 0x23f448086211cae 0x235c1d783f102d6 0x2e4005869f010e) (w 0xb5c4f5868311ee 0x5ae1d782a0810f 0x1a144768687010d 0x1e47580070026)) (q (w 0x27ac0038a0b1549 0x4e05c88ed0016 0x59436783c71c21 0x296a043c9eb06c2) (w 0x2f5c64b82bd0cba 0x27ac34f8131075e 0x59605c80070016 0x1a1c66a80870719))))) (q (q (q (q (w 0x27ac1aa816511ae 0x228c00580070d06 0x23dc00986851546 0x389c35740138d06) (w 0x26c47440878772 0x17c43c288d70d0e 0x1c4f580b90016 0x1a1418940078026)) (q (w 0x1c47888f30017 0x26e4b98b8a8027 0x3dc52181bb06cd 0x242205cc3b506aa) (w 0x23c207bc8970b52 0x322a005c0070016 0x20620b2c3f70b6a 0x3674467419b87e2))) (q (q (w 0x182443f41bb91a2 0x252c4b881ac837b 0x6762ba819c835b 0x22d20e0c33d17d1) (w 0x189c3ce41c587a2 0x3bc1f086e11a7e 0x1acc33b86a101be 0xeec6648a371882)) (q (w 0x254c40b86f506aa 0x12443dc40df901a 0x252c1dd80df146e 0x4ac01e40ef9016) (w 0x202c4a58d0b0d32 0x144c0c0403d8d32 0x1dcc4f341ff820e 0x10040ee84650403)))) (q (q (q (w 0x16fc2de847905b2 0x1a7c53c8939146e 0x1f7440689530a9e 0x202c4b88b87102a) (w 0x10e20eec5930d32 0x13ca13fc43d1d32 0x32dc3bd42998bda 0x164c3cc42a19272)) (q (w 0xb063a18db2856f 0x2c0201ec58d0079 0x133c4be42d78b4e 0xd5c17a893085d7) (w 0x15146d784250cfe 0x252c3c383671986 0x1c4438b89f50dda 0xbfe11483af0e26))) (q (q (w 0x22d2181c4eb1315 0xebc37b4105820a 0xbfc2a986ec8613 0x151454942ff8e26) (w 0x2e2c05243118d42 0x1a7c1b583a906ae 0x7ae36381ea814b 0x15844a185fd14b9)) (q (w 0x86c0728cc28627 0x2fbc1678dfa8633 0xc7e1d58a85084a 0x22d2134c2691169) (w 0xf1445a4323926a 0xcf61e788b4865b 0x22d2087c10f1169 0x42445a40fb81f6))))))))) (q (q (q (q (q (q (q (q (w 0x9be13788b48213 0x9ea138c2711169 0x287c45a427b86c2 0xd464ff88b4868b) (w 0x22d21aec3cb1169 0x259445a43639676 0xdd650788b486e7 0x22d21bbcbd31169)) (q (w 0x202445a43879656 0xe4e61b88b4871b 0x22d21cacc8f1169 0xd8416443b592de) (w 0xede65188b48593 0x22d21e2cd171169 0xd8468643cb981e 0xf461b08dfe879f))) (q (q (w 0x22d207fc0ff1169 0x128445a43d39bc6 0xf5e59388b487ab 0x22d21eec3dd1169) (w 0x2d6c45a4335866a 0xf8e46088b487c3 0x22d2209c3610a75 0xd8445b42ed85da)) (q (w 0x107e4c688b486c3 0x22d2116c22d1169 0xbc45a40cd819a 0x7260e488b4805f) (w 0x10b62238a151a05 0x5c278867f15ad 0x1c47f40198032 0x2d3c48744419206)))) (q (q (q (w 0x11b6307804a888f 0x1af449c849d09ad 0x1d940b744818d3e 0x3cc12f89d68917) (w 0x3cc72e836c891b 0x124640b86f5101a 0x365a0f0cc3103c1 0xde61aa83791ce6)) (q (w 0xde2250c0e918ad 0x97c12e8a7507f2 0x155406f869886f3 0x162407785bc81bf) (w 0x1a6440a87dd01be 0x1a444940df8aaa 0x25c3dd40ef9122 0x7461d381d0812f))) (q (q (w 0x29e4fa8953014d 0xd5454c85e90a79 0x12be1d7869f07e2 0x34aa258c69f1ab5) (w 0x184c47e44b3846e 0x131669b8698896b 0x5a437084770f39 0x1864011447781d2)) (q (w 0x13762c08c8489b3 0x153c279847b1311 0x2ccc4c4447b8d3e 0x2212275c9a10c72) (w 0x82c5d344ed930e 0x13cc23e867c89eb 0x167c0f7447d89de 0x14065d089e689fb))))) (q (q (q (q (w 0x1b1c13f82591351 0x26e04d895c84b3 0x9fe2a782a90611 0x153c18483af0605) (w 0xc0e15b86988553 0x8a292c105030d 0x90c1f045298c1e 0x14b62aa8a3687c3)) (q (w 0x35946b3853f008d 0x25c44a5858b0262 0x162c4d9404781d2 0xb02299c9711296) (w 0x1e24210880d12a6 0x100a160c699102e 0x13843be84fb0262 0x1402020ca630082))) (q (q (w 0x154c2a282d31746 0x2fbc1148e31134a 0x1e2434f83af1486 0x1f744058971102e) (w 0x16fa169c699102a 0x2e1a201c5850a8a 0xfdc0dc45018b26 0xe8c35241b98f86)) (q (w 0x279c7308dc68a6f 0xb3e1678a708a77 0x5f229ec2a91381 0x3c2035c06b029e) (w 0x22f423140f181da 0x1c237851514fa 0xdec14283be8a7f 0x25a2142c12d0556)))) (q (q (q (w 0xb82021ca750086 0x1e82155c4f308ea 0xd5403f426584ca 0xb86079842c80ff) (w 0xefe4a589711385 0x3032216c5ab1abd 0xbec4474475957e 0x96434184748a8f)) (q (w 0x1a0c47a85470486 0x1a4475802510b6 0x3a84034c68d11d2 0x11d6137836e8487) (w 0x29d22a3c9eb1819 0xff44a689711c9a 0x1cc036800e87fb 0x166c24d45619146))) (q (q (w 0x25c44a584650c8a 0x159e30980228937 0x1b4a2c1c6a11009 0x8d421d81fd0b52) (w 0xfc469b41fd8332 0x48c09686da8b13 0x357401d8d888247 0x1cc439d812315e2)) (q (w 0x2f3c463458d864e 0x1844bd88868b43 0x231c00a88c88b47 0xd542c645ab9196) (w 0x145c12a8cfc8b1b 0x243c66889028b5f 0x1eda2d9c5170a3a 0x15fa032c0e900ca)))))) (q (q (q (q (q (w 0x2ea2235c46b08de 0x11a416081d1172a 0x8ac5e584030eb2 0x25c440b87890d3e) (w 0x1a6440a87dd1016 0xb0615d88a283a3 0x23d22bfcbcd0879 0x23b42d789eb0176)) (q (w 0x3a2d7c8eb0212 0x16d612a8517078a 0xf122dec1c506dd 0x23ac2d7800f133a) (w 0x8ec4ce89fa8bab 0x3c51183950baa 0x16be47585af0b6a 0x13c56786071681))) (q (q (w 0x53c0c2806f1146 0x23b44f682550a2e 0x16f2027c8eb0b5e 0x8c46245af820a) (w 0xbe19e802e8b6b 0x226a2decad91095 0x175646888830526 0x347a2ebcea111ed)) (q (w 0x9bc50145e19d4e 0x223c14988768bc7 0x1a7c462832d19d6 0x9c419b86e31582) (w 0x1841a882bb0572 0x13c05d856d069a 0x91c511817c86a3 0x2ec2f18351020a)))) (q (q (q (w 0xe521a8c5d711d6 0x5d40bd800f13f6 0x1d403785b70476 0x17ce72983368bc7) (w 0xdbc21a8269073a 0x3ec7538395069a 0xe740e4888e873b 0x9a42f941c98bc6)) (q (w 0x1bc0e4800e8be7 0x23ac05d835100ea 0x4141ea41c9809e 0x171c042874e87ab) (w 0x20fc5318469037e 0x1614393897110ee 0x11cc413881d0926 0x11c43588a6f1526))) (q (q (w 0x17c456080910d3e 0x1eec17888c5066e 0x6240d383a1067a 0xe5475381a5073a) (w 0x23dc2f180770cae 0x3c07d83d516e6 0x1bc475804f0392 0x21605d835100ea)) (q (w 0x1dc1ea824510ed 0x16bc0cf85f28123 0x3c69283951d4e 0x1d403780850122) (w 0x13c05d835100ee 0x23da042cea111d6 0x15b40428ea10676 0x13e47a85e1009e))))) (q (q (q (q (w 0x13a042c3cb1099 0x1cb43d0404f93d6 0x126418082008123 0x1f6416c83fb03c6) (w 0x269c5758959113a 0x32e41ef8bdd180e 0x153c101823b165a 0x6262c5869f09b6)) (q (w 0x25c0e085b105d1 0xcb40e2804f09ee 0xdcc36987bb0146 0x2fea04bcea30476) (w 0x13c44282210aaa 0x67e751892f038a 0x213404b84b9175d 0x101c34f8555033e))) (q (q (w 0x71419e892f110a 0x162c2db83a11d46 0x15b46634097809e 0x13c27b823b12f2) (w 0x6962b68522833f 0x67c1b181a7830e 0x67e02784f70476 0x23dc02787a11995)) (q (w 0x1a7c2aa85d4837f 0x23c20e0c9171106 0x82c75c41c9800e 0x221448189210b16) (w 0x3a9c48c892b113a 0x6fc02789eb0ada 0x19c04941bf8bc2 0x73401682e50912)))) (q (q (q (w 0x227c1c982c7076e 0xb6123836f1d4e 0x6fc01689eb0da5 0x15d404940679d42) (w 0x3c06980cf076e 0x95460d81810952 0x24e23a836f04d2 0x240a069c01511d1)) (q (w 0x13c27b80d3088e 0x33c45148dd4837f 0x24c28e81bf03c7 0x9541b7826908ea) (w 0x24e033802d0d9e 0x9542e48ea70719 0x3a9c172402d805a 0x604014800f019e))) (q (q (w 0x24c01683451836 0xb6033825506de 0x2dfc13c8e850869 0xa400781431d4e) (w 0xdbc60d81870302 0x6ba049c06704aa 0xd4c1cf80bd08de 0x10d452785cd0596)) (q (w 0xbc6e988bf0872 0x5340bb8143001e 0x11bc057402f84aa 0x3542e680c10362) (w 0x134007889f00f6 0xe1401482c705ba 0xbc0be8dd516aa 0x14840df8ea705ca))))))) (q (q (q (q (q (q (w 0x9541b780930a3a 0x6fa016c02d00ce 0x78c017c9eb0ada 0x954016826908ea) (w 0x2752016c36f00ce 0x101c675800f1956 0xdbc13484751166 0x67a016c547005a)) (q (w 0x3052033c02d0cd6 0x2ac4462888f026e 0x22543ef88ca8127 0x13c27b81a4817b) (w 0x223c59b88c4819f 0x3c0a180d591d2 0x33c2b68c1b0302 0x19c75088f7009e))) (q (q (w 0x27ac0d3836f0052 0xa4a033c04f09ee 0x234c44e88850aaa 0x62449040cf8d3e) (w 0x369a09bc9191206 0x30240a1800f08ea 0x3a9c0c1813701aa 0x3a842b688f70a46)) (q (w 0x13c033823b09ee 0x3754134807a826f 0x6261b780291812 0x13c11d856d01a9) (w 0x4dc0bd81750312 0x19e2eb806704a2 0x1a7c55885a307bd 0x195c0d9806681ab)))) (q (q (q (w 0x2f40274067805a 0xf4c1f0802e817b 0xb6016806704aa 0x19e27b8015088d) (w 0x31ac01783e11819 0x23a400a88f4805f 0x4de02786cf0ada 0xcb419e8e1300cd)) (q (w 0x4dc635810b009e 0x2112017c02d005e 0x349444a887d040e 0x162c4aa84c280cf) (w 0x21e442080610d3e 0x7141d0804f0ada 0x23ea085cea311ee 0x42e08581378ada))) (q (q (w 0x20f20bac02f11d9 0x162c3588bc30316 0x42c0ba854f0d3e 0x3a8c47b83a1009e) (w 0x25d2085c02d005e 0x5d627b854f1562 0x232c43e8af31129 0x82c06a417582ea)) (q (w 0x2f42b6887906ee 0xe1c1b983e502ea 0x13dc08580b104a2 0x23dc0e283a1009e) (w 0x2c6017802d1d46 0xdcc05e83e50125 0x23dc02784f7070e 0x944017802d1d46))))) (q (q (q (q (w 0x25e04b89188127 0xcf447984070afd 0x8ec058802d065a 0x23b45588a0681ab) (w 0xf9418a866f0c3e 0xe843dd8bcd087a 0x71406a81c1065a 0x13c27b802f0162)) (q (w 0x2c60168ea311ee 0x15544e687df10e5 0x23dc0e283a115d6 0x2c405e804f1d46) (w 0xbc04980d500ce 0x2f2033c02d038a 0x1a7c1494093805e 0x18443c88c71122))) (q (q (w 0x25c452688ce8163 0x1a7c358881d0316 0x1c2b680610162 0x7141d086570da6) (w 0x19c0178ea311ee 0x13dc0498ab1005a 0x1b3406740b1809e 0x23dc0e280b10382)) (q (w 0x19c017802d1d46 0x155443640b18126 0x222a05ecae90fbe 0x2c405e88731a36) (w 0x7141d0804f0126 0x24e0168ea311ee 0x23dc0e28b0500a9 0x2aaa02ac02d1d46)))) (q (q (q (w 0x25c45180670d9a 0xb4017809300aa 0x317c1168d228163 0x22cc01680670866) (w 0x9bc15d40bd8126 0x33e0a08177001e 0x319c2de8bc311d1 0x15b445980bd019e)) (q (w 0x15404b86cd0162 0xe84027869f0b16 0x10c40178ea311ee 0x23b4049802d00ce) (w 0xbb419b402d805e 0x228a017c02d1d4e 0xb44f6802f09b2 0x13c00a89e0805b))) (q (q (w 0xbe63588f5005a 0xb201ac0350219 0x1ed4476405593c2 0xbc01680d70f42) (w 0xbe183804f00aa 0x38c03782711405 0x23d400785eb066e 0x17c401680fb0212)) (q (w 0x271405f402f805e 0x19c631887c80cf 0x1e84016810501ae 0xb6027801509b6) (w 0x23d2027c06f1145 0xbc0e48055005a 0xbe0058306805b 0x337a02ac3bb1329)))))) (q (q (q (q (q (w 0x305a033c575099e 0x1be28c8007028a 0x53c2858e5f1189 0x23d2049c91f001e) (w 0x266c63d4097805e 0x3aac47b887703f6 0x361c2988093005a 0x25c0a7818301ae)) (q (w 0x53c74f81848127 0x28b445140938126 0xdd4035800e812f 0x1ae0a58c23020a) (w 0x7ba058c34705dd 0xbd43d940bd893a 0x1e2437a84210632 0x2e644d288170072))) (q (q (w 0x3941d6869913d2 0x35600e8e46819f 0x3a07dc9710901 0x13b2085c86d066a) (w 0x15b419a887d13d6 0x224400a889c821b 0x21400741759126 0x22541078860810b)) (q (w 0xf24430417b94c2 0x54449418999d2 0x8240ba418b9122 0x1474290851709da) (w 0x87c038883882eb 0x20da0cfc86d001e 0x824109800f00e2 0x306c0c38143033e)))) (q (q (q (w 0xe120cfc2030302 0x277c1da8115159e 0x4561018175033e 0x210c42680151081) (w 0x67e026838482eb 0x1fe20d2c1150292 0x336c487892f09b6 0x27c02d803501c6)) (q (w 0x277c276821f02ea 0x6940be855901ae 0x2a45a58c0308be 0xd608a81490406) (w 0x260c2db80151339 0x38ec28e88e90b6e 0xd608a8035076a 0x67c00783231cb1))) (q (q (w 0x4140a483e31612 0xab43e5405b806a 0xe1475383d7031a 0xd420c8b550706) (w 0x84c042409f80b6 0x62a042c203113a 0x1c42b681750426 0x5dc4f580851456)) (q (w 0x27c0a8814d0286 0x34c475408580b6 0x61c28e817d02a2 0xd40828203010a) (w 0x27c2d9889c813f 0x5f40c3811f0a42 0x41447b805b010a 0xd610180351d42))))) (q (q (q (q (w 0x147c5ac84db11f5 0x85c48c8ea111ee 0x52408f888f006a 0x333202dc15111d6) (w 0x43474d4085997a 0x3a9c0a88209042e 0x3c04283cb00b6 0xd40a4814d0286)) (q (w 0x42c6da409f8406 0x16c04f88950446 0x3c75380850796 0x80c0a4814d0286) (w 0x87c43e405b806a 0x2d541eb8eb1108a 0x4240be80710052 0x1c602d80350406))) (q (q (w 0x27e0cf8b09001d 0x113a054c03511d9 0x21da071c22302ce 0x331a084c0a90446) (w 0x1ae44e884d00d6 0x2ee0be80770175 0x1ac05d809f0109 0x5f44f581090ada)) (q (w 0x80c054822b01c6 0x16e038805b006a 0xd402d821711d9 0x223c107885b006b) (w 0xd8c0f881cc80b7 0x2f7c486406b8112 0x1ac1d0835d163e 0x23dc207869f0706)))) (q (q (q (w 0x3a8419180891212 0x39f2038c10f1d4e 0x22c07f800f009a 0x309c1c18385081e) (w 0x1a64406895300e2 0x1b52026c8e9002a 0x149c2d285d31d42 0x134426a84711b9a)) (q (w 0x80c0ba804d0996 0x216c112805b0d2e 0x1362b68419006a 0x103c1918e5f1679) (w 0x5742d483750706 0x2112026c05b009a 0x218202dc8350452 0x45a038c2250456))) (q (q (w 0x3a9c0078c290396 0xdd41c1840f0646 0xd4026817b02ba 0xd045a588a8813f) (w 0x103c19180ff001e 0x114c3e740a98706 0x4dc62c89c91d36 0x241c054811f1d4e)) (q (w 0x16c04f885b0452 0xd4026817b00e2 0x27e4f58918809b 0x8a4054c9eb10d1) (w 0x27e01a804d013e 0x132c2688dcd0341 0x43c0448be9080a 0x564182800f0146)))))))) (q (q (q (q (q (q (w 0x28e208838102a6 0xd74613810f00d5 0x83c447406b8146 0x13404f806b0152) (w 0x2a2035c0350406 0x392404fc04d006a 0x3a035c06b0147 0xe0c207832301fe)) (q (w 0x3a9c1a088b08153 0x2d2c4938383081e 0x83c4f5889d0152 0x13403580a3013e) (w 0x13410d8876809b 0xe4201ac03510b6 0x1954336404d8d1a 0x2e842018b9e80d7))) (q (q (w 0x16e038805a813f 0x2c22038ca770f41 0x146c3d040a382a6 0x2ee120842c8153) (w 0x1e82071c2af0f41 0x92c0f440ff965a 0x42e5d687a08213 0x4d2086c7510f41)) (q (w 0xa5c3d0410f8476 0x45e5df87a0822b 0x29a09aca9f038d 0x1ad43d040a7875e) (w 0x54e34f8e30826f 0x126a0acc23f03a5 0x3ac00c417788aa 0x3ae19f88a28033)))) (q (q (q (w 0x228a0c5c3431145 0x9a4451418d84d6 0x68619988a2833f 0x228a0d2c34b1145) (w 0xd3c45141a7869a 0x6c615888a2835f 0x228a03bc0771145 0x1cc451407580ea)) (q (w 0x1b603688a280e7 0x228a0d9c26f1145 0xa3c45141bf851a 0x71e14a88a28383) (w 0x228a0e5c26d1145 0xa4445141cd84e6 0x78e15a88a283a7 0x228a0f4c2b31145))) (q (q (w 0xa8c03d41f18572 0x5560aa81fc80f7 0xc320fec3af05fd 0x35ec645820185a2) (w 0x81e1f88129041e 0x8064e382010841 0x30ba104c5450b0d 0x2aec303420b87fe)) (q (w 0x88613a8264843f 0xdfc21a81bf078d 0xb4a116c15d0816 0x308211fc699101e) (w 0x1f20efc22503be 0x1264020424184ee 0x339c6b38479173a 0x162c3878c710e0a))))) (q (q (q (q (w 0xda2122cd210d3e 0x92e074816f002e 0x7a60d78abb03d1 0xa4128c157001d) (w 0x94603a82508053 0x27a440b80171d0d 0x3941d68699019e 0x9a60e9800e819f)) (q (w 0x2382067c21b019d 0x9ae0038865005e 0xb5a136c54f0d6d 0x1b4433a426f8a2a) (w 0x15c1c14271834e 0x15e10f8dd308c2 0x9c6267862f04e1 0x12606280490181))) (q (q (w 0x4c461985fb15e1 0x3f40c040c18cf6 0x9ce03a8d60818b 0x9d66aa87370309) (w 0x37b2062c1430189 0x3a13ccabb1642 0xa3e13a828d809e 0x1a644058a7304f1)) (q (w 0x195c3ef88c50b3a 0x99a148c543111e 0xd5c6cc8367003a 0xa4e39986f30752) (w 0x294214ac1cd03c5 0xa5e5ff8b231672 0x612049c04f0125 0x304c52842a380ee)))) (q (q (q (w 0xab60a881850302 0xabe06d835906d1 0x354a042c0a30109 0x273c21340a39576) (w 0x24a14fc3ef053e 0x358c13a40098012 0x1cf425580588127 0x1660038c0b1aa6)) (q (w 0x7c2128cabb04a1 0x7c4ee42759576 0xea4352401f8042 0xfd432389b88563) (w 0xad62c583cc8567 0x11ac29c84630a19 0xe140e98abb0a06 0x7ac31a80b10912))) (q (q (w 0x5440d384371ba6 0x7ae0d38a2e8163 0x2c213dc2e304f5 0x6fc5ae8dd505ce) (w 0x5441c2815103d6 0x6fe0e089368163 0x14120e0c5a71005 0xae62d3845b0a2e)) (q (w 0x36121800d1189 0x325215dc255087d 0x158c2e942c78a3a 0x147412a82c71442) (w 0x314139828e858f 0x3892062c51d04aa 0x19c238428f892e 0x19e12a8b19163a)))))) (q (q (q (q (q (w 0x3140f18a1719c5 0x288414781a70576 0xb5e12a851d058e 0xb760278075001d) (w 0x6361c2818d04d1 0x57e0e9815f0709 0x1dc16e81790109 0x1a8c1ad8744810b)) (q (w 0x1d5438d86f30322 0x91c52c41798662 0xd5466484ea84d3 0x1642171c699101a) (w 0xfcc3a442e58976 0x2de4093812103ca 0x8422489f08243 0x8627784f10a9a))) (q (q (w 0x7961588d9f014d 0x221a173c2490a49 0xba648d88d501ce 0xc5a094c1291149) (w 0xc3c301860708ba 0x86744802085db 0x5060c3814105b9 0x2da41f380b3138d)) (q (w 0x1c6425e84690eb2 0x13041148699102e 0x2bc45298b108167 0x14a0e3c27d038e) (w 0x12fa177c3a90d46 0xa6433142f58aa6 0xb6435642998a9e 0xb443142d9946e)))) (q (q (q (w 0xc161d4877485ff 0x1d2217fc2ff11bd 0xecc4d243078916 0x38f40e7430f864a) (w 0x15e4046806d00e6 0x862036c1af1932 0xeec29642199a5e 0xc5e3b28af0862b)) (q (w 0xafe15f8bb31b49 0x5c406d812708ed 0x1ec2093c21102e6 0x55c16e43198d22) (w 0x7ae36381ea865b 0x30a199c15102f9 0x30e1198c991952 0x11c211dc23b04b1))) (q (q (w 0x6bc64c80c3099a 0x13cc00f86de8187 0x10c09e80f10e16 0xb0209ec56f06aa) (w 0x106c36042598396 0x74c52943358d76 0x2c3a199c3850666 0x104402782dd14a6)) (q (w 0x52c46283830666 0xc0c20c888f0462 0x1b1c2f5433b90b6 0x3ac1288b0711ee) (w 0xe0c1998dd3009e 0x23140a888d7048e 0x7ac47b433f8a9e 0x9442c985eb16d6))))) (q (q (q (w 0xf94205804f111e 0x235c12383830666 0x216c19f88c502a2 0x214156404f8676) (w 0x52c462833300ea 0x80c2db8217111e 0x223c10a883e810b 0xccc1c180770816)) (q (w 0x214462815111ae 0x13e42d804f0406 0x137c0658021055d 0x1bd44d0801915fa) (w 0x205c40682b70072 0x8a434c8b9913d2 0x6602780ed09ee 0x17ac6ea81a704b1))) (w 0x235c1c28abb066e 0x2e644f4811f00ba 0x2181da 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,2040039),(4,65289927318514504312086568),(5,2039921),(6,16980385985),(9,2040048),(10,123703179010133),(12,4361106814531029845089515618082856),(15,1387146622072692741),(16,453122627520727275192132567065),(17,106115153993840),(18,1139534415212847257),(19,28412155107918484628250644),(20,7932924201697455186054),(21,37782510954681564624494617),(22,12953264180),(23,16711688345),(24,9445872500154771898583),(25,16712081601),(26,100609676443681),(30,4612231007314452406297),(31,436884902009806879),(32,2341909111457530657521808169980912436308765782233099517977),(33,1396149973036736519),(34,25692293347692855668432917),(35,1022567792110830957768873287701),(36,7674638256168252833927),(37,1013416031312355440),(38,139102583701558),(39,532361671695682354136165449752),(40,563016477566214189),(41,4612235524108890841148),(42,562996686356914205),(43,69823362217056020920107048),(44,1121515068900958361),(45,1008889889078911009),(48,954848891298914397),(50,18135842833758628912242693),(51,633898146196754211055391187097),(52,1139534413735321653),(53,77380144848955765042036910),(54,4888588138900140073680389195046952),(55,136903627317395),(56,436896998315573313),(57,79723788017704),(58,84121834528808),(60,139103657705574),(61,648593671881523241),(62,19345137664825822487609374),(63,1396198901304172575),(64,1753212),(65,309518258860444672981253660708),(67,114859316620756203868667949),(71,11363577191111498047513),(72,1531277205459083332),(73,7969952807179208827016),(74,1117009262599110697),(75,1085473624209555496),(76,9445818456958974992544),(77,4612194981816908103740),(78,9961593115210722435078),(79,520009945222611795616408059296799737085984),(80,544988887400046617),(81,1040449723704746024),(82,7708078258234935648208631174995974),(83,15385147566805177770004),(84,436896998315261972),(85,4612172442924828844057),(86,968380035039068307),(88,42540427911503652240829943319387906088),(89,20106541052833306523401769178169024529),(90,68913236280512995559743543),(92,114859316620724867921518621),(93,9445746396615620681873),(94,33854018585813373099032620),(95,1531277205459083284),(96,846844682422695425171765239833),(97,596752991296396552040602468392),(98,8301994206005082398760),(100,29319919527919614054105110),(102,8855464082210779242548),(103,544971292596740121),(104,141303956250748),(105,123709286195287),(106,25388807397082652425232390),(108,19647295278696244109811718),(111,309521583406448604964677025821),(113,3763572688035064102965),(115,4464548961734501834777),(117,106114751766568),(119,1139528367697281054),(120,767548819398283230912360726549),(122,1139536064413335652),(123,8412728730129971986462),(125,1022576254923767297631184207902),(127,12986944728738264948768),(130,86321931657268),(132,1153027619761135761),(133,3579091736499086163988),(134,436896998315253785),(135,8892199941622461620377),(137,959372834509135924),(138,4169419077552876199991),(139,544997133670604885),(140,1720442135448510495),(141,11363757329598631878681),(142,1837521980522930254),(144,29233154966652658558387049499591466568370201108484),(145,1751930493294796804),(147,58491711129414101574376176176523845640),(148,84628386424210550335725593),(153,4612077867333123825689),(154,58337644381824382372290701),(155,436896998315434016),(157,2089303612203383391475212316983300),(158,462835532844522940687248836637600369590296),(160,65287897933450026016735272),(163,8782496309760002370244013640106008),(169,14094753692918695297071),(170,343045836792485980994116643503002929569939),(171,118209782268051),(172,544751954929949145337651363976),(175,118209782013992),(176,7969961819875954598036),(177,1540284404982276118),(178,37783101291024319842082841),(181,4612194960923100094484),(186,9150598488138068394000),(187,1860055372493676623),(188,2556296108500606872778739504598158533651506136615447838736),(189,1008893188150665249),(196,1008892088639037473),(197,132503030833192),(198,6752287544433007804456),(199,131949516218453),(201,5030592243528567708618690233835668),(202,277325772619590373231521382449),(203,14610384289870383587374),(205,4611978782643293782038),(206,9445746394416463192209),(207,95118829191208),(208,106114751782952),(209,9150598488138068787264),(210,106114751537192),(211,132504104607784),(212,15436783737),(213,4612231007312170688537),(214,15237573611468668723282),(215,132503030603816),(216,97317853143080),(217,90718635196456),(218,309510701745762383706624155669),(220,4612077867333123833887),(221,1080990369708425270),(222,1026906484531585052),(223,132506654728232),(224,77380144799410672119767247),(225,544971293066518553),(226,106115556941876),(227,51512270486804269557958817042475163688),(228,2039910),(229,125905692565544),(230,125905155432488),(232,4612231007313848705041),(233,100616522227752),(234,139091777888277),(237,1022575346901097381969671741463),(238,563016480385048607),(239,122113314260270412334309393),(240,56494137167415477664414280841343197204),(241,96768164659240),(242,567642165837541605569224058171043128639508),(243,299611715862578624195939508249),(244,72846303851792363083071528),(245,9335137974920638832680),(246,1139528367697559616),(247,33854018585804027250196524),(248,96768164429864),(249,3579078225696647258134),(250,1015895),(251,1081703210064191148913211007843522683489984536),(252,15301247017),(253,1711436584387518493),(254,5699666614769359649473808560234516),(255,7933059306387204677782),(256,792318197547042701465830498326),(259,11806461178466844008473),(260,12987070831177366765599),(261,563016481257218079),(262,210469453936931386624741416977),(268,562212934027908412902710311779344226508818),(271,127006882062376),(272,37782510945686461541261367),(278,532372554315810976548017905704),(285,1139543209829195929),(287,4612231007312976191513),(288,517280375533123859549645256003181806338068),(289,139103321989175),(290,520014602125248724931322913378735390908441),(293,93097618525725993520513029),(294,19647332230744382502076436),(296,69823399006939383589814312),(299,11363685274753373151252),(305,72544071833872774623191046),(306,3579060210200840953884),(308,7969862720892540354693),(309,136896043286552),(310,114852565035850290759737397),(311,9187564039927376830671),(312,8892362091551488745512),(313,8301994206003068969000),(314,1040432131048800296),(315,14020912673427523215380),(316,15238051037009635106856),(317,1026924629963341877),(319,309514329445693545866456375320),(321,4612194981814492127285),(322,51508883064403126801441992872160337927),(323,128462463042699176935047215),(326,689131016531509288),(327,633893310419688775145080750239),(328,86869539692631),(329,973113962778555630047434473512),(330,1031421082832248872),(331,65289927183388373817696406),(332,841837010110488526825208455188),(333,11363757328498918924313),(334,1744996),(335,309519164374073638700523503647),(336,7748189982017836973216184567955486),(337,7969714099905612619816),(338,130868618329269356340879401),(340,126038965866614135877804085),(341,6896712539471997919559463507009556),(344,1387177408666705940),(345,1720443784045010991),(346,12618036870511105089543),(347,1697923586482249759),(348,1040455223410811033),(349,9445746381770938777753),(350,4612181450124217982998),(351,7707625168251068809559891589423157),(352,96768030212136),(353,220455974060076),(355,77380144799411771429888153),(356,1135012671898640437),(359,11363464595622852960301),(361,114852565094397084573278233),(363,633898146196740688159934980136),(364,14020088513051010760749),(365,1013428127954034847),(366,84122438541352),(368,12545173134338767101957),(369,309521583959873461666909167636),(370,12987016787981033013279),(371,8302007697010741805108),(372,623989486361047550332930531353),(373,9335137992517187469517),(374,1040449725248290959),(375,4612231007314318417973),(378,12987070839973862809632),(380,6287854005606824470068352021397526),(381,544965795038617625),(383,1026875694917255192),(385,66526963572767),(386,1711436584052023349),(387,5679218306691452141145179931344900),(388,4612100396326712680468),(389,131957436039345),(390,299601136839274751560570314774),(391,4612230989719447871520),(392,4612122919274396745760),(393,945889556972073760848276340775),(394,4612235524108890578973),(395,119997324825804764625444868),(396,14295179305),(398,37783064393032572460245033),(399,7708108024104677745792057365340192),(400,1396182408629723183),(401,95118292983860),(403,6247705145133938837241673724141572),(404,1080943079768596521),(406,7932924201696649879592),(410,945879281360847926788142407700),(411,15436906617),(412,8301958157964865118341),(414,106115557072948),(420,77379554463061318959358109),(431,19042574141505591390339090),(432,76170222797034074375888946),(437,14020088513050473570349),(439,103365100077108),(442,968361341596360756),(444,93693780400695191879852057),(446,136905372737751),(459,130870721258093759498174490),(460,84629271732816998652125189),(461,436884901539864605),(479,1022576255145159753912852037708),(480,37479061866046405432672284),(481,37478951172067865758367772),(482,7969961801733610037300),(483,106115557081245),(487,954848892909838389),(488,8855121764102300934165),(492,1393962648821977010319052302240559755948138518),(493,37782658519626953905217568),(494,1139500876215558196),(495,4501442454832206561312),(496,1085491218207727668),(500,11806479192865621934111),(502,8522940750940877602871),(510,1860053720004730927),(516,563003284097769503),(518,7969862721992052097160),(519,105015642783903),(521,5111711971772292256281481385705525),(522,1040455223477985487),(523,860291444891828382),(526,4501428928088258117663),(527,86321663098932),(532,114857398681837378682609756),(533,1026937270857162836),(535,37783101291024319976538153),(544,116556286443604),(546,4464535452037144829977),(549,8302007727800557142149),(550,11806208974137992618001),(551,81917106159640),(552,66498890031599139232579645),(562,210015110176847),(564,224306412503116),(566,1013416031312355431),(572,114860939934234693262360653),(573,517285692445248139188395680512406593044500),(574,3791548651997785534960160721548827014113460244),(576,945823972488073720587438506014),(577,846784538363160590171068751897),(578,37783396267791063617626129),(579,15238595925285077114912),(582,4464494902046164852741),(584,1697903792789823493),(586,67103463518287554891948182),(592,11363433067675876794373),(593,1153058408838643864),(594,26296424243129542303227924),(595,32946770778245046251143196),(599,4612140917727571648544),(600,945823972746265074029241401375),(601,77380144799411770892738717),(602,1026937271394115668),(603,8892371093253319286929),(610,4612231010061755334709),(611,14610325754071686414352),(619,29017724957496355706208286),(622,122603936096318),(626,14351972260597132320786),(634,1585320401322631197),(638,277332120254983152427275223071),(640,210013230948383),(641,8486470664936548933766),(643,67103352950413652806238343),(660,106115153993831),(664,1040450275608043655),(665,1860047125753815062),(666,210015110414430),(667,1387144423317872660),(669,2535600807638517566212861573054508),(670,69215615403944834570395701),(671,136904298946775),(688,80274080735272),(690,1787975784867209222),(691,106115153993829),(693,1139531116677685405),(694,1744948),(697,139103322218702),(702,1139543210634780829),(705,1711436583985127484),(708,13909408037609878773813),(710,422001315939128672972454930653902396399620),(715,1540281106178498585),(720,9298113876332685008950),(721,1135023664799686749),(725,7896161326732369723446),(726,1121516718168203417),(730,106110993170486),(736,544988884917018649),(739,210014103363639),(741,1711436585126076507),(750,213861857525859),(757,16108011641),(764,869283245211238428),(795,68727597793372),(797,77380550699847784177467564),(804,115465919339359775612452942),(832,1927607717301207090),(878,1396146123605008409),(880,218254266122244),(882,213858904293420),(883,222652312633348),(884,1842001386330562566),(885,3514711),(888,1013430327178879126),(890,3547445),(891,4612100396326377136148),(892,549495783079452719),(893,1720442135247331383),(895,3318031),(896,3547409),(898,1720443783642538031),(899,14942254559603240132629),(900,3186967),(902,10330469437794794242065),(906,2629913),(908,3547417),(912,549492487027695647),(913,131956898906278),(919,3318049),(922,30225285519868054475153412),(924,3350821),(927,3252519),(931,12987070831176628543513),(932,217707194990636),(933,71334445664062866655125668),(934,222105241501740),(935,224854020571180),(942,29319919505397767626555414),(943,11363577185613537116185),(946,1787959290313760772),(949,11806353092076122742801),(950,3547447),(951,14647120165776485146642),(952,14757800630218742456338),(962,16711688304),(964,3547457),(966,819741997962616886),(967,15385134050510213914643),(969,12617996332615759814681),(970,3318087),(973,224307217989731),(974,217709342736460),(975,3252585),(976,8322211925),(977,1878068121400131634),(979,4132476041012858945552),(980,4612231007314452684855),(981,1720442134375030846),(982,563003283292282909),(983,3318109),(984,15301812265),(990,4132561619850535206916),(991,68010194893611054185111712),(994,4501501001627026997318),(998,8215222669483448878810430521417749),(1001,68725181423645),(1002,309521583959895979665381580853),(1005,2891897),(1006,3514721),(1007,5838921759),(1008,562997785868541983),(1009,1396163716932083743),(1010,4612235504314862706717),(1011,1013428126947205273),(1012,544971292596756509),(1014,77380439947315850935247001),(1018,14462751817976295047214),(1019,15301812337),(1020,4612068869480053448724),(1022,3481969),(1023,983124),(1024,1860053722890649650),(1027,1040450275608289415),(1037,15384967400829514850324),(1040,869291495843684413),(1042,12544348973407935283220),(1044,3137845),(1045,210013231210558),(1066,1824004580007124998),(1067,6715317487940734992405),(1077,9297843613625530097688),(1080,11363577191111229612061),(1110,15827743312241110491157),(1116,2398346975800010866708),(1166,1139543211977056432),(1177,8302003224201131188381),(1180,210015110283326),(1181,1720443783440949279),(1182,1540282755446382614),(1183,1531291499445788740),(1184,1878069770868924493),(1185,210013029818430),(1187,11363577188362718978073),(1188,11363577188362450542617),(1189,3383639),(1192,1720443783642275871),(1193,3416445),(1195,37783433354953239219109920),(1196,37783433323428041827393568),(1197,1745020),(1199,1026937271394033748),(1201,56826403581734853130793640006887981060),(1203,1540282755446104086),(1204,1396149973036736534),(1205,1837530776884428881),(1208,3383679),(1227,4464494904795078238233),(1230,119307280056406),(1231,26297272815877679992971289),(1232,3416405),(1238,1720443783441145871),(1242,3088693),(1244,210015110414398),(1245,37782732275078052023017520),(1246,1720443783441031223),(1251,544971293200875552),(1253,8817967041336427544608),(1254,869283249036443676),(1259,544965795038658580),(1260,1441187618577842208),(1267,3320765255823988736044),(1268,544953148775759880),(1269,2039860),(1271,63473172402020505893931246749171007532),(1274,3416373),(1278,132506655056079),(1282,8486515701484524347494),(1289,7748189987458778032816753731813420),(1293,1878069769794920477),(1294,4612235510914549817373),(1297,118207768879236),(1298,689133764974657566),(1301,100615582834820),(1304,127007486173270),(1307,563017031751532604),(1309,11806353092076122857501),(1310,2398346975800010735636),(1313,208915598639164),(1314,208915598770236),(1317,1396151622304153638),(1321,86321931657350),(1322,4612068860133533540381),(1324,7969714102104837128325),(1329,33854018585810625662386222),(1331,4501397412237050896409),(1332,1441205211434975263),(1334,31133160660864922755940356),(1336,1387141674270367780),(1337,16107118633),(1338,1396149973036736550),(1340,208915598770268),(1341,1396151622304178214),(1343,2072676),(1348,1540282755446382662),(1360,1153027619291390109),(1362,2039892),(1363,3121493),(1364,1531291499445788692),(1365,16712073257),(1368,117658348167263),(1369,4612100396326712680473),(1373,127005875298344),(1374,127004800630824),(1378,11363757328497979400217),(1380,4095641104608263618604),(1384,999919528094982301),(1385,1585320401322631193),(1387,11363577184513824161817),(1390,1878051627853185044),(1391,7121289989798958989471),(1392,2039932),(1395,15238051037014467027031),(1396,68727597662268),(1397,4612122918174616682528),(1399,945823066384058867567972327468),(1400,1396146124611698710),(1403,7121298999746992791709),(1404,118761685434463),(1405,66498779238544706425299091),(1406,25993897505195122300600324),(1407,62870636653085369849487502),(1412,716158662482231443),(1413,959367336615452819),(1414,37783101291024319842279472),(1418,972861642084778017),(1425,972865490711134341),(1428,1080981566434091094),(1430,12987070831177568526368),(1431,12281438231),(1434,855787295844065437),(1440,15436029993),(1441,66196547657539709675143308),(1442,1153027618216861757),(1449,16040517807),(1451,309519166071345247860969291820),(1457,544971292261220383),(1459,1720443782971244575),(1460,123622995615113317506555912),(1461,4612122919274463871008),(1462,869283249036984348),(1463,1396149973036507155),(1465,118210453495967),(1466,1585320401255530525),(1467,1585320401255964704),(1472,1720435537305067551),(1473,1720545485649223727),(1477,1711436585461653564),(1480,1711436585461653596),(1481,118208171532420),(1483,210013029539887),(1484,544953148775776276),(1486,210013029621815),(1488,14094897806459651350560),(1490,999917878961758340),(1493,968380035039019167),(1502,4501428928088392564768),(1505,37783433305411993446514748),(1506,4612122918172804513823),(1507,222657614962764),(1508,217709812637772),(1510,132504104681649),(1515,2398346975800010866710),(1516,2324564503104732889116),(1518,4501501003276764282912),(1519,72845455265533977341075596),(1522,9445746396065931976861),(1523,51509674068472335329081600336944316420),(1526,12544240884268098854917),(1527,14020088513050138124341),(1530,37783433354953239218593817),(1531,136905372664001),(1532,12986944728738130567197),(1536,8486515702584237539465),(1537,123709487833241),(1539,29319919527919614859411478),(1548,972864940955279495),(1550,309514329740872988338164072470),(1554,824246153117843588),(1555,100615985488004),(1556,127008022913159),(1557,1720437186371412047),(1559,68727597809726),(1567,544969643463712790),(1568,1387141674270367764),(1569,1396151622304178198),(1576,3375225),(1577,11806353092075787296797),(1578,11363577191111095369757),(1581,1153054008711307421),(1584,14647165178680061501444),(1586,118761685901462),(1593,1040453574142976135),(1594,36876037950897827520856105),(1596,7121289985950399856799),(1597,11363757329598631878676),(1600,72846082639509208333557920),(1605,1441187618913247257),(1608,1585320400517324825),(1609,1441187618913443888),(1611,11437373174605322559513),(1616,1035949974583173326),(1619,8302025743848535490655),(1622,11806479192865823432736),(1623,15237433991081509568534),(1624,707149264137109638),(1625,4612122903329062166566),(1626,4612122914324849532953),(1627,3320765255824324354092),(1628,4612172460519766794272),(1629,4612181467719021535264),(1641,72846082459332233862955144),(1644,824253300950163606),(1649,9445746381771072995481),(1650,14093875484396838723671),(1651,1720443784515035223),(1657,103366625956788304536084501),(1659,12986944727638753157145),(1660,115465919294318281243648078),(1661,136904298913985),(1665,11363649242107861958661),(1667,1396149423549374502),(1668,299612320325443395514253123604),(1669,1540282755445891091),(1673,15385147574503101579341),(1676,8301994206003069091976),(1678,1085491219885859022),(1679,16107995257),(1686,1585320401255948368),(1687,14757823148216879308818),(1688,14020088513049064382509),(1690,3505273228957730586668),(1691,13909408037609878831157),(1692,123709689569425),(1693,14020088499304699273269),(1696,6287856498715276697081468565250101),(1699,114859759342613973703311405),(1700,11437373172956055117849),(1701,1540278906819698713),(1702,15973802023),(1704,103374594981762691779411975),(1708,32945590051500394952376348),(1715,12618009843414642122777),(1720,7969961814378463568008),(1723,1697908740726382630),(1726,8302007711304795758728),(1727,855784545655709849),(1728,33551012250551835888664620),(1730,1441249191900143648),(1733,4612109404625479065625),(1734,210015110283311),(1738,51509674068472335439780080278497861653),(1740,1387177408666705956),(1741,1720442134777831503),(1743,33853944789819433645621292),(1745,1842020078028251140),(1748,1720443784716410974),(1752,30829748429675369062522886),(1753,222105711403052),(1758,102770058298488782395449373),(1761,210015110160455),(1762,14094852772111974023247),(1765,14020088513049668362285),(1766,123709890871453),(1767,76472675441731484377055377),(1776,139103052759068),(1779,8486475169634077294726),(1792,8412399899736201928725),(1794,10330320810210796642311),(1804,1842018978516606982),(1807,66498779238544706290983045),(1812,1000371018179327175831755169845),(1814,76473450434700800018735264),(1815,544988887534764064),(1821,8302007711304795758740),(1823,9150287705672744869909),(1826,9150233644883486449689),(1828,79169199546393),(1829,139104932995288),(1832,136905372737689),(1836,100616857968790),(1837,71780786478927096936621061469066403846),(1848,188022595969046),(1849,1396146124611772457),(1853,9445602263833009979551),(1856,117108257235078),(1858,105015575683230),(1862,2072696),(1866,16979533865),(1872,2072628),(1874,1720435537103675423),(1875,1876020),(1876,8522940750940877627447),(1877,16980426873),(1878,1035953271506673728),(1881,1013431976379195590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693017 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223c03bcabb1755 0x8b444740858bd6 0x84446b8085034e 0x6446280210406) (w 0x36f443b4019809e 0x205c40686f51342 0x28c2f5404f8d32 0x2c636380b0810b)) (q (w 0x23dc3d68b73111d 0x2142db88770162 0x2aec19682748163 0x216c04281a70162) (w 0x6402788c511ae 0x8410e8876810b 0x640278085118a 0x8634588f68033))) (q (q (w 0x16e419a404f866e 0x36c45c182fd0846 0xb541d1804f0be2 0x4f407881471882) (w 0x9fc15b8a7b0086 0x1db43c484f707e2 0x20344d088170dea 0x6434c880b12e2)) (q (w 0x1746c282c0809f 0x8a456b89e904b6 0x1e241aa804f01da 0x6434c88170dea) (w 0x35da02ec8d7009f 0x2e041ff863d1a9a 0x21640589710b26 0x153c5748b450279)))) (q (q (q (w 0x21434588f70da6 0x216c2f58d1f048e 0x1db42db84f70d2e 0x20344d088170dea) (w 0x208409e40858d32 0x23dc2a7895115d2 0x1db442d824703d6 0x20344d088170dea)) (q (w 0x69c34c880b12e2 0x6427b805d010a 0x2e741fe83c080bb 0x13c42dc854f0cee) (w 0x1c6400f839909e6 0x202c4b8880d1342 0x1bd456b82d501da 0x265c1aa8699102e))) (q (q (w 0x17c42ef858c810b 0xbe2058c5eb1a3e 0xc9c398847b0246 0x3b440689531342) (w 0x265c1aa8ad705aa 0x1c6437a80b10cae 0x32e34c88170eda 0x15ac08f8c6508e1)) (q (w 0x223c47b82f90afa 0x2c4065829911ae 0x4a456b852b010a 0x1740b380ed132e) (w 0x16dc34b81b7009e 0x1bd438c876d06aa 0x1a6440689a1102e 0x21c443b404f8032))))) (q (q (q (q (w 0x17634c88170dea 0x347c43b8a1b0041 0x223a042c699101a 0x23dc11d855109ea) (w 0x1f7442d88d710ee 0x17434c8085102a 0xf940d384348163 0x213c43a89cd0742)) (q (w 0x7ec4a88ae9027a 0x13dc02e80b100c2 0x268440b86f50eda 0x202c4b8880d12a6) (w 0x6434c804f010a 0x174073887680bb 0x664748019009e 0x13e5648ea513cd))) (q (q (w 0x17623885810929 0x612030c3570499 0x30a042c2310296 0xbdc0f740b18466) (w 0x32e2a787fe8187 0x18c40e5874b0bdd 0x32c47b40f18316 0x102444740cb9d1a)) (q (w 0x4a628c82968247 0x4a209ec1c911e9 0x9c431412982a2 0x14fc68e402781ee) (w 0x3de13786cb0fda 0x9a0a3c37d11f5 0x1422013c581075e 0x32c476418b82ba)))) (q (q (q (w 0x1c3438a844c8397 0x18bc5ef806a83d7 0x1ae11984d3011a 0x9a07dc0fb0eb5) (w 0x83441c40279c02 0x9c130841d10a2 0x80c2c083af0d3e 0x6742e783490bb2)) (q (w 0x1b2c29f8471099e 0x150427b868504de 0x25c44f740278a2a 0x2aaa0cec7810c4a) (w 0x2a9434188f7004e 0x22e40dd40278396 0x141c19480d70d0a 0x17443df84631a72))) (q (q (w 0x1c2d487e70b5a 0x9240948515075e 0xfbc63a41bb81ee 0x836468889b06aa) (w 0xcac2178b0d0f19 0x279c30682be842b 0xa942cf8325104e 0x8341f789bb0df2)) (q (w 0xebc10a88d11136 0x13a472d420d8d3e 0xa7c15288b90502 0x185419583f706aa) (w 0x8344928899119e 0xebc003869f0376 0x92409485570a92 0x2a94013854101ee)))))) (q (q (q (q (q (w 0x9e0e5868311ee 0x3de28a85a90315 0x23441f880fb1291 0x231207dc3af10ce) (w 0xdf427b80fb0506 0x5aa07dc0f703b2 0x219449288cf01da 0xdf400380f701f6)) (q (w 0x27d412b84b081ef 0x1843c0878312e2 0x83c1fb80ab1916 0xebc1e888671136) (w 0x594304889681f7 0xfdc04d4129875e 0x1a14094885110c6 0x67204dc3af01f6))) (q (q (w 0x2ac64580610c42 0x2264076820f07ee 0x3dc04d8865124a 0xdf41d780070d3e) (w 0x61c0a78cb080c3 0x92403782dd030a 0x72c28a802700c2 0x1a0c47b85490aae)) (q (w 0x10aa013c0cb154a 0xdf448080618d0a 0x26e343844111f6 0xdf444186850379) (w 0x23b4570855b1102 0x9c00380cb0136 0x38b4238402791ea 0x1b142d482370966)))) (q (q (q (w 0xc40e084708137 0xa8a055c6c505d6 0x1e1446c40cb84a6 0x3de32b80270d0e) (w 0x3ee46e854f11cd 0x9c34180f717ee 0x1e1407d88d881ef 0x9c07b85110d06)) (q (w 0x153c48040f78cae 0x153c47f40fb925a 0x21ac42e41299252 0x23dc2a78060829f) (w 0x23b4003812901f6 0x23d407b86830d0e 0x224039815880c3 0x73a07bc2351c3e))) (q (q (w 0x4040cc8afb026a 0x8d411640fb846a 0x3c18582948203 0x30a40ab860308b6) (w 0x2d5a094cabb043e 0x2d4c32a41358c86 0x18467d88f482af 0x288a013c02711ae)) (q (w 0x19a030c18100ea 0x235a033c5170da2 0x3ac72c402f805e 0x3a080c10102ba) (w 0x15a407b8b9301f6 0xea40cb40f788e2 0x19fc25087bc81f7 0x254c27784f30d5a))))) (q (q (q (q (w 0x2aa407689f51342 0x316a0acc0ed1342 0x3f416e41658da2 0x52c206816101fb) (w 0x145c0a88c6482c3 0x60407c82dc82d7 0xb7413440f9830a 0x60607c81451446)) (q (w 0x2a8411a80eb1cf5 0x4e00988f481d7 0x23d4009803311ad 0x23a465a8ae08067) (w 0x32d447b41878d0e 0x2acc0a3418b91d2 0x61c343868311ee 0x9c47a801310b6))) (q (q (w 0xf3c0c141478066 0x2160a580851bce 0x1024448827f1115 0x1a1c02c808511ee) (w 0x1c27b8e4b05ba 0xbc03781670a32 0x3064591800e80b3 0x1e243b5883f0472)) (q (w 0x23dc1d78a43104e 0x1a0c0a5806f0a32 0x23da02cc02f00b2 0x1a0c02c802f0246) (w 0xbc72888ec805f 0x9c47a8013028e 0xb143288056804f 0xbe55d87230c06)))) (q (q (q (w 0x165c49c8d8d00f9 0x15e2ca894b12e2 0x180a02cc1fd02d9 0x1e3c5f3406f9576) (w 0x48e1138e04810b 0x66a02cc22900b1 0x21c0bc41478262 0xbdc4fa895301b6)) (q (w 0x2f5c15e8767094a 0xd540988c9707e2 0x1aba0bcc69f075e 0x61e34f8a43094e) (w 0xf1a0cbcabb19b1 0x66655080eb0342 0x373a0cecabb0709 0x3f404941a18af6))) (q (q (w 0x24e28e823d1c76 0x2ba07ec14305b9 0xb7c0458aff0092 0x1260eb84130592) (w 0x192045c63d1371 0x9c475406584be 0x8c40a080f8815f 0x6ee3d088e88283)) (q (w 0x151418241bd91d6 0x92c0b18a6c8383 0x342c1aa81311ace 0x8940bc41638b16) (w 0x4cc6c5819b0b2a 0x23b20bcc131075e 0x4ec27c418b8316 0x2d0c058413b89f6))))))) (q (q (q (q (q (q (w 0x32ba039c0730112 0x162c4a585330906 0xb040c68e588113 0x267a058c561035e) (w 0x2bc46287a1075e 0x5b20c6c7ff0066 0x1e0c3898421165e 0xdb42f688ee8337)) (q (w 0x66c4fa881b014e 0x1ffc3d083af01da 0x6343428033015e 0x55c339419b91ea) (w 0x20fc26a81af0176 0x2acc2a084a3111e 0x1e840b38007004e 0x63400980af0ffe))) (q (q (w 0x66c112820f11ea 0x51c46241578066 0x4c0ab86c311ee 0x51e01988f5015e) (w 0x8a410d81791195 0xcc32b88f7028e 0x4c0ab86cb0d86 0x55a0a3c8f5015e)) (q (w 0x34647a801301a2 0x20c42128d9b0329 0x13fc3e386eb0f12 0x3a406d8a6d0eba) (w 0x154c188869f00b2 0xac1f583af15d6 0x195c59780598b16 0x23d400981470392)))) (q (q (q (w 0xcc068858b0056 0x55c36588ed015e 0x1ca068c01311ea 0x2c2c0588c270222) (w 0x6240bd805b0316 0xcc0b380d10406 0x4c0ab86cb0d86 0x20a02dc8f5028e)) (q (w 0x29b4234825d0c8a 0x154c6d186e70e9a 0x49409783f507d6 0xac575831100ca) (w 0x8a447b83af00b2 0x183453f402b8b16 0x195c015805b027a 0x2bc09e805b0026))) (q (q (w 0x2f94238402b8066 0x1b2c05d84d500d6 0x21dc447883f11de 0x1f12003c00711da) (w 0x1662cd864508aa 0x4c47a860d000d 0x7ac53387f90056 0x3b41d786f70a82)) (q (w 0x1a7c019813d00b6 0x2bc3ff84db0f42 0x9b2015c85b000f 0x110c3138091154e) (w 0x1f0409d405b8f42 0xaa4132803f0b16 0x4f41d784db11de 0xc2407980e10fa6))))) (q (q (q (q (w 0x1c47587a10a9e 0x23b401987ff004e 0x8ac2b284c6800f 0x4dc22b8bc30612) (w 0x1a7c038858b00b2 0xebc2a784db0cae 0x23b4019805b0f42 0x23ac3ff80070026)) (q (w 0xaa003c13d004e 0x1c00988f51ca2 0x202c0238d08800f 0xc5a009c0070d32) (w 0x36c2013c7491b62 0x1d9438e402b8086 0xe5c2c289690322 0x1db43538b9d07f2))) (q (q (w 0x394538801d0b82 0xd5437a836701b6 0x34b42724033800e 0x99c39885dd0f46) (w 0x19042c786ba807f 0xbe094802e808f 0x221a02cc0791251 0x1dc436405b8d1a)) (q (w 0xc1a032c88110e6 0x1ae37a87190562 0x1ce4a3873506d9 0x29203bc40b0701) (w 0x252c7388057025e 0x1a02bc69f06d6 0x6447c4079819e 0x26a041c00711f6)))) (q (q (q (w 0x30a401440918ad6 0x2aec0d3809703c6 0x26e55d8ae68053 0x3a406d85bb007d) (w 0x1a7c6208a7115d2 0x1f7440b86f5101a 0x1441aa8699102a 0x119c67c403f800e)) (q (w 0x298a052c76f1a5e 0x24e42a284650602 0x2b4c64884790a6a 0x20344a9869f0b26) (w 0x20543ee880b12e2 0x2912057c0070d32 0x262058c3b90c52 0x16dc46b86d10bf2))) (q (q (w 0x30bc05e89388177 0x1bd413b82b100fa 0x25c44068953102e 0x2f600386991016) (w 0x1c1448a8abb0701 0x1a4448940cf8816 0x1f3447d8db31b96 0x202c4a58d3705a6)) (q (w 0x2fbc1d78ae908fe 0x1a6440689530d3e 0x15840f440d1800e 0x126046804881b7) (w 0x3652019c3a90065 0x93c04c408d86aa 0x13446a40e18da2 0xeac1678c92809b)))))) (q (q (q (q (q (w 0x5bc102813e81e7 0xd64000801713d2 0x3941b6836704ce 0x197405b4111800e) (w 0xac53d41258cb6 0x1bc462402b87e2 0x235c01488c48253 0x235c03488ec8053)) (q (w 0x23dc346801880d3 0x1a443fb4137800e 0x1a2c3fb413b800e 0x4840b9413d800e) (w 0x3b404782e102da 0x223c47488ef041e 0x23cc048868d0d16 0x1e46f08877027a))) (q (q (w 0x23dc476800d11ae 0x205c37a87190f12 0x1c34c880d1342 0x23e0fa88eb026e) (w 0x1c4eb82d51881 0x7540038699136a 0x4f60178d1e8243 0x1c46288d70052)) (q (w 0x223c0ae8cd8827f 0x1e2409f83ab1916 0x1c1668699102e 0x23c40908abd118a) (w 0x19443a408f811e 0x20404788f680cb 0x20474a80068103 0x17c4755408191ee)))) (q (q (q (w 0x183c003408f800e 0x20604780808243 0x3646b800d11d9 0x1dc2040c08111ed) (w 0x20042e58027000a 0x18742f285e91a06 0x3ec161879f0276 0xd544eb8c4107fa)) (q (w 0x223c2738b73118a 0x1a7c47588d70032 0x9dc158876d1016 0x205c37a880d12a6) (w 0x2bc2002c0070d32 0x9c03587650076 0x310407d82b10eda 0x19443d408f8dea))) (q (q (w 0x16002808080cb 0x10ec1d08b8b007d 0x1aa434b86570da6 0x1a6440689530b6e) (w 0x12dc07b403f800e 0x5c401f88f300da 0x2bc441f803b034a 0x10c096812307ca)) (q (w 0x223c0138235006e 0x23c446b801910ee 0x1c643b681ab11d6 0x205c4b8803300a2) (w 0x1a64405869f07fa 0x3b406b8081000e 0x2312002c00501d2 0x23ac46b888f0202))))) (q (q (q (q (w 0x1401bc065004f 0x1604080070356 0xdac17a820913cd 0x84428082e50232) (w 0x254c34f8005015e 0x1f744058971101a 0x1c0408699102a 0xee1588240800b)) (q (w 0x1e745c58c611b31 0x11c02b82a100fa 0x1f7434f847906d6 0x24e401d80e9102a) (w 0x202c4b887050b16 0x205c37a880d12a6 0x121a01fc0070d32 0x25c44a58dc319e6))) (q (q (w 0x70402040478b16 0xec01f804714c6 0x1c14673893908f2 0x1401e80130b16) (w 0x254c40b86f50d3e 0x202c4b8894b101a 0x20434c88150fba 0x1c040823f000e)) (q (w 0xe643b28b98800b 0x1c34c88170e32 0xfe0d38af68027 0x24e45b7821914e9) (w 0x23cc01f83e51372 0x139c62083a10242 0x21dc447808d0586 0x6ac47588d70032)))) (q (q (q (w 0xa1c4a8869f0dea 0x1443b6881306aa 0x205c40589710066 0x1ba2019c0070d32) (w 0x11a43d3827700be 0x154c6d4804f024e 0x164c64885010412 0x21dc01382110142)) (q (w 0x205c37a87190356 0x20543ee880d12a6 0x202c4b88d9b0066 0x1434f80070d32) (w 0x8fc00340338102 0x2ba2019c0810066 0x1b8423480fb0a8a 0x58c01d80e90dd2))) (q (q (w 0xf4685893908f2 0x366c382858b047e 0x1bd438c869f056a 0x252c4068953102e) (w 0x20543ee880b12e2 0x9da01ec0070d32 0x20344a988170dea 0x1064b3824a807f)) (q (w 0x204002803d0065 0xce1fe808e800b 0xfc40588170d3e 0x2bf201ec0070d32) (w 0xa6c5628359002e 0xca01cc0390236 0xfc405869f0732 0x1c34c88170e32)))))))) (q (q (q (q (q (q (q (w 0x2e644f48039006e 0x20434c88170dea 0xb6c47f4033800e 0x231448a88991216) (w 0xbc424786530252 0x30bc29a803b09ae 0x2ba432c86230a96 0x1f4c1dd811b148a)) (q (w 0x20344a988170dea 0x1c34c880b12e2 0x49453c40398cae 0x119c2978535013a) (w 0x8bc53a876f1a5e 0x1cbc39f828b0f46 0x5c00d879b0dfe 0x1d2416180030002))) (q (q (w 0xf4681874f0e9a 0x1a7c1aa89d707fa 0x254c380876d007e 0xac44058971101a) (w 0x1c34c88170dea 0x31cc0aa800e8077 0x23ac47888d7111e 0xf9418d88770d2e)) (q (w 0x30ac53a86610b02 0xa2c09a86ab08ca 0x13cc2788d410e7e 0xe843a480110002) (w 0xff401e801f0076 0xfc34f86a91882 0x25c440689a10eda 0xac440987fd1016)))) (q (q (q (w 0x1c34c88170dea 0xe401b80390cae 0x601980050102 0x1fcc38487390221) (w 0x23c2008c62b0fde 0x46c00fc8eb0052 0x23cc34c88170dea 0x127c4d64029800e)) (q (w 0xb8c6a08465016e 0x1e8c117832f014a 0x1fec3cd872f0ea6 0xb0c00180170036) (w 0x1d3c3a687490dca 0x275c1fe803d1a06 0x203434f83551882 0x25c4380876d007e))) (q (q (w 0x205c37a82b11016 0x7c01480070d32 0x204019800111e6 0xa744744001800a) (w 0x23ac05d88e88007 0x15c42288b8a802f 0x23b400185f90a1e 0x23ac46b88e910ee)) (q (w 0x23cc00b88ec8007 0x1a6440689530006 0x39400380050102 0x600080d701da) (w 0x29142ae860b0021 0xfc1dd8c7b15d2 0x1bd440689530e32 0xe0038699102e))))) (q (q (q (q (w 0x235c47480e110ed 0x1b4421d401191da 0xf9447688d7034e 0x155c00984810406) (w 0xb8c3a483a10a92 0x204c1aa8287132e 0x202c4b8876d007e 0x4440b86f50562)) (q (w 0x1c47586990006 0x21da009c12111e6 0x4840018013004e 0x1c30780008007) (w 0x23cc00888ea8027 0xc07680e50026 0x600280810002 0xa4455e80771189))) (q (q (w 0x342400388f111ae 0x33c4654003800e 0x202c4b888dd112a 0x2312008c0070d32) (w 0x44009c8d70096 0xc0038d09017a 0x3b409d88e88007 0x20400280010006)) (q (w 0x223c0b288768023 0xc07288ed11ae 0x5e00988ec8007 0x204008800311e5) (w 0x212001c001000a 0x1be402883f90496 0xd546a481310182 0x1bd438c876d101a)))) (q (q (q (w 0x1a64405894b102e 0x1a008c69f000e 0xc0908011002e 0x600280810002) (w 0x1fda001c2fb000d 0x23c446b88c5005e 0x40018657000e 0x23cc001801e8023)) (q (w 0x4a001c0010022 0x484476800705f6 0xe00080050006 0x1b9c22b82910c91) (w 0x1d3c3a68dc30ff6 0x10043c98041010e 0x167433f84e307f6 0x76434f8d4b16ce))) (q (q (w 0x20344a986f50256 0x252c40b871912e2 0xc00386991016 0x1162000c0810002) (w 0x138473884f9025e 0x1ca001c4670b2a 0xc2af80ed0922 0x79c31187950f5e)) (q (w 0x2e2c5228e2906d6 0xebc34f815315d2 0x252c40b86f50f12 0x20344a9880b12e2) (w 0x4609080070d32 0x65c47781cd1849 0x20fc16680b101b6 0x1f3458581df1b66)))))) (q (q (q (q (q (w 0x21dc46288e91a6e 0x1e24478888f11e6 0x4cc008880b1296 0x11fc40b876d192e) (w 0x1a644068953148a 0x1c00a83af15d2 0x1f44001855e8037 0x14dc01f874f0f2e)) (q (w 0x252c37a80150036 0x1e24405897102a6 0x254c522847f102e 0xebc5748699101a) (w 0x3b40684003800e 0x19fc6e28aee8037 0x6c01f83671a6a 0x252c37a8d3707d6))) (q (q (w 0x202c4b881530d3e 0x291423f88170f12 0x2ba434c880d12a6 0xa00dc007075e) (w 0x4008801b00f2 0x36ca001c081000a 0x39c449c8169063e 0x3940c387cd0b2a)) (q (w 0x252c40b86f50f12 0x11fc405817712e2 0x1a644068953148a 0x1c00a83af15d2) (w 0xfc3058d9e8037 0x25c415986f50a6e 0x291423f880b102e 0x2ba434c880d12a6)))) (q (q (q (w 0x23b200fc007075e 0xc008801f0036 0xe0408001000a 0x254c2cc859f030d) (w 0x322c1fb8783177a 0x39407683af041e 0x28c423840118d3e 0x2e947598ad10896)) (q (w 0x21dc47485a90a1e 0x35c47588f1111e 0x400280810022 0x6e07280ed0006) (w 0x174c36a84c91941 0x143c49982370ae2 0x223c43b88e90b52 0x1c34b801111d6))) (q (q (w 0x106400280810d52 0x6c2f880e50002 0x14476800301da 0xebc0e180068023) (w 0x17b40a980728037 0x29c40d897106da 0x202c01f87890dea 0x1a642488817101a)) (q (w 0x392200fc007075e 0x231436a8a3d09aa 0x16a416d85710ba6 0x23a42878933046e) (w 0x6c475888f10ee 0x106435480070d2e 0xc03c801f075e 0x23b404080010022))))) (q (q (q (q (w 0xc640034001800a 0x792002c0010007 0xdb40a982610c32 0xfc3c486f512e2) (w 0x155c40b880d1016 0x1c07686990612 0xa9c1bc4011875e 0x5a00dc76d00d6)) (q (w 0x1d7a00fc0070c32 0xfc2468e730036 0x205c37a876d01da 0x4400f80070d32) (w 0x42db800511d2 0xfc0ac40058102 0x186440680ed0a9e 0x23b400188e90c2e))) (q (q (w 0x20400380050d32 0x23aa000c85b0002 0xcdc002c0010146 0x5342304011800e) (w 0x87c05184ad033a 0x7e000801b80de 0x300c44c83f70909 0x2124238827111ae)) (q (w 0x145c0b580cb0de2 0x2454485892502a2 0x40038011003e 0x7c3458928804f) (w 0x1a008c0270022 0x142f5401f8fee 0x1600380110cae 0x334a008c5890d31)))) (q (q (q (w 0x84c2574027835e 0xa468c88d68053 0x347c0008027107e 0x1422013c8ef000e) (w 0x9c16e814509ba 0x223c1ff841505da 0x23dc00288c51806 0x145c2988e810d1a)) (q (w 0x9e00388eb0002 0x21dc033801111ad 0x347c000869f0fca 0x272a014c007118a) (w 0x1764336831b0406 0x133c319891d0b02 0xae42b984710156 0x1b1446b803107e2))) (q (q (w 0x23a401488f7004a 0x347c0008517004e 0x1c4758005118a 0x44003402791da) (w 0x1c01383368023 0xfdc601888e804f 0x1c00086991a6e 0x338c20b82ba8053)) (q (w 0xbe60181a70da2 0xa600080291186 0x26e4149859f0fe9 0x25c41fe83ff1276) (w 0x205c405888d0dea 0x4434c80511806 0x1c0df802f0d3e 0x177c0df80290002))))))) (q (q (q (q (q (q (w 0x3e403f888e8053 0x92440b876d1806 0x24043e988770d32 0x145c01488d10d22) (w 0x29d2014c001000e 0xf941c480431b62 0xf1c07884350596 0x20c3e9887d16da)) (q (w 0xff446e81a70d22 0x205c40585890eda 0x1a7c34c8051037e 0x401489171196) (w 0x1400388eb004e 0x1b042678ca68053 0x9246e6863d08e2 0x47c44386030de2))) (q (q (w 0x29ec6218c5504fa 0x202c3b686f512e2 0xfc41aa8699102e 0x1a2c47388d5120a) (w 0x27f40df8691005e 0xbe0008517000e 0x98c301863d0b8d 0x3cc53d804304fa)) (q (w 0x1e243b686f512e2 0x1a641f888171016 0x2344496802511c6 0x960038001005e) (w 0xa4012868b1235 0x23c4013800511d6 0x23140088020804b 0x1540c08876804f)))) (q (q (q (w 0x3446b88f704aa 0x23b434888e9004e 0x1400f88eb118a 0x160008025133a) (w 0x9cc15d827b05ad 0x2962012c1a70da2 0x407c8a2b00ea 0x2aec6bf8892804f)) (q (w 0x34dc46483e507ee 0xa648580010b12 0x6e2017c1810001 0x223c74082dd162a) (w 0x674049814d0286 0x428e83af118a 0x14476868d11ee 0x5d410989c68063))) (q (q (w 0x9d41fb831b035e 0x28ac0a480751122 0xc448085ab033a 0x23b400a84f70d2e) (w 0xc600380050002 0x447680c511ad 0xcc01288c28067 0x238a019c00111da)) (q (w 0x23b401988d1018a 0x3f404b40338002 0x16ac0d18abb033a 0x1a5c01880331202) (w 0x4476801509ee 0x23da018c007000a 0xb1a008c68d0022 0x9543688c81051e))))) (q (q (q (q (w 0x428e88d7111e 0x9601280008067 0x9447387e10065 0x1a3401888ed0022) (w 0x5447488f3000a 0x7c003800511da 0x23b400a88e90d22 0xcdc008c007000a)) (q (w 0x445028691000e 0x1447684f7000e 0x224c0a4819c8023 0x1c00088c90606) (w 0x5441288182803f 0xc674088c5004b 0x400f85130a62 0x201c7408024803f))) (q (q (w 0x7c00840258a26 0x26c462401f8be2 0x17c400886991016 0x231200fc007003e) (w 0x3541b3403384f2 0xde000816706ca 0x16c42181070341 0x144c28440398002)) (q (w 0x244401c8ab08077 0x1b0411585810076 0xbc417982fd0846 0x10c01b83a30056) (w 0x25c462980f31496 0x47c3c4876d0dea 0x1a6461f88171016 0x139c2f880110002)))) (q (q (q (w 0x7c1f8800706aa 0xfc400385f1098a 0x441f883ed003e 0x7e00f80070be2) (w 0x88c1d6839b03ed 0xfc41aa800102ce 0xe6289802e8057 0xee1aa8139006d)) (q (w 0x40b38d5112c5 0x74405894b0eda 0x1bd41aa836706ca 0x760038699102e) (w 0x10d421c81a70da5 0x744e683e50742 0x16dc34b80df1272 0x202c4b887df0b16))) (q (q (w 0x7600080070d32 0x7c27388d711ee 0xf634685f10022 0x231201fc01f11ad) (w 0x3f413a4041807a 0x40d38041033a 0x6641484041807e 0x4f4003887311a2)) (q (w 0x16dc34b80410da6 0x17c400880070d1a 0x2072020c03f007a 0x162c02081fb0066) (w 0x23dc01e85f10022 0x2c24449403d8d1a 0x1d416e8a2503fe 0x1060008107007a)))))) (q (q (q (q (q (w 0x402081c703e1 0x582020c03f034e 0x10e43d886d0a26 0x25c44a889cd0082) (w 0x4440b880b0eda 0x401f803d0be2 0xbe123802e8083 0x40cc80391125)) (q (w 0x1b4c4a889cd0086 0x1a64405804112e2 0x442db80070d2e 0xfc354803d0be2) (w 0x17c400883150002 0x23aa01cc69f000e 0xbf4531403f807a 0xe601c895a8083))) (q (q (w 0x9646d80251185 0xfc28980090061 0x7c01e8039004a 0x1ea446b40098002) (w 0x236a012c007003f 0x4434c80250052 0x240de80070be2 0x242f880110032)) (q (w 0x284c5444025800e 0x162c673801d173a 0x1aa44b8894b0022 0x202c34f83fd00a2) (w 0x2892014c0070d32 0x224c07c81410206 0x25444e6802906c2 0x941aa86a903f6)))) (q (q (q (w 0x25c440689530002 0x1a5c29186991016 0x17c400885b7000e 0x1f8c47540318012) (w 0xc447b823b01de 0x1db401280010cae 0x1c0048699102e 0x440c7801c8063)) (q (w 0x1aa401280070be2 0xd840cc88928073 0x1aa44a886d30072 0x25c401283550d2e) (w 0x442db86991016 0xc400380090be2 0x4400c8009037a 0x9600380090be2))) (q (q (w 0x202a018cd3b118d 0x1c01286990066 0x962f880110b16 0x252c05f80451279) (w 0x774406880b1342 0xce2c580070d32 0x2400c802511d5 0x2600385f10022)) (q (w 0x2312012c0070352 0xc0c003401d803a 0x235c3d480308073 0xebc01d4031800e) (w 0x235c00a8c430172 0x1db401888ed0b56 0x20344a988170dea 0xc600380250d32))))) (q (q (q (q (w 0xa401dc1ad1015 0x17ac46286570d32 0x1c2c5801d09b6 0x23b200ec6a90012) (w 0xc400e802981a6 0x760038025037a 0xc6467858911c1 0x35dc4a589710625)) (q (w 0x136c01d403d9016 0xcc071403b8d32 0xcc038403f91fe 0xdc401288d711d2) (w 0x940038029003a 0x42014c025037a 0xdc40128009007e 0x944744011803a))) (q (q (w 0x44003858b0076 0xa4236801c804b 0x1c01288ed0022 0x4429480588023) (w 0x1c004801d0052 0x32b40ed8c428023 0x1db44b8853b0902 0x155c2a486450f12)) (q (w 0x28dc61788171016 0x1be41aa869900a2 0x40b3827f0d3e 0x761f883af000e) (w 0x4dc008c01111d5 0x182c53f88f6804b 0x4427b8025000a 0x20a401b4025800e)))) (q (q (q (w 0xa242fa82bd1372 0xa61f88355075e 0xac01480310d31 0x40b3827f1966) (w 0x1c004801109ee 0x744744029804a 0x1400483370d22 0xa400884f7000e)) (q (w 0x7646b88c5004a 0xa6008802f0001 0x64289816110da 0x254c4b881fb12a2) (w 0x44003880d1016 0x7401286990002 0x1a447b4025800e 0x264474402b8832))) (q (q (w 0x21dc12a86d10fca 0xa430788f311da 0x13dc0038005133a 0xac34f80010022) (w 0x16462801d004a 0x6428181d30709 0x140a880070012 0x300200cc0110002)) (q (w 0x400281510012 0x92401340098022 0x400c899d11da 0x76002801109ee) (w 0x1a00cc01911d9 0x35f444740258fd2 0x235c43b8009004a 0x7400080050032))))))))) (q (q (q (q (q (q (q (w 0x428b8018803b 0x35c200ec01d0022 0x4400082550012 0x6428b801d000a) (w 0x1ec002c0010022 0x40a8851702fe 0x1a2c18e88f68013 0x184430c87b1118a)) (q (w 0x22008c005000e 0xce42ba8a530092 0x133c01288770492 0x23b4378868b08e2) (w 0x40a8888f0072 0x1ec46148a7313fa 0x4400280071682 0x1ec429e80208013))) (q (q (w 0x46003800511d2 0xc640088c0311d9 0x400380050012 0x144c008899c8013) (w 0x235c27b80010012 0xe00180048013 0xf94239805d08f1 0xff43ee8a751b3e)) (q (w 0x20540da876d12a6 0x52c40b880d1016 0x1a64028863705c6 0x1f542a782ef111e) (w 0x21dc03388ed03ba 0x27f430b86190fca 0x1ec434588f70d3e 0x40048a731682)))) (q (q (q (w 0x1c002800311d2 0x223c1d0810e8023 0x231400b81dd00a6 0x1a7c00188e90022) (w 0x29cc3d8868b11ee 0x400484190c32 0x23b2000c007000a 0x20344058d13077e)) (q (w 0x136c00a81170d3e 0x6f447588e90d32 0xc00286110c32 0x15b4000c001000e) (w 0x1600089ea8007 0x4753400791ea 0x4016885a8013 0x5e00081128023))) (q (q (w 0x20344a980890489 0x1f7440589711296 0x660988699102a 0x1b5c2a78429185d) (w 0x235a00ec5b711ee 0x236a010c001005a 0x96000885f005a 0x9e3d0854f0441)) (q (w 0xcc2014c0011d41 0x2da414580630c7e 0x47439f86e10eae 0x341c5d08bc9178e) (w 0xf0c1c78b9d0b8e 0x4168854f0a9a 0x25ac3ab83308057 0xaac0598e1910aa))))) (q (q (q (q (w 0xac71785c50b1e 0x39c19082d1025a 0x2ddc100842116de 0x1e2411483f113b2) (w 0x268440b87190eda 0x1f744058971101a 0xf62015c699102a 0xbe000869f0262)) (q (w 0x17dc1fa835f0d01 0x32ec06e88ad0766 0x2a4575807116d6 0x136c114869f0b16) (w 0x419140318002 0xde000833c8067 0xdd201cc00106dd 0x41af403b8002))) (q (q (w 0x10e00083c2807f 0xf12022c00103f1 0x41ee40478002 0x12e0008bd88093) (w 0x3562027c001089d 0x406640518002 0x15e000810480ab 0x107a02dc0010389)) (q (w 0x41f0405d8002 0x196000828480bf 0x6ca016c0010059 0x401a40678002) (w 0x1a6000819e806b 0xbfa035c00105cd 0x10436e40018002 0x1afc6178481093a)))) (q (q (q (w 0x2be44a140418d3e 0x3600688f680db 0x186124806100d5 0x10a035c0051255) (w 0x10e2c9850117f2 0x2212037c0ff11d1 0x1c606b80570ff2 0x224a039cead11c9)) (q (w 0x1d6464890f0b82 0x8c4033828d02f9 0x52c024803b00ae 0x15e00188e88093) (w 0x364198806302e5 0x1b9409687650ea6 0xb441d2830d0e92 0x25c44ec84211706))) (q (q (w 0x202c3c4876d0e32 0x1fda031c3f1102e 0x2447740778012 0x126024887680f3) (w 0x19bc10181b102f9 0x18f42e280d70072 0x1eac30f847d0742 0x1ab45748c2f0972)) (q (w 0x7434f854f1a62 0x205c3b688f70dae 0x1f7440689531342 0x202c4b88303102a) (w 0x761f880570d32 0x65435e8443127d 0xec41d2858f0186 0x2fe430589c70b8a)))))) (q (q (q (q (q (w 0x1e42a882231476 0x20344d0801d0092 0x52c41588150fba 0x25c418183f1111e) (w 0x1a6440b87891016 0x216c0048d1f00ae 0x23b446280090f62 0xac462401d80ee)) (q (w 0x744768009008a 0x7646b88f500ae 0x12c5e480650dc1 0x1a7c574894105b2) (w 0x254c40b876d01ce 0x1a6440689a117da 0xac0258b6e8057 0x39c34f8ae905b2))) (q (q (w 0x20344a988170eda 0x28c19b402b8d32 0x196004885b0093 0x19603280090f61) (w 0xe0c0078033081d 0x1de0af815d0076 0x322c5cb82d10085 0xd4596888f14d2)) (q (w 0x202c4b888170f12 0x10e34c88150fba 0x10e0218593111d 0x16fc2e2858f0555) (w 0xe8401c85a301ae 0x103c21080690052 0x57403b838307ca 0x1c644d087dd0086)))) (q (q (q (w 0x205c40688150f12 0x139c03280450d32 0x2400e803500ae 0x23ac47a88d711da) (w 0x16c11a8c78803b 0x1962e0888e8087 0x1a436981a70085 0x5e00b805b01d6)) (q (w 0x1a403380ad001d 0x24022406782be 0x1f642f38adc80ef 0x7203dc5bf12ae) (w 0x12c49c407d8022 0x153c029802b05b2 0x25c440689530d3e 0x21fa015c6991016))) (q (q (w 0x23da025c00901ce 0x35c0ad806d104a 0xcc1f28039001e 0x69c021843500d2) (w 0x8d401d81990da6 0x139c016852b00b6 0x12c073802a801f 0xdc420c800f05d2)) (q (w 0x202c4b8880d1342 0x1f401480650d32 0x142007c01d00ae 0xf7c5e289570802) (w 0x222c34f82110b26 0xe2019c8d50b42 0xcc0af806700ba 0xce20c81b700b6))))) (q (q (q (q (w 0x1a7c108859300f5 0x233442b88d51116 0x139c2d1802d0046 0x15446640238012) (w 0x8c32b86130073 0x2400884e70066 0x2dcc46240238052 0x7402b800f0046)) (q (w 0x22a007c07711da 0x187c3138671196e 0x243435682d9034e 0x15545d08b750972) (w 0x21ec10e87470c26 0x11448880170d3e 0x254c483837100ea 0x1f744058971101a))) (q (q (w 0x944848699102a 0x2400e8419001e 0x1b1c59440178052 0x21ec015819911ee) (w 0x1d400b88f901ce 0x241c022890906e2 0x7420c800f004a 0x159c48440178012)) (q (w 0x3c00e80171192 0x3e00288f50012 0x2449080b511bd 0x1a641f8803c802f) (w 0x162c27b890303da 0x23dc3d0868d001e 0x1ea447a401d801e 0x17c40394023801e)))) (q (q (q (w 0x7600e80230012 0x240c0f68ea911fd 0x74346800f09ee 0x7600787a111ee) (w 0x74007801f11e9 0x7e01488f6803b 0x3fa011c60b00f1 0x962c588ff0fb6)) (q (w 0x9413c87d700dd 0xc462858b006a 0x1e8a011c8d70046 0x1f643238629007e) (w 0x32e45b58c07018e 0x153c05480ff1976 0x176c001890309b6 0xd4490869f0b16))) (q (q (w 0x9600488e511a6 0x234c012801b124d 0x3c00f802310d2 0x256c4af401b803a) (w 0x3142011c0090f42 0x134011805904f2 0x7447a858b09ee 0x15143d34023801e)) (q (w 0x2e8467b85c303a2 0x254c4b887dd08f2 0x1a64406880b102a 0x1a7c007858b0452) (w 0x96011801b11ae 0xc43eb8279124d 0xc481854f165a 0x9447288d30452))))))) (q (q (q (q (q (w 0x162c00e801b0046 0x3d200dc005001e 0x1e844ad88f7012a 0x24007801b09ee) (w 0x1c14187809e803b 0x1f7423c880b12e2 0x20344a9869f102a 0x2312011c58b0d32)) (q (w 0x3c3d48023006a 0x221411881928047 0x1c8450e88d3113a 0x136c2a7802700e2) (w 0x13dc011890310d2 0x9634f800f0b16 0x301c5b587071b65 0x136c2a783db0152))) (q (q (w 0x9449089030452 0x7400188d70046 0x2400d800f0b16 0xef46c0401b800a) (w 0x2dac5ee80c90716 0x15540f98c1d12b2 0x7634f858b043a 0x8e00181bb001d)) (q (w 0x240c00e854f005d 0x2409880191242 0x38fc10e810a8033 0x2cd45e6401d910a) (w 0x7402d823515be 0x240c086889d0816 0x642da892b11a6 0x162c00180230022)))) (q (q (q (w 0x6c0168419001e 0x240a008c01b0f0a 0x1e84008895b096a 0x240a00cc009001e) (w 0x5a00dc8d90f52 0x32e200bc01b022a 0x239448188d3006a 0x32ec32c8cb88037)) (q (w 0x237c47e88cd006a 0x7600480170b16 0x7431086130035 0x162c00c8003002e) (w 0x440058011001e 0x2401c89208017 0x243d084b4802f 0x6434189028033))) (q (q (w 0x4400787a111ee 0x339413540198006 0x2074309897110d2 0x1064000814f1722) (w 0x600486a9005a 0x24490844511f9 0x6c08a88e88037 0x424722401b8b16)) (q (w 0x240c46988851972 0x5c310861317ea 0x195c2c586d30036 0x64000869f0d52) (w 0x3c008800b0006 0x18a000c8ed000a 0x344c0f0400b8436 0x292c1bd81690cfe))))) (q (q (q (q (w 0x16dc19082fd138e 0x268440b876d0002 0x26f424e83f1101a 0x1a6440589710df6) (w 0x2c8c146400f8d3e 0x8f40a58047030a 0x15dc04840118a2e 0x13c0308876802f)) (q (w 0x145c474888f14aa 0x2312008c0010022 0xc00880090092 0x1e430b88eb003e) (w 0xe010800710b6 0x4601b8e85086d 0x81a001c00310b5 0xc44788170f12))) (q (q (w 0x23dc00b88768033 0xc000800b0032 0x2e03c86170d32 0x119c2c183a703dd) (w 0x25c40078d470082 0x1e243b689531282 0x30bc40b880d1016 0xc00085b70d32)) (q (w 0x15c34f83f100f2 0x2e03c800b0c16 0xfa46a384fd1271 0xfdc5b18c2f05ee) (w 0x205c3c4869f041e 0x202c4b8880d12a6 0x574447400f8d32 0xcdc55d8385001e)))) (q (q (q (w 0x7c3058617118a 0x2400180790016 0x2e2db800c8007 0x18f4005820b111d) (w 0x17c0d380110c76 0x446b86d10486 0x1e430b800906e2 0x400180130006)) (q (w 0xe0048d1f11d6 0x23ac000837d11ea 0x15a001c00300d6 0x1c0018001002a) (w 0x1447a80090fee 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h44 h52 h58 h59 h63 h64 h92 h100 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2693017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,(R u1 Z3 1),(R u1 Z3 1)⟩,Z775,(R u63 Z1573 63),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R Z193 u100 100),Z3954,(R Z193 u100 100),(R Z193 u100 100)⟩,Z944,(R u37 Z1915 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z492,Z4120,Z492,Z492⟩,(R u21 Z1144 21),Z2205,Z3399⟩,⟨(R Z614 u92 92),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2382,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,Z792,(R (R Z1629 u28 28) u64 64),Z2764⟩,⟨⟨Z333,Z4019,Z333,Z333⟩,(R Z985 u81 81),(R u37 Z1974 37),(R u57 Z3111 57)⟩,⟨⟨Z513,Z4145,Z513,Z513⟩,Z1190,Z2268,Z3447⟩,⟨Z651,Z1500,Z2404,Z3668⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3907,(R u1 Z101 1),(R u1 Z101 1)⟩,Z812,Z1712,(R u63 Z2814 63)⟩,⟨⟨Z403,Z4047,Z403,Z403⟩,(R u21 Z1050 21),Z2026,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z539,Z1220,Z2329,Z3505⟩,⟨Z697,Z1524,(R Z2459 u64 64),Z3718⟩⟩,⟨⟨⟨Z149,Z3931,Z149,Z149⟩,Z898,(R (R Z1813 u97 97) u100 100),(R Z2883 u64 64)⟩,⟨⟨Z469,Z4072,Z469,Z469⟩,(R u85 Z1106 85),(R u57 Z2076 57),Z3321⟩,⟨Z559,Z1288,Z2354,Z3569⟩,⟨Z731,Z1548,(R u52 Z2542 52),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,Z780,Z1584,(R u52 Z2648 52)⟩,⟨⟨Z284,Z3963,Z284,Z284⟩,Z956,(R u101 Z1940 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z499,Z4125,Z499,Z499⟩,(R u85 Z1158 85),(R (R Z2219 u105 105) u123 123),Z3422⟩,⟨Z618,Z1447,Z2387,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,Z796,Z1636,Z2771⟩,⟨⟨Z344,Z4025,Z344,Z344⟩,(R u52 Z1005 52),(R u101 Z1987 101),Z3158⟩,⟨⟨Z518,Z4152,Z518,Z518⟩,Z1199,(R Z2274 u100 100),Z3460⟩,⟨Z660,Z1507,Z2415,Z3690⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3911,(R u65 Z115 65),(R u65 Z115 65)⟩,Z816,(R (R Z1735 u33 33) u36 36),(R Z2829 u53 53)⟩,⟨⟨(R u1 Z415 1),Z4055,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1066 85),Z2045,Z3306⟩,⟨Z544,Z1224,Z2335,Z3521⟩,⟨Z706,Z1530,Z2473,Z3735⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3937,(R Z164 u36 36),(R Z164 u36 36)⟩,Z920,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2895⟩,⟨⟨Z473,(R (R Z4103 u36 36) u100 100),Z473,Z473⟩,(R u85 Z1110 85),Z2124,Z3327⟩,⟨Z566,(R (R Z1312 u28 28) u58 58),Z2362,Z3575⟩,⟨Z749,Z1556,(R u52 Z2554 52),Z3774⟩⟩⟩,⟨⟨⟨⟨Z35,Z3861,Z35,Z35⟩,Z784,Z1596,(R u52 Z2656 52)⟩,⟨⟨Z291,Z3970,Z291,Z291⟩,Z970,(R u37 Z1959 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z503,Z4131,Z503,Z503⟩,(R u85 Z1168 85),Z2252,Z3432⟩,⟨(R Z640 u5 5),(R u21 Z1458 21),Z2391,Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,Z804,Z1647,Z2792⟩,⟨⟨Z353,Z4031,Z353,Z353⟩,Z1027,(R u101 Z1998 101),(R (R Z3181 u58 58) u64 64)⟩,⟨Z522,Z1205,(R u37 Z2287 37),Z3488⟩,⟨(R Z668 u69 69),Z1514,(R Z2429 u127 127),Z3701⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3919,(R u65 Z126 65),(R u65 Z126 65)⟩,Z820,(R (R Z1761 u97 97) u100 100),Z2851⟩,⟨⟨(R u65 Z437 65),Z4061,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1078 21),Z2052,Z3310⟩,⟨Z548,Z1228,Z2342,Z3540⟩,⟨Z720,Z1538,Z2483,Z3749⟩⟩,⟨⟨⟨Z178,Z3944,Z178,Z178⟩,Z924,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2908 u116 116)⟩,⟨⟨Z478,(R (R Z4107 u36 36) u100 100),Z478,Z478⟩,Z1129,(R (R Z2141 u44 44) u58 58),Z3337⟩,⟨(R (R Z590 u28 28) u44 44),Z1341,Z2368,Z3591⟩,⟨Z761,(R u63 Z1560 63),Z2594,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,Z788,Z1606,(R u52 Z2665 52)⟩,⟨⟨Z308,Z3974,Z308,Z308⟩,Z980,(R u37 Z1970 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z509,Z4138,Z509,Z509⟩,Z1180,Z2259,Z3439⟩,⟨Z645,(R u85 Z1475 85),(R u63 Z2398 63),Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3897,(R u1 Z90 1),(R u1 Z90 1)⟩,Z808,(R Z1655 u92 92),(R Z2802 u117 117)⟩,⟨⟨Z378,Z4041,Z378,Z378⟩,(R (R Z1040 u92 92) u116 116),Z2011,(R Z3208 u125 125)⟩,⟨Z532,Z1216,(R u101 Z2304 101),Z3496⟩,⟨Z678,Z1518,Z2439,Z3710⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3925,(R u65 Z130 65),(R u65 Z130 65)⟩,Z824,(R (R Z1788 u33 33) u36 36),(R u52 Z2860 52)⟩,⟨⟨Z460,Z4068,Z460,Z460⟩,(R u21 Z1085 21),(R Z2060 u100 100),(R Z3314 u127 127)⟩,⟨Z555,(R u57 Z1245 57),Z2347,Z3557⟩,⟨Z724,Z1542,Z2487,Z3759⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3950,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z932 u81 81),(R u37 Z1908 37),(R u57 Z2925 57)⟩,⟨⟨Z486,Z4114,Z486,Z486⟩,(R u21 Z1140 21),(R (R Z2191 u44 44) u59 59),Z3351⟩,⟨Z606,(R (R Z1365 u28 28) u59 59),Z2373,Z3608⟩,⟨Z771,(R u63 Z1566 63),Z2607,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R u1 Z5 1),(R u1 Z5 1)⟩,Z777,Z1574,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z247,Z3957,Z247,Z247⟩,Z945,(R u101 Z1932 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z496,Z4121,Z496,Z496⟩,Z1154,Z2214,Z3408⟩,⟨(R Z615 u92 92),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2383,Z3615⟩⟩,⟨⟨⟨Z61,Z3876,Z61,Z61⟩,Z793,(R (R Z1631 u28 28) u64 64),Z2767⟩,⟨⟨Z334,(R (R Z4022 u36 36) u100 100),Z334,Z334⟩,Z989,Z1983,(R u57 Z3112 57)⟩,⟨⟨Z515,Z4146,Z515,Z515⟩,Z1191,(R Z2270 u100 100),Z3449⟩,⟨Z654,Z1501,Z2409,Z3670⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3908,(R u1 Z102 1),(R u1 Z102 1)⟩,Z813,Z1729,(R u63 Z2815 63)⟩,⟨⟨Z404,Z4050,Z404,Z404⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2031,Z3301⟩,⟨Z541,Z1221,Z2330,Z3515⟩,⟨Z700,Z1525,(R (R Z2460 u44 44) u64 64),Z3719⟩⟩,⟨⟨⟨Z152,Z3932,Z152,Z152⟩,Z901,(R (R Z1814 u97 97) u100 100),Z2888⟩,⟨⟨Z470,Z4075,Z470,Z470⟩,(R u85 Z1107 85),(R u57 Z2080 57),Z3322⟩,⟨Z560,Z1294,Z2356,Z3570⟩,⟨Z736,Z1551,(R u52 Z2544 52),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,Z781,Z1585,(R u52 Z2649 52)⟩,⟨⟨Z287,Z3965,Z287,Z287⟩,(R Z959 u17 17),(R u101 Z1941 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z500,Z4126,Z500,Z500⟩,(R u85 Z1159 85),(R (R Z2220 u105 105) u123 123),Z3424⟩,⟨Z621,(R u21 Z1449 21),(R u63 Z2388 63),Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,Z797,Z1640,(R Z2776 u53 53)⟩,⟨⟨Z346,Z4026,Z346,Z346⟩,(R Z1010 u28 28),(R u101 Z1995 101),Z3178⟩,⟨⟨Z519,Z4162,Z519,Z519⟩,Z1200,(R Z2275 u100 100),Z3467⟩,⟨Z663,Z1511,Z2417,Z3691⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3914,(R u65 Z116 65),(R u65 Z116 65)⟩,Z817,Z1756,Z2838⟩,⟨⟨(R u1 Z420 1),Z4056,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2046,Z3307⟩,⟨Z545,Z1225,Z2339,Z3522⟩,⟨Z708,Z1532,Z2474,Z3737⟩⟩,⟨⟨⟨Z172,Z3938,Z172,Z172⟩,Z921,(R u101 Z1889 101),Z2901⟩,⟨⟨Z474,(R (R Z4104 u36 36) u100 100),Z474,Z474⟩,(R u85 Z1111 85),Z2135,Z3328⟩,⟨Z570,(R Z1313 u58 58),Z2365,Z3578⟩,⟨Z751,(R u63 Z1557 63),(R u52 Z2557 52),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,Z785,(R Z1601 u127 127),(R u52 Z2658 52)⟩,⟨⟨(R Z296 u69 69),Z3971,(R Z296 u69 69),(R Z296 u69 69)⟩,Z971,(R u37 Z1960 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z504,Z4133,Z504,Z504⟩,(R u85 Z1169 85),Z2253,Z3433⟩,⟨(R Z642 u5 5),(R u21 Z1461 21),(R u63 Z2392 63),Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,Z805,Z1648,Z2793⟩,⟨⟨Z372,Z4034,Z372,Z372⟩,(R Z1036 u92 92),(R u101 Z1999 101),(R Z3182 u64 64)⟩,⟨Z528,Z1213,(R u37 Z2291 37),Z3489⟩,⟨(R Z669 u69 69),Z1515,(R Z2432 u127 127),Z3703⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3922,(R u65 Z127 65),(R u65 Z127 65)⟩,Z821,Z1765,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R u65 Z443 65),Z4062,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1080 21),Z2053,(R Z3311 u127 127)⟩,⟨Z550,Z1231,Z2343,Z3545⟩,⟨Z721,Z1539,Z2484,Z3752⟩⟩,⟨⟨⟨Z179,Z3945,Z179,Z179⟩,Z925,Z1905,(R Z2910 u116 116)⟩,⟨⟨Z479,(R (R Z4110 u36 36) u100 100),Z479,Z479⟩,(R u21 Z1130 21),(R (R Z2143 u44 44) u58 58),Z3338⟩,⟨(R (R Z591 u28 28) u44 44),Z1355,Z2369,Z3596⟩,⟨Z763,Z1561,(R u52 Z2600 52),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,Z789,Z1609,(R u52 Z2669 52)⟩,⟨⟨Z309,Z3977,Z309,Z309⟩,Z981,(R u37 Z1971 37),(R u122 Z3090 122)⟩,⟨⟨Z510,Z4139,Z510,Z510⟩,Z1182,Z2261,Z3443⟩,⟨Z647,(R u85 Z1481 85),(R u63 Z2399 63),Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3900,(R u1 Z91 1),(R u1 Z91 1)⟩,Z809,Z1656,(R Z2804 u117 117)⟩,⟨⟨Z400,Z4042,Z400,Z400⟩,(R (R Z1041 u92 92) u116 116),Z2019,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z533,Z1217,(R u101 Z2311 101),Z3498⟩,⟨Z684,Z1519,Z2450,Z3713⟩⟩,⟨⟨⟨Z139,(R (R Z3928 u36 36) u100 100),Z139,Z139⟩,Z883,Z1808,Z2862⟩,⟨⟨Z462,Z4069,Z462,Z462⟩,(R u21 Z1086 21),(R u57 Z2067 57),Z3317⟩,⟨Z556,(R u57 Z1248 57),Z2348,Z3563⟩,⟨Z725,Z1543,(R u57 Z2490 57),Z3760⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3951,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z934 u81 81),(R u37 Z1910 37),(R u57 Z2926 57)⟩,⟨⟨Z488,Z4115,Z488,Z488⟩,(R u21 Z1141 21),(R (R Z2193 u44 44) u59 59),Z3359⟩,⟨Z609,(R (R Z1366 u28 28) u59 59),Z2374,Z3611⟩,⟨Z772,(R u63 Z1569 63),Z2610,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3840,(R u1 Z9 1),(R u1 Z9 1)⟩,Z778,Z1580,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z261,Z3958,Z261,Z261⟩,Z953,(R u101 Z1934 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z497,Z4122,Z497,Z497⟩,(R u85 Z1156 85),(R (R Z2217 u105 105) u123 123),Z3412⟩,⟨(R Z616 u92 92),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u63 Z2385 63),Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,Z794,(R (R Z1632 u28 28) u64 64),Z2768⟩,⟨⟨Z335,Z4023,Z335,Z335⟩,Z990,(R u101 Z1985 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z516,Z4150,Z516,Z516⟩,Z1193,(R Z2271 u100 100),Z3456⟩,⟨Z656,Z1503,Z2412,Z3680⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3909,(R u1 Z103 1),(R u1 Z103 1)⟩,Z814,Z1730,(R u63 Z2823 63)⟩,⟨⟨Z405,(R (R Z4053 u36 36) u100 100),Z405,Z405⟩,(R u85 Z1060 85),(R Z2032 u36 36),Z3304⟩,⟨Z542,Z1222,Z2332,Z3517⟩,⟨Z702,Z1527,(R (R Z2461 u44 44) u64 64),Z3722⟩⟩,⟨⟨⟨Z155,Z3933,Z155,Z155⟩,Z903,(R u37 Z1875 37),Z2889⟩,⟨⟨Z471,Z4076,Z471,Z471⟩,(R u85 Z1108 85),(R Z2086 u33 33),Z3323⟩,⟨Z562,(R (R Z1310 u28 28) u58 58),Z2358,Z3572⟩,⟨Z747,Z1553,(R u52 Z2545 52),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,Z782,Z1587,(R u52 Z2651 52)⟩,⟨⟨Z288,Z3966,Z288,Z288⟩,Z967,Z1957,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z501,Z4129,Z501,Z501⟩,(R u85 Z1166 85),(R (R Z2222 u105 105) u123 123),Z3427⟩,⟨Z622,(R u21 Z1452 21),Z2389,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,Z800,Z1641,Z2790⟩,⟨⟨(R Z349 u69 69),Z4027,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1018,(R u101 Z1996 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z520,Z4163,Z520,Z520⟩,Z1202,(R u37 Z2278 37),Z3470⟩,⟨(R Z665 u69 69),Z1512,Z2421,Z3694⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3915,(R u65 Z117 65),(R u65 Z117 65)⟩,Z818,(R (R Z1759 u97 97) u100 100),Z2839⟩,⟨⟨Z429,Z4057,Z429,Z429⟩,Z1076,Z2047,Z3308⟩,⟨Z546,Z1226,Z2340,Z3524⟩,⟨Z718,Z1536,Z2478,Z3742⟩⟩,⟨⟨⟨Z173,Z3940,Z173,Z173⟩,Z922,(R u101 Z1891 101),(R Z2906 u116 116)⟩,⟨⟨Z475,(R (R Z4105 u36 36) u100 100),Z475,Z475⟩,(R u85 Z1112 85),(R (R Z2138 u44 44) u58 58),Z3331⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1314 u28 28) u58 58),Z2366,Z3579⟩,⟨Z757,Z1558,Z2560,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,Z786,(R Z1603 u127 127),(R u52 Z2660 52)⟩,⟨⟨(R Z297 u69 69),Z3972,(R Z297 u69 69),(R Z297 u69 69)⟩,Z972,(R u37 Z1961 37),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z507,Z4134,Z507,Z507⟩,(R u85 Z1170 85),Z2255,Z3434⟩,⟨(R Z643 u5 5),(R u21 Z1467 21),(R u63 Z2394 63),Z3649⟩⟩,⟨⟨⟨Z87,Z3895,Z87,Z87⟩,Z806,(R Z1653 u92 92),Z2794⟩,⟨⟨Z375,(R (R Z4038 u36 36) u100 100),Z375,Z375⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z2000 101),(R Z3183 u58 58)⟩,⟨Z530,Z1214,(R u37 Z2296 37),Z3491⟩,⟨(R Z670 u69 69),Z1516,(R Z2434 u127 127),Z3707⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3923,(R u65 Z128 65),(R u65 Z128 65)⟩,Z822,Z1782,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4063,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u21 Z1081 21),Z2057,(R Z3312 u127 127)⟩,⟨Z551,(R u57 Z1239 57),Z2345,Z3546⟩,⟨Z722,Z1540,Z2485,Z3756⟩⟩,⟨⟨⟨Z181,Z3946,Z181,Z181⟩,Z926,(R u37 Z1906 37),(R Z2911 u116 116)⟩,⟨⟨Z480,(R (R Z4111 u36 36) u100 100),Z480,Z480⟩,(R u21 Z1131 21),(R Z2165 u105 105),Z3339⟩,⟨Z596,(R (R Z1363 u28 28) u59 59),Z2370,Z3598⟩,⟨Z765,(R u63 Z1562 63),(R u52 Z2601 52),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,Z790,Z1620,(R u52 (R Z2670 u36 36) 52)⟩,⟨⟨(R Z326 u5 5),Z3978,(R Z326 u5 5),(R Z326 u5 5)⟩,Z982,(R u37 Z1972 37),(R (R (R Z3103 u92 92) u116 116) u123 123)⟩,⟨⟨Z511,Z4141,Z511,Z511⟩,Z1187,Z2262,Z3445⟩,⟨Z648,(R u85 Z1487 85),(R u63 Z2401 63),Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3902,(R u1 Z92 1),(R u1 Z92 1)⟩,Z810,(R Z1657 u92 92),Z2806⟩,⟨⟨Z401,Z4043,Z401,Z401⟩,(R u21 Z1044 21),Z2020,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z534,Z1218,(R u101 Z2317 101),Z3500⟩,⟨Z694,Z1520,(R (R Z2456 u44 44) u64 64),Z3715⟩⟩,⟨⟨⟨Z141,Z3929,Z141,Z141⟩,Z894,Z1811,Z2863⟩,⟨⟨Z463,Z4070,Z463,Z463⟩,(R u85 Z1103 85),(R u57 Z2070 57),Z3318⟩,⟨Z557,(R u57 Z1251 57),Z2349,Z3564⟩,⟨Z727,Z1545,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3762⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3952,(R Z191 u100 100),(R Z191 u100 100)⟩,Z936,(R u37 Z1911 37),(R u57 Z2927 57)⟩,⟨⟨Z489,Z4116,Z489,Z489⟩,(R u21 Z1142 21),(R (R Z2194 u44 44) u59 59),Z3375⟩,⟨(R Z612 u92 92),Z1384,Z2375,Z3612⟩,⟨Z773,(R u63 Z1571 63),Z2613,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3841,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z779,Z1582,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R Z270 u5 5),Z3959,(R Z270 u5 5),(R Z270 u5 5)⟩,Z954,(R u101 Z1938 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z498,Z4124,Z498,Z498⟩,(R u85 Z1157 85),(R Z2218 u105 105),Z3420⟩,⟨(R Z617 u92 92),(R (R Z1393 u89 89) u123 123),Z2386,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,Z795,Z1635,Z2770⟩,⟨⟨Z343,Z4024,Z343,Z343⟩,Z992,(R u101 Z1986 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z517,Z4151,Z517,Z517⟩,Z1196,(R Z2273 u100 100),Z3458⟩,⟨Z657,Z1504,Z2413,Z3689⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3910,(R u1 Z104 1),(R u1 Z104 1)⟩,Z815,Z1732,(R u63 Z2824 63)⟩,⟨⟨(R u1 Z408 1),Z4054,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1062 85),(R Z2034 u36 36),Z3305⟩,⟨Z543,Z1223,Z2333,Z3519⟩,⟨Z705,Z1529,Z2468,Z3724⟩⟩,⟨⟨⟨Z158,Z3936,Z158,Z158⟩,(R Z906 u17 17),(R u37 Z1879 37),Z2894⟩,⟨⟨Z472,Z4077,Z472,Z472⟩,(R u85 Z1109 85),Z2117,Z3325⟩,⟨Z565,(R (R Z1311 u28 28) u58 58),Z2359,Z3574⟩,⟨Z748,Z1554,(R u52 Z2553 52),Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3860,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z783,Z1591,(R u52 Z2652 52)⟩,⟨⟨Z290,(R (R Z3969 u36 36) u100 100),Z290,Z290⟩,Z969,Z1958,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z502,Z4130,Z502,Z502⟩,(R u85 Z1167 85),Z2250,Z3430⟩,⟨(R Z639 u5 5),(R u21 Z1456 21),(R u63 Z2390 63),Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,Z801,Z1646,Z2791⟩,⟨⟨(R Z352 u69 69),Z4030,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1021,(R u101 Z1997 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z521,Z4165,Z521,Z521⟩,Z1204,(R u37 Z2281 37),Z3473⟩,⟨(R Z666 u69 69),Z1513,Z2426,Z3697⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3918,(R u65 Z118 65),(R u65 Z118 65)⟩,Z819,(R (R Z1760 u97 97) u100 100),Z2842⟩,⟨⟨(R u65 Z434 65),Z4058,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1077 21),Z2051,Z3309⟩,⟨Z547,Z1227,Z2341,Z3525⟩,⟨Z719,Z1537,Z2482,Z3747⟩⟩,⟨⟨⟨Z175,Z3943,Z175,Z175⟩,Z923,(R u101 Z1895 101),(R Z2907 u116 116)⟩,⟨⟨Z476,(R (R Z4106 u36 36) u100 100),Z476,Z476⟩,Z1128,(R (R Z2140 u44 44) u58 58),Z3333⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1335 u89 89) u92 92),Z2367,Z3589⟩,⟨Z760,Z1559,(R (R Z2590 u113 113) u116 116),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,Z787,(R Z1605 u127 127),(R u52 Z2662 52)⟩,⟨⟨(R Z298 u69 69),Z3973,(R Z298 u69 69),(R Z298 u69 69)⟩,Z979,(R u37 Z1969 37),Z3052⟩,⟨⟨Z508,Z4137,Z508,Z508⟩,(R u85 Z1171 85),Z2256,Z3437⟩,⟨(R Z644 u5 5),Z1470,Z2395,Z3651⟩⟩,⟨⟨⟨Z88,Z3896,Z88,Z88⟩,Z807,(R Z1654 u92 92),Z2797⟩,⟨⟨Z376,Z4040,Z376,Z376⟩,(R (R Z1039 u92 92) u116 116),Z2009,(R (R Z3184 u58 58) u64 64)⟩,⟨Z531,Z1215,Z2299,Z3495⟩,⟨Z671,Z1517,Z2435,Z3708⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3924,(R u65 Z129 65),(R u65 Z129 65)⟩,Z823,Z1785,Z2859⟩,⟨⟨Z459,(R (R Z4067 u36 36) u100 100),Z459,Z459⟩,(R u21 Z1083 21),(R Z2059 u100 100),(R Z3313 u127 127)⟩,⟨Z554,(R u57 Z1242 57),Z2346,Z3550⟩,⟨Z723,Z1541,Z2486,Z3758⟩⟩,⟨⟨⟨Z184,(R (R Z3949 u36 36) u100 100),Z184,Z184⟩,(R Z931 u81 81),(R u37 Z1907 37),(R u57 Z2924 57)⟩,⟨⟨Z481,(R (R Z4112 u36 36) u100 100),Z481,Z481⟩,(R u21 Z1133 21),Z2170,Z3341⟩,⟨Z600,(R (R Z1364 u28 28) u59 59),Z2371,Z3602⟩,⟨Z768,(R u63 Z1563 63),Z2606,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,Z791,(R (R Z1628 u28 28) u64 64),Z2753⟩,⟨⟨Z331,Z4017,Z331,Z331⟩,(R Z983 u81 81),(R u37 Z1973 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z512,Z4144,Z512,Z512⟩,Z1188,Z2265,Z3446⟩,⟨Z650,(R (R Z1496 u89 89) u125 125),(R u63 Z2402 63),Z3666⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3906 u36 36) u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,Z811,(R Z1658 u92 92),(R u63 Z2811 63)⟩,⟨⟨Z402,Z4046,Z402,Z402⟩,(R u21 Z1046 21),Z2025,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z538,Z1219,(R (R Z2325 u105 105) u125 125),Z3501⟩,⟨Z695,Z1521,(R (R Z2458 u44 44) u64 64),Z3716⟩⟩,⟨⟨⟨Z146,Z3930,Z146,Z146⟩,Z897,(R (R Z1812 u97 97) u100 100),(R u52 Z2871 52)⟩,⟨⟨Z465,Z4071,Z465,Z465⟩,(R u85 Z1104 85),(R u57 Z2074 57),Z3319⟩,⟨Z558,(R Z1256 u17 17),Z2351,Z3566⟩,⟨Z730,Z1546,Z2541,Z3763⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3953,(R Z192 u100 100),(R Z192 u100 100)⟩,Z941,(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨⟨Z491,Z4117,Z491,Z491⟩,(R u21 Z1143 21),(R (R Z2195 u44 44) u59 59),Z3388⟩,⟨Z613,(R (R Z1388 u89 89) u92 92),Z2377,Z3613⟩,⟨Z774,(R u63 Z1572 63),Z2639,Z3830⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

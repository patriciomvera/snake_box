import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2753219 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 57349) (lf 57349)) (lf 132503030849705) (lf 16174948553) (lf 141303419347121)) (node (node (lf 11879424137) (lf 139650057355316) (lf 11879424137) (lf 11879424137)) (lf 136901614297257) (lf 1794139) (lf 68727732019293)) (node (lf 778267) (lf 55531042054213) (lf 1859683) (lf 3227925)) (node (lf 101716705222823) (lf 972888033719779464) (lf 68727060930661) (lf 3211591))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (lf 12550840499) (lf 1744981) (lf 2023635)) (node (node (lf 12013707411) (lf 138551887888456) (lf 12013707411) (lf 12013707411)) (lf 16845856923) (lf 9224371956933029675162) (lf 1720444884832075870)) (node (lf 10773348923201055662084) (lf 954875284611965060) (lf 13134568226422339960868) (lf 3424553)) (node (lf 1532079) (lf 7315497029) (lf 139104127590605) (lf 3211601))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (lf 103916265447573) (lf 990910679573102740) (lf 16577781975)) (node (node (lf 12147925125) (lf 138553766936676) (lf 12147925125) (lf 12147925125)) (lf 16980091061) (lf 1810637) (lf 9445881518900173848766)) (node (lf 30239321546759) (lf 127007486189767) (lf 13208364209916567142438) (lf 3309875)) (node (lf 15906349229) (lf 7449747535) (lf 13503584177088541540430) (lf 3244381))) (node (node (node (lf 11342520453) (lf 98967321215016) (lf 11342520453) (lf 11342520453)) (lf 11437260579116744491030) (lf 8191327264458147414166) (lf 2056315)) (node (lf 117657878806662) (lf 4228309039) (lf 14967038159) (lf 3227907)) (node (lf 127005338427527) (lf 44535120453641) (lf 66527500755017) (lf 3522875)) (node (lf 16040468655) (lf 8781650092566125265038) (lf 1144046262788145326) (lf 3539301)))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (lf 16174686381) (lf 6107603027) (lf 9445818464107209818288)) (node (node (lf 936845489046913160) (lf 125356540198966) (lf 936845489046913160) (lf 936845489046913160)) (lf 136351858475176) (lf 6376087635) (lf 1711436586065690684)) (node (lf 778303) (lf 55531042021381) (lf 15436906723) (lf 3178789)) (node (lf 6789194545579406164104) (lf 745549) (lf 68727060930605) (lf 3408201))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (lf 12550824083) (lf 1531274456545771588) (lf 2056371)) (node (node (lf 14161207443) (lf 126458065109076) (lf 14161207443) (lf 14161207443)) (lf 8389107771) (lf 1567303803656110156) (lf 141304358985967)) (node (lf 99517145063557) (lf 47834058006599) (lf 125909249589412) (lf 3195179)) (node (lf 4094042157) (lf 14027432133) (lf 1080994217999302828) (lf 3424597))) (node (node (node (lf 13355835527) (lf 1376296) (lf 13355835527) (lf 13355835527)) (lf 846777897163571348) (lf 1540282755446358086) (lf 25233924200)) (node (node (lf 954862087049461892) (lf 138553901154406) (lf 954862087049461892) (lf 954862087049461892)) (lf 4228341815) (lf 16980353237) (lf 17249067261)) (node (lf 56628540137479) (lf 127007083520135) (lf 1108016365720846502) (lf 3473717)) (node (lf 3288719399) (lf 7449862223) (lf 140203907735783) (lf 3318163))) (node (node (node (lf 900812293645844612) (lf 126455112319016) (lf 900812293645844612) (lf 900812293645844612)) (lf 105015777091735) (lf 9076798001593970114710) (lf 8523833435)) (node (lf 14698373275) (lf 140200551866551) (lf 140202699579599) (lf 3350935)) (node (lf 1035927981531652230) (lf 12101532526851584983048) (lf 62129454227529) (lf 3375425)) (node (lf 16040583343) (lf 1513254010252525640) (lf 62129856946225) (lf 3457383)))) (node (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (lf 3691421747) (lf 6107586579) (lf 1007699)) (node (node (lf 1204243) (lf 138550679928886) (lf 1204243) (lf 1204243)) (lf 4228341811) (lf 14832853203) (lf 139105067180221)) (node (lf 55528357437477) (lf 117111747322053) (lf 59930162520133) (lf 3309861)) (node (lf 828759099802173576) (lf 1794253) (lf 13429788193594314162220) (lf 3162443))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1543577607) (lf 1543577607)) (lf 33538661834773) (lf 1531274456545656852) (lf 1126035161941164210)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 8389107757) (lf 1810651) (lf 141304358887615)) (node (lf 125906229436549) (lf 47833655336967) (lf 61029942616135) (lf 3326251)) (node (lf 7315365933) (lf 15906480325) (lf 69826572574823) (lf 3359063))) (node (node (node (lf 1122313) (lf 1736788) (lf 1122313) (lf 1122313)) (lf 1499191) (lf 12617996332616565440534) (lf 25233924200)) (node (node (lf 47832446984211) (lf 139654083887216) (lf 47832446984211) (lf 47832446984211)) (lf 516151) (lf 6376087639) (lf 141304224751857)) (node (lf 100617059377319) (lf 963883583378350214) (lf 9076870067985174806694) (lf 3408183)) (node (lf 3154436111) (lf 14966989007) (lf 140203907735727) (lf 3228003))) (node (node (node (lf 1679501) (lf 139649252048936) (lf 1679501) (lf 1679501)) (lf 7010591510958326464662) (lf 14564384969) (lf 17114833147)) (node (lf 103364428988556) (lf 4228358193) (lf 17248788689) (lf 3514795)) (node (lf 26940786647049) (lf 119310502125765) (lf 57731139051561) (lf 3522881)) (node (lf 62125695688745) (lf 16174948559) (lf 13577312605488510992464) (lf 3228009)))) (node (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (lf 3691405331) (lf 14698602707) (lf 679987)) (node (node (lf 5570207763) (lf 125357748158536) (lf 5570207763) (lf 5570207763)) (lf 16845873339) (lf 16846151899) (lf 1153060609606779068)) (node (lf 29140078338053) (lf 125907571875973) (lf 59930162274341) (lf 3309863)) (node (lf 483375) (lf 5436448837) (lf 132507057823917) (lf 3293515))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (lf 1387141674136125460) (lf 990910679573217476) (lf 16712130743)) (node (node (lf 1243039678052057092) (lf 139652339056726) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 139100906021045) (lf 14832804045) (lf 9445881521099734106334)) (node (lf 1368103) (lf 56630687883271) (lf 61029808136231) (lf 3522863)) (node (lf 15906250925) (lf 8707854109071898083468) (lf 69826572574767) (lf 3490135))) (node (node (node (lf 1188989884648439812) (lf 1966192) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1396149973036711974) (lf 119311441649815) (lf 140754200477880)) (node (lf 47832446984199) (lf 1040447) (lf 8523604055) (lf 1157564759124410608)) (node (lf 127005875314855) (lf 1646665) (lf 57731273498665) (lf 3522871)) (node (lf 91277957943850287122137102) (lf 13893165199) (lf 131407143362735) (lf 3391845))) (node (node (node (lf 11745222791) (lf 126455917625396) (lf 11745222791) (lf 11745222791)) (lf 9076653869361651826838) (lf 16711885013) (lf 17114816699)) (node (lf 990895282450497676) (lf 175926021685296) (lf 140752388325592) (lf 3211529)) (node (lf 10920940892388331929608) (lf 119310502109321) (lf 66527500509225) (lf 3260741)) (node (lf 7583703085) (lf 16174948557) (lf 141303419363565) (lf 3342701))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 155653) (lf 155653)) (lf 16174686383) (lf 1974481) (lf 1153054011731837136)) (node (node (lf 14027202701) (lf 109963377180726) (lf 14027202701) (lf 14027202701)) (lf 136901614280873) (lf 6376104027) (lf 68727731888189)) (node (lf 516119) (lf 46734143692805) (lf 6913040483) (lf 3277077)) (node (lf 101716168335497) (lf 972891882211819656) (lf 62129722662989) (lf 3227975))) (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (lf 12148170899) (lf 51132995624981) (lf 2023603)) (node (node (lf 14161191059) (lf 139651399532616) (lf 14161191059) (lf 14161191059)) (lf 9224227824150620029082) (lf 1810525) (lf 1720444884832075838)) (node (lf 10773348927599370608644) (lf 1026932878649892996) (lf 130307497435301) (lf 3457321)) (node (lf 12483674284) (lf 5167947789) (lf 139104127590573) (lf 3342673))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (lf 101716973625493) (lf 1761367) (lf 16577781943)) (node (node (lf 14295408773) (lf 139653278580836) (lf 14295408773) (lf 14295408773)) (lf 16980091053) (lf 2072797) (lf 9408965512754617893054)) (node (lf 56628540153895) (lf 113812943986823) (lf 127008828350631) (lf 3375413)) (node (lf 15906218125) (lf 6375989319) (lf 13503521126143398363182) (lf 3277149))) (node (node (node (lf 13490004101) (lf 100066832859176) (lf 13490004101) (lf 13490004101)) (lf 101717107957927) (lf 9076798002144061571222) (lf 8523849851)) (node (lf 117659959222418) (lf 69823216672815) (lf 17114587351) (lf 3252619)) (node (lf 127005875298439) (lf 44535120437257) (lf 66527500754985) (lf 3277117)) (node (lf 12819226791) (lf 1712209) (lf 1144045712428351662) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (lf 16174686377) (lf 5704933395) (lf 1153054011731607728)) (node (node (lf 114361021612172) (lf 126456051843126) (lf 114361021612172) (lf 114361021612172)) (lf 136351858458792) (lf 8255168603) (lf 1711436586065559612)) (node (lf 4228079639) (lf 11953868503918762827780) (lf 1876069) (lf 3195173)) (node (lf 828759099802173604) (lf 745551) (lf 68726792429645) (lf 3424585))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (lf 837769598330101906) (lf 1531274456545771540) (lf 1859795)) (node (node (lf 12013756563) (lf 136353669906516) (lf 12013756563) (lf 12013756563)) (lf 68723570860085) (lf 1567320846287716428) (lf 141304358985919)) (node (lf 125906229469349) (lf 56630151028807) (lf 1062975421309026468) (lf 3244331)) (node (lf 7315267629) (lf 14832771277) (lf 1135039063399170220) (lf 3473749))) (node (node (node (lf 11208417415) (lf 1474612) (lf 11208417415) (lf 11208417415)) (lf 828761849185206420) (lf 1540282755446358038) (lf 25233924200)) (node (node (lf 1237015) (lf 139653412798566) (lf 1237015) (lf 1237015)) (lf 516155) (lf 16980353229) (lf 141304358969585)) (node (lf 10846928735012546469894) (lf 127008023109831) (lf 1071983720075411622) (lf 3506485)) (node (lf 4228259887) (lf 7449731087) (lf 132507192058063) (lf 3514795))) (node (node (node (lf 1155205) (lf 131952670539816) (lf 1155205) (lf 1155205)) (lf 101717107859607) (lf 14564384981) (lf 8523833403)) (node (lf 119859250946194) (lf 140200551833775) (lf 14967087321) (lf 3416479)) (node (lf 1384489) (lf 12101532530700077023240) (lf 62129454227497) (lf 3408193)) (node (lf 16040452239) (lf 1513271052884099148) (lf 62129856913457) (lf 3539303)))) (node (node (node (node (lf 1409359877) (lf 3391859) (lf 1409359877) (lf 1409359877)) (lf 3959857203) (lf 14430150867) (lf 1007667)) (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (lf 94905178124558541550665754) (lf 16846135515) (lf 139104127525053)) (node (lf 29139809902597) (lf 125907840344261) (lf 59930162520101) (lf 3326245)) (node (lf 828759099802157192) (lf 1794255) (lf 13429788191944442740780) (lf 3195211))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (lf 29140480991253) (lf 117112149942421) (lf 17114800375)) (node (node (lf 46732801122323) (lf 131955757547606) (lf 46732801122323) (lf 46732801122323)) (lf 68723570810925) (lf 139103053766869) (lf 140204578824415)) (node (lf 810742502202318980) (lf 56629748359175) (lf 57731273252903) (lf 3391789)) (node (lf 90673421238059478307602444) (lf 13758931085) (lf 62129856897103) (lf 3408215))) (node (node (node (lf 40134925950983) (lf 1753174) (lf 40134925950983) (lf 40134925950983)) (lf 34638307680295) (lf 122610110882003) (lf 136905775325369)) (node (node (lf 3691175943) (lf 138555109113976) (lf 3691175943) (lf 3691175943)) (lf 8523341879) (lf 8523604059) (lf 17249050873)) (node (lf 96218610196615) (lf 1035941177416278150) (lf 62129454243941) (lf 3424567)) (node (lf 7449468967) (lf 16040730831) (lf 132507191861423) (lf 3309923))) (node (node (node (lf 13758472325) (lf 100067638165556) (lf 13758472325) (lf 13758472325)) (lf 9076653869361651925158) (lf 16711885015) (lf 16980599003)) (node (lf 120956615032972) (lf 516157) (lf 17248755921) (lf 3547567)) (node (lf 10920688686960707141640) (lf 110514274869385) (lf 66528037642313) (lf 3547567)) (node (lf 7583703087) (lf 1712335) (lf 13577312605488510992432) (lf 3178861)))) (node (node (node (node (lf 4630683653) (lf 3375481) (lf 4630683653) (lf 4630683653)) (lf 3959840787) (lf 14430134419) (lf 1666398938913718322)) (node (node (lf 3422740499) (lf 126457259802696) (lf 3422740499) (lf 3422740499)) (lf 12819325083) (lf 14967070875) (lf 1139548160517701820)) (node (lf 55528894341157) (lf 125908377247941) (lf 13134568226422340206660) (lf 3326247)) (node (lf 163831125229612) (lf 6241787981) (lf 139104396091597) (lf 3342667))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (lf 1387137825643986964) (lf 990910679573217428) (lf 17114783975)) (node (node (lf 12147925139) (lf 126459138850916) (lf 12147925139) (lf 12147925139)) (lf 16980091067) (lf 16980353237) (lf 9445881521099734106302)) (node (lf 30239724216359) (lf 12027736546106405347334) (lf 13208364209916567371846) (lf 3244337)) (node (lf 12684992677) (lf 1695823) (lf 69826438291535) (lf 3539287))) (node (node (node (lf 11342520455) (lf 2031736) (lf 11342520455) (lf 11342520455)) (lf 1396149973036711958) (lf 118211661586583) (lf 1153058410315055288)) (node (lf 118209782145171) (lf 4228341815) (lf 8523604047) (lf 3162371)) (node (lf 127004935774343) (lf 44535120453701) (lf 66528037642343) (lf 3359035)) (node (lf 11879702695) (lf 16040845519) (lf 140203773255855) (lf 3424613))) (node (node (node (lf 13892706439) (lf 131953475846196) (lf 13892706439) (lf 13892706439)) (lf 9076653868811560468630) (lf 136903762026697) (lf 16846119099)) (node (lf 120958896734348) (lf 1613893) (lf 140752388325584) (lf 3227913)) (node (lf 10920940892388331913224) (lf 972891882211819716) (lf 108807751488355205487820840) (lf 3293509)) (node (lf 7583703081) (lf 1712333) (lf 132507192107217) (lf 3211631))))) (node (node (node (node (node (lf 155655) (lf 3375473) (lf 155655) (lf 155655)) (lf 11879686313) (lf 1728595) (lf 1153054011731837104)) (node (node (lf 96766553849992) (lf 116560447045686) (lf 96766553849992) (lf 96766553849992)) (lf 101717040857256) (lf 8255152219) (lf 68726792364093)) (node (lf 778263) (lf 55530236715013) (lf 194620404039779) (lf 3293461)) (node (lf 101716705222821) (lf 972891882211803272) (lf 62129722662957) (lf 3342663))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (lf 12550856883) (lf 46734814781461) (lf 2056419)) (node (node (lf 10403111059) (lf 117661971955796) (lf 10403111059) (lf 10403111059)) (lf 1548349) (lf 68725718605909) (lf 1720444884831944766)) (node (lf 99517413531813) (lf 1026937276964839556) (lf 129757741859012) (lf 3522857)) (node (lf 1417261) (lf 7315628109) (lf 130307497500845) (lf 3375445))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (lf 103915996881045) (lf 52232641470535) (lf 16577650871)) (node (node (lf 14295670933) (lf 131956831289446) (lf 14295670933) (lf 14295670933)) (lf 1135011022429913260) (lf 139103053717709) (lf 141304359002361)) (node (lf 56627600613383) (lf 127008023060679) (lf 131407143297191) (lf 3391797)) (node (lf 8707709976289488437388) (lf 7449731143) (lf 13503584177088541343790) (lf 3293533))) (node (node (node (lf 110512261111941) (lf 109962437656616) (lf 110512261111941) (lf 110512261111941)) (lf 101717107957911) (lf 9076770979996205891734) (lf 8389615707)) (node (lf 117659959222406) (lf 8523341879) (lf 17114587343) (lf 3293443)) (node (lf 819750800968704134) (lf 12101532530700077023300) (lf 57731273269289) (lf 3309885)) (node (lf 11745419407) (lf 62127843434569) (lf 1974385) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (lf 1080961229026328744) (lf 6107619411) (lf 1153054011597390000)) (node (node (lf 114361021612168) (lf 131953610063926) (lf 114361021612168) (lf 114361021612168)) (lf 4228358203) (lf 104576584825608357357961242) (lf 14020088513050138345532)) (node (lf 1351717) (lf 11953940561512800755716) (lf 59930430972003) (lf 3227941)) (node (lf 792726454291169416) (lf 181425459019852) (lf 68726792429613) (lf 3457353))) (node (node (node (lf 13221798021) (lf 3342715) (lf 13221798021) (lf 13221798021)) (lf 1482805) (lf 1531270608053633044) (lf 1859763)) (node (node (lf 14161240211) (lf 139652204838996) (lf 14161240211) (lf 14161240211)) (lf 4094074925) (lf 14832853205) (lf 141304358953199)) (node (lf 125905424130181) (lf 43435608825863) (lf 129757741613220) (lf 3260715)) (node (lf 4094009381) (lf 15906513101) (lf 1135037413527748780) (lf 3490133))) (node (node (node (lf 13355901063) (lf 1490998) (lf 13355901063) (lf 13355901063)) (lf 846776247694688404) (lf 1540278906820018198) (lf 3080313)) (node (node (lf 3691175955) (lf 136355548954736) (lf 3691175955) (lf 3691175955)) (lf 8523341883) (lf 1826911) (lf 17249067257)) (node (lf 10847144907794660253702) (lf 127007486173319) (lf 1108012517094375590) (lf 3522869)) (node (lf 7449485359) (lf 100949364644900102929432590) (lf 132507192058031) (lf 3162467))) (node (node (node (lf 11610988677) (lf 136350717116456) (lf 11610988677) (lf 11610988677)) (lf 135802102669479) (lf 119311441764553) (lf 8255135803)) (node (lf 10403094669) (lf 105015844192430) (lf 14967054545) (lf 3449251)) (node (lf 26940786663461) (lf 12101532530700077006856) (lf 66527500738633) (lf 3440961)) (node (lf 1450033) (lf 14027448521) (lf 62129856716849) (lf 3178857)))) (node (node (node (node (lf 2483101701) (lf 3424627) (lf 2483101701) (lf 2483101701)) (lf 3557187603) (lf 14698586323) (lf 811091)) (node (node (lf 1812111379) (lf 116561655005256) (lf 1812111379) (lf 1812111379)) (lf 12819341499) (lf 14832853147) (lf 1153060609606910172)) (node (lf 55528894308389) (lf 125908377215173) (lf 55531981545509) (lf 3211559)) (node (lf 385069) (lf 14631420108) (lf 139104396091621) (lf 3244363))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (lf 33538661720085) (lf 121510599237829) (lf 16712130791)) (node (node (lf 46732801122309) (lf 136353804124246) (lf 46732801122309) (lf 46732801122309)) (lf 11658900734477227950124) (lf 14832853205) (lf 140204578824383)) (node (lf 1026915284316102788) (lf 56630687948871) (lf 61029808365639) (lf 3440943)) (node (lf 11879686309) (lf 15906611405) (lf 62129856897071) (lf 3424599))) (node (node (node (lf 40134925950981) (lf 1867876) (lf 40134925950981) (lf 40134925950981)) (lf 34638307680279) (lf 119311441748119) (lf 141303956054201)) (node (node (lf 5838659591) (lf 139654620758136) (lf 5838659591) (lf 5838659591)) (lf 516143) (lf 69825364418639) (lf 17249050865)) (node (lf 127005338443943) (lf 1035945575462789254) (lf 66527500755045) (lf 3473719)) (node (lf 4228243471) (lf 14966972615) (lf 140203773452495) (lf 3342691))) (node (node (node (lf 13758734477) (lf 109963242962996) (lf 13758734477) (lf 13758734477)) (lf 9076653869361651925142) (lf 136903762043081) (lf 16980598971)) (node (lf 120958896783508) (lf 516145) (lf 1153043565163249872) (lf 3383707)) (node (lf 10920940892388331929636) (lf 119310502125705) (lf 66528037642281) (lf 3178821)) (node (lf 3288703017) (lf 14027432137) (lf 13577312605488242360368) (lf 3244397)))) (node (node (node (node (lf 4630814725) (lf 3408249) (lf 4630814725) (lf 4630814725)) (lf 11289668611578937106450) (lf 14698569875) (lf 2056439)) (node (node (lf 10134659219) (lf 131954818023496) (lf 10134659219) (lf 10134659219)) (lf 16845889723) (lf 14698569883) (lf 1153060608667254972)) (node (lf 55528894275589) (lf 125907840311429) (lf 13134568226422340206628) (lf 3375401)) (node (lf 1433773) (lf 7315529805) (lf 139104396091565) (lf 3359055))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (lf 1387141674136010772) (lf 972894631594852500) (lf 17114783959)) (node (node (lf 14295408787) (lf 131956697071716) (lf 14295408787) (lf 14295408787)) (lf 12685058221) (lf 1810645) (lf 9445881521099733975230)) (node (lf 25841275035655) (lf 12027736550504854511622) (lf 13208364209916567371814) (lf 3227955)) (node (lf 11611185293) (lf 5436465223) (lf 69826438291503) (lf 3359067))) (node (node (node (lf 13490004103) (lf 2064508) (lf 13490004103) (lf 13490004103)) (lf 1396146124410372118) (lf 122609976533143) (lf 136905708208312)) (node (lf 118209782145159) (lf 69823216705591) (lf 14967070935) (lf 3187075)) (node (lf 100617059360903) (lf 57729259987013) (lf 62129454243913) (lf 3391803)) (node (lf 12819243183) (lf 14966972559) (lf 1144046262788341966) (lf 3457381))) (node (node (node (lf 13892968591) (lf 136351522422836) (lf 13892968591) (lf 13892968591)) (lf 101717107974313) (lf 16711885001) (lf 1144052860663316666)) (node (lf 221207) (lf 46734412161093) (lf 140752388292816) (lf 3326217)) (node (lf 97318121824421) (lf 7969930299079227113608) (lf 108807456308923179341512744) (lf 3342661)) (node (lf 11216124826914795126824) (lf 16174948553) (lf 141303419363537) (lf 3244399))))) (node (node (node (node (node (lf 141838207991812) (lf 3408241) (lf 141838207991812) (lf 141838207991812)) (lf 132503030833321) (lf 5839167571) (lf 1085498367919390896)) (node (node (lf 114358739894408) (lf 117659958689846) (lf 114358739894408) (lf 114358739894408)) (lf 136351858475188) (lf 6241869851) (lf 1711436586065690716)) (node (lf 778255) (lf 55531042086981) (lf 15504023779) (lf 3326229)) (node (lf 101716705222793) (lf 647245) (lf 68727060930637) (lf 3375433))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (lf 12282388627) (lf 51132995510293) (lf 2056403)) (node (node (lf 12013723795) (lf 125358553464916) (lf 12013723795) (lf 12013723795)) (lf 4094124085) (lf 68725718556749) (lf 1720444884026638398)) (node (lf 125905692598437) (lf 1630279) (lf 129757741858980) (lf 3162411)) (node (lf 3288703013) (lf 6241755149) (lf 139104127393965) (lf 3391829))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (lf 846777897163571364) (lf 52232641372183) (lf 2039929)) (node (node (lf 117110136283269) (lf 136354877866086) (lf 117110136283269) (lf 117110136283269)) (lf 1564735) (lf 14832804045) (lf 141304359002353)) (node (lf 56628540203047) (lf 118210990497927) (lf 1108016365720846534) (lf 3424565)) (node (lf 1433647) (lf 5302181903) (lf 13503584176538181550126) (lf 3342685))) (node (node (node (lf 13490266249) (lf 125355600674856) (lf 13490266249) (lf 13490266249)) (lf 105015777091751) (lf 9076798002144061472918) (lf 8389615675)) (node (lf 14698111123) (lf 8523341871) (lf 140202699612375) (lf 3326211)) (node (lf 1035923583082487942) (lf 99135754491495030974873608) (lf 66528037642341) (lf 3350935)) (node (lf 16040452263) (lf 62127843418185) (lf 62129856946257) (lf 3424615)))) (node (node (node (node (lf 9798992004) (lf 3539313) (lf 9798992004) (lf 9798992004)) (lf 1466419) (lf 5839151123) (lf 1007715)) (node (node (lf 114361021595784) (lf 136351656640566) (lf 114361021595784) (lf 114361021595784)) (lf 4094124083) (lf 14967087323) (lf 1711436585126035516)) (node (lf 29140078370853) (lf 11953940565911115702276) (lf 57731139264549) (lf 3260709)) (node (lf 828755251310133384) (lf 1695949) (lf 13429734148748914294828) (lf 3490121))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (lf 33538661834789) (lf 12544200348022960848916) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 125358687682646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8389107765) (lf 16980353243) (lf 141304358887647)) (node (lf 125906229502117) (lf 56630687899719) (lf 1892455) (lf 3309867)) (node (lf 7315234853) (lf 14832738501) (lf 1957999) (lf 3539285))) (node (node (node (lf 13356032135) (lf 1638472) (lf 13356032135) (lf 13356032135)) (lf 846777897163456660) (lf 1540282755446259734) (lf 25233924200)) (node (node (lf 5838659603) (lf 138554572243056) (lf 5838659603) (lf 5838659603)) (lf 4228309039) (lf 69825364451415) (lf 17249067249)) (node (lf 10847144912193109417990) (lf 127008023044231) (lf 1108016365720617126) (lf 3359031)) (node (lf 4228243495) (lf 14027448519) (lf 140203907735759) (lf 3195235))) (node (node (node (lf 1417357) (lf 138549740404776) (lf 1417357) (lf 1417357)) (lf 105015642742935) (lf 136903762043093) (lf 13946306041455445753914)) (node (lf 14832607373) (lf 139650796044462) (lf 17248805081) (lf 3482023)) (node (lf 22542605918217) (lf 114912455614661) (lf 66527500738601) (lf 3473729)) (node (lf 3288719401) (lf 132505178595529) (lf 62129722499121) (lf 3211625)))) (node (node (node (node (lf 4630585349) (lf 3539315) (lf 4630585349) (lf 4630585349)) (lf 3959873587) (lf 14295916691) (lf 811059)) (node (node (lf 3422724115) (lf 117661166649416) (lf 3422724115) (lf 3422724115)) (lf 12685107355) (lf 14967070931) (lf 1153060609606910140)) (node (lf 55528088969221) (lf 117111478853765) (lf 59930430971973) (lf 3227943)) (node (lf 483373) (lf 1679437) (lf 132507057823949) (lf 3260747))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (lf 1387141674136125476) (lf 121510330671253) (lf 16712130775)) (node (node (lf 1243022085866012676) (lf 138552827412566) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 12685107381) (lf 16980353243) (lf 140203773386943)) (node (lf 1026919682631049348) (lf 56630151012359) (lf 56631493189671) (lf 3457327)) (node (lf 12685025453) (lf 15906480269) (lf 69826572574799) (lf 3473751))) (node (node (node (lf 1188972292462395396) (lf 1884262) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 34638307581975) (lf 122610110881991) (lf 140754200477912)) (node (node (lf 5838921751) (lf 139654889193596) (lf 5838921751) (lf 5838921751)) (lf 8523341871) (lf 6376054863) (lf 17249018097)) (node (lf 100616656707719) (lf 1035945575865442438) (lf 57731273498697) (lf 3506487)) (node (lf 7449600047) (lf 16040714439) (lf 140203773452463) (lf 3375461))) (node (node (node (lf 5301985295) (lf 125356405981236) (lf 5301985295) (lf 5301985295)) (lf 9076626847213796245654) (lf 14564368585) (lf 17114816731)) (node (lf 120958896783500) (lf 499761) (lf 122060556402896) (lf 3178761)) (node (lf 10920940888539839889416) (lf 119311039013061) (lf 62129453998121) (lf 3227973)) (node (lf 62125695672361) (lf 132505178579145) (lf 13577312604388730732592) (lf 3309933)))) (node (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (lf 12282405043) (lf 981902380739747986) (lf 2023651)) (node (node (lf 10403094675) (lf 136352864600136) (lf 10403094675) (lf 10403094675)) (lf 12550824091) (lf 16846119067) (lf 2089087)) (node (lf 10773132750418941878276) (lf 125908377182341) (lf 13134550210374361710628) (lf 3408169)) (node (lf 1532077) (lf 6241755205) (lf 132507057627309) (lf 3178833))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (lf 103916265447589) (lf 990909030104334484) (lf 17114783927)) (node (node (lf 117110136283283) (lf 136354743648356) (lf 117110136283283) (lf 117110136283283)) (lf 139100905971885) (lf 16980353229) (lf 9445881521099197104318)) (node (lf 56628003282983) (lf 118211393167559) (lf 13208337187768711561254) (lf 3277107)) (node (lf 15906218149) (lf 6376005711) (lf 61029808201775) (lf 3178845))) (node (node (node (lf 110512261111943) (lf 2080894) (lf 110512261111943) (lf 110512261111943)) (lf 1396149973036613654) (lf 9076798002144061571270) (lf 140754200232120)) (node (lf 100065692762246) (lf 8523341883) (lf 17114587355) (lf 3195139)) (node (lf 127005875364007) (lf 40136939708425) (lf 62129454243881) (lf 3440955)) (node (lf 11879702671) (lf 16040714383) (lf 1080995317645164718) (lf 3506533))) (node (node (node (lf 113261375774854) (lf 138550545711156) (lf 113261375774854) (lf 113261375774854)) (lf 136901614297269) (lf 1117012018962530504) (lf 2072701)) (node (lf 516123) (lf 55530505183301) (lf 140752254075088) (lf 3178773)) (node (lf 101716168335525) (lf 936859236700815496) (lf 1941613) (lf 3162439)) (node (lf 11879702697) (lf 1712329) (lf 141303419363505) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x223246cc32f0891 0x9e246dc88b0ab6 0x9d2138c2710c46 0x4a41274279843e) (w 0x198c35248dd8182 0x112a470c2e511bf 0x6f407848e3880e 0x184421448e58376)) (q (w 0x20d43d588e78d0e 0x1f6c3ee86ed0dde 0x160418085690a42 0x23a630886a48ddf) (w 0x117a475c8330fb1 0x1ec2476c63d09d2 0x23c63c388ef907a 0x20c2479c83d0e9d))) (q (q (w 0xebc07c48f59066 0x4ec12c48f78766 0x1cac090819b05c6 0x1b8436e86e30e12) (w 0x152247cc0070db6 0x1a8a47dc6230c5a 0x189c35c48fd8b62 0xa5c07548ff8c42)) (q (w 0x96a480c0f301f6 0x1d5c481c6a50c26 0x1ee437686f11082 0x186422549058f6a) (w 0x242626f8394920f 0x84412d490b89ca 0x1a52487c0d7121b 0x101c21549118ce2)))) (q (q (q (w 0x245631e84629227 0x20bc48bc83d1075 0x198c26c868b0d4a 0x101c06b844c9233) (w 0x1364482844a9237 0x119a48ec40701ae 0xcfc230c4610c42 0xc5c21e446789c2)) (q (w 0x99c0b4491f818e 0x187434a492183c6 0x2496281853a9247 0x216c427847b10a1) (w 0x216c23e884e924f 0x20ec41e881a9253 0x1e92496c64d1257 0x1daa497c7b1107a))) (q (q (w 0x20ac3c949319066 0x24d633886989267 0x186a49bc92f0859 0x1d1a408c6f51022) (w 0x20343db49399042 0x23cc3a1493b8fd2 0x24fe30a851e927b 0x15324a0c8330f4d)) (q (w 0x250e1a2864102b2 0x21224a2c3450a99 0x215c429884f1286 0x24c43a24943909a) (w 0x251e1a284649263 0x1a824a4c8210f51 0x2536224894b8c22 0x1a5a4a7c3110871))))) (q (q (q (q (w 0xb4c35249518ce2 0x255641e876892a7 0x9624abc6c91269 0x11020e8c1d503a2) (w 0x1d3c12c41d58622 0x256e108823a92b3 0x1a724aec83d1009 0x1f243cc495f8b2a)) (q (w 0x25860cd838d0e5e 0x196a4b1c5d10345 0x55c13b49658c6e 0x25a6111824892cf) (w 0xf1e1e383cb1299 0x1cc21e5c125049d 0x2072398c19b0dd2 0x19344a6c7451066))) (q (q (w 0x10ea4b6c95b12d7 0x185c28f496f8826 0x25ce160869892e3 0xe0a4bac4c90875) (w 0x68a4bbc3810752 0x20cc3a24979836a 0x132c2cd869c92f7 0x1eb43e5874a92fb)) (q (w 0x2606216823b12ff 0x260e3ee880d0f55 0x21524c2c51f085a 0x153a4c3c8590ace) (w 0x9224c4c1590c86 0xba40d1498b8582 0x25564aa883a931b 0x19624c7c7cb0f59)))) (q (q (q (w 0x19624c8c6330d8a 0x15fc34e49938506 0x265e410881e932b 0x20724ccc64b0eda) (w 0x1934216899b9282 0x20f43f1499d880e 0x267e33486a48fc7 0x2686310862f04ed)) (q (w 0x13d24d1c6730941 0x186421649a5897e 0x1cbe397819a934f 0x13fa4d4c6330cb5) (w 0x128c27f49ab8986 0x20ee4ae883a935b 0xd041ca495d8d46 0x26be1c28383075e))) (q (q (w 0x178a4d8c4c312e5 0xec430145e387ae 0x107407384a09367 0x26d64cd864881cf) (w 0x26de2ce82070c19 0x9da4dcc8e90895 0x87c4c549bb8c8a 0x24e649c88349317)) (q (w 0x18c24dec8211069 0x131c0ea49bf8926 0x270e251868a9383 0x1a2c12c88f3105d) (w 0x21324e2c66305a6 0x9624e3c84b04fe 0x149c42a49c985a6 0x1d14419871e9397)))))) (q (q (q (q (q (w 0x7ec2b5823702ea 0xec42d549cd822a 0x274618a8528939f 0x20e24e9c67b0c61) (w 0x186411c49d58de6 0xe3449987fa93af 0x5d24ecc5c31267 0x20843da49db821a)) (q (w 0x11244eec8410f6b 0x1e2e410878a93bf 0x27563ac89d50d11 0x1d4a4f0c6710d71) (w 0x1b823a9c8411042 0x1c39589e39032 0x14a40df85aa93cb 0x6fc0c949e78a4a))) (q (q (w 0x68a4f4c5ab0372 0x208439049eb857e 0x27ae15c89ea8e43 0xe3400389e30f29) (w 0x27b618f89e693c7 0x1e524f7c211046d 0x183c28e49f19032 0x27d610f824a93e7)) (q (w 0x149237ac6f512b1 0x168429349598b42 0x27e630b825893ef 0x21a4fdc21104b1) (w 0xb0c0d149fd80e2 0x45428f42bb8576 0x1b9e37486e693ff 0x273a057c223015d)))) (q (q (q (w 0x64c29481b90c02 0x1806141812b0a4e 0x10a4374c6150a35 0x1f6637587a70fb2) (w 0x273e06080bb001d 0x1492500c2250c61 0x1ee2501c42905f6 0x28163ab87b98f96)) (q (w 0x5d24b4c0bb12d1 0x28262b58a07822a 0x1a1a505c2250345 0xb4c4fd4a0d8cc6) (w 0x212c4e38278941f 0x19cc3184a11909a 0x285615782389427 0xe5250bc4070891))) (q (q (w 0x182c30283cf0b3e 0x182c0dc86029433 0x1b0422b86569437 0x2876502844e88af) (w 0x287e3018a1b0b59 0x28860ed818102c9 0x972511c6790345 0x16243444a25940a)) (q (w 0x1e3a514c2af144f 0x17a4344478f8f96 0x28ae18084288f97 0x10aa516c9491069) (w 0x20d43d6868b0c22 0x1d1c3a586ed0de2 0x1b8c37080068de3 0x1bb43d4842a8dc3))))) (q (q (q (q (w 0x1a2c11c88350c32 0xf8c30146e38de2 0x1d1e157868a8ddb 0x200a3d4c41913a5) (w 0xe8434347ad8e62 0x57c5058274945f 0x28c605884309417 0x18c2519c21f048d)) (q (w 0x68c5058225053a 0x1bcc3924a3582be 0x1d6637987588e4b 0x1d3251bc1550345) (w 0x27940cd46f38de6 0x27962bf86868e9b 0x27d251cc12f1465 0x1bc411c4a3b84fe))) (q (q (w 0x1cac0cd46f18c26 0x28f6307851a8e57 0x68a3cac7950719 0x1a2a51fc2bd056e) (w 0x1e9c41884290c22 0x20344054a418dd6 0xc042b483649017 0x2916314824c9487)) (q (w 0x1e22523c5a50a4d 0x7ec5044a4991d6 0x1e9c4d3823a9413 0x9223d3c6eb0e8a) (w 0x20343c64a4b8376 0x2ae055822a8f1b 0x9e2115c27f1465 0x168c2934a4d84fe)))) (q (q (q (w 0x294630986a4949f 0x1b6c0034a539392 0x203439146db8dba 0x1c8e512844c8dbb) (w 0x1aea52ac2d104bd 0xb343d64a578ce2 0x1a8435281d70b86 0x296e108825c94b3)) (q (w 0x297605884a30875 0x113252fc31f0a51 0xabc3444a618c32 0x2996037808a94c7) (w 0x8e4533c6130d15 0x1bae37587451062 0x18c23a2c31f0881 0x1c72418c417044e))) (q (q (w 0x24723a7c74f107a 0xb444fd491d85ca 0x29ae16c86a494d3 0x118a536c5810d0d) (w 0xa7c3184a6f8826 0x1ed42244a718542 0x29d614b82c494e7 0x195c53bc47d06a1)) (q (w 0x115e22b86c107aa 0x29e6027816503c6 0x212c15789d513f5 0x29ee25184fa93ab) (w 0x16044eac9d51099 0x149c2bf89d494fb 0x1b041638a7d10aa 0x195c23e835107aa))))))) (q (q (q (q (q (q (w 0x288c50c885910ba 0x4e433086770ce2 0x24f411c49d5809e 0xfd44d784fe927b) (w 0xd4423e84df1216 0x5fc4ea86b907aa 0x29e44c981550306 0x151431a85431442)) (q (w 0x11cc32b4543809e 0x115a2a1c6350a86 0x13c31a854304ce 0x115e31a86590a8a) (w 0x217a2a1c27f0cb1 0xbec220445788ae 0x27563928174935f 0x115e22b86cd10bd))) (q (q (w 0x1f5a53cc0210709 0x13645354a7d907a 0x29fe30b851c94d7 0xeb43024a818476) (w 0x25742f94a838c16 0x113430a853a92bb 0x25962398964950b 0x17d2543c5b10d41)) (q (w 0x20844204a899076 0x2a3636b86589517 0x67c1774a8f8c6a 0x141c2a64a91833a) (w 0x240704a938c6a 0x175c0d14a958016 0x2a664de87da952f 0x2a762908a9b8d12)))) (q (q (q (w 0x117a54fc4e108bd 0x1192550c41909ba 0x2a8e32280db0836 0x9da552c47d0cb9) (w 0x93a553c04d009e 0xf5c2f04aa9821a 0x2ab652483689557 0x2abe2dd85bd12c1)) (q (w 0x1522558c6150a7d 0x20844044ab38a0e 0x17d255ac7e70be6 0x2ad429e4ab7900a) (w 0x2ae626c88e0956b 0x14ea55dc61908a1 0xfd427f4abd8c1e 0x1f6a560c4bf157f))) (q (q (w 0x260c28d47db9042 0x2b162bf86969587 0x1fa2545ca8b0fcd 0x138427e47e9901a) (w 0x130427f4ac787e2 0x137425884f89593 0x2b362c086889597 0x2a7618085811539)) (q (w 0x22de45b84d911ad 0x19723eec80d0fb9 0x18a41244acf8c6a 0x10b425180b10d32) (w 0x2b142904ad18852 0x93c124810d0c52 0x2b4e0af8272958b 0x1a2c40fc9bd103d))))) (q (q (q (q (w 0x198c56ac649137b 0x2b66558844c95af 0x113c56dc8ef1035 0x192256ec32f0c92) (w 0x2b6c225492b9256 0x238a56fc4070c92 0x24ac46f4ae193ba 0x29be2358a6e95c7)) (q (w 0x2b9600f8021049d 0x2aa2573c5af0a8d 0x266c2154ae98162 0x158c44d499b8c92) (w 0x12c0b24aeb8af2 0x1a5a137c1e304de 0xcbc44e4aed8b2a 0x29f43d84aef9166))) (q (q (w 0xcbc180844d0a3e 0x7744bc47b18a06 0x13645708ab892f3 0x10c2a64a7d81ae) (w 0x13343d9844895c3 0x2bce41f86a295e3 0x18ec2a886250d75 0x2bde316824695eb)) (q (w 0x92a57cc63b0a99 0xff43054afb8c5a 0x1b9e373800695fb 0x118257fc4dd08c1) (w 0x15bc45e4b0189c6 0x58c13b4b038aea 0x2c1e1978540960b 0x2462584c29505dd)))) (q (q (q (w 0xbac4c64b0b85b2 0x2c36098824a931b 0x1aec587c1e704e5 0x2c4631f867105d6) (w 0x87c13c81e304ed 0x187433a81a31627 0x2c5e281853c962b 0x9e2569c64315a5)) (q (w 0x2c4c5844b198c86 0xd241c14b0984f2 0x292e525824a9637 0x2aa258ec5b10be5) (w 0xa643184aa9854a 0x1dc63b98770963f 0xcbc590c5030a7d 0x15fc330869a9647))) (q (q (w 0x29ac4ee844a964b 0x8324eec66309b2 0x2c241244b27836a 0x198c3454b09843e) (w 0x2cae1fe83829653 0x2cb602080470109 0x38e072800d01c5 0x1a9a072c04b04e5)) (q (w 0x20843f34b2f9516 0x165c18985248fcf 0x2b9e1938ae69663 0x149a599c5070a8d) (w 0x13645394b358372 0x198c54e4a739082 0x2cde33186a2953b 0x2caa59cc47d0cbd)))))) (q (q (q (q (q (w 0x198c5354b3b8692 0x1af42e88a22967b 0x27c43bb4b3f8d82 0x22724f8c30d071a) (w 0x1b025a0c5790aea 0x230235fc6bf0c3a 0x237a360c8a10602 0x6f409a4b4389b2)) (q (w 0x11c42334b45804a 0x293631c8a4c88cf 0x150a055c29f0155 0x1b5c59c429f8c72) (w 0x2d1e31a8aa48a87 0x2952591c5571645 0x190c5054a5581ae 0x2a762b48a9c9417))) (q (q (w 0x28d21e3c4d5078d 0x1b940034a358c86 0x1e36f80068dcb 0x66a36fc7270335) (w 0x1cb40cd47278e52 0x6ce39981b28337 0x762394c73703b1 0x1ce40ec472d8e6a)) (q (w 0x1cce39e821c83b3 0x87239ac73f0439 0x1d6c149421d8e82 0x1ce63ae82928e6f) (w 0xa4a39ec75f0525 0x1e441c642938ec2 0x1d063c9838c8e7f 0xe323adc7970719)))) (q (q (q (w 0x1e6c1c6475d8f32 0xf363ce83cc871b 0x1412246c7bd0919 0x1f54282475f8fa2) (w 0x1e463e785048ec3 0x14123c9c7d30a09 0x204c30d45058f9a 0x1e6640a861a8f2f)) (q (w 0x19ba30dc8170c35 0x20f439b466f905a 0xf3641e83cc8e6f 0x6ca246c83d0919) (w 0x20cc39c41b39066 0x1e5e41987968e73 0x1e62394c80d0e51 0x1dcc0ec47999042))) (q (q (w 0xa4e3b9829283b3 0x1b7a3b9c8290efd 0x20a439f46df9052 0x141641485048e7f) (w 0x1a385c82b0e15 0x20ac39340079056 0x1d0641587408e4f 0x1bea3bfc82b0f21)) (q (w 0x206438046fb9032 0x1c3640c870c8e03 0x1dda38bc8190e2d 0x20643c147779032) (w 0x1e4640c87f08f07 0x1d7a399c8190e65 0x1ffc387475f9032 0x1de63ff87788e1f))))) (q (q (q (q (w 0x1d6a0cdc7ff0335 0x1f24382475b8ffe 0x1dee3e4877a8e0b 0x1b923cdc7c90f89) (w 0x1f243ae46e58f92 0x1c4e3b387128ebb 0x1bf238dc7670e35 0x1d9c38346fd8ece)) (q (w 0x1d9e50582708e0f 0x1ec23cec56115b9 0x45454047b18aae 0x1f1608a85208f7b) (w 0x1f2608a8971046d 0x105c3e6c317001d 0x12ec21d84410f9f 0x15e42b788988fa3))) (q (q (w 0x854109874c8fa7 0x8f411c81130fab 0x25ec47587c88fe3 0xff418c83848f93) (w 0x1f6c53f82368fff 0x1a2441c88350de6 0x1f6e08a856b0b02 0x203616880d704b5)) (q (w 0x564409c6430a99 0x205e3ac825a902b 0xb9455c8819908e 0x180a410c0d70422) (w 0xe52414c59707f2 0x70434c482b89ca 0x243a419c5a9105b 0x253411c483d85ca)))) (q (q (q (w 0x25824a6c2110c96 0x147428f81ab0742 0x2a062e486049417 0x278435e81e905d9) (w 0xcc43704ab98ce2 0x2b76225844f081e 0x2d2626b84d10eb9 0x2d2e46183011145)) (q (w 0x92a5a6c2111019 0x159c4464b4f8252 0x15b44614b519112 0x15cc44c4b539146) (w 0x15b44414b558ace 0x159c4624b579112 0x55c0074b598aaa 0x20ce419869496b7))) (q (q (w 0x22825aec3f109e9 0x243a5afc8c10ada 0x24f61688211127a 0x15225b0c90511c5) (w 0x141c2e48b6382b2 0x1f7428e4b658c7e 0x1f6c11b860f0e92 0x2d9e2c081150ad6)) (q (w 0x2d9a5b4c2fb087d 0x9da3edc7db0c26 0xa41234b67965a 0x2db63ba830a96d7) (w 0x93c5b7cb4501f5 0x1474307868696e3 0x278a5b9c8eb11ea 0x147a5bac40b0812)))))))) (q (q (q (q (q (q (q (w 0x2c430a824f021a 0x16a25bbc4310852 0x23ac5bb4b79837e 0x269c11c4b779282) (w 0x1b8a5bdc97b1282 0x5143a646e38de2 0x19c435e46f1827e 0x2dfe2d785f296fb)) (q (w 0x11925c0c13902e9 0x50c58b4b838c4e 0x1d743fb8592970b 0x2e26204842a970f) (w 0x208a5c5c21904b5 0x22fa5c6c6510dba 0x5d25c7c5750ad6 0x2df25c8c515029e))) (q (q (w 0x128c4ca4b938c7a 0x2e5e33a8698972b 0x66e15a819b0ec5 0x14fa3b1c4cd0d49) (w 0x2e6e2818b998286 0x1a625cec0c50875 0x13144a74b9f876a 0x140c2d8853a9743)) (q (w 0x2e96035808e9747 0x9725d3c61304b1 0x18c0474ba98282 0x16c42f84bab80d6) (w 0x240e48b8902975b 0xc8a5d7c6631599 0x3ec21f83b3004e 0x199c3454bb1818a)))) (q (q (q (w 0x2ed631e86c29767 0x2ede0e581cd0d45 0x2ee60e581cd0d4d 0x93c126821f0511) (w 0x1cfc3f985909777 0x2efe00d8520977b 0x117a5e0c73f0f3d 0x16425e1c641068a)) (q (w 0x1b1c4f04bc58356 0x2f2630b853e978f 0x2f2e0e581c904bd 0x2f362c583070fb1) (w 0x1a1a5e7c2a91765 0x2f462c58399147a 0x2c5a5e9c0390a7d 0x208a5eac1cd0392))) (q (q (w 0x193c28e8bd78fba 0xf2429d4bd98a06 0x2f4e01b8bd297b7 0x182a5eec2c704b1) (w 0x140c28d4bdf8b92 0x2efe08b8bbe97c3 0x2f8e1cf83a50a41 0x2f9612686290d31)) (q (w 0x1a925f3c7310ff1 0x146a5f4c2cd0cd6 0x172435f4beb874a 0x2fbe1a2854697db) (w 0x104c21f4bf18b92 0x2fd62bf869497e7 0x20425fbc58d0a41 0x1a225fcc6810a26))))) (q (q (q (q (w 0xb40074bfb947a 0x2ffe342852097fb 0x5ea600c4231021 0x2dbc5dd4b8d971a) (w 0x300e16386a496df 0x1f62602c4cd08c1 0x3012603c399073a 0x30260658c05864e)) (q (w 0x2782605c66b0d45 0x1fa44114c0d8b9e 0x16744a84c0f8c9e 0xe744734c11857e) (w 0x1fdc2c74c138732 0x200c2e14c158eba 0x1b0c1378468982f 0x3066158874c84df))) (q (q (w 0x306e0f781f50e5d 0x30762e6815f0a91 0x119260fc6250d85 0x3086322834701ba) (w 0x1b1c608898d0d79 0x10242144c118ce2 0x240e47989029847 0x1a1c54cca990a35)) (q (w 0x14fa612c58b0732 0x140c2ac8b85078a 0x104c5e14c278286 0x79c0d14bc388da) (w 0x189433a854d0a8e 0x30a634e86990b3a 0xc8a615c3450705 0x30b621d843d075e)))) (q (q (q (w 0x153a617c6750d2d 0x4f40bc4c318b9a 0x30d63ac87ea9867 0x294a37ac6f50e39) (w 0x11bc21d4a53922e 0x16bc3534c378826 0x30ee1eb86c29873 0x30f6234862b0a99)) (q (w 0x2dde5bb82a51481 0x3c261fc33f0729 0x22a620c24d168a 0x2fc0074c438406) (w 0x247e209891e988b 0x311e4bb83250701 0x592481c2d31205 0x31262a6854703ce))) (q (q (w 0x312e1c1802306f5 0x10f2626c32506f5 0x2dac1244c4f817e 0x31460f485de96d7) (w 0xdf25c9cb9313c2 0x124c33e4c53807e 0xd1c06e846098ab 0x316620d800e98af)) (q (w 0x287a62dc6630d41 0x13144884c5d8b9e 0x28fc1244c5f8b36 0x18bc1264c61818a) (w 0x1b2c32b4c63968a 0xf4c2f04c658c66 0x2f6e1958bda98cf 0x31a617f858b0a35)))))) (q (q (q (q (q (w 0x14ea635c3b10645 0x1dec3fb4c6d8b8a 0x6c400d858f061a 0xc1c4734c6f8856) (w 0x31c647a89410b16 0x31ce167814704b1 0x14ea63ac14904b9 0x9ca63bc3c1077a)) (q (w 0x15fc3474c7982a2 0x2fc631e8bf098f7 0x192256ac61115a9 0x115c2a44c7d932e) (w 0x18cc34f854708af 0x32061eb835298ff 0x1341ea845d06a1 0x320e05280ea88bb))) (q (q (w 0x197a642c3150269 0x1e5c41f4c8788f6 0x196e369865a9913 0x1fa4d4c6cd1351) (w 0x25721eec3dd008a 0x266a4aec5810cc6 0x18fc52b4c8b880e 0x323e36a8694991b)) (q (w 0x1102648c5610c91 0x165434a4c938976 0x2ddc40e8648992b 0x2c163218b0496ef) (w 0xda264bc58117f5 0x1045704c998602 0x326e2cb860c95c3 0x112a64bc2af192d)))) (q (q (q (w 0x2a643474c9d8c22 0x146a54cc2af0b02 0x159c4354c9f8afe 0x15cc3244ca190ce) (w 0x16cc195853a9947 0x329e2d886a6994b 0x21a2654c0d711c5 0x151a655c8650ac2)) (q (w 0xc5c6424cad864e 0x1b6c3ba830c990b 0x32c6037808e995f 0xf142dc866b12c1) (w 0x245c22486a70d4a 0x2ac446c4cb391de 0x166409785269563 0x32de2b9886a996b))) (q (q (w 0x192265cc6350cb1 0x141c2934cbb9036 0x32fe2838524997b 0x1192587c1e9161d) (w 0x32142204cc18826 0x330e0b18a92990b 0x87c31c80e51499 0x3316368865881cb)) (q (w 0x1a82663c04b02cd 0xf1c1e64cc98b6e 0x23bc2db8329078f 0x24ec29d43cd922e) (w 0x16544918cc49997 0x47c3868794998b 0x333e49d853e999b 0x10e241dc83b0be1))))) (q (q (q (q (w 0x18cc5be4cd18826 0x1af45878a2299a7 0x261266ac98d0d7e 0xc5421c4cd78602) (w 0x11dc6424cd988ee 0x336e235896e990b 0x2a1647787e31509 0x1a7266ec1db02cd)) (q (w 0xff43064cdf8976 0x338e54586a299c3 0x238a672cac30859 0xaf451c4ce7899a) (w 0x330606e8cc09473 0x33a628185530a39 0x24b6331892d0d45 0x11c4675c3fd09f9))) (q (q (w 0x120c244842a99db 0x33c656d864c99df 0x206a679cbd70c91 0x96c3268cf591e6) (w 0x33e6283863099ef 0x1f6a67dc2110471 0xac21d47db855e 0x25042144cfd8872)) (q (w 0x9241118bfc99ff 0x1a8a680c43f049e 0x19323e5c2f90f96 0x11c427a4d039036) (w 0xc5c2204d0587fa 0x2f5c28d4d078186 0x100c27d4bd78c96 0x1132685c6d51a13)))) (q (q (q (w 0xd042a34d0d99e2 0x344631d85d51a1f 0x344e31d85c90d71 0x2fba039c0731201) (w 0x139435f4d158c82 0x192a68cc5cf1a2f 0x33fc40e4d1b8ade 0x19042324cff8c9a)) (q (w 0x347e0df81329a3b 0x251a690c5d50aa1 0x148c21f49478c82 0x349618a843c9a47) (w 0x3132693c4c90d35 0x11c42cd8c4d9896 0x26c2694cce107fa 0x205c3dd4d2b8ce2))) (q (q (w 0x27564ea87e0902f 0x13f2696c6d31361 0xf542324d2f87e6 0x11bc2314d3188c6) (w 0x1d0c11c4d338c6e 0x1b146694d359022 0x34de31a865699a7 0x10f269cc47912e9)) (q (w 0x14ea69dc43b075e 0xa6c35e4d3d8b5e 0xb4c35142a18542 0x117c02684629a7f) (w 0x18dc209846f1a83 0x5841ed85e09a87 0xe526a2c54d0a8e 0x119423083d10832))))))) (q (q (q (q (q (q (w 0x18dc23a838312ee 0x195a4bbc0410096 0x351e31b84730dae 0x11cc58084611a8a) (w 0x18dc1a7854d0096 0x352e2ca85269a93 0x8446a6c2d304b5 0x354611f85269a9f)) (q (w 0x354e1f184cd09e9 0x1af26aac6210cad 0x18cc6abc6b918a2 0x356e3ac89c89ab3) (w 0x82c3054d5d8fd6 0x358605882389abf 0xe1267bc61319ed 0x125421d4d6387de))) (q (q (w 0x15e43274d65893a 0x18743138d409acf 0x35ae10887969ad3 0x26726b6c3f509ed) (w 0x7843014d6f8162 0x35ce18a84409ae3 0x30ba6bac4170875 0x7743044c2f8b2a)) (q (w 0x35e60e185aa9aef 0x14a26bdc4171a49 0x13744d14d7d8a0e 0x35fe16982f89347) (w 0x360626f86770941 0xeb421c86270d29 0xac45134d838752 0x36160e085aa944f)))) (q (q (q (w 0x1a3a6c3c1fb0be9 0x25dc2a64d89855e 0x141c1a286371892 0x362e160895e92ef) (w 0x18126c6c1390315 0x173c3054d8f8ba6 0x364e1a9845e9b23 0x19226cac15b031d)) (q (w 0xc546684d978ada 0x366620c846299a3 0x18ac2948d1f0a49 0x36761fe84f69b37) (w 0x63a6cfc3fd0709 0x15fc2fb4da182b2 0xf8c27d4da38d36 0x1b544af4da5899a))) (q (q (w 0x165436386949b4f 0x128c5fa4da98ce2 0x8cc3cb4dab8a36 0x36be25d84389b5b) (w 0x36c625d86c91221 0x11226d9c15904ed 0x13946064db589b2 0x36de38b814e981b)) (q (w 0x9226dcc1bd0265 0x4ac4fa4dbb84fa 0xfc462e4dbd84fa 0x316262ec6cf071e) (w 0x19042308463069e 0x130403880f298b3 0xb24049874c9b7f 0x370612c8c7304ba))))) (q (q (q (q (w 0x370e0958221048d 0xaec2e682010c09 0x8040c84dc58d3a 0x190c1394dc782aa) (w 0x34362038d0c9b93 0xc9601584370649 0xda221bc63b0a8d 0x372e591832f02de)) (q (w 0x37361d284830719 0x153a500c6431401 0x25826e7c5c90c76 0x195a6e8c2dd05c6) (w 0xb40994dd388f2 0x375e29281bb1bab 0x1a543128dd98a4e 0x376e368859512be))) (q (q (w 0x2f5a6eec5071029 0x15746524bd78b02 0x2cc05a86e6994b 0x12bc20c89a29bbf) (w 0xfb41fa83949347 0x15842b988c49bc3 0x32364c68c8c9bc7 0x68a6f2c90704b5)) (q (w 0x1a6434a81c1052a 0x1f563ea82389bcf 0x253a6f4c2b30d15 0x2ea4090494f8972) (w 0x1cac372870d01b2 0x6bc3474ba98e5e 0x23d44bd82b3046e 0x6740d082c49bd7)))) (q (q (q (w 0x97401d844c858b 0x209c40d875911de 0xef419d4ded81b2 0x1d5c3dc88e29bdf) (w 0x37ce4878df181ae 0x1ec26fac76905f1 0x11f44d447b1880e 0x37e62518ad69bef)) (q (w 0x259a6fdc0c7169d 0x11b448f496781ba 0x37f6180851e923f 0x1472559c15f1565) (w 0x252c2254dff8afe 0x32ee4798cba9297 0xa22700c12f149d 0x11b46924e0382d6))) (q (q (w 0x18ec52b4e058826 0x141c5f74a578b92 0x381e1d0836497df 0x1afa597cb2f0a79) (w 0x1962704c5af099a 0xec41904e0b8d96 0x26a2707c0231c1b 0x1b3432c4e1188e6)) (q (w 0x1a2270ac6331c27 0x1b3c5f64e178b1e 0xc042b68b7697db 0x30c60aa8c3096ef) (w 0x152470cc3d706a1 0x153270ec8151c37 0x15d43254e1f8692 0x388e1d685249c43)))))) (q (q (q (q (q (w 0x9ca712c5c918fd 0x20bc5664e27844a 0x1972714c6631022 0x195a715c6390502) (w 0xa944ca4e2d88fa 0xedc0e185a8932b 0x38c626186989c5f 0x26ba719c627087d)) (q (w 0x132434c49af8162 0x25ae4b582369c6b 0x13fa1e8c3d109fd 0x2aca71bc3fd08ee) (w 0xa945ca4ab38c86 0x38e60168320972b 0x38ee2cd83f90c19 0x38f6209846b12e9))) (q (q (w 0x2a1a71fc3f909fd 0x128c67e4a8b9516 0x35e61db8d789c83 0x392192c3af0649) (w 0x104c69940e584fe 0x295e3638a569a67 0x2c82668c46d19a1 0x155458b4b218aaa)) (q (w 0x360e1d58d829c87 0x3302722c63519f1 0x1b446624cc18c8a 0x259e3228966998b) (w 0x2e8a3e8c4770fa1 0x15545ec4ba38aa6 0x31c62538c7097b3 0x3092608c63f1821)))) (q (q (q (w 0x18f45c94c258736 0x2f5e2b38bd69727 0xf32137c63d04dd 0x18fc66a43cd89aa) (w 0x34a636a8d2899ab 0x152e2a5861f0a9d 0x2f322a7c5591709 0xe6c6034b85894e)) (q (w 0x2f461cd8bd0979b 0xf32603c4a71825 0x15bc45d43cd87ca 0x4544b64c138ac6) (w 0xebc1d980f69c8f 0x27fe28189fe9c93 0x348a6c5c4c31b15 0x1a6434e8be50c4e))) (q (q (w 0x348e06282c10992 0xddc30585d30729 0x4d42d48323030a 0x9240d1802d0762) (w 0x19cc0df843b087e 0x1a7431386290cea 0x314160897317ca 0x2bac6554e4b8992)) (q (w 0x28ac5ca87c49957 0x20744a088eb0f92 0x3ea726c56d0c9e 0x2f4c3a64e2f9c5e) (w 0x8dc0e5828d0126 0x27ec12e81750476 0x8443ac87250de6 0x6a411b474d8286))))) (q (q (q (q (w 0x1c94379874d02ea 0x5d23a6c1430422 0x15645ea81d70dea 0x1b9237ac54f0286) (w 0x97400d8bd30126 0x23ac479823b0a3e 0x84438f871d12f6 0x50c2ac81150a06)) (q (w 0x1d34009823a97a7 0x186a3a6c2110de6 0x1b9418586650816 0xd7c1d085e9178a) (w 0x147c28e8a0b002e 0x5d401a874d0fc2 0x1dec3f98bd302ee 0x14fc613872f0dbe))) (q (q (w 0x1bd428181430ab2 0x1bd62a781150422 0x104633684110c35 0x199c1858b750c35) (w 0xe843ca8bbd0eee 0x1b6c2048b6c9417 0x282c33684110c36 0xe842f481ab0dea)) (q (w 0x1f8428f851d06be 0x5d42a78c270e9a 0x156429f8177006a 0x8ea208c5030286) (w 0x1b244f046f5823a 0x2db63678d089417 0x2f4e31c82810cb1 0xa94215897f0479)))) (q (q (q (w 0x1a5e34a86970946 0x4d407c800b01d5 0x12dc4b940f9968a 0x372c28f497f8ce6) (w 0x1eac3f1878d0fba 0x140c2038a2b0f4a 0x393e1d8869c984f 0x11fa728c3af1c71)) (q (w 0x394e27c84fb07fa 0x72c4fcc9f90a79 0xcbc29d41cb839a 0x18c272bc5031cab) (w 0x1a7272cc6710c7e 0xe5272dc59d057e 0x397e2578e5d897e 0x17440e08de7167d))) (q (q (w 0x166c1ca84df13c2 0x303472f89570d2a 0x11dc27a4e618ce2 0x18544cd4e6387fa) (w 0x3996197844c9337 0x185417f85830a35 0x31e0638c449ccf 0x31c21f83710875)) (q (w 0x18f420c8468988b 0x34410c825c9cd3 0x129c51784289cd7 0x3062736c8f51282) (w 0x10ac214868b0036 0x171a60cc8f51282 0x1bfc05b4e6f83a6 0xefc1b54e718db6))))))))) (q (q (q (q (q (q (q (q (w 0x48a739c329142e 0x15b444e4e75834e 0x18c25aacb55117a 0x2b32356c6ad0d52) (w 0x2a5c2a84e7793e6 0xf4427c4a978c76 0x1b1636289e087a3 0x39e606880d91ce1)) (q (w 0x10ac218830316e9 0x1a6a73dc6850b0e 0x138c2344e7d8986 0x130427d4e7f8c7a) (w 0x74c2fa4e8187f2 0x18446644e838392 0x3a162358dae9993 0x3a1e1f684e509f5))) (q (q (w 0x36ea744c8eb0f79 0x26f43264dbb843e 0x12c0278460937b 0xfc02184609d17) (w 0x2a2654486a69d1b 0x14741d0858512c1 0xd145504e8f8a3e 0x35c12f4e918c82)) (q (w 0x133c3504e9385ca 0x33dc3514e958cd2 0x3a663c2833a9d2f 0x3a6e26784d512c1) (w 0x3a7641c877105f1 0x195a74fc62b087d 0x2072750c6370da2 0x11bc42947d98fb2)))) (q (q (q (w 0x1b445e94ea390b6 0x1b9438c814c9d4b 0x3aa6199853e9d4f 0x2d8a755c8fb04ed) (w 0x6d43034b638a0e 0x154c5974ead837e 0x1bda757c5030b62 0x1b943884eb18db6)) (q (w 0x224a75ac1211d67 0x3ade5e986590c66 0x52e39587170295 0x335a32dc4730cb5) (w 0x18d44654cd78a06 0x36c2314eb98c66 0x183275dc41b0c8a 0xebc7274ebd8b2a))) (q (q (w 0x3afe08a823a9c9f 0x15fc2c0852b10a9 0x840c54ec18c5a 0x70407d4ec38322) (w 0x28dc2a54ec58386 0x2ab6556851a9d8f 0x3b2639f87bf0951 0x8dc11c80191d69)) (q (w 0x1a841df85f09d6b 0x202c40d89170b6e 0xca42244ecb9046 0x377c3b04ecd89aa) (w 0x28ca767c32f0662 0xd3c2a64ed184fa 0x39c2769c64102b6 0x7342e14ed58126))))) (q (q (q (q (w 0x3b664c686c29daf 0x36ca76dc2fd13c5 0x7c1be4db38c86 0x37ea00fc3170882) (w 0x190c5b14dfb84fa 0x3b7e02183509dbb 0xcea770c0b112b5 0x27ea771c7950f06)) (q (w 0x198c47e4ee58286 0x3ba62d8895c9dcf 0x1a8c46f84d3155d 0x3bb62c489609dd7) (w 0x9d2777c14302f1 0x1472663c273198e 0x120c4b049d593aa 0x3bce19783649de3))) (q (q (w 0x3a6277ac63b0d75 0xac1904e998dce 0x149c6ea85249def 0x3be620787969bab) (w 0x27e015809f001d 0x209c40d875914a5 0x29de2398a7694a7 0x33f2742c4131d09)) (q (w 0x10a277dc4bb0826 0x87c1394efd8946 0x3c06223825e9dff 0x3c0e0d681b10a39) (w 0x3ba2498c93105f1 0x377c6e64ee98aa6 0x1a2459481490b76 0x27ec35189530472)))) (q (q (q (w 0x23cc48b897b11ea 0x84417c87690ed6 0x3c16157866305a6 0x3c1e10982150de1) (w 0x1d640a18bc91391 0x2f2640d87e3104e 0x2ac2784c30113fd 0x3ac402c4ab1865e)) (q (w 0xce406c8ad89d63 0x3c2e386872a95b3 0x3c3633284a50d0d 0x5d2787c623048d) (w 0x1d647804f118de2 0xb4c4138bc914a6 0x16d44b04f018286 0x309e2b28c269e27))) (q (q (w 0x37d647981fb1be9 0x395278ac6630d11 0x24c75a4f178fc6 0x844772823904b6) (w 0x283c5138acd0292 0x1bcc3ac8663055e 0x3b9c41f88f5108e 0x185472a4f1985a6)) (q (w 0xbc447e4f1b91b2 0x20144218acd0be6 0x1f943f187e911ea 0x3c7633185b10b02) (w 0x292628d8a4906c9 0x3c7e2c2858312c1 0x28aa40cc9071031 0x3c863438a2d945a)))))) (q (q (q (q (q (w 0x39524efc9df150d 0x277c42086150fce 0x277e19785b1150e 0x2b32791c115046d) (w 0x255417c4f259d3a 0x1241a949559dce 0x3ca6180842c9e4f 0x8da795c0290265)) (q (w 0x12946114f2d8426 0x1122798c3011e5f 0x3cce197840d099e 0xfaa79ac6f10a7d) (w 0xc2428f4bc19782 0xce45904f37822e 0x13543ca4f39828a 0xb346054f3b899e))) (q (q (w 0xef466484489e7b 0x3d061ff84f69e7f 0x3d0e39581410dc1 0xbe27a2c1fb0bed) (w 0x120c3434f4783f6 0xaac3444f498cca 0x146411b4f4b8cce 0x3d3e13e82789e9b)) (q (w 0x1b827a8c1a912c1 0x198c5434f538026 0x140c1808bd69eab 0x3d5e0fc82f897af) (w 0xbec4ce4f598562 0x3d7601a86e09eb7 0x17da7afc7270e29 0xe6c2f84f618736)))) (q (q (q (w 0x207447a85870d0e 0x24b27b1c8231016 0x3d7c0a64f658b62 0x3d9e058843a9ebf) (w 0x3da616b82cd0e5d 0x39b255ecabd11f9 0xf141c64f6b880e 0x1d1606187449edb)) (q (w 0xbe21b9c3730a59 0x183c29e4f6f9332 0x3dce2d88a871ee3 0x1b827bac1411ce1) (w 0xb243954f7781b2 0xbe40b689fa9ef3 0x2b660a48ad89ef7 0x3df60e781d70a79))) (q (q (w 0x84465dccbb04b5 0x3e060d885f69eff 0x454281874d02ed 0x24fe180893e8e9b) (w 0x17d27c1c0b50dc1 0xec0bc4f85878a 0x3e127c3c33b006a 0xefc2fa4f89877a)) (q (w 0xffc6584f8b8792 0x112401c8ed49963 0x206c477840715be 0x16e45c84f8d8c9e) (w 0x26c3348e951022 0x1e1400387410e36 0xe448b8f870f02 0x2e4479f8f849723))))) (q (q (q (q (w 0x2e464778449122e 0x3e1c3c080cf000d 0x2b7c2248f890072 0x202c203842d0612) (w 0x250440d88ef1046 0x193c4138725103a 0x16041f485f69f0b 0x1cfc3cf87bf0956)) (q (w 0x7ec7c28cef1f16 0x10ac1cf88231016 0x20744a08407085a 0x1b245be479f8c9e) (w 0xa4414782f89f0b 0x1b544d84f89843a 0xc1c5f584289363 0x2c841e285c497d7))) (q (q (w 0x2f145ec816d162e 0x2c865ea87f91006 0x11245e2c3c518b5 0x1f0c2554bd989aa) (w 0xe2c2554f8f8eb6 0x3e4e33289bc9f23 0x130407d4f95894a 0x3e662c686889f2f)) (q (w 0x8727cdc3070851 0x7240a7421d8522 0x5da148c17702f6 0x1efc2554f9d8076) (w 0x3e8636a8ebc9f3f 0x23446c5c6d51b15 0x199c70b4fa39186 0x129439f89610fe6)))) (q (q (q (w 0x3e9633386889c2f 0x48c0bc8195029d 0x3e7a7d3c2911cea 0x235a7cfc73f1c2e) (w 0x39d40bc4fa39f46 0xd7c6574e7582ee 0x14e43534fa9802e 0x316c1e289609f57)) (q (w 0x198c7b5838c9f5b 0x8f27d7c4cf09aa 0x3db27d8c2ad0236 0x3da435286a7090a) (w 0x75c7d64f6d8dca 0x29aa7d6cc5b15c6 0x206c7d9c485122e 0x19844d84fb58c9e))) (q (q (w 0xcd45c886a110b2 0x1cfc60d80d1078a 0x12ac3df879b0db6 0x112401c839f122e) (w 0x209c392885d11de 0x2b7c21588231016 0x250421683010612 0x245c5f48407103a)) (q (w 0x3e625c8c64f1036 0x198c7d68f998562 0x23d44258be91722 0x206c4778449122e) (w 0x2504215842d073e 0x3ed4203864f103a 0x193c40e89410856 0x1b246954b91880e))))))) (q (q (q (q (q (q (w 0x34ae425885f10ba 0x1b9c7c481fb1641 0x140c408809b0dca 0xad417c4b218fc6) (w 0x145402c8290856b 0x1e14408871b0dfa 0x2c8474c833b0136 0xe7c47784490072)) (q (w 0x5d408882b48a2b 0x204412a82171836 0x3a643b285030286 0xe428a80d10dca) (w 0x121425288ef0892 0x206c56f84070716 0x193c41387250ee2 0x1b9a12ac3010612))) (q (q (w 0xad601c838d019e 0x286c312898d0d75 0x1b3c1fe85c9086e 0x213c426879f10b2) (w 0x20744a0842d0602 0x215c31d84070c9e 0x217c15a83351952 0x1124193839f15be)) (q (w 0x954184881b11de 0x2504215842d1722 0x956203864f103a 0x204215ac3fd06f5) (w 0x121474a833b0a6a 0x1f0425589170716 0x26c3ba87770ee6 0xe41cf8caf061a)))) (q (q (q (w 0x3e9a28ac8ef0892 0x1cfc3ca87090e2e 0xca41af832f1f66 0x112401c839f0a2a) (w 0x39cc3ca451591de 0x1b847d48caf090a 0x1c9428a80d112a6 0x20943c78917104e)) (q (w 0x23bc2248039073e 0x2b7c203864f1036 0x1bf61ff8fa08a2b 0x5ec0f681fb10b2) (w 0xc0c00b801d109e 0x209c392885d0a2a 0x53a28ac8550c9e 0x6bc38d81750a72))) (q (q (w 0xac41e28689071a 0x2384331819503ea 0x14542528fad18b6 0x23d4413872517d2) (w 0xe41cf8917103a 0x193c40d88ef0892 0x34ac28acadf080e 0xe40678cae8ecb)) (q (w 0x1b9c0688fa68ee7 0xcbc1c687130e36 0xe43b9832906be 0x2db42cb89088ee7) (w 0xffc367860d1d0e 0x5ec0f681fb10b2 0xc0c00b801d109e 0x217c3b284a50ee6))))) (q (q (q (q (w 0x209c3928adf0a2a 0x128c40d88ef0892 0x2504215842d073e 0x2154203864f103a) (w 0x1d9661c854a8a2b 0x220443b8da910f5 0xaa47cf477390fe 0x3e923cfc4a512c2)) (q (w 0xca44f147c18552 0x95428a4b218606 0x14562838af884ab 0x258257cc6e71ed9) (w 0x1caa5c8c335027e 0x1b1c4b94c399b6e 0x14544624db78ce2 0x58c2a64515917a))) (q (q (w 0x198460182749ce7 0x640bd4c038c3a 0x1eb476b4e878026 0x3e3474381fb03ea) (w 0x1a9c52983c503a6 0x209c3928f0105a6 0x2fa420388ef0892 0x294e327881b122e)) (q (w 0x1c5c14882d91f55 0x5dc0f781f50e56 0xe400980191d0e 0x9545f48a531daa) (w 0xe448b88270e4a 0x193c40d88ef0892 0x1822529cadf080e 0x9ec35b898d1d8a)))) (q (q (q (w 0x18fc2018b6d0d9e 0x217c4268859043e 0xca45e0836c9e03 0x7ec09c8f009edb) (w 0x64743817703da 0x128c0588f8d0026 0x209c3928adf0196 0xf142f841778c9e)) (q (w 0xab411e4f01877a 0xbc45284f89821e 0x7411d823d02f6 0x74c3954f9f802e) (w 0x1a9c11a82ad02ea 0x1b9460d82d905f2 0x3e8605a80b30dc2 0x3e241cf8f9f15f1))) (q (q (w 0xab46bf4af9885a 0x1b84372872b1836 0x43c0d4823c9aff 0x3e7c5dc872a9f3f) (w 0xf14334838c9773 0x3ea27cfc6a70d4a 0x8f40bd86171e06 0xb9c395810f0476)) (q (w 0x2ee65f48bb91f3e 0x7bc17887311f3d 0x19a41e28f8e85e3 0x5e27d4c6a50d4e) (w 0xc341af832f029e 0x3da4395877b0e2e 0xbc61788fa905ae 0x23e459082dd133d)))))) (q (q (q (q (q (w 0x256c08a810f195e 0x1bcc3ac821101a2 0x112401c8917104e 0xe7c56f881b11de) (w 0x2504203842b085a 0x3e8247cc64f103a 0x19a44084fa197d2 0xc0417e8b211d9e)) (q (w 0x35fa7d5c0b3080e 0x1dc45f48a0f0276 0x112401c88270eb2 0x245c56f840711de) (w 0x2cc05a864f1036 0x44c47c4d7f94a6 0x1c945dc48f992b6 0x245c47588270de6))) (q (q (w 0x2504215842d073e 0xe437386e1103a 0x193c40d88ef0892 0x1f225dccadf080e) (w 0x2e5621487c5172a 0xa427d9c5b90d4d 0xbc27dac35f065e 0x112401c872517d2)) (q (w 0x10b41cf8adf11de 0x20744a084070856 0x1bcc11c881b122e 0x3eb2178c64f104e) (w 0x8e417884a50556 0x4540878bb9042a 0x112441386f30226 0x10ac216839f11de)))) (q (q (q (w 0x245c40e8941080e 0x2be2178c64f1036 0x1c94178823b042a 0xe448b88270de6) (w 0x2b7c40d88ef0892 0x20744a084070856 0xe47d042f18c9e 0x209c392877105e2)) (q (w 0x2b7c20388ef0892 0xbc6327881b122e 0x193c41386f311f1 0xbc652982f11afe) (w 0x1a8410e83c50eb9 0x1a9247cc61314a2 0x10da529c66b051a 0xbe257cc5c90a0e))) (q (q (w 0x8bc3958c1b05aa 0x1e4c24288110426 0x1b94657832f1642 0x101c08981150dc2) (w 0x5ea5dcc039073e 0x306c7da8d7f9d62 0xe400386e50e2a 0x5c17b817a9f43)) (q (w 0x8ec11e82131f42 0x1c943b88f891772 0x10ac21688270de6 0x23bc224881d1282) (w 0x2b7c203864f1036 0x1de4194830c9773 0x12ac3df87c30e7e 0x1d743c94779873e))))) (q (q (q (q (w 0x3eb6194832f0f87 0x27c43ba83350a09 0x1a0c4088fad061a 0x2ee2282c39f0ef2) (w 0x95612a8adf019e 0x1b9460d8eb102f1 0x1dd416587368eeb 0x204476787930a6e)) (q (w 0x1b942038485090e 0x8cc08a80b50166 0x1bc43ba4779846a 0xa9c242866e8eeb) (w 0x9ea5dcc2371022 0x7c43954eb18c7e 0xe942c941f783ee 0x129c25287949f5b))) (q (q (w 0x3ee62ca852c9f6f 0x8c460d81b30ee9 0x3cb20d9c6e50426 0xb543954f2d8556) (w 0x5c41b64fbb8596 0x3eec25582f90736 0x1f1c08782350ef2 0x53a7dec4271bbe)) (q (w 0x306c0ba82f905aa 0x2ee47dfc2130462 0xcbc6ef84071f7a 0x3dc439b4bb99d9e) (w 0x3f474c8fbd8b8a 0xe1c0b681ef1836 0x1de47dd84ab05f2 0x1f8c0878233046a)))) (q (q (q (w 0x24c05a86e50dc2 0xe46ef87c71006 0x3e461c38f908ef3 0x3eec15382130e6d) (w 0x121c6bf81f51836 0x3f0637286e1090a 0xab41538c1b1e21 0xe9c1d281b3046e)) (q (w 0x3a643728fc10956 0x3eec7a343a79f22 0xe9c08782350ef2 0x1dc440d881d1772) (w 0x1e3c41386f30e4a 0x1b943708649104a 0x1c38a8ddf0f8e 0x1de60498039016a))) (q (q (w 0x163c17c8fa51835 0x3efc11b4bb99f76 0xcd46c38bb9021e 0x129c1c683bd078a) (w 0x1dc43bc82af1f2a 0x23d441386f30e4a 0x1924411880b103a 0x377c3fc86e50dc2)) (q (w 0xe405a80070e2a 0x3a0c50447798126 0xe9c2c8872b06c2 0xa4415782ad054e) (w 0x1f144ff87c917c6 0x206c2138779022a 0x23ac41386f30e4a 0x1924411880b103a)))))))) (q (q (q (q (q (q (q (w 0x377c3fc87c70dc2 0xe405a80070e2a 0x306c17c43a78126 0x20445908fbb0cda) (w 0x3ed40878233046a 0x1b842038ecf05fa 0x2d400387150dca 0x7ec07e8fbc8cdb)) (q (w 0x1dd417c819902da 0x43c11982351f76 0x5b604986e10fc6 0x8dc3bac2a71f41) (w 0xe8c74c816d0366 0x19b465783870742 0x377c4018093016a 0x306c6bf416d8072))) (q (q (w 0x28ac3ba82370426 0xe9c214816d022a 0x1c943b8881b080e 0x20744a088270de6) (w 0xe405a86e50c92 0x3f439b416d8126 0xbc40b641b38206 0x206c477844904aa)) (q (w 0x5b656f84070c92 0x6c21481771095 0x250412a82f11f1a 0x5b42038649103a) (w 0xe3438d814e82db 0x32ba0bbc329065e 0x956215842d073e 0x2b7a178c25705f1)))) (q (q (q (w 0x5b60b683a381ae 0x3e3a1d3cdb70a29 0x26345be451589ae 0x1a5444685a30c7e) (w 0x1452336c671192a 0x10b4215839f19de 0x193c40e8941080e 0x1b2433688548a2b)) (q (w 0x17ec15d869c8eeb 0x18fc50584fb0ba2 0x1b2444488bd0986 0xbf41988b208ef3) (w 0x278414a89629773 0x14940dd861f167e 0x19c457685951f72 0x4145dc844c92c7))) (q (q (w 0x32be059840709a2 0x1b243bc84c30cd9 0x3546ef466d899a 0xbf45dc838d089a) (w 0x21723bcc0b3080e 0xe52336c16d0cda 0x323c1f88d7f8ce6 0x130c36a8e8109f6)) (q (w 0x235c46188d10b2a 0x19b60b684cd0cda 0x2ef43fb879b1f21 0x33bc7c48be30b22) (w 0x454203842b0f7a 0x113401a8f9c8f37 0xe346ef8db781aa 0x3b3e20384d709a2))))) (q (q (q (q (w 0x3e3608a8f11860e 0x3e3447589411729 0x1c9440e84070d92 0x193c40d88ef104e) (w 0x2504475879b10ba 0x193c41386f3103a 0x19b6336885f02da 0x19b43cdc4d902d9)) (q (w 0x2e5608482f88cdb 0x33bc7c6c39f1f1d 0x7ec7c5842b085a 0xe641d085f69f3b) (w 0x3e2c65789f11f43 0x3d82657c4d1016a 0x10a47b0cf8f074a 0x3e2c20384d1195e))) (q (q (w 0x960128db8995f 0x36e67c584831ec1 0x101c0fd8caf1f39 0x23bc40e894102da) (w 0x193c411880b1036 0x354226466d8cda 0x3d86378853c995f 0xc246e682150dcd)) (q (w 0x10ac21687bd0476 0x373620384d7022a 0x20744a088eb1e22 0x23bc08a8db70de6) (w 0x193c41387251036 0x120c2554f11880e 0x1f1c788842917c6 0x4546db8dcd1bbe)))) (q (q (q (w 0x1c940b684070cda 0x23ac4a088270de6 0x193c40d88ef103a 0x3c463ac880c8cdb) (w 0x193c7cec8270422 0x172477a466d8cda 0xe347c5858e9f6b 0x1b9c0f787f31f7b)) (q (w 0x44c7c487f10db6 0x3efe11c8215047a 0x25840298c1b1865 0x1b7a619c9f10eba) (w 0x163c0bc87f303de 0x11346c38031006e 0x30cc1e183bf0792 0x84c3448fbf1867))) (q (q (w 0x8f411c81130c26 0x7627dfc2af1f12 0x3efa0b8c17102de 0x10ac2168cef094e) (w 0x23d441386f30e4a 0x208c405881b11de 0x101c327881d1282 0x1a341d08ece83b3)) (q (w 0x8cc1188613084e 0x3f062538ece9f7f 0x1c941198fbf0852 0x206c47788f5104e) (w 0x101c327881d1282 0xe847de4fbf83b2 0x306c7ca8deb0d1e 0x207447a82af179e)))))) (q (q (q (q (q (w 0x1fe432788231016 0x141c2e485489f7b 0x1b947de4fc38c76 0x3efc05980b51bbe) (w 0x30ca7dec1d9084e 0x2f3c7ca868f0742 0x23d44138725080e 0x202c40d88ef103a)) (q (w 0x43c11a864f1046 0x209c39288ef1b6e 0x193c40d84271f7a 0x19b40ec80b5080e) (w 0x135c1c64c3382da 0x14c1b44fbd9bbe 0x7ec70b4fbf8662 0x385e5ca84a703de))) (q (q (w 0x23d4413877109ae 0x43c11a864f103a 0x76461984291f82 0x23bc413872502da) (w 0x20744a0866d1036 0x37320ecc4070c9e 0x4545c28db71d9e 0x1c940b6840703b2)) (q (w 0x23ac4a088270de6 0x193c40d88ef103a 0x50c2a041d98cda 0x30ce26b8fb68cdb) (w 0x1134732835f1f4d 0xc34373809b06bf 0x394e72988589b9b 0x32ba28ac51502d9)))) (q (q (q (w 0x44f88caf8662 0xc343bd87109d9f 0xc401b836b1cea 0x41e183bf089a) (w 0x39d401b844c9f4f 0x27c4388833100a6 0x3e9e0008fa70eba 0x1dcc7e0c1fb1b71)) (q (w 0x1dd47d14fc58946 0x3f147e084a3099a 0x1dd632788231016 0x12bc25f8c0d0729) (w 0x2204364877310f6 0xe640d88b868ee7 0x7ec6c382f90be6 0x1ae416385af0ee6))) (q (q (w 0x19c4364863f0d7a 0x278a3b9c88110e6 0x3f0626884d71f4e 0x24c388871906bd) (w 0x3f045a48fa713e2 0xd7e26884d70036 0x22327e2cc1110b1 0x1b247e2888912c6)) (q (w 0xbec42e84cd10be 0x7ec7d0835e92c7 0x135c268877312c6 0x209c3928771099a) (w 0x20943c7881b11de 0x1dd421488231016 0x193c40e894110ba 0x18942924773880e))))) (q (q (q (q (w 0x5b426c87728eeb 0x3b8a28ac51503b2 0x11340a182191642 0x35c26b8a55101a) (w 0x1d6452a8141080e 0x33bc40d88ef104e 0x101c215842d073e 0x1dce327881d1282)) (q (w 0x258e31d85d71415 0x39c2590c0d11715 0x21ea5c5c1fb1d0e 0x21dc44088791f86) (w 0x6c5dc8e9890ef 0x128c1d38fa29d33 0x2e2c43b8e990852 0x2c8409c81410286))) (q (q (w 0x1c943ac82d114aa 0xc9c40e8941104e 0x206c47780d7089a 0x13643b984070c9e) (w 0x233a1d3c4d109ae 0x50c5c588c91f86 0x295459081390282 0xe9c46088b705a2)) (q (w 0x209c39287590886 0x4ca1d3c7730c9e 0xe9c28a48778b46 0x20421d3c16d03b2) (w 0x6bc0914515842e 0xdc0188e74916f 0x1cfc38783c3089a 0x405b86ff0e06)))) (q (q (q (w 0x1452381c8ef000a 0x35476a45158cce 0x1af4097898c8e1f 0x87c31f86cf049a) (w 0x217c426885510b2 0x3d1442580b1099a 0x3dac3478661054a 0x5b41af83990742)) (q (w 0x23bc413872503b2 0x202c412878f1036 0x250421488f51046 0xd7e203864f103a) (w 0x2e2e70b81f51729 0x20440ba85370f25 0xac43418c1b0246 0x1d743868b8b0552))) (q (q (w 0x25c22683c31f6e 0x7642038e711daa 0x23d441387250ee2 0x193c40d88ef103a) (w 0x48e253816d0906 0x7d40fd84d70f3d 0x39d67438e1783de 0x120c25387030246)) (q (w 0x7640b6840706be 0x207447a88270e4a 0x3dd21afc64f1036 0x6c1688a551642) (w 0x1d640ec84070852 0x193c40e8941104e 0x50452a470386be 0x193c41387590246))))))) (q (q (q (q (q (q (w 0x129c73a870306be 0x209c392816d0e06 0x1e6c327881d11ea 0x3734282844c8247) (w 0x1c4438c80cf0eee 0x2d247e08795071a 0xd7e4778fa709ae 0x7641af84d71715)) (q (w 0x209c39287711036 0x10b4412878f11ea 0x10ac253816d19de 0x20744a084070246) (w 0x385c0bd435f8c9e 0x10b447a801d002e 0x2504091842b094e 0x193c4138725103a))) (q (q (w 0xd7e1af840702da 0xd7a282c2cf0e5d 0xe9c0b681230ee6 0x5e4018844c8247) (w 0x2dcc554868e86bf 0x2e445ea8174874f 0xf0c77189610e07 0x16346db8ed5089a)) (q (w 0x1a2c34786670a32 0x1c940ec816d1f2a 0x23bc5c288f5104e 0xc24515881b0fc6) (w 0x192440e89410852 0x39c23b9c123080e 0x14446db8811012e 0x23bc2458f490a32)))) (q (q (q (w 0x5e41b085f68917 0x3cdc28182908a23 0x2dc00080130032 0x86c381872e8f37) (w 0x1474340858d1022 0x5e2381c5030fc6 0x1d7437d8c1b00b2 0x1bee7718b910f2a)) (q (w 0x14049844d0786 0xf0c09e835e9553 0x1c1439f86df1836 0x4f605b8e710dfe) (w 0xc24158848b1552 0x28ac2148bcf0ee6 0x7640b684071916 0x23d44a088270e4a))) (q (q (w 0x23bc091881d170a 0x1bea1afc64f1036 0x1c0c08885190f82 0x1d74067844d1dc6) (w 0x122e002848311de 0x217c42c86cf1ca5 0x101c26b848a8df7 0x23ac413872502da)) (q (w 0x206c40e8b8511ea 0xc04184835f0c9e 0x1f0460d448b8246 0x36dc22685191f0e) (w 0x1e0c37080d51e72 0x122c26b87950eba 0x1c9420383090602 0x20745c288f5104e))))) (q (q (q (q (w 0x206c3f188ef0246 0x5b41af84830c9e 0x1c0c5fc851a8917 0x73c0bb47038a06) (w 0x1cda0bbc17505f2 0x1a140bb8c1b0212 0x3b8c3ae85210d02 0x17020bbc4830786)) (q (w 0x1c940b781710a22 0x3db473785f282e3 0xb54083817102f2 0x2fec15489611836) (w 0x3b8c0bb811117f2 0xf0c3ae88010e06 0x24c04b8095089a 0x23bc3928771000a))) (q (q (w 0x1c5c3cd40958906 0x10b404a8c330e02 0x1c940ec84070916 0x23d44758941104e) (w 0x206c091881d170a 0x208c40588250f1e 0x13640b6835f0c9e 0xb6c4b0409582da)) (q (w 0x41c0888bf6820f 0x50c1e18ee30602 0x39ac590844d0276 0x1d64203800501a2) (w 0x20745c288eb104e 0x25468d881b11de 0x5c60b684830246 0x1d6428f86171019)))) (q (q (q (w 0x207424588eb104e 0x5de09180951a36 0x645fc82170279 0x1c940ec858d02ee) (w 0x206c4778b85104e 0xd7c0b8816d0906 0x2504203848b085a 0x48c04a8d1b103a)) (q (w 0xaa4158813c812b 0x10b404a8bfb177e 0xd7c24181710916 0x1c940ec816d080e) (w 0x23d44758941104e 0x206c477881d170a 0x34aa04ac1231a36 0x5b426c809503b2))) (q (q (w 0xe9a091c849012b 0x12c41ca413d91ea 0x192409e881c82db 0x8446f6413d8b02) (w 0xf0c1df836482e3 0x7660b88dde82ef 0x149a1afc92f1cc9 0x14b21d3c1270b32)) (q (w 0x243a245c1270b32 0xdaa288c8270eb2 0x140c28e40318062 0x188c1108ab88b83) (w 0x76620381d88e03 0x1c0e4398d891121 0x3dac34782f319ed 0x250421483a111ea)))))) (q (q (q (q (q (w 0x184c11b4737880e 0x1cde73c87368ee7 0x212a3cdc27d0245 0x2da3a3c85d0e8e) (w 0x1c1c42682d11642 0x6c39b40b7871a 0x1c1e20389410852 0x209c3ac84d7016d)) (q (w 0x20744a084290036 0x134464584070c92 0x18b429440b7845a 0x218c09582a5049a) (w 0xe8438388890d1e 0x8b404a80b7060e 0xbec47a8c8b0162 0x192440e89410852))) (q (q (w 0x222205bc85d080e 0x8dc08685190a5a 0xabc2bf868b0c26 0x209c37988730e06) (w 0x250421482fb11ea 0x101c05b8649103a 0x8dc28c8eb48e07 0x8446c482af1bd6)) (q (w 0x209c37980b302e2 0x2504214842b11ea 0x1c0c4258407103a 0x2de05b8649012a) (w 0x8dc75a81a705f1 0x1c1e29b814c8e07 0x1cde15382ad0e5d 0x338205bc0b710b9)))) (q (q (q (w 0x494103824f0382 0x213c42c86cf19aa 0x217c42a8a2b027a 0x13340918dbd043e) (w 0x20744a08c8b0162 0x2dc3cd84070c92 0x36241578f4c816f 0x4f63a3884b0c26)) (q (w 0x10a447a88270de6 0x2dc324881d1282 0x4342964801880e 0x3624157857f046e) (w 0x1d1c42588550c26 0xbec47a88270de6 0x192440e89410852 0x217440080b7080e))) (q (q (w 0x175472e8de6816f 0x18ec5058b7d0bae 0x34aa400c6c90ce2 0x8b405b892f8cfe) (w 0xcc6198844c9553 0x212a5c2c5030a3d 0x1d645c5c2d1121e 0x2aa4327884d104e)) (q (w 0x2e462d786be9553 0x24d2198c0d90661 0x1b2426189358576 0x2df45eac2eb177f) (w 0x13345fbc63f0d92 0x2de42f8aa9016e 0x74c17c86850be5 0x3d6410b89611796))))) (q (q (q (q (w 0x202c168880d14aa 0x209c41187710eb2 0x213406b86fb0c92 0x133432384430842) (w 0x120c25384d70946 0x2aa6497885d016e 0x14825e5c20b0321 0x4ac6be4c338b02)) (q (w 0x31e64c68c7899df 0xf2a68dc70d1f6d 0xf2e175898d147e 0x38451f80a501e9) (w 0x3d3c139815702a2 0x373610f863f0796 0x263409282050311 0x55c13b8273007e))) (q (q (w 0x373405d80c1001e 0x18fc3cd821f0886 0x2dc2518aa90246 0x24d636489349553) (w 0x212a6e6c3030859 0xacc0834aa99552 0x764487894d05c2 0xe3432488270eb2)) (q (w 0x80410381a29bdb 0x394e38481209c2f 0xc9c19c8ddd10ad 0x325c06a8855089a) (w 0x120c20384271f7a 0x23d4475884d0246 0x193c40d88ef103a 0x3b3c3704e75894e)))) (q (q (q (w 0x184c10a801d159a 0x39d42168239047a 0x129c7db82af0df6 0x191c20384430842) (w 0x2dc24184a3099a 0x250441386f309ae 0x206c477881d11ea 0x24d237dcaa90c9e)) (q (w 0x21743648b7d05d6 0x1334426863f0df6 0x3ad237dc0b70946 0x135c6f649358166) (w 0x1bec05b84a70906 0x1c1c4084ded9552 0x764003866f0e2a 0xe7c21680b50166))) (q (q (w 0x97422682e105b6 0x135c06b890f1f1e 0x2dc24180951bda 0x1d64108840702e2) (w 0x23bc40e8941104e 0x2aa437d864b1036 0xb6e0958ed0816f 0x244205bc0b710bd)) (q (w 0x1a72337c6c70b3a 0x273c1e546fb8376 0x87c13c827702ae 0x32c091884d0c7e) (w 0x1c1e42580b715be 0x1c1c425879b1099 0x952383c0b70746 0x745dc86890a32)))))))))) (q (q (q (q (w 0x8f42168613042a 0x9567ca84070472 0x2aa6156811b046d 0x37b675a82a70e5d) (w 0x3ad273ac03f0311 0x10a409e87470c26 0x1d1e157867f045a 0xca442780671961)) (q (w 0xbe40f687471f6e 0x48c04a81a51f76 0x2d437084070ee2 0x1bcc47a82af04aa) (w 0x193c40e8941104e 0x2ee41d0830c8e8f 0x101c214813d1b12 0xabc7ca867f045a))) (q (q (w 0x20543168eb0827b 0x3edc19a885702b2 0x1df43a3898d027a 0x24c05a8ddf0dc2) (w 0x48c1578255109a 0x23d441386f30196 0xc9c327881d1282 0xfa42f8413d8072)) (q (w 0x21542d78a2b1e02 0x166c2d08c8d10b2 0x137c1ca83970b4e 0x1b242038bf709ca) (w 0x3b1448842558afe 0x1cba186c4c30d92 0x8d41198fbb0e72 0x17cc29081f903e6)))) (q (q (w 0x216442a8485090e 0xe5c2cd85a10956 0x16bc27284df072a 0xc344c68c8d16fa) (w 0x24442bf8255084e 0x1f1c31f84c30d92 0x217437286e10f46 0x24c05a8ddf109a)) (q (w 0x208c40588eb0162 0x4f401c881d1282 0x193c40d88ef0892 0x1c1c05b8adf080e) (w 0x56429e885684ab 0x323413d85af0272 0x185c107863f131a 0x61b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,216055242866692),(15,66498890031625530464845957),(18,98967322140813),(24,99135754491495030974504967),(57,8117549289860844634245),(74,544992735355641897),(79,108312298430598),(85,100067639189659),(87,7748447747163028619411),(91,4649124499310699536469),(99,117110136283270),(113,14362787991),(114,1121500773102297223),(115,1126021967399051411),(124,4624934149143260406514033687306388),(131,27203708975712865108738092),(145,756671264831758421),(158,42371677966457574696100164167052730391),(165,17531416839961858464342022),(182,14832746700),(184,13909236889828251312135),(187,12101532538946816909380),(205,4575067281746565644332),(217,15237560077027937501207),(229,886458763716739078921877053478),(232,1396146124410445839),(234,8117540287063462060180),(236,123626574292487310632460309),(251,1783487578738401321),(270,14905252968024146075666),(277,1121499673590669476),(298,631387505663442289050975125525),(311,5172633490890096238072543470485671),(312,855785096552431766),(316,9076653869361651949718),(328,6004321182859828938078344638955526),(329,130870721258093759498174490),(335,140754199961781),(336,9445881518899099820187),(346,1085486270942593220),(349,16980091054),(354,138551150149807),(365,1031427681043259561),(376,11806186453391546572823),(390,59488145739659411485991504970131505203),(402,125359158239381),(408,12617964804669790674951),(431,12581143376865792696342),(441,8707894637619850805385),(454,224306412503116),(465,4464580491881843695671),(467,1085493419445690537),(483,68629144009654251201440942259461283910),(485,77076068485431715834437780),(486,15237582624165011775561),(488,140752254075087),(494,122607224676495),(520,59488956659663841706005026728650768388),(539,1148548762367180998),(555,75264709141078651300274302),(558,122608969900183),(560,999917878962077846),(563,118211393167510),(581,1085493417432424617),(582,124826092304153396034289690),(642,1819488887966720044),(648,1697904892435685429),(650,15237573608719084118071),(673,136905372541112),(677,130857387475110),(679,13208364209366676987945),(736,13134568226422474448932),(753,1144045712428294318),(768,636377351706831180215142916232),(781,1945622115810689074),(813,1139547611432935608),(822,108202919607636518030991401),(823,1148557009375428781),(843,5192923331761277002917761473871892),(854,9482775003198496850098),(863,1153061708313116862),(864,9298185943824139460677),(866,9408979025203304448222),(877,213856219611140),(878,3481897),(879,213858904293420),(880,218254266122244),(881,4612100396326377136148),(882,222652312633348),(883,224851335888900),(884,13134568226422340083780),(885,15385147558008749203476),(886,1153054011731837009),(887,37783101282031965672382500),(888,31131979875570177766735876),(889,3547445),(890,11363649242107861958661),(893,9445872506202152607909),(894,1139543212245459120),(896,77380661434346622783234227),(897,53175367061161308051770947012514693126),(898,3318037),(899,77073670124931920050167860),(901,3219749),(902,3252517),(903,391841756427231236),(905,3350821),(907,3252519),(909,3350823),(912,3449129),(913,26297162157928486757777430),(914,3547433),(915,216057927548972),(916,128452426897000134244352014),(917,217707194990636),(918,126941269622481847775969294),(919,222105241501740),(920,224854020571180),(921,14646976032994075500562),(922,14757656497436332810258),(923,222105442885678),(924,126035017979635242799349786),(926,126941712344346214680379418),(927,213861052039244),(928,216060075294796),(930,1031445275444158597),(934,71951727107388618047669606339116867622),(935,2548009),(937,3137847),(940,3547447),(941,220458121805900),(942,222657145061452),(943,218259904036963),(944,224307217989731),(945,1720497661725851710),(946,115460939060763134205345854),(947,8523251547150365327510),(952,3547457),(953,1387176309222187044),(954,138004548853956),(955,3252549),(956,6936806939953215527871064696070165),(957,3318085),(959,216060880781411),(961,3252551),(965,3449161),(966,3481929),(967,3514697),(968,3252585),(969,222108194734179),(970,217709342736460),(971,1878068121400131634),(972,1896082519909613618),(973,55919571480725637013626965),(974,4464575988282216226838),(975,63140865378312755798626622640855826476),(979,15384967400829044949012),(980,9076816018191838306482),(982,201764276387884),(984,31133566489239492302766102),(986,3449175),(988,3514711),(990,881506399244266231986032812052),(992,208915598770235),(993,3763586205431351590988),(994,107598382910851808959569961),(996,126034354072493372836585513),(997,7748821399743546596138860742688828),(998,959377234770149510),(999,959382732597141638),(1000,1139527817203187846),(1001,1026930674324283433),(1002,762589200042650530362150666244),(1004,113945243463828613737652292),(1005,563012082606710825),(1006,3481957),(1009,3383655),(1011,3449191),(1012,3481959),(1016,762589200042650530363560067078),(1023,8892362086603417518213),(1024,1148557008704356570),(1029,3481969),(1030,170430141227058),(1032,1860053722890649650),(1033,1040455772025577638),(1034,1040455772025577641),(1035,1544768760739938326),(1036,115767265224433358701256726),(1039,3121529),(1040,572025877991710773),(1044,1153054011731779789),(1045,140202699604172),(1046,9445872513899875238061),(1048,9224480046622218576019),(1049,77380587633869427754893516),(1053,14130714927699797540944),(1054,1396185709312139317),(1083,76473302878739515617616004),(1115,10773389486384832880644),(1132,12618036868861838114889),(1133,8855473083358559150134),(1134,846777897163497605),(1135,1720444885033271358),(1136,1720444885033271351),(1137,1540282755446382614),(1138,95118830026900),(1139,114860497212369227316109380),(1140,1720444882952806462),(1141,3416421),(1142,9408812373322977894598),(1143,3383639),(1144,2810185),(1145,3383607),(1146,3416445),(1147,923346238124015764),(1148,63473212897509327714118333734465200146),(1149,130857387319462),(1150,14093884496544566927422),(1151,1153061708313116883),(1152,990911774722244748),(1153,1860056471401062422),(1154,12655038443398636167190),(1155,1540282755446104086),(1156,140202699505868),(1157,17114587340),(1158,1396149973036736534),(1159,1396163717401862197),(1160,1153061709319864540),(1161,1531274456680013844),(1162,9408839395470833500310),(1163,3383679),(1164,4686035995259021279292),(1165,1540278907021344823),(1166,69824827531319),(1167,968391031363379333),(1168,1035932930072174726),(1169,1153060609405583580),(1170,13208364209916567396422),(1171,119305065365576),(1172,14563606600),(1173,25703686248),(1174,572025880273862718),(1175,16979574836),(1176,169878707732528),(1177,201766424133708),(1178,51177306289147568795227908702914912262),(1179,1544781406935744532),(1180,3121461),(1181,2941271),(1182,391846156621488148),(1183,107598235323379625314820132),(1184,3416405),(1185,8338387735762541396008),(1186,9076838540038265970854),(1187,8523368657784919367830),(1188,3449173),(1189,115465033918161135642271766),(1190,4464580473187998277652),(1191,972894631594926281),(1192,1153061709319864508),(1193,1720444884831944759),(1194,38388006967746290587762736),(1195,140204712886460),(1196,1139536614974398660),(1197,1387138925356941332),(1198,314474553079809160784839688240),(1199,9445872508951536042172),(1200,3320765255823988736044),(1201,1148557008704356527),(1202,140754200223928),(1203,7932928714643804070023),(1204,103366442524819),(1205,544968543817842724),(1206,544965795038658580),(1207,990910679707459732),(1208,13134550210372348305444),(1209,1153060609606779061),(1210,1139529467276443796),(1211,75264155698215245596508328),(1212,105015844151461),(1213,3416373),(1214,1153060609002676412),(1215,140754468692149),(1216,25692699239112873404039188),(1217,2924885),(1218,257522057164249056065618214932),(1219,131956697145449),(1220,1071983718196240553),(1221,1139511873076895892),(1222,140200551833772),(1223,3514709),(1224,140204713124024),(1225,1153058410314768553),(1226,1153060607592603709),(1227,3449209),(1228,21542936680),(1229,4464580494630958309396),(1230,544983389372448788),(1231,1720444882952871998),(1232,950360688727212182),(1233,139102919516314),(1234,9445872498505303064781),(1235,1531270607113969684),(1236,140204444418232),(1237,140754468667600),(1238,140751985573981),(1239,990910679572062229),(1240,139105000104117),(1241,9445818464105330745541),(1242,22885113960),(1243,9445872508950126370985),(1244,115465033918152339079282710),(1245,7932928714643804045462),(1246,563017031751532604),(1247,9076816019291618558130),(1248,972894631259349140),(1249,1711489362825265212),(1250,38388006873147058443141158),(1251,136901613240372),(1252,1396185707164614694),(1253,129757540024420),(1254,34155880916661281571020838),(1255,12147925126),(1256,1031448573777617060),(1257,9076816018191502762162),(1258,267426484283635801780595769380),(1259,1387154318989631508),(1260,33854018585810625662386222),(1261,10921215642752396894246),(1262,572025877991931926),(1263,314473646385417427664969064521),(1264,9445881522749001547998),(1265,3320765255821304053764),(1266,1711498158918287452),(1267,9298240002969432588484),(1268,76171182140342292813521032),(1269,139100905971886),(1270,76171182104325592368906373),(1271,1387141674270367780),(1272,30226466255621554296102916),(1273,13134635782615975370788),(1274,828762948898160788),(1275,1139536614974398628),(1276,886458763938104537795170590758),(1277,1396149973036736550),(1278,114362967769224),(1279,107598235332395619655786537),(1280,9224412492627606724791),(1281,102767402561894836414881874),(1282,2810167),(1283,89464348029142593159110694),(1284,10920981453922841731110),(1285,1148557009711120606),(1286,1711437685778645084),(1287,1396185707164639270),(1288,9187586538679361257524),(1289,9335160511064878760114),(1290,1387177408264028180),(1291,1540282755446382662),(1292,77380144857956366622785709),(1293,1153054011731607725),(1294,1400671166997774358),(1295,77380550699847784177729740),(1296,833265998501306502),(1297,140204578291884),(1298,1544764912113598486),(1299,1711436586065731629),(1300,14020088513050473570349),(1301,12544240884268099321929),(1302,14056873898312282554441),(1303,14020088513049064480837),(1304,1531305793096949828),(1305,846777897297813668),(1306,571996610207115187458072174742),(1307,1040433780048076967),(1308,1031425482020004013),(1309,1121496924677243028),(1310,13134635782615975370820),(1311,12685058222),(1312,15385147558010427047996),(1313,99136086627470547662479430),(1314,1130506872711053460),(1315,1031448573240516772),(1316,267426484283635819374929559620),(1317,828761849185280148),(1318,1121500773102297238),(1319,1139536614974136484),(1320,1720444882952634419),(1321,1720444882952626235),(1322,170430141227046),(1323,1148557009375518910),(1324,945824577910313307724025806892),(1325,1396146124611698710),(1326,972894631594008597),(1327,1031448573777313925),(1328,1540278906014556182),(1329,1711436586065690677),(1330,114361021866126),(1331,1711436584052031539),(1332,170427993727014),(1333,210015244730455),(1334,14020088513050473963612),(1335,1108007568553975958),(1336,1108009767241474203),(1337,1724948482110406726),(1338,1135011022027194523),(1339,1121515618052923526),(1340,7969930299079092641925),(1341,140752388227165),(1342,572025877991956535),(1343,13134568226422339821604),(1344,9445881516151260635312),(1345,1153054011731583152),(1346,124825649627337670324174870),(1347,14093884496544566927454),(1348,314470926191642825358326612016),(1349,13245334269153927553118),(1350,136905708413112),(1351,136905372786872),(1352,17047216301),(1353,1121523316177813670),(1354,14362534021),(1355,77077544414117043620905126),(1356,309519165813126866775161995317),(1357,1607853794636169276),(1358,314474553079768617940953825316),(1359,9076770979996205965510),(1360,1108005919353659590),(1361,972895730301067411),(1362,136905708085432),(1363,9076694401758298259591),(1364,1387164214124494893),(1365,1144046262788087982),(1366,267426484283635815526437519368),(1367,38387490413869084560539692),(1368,886468435123296017398301794342),(1369,1071983720276615343),(1370,279807698323500495343442067494),(1371,15200626083974682902576),(1372,77380661434359819607163062),(1373,12617996332615759978518),(1374,7748766872050630666602952947974206),(1375,1153042465383096521),(1376,1153060607324954825),(1377,12581165904211053658180),(1378,59155838735741777352989303377482260548),(1379,1153054010255270095),(1380,140751985574093),(1381,140752186966231),(1382,14020088513050473963580),(1383,136904701575352),(1384,6896653167013176954001666823831620),(1385,8523251547150365376687),(1386,4612231011163079073852),(1387,4686036011203080978492),(1388,108211478896886720403791879),(1389,3088727),(1390,119998505593084561550655492),(1391,4464580491881843695638),(1392,1108012517093875847),(1393,4686036011203080994878),(1394,846777897163235461),(1395,1108012517093662791),(1396,846777897162416149),(1397,1035937873579024425),(1398,9445872513900143747260),(1399,8855401035659521876039),(1400,1873620046371766342),(1401,1873567272162672702),(1402,77380661366797577248817318),(1403,1022420481855627428),(1404,1148550411634647238),(1405,1022418282630906004),(1406,1153054011731550384),(1407,986407080079966358),(1408,1148536666665304214),(1409,1080989263015518249),(1410,8523224525002509566087),(1411,108202919607636519171989542),(1412,76775866172376166591283348),(1413,572025878327517244),(1414,8449437547608159715461),(1415,9076874545743393079471),(1416,77380661434325732129390767),(1417,9076626847213997645974),(1418,76473819184913246393303190),(1419,13208364209916567396390),(1420,8523251547150365401238),(1421,8523368653936024158343),(1422,111225861386506744800010288),(1423,9076816013242291151026),(1424,1396163717401862163),(1425,13208332683068834390054),(1426,1139531664621265005),(1427,1080961229026295973),(1428,1711437685778513980),(1429,1085486270942593160),(1430,96768231571591),(1431,314470019275912684102266372134),(1432,1085493419445952713),(1433,1108016365720871110),(1434,1031448571361468580),(1435,1720444885033402430),(1436,140754200109240),(1437,8892371093802672259207),(1438,210015244755031),(1439,77380661402831873436532908),(1440,1080973869852729385),(1441,1720444885033214014),(1442,125355601207437),(1443,136904701452472),(1444,222657480679500),(1445,9371972920119111884869),(1446,170430141227061),(1447,6789217068525546537093),(1448,8855464076159304409142),(1449,9371972920119112179817),(1450,1080989268317249641),(1451,8412616117600708796470),(1452,1080990362527146085),(1453,824251651749724292),(1454,9445818455310043119823),(1455,9298185943824139755625),(1456,38386863152510234679238678),(1457,9076870067985376010409),(1458,9408924972111030050985),(1459,609122116668419436670864162951),(1460,990909030103941189),(1461,846777897163571333),(1462,140203907596508),(1463,74961813522299904649920660),(1464,68916889132204192324452500),(1465,126035128867289459990429732),(1466,3136320334185749331972),(1467,455616642962588512646844817481),(1468,1080994217999302821),(1469,15384967400829514850324),(1470,9445881522749001416894),(1471,13577880060690827116592),(1472,10921224649951651635236),(1473,9261373529272213880982),(1474,13134550211474074664996),(1475,37480722248671019093557292),(1476,1531274456948449300),(1477,170436382613559),(1478,4464580466589988847624),(1479,1117018059497611305),(1480,1153061707239112815),(1481,633902378470248625024578281678),(1482,175928236277808),(1483,1153060607593251003),(1484,108202698242201285109932073),(1485,108202698242202934377373737),(1486,990910679573217461),(1487,9445872513899875115196),(1488,9335025395928628043977),(1489,13208440776058035019846),(1490,114361021563013),(1491,1396183508611162150),(1492,421966752096624259329823143097241952206852),(1493,114362699612293),(1494,111225861386506744800010320),(1495,14020097521898996146236),(1496,68916889244808477935108277),(1497,1711436584052031547),(1498,9408965508355497582782),(1499,1720444884831576111),(1500,27204041057644087159070738),(1501,9150431836806961201300),(1502,37480832969667857997201452),(1503,17114833070),(1504,504452641725202508),(1505,1040453574143418569),(1506,14093884498192559104071),(1507,9408979023553701462238),(1508,113945944440104512735600681),(1509,1085468676608802952),(1510,15385052987366054699085),(1511,208915598639163),(1512,114861087508177387602452557),(1513,140754199961769),(1514,140204712648887),(1515,37783396483986388941447241),(1516,115465033918169381509677135),(1517,108202698242201286787850313),(1518,1396220891536703526),(1519,9445881516150924902576),(1520,13134568226422474448964),(1521,13134550210374026240036),(1522,77380587498732848476881044),(1523,200664764760108),(1524,210015244501051),(1525,881516070503235683983752314957),(1526,1148550411634589886),(1527,9076870067985376272585),(1528,9408924972110828986569),(1529,990910129817288852),(1530,1153060609606778989),(1532,1022576255403432186992226877477),(1533,940942028867007175288410374204),(1534,108312969494662),(1535,881451090740431394915691765796),(1536,124826092322168343896670229),(1537,945862056898437423727169757278),(1538,972895727079120967),(1539,14021056788617746849869),(1540,972895723387936791),(1541,1720444884026376251),(1542,9445881522749001572559),(1543,24093073512),(1544,9408979020803646873781),(1545,1035953266741813289),(1546,33853944789827131569438764),(1547,15053047628335000698926),(1548,69288544883574374349713679558920781830),(1549,222105241526313),(1550,9076883578784056795311),(1551,9408947493957323702462),(1552,7969961829224622252167),(1553,1531274456948449348),(1554,37783433336941040001228877),(1555,255046176864326375480163336233),(1556,633901773749088904827306033340),(1557,8523368657784785150088),(1558,68916741670855888258367620),(1559,9445872508951535780027),(1560,9076883578782177681577),(1561,107599010140684363212816420),(1562,2941239),(1563,1121517267924459668),(1564,30829748465705265861550086),(1565,77078245480477032680317118),(1566,74357461301979076122427542),(1567,981902929958609095),(1568,68915708509054978114142356),(1569,1085481871150792844),(1570,66498779337646440900370566),(1571,68916741666347340694356100),(1572,74357461319984127709347974),(1573,972891882211819653),(1574,68916741666351189388239046),(1575,7969952822025031950483),(1576,1080995317645164735),(1577,65289669010057028514799751),(1578,1144052860663341242),(1579,8191327264457543311495),(1580,8523395679932774531204),(1581,1720444885033402462),(1582,1148556459619680463),(1583,9445881522748665798861),(1584,959367887847833774),(1585,68916557090809215412502669),(1586,140204444623064),(1587,1144046262788169902),(1588,107599010100150317097787465),(1589,1067478469435760772),(1590,60819442221792752143612676989767958574),(1591,462802630415447561746729438637236268081213),(1592,1878069770868924493),(1593,1396172513025081391),(1594,11437445226701466550279),(1595,13208337187768711651407),(1596,631423775762676315618001911977),(1597,1711498158918041660),(1598,28253823080),(1599,1148554810150936802),(1600,1076486768202145926),(1601,119859250946199),(1602,66498779297098099254927508),(1603,1153058408100339896),(1604,1724945734069534770),(1605,4464580490782332067860),(1606,9445881522748464226476),(1607,1139548160853377244),(1608,206716307038281),(1609,1139529467276329108),(1610,9445872513900143747292),(1611,940942028867029693286547226677),(1612,99135754586077220420763656),(1613,9445818459157528420528),(1614,1540298698834763798),(1615,13135149190774271000644),(1616,8855464068462723014696),(1617,206716307120201),(1618,13208377720165357969481),(1619,14093884491596093440062),(1620,1540282755446382647),(1621,1035937876733272169),(1622,1108016365720846407),(1623,1540278906820042759),(1625,68623971428218807656865558221071826988),(1626,1085493419445756077),(1627,8855193826645483528232),(1628,140754200355000),(1629,4464580474287509880854),(1630,129757876101284),(1631,129757876101316),(1632,7969961830873688367239),(1633,9187519006128649724039),(1634,9335174030110769250488),(1635,609136019573626447386241253544),(1636,14093884491595489370191),(1637,12654961887705280823366),(1638,222852783928990245327164710916),(1639,12654934865557425012774),(1640,1031445275377049801),(1641,1148557009912316094),(1642,77380661294714143680905388),(1643,257522661737839327822798422036),(1644,1031445275242807497),(1645,120960709206164),(1646,1035925232349929606),(1647,1153060608667197628),(1648,1153054011597332656),(1649,1616862093402554430),(1650,267426484283635822124312592404),(1651,1540353673946374166),(1652,13134590746619634556964),(1653,1153054010657931465),(1654,1153054010657923273),(1655,1040457421158785193),(1656,2809977),(1657,23958855784),(1658,3088695),(1659,554009278781251606),(1660,9224480049372071608498),(1661,1387141674270367764),(1662,990910679573217413),(1663,544986138151632964),(1664,544758000333941088814342766726),(1665,3375225),(1666,9445818455310043111625),(1667,990910679573143685),(1668,140753663410396),(1669,139104395968732),(1670,544983389372465174),(1671,9076870067985174880457),(1672,1148544913740783817),(1673,9445881521099398504670),(1674,1071983720075550921),(1675,1153061708312993982),(1676,1153061708514320574),(1677,1319623416538112078),(1678,8523368657784919343254),(1679,1067452079008948356),(1680,77078097838972647616594086),(1681,1153060608197435573),(1682,8449581680390569533588),(1683,1139548160517644476),(1684,626470506071717888599896146096),(1685,8456732724),(1686,139105000169653),(1687,140752388292815),(1688,9076770979996205965462),(1689,1121518367436087446),(1690,36875853429412795251048468),(1691,140754200355032),(1692,1139547609218302100),(1693,972894631594926228),(1694,13208945174268498165830),(1695,1720444884832075831),(1696,9076798002144061571207),(1697,1121518367436087431),(1698,628947897750357090497287733383),(1699,16712081623),(1700,1121523315976626311),(1701,1139543212245663908),(1702,1396185707164614678),(1703,1396185707164639254),(1704,8707894651363075236021),(1705,1153042465382195281),(1706,140754200232147),(1707,633902378359595187678180262094),(1708,633902378359608698477062373582),(1709,1950128461331185702),(1710,1616862088905768998),(1711,1153054011731607721),(1712,1387190602873348146),(1713,8892303534860459868296),(1714,986407079945396372),(1715,206716306792489),(1716,1130525566757953671),(1717,15385134050509878386741),(1718,999920078052499657),(1719,671102870770851908),(1720,9445818463005818888367),(1721,8449599696438547783828),(1722,990910679572709523),(1723,77380144857966262831538351),(1724,138554573168781),(1725,8449581680389965119635),(1726,127008962543780),(1727,139105066926284),(1728,1148538865957093530),(1729,9445872495206566863053),(1730,1135039063399170237),(1731,13577312605488242360361),(1732,1711436585126035509),(1733,139104396026037),(1734,828759099802157095),(1735,9445818463005751771311),(1736,9445881516149381390512),(1737,4990042282019735149658621567631494),(1738,8523224517304988532871),(1739,206716307021897),(1740,9076798003793396162710),(1741,8449559153044570308740),(1742,1085489570752692425),(1743,1085486270942576776),(1744,8523224525001905701000),(1745,7464553207369674258477302384558128),(1746,140752253083729),(1747,1139543212245614780),(1748,1148557009375502556),(1749,7221171720673890716718013046562884),(1750,126035018141776923609833493),(1751,1139529467276443844),(1752,140204713017557),(1753,8523224525002509721750),(1754,1540300897388216390),(1755,846840451219166216171825692679),(1756,111225750706040102915383344),(1757,846777347407683732),(1758,1031424932129874068),(1759,13758578836),(1760,6287802009404685512048074960191492),(1761,8449455565305607004329),(1762,77380587593334832286630057),(1763,8892371076208741654664),(1764,8523251547150365376678),(1765,59489605699247644798192750719882567717),(1766,12544168821175697440773),(1767,1148550411634393254),(1768,38386715538020300621275180),(1769,140754200477909),(1770,8707894651362471149736),(1771,71335072983966311997833381),(1772,8707894651363075195048),(1773,76473745654667421699965096),(1774,1040457421293019305),(1775,1842018980395655174),(1776,14631444681),(1777,1080990362527146057),(1778,103374594981762692249214998),(1779,9445872513898734149806),(1780,14020088513049064284205),(1781,15385147558008279416877),(1782,67132261016900204265200378259697713158),(1783,12027736547755672788998),(1784,1400671166997897271),(1785,3468379745758382317621),(1786,1400681610680434729),(1787,140204444295352),(1788,8154032906459895627836),(1789,7859137233649826865285),(1790,107598235323386772274618404),(1791,13135149190774271000612),(1792,1139536614974202029),(1793,136351858475049),(1794,1031442526463664276),(1795,99135939067026007887781958),(1796,1153061705090981983),(1797,1148554810687889592),(1798,1067469673342738564),(1799,1067469673342738569),(1800,140204444410040),(1801,140204444663992),(1802,17114800312),(1803,132503634845865),(1804,1076477972109123718),(1805,609136323133382041686701817990),(1806,4990044759108665685488665401540742),(1807,9076838540037326160007),(1808,206716307120169),(1809,1031448573509214404),(1810,1148554810352263394),(1811,9076653871010986516646),(1812,314474553079768625088383385650),(1813,136903694672041),(1814,140754200477897),(1815,8855504633851362640020),(1816,140754468946108),(1817,1130524467044843668),(1818,1153060609606721724),(1819,1153054010523689161),(1820,954875284611965093),(1821,1153060609002676400),(1822,139102651064468),(1823,1153054010523713741),(1824,972894631594336349),(1825,13208413752811003355174),(1826,9224493560170953719986),(1827,4464566959640202780692),(1828,112713163833498),(1829,1153060608130326709),(1830,42540427614359049825862208332602187817),(1831,1153060606586691772),(1832,995412079304810661),(1833,14315123785353289572356),(1834,108202919607636519910301769),(1835,108202919607636520111628361),(1836,9408979012556504359090),(1837,9445872508950931742893),(1838,139103053758670),(1839,16980353230),(1840,1153061709319946481),(1841,9445818455310043095241),(1842,12618036865013211799574),(1843,107598567378292547061915721),(1844,9408839397120100843670),(1845,1396163716931960851),(1846,15385147574503101579341),(1847,13503584176538181550119),(1848,234198726703366148),(1849,9076838540037124972679),(1850,55617081717386495296462983),(1851,7708197100478707265419444872511524),(1852,3209981195393813356548),(1853,56494725401866776300593047678365106182),(1854,139105000063164),(1855,1148536116573946006),(1856,140753663410381),(1857,13577312602188096593959),(1858,139102651064516),(1859,10920940892388331790341),(1860,1032535084037082625523725967380),(1861,999917878961823879),(1862,999917878961578119),(1863,59152937982236026147248892085931458596),(1864,1040451924943102153),(1865,1396185709312139302),(1866,1720444884026613847),(1867,115457101791187840623108118),(1869,38386900045993434027507756),(1870,209461126332464),(1871,1022438075987951764),(1872,1139547611097399511),(1873,119311306784854),(1874,1139547611097129129),(1875,30829305680793252013326340),(1876,108202698242201285311119367),(1877,74357719596911461265621142),(1878,1085498366040055973),(1879,38387564200851427920691238),(1880,9408695262138332397718),(1881,161079661477892),(1882,6247229764068414440926157362839558),(1883,9445854463212917866550),(1884,136905774579814),(1885,999917878961954963),(1886,9445872508951535943856),(1887,11363649242107862130708),(1888,7231929911395786563693),(1889,828759099802173573),(1890,130306893258900),(1891,8781690619463803961513),(1892,418884249006489676),(1893,113945944521174806136946767),(1894,12618144951404268740681),(1897,1040455773166313607),(1898,234199826416320516),(1899,13503521126143398363185),(1900,77078245480485829779841196),(1901,222854899623056136557652131844),(1902,1071983720276615337),(1903,963883583378350217),(1904,1387190602537803812),(1905,30830929165428868883472390),(1906,11437445230550093045801),(1907,14093884498193834369086),(1908,38388006967746293205024816),(1909,7748194943148349920961368431214636),(1910,309519165997544756920166334510),(1911,89464348038150891925479432),(1912,28715419661567709145317420),(1913,99135754595085519656919108),(1914,9445881521099197178046),(1915,954875284611965077),(1916,15385134050510213890067),(1917,1139529467410686085),(1918,1531345375045763140),(1919,9076653869361651949734),(1920,13577312604388730724423),(1921,13134550210374361653293),(1922,38388006922700398239588400),(1923,31131795439656287464644612),(1924,881444743842984925567394422825),(1925,161082346160172),(1926,1711436585126027349),(1927,1112492474403037348),(1928,238050106335282),(1929,279808000370424894123485380652),(1930,1711437685778645052),(1931,124825649627337671062511689),(1932,4686036006804967055413),(1933,886468435344661454830715985993),(1934,108505778346419773464436837),(1935,34156176249234388490338350),(1936,309521886043794948981476966473),(1937,11363649245956354228265),(1938,37783433377473434231472176),(1939,1035941177416278159),(1940,12544240880419607224340),(1941,810742502202318997),(1942,1387177408666705956),(1943,1531292598890307652),(1944,12544348975607361216585),(1945,12618144960200965808201),(1946,59485062437019034444343754795411193860),(1947,107598235323386772274356229),(1949,1783495277803135052),(1950,210015244632123),(1951,945889557857589533980372901967),(1952,122060556402889),(1953,143617668984422448746939432964),(1954,13577312604388730732585),(1955,1441214007326769193),(1956,1711436585126060123),(1957,1711436585125765173),(1960,27203708975711765798461486),(1961,1787940598146211846),(1962,14093884498193834369118),(1963,1441214007326769197),(1964,1441220607819104301),(1965,887275652884635668),(1966,1787968085936906244),(1967,30829748429675369062522886),(1968,59485184133954048623229245442920431620),(1969,113945870734198511432958029),(1970,4686036011203685048382),(1971,990910679573217301),(1972,222109872152620),(1973,15385147574503235821645),(1975,544992733677715504),(1976,13208422760010325221414),(1977,945894393560867997995703713830),(1979,14647106637931078631428),(1980,1783460090746355756),(1981,792375319181330021054232731685),(1982,13208337187768711503919),(1983,4464580474287509905430),(1984,111225344837124888237309997),(1985,14647097629632178044934),(1986,1148557009710989502),(1988,1387137825308483604),(1989,13577312602189103489072),(1990,558497487125069893),(1991,558497487125069900),(1992,191323345494095),(1993,563016480049553468),(1994,563016479982395452),(1995,112712559526028),(1996,1711436586065633325),(1997,12544240884268099321933),(1998,207263780757557),(1999,123324527485173324740878398),(2002,1711436585125773371),(2004,945824577984019214276561002558),(2005,562167573412603534570866997347470645829638),(2006,13429788191944442880044),(2007,126045569810015116986081365),(2008,1387164214124453908),(2009,14093884491595489198127),(2010,9445881521099398504638),(2011,1783494178157273166),(2012,1139543212245418148),(2013,26575626284),(2014,235235811505279897966051762182),(2015,99135754523020228232028167),(2017,1148550411634647206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753219,get4 s2753219 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753219 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cbc7dd81f305f1 0x147437286e1045e 0x168c42c88550612 0x84c18681a50cde) (w 0x8be488857f0c2e 0x128c11c82a512ad 0x33c117885d0856 0x48c426885d0d92)) (q (w 0x209c37987710196 0x4f401c87e311d6 0x2b7c40d88ef0892 0x10b421584a3016e) (w 0x20744a0840704aa 0x2dc1d187070c9e 0x87c6d940b790be 0x36cc3168814827b))) (q (q (w 0x9560e7814c845f 0x642186c2a30345 0xc0c76d43979c2e 0x12ae26c80b6890f) (w 0x215a337ca3f0499 0x3ee42838859175a 0xe8442a812b0a52 0x1b9c1c683070732)) (q (w 0x1a8a383c2fb0036 0x183c47e47478b72 0x245c59e4bad9caa 0x1924658c81b17ef) (w 0x4f2767c0b71d33 0x3b4642688570f36 0x11240658123065e 0x192440d88ef080e)))) (q (q (q (w 0x2faa76dc4ab15be 0x3ce647589410a06 0xb6442b88551f52 0x21343cd8dbd027a) (w 0x112406589170246 0x2c4214881b11de 0x20744a08407085a 0x3b3c05b8adf0c92)) (q (w 0x109c60c479b8956 0x26c47c4c198126 0x129477185350f2e 0xb5c1e28c191916) (w 0x198c5718c5b1ed6 0xe448b8be9103a 0x206c47784070892 0x14d605b8adf0c92))) (q (q (w 0x3b4433483350e0d 0x206c48b8a6b10ba 0x2dc32488231016 0x101c22480cb0072) (w 0x206c56f809311de 0x1e6c29a81230c92 0x2152383c4ab1db6 0x216418486d5192a)) (q (w 0x19847cf8ca70dce 0x29ac16c885d1da2 0xe40658123122e 0x206c47784070892) (w 0x3b6c29a8adf0c92 0x322c1cf84a30956 0x33c3cd80b70e0e 0x12ac1d184ab15be))))) (q (q (q (q (w 0x37745558b628747 0xe8c42545358c86 0xdd411283968747 0x8be0ac822f1b66) (w 0x24b21cbc1af046d 0x3b5c17c47079ed2 0xfc427d479b8d46 0xbe25b1c6d511f3)) (q (w 0x16e42f94c19976e 0x2d43708fb69917 0x3b4621684290166 0xcec15685bd1bd9) (w 0xe6c5f5836d0e06 0x183c3538f9f00ae 0x3e4453582d90c26 0x1b9c37c87810f7e))) (q (q (w 0xe400386db0dca 0x10b422480b3016a 0x23ac47789170f1e 0x20943b886f31282) (w 0x2b7c413881d1036 0x2dc04a84070c92 0x25676784ab0746 0x1e061cf82d91f51)) (q (w 0x1dd664a85950ee9 0x112448b8781016d 0x101c324881b11de 0x25604a8ecf0956) (w 0x3e7c309810b0919 0xbf47668fab090e 0x377c48b80b30852 0x10ac47784490072)))) (q (q (q (w 0x19c1bf410b880e 0x213c19382fb07fe 0x23bc21484490216 0x2b7c40e881b1282) (w 0x25425580b70c92 0x25609184070746 0x8ec11c81ad0241 0x42e1cd8364816f)) (q (w 0x1522091ce1b0a99 0x28fc6dd437f9556 0x18fc1e5827302a2 0x2ab21d1c21f11aa) (w 0x140419380510b02 0x1524763819111a2 0x228c3d888cb151e 0xbac0ee8b4b1186))) (q (q (w 0x2c4c58782730196 0x43451f82b702a2 0x28ec1248a4b154a 0x87c6de83a30c72) (w 0x24ec732448d812a 0x1e06246884a8957 0x292c46b86cd19a9 0x1efe10f898b0746)) (q (w 0x220443f8bd519a5 0x2543c087bf10fa 0x1e0605884d9099a 0x644758b85118d) (w 0x1c3c41f813d0612 0x101c4ee8a6b0196 0x234c3318dbd117e 0x1c3e04a80b11316)))))) (q (q (q (q (q (w 0x183c28f8aa50d81 0xb1c46f86a51182 0x262c51f815104e6 0x87c12486391b7a) (w 0x1b060588a3b021a 0x32c3dfc40713b9 0x23ac42286c091a7 0x32c47187b30f72)) (q (w 0x2c438786391612 0x1b06425869f0f02 0x9cc175848d11ad 0x18e41248a3f02a2) (w 0x87c04a898b0746 0x1b0442580b10747 0x1b0604a885a891b 0x1c3e4c587bf10b9))) (q (q (w 0x9cc0ee8e7501c1 0x18e410f8a3f02a2 0x2ec2218245848a 0x16e42db8e8e8f03) (w 0x2fa4353860f0cd2 0x1ee4475884514d6 0x136442c88e30f66 0xb1c42e88551d4a)) (q (w 0x43446980e101ca 0x2ec3c0822b05b6 0x1b0422180cb0e1e 0x55c4e78b088e1f) (w 0x87c34f870f04ee 0x912387c6c10c72 0x2a9445142458176 0x2a945a5478199ae)))) (q (q (q (w 0x232c2a68501130a 0x2a9c4c688c30f02 0x49407080e502ae 0x91411582db021a) (w 0x18e410f84070886 0x2d6c13b42458176 0xe8c05d80c1048a 0x18e410f848d0e1e)) (q (w 0x1b5c5e942458d82 0x123604e80e08747 0x38c2122c2451095 0x3b7c0c8470f8da6) (w 0xf5c0d18207045e 0x205432e81e91556 0x894316827111f6 0x2cf2117c63904ee))) (q (q (w 0x49c527478194e6 0xa0413e887c908b 0x3a6a122c095048a 0x19c5e5493b842e) (w 0x2ab62e6854894e7 0x2b7e10081530321 0x18225a5c40309fd 0x27ac34982010ba6)) (q (w 0x101c1af8a2a8d27 0x2d6e36a8c9486bf 0x68a5e5c5a30345 0xebc1904bd5949e) (w 0x370c57b8bd49bdb 0x63c0c981db13d6 0x28b6516868a831f 0x149a51eca3d14d9))))) (q (q (q (q (w 0x260c5684bd59c1a 0x4c7384983958a 0x3643ef878f06d2 0x335c3d8851f01a2) (w 0xc042038503065e 0x63e095818e8f63 0x1f943cb866310b9 0x2b1628188591746)) (q (w 0xcbc5778e291141 0x83c42b8503158a 0x110c127824b054a 0x1f8c5d18858958b) (w 0xc04197842d0f4a 0x215c4278ad1880e 0x1b5c56280b115df 0x21543608993080e))) (q (q (w 0xb4c0a68260958b 0x6408f8e79032a 0xe3421687130e36 0x23bc1e689490662) (w 0x20d425384a50eb2 0x2b345168839105e 0xc042038663153a 0x83c427885910ba)) (q (w 0x986127824b054a 0x542d78cad06d1 0x14046e8811f0d46 0x129c252870d035a) (w 0x29b47db8acd0a36 0xc0433185811866 0x20dc42c83cd10ba 0x263c48b878d0fba)))) (q (q (q (w 0xc0421687a50f56 0x2c4427816b080e 0x9140b5884d04c2 0x1b045628a8f0a5e) (w 0x385442f426190aa 0x98636082610e27 0x395c1b285af0dd9 0x15fc42b86ed865e)) (q (w 0xc04152863517f6 0x1e343ee883710ba 0x1e943d5898f0fc6 0x213c2038301085a) (w 0x92c0588f0f0dae 0x2b44462471b8c46 0x1f745fd858110be 0x10b44c788370f56))) (q (q (w 0x232241bc4070602 0x20de41b88d715a2 0x1c6c41b8aef1145 0x3c3c15286350c66) (w 0x984311824b0162 0x215a130c8550d82 0x2edc645471b8f62 0x3a6c48b8807106f)) (q (w 0x23ac25384a51966 0xb4c15482b10fae 0x160454e8c330dde 0x198c180840710b2) (w 0x213442e86c10e26 0x1bbe130810d048a 0x204429e82530d45 0x33a43eb87e3122e))))))) (q (q (q (q (q (q (w 0x213a4a4c5030b62 0x1b0454688550dde 0x43438d884c8ddf 0x984122884f0c6a) (w 0x98642a86c10dde 0x1bbe3698cb910ad 0x101c05882c11305 0x164238dc6d30602)) (q (w 0xe742f386e50fee 0xda41b280d1002a 0x1e341988e651cae 0x1eac0d788ef0fc6) (w 0x1c6c2168ce50f4a 0xc0433f84070f62 0x1b04377832f0a06 0x213c1308245109a))) (q (q (w 0x383c293426190aa 0x141c6778cb90c02 0x2a342d543318256 0x149c31181c10762) (w 0x2bec125824f0a52 0xac70645918256 0x3b9a377c5290a4e 0x395416987e91086)) (q (w 0x217c42b88590b62 0x2a34427884d10ba 0x1644377861f0a02 0x1084198812b1c2a) (w 0x188c377824a8663 0x1b4c19845918c3e 0x98409585911326 0x98636082450842)))) (q (q (q (w 0xcc60f6810d1b19 0xb4c4ae89490a7a 0x16c428185811e3a 0x217c42b88590cc6) (w 0x1c6e426885510ba 0x19ac10b8c891815 0x96c30986a28f63 0x1c6a4a4c759122e)) (q (w 0x2d1c2a18b390da6 0x98412284071bee 0x17c6ca42458d82 0x149c1898d848e37) (w 0x187c78785291307 0x28b60958aa50a86 0x3bb2300c3790c01 0x28b41304ac58b0e))) (q (q (w 0x2ce2568c2450d82 0x19c0c74aef8da6 0x212c130824515a2 0x9162608394831f) (w 0x2b0c21442618962 0x2b463078e8e9587 0x1a8a57dcdab0851 0x24744474c8983a6)) (q (w 0x63c14186c0995b 0x17dc1e085f2831f 0x63e0c7884a9967 0x18cc66bc6cd0cad) (w 0x363619089e699cb 0x1a4a6cac1e90575 0x15fc561469387e2 0x1f8c18085030dda))))) (q (q (q (q (w 0x28ac3d5878d0f4a 0x18ec50546ed880e 0xc4c2964dab8baa 0xc045614dc38b2e) (w 0x10b4119851e9587 0x147e4a088eb0f2e 0x322a60cc2d71831 0x1b5c42c4c8b83e6)) (q (w 0x2b345fb882e9ba3 0x2cf442f4bf7855e 0x2b344178e0d922e 0x217a707c18f055e) (w 0x1b346e88e0f0cc6 0x2dfe5bf85489ba3 0x2fde0c7866317ed 0x2172707c91d1121))) (q (q (w 0x152a6e8c6c11ba2 0x5641174e1b8b5e 0x39d61978ba29c53 0x215273cc5e914c5) (w 0x17541a84dd19ba2 0x49c59a818c9d9f 0x1dc43798702966b 0x1e4c56c8dde9daf)) (q (w 0x1fa43dc875d0472 0x25ec7d787971ed6 0x1d543ab84d5099e 0xb4c12d8b610ea2) (w 0x84415784070cc6 0x48e0ac812296c3 0x277a469c8d310bd 0x2164714885709b2)))) (q (q (q (w 0x24a433182810886 0x1b3442f8e2b012a 0x2d844264e298dae 0x1d8430d4edb8a16) (w 0x3c6406c8ed71bbe 0x2cc426821105a6 0x3bb633182af080e 0x20e4423876b0f95)) (q (w 0x34411c8ed712f6 0xabc10882d301b2 0x745bd47cb8cc6 0x3bb43e5884c9daf) (w 0x142c0b588591db6 0x234c714885f031e 0x1b0436b86cd1ba2 0x187c29448d390ba))) (q (q (w 0x8dc28986889ba3 0x38a64bd88f50f2e 0x36cc13886b111f5 0x338c58b4edb82b2) (w 0x3d3e553800e9e9b 0x17d27b6c2d11be5 0x25827bac3e303da 0x163a7c3c4a7094a)) (q (w 0x183c6654be797ce 0x332e4ef832f11b2 0x11241948bb91da1 0x210425289410f6a) (w 0x2c2c06780d5107e 0x2ee64ee8b3d09b2 0x2d8412d8e290ea1 0x84433182af080e)))))) (q (q (q (q (q (w 0xfe41904b6185a6 0x1de46578ed09c53 0x135c26889410f72 0x243c6f987510eae) (w 0xabc203893d05a2 0x3b463708fba8ef3 0x2f4a091c6390245 0x33aa7d0c6c111a6)) (q (w 0x1ee46738ceb88fa 0x35c3bc8757109e 0x3e844268211101a 0x217436088d3031e) (w 0x2d845fb8eec99cf 0x5ac42c885f109a 0x2fdc3e54eed831e 0x217c4268eed16c2))) (q (q (w 0x1f2e0c7816b10b2 0x25432b87791251 0x63c360863311a6 0x339c7d087cb109a) (w 0x246c502880c8f97 0x1f2e3e5885c91a7 0x2582502c2811971 0xdd40c84b618236)) (q (w 0x220a0c8c159102a 0xcd44f143759672 0xc9c70d49e38672 0x339e3a8880c97ef) (w 0x238a70dc3e70719 0x1c2c37c4817902e 0x10b47c6842a8df3 0x52419c87228e17)))) (q (q (q (w 0x141616485049ddb 0x3e365ad86251a95 0x3b727d0c2d9194d 0x1b4c3e54fa38baa) (w 0xaec6144fa78d82 0xf9c7c74c299862 0x332e2d88cca9f53 0x1b047d5cbd31099)) (q (w 0x3ee648e8faf9f4e 0x2bea7e0cd3710ad 0x2504475851f0cc2 0x1b142ed8d588a3f) (w 0x2bee2668f6c8d8b 0x379a7e2cbbf12c6 0x2df44008963095e 0x3f1442b48018ce2))) (q (q (w 0x24a432b4fc790be 0x234e19788d29f93 0x3f1c42f86331f92 0x3e9c7dc8211012a) (w 0x63c7d787cb0d82 0x1f2e08685288d83 0x147e28183010a3d 0x3bb2512ca250895)) (q (w 0xc044c04eed81b2 0x15fc3e24981822a 0x3ebe25184270d3a 0x3ee63ac82d31dc9) (w 0x2df27e5c6170a75 0x3f3633886bb07b6 0x261270cce191891 0x7da4c0c9810c2e))))) (q (q (q (q (w 0x7de148817b0e2e 0x260608a83011301 0x205e26c82e5102d 0x3f3e11e89950f79) (w 0x152a522cb451489 0x35c40b4fd18b96 0x3640a08a24902f 0x3f4e1088816944b)) (q (w 0x1a942dc85b715a1 0x14a2568cbe90d4e 0x14a243bc52510ee 0x32827eac3190262) (w 0x2d044324b039606 0x21c42ba88d09943 0x3f662eb85489faf 0x21627edc56f10a9))) (q (q (w 0x21827eec8490aea 0x23127efc87b0aea 0x35f27f0c8690aea 0x10427f1c319025a) (w 0x23ac36e87e91e6e 0x45428187510eaa 0x245c7b944118422 0x18945014f738fc6)) (q (w 0x16544af8aed0946 0xdfe1bf854c9407 0x2bf275ec3fd1d79 0x156c45d4fe58b9a) (w 0x15c44c04fe7917a 0x3f461a08fd09fd3 0x18ec0d18a371fb1 0x256618989589fb3)))) (q (q (q (w 0x216c7f5c6351c59 0x3fbe2e583949fdb 0x1a747f8c59d0345 0x1a643128675183a) (w 0x3fb67f6884e9fe7 0x3fb2755c6431d55 0x172c6874fed8daa 0x3fd60ed86049a1f)) (q (w 0x228a7fbc2851321 0x1b447e44ff988fa 0x10447724ffb8c72 0x213442b82d30ab2) (w 0x3ff614286589dcb 0x3fec7fe861d1c61 0x271c32c4e318da2 0x1b447ffc2510c72))) (q (q (w 0xb0c2e88c8ca003 0x15642e050038576 0x1d242bf87dd0b83 0x1a5e08a823d0d2e) (w 0x232a7fac1e71fe9 0x264442f50059fee 0x5d2803c2851323 0x37043a481f50dba)) (q (w 0x104405a8eed046e 0x224c34b82110286 0x101c32b8c650c3a 0x3fe42ac81150da2) (w 0x40147fe86331186 0x2152208c2a50da2 0x3fb47fd84111dca 0x37c474944119c62)))))))) (q (q (q (q (q (q (q (w 0x50c7fb888109b2 0x104443c900110e6 0x1832208c85b1fda 0x149c1bb8697836a) (w 0x376457643779baa 0x1b442ca861d0c3e 0xdde1bb85249bb3 0x10443688dd91f91)) (q (w 0x375434b85269bb3 0x37540da85268d2f 0x18942618c949be3 0x227c2ca8ebd1be2) (w 0x1a6a208c4111bb2 0x10426ecc673096e 0x3cd2208c8490daa 0x38c630b82150426))) (q (q (w 0x1a9435082cd155d 0x15fc1938a489d7b 0x80c3054a4987c6 0xe540d183f10ba6) (w 0x1a7433986750b3a 0x1b44261870f12fa 0x19d460e81a28ba7 0x400c42f4f358c4a)) (q (w 0xc9c6da4fc98da2 0x57c2e68db58a96 0xe6c1f54fed8576 0xcbc37683651f22) (w 0x19fc2038fed10ae 0xc042b886d10bca 0x377c3d187c71f92 0x1f243c487b31f7e)))) (q (q (q (w 0x101c2b889810602 0xe6e2e98855054a 0x174e1428cb91dc9 0x174c208839b200d) (w 0x174e208839b0da2 0x1bb636886331cc1 0x22243768fd31185 0x212c208839b0ba6)) (q (w 0x149c7278e388737 0x1b4457686250a4a 0x130c6ed45d38b2a 0x1e2612889c68ddb) (w 0xe6e42486ed0735 0x173446a87b31b69 0xaec80187c902be 0x1b547f986d5054a))) (q (q (w 0xc042b886430986 0x1f2467346ed880e 0x8441808571054a 0x1f1478887e08f47) (w 0x8443d1869d0afe 0xc042b886ed111e 0xd92376c4c30daa 0x23bc3c784491b4a)) (q (w 0xcbc78487d70fbe 0x1b5426186ed118e 0x1bb620385710602 0x1bb445f84c312bd) (w 0x18946ea47a38daa 0x130c1618c950fbf 0x1b5437688bf0b2a 0xe6c43e886d0f46))))) (q (q (q (q (w 0x175c646439b8822 0x1bb6716884e8823 0x23c04381df0419 0x1e8e372873683bf) (w 0x4ec504874f13f5 0xbc4471474f859e 0x1d0c4bd88ef0ed6 0x1b9439b8237139a)) (q (w 0x4540fd8407144a 0x36da178c74f0422 0x2f2a3a7c71f0f66 0x132c34a47e18cea) (w 0x1f7c34a487d8b42 0x197c31c82848fbf 0x2e1a461c9290cae 0x361c2f988e3873a))) (q (q (w 0x230e36988c29303 0x2cbc42386171ab5 0x289648e8872939b 0x2efa597c3ad1065) (w 0x3f144264bcb8822 0x19c438782c31796 0x397c6f34bcb90be 0x1a643f0869c99cf)) (q (w 0x3f3448447e18576 0x334e3198cd31ab7 0xb1c4c68df31099 0x147c42a887d19a6) (w 0xb0c20388d90f66 0x1b12161c6710e1e 0x215c2bb82c3099a 0x18cc3388859177e)))) (q (q (q (w 0xb0e4248bcb10be 0x260228fcb2f0d29 0x1eac379880b1f12 0x1a72362c1fb0f5e) (w 0x169e15d81a30b4e 0x1c3e2038fe910a9 0xd44004832110ed 0x1f7c54985d90b42)) (q (w 0x1f840ce815f1566 0x21de2838cb9050a 0xd6422184210e1e 0x1bec527470f8986) (w 0x1b1438546fb8b46 0x16c466584d5099e 0x19fc42c857710ae 0x14aa362c4071fd2))) (q (q (w 0x1c3c36249818376 0x3eec7cf46c58586 0x377c37085850b06 0x1f743a784490f8a) (w 0x1eac4a088ef122e 0x4542bb84070f4a 0x160e05980b50602 0x23ac3e482a51f5d)) (q (w 0x1c64741814e8e1f 0x5ec22486e506c2 0x1ecc403874f1412 0x160c515870f0e3e) (w 0x2cc05a840705e2 0xc0408a81fb0aee 0x21dc42c885509b2 0xd6422184210986)))))) (q (q (q (q (q (w 0xbc629786c50586 0x215c2bb84d91995 0xb0c178840710b2 0x16dc55b42c39092) (w 0xb0a178c3e5079a 0x230c1cd884b0da6 0xe6e26187e08587 0x3c4a2c1c5d71565)) (q (w 0x43c11b46c58b66 0x2b424e841e8e1f 0x89450082a3093b 0x1d3e02981788e33) (w 0x84416989310471 0x230e2388e9090ef 0x37ea515c4e71cd1 0x18dc32d4a4f843e))) (q (q (w 0x2ade3208bee8cb7 0x4f2597c46b1df5 0x1b24606413d84fa 0x27fe2ac89fe9797) (w 0x38ea5f7c5691ccd 0x1b5c6754c0d8daa 0x30763218c1c99a7 0x3bba675c55b1639)) (q (w 0x154c78e4da58ac6 0x36de31f8ed89b6b 0x30f26f9c5711e11 0xa0476d4c3d8c82) (w 0x28b65778a2c9bf7 0xf2a380c21f0e01 0x1bf469443cb84fa 0x72e0a381ca95df)))) (q (q (q (w 0x277a601c6291805 0x157466549df8aba 0x1ec616e87b09997 0x1a4a400c63b1001) (w 0x155c6e546938daa 0x372e1df8f3e9a53 0x16a24b4c2c112d1 0xec4191837915be)) (q (w 0x4d411081a30876 0x148c6808009037e 0x18a434d862f087e 0x31412784c90492) (w 0x11e432f45a98582 0x348c7254adf8da6 0x348e2ab8e569a03 0x309a516c2831459))) (q (q (w 0x1b244004c278602 0x38ee1808e4c9003 0x34b2725c6d31fd5 0x3936161885f0ce2) (w 0x334a72bc22d125d 0x27346534e61899a 0x3c5c3c349cd8b62 0x2134369829e8f0f)) (q (w 0x15944624e67923a 0x3acc08f4e698aee 0xb0c7338e4c9d23 0x3936140884c8587) (w 0x1b4c42f86330dd9 0x1a7433a8ff08ddb 0xdd2733c2bb0d32 0xb0c72686d317a6))))) (q (q (q (q (w 0xdd642586ed1fa6 0xa0c49486d30cbd 0x1b021bac2c306ea 0x39344c846ed8ad2) (w 0x8444698fc69323 0xb0c1ba89911096 0x234e3698faa86eb 0xdd44698fd31095)) (q (w 0x187469643758586 0xb0c1ba86d31326 0xdd6672885e8587 0x14fa469c4d91f41) (w 0xb0c42d499193c6 0x1874314827a8587 0x180c2e689ea9a5b 0x4c419083f91c9e))) (q (q (w 0x1b542838cbd0a4a 0x30d429f4e4f8b2a 0x25465cf8950986b 0x171a5cfc55f02e9) (w 0x2b9c3534eb38f5a 0xd240b08a9295cf 0x3b9648e885e9db3 0x141c38c85830345)) (q (w 0x78c7e14eef931a 0x141c2ea8c7e9df7 0x19d40df80f89e13 0x25cc4bf869d17ca) (w 0x39f207cc2c10986 0x130c71780fb148a 0x3e607c86d50582 0x23f24b9cf1f0a35)))) (q (q (q (w 0x1b4469b497f9ee2 0x7e40f98730948b 0x38be0d08fd897cb 0x215a73ec7d310c9) (w 0x2122789c8490ac6 0x158c4354f179fb6 0x27ac7774f1d8ab6 0x38047eb86710b06)) (q (w 0x2c0c78e8fe10a0e 0x39f42b688669e7f 0x158c4654e7d8fa6 0x32dc6504f9190e2) (w 0x33c46544ca19682 0x33c66ec8394996f 0x15e44518d0f12b2 0x2546ea81bb10e2))) (q (q (w 0x165465e85070586 0x3e7e68783949bb3 0x33fa7d5c61d0ce6 0x3ebe2ca869b0946) (w 0x3f161b783a90641 0xaec77785a319e1 0x110c68885830ce2 0x328428389590842)) (q (w 0x25478e8fe11606 0x15d44464cf18586 0x4e452a4eef90c6 0x209c19387590a9a) (w 0x3f1e06b864d1a1a 0x141c7eb8fc98c76 0x3bbc5818f1d1fc2 0xb0c7ed80949f9b))))))) (q (q (q (q (q (q (w 0x2a046ec4fdb9092 0x3f6c28385951be2 0x3eba363cdd90d8e 0x375436381bb0c3a) (w 0x149417d8cbd080e 0xb0c7ed85950a0e 0x325430e8aac8377 0x10a44f584a31fea)) (q (w 0x141c29282fb1406 0x173c1ca46c78b2a 0x36a430184af097e 0x16546558f9107fa) (w 0x12bc7f74a818daa 0xff47d58603191e 0x6ec2928e4f0626 0x2542108a810a0e))) (q (q (w 0x1b547ed85950586 0x141c6eb8cbc8377 0x375e16c82f89503 0x2a0465586fd03da) (w 0x193441387710b2a 0x35c437e4dd9854a 0x1b1c4f58cab07fa 0x20744a08a031bb2)) (q (w 0x165436a81bb0c9a 0xb0c04a84071fb6 0x2c0c2838fc68377 0x25478e8fe10c76) (w 0x33c477782c30376 0x1b1e16181bb012a 0xb6426c8ae70891 0x23bc20386431407)))) (q (q (q (w 0x2b9e326881b122e 0x3f8428386c71fae 0x6ec04a8b031e3a 0x3f4c7774cf18586) (w 0x3f7c3638fd719e2 0x1b1e16180950376 0x10843638f3f1f99 0xb0c04a81bb0886)) (q (w 0x33c448e8eee8d8f 0xb0c04a81bb0d8e 0x385c50c8fd88377 0xc9c6188ce68d8f) (w 0x18ec5e584cd0892 0x217c3388a571a26 0x193440d88ef0daa 0x28660dd82c3080e))) (q (q (w 0x25452bc55510ad 0x2864618c8550586 0x130c1938c289433 0x6ec20384d90892) (w 0x193440d88ef0daa 0x30a650c86430586 0x2894673cfd31099 0x28666188a191852)) (q (w 0x1b542ca84c31b89 0x1122512ca190376 0x80437e4c298a62 0x1b5442784c30fc2) (w 0xb0c04a88570ac2 0x1bf65128a190376 0x262a50cca5710a9 0x2e5c0d14a25939e))))) (q (q (q (q (w 0x155444d4a5793d6 0x158445d4b978ada 0x3f925cbcb971132 0x26dc2618a570402) (w 0x21542b6884f07fa 0x1b5437e81bb012a 0xb0c04a8a190586 0x371c76f8ec6936f)) (q (w 0xe52618c1a10b9a 0x12fc3128aed0d26 0x4ac7c68d4b095e 0x6ec37e86d5136e) (w 0x1a4e5ac8fe6897f 0x12fc37ec9870129 0x189434c49b78586 0x1b245888de695db))) (q (q (w 0x8947ec4b118ce2 0x5644c68dc90c5a 0x14d60f4853496b3 0x21e643d855b10f1) (w 0x2004501ca0310bd 0x133448b86430a0e 0x193440d88ef0892 0x26dc0dd8ddd064e)) (q (w 0x2162678c2c3080e 0x156c42b4d71897e 0x2546788d719ae2 0x339c42f4cf18586) (w 0x38bc5df4ce799e2 0x6ec283884519ce 0x3f244404ce7936e 0x141c6738873123a)))) (q (q (q (w 0x21ce1618cf1136e 0x236a673c0cb1a9d 0x1d644398879169a 0x12fc04a864d104e) (w 0x33ba439c2c319e2 0x26dc43982c31eb6 0x28dc70f48798376 0x188c1108223001e)) (q (w 0xb04441824d1fc6 0x2114095888d0ae6 0x24740588dbd0a0e 0x25425f887310f2) (w 0x395c0dd89b70586 0xb0c04a8d7110e6 0x22742ad889a8377 0x12fe23d86568587))) (q (q (w 0x3f3a439c4bb1c6d 0x21e608a897b11d6 0x374a46dc97b1d11 0xcc0a749b78da6) (w 0x1b442ca837699e3 0x369a1bbc507148a 0x26da6b8c5951502 0x216c4288dbd8c6a)) (q (w 0x105c4ba4dc58376 0x17343054dc7817a 0x297c01484409bb3 0x20b44884029863e) (w 0x1ef445e482d8ce2 0x83c13d47bd90f6 0x2c0c7a287bc917b 0x13ec2ce85a307c6)))))) (q (q (q (q (q (w 0x300c13b84cd146a 0x1a642bf86270c52 0x209c3798cdf15da 0x206c48b881d11d6) (w 0x12ec32188231016 0x2c0e16b87468f7b 0x3ea148c1130521 0x1b92601c06b0186)) (q (w 0x274270fc7370226 0x168c78b4e2f8a0e 0x1ef413b864b146a 0x1a6442f86270c52) (w 0x212466f895715da 0x191c14584bb0c86 0xa540af82ee8f7b 0x83c13a82771622))) (q (q (w 0x212c3de82a50472 0x214425d884d0c86 0x3714323828b0376 0x16e470f47bd8196) (w 0xbe430986a70476 0x33c0818a6b09b2 0x1dc448b81fb01aa 0x216432588271036)) (q (w 0x1b2436a885f1fba 0x371442588490f7a 0x371432688270de6 0x7ec5ca89068477) (w 0x45442a8d7110b2 0x214425d8239047a 0x206c47787710376 0x371432688270de6)))) (q (q (q (w 0x1ef611d88491096 0x241e53584d91939 0x1ef4152895710be 0x6ec42884bb0476) (w 0x193440d891711de 0x37ec117423b9b8a 0x2052117c1590502 0x68a091c123009a)) (q (w 0x1b4c50247bd83ba 0x5643218e1c946b 0x141c0968a5e95db 0x14d629a8edc9623) (w 0x1b245df882d0821 0xc144b844118976 0xc8a4b8c11d0dea 0x23bc4834b958752))) (q (q (w 0x2164651881b122e 0x1046208885e977f 0xd240074c9d909a 0x371c1c28383062e) (w 0x213c23b83ff00ce 0x214464e8bbf062f 0x18647f64bbf8376 0x206c37988ef0472)) (q (w 0x3fcc152864d104e 0x32745df8d718daa 0x214425d884d0c86 0x2efe425823b0376) (w 0x1cdc42a89710dc9 0x16bc2dc82391dba 0x40c08286a714a2 0x23ac48b80d5019e))))) (q (q (q (q (w 0x209c40e881b0de6 0xc5c42c8ca30ae6 0x8ec42681bb10a2 0x21343218d711096) (w 0x6ec42884bb1096 0x2634112827a862f 0x2efc18b84108e6f 0xc5e0dd8851109a)) (q (w 0xbde15282f71b45 0x3722208c2130471 0x16bc16385510c5a 0x113c4a588e9064e) (w 0x190c47789170896 0xc5c51a885a9297 0x209a11dc23b109a 0x3e7432643179e22))) (q (q (w 0x212c11d885b12e3 0x6ec4db88508477 0xa9471a4a358c6a 0x8ee51a823a977f) (w 0x15342a483d70729 0x19cc21f8a370636 0x141c30e86270cea 0x35ce23b8d729ae3)) (q (w 0x3a7a6d1c31b0729 0x13644a54dc585f6 0x8be1178bd29297 0xe1421d83490f9d) (w 0x3a3e7c47b0706 0x8c315841715c2 0x11ec3e7843b0882 0x39c1ca47cf8c6a)))) (q (q (q (w 0x387609c8dc881cf 0x387e36d86ff0171 0x215471acddd1091 0x640098ad103ee) (w 0x35422483271c3e 0x241c30886690126 0x1c942978a6b05b2 0x2fa4477881d11d6)) (q (w 0x213426c881b122e 0x19244138759107a 0x35456e41f79096 0x15cc0fb483d8dc2) (w 0x393e42c81bb0476 0x213c6b9898703ed 0x8ec05888591c9e 0x7de0dd88510976))) (q (q (w 0x2efc70f8019046d 0x2944330809301aa 0x23bc48b8a6b120e 0xb64413881b0de6) (w 0x212c0dd88510c9a 0x8ec0fb86d509b2 0x35651a885b10be 0x7de171813b13f5)) (q (w 0x209c3ac8b8b1939 0x1a7c0dd88510c9a 0x21446de885b01aa 0xf8c7a240d58376) (w 0x8ee34a84ff0afe 0x340a4a5c94b1035 0x28d626c80d71206 0x2e2e1d483d30729))))))))) (q (q (q (q (q (q (q (q (w 0x45453fca7f1e45 0x1f240588b68977f 0x26bc11e4b6990f2 0x1cc460b49af8f92) (w 0x32761918dae982f 0x3c8a498c9311e45 0x105421c4d038422 0xbec5f04d738966)) (q (w 0xf541a84e4f8afe 0x2a062ca8a809d13 0x21e2288c5110c95 0x28744874e9f8162) (w 0x3792487c2e501ae 0x209c40d875911de 0x31ac21c4a1d8c9e 0x14926f2c69519fa))) (q (q (w 0x194c6f24435886a 0x368a329c61d0c42 0x1dd664a87750ce6 0x1c8c12e86151869) (w 0x1f1617d87c48e47 0x30d6313857f087e 0x189c30b8dff191d 0x23ac25d8b691e46)) (q (w 0x30d434c4de5822a 0x2c46f282a519be 0x1bcc47584bb10f2 0x10fa43cc827103a) (w 0x344a295c52b1e56 0x36a442f4c3589be 0x50c5914cdf8976 0x385c6c781a29b53)))) (q (q (q (w 0x16543128675108a 0x215c691884e9b1f 0x243e26c890e9bcb 0x193a6ffc59b0729) (w 0x2154427856d062e 0x317c48443178422 0x12ec18b8e6310be 0x137c5be43179096)) (q (w 0x20b431f898d072a 0x12ec42f884d18be 0x13945b14317862e 0x32725b1c4bb10be) (w 0x1dd25bec4bb19fa 0x382454247759b1e 0x5841a68550950b 0x378c16141618bb2))) (q (q (w 0x11dc1f684f48587 0x2b0623b8ac098bf 0x327623b83f509e9 0x257c6ed86251aa1) (w 0x33162ca8c95198a 0x195a5bec62716f9 0x360c5be46538ca6 0x26da28fc4bb0a3e)) (q (w 0x12ec64a8b7d8c3a 0x11e46aa8d389aa3 0x12ec5be86989aab 0x22742af889a96fb) (w 0x15744344d839cd2 0x21a66c1886b10ca 0x39926c7c4e51b55 0x36ae06b880d0c32))))) (q (q (q (q (w 0x1d326edce5b14ad 0x13f23a6c7250286 0x286c4c64de389ca 0xa942bf8a7e9c13) (w 0x19c408a86991222 0x29fe062884a9223 0x35c48288191371 0x80c0d1481985ca)) (q (w 0x24160db820c8407 0x332a4dcc66117e9 0xe524efc9df0c22 0x50c7b9416182c2) (w 0x2a1c4dc8cea9997 0x208c405881b122e 0x33ac2bf87de9373 0x2efc3138bf48fbf))) (q (q (w 0x3a3a5b4c8eb16d2 0x16c4281813f1d2a 0x2b74067883c977f 0x2ec463180fa907b) (w 0x16cc19a892495bb 0x3141608b6e9763 0x75c2e14b6f8992 0xe477145c38d42)) (q (w 0x387a01cc4490896 0x3447bb444b8032 0xd9400b830e8d43 0xb24393430f86d6) (w 0xafc63c89ea97eb 0xafe31f821f04fa 0x111630a84450a75 0x228a631c0d510ad)))) (q (q (q (w 0x69c75a4c798ae6 0x22342b988829cd3 0x215c2ad88589d8f 0x3bbe2b9884e9dc7) (w 0x31e44684f1190b2 0x376c1008dd898f3 0x232c2b088a29bb3 0x215c2b0884e9e57)) (q (w 0x38bc09580d49e7f 0x212443c88549ee7 0x236243cc84b0daa 0x23bc53584d90c22) (w 0x21e43284f77922e 0x260429548799956 0x337c3308a6a8a57 0x206c48b887916b6))) (q (q (w 0x340465584bb0ca2 0x12ec36a8e370daa 0x40c084879c90f3 0x134446c498185f2) (w 0x17cc1f386c5081a 0xab434d857f1e8a 0x7ec4c082a5054e 0x206c47788270ee2)) (q (w 0x260632888231016 0x20b46468b4d10c5 0x39d469188710b5e 0x2194430886b10ce) (w 0x1f8c41387590976 0x21e4650864b1036 0x147e28f84fe90cf 0x212c73a891110bd)))))) (q (q (q (q (q (w 0x1bcc25d885510b2 0x1f8c40e88eb104e 0x228a435c64b1036 0x24445d882a7177e) (w 0x2264504811516d2 0x12ec435889d10ea 0x23ac41386f30e4a 0x206c48b87e3103a)) (q (w 0x21e465088670c96 0x19c411d48679a02 0x3a540d288e28477 0xf343ef8ceb1b0e) (w 0x19c44c047df8b62 0x212c0fd87df10be 0x245c405884910b2 0x19fc328881b1046))) (q (q (w 0x3284427850b0976 0x1f7e680886710f2 0x194440d8f7710bd 0xfa2433c6c91942) (w 0xe746e587410f42 0x202c74a8ceb1b0e 0x206c41188ef122e 0x21ae2d881fb0ca2)) (q (w 0x219c432889d1146 0x21e465087df0d92 0x354c6c347df90ae 0x8ec42f85b11372) (w 0x7ec32588231016 0x3c7425d847710b2 0x8ee43c87df1092 0x21961c2804306f5)))) (q (q (q (w 0x217a433c3d10729 0x3c741ac885910d6 0x21e4424823b0d92 0x379211dc8570fbe) (w 0x111c74b47df981e 0x1b943508c74888f 0x21ae16485050e56 0x16c45d18447194d)) (q (w 0x1b545b18316888f 0x21e636a8d00862f 0x3a4244ccb4d1096 0x2f8417c81a7003a) (w 0x255c2bf82a519d2 0x217a44ec4bb1b62 0xb44590889d088e 0x215444c8859169a))) (q (q (w 0x23bc3f1891715b2 0x206c3b8875911d6 0x5ac3288827103a 0x21e418b44478476) (w 0x136406b8902862f 0xc9c727837a9133 0x112423b83fd191e 0x29ac474884f0cc2)) (q (w 0x12ec16c84d91eee 0x206c475891711de 0xc5c42a8649103a 0x16bc56087de862f) (w 0x1b244168c8d1066 0x2154426885f0ce2 0x111e18b84470976 0x192440d891711a5))))) (q (q (q (q (w 0x286418b844710b2 0x12ec3ba8b5a862f 0x356c35e44478daa 0x1b242d0884d0c7e) (w 0x217c3bac6711b62 0x1f7e18b82c705a2 0x14443ba898d1099 0x1f7c42f8db10b46)) (q (w 0x8ec2238ee3062e 0x183c72a4511862e 0x111c46988588eeb 0x8ec325881b122e) (w 0x3b8a288c511062e 0x245c5d647df888e 0x2742416c5b10fc6 0x20b244eccd90c56))) (q (q (w 0x194440d892f05a6 0x13644ef482d90b2 0xb6c15f885f11a7 0x2274427882d109a) (w 0x111c42c884b0256 0x8ec3ef85110976 0x66a11dc857062e 0x35411d42bf9e06)) (q (w 0x111e5bc824c862f 0x5844f545118d36 0x21e418b41618fa2 0x217c3648d008fa3) (w 0xc5c3238b6e8fbf 0xc440b08510905b 0x189c317862b082a 0x12ec4ba8c930c42)))) (q (q (q (w 0x5863e880c508ee 0x632288c1a11bb5 0x152c6188edf047e 0x376470b85cd07e2) (w 0x144451b86991bb6 0x1f4636a84bb1cb6 0x18743128aad14ad 0x396c2888a370fa2)) (q (w 0xc5a288c6d50976 0x21e651a87d19cae 0x4f432480cb1295 0x8ec426827d02b2) (w 0x21e43e8882d062e 0x9f43218efe8fa3 0x144418b482d82b2 0x39f45aa823b0886))) (q (q (w 0x8ec18b81610fa2 0x1a6c291824c82c3 0x94414485a88a23 0xc5a144c3170c8e) (w 0x33c48347d18582 0x1c54003891711de 0x33e29781c719e2 0x19d434d857f16fd)) (q (w 0x14c09c80cf0346 0x190c0bd817500aa 0x21643ef884d03f6 0x12ec6d3823b0a0e) (w 0x209c392881b021a 0x212432888231016 0x328418b8161025e 0xa243e88da71776))))))) (q (q (q (q (q (q (w 0x58418b84bb0c8e 0x33e4278317018a 0x2b8447d81e10319 0x8840078a370346) (w 0x1442144c6230446 0xa2425d8d710582 0x211418b812b19de 0x58428380cf1622)) (q (w 0x33e18b80c50476 0x3c6f0834906f5 0x11dc6428d73017e 0x168c18b81310976) (w 0x38bc18a85251ee6 0x8ec0b08507019e 0x11e43298ade819f 0x12ec067885b0da6))) (q (q (w 0x8ee4cf8ad082c3 0x8da18bc4d91031 0x1c5408e8727054e 0x364554814d1d4e) (w 0x1bcc4fd8b2104b6 0x117a0a6c2110eb2 0x3ada288c4e308e2 0x17ca329c2811bf6)) (q (w 0x11cc672472783f6 0x1f7e40f864a8fa3 0x2066209846b08bd 0x10aa422c5cb1665) (w 0x1664099487993ae 0x240e09d8f4291c7 0x387a483c57f14c5 0x1a8a488c6e11f6e)))) (q (q (q (w 0x1bcc48b88391cf2 0x84411c88770e86 0xdc75348778cc6 0xe861d0858e925f) (w 0x31dc1df86150891 0x16042b585f29297 0x1164553835092af 0x15242a682770b96)) (q (w 0xb8c0a38f4c9303 0x151c0278164933f 0x1b245c949b98a92 0x277e135854893af) (w 0x9ea257c4af09f1 0xcfc22f4a09809e 0x28de1808be0946b 0x182252bcf710d45))) (q (q (w 0x6f46ea4a6b87ae 0x11c451a41bd8a4e 0x312c0074a3589c2 0x2b4667a89fa9583) (w 0x282a5adc62b08bd 0xf3c1ca4b638c7a 0x2dbe2708d2e96d3 0x14425bcc4dd095d)) (q (w 0x18745c145118c7a 0x2e0e00480de96ff 0xd525c9c55d1de5 0xd2c21b435588b2) (w 0x36c0074bad8baa 0x3ad2607c0dd177f 0x1afa618c5890b02 0x31d63678af91d12))))) (q (q (q (q (w 0x2fde62d8bf70891 0x3e12642c6b70bc1 0x2cca646c63d09c6 0x13c7e14b338c6a) (w 0xacc3874c9395f2 0x19843b184628e1f 0x336a3b1c61d0c4e 0x198c7924cdb818a)) (q (w 0x33cc5fd4cdf85a6 0x221263ecc7d106a 0x164a679c8870376 0x3aaa2c9c7310ff2) (w 0x6740af876703d2 0x199c3328ac499eb 0x34be15782f89a03 0x36826a9c1fb12a9))) (q (q (w 0x8c4f44d5b8502 0x184c483852c93d3 0xabc11e8239021a 0x25ae157896a920f) (w 0x23626b8c6d71a6d 0x13345584d7397b6 0x2ac62a085af0d7e 0x1a8a6d0c5951979)) (q (w 0x11226d3c6631256 0x42a6d8c40d0906 0xe94764410b873e 0x2d8e2718b629b97) (w 0x146422084a30d1d 0xcac1b2451985f6 0x13046b64c7798ee 0x37661e189609adb)))) (q (q (q (w 0x3e0a0fec73b03f9 0xccc2a0473b8166 0x102c2154ddb8292 0x37ee2b1864e9bcb) (w 0x2afa70fc3cf06a5 0x2b542154abf8972 0x302e16e8c0a9c6f 0x393e17e858711cd)) (q (w 0x29ba72bc0df08d1 0xfec27f4e5b89c6 0x147e25d851e9cf3 0x3a2626e84ad09f1) (w 0x1a3a748c58118f9 0xc0463e4e97884e 0x19044a24c7d8b02 0x336e25e8cda9d6f))) (q (q (w 0x32ee10882e51975 0x117a779c46b0a3d 0x1a2a77fc63708e6 0x129c7274f1d894a) (w 0x151c0f385e09c9f 0x157c6654f258a9a 0x3d0e23a865c9997 0x10e27a6c46b0871)) (q (w 0x46c3b94f73897a 0x31223b9ca290566 0x11e44d44f838c6a 0x96c09d81069f0b) (w 0x129c7db86a104ba 0x5dc50b4107894a 0x44430b81070652 0x1f74619851b022e)))))) (q (q (q (q (q (w 0x1eac3ac88ef0f1a 0x41e18087af0f4a 0x3ca4290823517f5 0xc044a088eb11ea) (w 0x10347a484488a43 0x1e96086896a8d43 0x35023d5c4e11a81 0x1b1c21b4a1789ba)) (q (w 0x172431286770cf2 0x113221bc6cf1a26 0x15dc46646c78c22 0x9f40ab8188919b) (w 0x388e71189e68313 0x3e367c585b718b5 0x2b0a7c8cd67109d 0x3132561c6110c1e))) (q (q (w 0x299c7914f9d8682 0x10a2533c97b11ea 0x3eae4a088eb127e 0x27527d7c34b1089) (w 0x296a4eac1430a06 0x165c2924a5b8286 0x2e7e0fd8b9e9f8f 0x1c8e0a1832f0e45)) (q (w 0x27ba7e4c1fb1a5d 0x184c5664fcd8de6 0x123c1ea8da29f9f 0x19042098c5908ca) (w 0xf5c1ed846098b3 0x3f6e25a83949faf 0xd2c54f4fdf898e 0x12e471f4a9f8c82)))) (q (q (q (w 0x3f9628388129fc3 0x3f9e04e80a501e1 0x313a24ac49501d5 0x8444b54c4f882e) (w 0x3cc53a80fa92d7 0x3ea61f28fa894eb 0x13d27f4c4dd1b31 0x241a7f6c3f10dae)) (q (w 0x209c40e86f311ea 0xad61a282b4920f 0x3a8225ac4b50875 0x115c5994ea188ea) (w 0x2f7a22bc5071d72 0xb4c4aa4b338d9e 0x1d4e3a98e9297bf 0x187c4a7831513cd))) (q (q (w 0x13040394e938c42 0xe7c76440738722 0x7ae0f5807e9d73 0x3c82671cce30a9d) (w 0xac47c34ac39586 0x257466f85b70552 0x3c862b582d303f6 0x2e8a7f8c5b71f0d)) (q (w 0x1d6452a4ff39b6a 0x3abe1698eae9feb 0x338a7fbc1e90345 0x1fac3ac8143174e) (w 0x1b4425f454f8a9e 0xb4c0a189cc974f 0x1b4464349cd8abe 0x33d45558eaa990f))))) (q (q (q (q (w 0x7ec5444ce388b2 0x1d643f389f89513 0x3bce3698ef299eb 0x183430581c11fed) (w 0x37e427d4ff7852a 0x33ac0d38ce89bf3 0xec44f44ceb8b0a 0x27a609685270a52)) (q (w 0x3fe62c0855317c1 0x240a7fdc49d14e1 0x33d44204903842e 0x288267ac6a3108e) (w 0x13e2a38549009e 0x326a510caab1371 0x12643184ffd87ee 0x28604e80a108c6))) (q (q (w 0x124c62c80a70c61 0x104c050843b087a 0x3eba050c5070c82 0x165c65f40a78c82) (w 0x28600580a08927 0x7aa62cc7df1419 0x15cc43d41eb87be 0x324c1a8487b90ea)) (q (w 0x198c4de4af995f2 0x400617e84309f5f 0xf4c1e788ff11d9 0x11bc209845ea007) (w 0x1ddc18750058c6e 0x1f8c48b8abc8eef 0x26d471b4abd8b62 0x1a6c2fc8698936b)))) (q (q (q (w 0x6e00d89f09c6f 0x15327f1cfe3001d 0x19041a2850703ce 0x275a2eec5dd0bc2) (w 0x18f45e349d789c6 0x10062008d5e978f 0x2f1e2e784e9178d 0xcf22e1c5c30d49)) (q (w 0x401e1b2836d006a 0x3b4a5d2c0611749 0xd3c68e4ed38a0e 0x105c05e843e9a3b) (w 0x2740075009862a 0x1282699cd431a66 0x13da04fc439013e 0x19dc6ab4d43897a))) (q (q (w 0x379c0f489e09aaf 0x30da4f0c6710d7a 0x104c2378cfd1a66 0x34ce14d87bc88df) (w 0x2fee47588f517f5 0xc826f3c1e90bc1 0x3ca2013c0270766 0x250418085810dd2)) (q (w 0xef44a546e991d6 0xa540db87bc9297 0x289c309870e8f7b 0x23d441386f32017) (w 0x117413d500d903a 0x190c0ac88fb0a96 0x294c0eb87ac88bb 0x133c74a88df0b86)))))))) (q (q (q (q (q (q (q (w 0xf5461d47ad8cc6 0xb2c36f4a5386a2 0xd247394c3b85aa 0x10744df500f8c86) (w 0x274e20e89d2937f 0x99c4c68de70a91 0x87c32187190492 0x92413580aea023)) (q (w 0x7a413d40af843e 0x404e321815f1566 0xe541a88b312021 0x204c13d83d7052a) (w 0x3410f85070c86 0x106c20b8627033e 0x404620e80a90146 0x87c14a82670491))) (q (q (w 0x3e7e7cf85aaa02b 0x14a429383b10642 0x1c6458c82b9047e 0x67c00585070c86) (w 0x2a420d84170c4e 0x40442a44719883a 0x190c0518719202a 0x2cc41a847198a0e)) (q (w 0xf5c55580db072a 0x34409854904f6 0x18c4511829d0cf6 0x190c283821f0e32) (w 0x3e7a0d0c19f0342 0x1bbc29485270762 0x2fc04e8b190486 0x19ec14e81a1015e)))) (q (q (q (w 0x18c453886750532 0x141c321819f0e32 0x2ec12640af843e 0x68c09785270382) (w 0x2bc10f850702be 0x149c2cc8de68177 0x18c40d182430d6a 0x28c809827b04ee)) (q (w 0xf5c057821f013a 0x141c05d85491026 0x70412640a38c86 0x35fa0d0c12f0a4e) (w 0xdc427a471992b2 0x126462289e71f8a 0x1b6433e8c550722 0x2a41a886310e32))) (q (q (w 0x2c3c809827f01b6 0x6840d18583155a 0x204c2a483d70146 0x2c00680af0176) (w 0x28e10f85070c86 0x4c47ea86ef1619 0x68c20f8b1e815f 0x1bbc2cc8393049a)) (q (w 0x4c47ea852706a2 0x37b429240bb8012 0x27ac2ca8f351c6e 0x1341a690130bc2) (w 0x403c0b188130a92 0x141c700821f0c86 0x9321b8c0a3001e 0x2a54377901313d6))))) (q (q (q (q (w 0x141c1b881311faa 0x15e44514371843e 0xae40d1471990e2 0xc740d0824d0b56) (w 0x2ec29485270dde 0x58c00781311faa 0x190c2a485471566 0x2ee051821f0a0e)) (q (w 0x263424e89eb0619 0xdc472c86710bae 0x2ec10f85071c02 0x2ff48078320861b) (w 0x16ac4f385270262 0x288c318841f0722 0x28c10f85070c86 0xdc605d85c9061a))) (q (q (w 0xac377900f001d 0x141c09781a10a52 0x13d224ec0a3043e 0xc8429285f90bf6) (w 0x107c24b84910722 0x9ec23f829d0c62 0x2a9c0268aab04fe 0x190c80781631026)) (q (w 0x2ec051821f0a0e 0xdc40d180a3001e 0x124427a4371893a 0x17ec3188395092e) (w 0x16ac14c85cb0bf2 0x9fc18e824d08fe 0x2bc29485270dde 0x68c1b881311faa)))) (q (q (q (w 0x2ec10f85070c86 0xd42057c49d061a 0x204c026800f1faa 0x2bc0af85d92026) (w 0x2ec051821f0a0e 0x368c7e38394815f 0x9ec14e8631082a 0x87c2a28351009a)) (q (w 0x141c60e8cb50346 0x2ee2e58643015e 0x58c14ec131001d 0xdc652f800e861b) (w 0x1534186c163061a 0x2bc28380a30176 0x4c41b840bb8c86 0xc342a44371801e))) (q (q (w 0x190c05780a30a0e 0x6842198528861b 0x1ad44c68631025e 0x134809827b1556) (w 0x141c1b881631026 0x190c05780a3043e 0x3f5400740af861a 0xc3405780bb201e)) (q (w 0xdc2057c0a30a0e 0x39ca05dc5070146 0x16aa186c643069e 0x149c1ca82b90b96) (w 0xac5fe831d049a 0x2832015c507001e 0x14a2219c64d103e 0x68c3d4802b053a)))))) (q (q (q (q (q (w 0x15342a3815f093a 0x2ec051821f0c86 0xae28380af061a 0x57c55686910b55) (w 0x1ea420c81a30c62 0x1bbc18e824d072a 0x3c09885290a4e 0x28c10f8643093a)) (q (w 0xd14283830d0176 0xae057802b0696 0x232051c4191425 0x41422440af87f6) (w 0x19e454b40bb889a 0x1136262869a853b 0x125e424872710b1 0x214a24ec0dd1609))) (q (q (w 0x9ea2ecc8510376 0x270a2fdc6310d6a 0x58c7f2469191ea 0x1cdc0d146b5801e) (w 0x190c6be8583024e 0x14ac03a80f68e4f 0x8944c680eb0b4a 0xa2c55382711342)) (q (w 0x11fc6d184b90e4e 0x13401585070c86 0x58c1ca834f0692 0x6f46f880848a57) (w 0x17ec11281a30b4a 0x281463f841f0b06 0x190c29584790d9a 0xe540b1802b0a0e)))) (q (q (q (w 0x1240268043069e 0x32fa295c00f0d6a 0x227a35acd7d1a3e 0x1cde650886d119a) (w 0x204e36184ef0d75 0x1ad240fc0250771 0x339414546b58056 0x241447b486d8056)) (q (w 0x89417580eb0112 0xecc4368aa704e2 0x58c32186b50752 0x134021852b072a) (w 0xac064800f0092 0x18bc26384388093 0x26342d28cbe8193 0x1246d180c904f6))) (q (q (w 0x14ac1ca81630c86 0x1c9a024c00f009a 0x49c7ec40c99b46 0x17ec1d882250a4e) (w 0x3b7428386430e4e 0x13402480c9083e 0x3c1ca8163069e 0x190c1a68d208093)) (q (w 0xecc65f40c982c6 0x1f6432840eb876e 0x5645fb43b38602 0x112462d853110ae) (w 0x193440d88ef122e 0x2762295c095080e 0x7342f483c90906 0x1dc417c86a50d46))))) (q (q (q (q (w 0xe9440d8917104e 0xabc594866314c6 0xe12298c81d11ea 0x39446d045fb87ee) (w 0x24ca35ac595197e 0x2b5c344879b074a 0x198c34584830cc6 0x207447a88270ee2)) (q (w 0xf24325881b122e 0x3a393cda715c6 0x93c09882490446 0x21b631e8e5a8fb3) (w 0x95612d825504b9 0x21c626186c913c1 0x19843078d3d0d85 0xbe40d58688919b))) (q (q (w 0xc141b248f78562 0x1d741e683c10b1e 0x28341ce8e06879b 0x1e3c40e88f50216) (w 0x1b82482c649104a 0x25841e683c10062 0x113c224840d081e 0x1cac74d87f918b6)) (q (w 0x245c477872f0e62 0x11c0f281648063 0x151c2a583e10c86 0x113e0f48c84879b) (w 0x115a1aac04d06a9 0x1b2c69b44578a5e 0x256625c8c9c9267 0x35524d0c4c31a15)))) (q (q (q (w 0x1b4c5be49c38da6 0x253e23b894e940b 0x3dca509c419142d 0x11c415a4a1788f2) (w 0x29c62749002856b 0x3262265c4cb0b4d 0x2c03945a78ada 0x2a9e3de8ff680e7)) (q (w 0x3cd214ec6250539 0x159c63e4ab38c3a 0x2c3e1c78f9c960b 0x3eaa58cc47b1d25) (w 0xdd442d4b1f8602 0x2df66498c7486eb 0x275262ac6430a8d 0x159439149d58ab2))) (q (q (w 0x1d362ac874c8e47 0x260256ec0c515b9 0x15dc08349818c86 0x75605e81d4820f) (w 0x31d645085611191 0x222a63ec3fd1665 0x2172642c8830ac2 0x3d6c4834c998376)) (q (w 0x3b1453a4c9d8c9a 0x3f7404a4ca19af2 0x377419380ba9a17 0x2ec5a6884c8177) (w 0x23bc4138759080e 0x3b8c685864d1036 0x2ee04a8987012a 0x203268fc2271fc5))))))) (q (q (q (q (q (w 0x16ac05881a1041e 0xbec189884d133a 0x4ac677802b0a4e 0x254771884b0a0e) (w 0x6ec32688270eb2 0x2ee37e80bb1a16 0x1724599863b009d 0x35bc125404f90be)) (q (w 0xa9478a41a185f6 0x207405888f5049a 0x13c42e864d133a 0xbec144857f0342) (w 0xac65a8fd5197a 0xff40dd812b19de 0x2672027c5070176 0x2134425864d03b2))) (q (q (w 0x198c6b5881c8343 0x2174426884b0c9a 0x1d020ecc4070376 0x3dac240828989aa) (w 0x198c1ca852b103a 0x377442e83410c9a 0x1fbc3bf81bb03b2 0x142c2f2816b0afa)) (q (w 0x2541ac804f0a5e 0x242237ec0bb1b86 0x1bf442f84371a22 0x1bf605d85071b86) (w 0x14ac40e8f6b0511 0x217c326866303b2 0x14aa144c1bb10ba 0x217c14481d9099e)))) (q (q (q (w 0x3f0a0ecc1bb10ba 0x1bf40ec8b3302fa 0x15f43f7877f07fa 0x25405d85e502d6) (w 0x13c297850b06b2 0x32c45e8796809f 0x24b4686881d058e 0x766203864d0cc6)) (q (w 0x198c0ec8f6b0f85 0x135448b8e95103a 0x193440d88ef0892 0x370a144c85d080e) (w 0x2b9a224c597103e 0x6c215452b8a0e 0xff427d401b8852 0x6841c646fd8176))) (q (q (w 0x129429586631ed6 0x193440e89410852 0x15fc65f41a1880e 0x2f6429780391e1a) (w 0x238c65f481f880e 0x6a40b948bd9ba2 0xa3c0e381390e62 0x17e478a89b90a92)) (q (w 0x16bc38341738afe 0x14b409981a51d5a 0x15f43cb88bd02e6 0x4400e80170dfa) (w 0x27c425187ed0ebe 0x1cfc1c687950eba 0x207c26684cf0036 0xd6404a81a105f6))))) (q (w 0x142c05d83fd0bca 0x3dac02785070a5e 0x250441387250cc6 0x2f64295881d11ea) (w 0x193440d88ef122e 0x3f4c43f401b880e 0x14ac0dd801b1122 0x37))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,216055242866692),(13,571997516569420459914923008085),(15,66498890031625530464845957),(18,98967322140813),(19,116561655931021),(20,8449626720235536687237),(21,127008962437301),(24,37728668508700704392638869975338438162888278786092),(28,6936836652629963069301345479131208),(36,42374010715946587046437488984683856004),(39,69823915596847035768823893),(57,13758529669),(74,66527433515093),(79,5071152112789361040432389019574406),(80,69823915677937673894011027),(81,9335160511064878801074),(83,1085494519158989007),(85,100067639189659),(87,112711754170504),(91,762659319474213650280250245124),(93,1080974419608395861),(99,117110136283270),(100,9408879933364500881543),(103,139102516093015),(106,139103724535895),(113,14362787991),(114,1121500773102297223),(115,9224371956932157210771),(117,127008962617485),(124,1139536062198382740),(131,464165919959773914264489918094664689705001),(133,12101532537847171063878),(145,616563963369094323335022846103),(158,1040432131384615062),(165,17531416839961858464342022),(166,8782535928677774469136868375380008),(176,1139536064346128471),(182,14832746700),(184,13909236889828251312135),(187,12101532538946816909380),(196,55315034761450421757214855),(199,761165517469425716),(200,571996610465446166234165280937),(205,4575067281746565644332),(217,15237560077027937501207),(221,16979255381),(222,8707894651362471116941),(229,108210298305266000844955695),(232,1396146124410445839),(234,8117540287063462060179),(236,334868258507801496758105535737272264728646),(239,8855373998672353263752),(245,16040190086),(251,11437553313092724973609),(254,14610325736477352624168),(257,132503634845868),(270,14905252968024146075666),(277,1121499673590669476),(279,9187518997881305768086),(285,7748761920290473498058605715767332),(290,14832845006),(298,767611684168060962188527058950),(304,1810638),(311,5172633490890096238072543470485671),(312,855785096552431766),(316,9076653869361651949718),(324,2810228763273366317329049276205418873726083142),(328,49187399129987718660791845226631184389),(329,130870721258093759498174490),(334,9408970008105223291046),(335,140754199961781),(336,9445881518899099820187),(346,1085494518219350212),(349,16980091054),(351,7220844859465535438902946792112174),(353,1080990367828877417),(354,138551150149807),(365,1031427681043259561),(376,38387564205347329960124464),(379,911200342696493398523239858237),(390,1040455773166428295),(391,6653432566578965862614287772098630),(395,8523538487),(402,125359158239381),(408,828755243457372197),(426,1035947224730230935),(431,31133566511758590756855830),(440,8449626716384896630918),(441,8707894637619850805385),(442,14496546936),(443,626472924403044530714580517032),(447,76775866424604137023193254),(454,224306412503116),(459,11363685274753373192237),(461,140754468774062),(464,13429734148748914237484),(465,136905372393641),(467,1085493419445690537),(473,36573991008492346556457033),(483,68629144009654251201440942259461283910),(485,9408699765738161119380),(486,589329282504851990483918438568),(488,140752254075087),(494,122607224676495),(512,1153054011731550377),(520,1387141674538803220),(537,572025880273846364),(538,8707894651365222981845),(539,1148550411634589865),(546,108202919607636519708975187),(547,594282856124428834031961260180),(548,4888627757516640124024896825491624),(549,378322711073669126),(550,9335178530960543686844),(551,1080995317175402687),(555,1121527164602982526),(558,71939609667245170526445737),(560,999917878962077846),(563,118211393167510),(567,1121518367771648213),(579,27203967239142594794635270),(581,1085493417432424617),(582,117657878831238),(585,1085494519158907076),(586,121508518387858),(587,13577884594527158501480),(590,8523364137141049639047),(597,13245226163519336554518),(599,1153060607727722712),(602,986407079945846932),(607,1153058410315030729),(613,1153060606586601646),(642,222105577119788),(648,1148536116573970630),(650,15237573608719084118071),(652,7707850503865366739109016880250917),(655,77380587588826833606058184),(656,8458074322377402419127344983253045),(661,69823915515759152731971669),(664,13909417057456000319541),(666,76775645023141754001875113),(673,136905372541112),(677,130857387475110),(679,38387453520386983515840553),(705,1148544913941913775),(712,74659618924862195027583140),(713,37480722248663321169739820),(723,99136381775375726545518600),(724,139102516609205),(736,13134568225872583925796),(737,945896811412547764048678862926),(745,76473745654667421163258044),(748,16980295892),(750,76775645059170552631640265),(753,1144045712428294318),(765,8892303533760948240520),(768,42706561148373901544179663888843186345),(781,1945622115810689074),(809,631424684191034964569100369974),(813,139104932782264),(822,108202919607636518030991401),(823,815249400767217812),(840,1878122549037973564),(841,1080990369707925609),(843,633898146602641133520477913256),(848,114860570999345522087223366),(854,9482775003198496850098),(858,76473450461726246140805320),(863,1153061708313116862),(864,92915712581717),(866,34156250045217882449068076),(867,1540298698364862486),(877,213856219611140),(878,3481897),(879,213858904293420),(880,218254266122244),(881,4612100396326377136148),(882,222652312633348),(883,224851335888900),(884,1032479775865302696978226421780),(885,15385147558008749203476),(886,6235508459202897682505),(887,8449626715836416032917),(888,31131979875570177766735876),(889,3547445),(890,11363649242107861958661),(892,2400521),(893,9445872502354264948909),(896,9445881522747390468275),(897,53175367061161308051770947012514693126),(898,3318037),(901,102763269865144461029916692),(902,3252517),(903,11363757328498919055401),(905,16711614590),(907,3252519),(908,9371846801737359761513),(909,8523301086745326813319),(912,3449129),(913,31133049917338539434254358),(914,3547433),(915,314474553374966073163514363964),(916,128452426897000134244352014),(917,217707194990636),(918,126941269622481847775969294),(919,222105241501740),(920,224854020571180),(921,14646976032994075500562),(922,14757656497436332810258),(923,1117024662406365289),(924,126035017979635242799349786),(925,1787975784867209222),(926,126941712344346214680379418),(928,216060075294796),(930,1031445275444158597),(931,14093884496544566591535),(934,130879428305966674848686121),(935,89464347903039054343880711),(937,1724948482110185510),(940,3547447),(941,220458121805900),(942,222657145061452),(943,218259904036963),(944,224307217989731),(945,115461677011617815458734142),(946,115460939060763134205345854),(947,8523251547150365327510),(952,3547457),(953,114859316620751259287593005),(954,108203399250004584214224969),(955,8052928732751245404908847303827526),(956,4612077878329112715317),(957,3318085),(959,216060880781411),(960,572025877991931974),(961,3252551),(963,99438207415430458393681993),(964,136901614297140),(965,3449161),(966,3481929),(967,3514697),(968,3252585),(969,222108194734179),(970,217709342736460),(971,1878068121400131634),(972,1896082519909613618),(973,63478060952964682481458105457817665596),(974,4464575988282216226838),(975,63140865378312755798626622640855826476),(977,2250741493062791380996),(978,743162666113474610),(979,15384967400829044949012),(980,9076816018191838306482),(981,9076770979996205965447),(982,63473212974268260201140573207802650668),(984,4685968444562810036279),(986,3449175),(988,3514711),(990,12819341489),(991,572025877991956502),(992,208915598770235),(993,3763586205431351590988),(994,107601666449312979251273769),(996,126034354072493372836585513),(997,125909249589285),(998,959377234770149510),(999,75264155657681749908463764),(1000,17114800343),(1001,1026930674324283433),(1002,762589200042650530362150666244),(1004,8449455563656137965702),(1005,563012082606710825),(1006,3481957),(1007,25569468520),(1008,1153060608197492910),(1009,3383655),(1011,3449191),(1012,3481959),(1016,762589200042650530363560067078),(1023,8892362086603417518213),(1024,140204712976606),(1029,3481969),(1030,170430141227058),(1032,1860053722890649650),(1033,9408965512754617852094),(1034,1040455772025577641),(1035,572004987136565298),(1036,1108007568553976006),(1040,572025877991710773),(1044,1153054011731779789),(1045,140202699604172),(1046,1040435979809628329),(1048,9224480046622218576019),(1049,77380587633869427754893516),(1051,945897415875457571913424764975),(1053,14130714927699797540944),(1054,14648255077280830267396),(1058,9076883578784258318534),(1074,972891882211803271),(1075,1153042465517404364),(1076,1080990367829262441),(1077,51509674140275275643758341775834628100),(1078,140202162692246),(1080,140204713099486),(1081,1153060609002741961),(1083,314474553079592963810383011860),(1084,102770058275970783923052564),(1085,8855337974270226407476),(1086,1153060609606852813),(1100,227057674674231),(1102,1031445275242733732),(1115,10773389486384832880644),(1121,127008291610825),(1126,7261734061884462672133291944763462),(1129,572019281995948105),(1132,12618036868861838114889),(1133,126034501659974902867107860),(1134,846777897163497605),(1135,1720444885033271358),(1136,1720444885033271351),(1138,95118830026900),(1139,114860497212369227316109380),(1140,1720444882952806462),(1141,3416421),(1142,9408812373322977894598),(1143,3383639),(1144,2810185),(1145,3383607),(1146,3416445),(1147,14020966716627682312237),(1148,1153054010657964239),(1149,130857387319462),(1150,14093884496544566927422),(1151,1153061708313116883),(1152,990911774722244748),(1153,16624611785777595736539140),(1154,38388007003775638369280070),(1155,13909876463652198326292),(1156,140202699505868),(1157,17114587340),(1158,1396149973036736534),(1159,572004986129932341),(1160,37782363308647188701167620),(1161,1531274456680013844),(1162,9408839395470833500310),(1163,3383679),(1164,4686035995259021279292),(1165,1540278907021344823),(1166,69824827531319),(1167,968391031363379333),(1168,1035932930072174726),(1169,1153060609405583580),(1170,13208364209916567396422),(1171,119305065365576),(1172,14563606600),(1173,25703686248),(1174,572025880273862718),(1175,30829305680793252348968964),(1176,30527664611779644701933609),(1177,1148554810352263384),(1178,51177306289147568795227908702914912262),(1179,1544781406935744532),(1180,3121461),(1181,314465485176778209904411656236),(1182,391846156621488148),(1183,107598235323379625314820132),(1184,3416405),(1185,8338387735762541396008),(1186,9076838540038265970854),(1187,8523368657784919367830),(1188,130881457555906122228359190),(1189,108211478896886720404004943),(1190,4464580473187998277652),(1191,117112082899145),(1192,9445881522749269713084),(1193,1720444884831944759),(1194,38388006967746290587762736),(1195,111225787599531549271654441),(1196,1153043564693397705),(1197,1387138925356941332),(1198,314474553079809160784839688240),(1199,9445872508951536042172),(1200,3320765255823988736044),(1201,1148557008704356527),(1202,140754200223928),(1203,7932928714643804070023),(1204,139100570427539),(1205,563016477566214180),(1206,544965795038658580),(1207,990910679707459732),(1208,66526292402229),(1209,59152937982236026147248892086602645550),(1210,1139529467276443796),(1211,75264155698215245596508328),(1212,105015844151461),(1213,3416373),(1214,1153060609002676412),(1215,7748766872050630666602952947908646),(1216,4888632711090518013833922097856678),(1217,623994323798635246088541937828),(1218,257522057164249056065618214932),(1219,131956697145449),(1220,1071983718196240553),(1221,1139511873076895892),(1222,140200551833772),(1223,3514709),(1224,59485062437019035182344139724971720708),(1225,1153058410314768553),(1226,1153060607592603709),(1227,3449209),(1228,21542936680),(1229,4464580494630958309396),(1230,544983389372448788),(1231,314473646274736963223181254703),(1232,16980517086),(1233,139102919516314),(1234,9445872498505303064781),(1235,1531270607113969684),(1236,140204444418232),(1237,140754468667600),(1238,140751985573981),(1239,567642167764628043597491691458048284762148),(1240,139105000104117),(1241,9445818464105330745541),(1242,37783396443447943907213332),(1243,139104933036245),(1244,74357719596934550942761128),(1245,7932928714643804045462),(1246,563017031751532604),(1247,9076816019291618295955),(1248,972894631259349140),(1249,139104932765844),(1250,38388006873147058443141158),(1251,136901613240372),(1252,1396185707164614694),(1253,129757540024420),(1254,4685981958111276490793),(1255,12147925126),(1256,1031448573777617060),(1257,9076816018189959184531),(1258,32644797613767974040444964),(1259,9408979020254428192974),(1260,33854018585810625662386222),(1261,10921215642752396894246),(1262,572025877991931926),(1263,74357719596934551144161431),(1264,9445881522749001416924),(1265,31133160660864922755940356),(1266,1711498158918287452),(1267,9298240002969432588484),(1268,76171182104325590422462597),(1269,139100905971886),(1270,76171182104325592368906373),(1271,1387141674270367780),(1272,30226466255621554296102916),(1273,13134635782615975370788),(1274,828762948898160788),(1275,1139536614974398628),(1276,886458763938104537795170590758),(1277,1396149973036736550),(1278,114362967769224),(1279,13134545706772720951337),(1280,9224412492627606724791),(1281,945889562543661582778913972306),(1282,139104932765884),(1283,89464348029142593159110694),(1284,74356280566225577106915463),(1285,1148557009711120606),(1286,1711437685778645084),(1287,1396185707164639270),(1288,9187586538679361257524),(1289,1108005919353659527),(1290,1387177408264028180),(1291,136903493566660),(1292,126459139006569),(1293,1153054011731607725),(1294,36573843389496062011432982),(1295,77380550699847784177729740),(1296,5152341178370925285340585898918056),(1297,140204578291884),(1298,1139511873076895878),(1299,1711436586065731629),(1300,14020088513050473570349),(1301,1148538315932745878),(1302,1121522214786998441),(1303,14020088513049064480837),(1304,1531305793096949828),(1305,846777897297813668),(1306,1108003719927685321),(1307,107598382910852910686052425),(1308,1031425482020004013),(1309,1121496924677243028),(1310,7708197100478707265419444872773700),(1311,12685058222),(1312,15385147558010427047996),(1313,99136086627470547662479430),(1314,1139547611097522392),(1315,1031448573240516772),(1316,586846752337617685906125824068),(1317,828761849185280148),(1318,1121500773102297238),(1319,959367338091946117),(1320,1720444882952634419),(1321,631424986976031819071848169606),(1322,170430141227046),(1323,945894393560854487196821340198),(1324,945824577910313307724025806892),(1325,11437445226701668032534),(1326,972894631594008597),(1327,1031448573777313925),(1328,1540278906014556182),(1329,1711436586065690677),(1330,114361021866126),(1331,126035128835757662777286697),(1332,170427993727014),(1333,77380144848943670346965168),(1334,14020088513050473963612),(1335,1108007568553975958),(1336,9445881502405955821775),(1337,1085478023464296614),(1338,9298149904035225960588),(1339,1121515618052923526),(1340,7969930299079092641925),(1341,140752388227165),(1342,572025877991956535),(1343,14295408692),(1344,76473450461726243993059496),(1345,1153054011731583152),(1346,68626588210661664615649895393501167638),(1347,14093884496544566927454),(1348,314470926191642825358326612009),(1349,13245334269153927553118),(1350,136905708413112),(1351,136905372786872),(1352,17047216301),(1353,1121523316177813670),(1354,14362534021),(1355,77077544414117043620905126),(1356,309519165813126866775161995317),(1357,1607853794636169276),(1358,314474553079768617940953825316),(1359,1040450275608510671),(1360,1108005919353659590),(1361,972895730301067411),(1362,136905708085432),(1363,1153054009718202557),(1364,1387164214124494893),(1365,1144046262788087982),(1366,9076883578784056729766),(1367,38387490413869084560539692),(1368,487341179120531950215796066445626605879334),(1369,9335183037310157906092),(1370,279807698323500495343442067494),(1371,1071983720276877513),(1372,77380661434359819607163062),(1373,12617996332615759978518),(1374,124826276857169123924820030),(1375,1153040266158514377),(1376,7969930299079226704006),(1377,309517654655852345189689081929),(1378,37783101318059662709833774),(1379,1153054010255270095),(1380,140751985574093),(1381,140752186966231),(1382,14020088513050473963580),(1383,136904701575352),(1384,1697891148070559782),(1385,8523251547150365376687),(1386,4612231011163079073852),(1387,4686036011203080978492),(1388,108211478896886720403791879),(1389,3088727),(1390,68916889244802979571605672),(1391,139104932765880),(1392,1108012517093875847),(1393,4686036011203080994878),(1394,846777897163235461),(1396,846777897162416149),(1397,1035937873579024425),(1398,69823804974946435258982534),(1399,76473450389659304911749296),(1400,1873620046371766342),(1401,1873567272162672702),(1402,77380661366797577248817318),(1403,1022420481855627428),(1404,77077913371533560258347208),(1405,1004350551364132917),(1406,1153054011731550384),(1407,986407080079966358),(1408,1148536666665304214),(1409,1720444884832100399),(1410,37783396483985288355979324),(1411,108202919607636519171989542),(1412,76775866172376166591283348),(1413,572025878327517244),(1414,8449437547608159715461),(1415,69823878770936528099729609),(1416,1040457422299537541),(1417,9076626847213997645974),(1418,76473819184913246393303190),(1419,13208364209916567396390),(1420,76171514226791410088714441),(1421,8523368653936024158343),(1422,111225861386506744800010288),(1423,126034354072506568654004260),(1424,1396163717401862163),(1425,13208332683068834390054),(1426,1139531664621265005),(1427,1080961229026295973),(1428,1711437685778513980),(1429,1085486270942593160),(1430,96768231571591),(1431,139102651064453),(1432,1085493419445952713),(1433,1148550411634475184),(1434,8449626694393858932872),(1435,1720444885033402430),(1436,140754200109240),(1437,8892371093802672259207),(1438,210015244755031),(1439,77380661402831873436532908),(1440,1080973869852729385),(1441,1720444885033214014),(1442,125355601207437),(1443,136904701452472),(1444,222657480679500),(1445,140753663394008),(1446,170430141227061),(1447,6789217068525546537093),(1448,8855464076159304409142),(1449,9371972920119112179817),(1450,1080989268317249641),(1451,8412616117600708796470),(1452,9408879910273145995433),(1453,9076820523440800456902),(1454,9445818455310043119823),(1455,9298185943824139755625),(1456,250091091644622525645818544165),(1457,140204713033943),(1458,9408924972111030050985),(1459,609122116668419436670864162951),(1460,119860794851527),(1461,846777897163571333),(1462,140203907596508),(1463,140751985631439),(1464,68916889132204192324452500),(1465,126035128867289459990429732),(1466,3136320334185749331972),(1467,455616642962588512646844817481),(1468,1153060607526371543),(1469,15384967400829514850324),(1470,631422266597866358114442870974),(1471,1130522268155822230),(1472,10921224649951651635236),(1473,100065692762245),(1474,13134550211474074664996),(1475,37480722248671019093557292),(1476,1531274456948449300),(1477,131406270963909),(1478,4464580466589988847624),(1479,1117018059497611305),(1480,1153061707239112815),(1481,99136086636478846428848196),(1482,1026935627428962436),(1483,1035953272043544681),(1484,108202698242201285109932073),(1485,108202698242202934377373737),(1486,990910679573217461),(1487,10920981455021548027940),(1488,9335025395928628043977),(1489,13208440776058035019846),(1490,114361021833349),(1491,9335174032860353568969),(1492,421966752096624259329823143097241952206852),(1493,114362699612293),(1494,1148544913740849359),(1495,14020097521898996146236),(1496,108203030288100962368938063),(1497,1711436584052031547),(1498,9408965508355497582782),(1499,1720444884831576111),(1500,314474552120465866864751771701),(1501,9150431836806961201300),(1502,37480832969667857997201452),(1503,968374535333134468),(1504,504452641725202508),(1505,1040453574143418569),(1506,14093884498192559104071),(1507,1148557009375387855),(1508,113945944440104512735600681),(1509,1148557009711145167),(1510,15385052987366054699085),(1511,208915598639163),(1512,114861087508177387602452557),(1513,140754199961769),(1514,69219342056131922356371588),(1515,37783396483986388941447241),(1516,115465033918169381509677135),(1517,108202698242201286787850313),(1518,1396220891536703526),(1519,38388006967746290453504048),(1520,13134568226422474448964),(1521,13134550210374026240036),(1522,224857711657009),(1523,33853944789819433645621292),(1524,210015244501051),(1525,881516070503235683983752314957),(1526,1148550411634589886),(1527,13134590742770001485897),(1528,9408924972110828986569),(1529,990910129817288852),(1530,1769949291864244268),(1531,7748727289403400275859065864380498),(1532,1022576255403432186992226877477),(1533,126035128867289459990233148),(1534,108312969494662),(1535,881451090740431394915691765796),(1536,124826092322168343896670229),(1537,120960574783621),(1538,972895727079120967),(1539,14021056788617746849869),(1540,972895723387936791),(1541,1720444884026351671),(1542,139104395829424),(1543,118209782145156),(1544,9408979020803646873781),(1545,1035953266741813289),(1546,33853944789827131569438764),(1547,33854018585804027250196524),(1548,14094753694022032130095),(1549,222105241526313),(1550,1085494518957400239),(1551,9408947493957323702462),(1552,7969961829224622252167),(1553,1531274456948449348),(1554,37783433336941040001228877),(1555,31133566511758590756855849),(1556,103367253227169749989515346),(1557,8523368657784785150088),(1558,68916741670855888258367620),(1559,9445872508951535780027),(1560,51177813418727111886528013115288862726),(1561,107599010140684363212816420),(1562,9445881521099398504667),(1563,1121517267924459668),(1564,30829748465705265861550086),(1565,26105864236),(1566,8523395679381877997718),(1567,981902929958609095),(1568,68915708509054978114142356),(1569,1085481871150792844),(1570,66498779337646440900370566),(1571,68916741666347340694356100),(1572,74357461319984127709347974),(1573,972891882211819653),(1574,68916741666351189388239046),(1575,972894630655205523),(1576,1080995317645164735),(1577,65289669010057028514799751),(1578,1071983720075411639),(1579,8191327264457543311495),(1580,4686036011203349512284),(1581,1720444885033402462),(1582,1148556459619680463),(1583,9445732885817141616841),(1584,959367887847833774),(1585,139100301344855),(1586,140204444623064),(1587,1144046262788169902),(1588,107599010100150317097787465),(1589,1067478469435760772),(1590,60819442221792752143612676989767958574),(1591,462802630415447561746729438637236268081213),(1592,1878069770868924493),(1593,1396172513025081391),(1594,9298194951023394496617),(1595,886464203882927368394676707396),(1596,9372026963314640625769),(1597,1711498158918041660),(1598,1148550411634417840),(1599,1148554810150936802),(1600,1076486768202145926),(1601,119859250946199),(1602,8486403093895547002934),(1603,9335174030109695353016),(1604,14093884496541143916583),(1605,13577375657532561621039),(1606,140204712845502),(1607,1139548160853377244),(1608,206716307038281),(1609,1148550411634647175),(1610,9445872513900143747292),(1611,940942028867029693286547226677),(1612,8322211925),(1613,9445818459157528420528),(1614,69215615403939337012158484),(1615,13135149190774271000644),(1616,9298240007367076249748),(1617,206716307120201),(1618,13208377720165357969481),(1619,14093884491596093440062),(1620,1540282755446382647),(1621,1035937876733272169),(1622,9150404785519161172053),(1623,1540278906820042759),(1624,207266465685591),(1625,13577312604388730724400),(1626,1085493419445756077),(1627,544987237797503031),(1628,140754200355000),(1629,4686017987455434006550),(1630,129757876101284),(1631,129757876101316),(1632,7969961830873688367239),(1633,9187519006128649724039),(1634,77380587629366377950445736),(1635,609136019573626447386241253544),(1636,14093884491595489370191),(1637,124826276857168573564903465),(1638,222852783928990245327164710916),(1639,12654934865557425012774),(1640,1031445275377049801),(1641,136905372713161),(1642,77380661294714143680905388),(1643,140204444664024),(1644,1031445275242807497),(1645,14430150837),(1646,1035925232349929606),(1647,38388006967745190941876272),(1648,1153054011597332656),(1649,5152326320369854208270711832109222),(1650,17114800344),(1651,1396198906136027189),(1652,13134590746619634556964),(1653,911231467998003576728762228781),(1654,1153054010657923273),(1655,1040457421158785193),(1656,10847144912193109417993),(1657,1139528367697477686),(1658,314473646274736963220564008998),(1659,554009278781251606),(1660,9224480049372071608498),(1661,1387141674270367764),(1662,990910679573217413),(1663,544986138151632964),(1664,4612240023311276949550),(1665,11363649245956488470569),(1666,9445818455310043111625),(1667,990910679573143685),(1668,140753663410396),(1670,544983389372465174),(1671,9076883578784056991945),(1672,1148544913740783817),(1673,9445881521099398504670),(1674,1071983720075550921),(1675,1153061708312993982),(1676,1153061708514320574),(1677,1319623416538112078),(1678,8523368657784918950023),(1679,69823915596854736243204230),(1681,13208364209366677250121),(1682,8449581680390569533588),(1683,1139548160517644476),(1684,7261914757906635710466344683380773),(1685,8456732724),(1686,1130507972356915350),(1687,1441220604396478512),(1688,9076770979996205965462),(1689,105015240130715),(1690,36875853429412795251048468),(1691,140754200355032),(1692,1139547609218302100),(1693,972894631594926228),(1695,1720444884832075831),(1696,9076798002144061571207),(1697,122060287942864),(1698,628947897750357090497287733383),(1699,16712081623),(1700,1121523315976626311),(1701,1139543212245663908),(1702,1396185707164614678),(1703,1396185707164639254),(1704,9445872513350387933397),(1705,38388006967746290587762729),(1707,633902378211994207992644591822),(1708,633902378359608698477062373582),(1709,9187518980837935972488),(1710,1616862088905768998),(1711,1153054011731607721),(1712,1387190602873348146),(1713,8892303534860459868296),(1714,986407079945396372),(1715,206716306792489),(1716,1130525566757953671),(1717,15385134050509878386741),(1718,122060287877321),(1720,136905372786904),(1721,7261949420530040992541287413047369),(1722,990910679572709523),(1723,77380144857966262831538351),(1724,138554573168781),(1725,8449581680389965119635),(1726,127008962543780),(1728,1148538865957093530),(1729,1080990367828746281),(1730,1135039063399170237),(1731,13577312605488242360361),(1732,1711436585126035509),(1733,139104396026037),(1734,623994323798635252136325742724),(1735,140204712976591),(1736,9445881516149381390512),(1737,4990042282019735149658621567631494),(1738,139104261497021),(1739,206716307021897),(1740,9076798003793396162710),(1741,8449559153044570308740),(1742,1085489570752692425),(1743,1085486270942576776),(1744,1139543212379906212),(1745,1031444175731146949),(1746,89464975227449398050234376),(1747,4686036011203483729982),(1748,108202661339699891323461673),(1749,12618969118932506058807),(1750,126035018141776923609833493),(1751,1139529467276443844),(1752,1540282205959020614),(1753,8523224525002509721750),(1754,13245334270803194994789),(1755,9408965508355497320620),(1756,111225750706040102915383344),(1757,846777347407683732),(1758,139104932913365),(1759,13758578836),(1760,6287802009404685512048074960191492),(1761,1085493418036633764),(1762,1022438075987558469),(1763,139102718173331),(1764,8523251547150365376678),(1765,490943492714561614),(1766,12544168821175697440773),(1767,1148550411634393254),(1768,135805055565988),(1769,140754200477909),(1770,8707894651362471149736),(1771,175930383761456),(1772,28715308972093318854197292),(1773,108202919607636518232317959),(1774,1040457421293019305),(1775,1842018980395655174),(1776,14631444681),(1777,1153061706836607183),(1778,1531274456545263635),(1779,1144046262788145343),(1780,14020088513049064284205),(1781,15385147558008279416877),(1783,12027736547755672788998),(1784,8707894651362471190696),(1785,107598198429891477224464425),(1786,1400681610680434729),(1787,140204444295352),(1788,633892403171520873210995081276),(1789,206716307038249),(1790,107598235323386772274618404),(1791,1139543212782469326),(1793,136351858475049),(1794,1031442526463664276),(1796,77380661380312225092722871),(1797,1148554810687889592),(1798,227066197811287),(1799,9297978738109106020437),(1800,140204444410040),(1801,140204444663992),(1802,17114800312),(1803,132503634845865),(1804,4990064567660894311008860789604486),(1805,15053052120388346691657),(1806,8523251547150365376551),(1807,1035942826683719814),(1808,206716307120169),(1809,9298240002969432629444),(1810,1148554810352263394),(1811,9076653871010986516646),(1812,8892285521561394913412),(1813,136903694672041),(1814,140754200477897),(1815,1040457422299799716),(1816,7261360160767892008836136314413060),(1817,1130524467044843668),(1818,1040457421293019176),(1820,954875284611965093),(1821,5192923292768438699446070352977961),(1822,139102651064468),(1823,1153054010523713741),(1824,972894631594336349),(1825,13208413752811003355174),(1826,9224493560170953719986),(1827,4464566959640202780692),(1828,112713163833498),(1829,139104932913353),(1830,136901614182454),(1831,114860497212371975625351241),(1833,14315123785353289572356),(1834,108202919607636519910301769),(1835,609133602644441523650286469254),(1838,139103053758670),(1839,16980353230),(1840,136905372541023),(1841,9445818455310043095241),(1842,12618036865013211799574),(1843,1153060609002799278),(1844,51177306227248451100089599115793678342),(1845,1396163716931960851),(1846,15385147574503101579341),(1847,13503584176538181550119),(1848,234198726703366148),(1850,108203546837467422882717769),(1851,7708197100478707265419444872511524),(1852,140752254075085),(1853,56494725401866776300593047678365106182),(1854,1026930677478531177),(1855,1148536116573946006),(1856,140753663410381),(1857,13577312602188096593959),(1858,139102651064516),(1859,10920940892388331790341),(1860,1153041915627364565),(1861,999917878961823879),(1862,999917878961578119),(1863,59152937982236026147248892085931458596),(1864,37783396483986938697121852),(1867,114852565035843692616187925),(1868,572025880273813591),(1869,38386900045993434027507756),(1870,209461126332464),(1871,8458398706495536010598005502025769),(1872,1139547611097391305),(1873,119311306784854),(1874,1139547611097129129),(1875,30829305680793252013326340),(1876,108202698242201285311119367),(1877,8781690611767021191318),(1879,38387564200851427920633894),(1880,9408695262138332397718),(1881,38085258954455229361668140),(1882,6247229764068414440926157362839558),(1883,1040455773166575782),(1884,418884249006489669),(1885,999917878961954963),(1886,945824577910272770929064509484),(1887,11363649242107862130708),(1888,7231929911395786563693),(1889,828759099802173573),(1891,8855337975369738035254),(1892,418884249006489676),(1893,113945944521174806136946767),(1894,12618144951404268740681),(1895,77077839584549018143350918),(1896,283750966988161028),(1897,1040457422433755271),(1898,234199826416320516),(1899,126033652911562739270451205),(1900,9187519006128850985095),(1901,77682892790150197620842646),(1902,1071983720276615337),(1903,963883583378350217),(1904,1387190602537803812),(1905,131956831363177),(1906,139643815895095),(1907,14093884498193834369086),(1908,38388006967746293205024816),(1909,7748194943148349920961368431214636),(1910,3800421137435417001991),(1911,109959283875945),(1912,28715419661567709145317420),(1913,76473745650163271981506760),(1914,9445881521099197178046),(1915,954875284611965077),(1916,15385134050510213890067),(1917,9408924972111030116527),(1918,1531345375045763140),(1919,1121518367436062918),(1920,13577312604388730724423),(1921,13134550210374361653293),(1922,38388006922700398239588400),(1923,31131795439656287464644612),(1924,1148554809681158351),(1925,161082346160172),(1926,1711436585126027349),(1927,1112492474403037348),(1928,131954818097257),(1929,126455112474729),(1930,1711437685778645052),(1931,125355600846953),(1932,4686036006804967055413),(1933,886468435344661454830715985993),(1934,14020088513048997437500),(1935,34156176249234388490338350),(1936,2576175538829464554207687490256937),(1937,11363649245956354228265),(1938,76775866424604137023455430),(1939,1035941177416278159),(1940,12544240880419607224340),(1941,9371981927318366920809),(1942,1387177408666705956),(1943,1531292598890307652),(1944,12544348975607361216585),(1945,12618144960200965808201),(1947,107598235323386772274356229),(1948,126034354081518715711144013),(1949,1783495277803135052),(1950,210015244632123),(1951,126457259958377),(1952,122060556402889),(1953,1121531561575522488),(1954,13577312604388730732585),(1955,1441214007326769193),(1956,1711436585126060123),(1957,1711436585125765173),(1958,990910129817403588),(1959,74356280539203979342659716),(1960,27203708975711765798461486),(1961,1787940598146211846),(1962,14093884498193834369118),(1963,1441214007326769197),(1964,1441220607819104301),(1966,1787968085936906244),(1967,30829748429675369062522886),(1968,59485184133954048623229245442920431620),(1969,113945870734198511432958029),(1970,4686036011203685048382),(1971,990910679573217301),(1972,222109872152620),(1973,15385147574503235821645),(1974,423386199433338933),(1975,544992733677715504),(1976,13208422760010325221414),(1978,13577744987886713684072),(1979,1860056472005304393),(1980,1783460090746355756),(1981,792375319181330021054232731685),(1982,13208337187768711503919),(1983,4464580474287509905430),(1984,111225344837124888237309997),(1985,75264155684695099590377606),(1986,140204444393656),(1987,37782363340203724858834988),(1988,1387137825308483604),(1989,13577312602189103489072),(1990,945897415875471082712038236208),(1991,558497487125069900),(1992,206721608785961),(1993,563016480049553468),(1994,563016479982395452),(1995,112712559526028),(1996,1711436586065633325),(1997,12544240884268099321933),(2000,1720444884228038750),(2001,9408879935013768323241),(2002,1711436585125773371),(2003,1157518019946799189),(2004,4575301488171192819785),(2006,13429788191944442880044),(2007,572025880273715260),(2008,1387164214124453908),(2009,14093884491595489198127),(2010,9445881521099398504638),(2011,1783494178157273166),(2012,15975452381613688004649),(2013,26575626284),(2014,235235811505279897966051762182),(2015,99135754523020228232028167),(2016,140754200232038),(2017,1148550411634647206),(2018,954878033323925636),(2020,11806479219254102499369),(2021,13208364209916567142451),(2022,1950091627691679780),(2023,14020088508101865996339),(2024,1085494517682479270),(2025,572004987136565301),(2026,1031448572972146821),(2027,1076479072627450006),(2028,9408879933363091505321),(2029,121510330745036),(2030,131952670613609),(2031,14832804046),(2032,1153054010255253709),(2034,1040457421293019302),(2035,103364227653772),(2036,1108005919353659542),(2037,140754200355017),(2038,9187564038278109397199),(2039,1085498917339742412),(2040,2576175538829833489089161882615852),(2041,4686036006804967432262),(2042,238050106335270),(2044,13134644792563942072388),(2045,9076816015442857910427),(2046,9445818459157327061168),(2047,140754199961652),(2048,12544200348022625345556),(2050,1121518367436087494),(2051,6653437518339196800118881595760708),(2052,1031445275242733715),(2053,114859316620751256066301993),(2054,13909408043656387338281),(2055,1040455772226904199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753219 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124a0b9c3410799 0x6ec70741a18626 0x27c44ce44938a56 0x1e6a001c003012e) (w 0xc39a821d051e 0x1d743af87fb0f2e 0x29f43ca875b0e82 0x1dc429780bb0bca)) (q (w 0x245c5ec8481104e 0x198c7b5881b11de 0x101c1ac864d103a 0xe542e581728007) (w 0xff41ac8039099a 0x198c7b5852f0176 0x23bc48b8bd9103a 0x5ce203864d1036))) (q (q (w 0x3e5478681b10f59 0x245c5ec800302e6 0x207440d88f511de 0x8b40d084930c9a) (w 0x2ec2f284070036 0x13c283852f0a16 0x3c346378c228007 0x101c1c484a51f2a)) (q (w 0x193440e88f51282 0x32a47fa87ba8037 0xf344498139099a 0xe541a08d111fa2) (w 0x141c05d83fd1fde 0x26e20b9c003009e 0x876303854903b6 0x5ca1c4c4c10891)))) (q (q (q (w 0xe220b9c0bb0342 0x190c68783950626 0x2ec1fe81730056 0x30d2027c04f0a0e) (w 0x217c0b9c6cf0cee 0xe00180bb009e 0x35c52a85331a19 0x19344138759012a)) (q (w 0x2072027c00310ae 0x13c42643899482 0x250477e84fa809f 0x14b417d864d103a) (w 0x26342cc8ce1036a 0x18fc33b84df0d7a 0x19321e6c3fd0d9e 0xf3442f84499962))) (q (q (w 0x2ec027885d080e 0x30a462d43cd8376 0x14ae4c68b3e8927 0x14aa299c6cf10bd) (w 0xc42b452b8c7e 0x6d46e183948afb 0x166450d8ce10b9e 0x1bf629585f987fa)) (q (w 0x5f40c28e271c2d 0x18fc4158dc31ffa 0x17e44c688490dfa 0x13c1e680bb10be) (w 0x14cc04a857d0ac6 0x1364249404f8176 0x25440d88ef122e 0x3264027864d080e))))) (q (q (q (q (w 0x308a001c00310ae 0x1294786801b0a2e 0x207447a8941012a 0xc50c404f8c9a) (w 0x1b3c2004185812a 0x136401c43cd8b92 0x31c4027852f0073 0x179440e800310aa)) (q (w 0x6141e6885f17b2 0x6ec42e88ef0176 0x101c326881b122e 0xc04a8f1706b2) (w 0x13e4d98a1e8007 0x189451181db0a91 0xfe41ca40bb8c76 0x286c1e6c3f1030b))) (q (q (w 0x100636785c902e6 0x5a4490826d0d79 0x19dc26f818d0326 0xc8400483950046) (w 0x49c30683f107f2 0x2e5c10385990916 0x1b3c0ce84011956 0xfe41058c9a82d3)) (q (w 0x9b66558b97072a 0x172422e8b7d1cf9 0x263427284df04da 0x5a436784430a56) (w 0x9b621080950006 0xc04a8cb71909 0x2be465b8b568803 0x110c26684e50802)))) (q (q (q (w 0x9b613680950006 0x1afc73e8efb1445 0x1b3c2e484371a26 0x32ac2018d5e8803) (w 0x5a413686cf0802 0x5a621080950006 0xe54200c4b116d9 0x5a613681690b9e)) (q (w 0x5a436783f909f5 0x5a60b484c104da 0x2bb400680090091 0xe441c785071bba) (w 0x22842b988ce84db 0x124e3d2852c88bb 0x124c64e80b11941 0x3b1c10884c108ba))) (q (q (w 0xb0c677887b04da 0x5a4323873716aa 0x110c04a81bb0006 0x8440b889348927) (w 0x3f640d282bd10f6 0x3cc07d82a5052e 0x267441380b10de6 0x191c39b84070c9a)) (q (w 0x2d54283850b1682 0xc0b48ec70586 0xbec01383af012a 0xb0c13684210926) (w 0x5a4323873716aa 0x9b622180950006 0x2bb414bc0091b19 0x35c68644938a0e)))))) (q (q (q (q (q (w 0x9b42498ec7064e 0x6ec39b8b550586 0x5a432384430842 0x19ba28bc0950006) (w 0x84443d812b139e 0x2d543238737041e 0x14cc06b825c8a67 0x153409c815b02aa)) (q (w 0x1d642498ec70a2e 0x18ec136864d104e 0x1cdc5aa82c30a0e 0x6ec210844302d2) (w 0x5a600180950c8e 0x110c5768a7d1d8d 0x2d5428386470e6e 0x2540dd845d0586))) (q (q (w 0x124e3e1879684db 0x141c677812b17a9 0x14ce26c8bf68a2f 0x23bc48b826d02b6) (w 0x117463c864d1036 0x191c0dd87370586 0x762136c095080e 0x3b7432183270b5e)) (q (w 0x377c4ce41d99bba 0x764441838d090e 0x2fdc7b58bd9099e 0x85430b8613080e) (w 0x206c48b88ef103a 0xbc0dd885d0c9a 0x16bc14441d982b6 0x377476e8643064e)))) (q (q (q (w 0xa26285852f0376 0x3b345fb84cf0eb9 0x1e5c47789170f26 0x193440e881b1ed6) (w 0xa2444188910cc6 0x101c0dd885f03b2 0x7660ad850b0a5e 0xa2600181691fa6)) (q (w 0x11760dd8c9d11ad 0x1c38a80d704a9 0x1d6422e80b50166 0x844144864d104e) (w 0x14bc001816903b2 0x14ca0ecc16b005e 0x193440d88ef122e 0x764440887f0513))) (q (q (w 0x6ec210815b0a2e 0x240018169080e 0x22842bc886e83b3 0xc0ec8a7d08bb) (w 0x21d2299c0950376 0x21822bec8830056 0x15f42bc88630056 0x6ec64e845c8afb)) (q (w 0xe322fcc0950afa 0x377c40185c3099e 0x2f64299857d0bf2 0x206c7b588ef122e) (w 0x101c331864d103a 0x14bc0b4826d0bca 0xc0ec845d005e 0x76438c80950376))))) (q (q (q (q (w 0x7660b48003012a 0x2d7c5a9815b0511 0x101c0dd81d91cfa 0x7660b48003012a) (w 0x1fe45068de90b1d 0x2d40598ddf1222 0x11245af42898cc6 0xc0b48b530376)) (q (w 0x26c2434533812a 0xd742528d0d0926 0x2504203899d0856 0x26e04a856d1ed6) (w 0x206c4778407195d 0x3dac01c435d8c9a 0x228c00d866317b2 0x23bc48b835d0037))) (q (q (w 0x101c326881d1036 0xc0b4826d0bca 0xe6299850b0a5e 0x2f64331809b1039) (w 0x193440d891711de 0x5a442f409b880e 0x15f4576884c86bb 0x110c53e809b0512)) (q (w 0x141c285852f0bca 0x23bc5ec809511ea 0x3dac203881b122e 0xd74326881d0cc6) (w 0x9b4299803903b2 0x245c00d800302d2 0x193440e881b11de 0x5a413685e5080e)))) (q (q (q (w 0x14cc285852f0006 0x110c5768e0e8037 0x117446b81d90a0e 0x25400181690a66) (w 0x31d200dc1bb0036 0xc79581bb0892 0x6e00d809502d2 0x29c46183130729)) (q (w 0xa0c7a14039856a 0x120c345409b8c6e 0x6ec45341698cca 0xa2636b8b4a83b3) (w 0x1a215ac59f0771 0x29b21aec00b001a 0xc64294445d8cc6 0xa3c146825a8a67))) (q (q (w 0x19042838944851f 0x279c1a688448afb 0xed420a800f072a 0x141c220843d189e) (w 0x170e1548f86887b 0x35022fcc2d319e9 0x35d2337c63d09c6 0x3f1410e46fd817a)) (q (w 0x19042a381310256 0x87665f8cbd0a0e 0x1172383c283159d 0x100c621445d9e42) (w 0x6ec06788a88e33 0x117c1fa83528e6b 0x18741c784f51ad2 0xf0c5e243f58c4e))))))) (q (q (q (q (q (q (w 0xf041df8c5a8e6f 0x8941d381a2877f 0xaec69343a78c5a 0x73c0eb85408e7f) (w 0x101c49b8e648a83 0x1e4e2b48fa68eb7 0x17cc08681ed0315 0x34fa3cdcf1f1d1e)) (q (w 0x34723d2c5490b5e 0x153a3d6cd490c56 0xd44792454f8b62 0x1fb62af8b1c8f87) (w 0x2d3a40fc4bd1a0d 0x30fa415c21f04fa 0x12b466c48459ada 0x1dc47bd4861882a))) (q (q (w 0x6444c048638eb2 0xe3c14b419182b2 0xa5e2838f251892 0x21aa437c1fb02e9) (w 0x9fc32e486b98e6 0x9c0938a7484ff 0x141c6508cbf0a4e 0x1024205848690eb)) (q (w 0x26ea43dc4310856 0x111c693487f843e 0x10ec4e086270c5e 0x31426482c108ee) (w 0x13261a18382888f 0x2f02440cf3716e9 0x2202441c4a5094e 0x22062b8861518d2)))) (q (q (q (w 0x70e0e183b70b59 0x23ac2c68f031e29 0xd4c55043b791ea 0x22f63678e629143) (w 0xaa41668e9d1f49 0x235e23884f6919f 0x238e2da813f0a79 0x3da490c05103bd)) (q (w 0x298412d49359a66 0x338249bc8f311de 0x8241014945830e 0xed44a28d9e8407) (w 0x3e1c3434945875e 0x18642558b989303 0x3772255c7230c2e 0x1a7c128865308b2))) (q (q (w 0xe342c78f0c8ca7 0x3cf44b047238ff2 0x49c102818a933b 0x28024d9c15916b2) (w 0x1b0a4ddc1a31446 0xe322a2c4690a8a 0x2b6c73249f19296 0x1c40454a419922)) (q (w 0x1c8e398872294c3 0x2e3256dc2cf0dbd 0x345200bc017003a 0xe4c6ab4ae796b6) (w 0x2116238884495db 0x23e258ec3d91e4d 0x2b4432548f989ca 0x28be1cf8a2e95a3))))) (q (q (q (q (w 0x1eae50987ab0729 0x3a225a5c5071969 0x19dc35e4b4f88d6 0xb7439c4b538c76) (w 0x2b9a16ec66b042e 0x19ae320834508e2 0x3de239cc6d51349 0x1c1405c8b21059e)) (q (w 0x6409087110e1a 0x76606781d88e0b 0x10ec21f847b0645 0x25843a38c14887f) (w 0x1c4646f86a30792 0x26964b081f31829 0x218e379886313dd 0x5646e489b30a69))) (q (q (w 0x2b9e68e800e9367 0x2bb210cc2191205 0x2f4007490389ce 0x4347704b578186) (w 0xaac33389bc96b3 0x1a143e2844096b7 0xd0c1bd47c58946 0x2d7e10a8ef88687)) (q (w 0x3c525bec4e30a55 0xed42d647df8fbe 0x2e5e1a28c4a971b 0xe428800310a5) (w 0x123e27e848f09fd 0x36c5518fe9187d 0x34125e2c64508e2 0x6c4544bd589ba)))) (q (q (q (w 0x3d2c4b04bd99162 0x3c540d7823c97ef 0xb9c4b04c238566 0x1cd445842e785be) (w 0x7660ec88ae8e6b 0x35f4293831b0b55 0x8fc07d4c298a0e 0xed41d88d7d0486)) (q (w 0x32fa11fcd790b56 0xc547ea8243087a 0x2b3c28386351c5e 0x30d60168e28887b) (w 0x141c67786010a2d 0x17fc1d381908a2f 0x141c60e828117a6 0x17fe4e983948323))) (q (q (w 0x27b418f83b5197d 0x3c014c5070052 0xc7e28386351062 0x3752091c123045d) (w 0x195435e422f8b56 0x18bc22a845304ea 0x160c4dd8a23131a 0x26ea13ac5070c6a)) (q (w 0x194c67143b58b06 0x5647158ddd0246 0x174a229c5070502 0x11560158ea51502) (w 0x2ff4113841b1c89 0x38aa2e9c507061a 0x243e141918322 0x279c0df8133071e)))))) (q (q (q (q (q (w 0x141c31a8cbf1afa 0xeb401281de8c03 0x4cc010850713ce 0xac65f8d7d037e) (w 0x1b4c2398b788ca7 0x32fc2d083950cab 0x11822d0c6530696 0x34dc56786af04d6)) (q (w 0x18d42a3854d04ea 0xf7c04442758a0e 0x2c9c13a8f2518ce 0x16842a6854702be) (w 0x940df81330042 0x141c31a8cbf1afa 0x67411740258056 0xe5435680a31556))) (q (q (w 0x9ac549834b08b6 0x18d469b8acf04ca 0x2b3c4ef802b0a0e 0x18d4607831d08e6) (w 0xe52051c0250a0e 0x1b4c33e4265863a 0xec43188dd5033e 0x99400783210836)) (q (w 0x2b3c1318fe91b46 0x94015830d1a6e 0x31fc2a48d150146 0x141c31a85470696) (w 0x1aa4555426588e6 0x37542e9819d16fe 0x34dc01585070a4e 0x3c940ce8aaa84eb)))) (q (q (q (w 0xec43698ce5045e 0x11cc69b8fd704ea 0x18d401280a304ca 0x96426802b0a0e) (w 0x178463383df0115 0x8bc0ce81b90147 0xac28386d31af2 0x28a132c3b11a6e)) (q (w 0x37c46ea81bd033a 0x28e015850704ca 0x28a0dec61314c5 0x1802051cd370d9a) (w 0xeb420f8385076a 0x141c4f380290722 0x6fc09980210016 0xa66be802b197e))) (q (q (w 0x26fc722849909ed 0xdbc0078395083a 0x18d418983190682 0x2c6c642658a0e) (w 0x19f4318831f083e 0xe3c1c9822f033e 0x58c131826506a2 0x28c2a4854718fe)) (q (w 0x34dc56786d30052 0xa601585070c6a 0x8c29381b90111 0x9c1178089805a) (w 0xe3c1e783d90642 0x11e423e8a770c02 0x15240b185470056 0x28e01485070c6a))))) (q (q (q (q (w 0x3632132c3d714ed 0xf4c1ef822f0112 0x141c31a8f25071e 0x11e40158601004e) (w 0xec4117408988fa 0x224555819d1baa 0xac283847d0c02 0x122044c0290146)) (q (w 0x340048d8d0722 0x141c63f8f0904ca 0x2d4a051c47d08f2 0xea427d422f89be) (w 0x288c2d28525075e 0x21a132c6cd0d7a 0x18c403f841f06ba 0x3ac13284ed0d66))) (q (q (w 0x98c133822f072a 0x1b34051854d1986 0x160c23c847d1c2a 0x18d40448f0918fe) (w 0x213401280290a0e 0xa406a88528053 0x96426802b004a 0x33141bb843508a9)) (q (w 0x141c3688595148a 0x245c50140298056 0x1864531882f11de 0x22615782370c26) (w 0x214c0448e0d0e85 0x28e49c8a628113 0x43423980891095 0x18d465f8d7d0afe)))) (q (q (q (w 0x21742838e250056 0x30d434b40898052 0xac53a40eb8a4e 0x165c77b80270052) (w 0xac36b80eb0b32 0x3912014c50708fa 0x3c2117c67b0922 0x8bc20f8a010532)) (q (w 0x8940058ffb0052 0x165c0d18ef70642 0x1b5c01380eb0b32 0xac31a847d08e6) (w 0x11e40448507183a 0x9642680251ae2 0x114c4d9900f1a3d 0x941408edd0322))) (q (q (w 0x2d1a012c507109a 0x116409140298502 0x9cc044c62d102a 0xa0431a8edb0d62) (w 0x3ae5e98e2b02b2 0x18d4139808904e1 0x22671581590502 0x18ac6f383db1dfd)) (q (w 0x2240f48aab102a 0x214a075c02901d6 0x24a442a88590f26 0x3ac23c864710a2) (w 0x3ae0128bd31c56 0xfc0408fe7001d 0x2a5454881371ab6 0x36cc01480890f7a)))))))) (q (q (q (q (q (q (q (w 0x2746dd82810c5a 0xa404487bd01c2 0x206715804d08b2 0x22cc45c8a9d1149) (w 0x1e4c4684123915e 0x48c428840713ba 0x225c3df88a28247 0x48c42a4191912a)) (q (w 0x3bc42e843f0322 0xa94140808b12d2 0x27454881370492 0x3b0c0c5800f021a) (w 0x2f4c0ac82810102 0xe3c065862b0112 0x11641a883d9079e 0x385402680291c56))) (q (q (w 0x26242a48eab11f6 0x18d4140815901d6 0x15a45614029804a 0xa442640818b02) (w 0x236c05887c48053 0x22608a88eb16e6 0x3ae68386fd001d 0x10ec3e784151bc1)) (q (w 0x3be23d80c5097a 0xa12091c3fb1591 0x1f6c4254191845a 0x77e27881de83d3) (w 0x89601487db1091 0x8be4278a9d10bd 0x1972131c2b10e61 0x215431a8225138e)))) (q (q (q (w 0x28fc1154225804a 0x171c0ba81c7021a 0xf043a087fb1cde 0x1c7c40384970bee) (w 0x28ea132c84903f6 0x1ba461980b1021a 0x8ba138c30111d6 0x233c4b082b10222)) (q (w 0x994645869f05e2 0x129c2528271100e 0x21242b581fb0102 0x21240f484070b02) (w 0x11cc428885510a6 0x89423c847d1252 0xa4012852f0c8e 0x6f411c4029909a))) (q (q (w 0x13fc1fd8394837b 0x19540f4c4c316de 0x89636985d908e6 0x3bca117c02910ba) (w 0x8bc0b088531c96 0x94014885d1c96 0x4544bd89ae8053 0x8bc2518a66845f)) (q (w 0xa60148858845f 0x2b9a132c2eb15a5 0x23d473b4271981e 0x3c213ac58111d6) (w 0xc041b342f1892a 0xc7642a884f0ae2 0x3bd218fc2811091 0x217c71285c90c4a))))) (q (q (q (q (w 0xa436b8cb904d2 0x24cc23980e286a3 0x38e01483511126 0x38c06587bf10a5) (w 0x1b5c6e98d4710a2 0x176442e86350052 0x1b5c31a8dd31a8e 0x2a3c01440e38052)) (q (w 0x20e44d68b2886a3 0xd7615783fd0de6 0x1eb40f581c30115 0x100c305860d08e6) (w 0xbe459e81ed10a6 0xabc3e4876b107e 0x2144180884b0cfe 0x212401288550ae2))) (q (q (w 0x374c07182d90502 0xa436b829f0c6a 0x351c2ec40e386a2 0xa7c071885c853f) (w 0xa436b86351ba6 0x1aec2768e0881c7 0x38942e486250d72 0xa7e36b86351266)) (q (w 0x916247824509fd 0x24a442783fd161e 0x191c14f885f01c6 0x1b5c31a8dd3004a) (w 0x28fc07d40258052 0x96012884c8053 0x1f741b680531101 0x38e18085710f1a)))) (q (q (q (w 0xa7e52c83290061 0x152a194cfdf19f9 0x251a1a8c5cb0696 0x17f46334367981e) (w 0x3e0c0f380410706 0x141c01282511526 0xeb60fd895686ef 0x28521d7cc0712c1)) (q (w 0x1b4c69b43b58422 0x88c05f824c87b3 0x23ac47a8a3c87bf 0x27a428b441d8b02) (w 0x534382441f8a0e 0x1d640fc82f503e6 0x152c5c5838285eb 0x11e456744358702))) (q (q (w 0x7240a6443f90a2 0x4e448b87a488a7 0x198c59489c5105e 0xbe417a823688ab) (w 0xbd610887710de6 0x23843af85871e75 0x211c30d8baf0d12 0x14bc20282f51072)) (q (w 0xb4c43b86630422 0x12f421d42f5855e 0xb4c43b80b105ea 0x3f6a17ac84b055e) (w 0x2a7c61b847b9a76 0x2c417a88530826 0x217c15782d310ee 0x1b4c366885910ba)))))) (q (q (q (q (q (w 0x212c23c8d711ba6 0x9431a828310a2 0x6437242f582d6 0x8e4554850501b2) (w 0x27ec12e8e6b046e 0x36610887590de6 0x2fda17ac2f5087d 0x2a3c42c443f9452)) (q (w 0x30640a644918506 0x35ac30d876b107e 0x198c15784070422 0x28c4f7414d85a6) (w 0x198c0a6850f0a1a 0x2bec21b40a3855e 0x135441f88e0829b 0x11543bf8fb71ad6))) (q (q (w 0x15ec28387ef0f22 0x217c33180a310aa 0x216436082af029a 0x5ac31a852f0c8e) (w 0x94248884b0422 0x53642982f5080e 0x1b042b489291f81 0xbd429786470d9a)) (q (w 0x217c05186c0886f 0xbd40b5852f086e 0x534429884b004a 0x217c7e980248147) (w 0x10de42982f51096 0x212c157893d0049 0x2c413088748923 0x21547848e2d0922)))) (q (q (q (w 0x28c42984370d9a 0x19fc17a84210c6a 0x2152051c14d0bca 0x107c49488530dda) (w 0x28c38382831326 0xbd421086350c8e 0x28e0a685e50cfe 0x108405185d910b9)) (q (w 0x11cc38340a385ea 0x14044e5414d8146 0x23d46b58ca1175e 0x4e40bf8a0f0ea2) (w 0x216443b80b10cc6 0x5fe42582af05a6 0x351c1ec857d10e9 0x24bc507441f88e6))) (q (q (w 0x20e40f987591a9e 0x107c42a8acd19be 0x2cc05a842302fe 0x2b3c42c88770162) (w 0x10840b5852f1a8e 0x11cc1ec84a305ea 0x198c42582af0146 0xf6442e802505a6)) (q (w 0x5fe0a680a308e6 0x28c0bf87d110bd 0x107e3e880a282ff 0xbe469f85eb1531) (w 0x1dc448b8859084a 0x20d46b8879910aa 0x14042838839105e 0x198c16984551652))))) (q (q (q (q (w 0x18d4239841f10be 0xbd437182110146 0x940a6884b055e 0x32f442a414d82fe) (w 0xbd62bf858102ff 0x30f21ecc47307b1 0x353c50780cb0272 0x10960058b82883f)) (q (w 0x53442e83d90145 0x1ba421185208147 0x5362b48581083a 0x216442a87db14fd) (w 0x28c42484791ae2 0x13fc1d4839487b3 0x10ec220841507a2 0xf6625e847907b2))) (q (q (w 0x337c15284bd15b9 0x941ec86cd10be 0x21543ed884b03f6 0x212423c8d7110b2) (w 0x1f6c42580ef0146 0x11e46b8885910aa 0x30a2077c0a31092 0x15240ce813913b6)) (q (w 0x1c8435185af1372 0x18d43b4876d122e 0xf66012850704a2 0xd346a283f31a85) (w 0x11041b88d651b46 0x12f406286fd01ea 0x15dc1ec82f9054a 0x10f41698663109e)))) (q (q (q (w 0x2b3c672828510be 0x36f442e80ef0a0e 0x11e46b8885903f6 0x212401282510c6a) (w 0x3e5c6c640ef8146 0x149c01381310486 0x2882121c507197e 0xa5c121823f033a)) (q (w 0x141c01282510c6a 0x26e45558376852f 0x141c01282510c6a 0x126c27b434d9a6e) (w 0xc4c1b780f5072a 0x312465f834104c2 0x67476c823f139e 0x94431a8297069a))) (q (q (w 0x179428380a3004a 0x29f44294297959e 0x9434f829708e6 0x212c15280ef10a2) (w 0x8fa14bc85d055e 0x246c682430b4a 0x1f4470a8feb1c32 0xa5c42f84570d9a)) (q (w 0x18d415282af1096 0x141c077802504a2 0x8fe42e80a30bca 0xc841d4892102f5) (w 0x434098812f004e 0x17942bf82f5197e 0x2124427857703f6 0x4c63b687210146))))))) (q (q (q (q (q (q (w 0x125c33185af08ad 0x23d440581310d12 0x15dc2f2876b0ede 0x4c60518849109e) (w 0x4c4121c2d105f1 0x21240fd80ef004a 0x214a098c85d0146 0x3854239885f102e)) (q (w 0x212c1428211159e 0x28c01282510262 0x1da2098c0ef10a2 0xdd41698f471132) (w 0x4c44bb847d10a6 0x941288647047e 0x214a098c0a31092 0x21646a38e251dca))) (q (q (w 0x214401285070262 0x70c49a413181de 0x2a0c26086031436 0x18941ca86bb07f2) (w 0x38942e48c5d02e6 0x214a11fc6d70c6a 0x8fa142c473123a 0xe5435d83f9154e)) (q (w 0x172462e81730c4a 0x35c4142885f1c4a 0x214401286350dae 0x90a11fc13101de) (w 0x213c1808bfb0ed6 0x337c42f86cd1fd6 0x15ac2c081fb004a 0x90e051884910b2)))) (q (q (q (w 0xa1616982cf1d65 0x13fc14bc47310a5 0x20479484a3020e 0x1540298ed516ea) (w 0x3acc09d817904be 0x94297885f0d9a 0x28c424856b0b02 0x2061f383c107c6)) (q (w 0x322c47084d312c1 0x1d443ed83e70102 0xf04142883f0e3e 0xeb42c0856b1e8a) (w 0x90c15882a9100e 0x3bc428813110aa 0x7ec42e852f004a 0x28c424823f10b2))) (q (q (w 0x35b40b684f68103 0x339442f88e1099a 0x204494884f161e 0x201c41f8f4507c6) (w 0x15ac2c080250c8e 0x8fc051884910b2 0x2174077813110aa 0x25742dc845c8103)) (q (w 0x41e2b581fb05a6 0x1e2c12c816f0639 0x3d1440788090eb2 0x21542b583e5078a) (w 0x246c14b416d909e 0x3d141b083e309fe 0x1b7440587b902f2 0x4ec12c87550eae))))) (q (q (q (q (w 0x7ec297816d1d66 0x30cc12182a90562 0x146c30b841d0946 0x1b347f5884f0602) (w 0x9447a810710be 0x160405188490ad6 0x4c442a823f10b2 0x23ac077885110ba)) (q (w 0x5b601282d10102 0x96401b8ed50dd1 0x203c3ac82d104b6 0x45c30b816d075a) (w 0x213c1808c330a36 0x41c42f86cd1fd6 0x15ac04088eb11ea 0x8fc42c87db0b02))) (q (q (w 0x9442e813110aa 0x3bc42880a31092 0x96c10c825e804b 0x28e1f983948103) (w 0x9601280ef0449 0x2fea077c5d51a2d 0x163a083c5810602 0x1fdc0ca81ef1262)) (q (w 0xe941e4875d13b2 0x1a2447086a30906 0x218c41c88471652 0x4c615782110cc6) (w 0x9d20b6c4150969 0x23d42c08bfb0a32 0x4c616981308433 0x298a112cae11635)))) (q (q (q (w 0x3784625423f93e6 0xfc02584348487 0xa1613084f884eb 0x39e45658b6f0729) (w 0x30cc1528ae8852f 0xc0447581070dd2 0x3d7c4e442f58ad2 0x8a611485fe863b)) (q (w 0x1bcc3ee8839047d 0x8fe15782370e92 0x24221a6c3fb09f5 0xd8673c84f907a2) (w 0xdbe15983970d11 0x38b21bbc92918c9 0x213c1cbc6cd0c66 0x19642778e2a87a3))) (q (q (w 0x212a140c2810c72 0xa0442643d98506 0x24a4715884c8503 0xcc477444358c8e) (w 0xb4c2c08eaf19d2 0xcc67aa883f11d6 0x215c14184cd10be 0x944258a2d10aa)) (q (w 0x3a5c11c443787a2 0x10f64bd88f517f6 0x215a22ac3d110bd 0x10dc22a84579e32) (w 0xa0442c885d004a 0x2e844194281909e 0x214425d843799b2 0x188431b88530376)))))) (q (q (q (q (q (w 0x213c23e86570c3a 0x2bf2140c2810da6 0xf541ed8b2b030e 0x123c4a28394830f) (w 0x150c0c383fd09fe 0x61e14086d708fa 0x7840ce85ad19c1 0xff46268a1f0bc6)) (q (w 0x61e0c3884e8503 0x111426787b10f35 0x2c5c09c85030662 0x36d42a98bb1133e) (w 0x210c405883f11d6 0xcc633185b11a7e 0x214c78c884b0506 0x3fcc1939005109a))) (q (q (w 0x215c42a847d1c56 0xf560c3884f004a 0x212c32e8f191c99 0x19fc1ea8a2d1632) (w 0x215c2f2884f08fa 0x317c1ca43d5804a 0x1b4c25d84af12b2 0x11f40c383d510ba)) (q (w 0x18dc2ec43d5909e 0x214a1edc6d30cae 0x28b404d88550662 0x215c78c884b0506) (w 0xf6c42e8435004a 0x26e427847d07aa 0x61c04d8cd310b1 0x26e1e8885f109e)))) (q (q (q (w 0x10f20c3c4bd0df9 0xa0e2c088f51f9e 0x1322198c6d30cad 0x25821e8c3951bc2) (w 0x50c5cf43d58812 0xb261648ada87b7 0x2bb221ac6371541 0x27c21d443d8c7a)) (q (w 0x10e2222c6730966 0x137c57644559b46 0x279222ec0250c66 0x123e35c86090cc2) (w 0x756263846d03a9 0xd9a248cb6b1095 0x10c70f4367972e 0x2c740378a65010a))) (q (q (w 0x209c4a4881a8933 0x336c425449b85a6 0x12d62708fec895f 0x1aea264c3f90e71) (w 0x1b8a278c5d11aee 0x293442544ff855e 0x88e111884a8a0b 0x17d2014c0c50051)) (q (w 0x1ca2062c5b9176e 0xaf442541d183a2 0x496092884a857b 0x212a123c2471095) (w 0x9e4425424b8496 0x926124884a84f3 0x212a126c24d1095 0x2374425424f849e))))) (q (q (q (q (w 0x306060884a8a1b 0x212a05fc0bf1095 0x4a442542418482 0x9f613e884a8253) (w 0x212a10fc21f1095 0xadc42542218442 0xae615c884a856f 0x212a095c12b1095)) (q (w 0x8b4145412f825e 0xa1e11682868517 0x4da099c22d0265 0xb044254137845a) (w 0x143e4c5884a8583 0x212a28bca331095 0x28fc425422b8456 0x148651d884a8a33))) (q (q (w 0x212a055c22d0155 0x292c425457b95ca 0x16864f5884a8afb 0x212a2d2cb091095) (w 0x2c3442545c79626 0x178657b884a8ba7 0x212a2f1cc111095 0x318442545eb9776)) (q (w 0x396072884a8beb 0x212a2fecb711095 0x28e442545ff9882 0xb1611682c48c03) (w 0x212a30dc22d1b35 0x27d44254635923e 0x1956622884a8ca7 0x212a339cdbb1095)))) (q (q (q (w 0x2ddc425467b9b16 0x31e063884a8cfb 0x212a34bca4f1095 0x2c5442546a99e1e) (w 0x1abe4d8884a8d5b 0x212a359c7011095 0x4f442546c1939e 0xb6e16d884a827b)) (q (w 0x212a1e5c3cb1095 0x16a442545918b22 0x3e607c884a8b53 0x212a36ec9691095) (w 0x289442546e39faa 0x35611680d48ddb 0x318a380c82d1095 0x2b744254705845a))) (q (q (w 0x1c861168a748e0f 0x212a0c4c1891095 0xdc44254729989e 0x1ce63ec884a86e3) (w 0x3282015c02b1095 0x874425422d845a 0x1d5643f884a843b 0x212a3abc82b1095)) (q (w 0x9fc4254447888e 0xf7e1ef884a84ff 0x212a3b6cb4b1095 0x2e7442542f585ea) (w 0xa6014884a8edf 0x1bd618489a70de9 0x1dfe45580251151 0x14ca3c5ccad11a9))))))))) (q (q (q (q (q (q (q (q (w 0x2fac5b045338a0e 0x23ac4a085670476 0x1a9430788e9103a 0x245c35385b90b6e) (w 0x20dc21f47919036 0x198c2c08ecb1e1a 0x206c48b881d11ea 0xb9a21fc8231016)) (q (w 0x10fa173c4db09a6 0x3e3221fc56718e2 0x208c405881b122e 0x2d4089896c8f27) (w 0x2d476b823c8f33 0x1e6e41386f3103a 0x165c30683a90a59 0xa345db8f508753))) (q (q (w 0x1f7c76585f31e92 0x208c405881d11ea 0x206c48b8c5b1b4e 0xa36331864b1ec6) (w 0x1894315826f0a95 0x13a45d685d51312 0x24ac62d426f8696 0x21644c38e908f4b)) (q (w 0x6ec45847ad90aa 0x88431847b18efe 0xc1c20e46318cf2 0x23d47868f8712c2) (w 0xf2c380441d8b02 0x1ef62388c2a8f73 0xade11082b70499 0x14640ed81e50119)))) (q (q (q (w 0x3784461843c8f87 0x10f627184fd19da 0x1156235841308a9 0x31c1b8862b1a49) (w 0x1ca41bd83850086 0x2746a0800e8087 0x18f42098b2f12ea 0x1f16235886d09c6)) (q (w 0x3442131c2a904c5 0xd14320845f0c56 0x106c7458ac08f9f 0x1f661a2864108be) (w 0x16042c48f0b116d 0x100626f84008fb7 0x6f64bd88f50379 0x2f123f7c3fd11ad))) (q (q (w 0x11c440f41d583aa 0x11c42098c21001e 0x13743f741d583aa 0x4741cf830a8fdf) (w 0x160411f8c971b12 0x3d2c0e7872f0ef6 0x23d4486825d0ee6 0x20743ac86f311d6)) (q (w 0x23142c0864b104e 0x84446487ef0d26 0x366432a84450196 0x11c41ac87ab1542) (w 0x334445d84130842 0x222c26e846f118e 0x3c7a08ec1d51186 0x29443a3851b09b6))))) (q (q (q (q (w 0x96c3098617042e 0x206c3ac88eb122e 0x23143258827103a 0x367417288bb0d26) (w 0x27c1a384610196 0x10e421d88cb05f6 0x231c08e861d0c7a 0x230c26e888b08de)) (q (w 0x334420984710902 0x3a341c1409f83aa 0x7c21d809d001e 0x119c1f684e1067e) (w 0xe5200fc41308e2 0x104c4a7801f013e 0x27e209894e803f 0x37c7f48c3f08c9))) (q (q (w 0xe5206fc4710f56 0xd1c238846715fe 0x213465d885e823b 0x32c297885b1432) (w 0x18dc31e809f023a 0x33440ea801f095e 0x2f42388d07001e 0x75420980bd01be)) (q (w 0x7e238896f013e 0x85c04fc6631dd5 0x7e25e801e81bf 0x1f8c12c86171731) (w 0x476413881b0eb2 0x18f433b84e70d71 0x5d40d58f14847f 0x1932185c10f0566)))) (q (q (q (w 0x3fa46d1433f8a62 0x104c2358e851a62 0x11162ee8ab687db 0x472233c6230495) (w 0x2e44336411d8286 0x206c08e87e3058e 0xf8c03f8a6488df 0x195617880fa8c47)) (q (w 0x119623284ef08d1 0x11a64bd894110f1 0x3f607e80ff04b5 0x34e0a080d304b9) (w 0x3fe4758bff163d 0x15408b817b0e3e 0x3fa277c3010ae2 0xb4c2a740ff8602))) (q (q (w 0x1a4e1d2858e8a9f 0x1eae3098d5d1ee1 0x1fee16987ef99ea 0x30b22fcc1430bf1) (w 0xb247294417882e 0x2b42403c9ef0593 0x1a4a0ebc1d303ae 0x65c7968f4b022a)) (q (w 0x207447a88270de6 0x185c47187d4832f 0x8f411c810f0226 0x17c6b18394821f) (w 0x105430d800f1662 0x10e43a286fd0c56 0xfbc1a1461b862a 0x12f430d4343872a)))))) (q (q (q (q (q (w 0xd0c371800e87df 0x2704692816d0c56 0xc541f7872914fe 0xd0c1fb886487df) (w 0xfde20a83948687 0x28221f7c47707dd 0x187c60f461b809a 0x23d463d852c8d27)) (q (w 0x18d405f800e8dc7 0x1b3c68c46359c0a 0x1d1601a86e68e53 0x9fa404c639097d) (w 0x6bc2f9427f8c72 0x203e15681f9046e 0xbe20a5c03b0295 0x6c60fc85f30362))) (q (q (w 0x3e4a0fcc6391c59 0x3d0240ac9611f0e 0x20ae271881788e2 0x3ea416c2d71f65) (w 0x1f62419c06b0182 0x230c27184711bc2 0x20d61f285f08fb3 0x11cc21a8a1306a5)) (q (w 0x3a0c7b844358c6e 0x245c3f185b1018a 0x316411880b1036 0x117c27a83f516d1) (w 0xccc7a943f58c4e 0x301c482840b06da 0xe842c784310852 0x23d44a085610866)))) (q (q (q (w 0x3244412878f103a 0x2f9c1e48f3c8743 0x136c1c64837982a 0x7247b8484b89a6) (w 0xe4c21a41c9976e 0xdc4864435804a 0x1cec43d487593f6 0x21e6518824c90ef)) (q (w 0x21ee23886370661 0x107243fc0b10499 0x289c3e08c8b1d96 0x207447a85810cc6) (w 0x1a72440c8231016 0x1b245b18c8d1b2a 0x2d437a488b8986 0x183c64f869a8deb))) (q (q (w 0x10245de469b8cc2 0x25045bd842d055e 0x108c56a8bbc9127 0x12145de48a38812) (w 0x228c2148bf91022 0x206c44982350466 0x6bc328881d1282 0xcf619e85a6835f)) (q (w 0xef61b683bd0b4d 0x144c34082331801 0x14243d48e5c8467 0x1acc2e48ab913c2) (w 0x18f45e58b630bc6 0x5dc664448589c6 0x14262bc874e82ef 0x144e218830110a9))))) (q (q (q (q (w 0x169e019803b0b4d 0x243438a82cf17e9 0x844002809304aa 0x95c2078e6484ab) (w 0x5842ec425790d6 0x1c0a0b0c35910a6 0x2a2c5d145e38422 0x245c64489fa8d67)) (q (w 0x2a8a38ac2e311e6 0x2efa1b9c37306f2 0xf2c139437992ce 0x261a3a7c21f0c7e) (w 0x3a64435cee30056 0x213a449c85f0bca 0x15b413e815914e6 0xac42a8e991e2e))) (q (q (w 0x286474c48a390b2 0x3af2452c85d07de 0x3ddc40d48b1906e 0x228c42b85610c9e) (w 0x2f043bb48b7909e 0x13541e347778f2a 0x245c47783bf0b76 0x216445288b6877f)) (q (w 0x21421e3c85d1146 0x224c1e388a38036 0x17621e3c85f10ba 0xf1e22183c7019e) (w 0x28642b083ef109d 0xde2452c8571127 0xde613e813d0d2e 0x87c452802b1e2e)))) (q (q (q (w 0xde610f83788d2f 0x183c15f802b10a9 0x2fa465386a510ae 0xafe2f2886b105a) (w 0x3741a781631879 0x3e601580f90d82 0x215c3f68b2511f9 0x3d1c15f84cd01f2)) (q (w 0x19fc0b581fb05b2 0x21ba07cc4c30582 0x4e432588270e4a 0x157c28b810d0eaa) (w 0x1f8c48b897e857f 0x388442445178b62 0xff4238836690d7 0x15b44a1884f0c56))) (q (q (w 0x214c29782510ade 0x213c180900686cf 0x1e0c3d083eb0cd6 0x162c3ca87410f1e) (w 0x136c26988250b5e 0x192c6d38c59099a 0x6c429836715c6 0xb1c1f5c52f10b2)) (q (w 0x1ccc04b842a8c57 0x1cac55784891022 0x163415782a91282 0x207440d85bd0b16) (w 0x192c6d38c5915ae 0x215c50c850315c6 0x198c12882c70c56 0x100c30340978a16))))))) (q (q (q (q (q (q (w 0x1f0417c857f03da 0xedc1c68f8704c6 0x16ec2de877111ea 0x369c413881d0b5e) (w 0x215c50c85030c96 0x129c2858859058e 0x220c80343b7894a 0x3edc42787830602)) (q (w 0x16bc1e4866b0f1e 0x192c6d384cd104a 0xedc297836715c6 0xb1c04b801b10a6) (w 0xcfc015409790b2 0x18c3ff43678a5e 0x11c475d8c57001e 0x12263e08980876f))) (q (q (w 0x98c39587f90741 0x30521d0c2a90d0a 0xe8456b8169094e 0xedc42785610912) (w 0x1a8c26685bb0b7a 0x23d448b88f70d4a 0x209c40e881b0ee2 0x198c00d88530c9a)) (q (w 0x216442a836710ae 0x25e163809706cf 0xf1c1d0c4af10a5 0x1a7c34583b7855e) (w 0x122604b88510cc6 0xeda315c52f1125 0x372c3ef43b78d3e 0x16ec2448483076e)))) (q (q (q (w 0x192c40e88f51b4e 0x2164163862b15c6 0x21221dbc09710a2 0x74c1bc85eb13b6) (w 0x305c4298a7f176e 0xac43928917078e 0x206c29882a50552 0x192c39383c9104e)) (q (w 0x1a7c3238ae31b4e 0x214a1bcc8570cc6 0x213a244c3c70d2e 0x122234bc8550ada) (w 0x21441db8379067e 0x1a7c1638859012e 0x3b8c29a8fdc812f 0x12bc428433f930e))) (q (q (w 0xac42988551102 0x16c42988857078e 0x179419f8da70c96 0x25e163869f012e) (w 0x17ac5a284bd0051 0x191c53f85190ce6 0x1cc43e384a8867f 0xde60f98665073e)) (q (w 0x34bc5318d890f82 0x209c40e877111ea 0xcfc15787ad0c96 0x26340d282eb10a2) (w 0x217c42a85810bca 0xa0a1cfc2c7012e 0x37436043b7855e 0x1522244c3cb027a))))) (q (q (q (q (w 0x146c17a850104ce 0x1e840bc83e906c6 0x2f44759874103a6 0x7ec7a285af1966) (w 0xedc2448849092e 0x23d440587c11e1a 0x2074411872511d6 0x26340d2863f104e)) (q (w 0x21542c0852f0bca 0x254429809710be 0x29921cfc651073e 0xc9c028836b07c6) (w 0x49c769818d03d6 0x250c0ac8edd1bba 0x34bc7e481ed1092 0x209c41287710f1e))) (q (q (w 0x94404a88530ca2 0x122601585070a5e 0x113c24bcc0f14dd 0x212476e8fa31622) (w 0x217c31f82c71f92 0x113e01585e5012e 0x113a254ca5d0d15 0x263424488511332)) (q (w 0xe7c163809710be 0x3e8c76f8b34889f 0x5646ee812713a2 0x209c3b88fc91092) (w 0x1224428844f0c96 0xb1c1cf802b0a0e 0xe7e04b885f131a 0x14402d862306d5)))) (q (q (q (w 0x2bb42798438889f 0x242c1ca83f705f6 0x23c1f183fb1726 0x12f403785e5089e) (w 0x20c21fbc857065e 0x1aac1b480bd1b8a 0x13ec01e8051001e 0x1394532808f174a)) (q (w 0x213c19783f707e6 0x49c03784bd113a 0x34bc7e481ed1092 0x2634175863f058e) (w 0x209c3b8809710be 0x215c32588250f1e 0x2f604a8851073e 0x17aa1fbc2bd05b5))) (q (q (w 0x21247a382a514fe 0xb1c05e812f07ee 0x25c42f898d0c8e 0x214432588270ee2) (w 0x199475c40bd812a 0x2ec419f8a631b12 0x2f442a85811ff2 0x217c175809510a2)) (q (w 0x207447a88eb012e 0x215c325881b0fc6 0xde46c440bd873e 0x108419f8d2f14c6) (w 0x16043e088270ee2 0x192c40e88f510aa 0x14ec0f9814a867f 0x1b141d685f30a7a)))))) (q (q (q (q (q (w 0xcfc4288f0d060e 0x140c2c08ff90f82 0x23d4475825110aa 0x202c40d87e3103a) (w 0x213a19fc64b1046 0xeec1f282611056 0x17cc2f881f312c2 0xb6c42443798d8a)) (q (w 0x1a3c6c48f45054a 0x3c341bc84a70732 0x49c29642db8f82 0x15fc17d8d871092) (w 0x14b21ccc1a50d8a 0x209c3b88d2f025e 0xe7c42b833f0c96 0x217c175898d034a))) (q (q (w 0x1042227c2c7012e 0x1bcc1548bcf084e 0x122640e88f5104e 0xa941cc838b1029) (w 0x1bc0e282bd0912 0x7cc2f78849024e 0x161c22781ed03f6 0x23d417d82db0afe)) (q (w 0x192c411880b103a 0x215c19f80bd10a6 0xbac4c681a5073e 0xb6e163809710be) (w 0x14ea1c5c6651e39 0x183c7b8873b0076 0x2f3c34586eb0e56 0x8da1ccc2af11ea)))) (q (q (q (w 0x1cec09083371f96 0x244219bc70d016a 0x213c1b283330656 0x1e6c5bd80b3102e) (w 0x17a427183990946 0x20741578d2f03e6 0x206c3f188270ee2 0x214432588250f1e)) (q (w 0x1b14204842e8733 0x3d1c6c382a90d0a 0x93413e80b11092 0x87c09786010a32) (w 0x209c3b881a50732 0x208c405881d1282 0x113e2c388510c96 0x4bc28c868510f1))) (q (q (w 0x17bc69782f9043e 0x25044138771089e 0x2f4429864b103a 0x6941cf8857067e) (w 0x25c42f82eb131a 0x113e42882db058e 0x87c097887f085d 0x1a3c6c48611054a)) (q (w 0x3c341bc84a70d0e 0x214416d844f0f82 0x202c40e88f51282 0x2f4429864b1046) (w 0x6941cf8857067e 0x25c42f82eb131a 0x14642f542db858e 0x4be09783f714fe))))) (q (q (q (q (w 0x61c1948cc1001d 0x754235849911da 0x104c0978d2f03da 0x191c163833f05b6) (w 0x217c4c681a505d6 0x192c4138771012e 0x2f4429839f10ae 0x3adc7178002817b)) (q (w 0x141c0ac8127109e 0x261c7718fdd0ae6 0x217c4c685e5017a 0x2fc400140bd812e) (w 0x2d944248579109e 0x31f4427412f8a0e 0x215478b856d1c2e 0x2122097c12f03ab))) (q (q (w 0xfbc5b2884f0af2 0x3a097c12f03aa 0x259c0c981d586e6 0x17c0ea41938632) (w 0xc640c98267031a 0x122c2cc884f0006 0x15841d38e17024e 0x215c7898a190c56)) (q (w 0x263417482eb025e 0x2f442c809710be 0x1394251848e825f 0x1fc0f588f90327) (w 0x1bc532808f007a 0xbe40f684030d9e 0x207447a88270ee2 0x64c07d41d58c96)))) (q (q (q (w 0xf4360807f03d6 0x100c3678a65011e 0x192c40e88f500de 0x4bc0ea82af054a) (w 0xbac4c680bd10b2 0xb1c04b885f0c7e 0x25c42f82e90406 0x3aa204bc0bd10b2)) (q (w 0x854089810f0de2 0x8e411e86170426 0x23fc48a410f8aca 0x11cc70884e304d2) (w 0x3f5c628412f8d9a 0x11cc708812f04d2 0x101c428412f804a 0xa2423c892911b2))) (q (q (w 0x246442084a30f6a 0x351c42984d91686 0x64e42d802510ae 0x1d12101c557146d) (w 0x99e1b683650026 0xd9400980351ce1 0x1e6c403401386da 0x209c37981a5054a)) (q (w 0xa261698530806b 0x3b5216dc45b1d61 0x18444e4842d006e 0x1d6424d8d3f0c26) (w 0x245c40e8941104e 0x3b3c2a640379036 0x23d447343198a92 0x6c443433f9282)))))))) (q (q (q (q (q (q (w 0xd14288436d910a 0xe7e168890c86e7 0xe9e20382af1771 0x19321fbc83b0d45) (w 0x39b439143898712 0x4ae0958848885f 0x922151c2210545 0x15d404a444f8c52)) (q (w 0x122e2ad809488b7 0x33ea24cc7e30e99 0x12a64bd88f50952 0xc9625983250685) (w 0x27ea1a1c6f312b5 0x305a229c75908a6 0x184c5288d3f0792 0x9cc0a885188967))) (q (q (w 0x207a288c27d043e 0x28c3e1453588ee 0x43402885eb015e 0x21640fd817502f2) (w 0x36dc35f86770d9e 0x2982028c1391092 0x137c272839507f6 0x192c413872500a2)) (q (w 0x6740f381e51e26 0x284466e816710b6 0x18fc10f825104f6 0x216c3c4827680a3) (w 0x144175809702ce 0x14631f821f0d82 0x8ac3c481b516cd 0x25c15e806f10b6)))) (q (q (q (w 0x59e31f821f131a 0x242c07b849f0d85 0xfec13085df072a 0x2cb4043820907e6) (w 0x6d6023804100de 0x1ca420189fd0729 0x2bc051808c83cf 0xa8c07481e7041a)) (q (w 0x14640da8a230346 0x9ec020804702ba 0x18fc10f805102ce 0x5b42798aec8083) (w 0x242c1f98403072a 0x36da023c0af011a 0x242c0ce81e1093e 0xfec01480f31202))) (q (q (w 0x29fc25e800d0106 0x14633b83948053 0x8340f083e11b6e 0x1bc038890b16da) (w 0x29fc0238029010e 0x3852014c63f097a 0x214400d885b0f12 0x13401f88530052)) (q (w 0x34ac02080dd008a 0x3f9c32a40298d3e 0x11e0cf82bd00de 0xe5433b84df1b6d) (w 0x21c0f083f307f6 0x13b43e14083810a 0x26a4139824919aa 0x18fc10f87890d9a))))) (q (q (q (q (w 0x100c10640af931a 0x20e04280870106 0xfcc27285db07c1 0x11dc28c839506aa) (w 0x12f40c380f51b02 0x2bc42d801b10a2 0x36c42980a50152 0x20c038806b001e)) (q (w 0x2a623b8186810b 0x216c49487891351 0x36c1ac80a90006 0x2152034c00f00d2) (w 0x21642d58bd70a5a 0x19fc12685190e32 0x1484428885b109e 0x18c0108023095e))) (q (q (w 0x1a454a806b00e6 0x11c42b821f010a 0x288c03e83948043 0x138c6db80698cee) (w 0x36da03eca9500e6 0x36fc03480859216 0x7ac03e800f014a 0xa436080470042)) (q (w 0x8634f8d2b0082 0x68c00780a50545 0x544023850d089e 0xf2c3a782790a22) (w 0xa613e863f0d82 0x263410281250311 0xa40ab805b04e6 0x18fc10f802104fa)))) (q (q (q (w 0x20c03880848043 0x1140258047053a 0xeb42d7803f009a 0x21ac53f88231016) (w 0x2164695801b10a2 0x38442d885510a6 0x8401580250d3e 0xfe415a40299092)) (q (w 0x242c72484c100ea 0xba435c82bd1906 0x154457a8625131a 0x1b3c070804b009a) (w 0x18fc01485c902e6 0x1ac414240298042 0x315423f80c90d6e 0x4947a7871b0bc2))) (q (q (w 0x14642fa80c10d82 0x1c0413283cb131a 0x18fc10f802904fa 0x93a014c021004a) (w 0xbac4c6851911ca 0x2d14127404184d2 0x87c13285191fce 0x13604e87b90056)) (q (w 0xe52034c6930a91 0x1a426f84e51b7e 0x9ac2ff85190bae 0x2943dc8041009a) (w 0x18fc10f8029013a 0x77a014c0210056 0x146436785fd0af6 0xac10f826519aa)))))) (q (q (q (q (w 0x1b0a020c06b0f72 0x98424a85d50cf2 0x136035883301e2 0x19dc14e834b0729) (w 0x13428c85d70d86 0x25c023804104d6 0x3c69586c100e6 0x9431f869f10b6)) (q (w 0x37406d84e30042 0x2c1442740298052 0x216c43687d910a2 0xbc2020c859004a) (w 0x134035883305d2 0x11e360863f001e 0x1c1c60180a9001d 0x1424738404d897a))) (q (q (w 0x7ec374809109de 0x3c5c42c8041008e 0x2074271813910aa 0x213c6b388270e4a) (w 0x214400d88530fb2 0x58c0af8519009a 0x87c31f809704f6 0x1a7c69588490056)) (q (w 0x2fb409e802510b6 0x214400d885309c6 0x58c0af8519009a 0x216c695809704f6) (w 0x9431f869f043e 0x84014813d0056 0xa631c85a48043 0x2c140f2871910b1)))) (q (q (w 0x18c1528519109e 0x1f0a020c06b0af6 0x128c42c88330806 0x15b433e8d971102) (w 0x11e4288041109e 0xf74286866b198d 0x21c3e181db03d6 0x10402383ff1756)) (q (w 0x3c2e9806b10aa 0x9e413980db01ba 0x87c287885d012e 0x12bc428864510be) (w 0x10601083c710a6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,117661972897913),(3,216055242866692),(9,812120100794327292645579333650),(11,4464580478135330742277),(13,8120885333),(15,14430150857),(16,17114259508),(18,2040039),(19,116561655931021),(20,76775976852840606768201780),(21,127008962437172),(24,37728668508700704392638869975338438162888278786092),(26,7646936414201261053560085954338856),(27,933445177074616031321751191556),(28,1085494519158989001),(32,828762946683215924),(33,69218973125758446107918388),(36,42374010715946587046437488984683856004),(39,77380550699847784177729733),(40,140204578554060),(57,13758529669),(64,93694038664121072536961028),(68,69290390808163368288322619704068186153),(74,66527433515093),(75,105015642398841),(77,16711491656),(79,945824578020953225473837973548),(80,69823915677937673894011027),(81,14631444684),(83,1085494519158989007),(84,14295834771),(85,100067571884085),(91,762659319474213650280250245124),(93,9408970011955728621740),(94,860288142531305585),(95,117107988783156),(98,113945944480637461352546351),(99,117107988676660),(103,139102516093015),(105,1396146124410396679),(106,139103723774005),(108,130869946607432654112858150),(111,7748194943147648823081680478036012),(113,8620333597090294540850978634670121),(114,1121500773101920308),(115,9224371956932157210771),(117,990910679573143686),(119,1153061707843231934),(124,4259943287720593451416111549540113988842848297),(126,170427993702427),(127,1032479775533247784055673954340),(131,1032479775865302696978226421820),(133,12101532537847171063878),(135,59489200073338491438781840408640299028),(142,113945095885355379990126633),(145,17181638861),(146,95119098552372),(148,92919806599220),(149,125905154768936),(151,9408961005854911881399),(152,38388006963242140734758953),(153,774711505958502453),(155,1026915284114505781),(165,21460573363691889757585447),(166,1032479775865289177382445940789),(176,139103523487817),(180,1711436584253612092),(182,120411020501140),(184,13909236889828251312135),(185,140203907670235),(187,7748692595648273516753314753617988),(191,129757875568740),(194,132505782591694),(199,761165517469425716),(200,101717040758837),(201,8891902669408210239548),(203,933516806482952131245741875241),(205,4575067281746565644332),(208,1085494519158907081),(215,1349347549124324343756310843883006045691748389),(216,111232981829720296198225965),(217,15237560077027937501207),(221,16979255381),(222,15385147566804842225684),(225,138554371768461),(228,945894393560854487196821233711),(229,108210298305266000844955695),(232,8620791637624064549340932060078118),(234,42374132435146385351576135925089419324),(235,4464612022574645682223),(236,1139536064412590180),(244,1153060607459262679),(251,11437553313092724973609),(252,140754200109239),(254,14610325736477352624168),(257,13134568225872584286281),(268,8458299659200478544801664596746300),(270,4888650045273899197649841059971124),(271,12282388532),(272,12550823988),(273,12013690932),(274,74357461319994025059098759),(276,9076816011044274528403),(277,1121499673590530100),(278,9298240007367075987509),(279,8458299659199629899992081759641641),(281,8376944684264916475841972049059861),(285,7748761920290473498058605715767332),(287,1153061708313092311),(288,103916265185332),(289,981903479513071749),(290,140751985574094),(291,846777896962129972),(292,846777896961998900),(293,828760198978109492),(294,846774597487591476),(295,846777896022474804),(298,767553653994716506561653678099),(299,465557787621984096316149940770384197771268),(304,1810638),(305,224858516987950),(307,1012734087889932559898323886098),(310,9372026963314304802901),(311,1148544913002586295),(312,69823436044574058253271172),(314,69823509836049005923197063),(316,9076653869361651695668),(318,101717107875892),(319,136903694671924),(320,42540448221151261524202161870651097289),(321,1032479775865302696978226315317),(323,136351858475061),(324,13909417057456000262197),(325,136351858360373),(326,38388007003780588386484328),(327,1396149423549374486),(328,49187399129987718660791845226631184389),(329,130870721258093759498174490),(331,140752254075095),(335,169917530377047059266768876638430976415892784945270773297461968940),(336,9445881518899099820187),(347,102815344263220),(348,139100906020916),(349,16980091054),(351,35726815935342348946165047072993476649),(352,16980090932),(353,1080990367828877417),(354,138551150108725),(356,30225470027841188217004036),(365,631414407583770546413858341030),(366,15385156547615750807578),(371,572009384579162156),(378,1032497607963904402924228911156),(379,911200342696493398523239858237),(389,7708048548278898633409100779954214),(390,1040455773166428295),(391,6653432566578965862614287772098630),(395,8523538487),(396,631423777496863933123563667590),(398,51510160955242453305135406470371016710),(399,136901614297128),(402,5132046385739734322360229523792007),(404,972894631594934405),(408,139104933036248),(411,297103373344028431815763059012581992756858887917076501),(414,446504633895523631724184822060802027618310),(415,15385147566806989971524),(417,1950088878778253332),(422,140752388325581),(424,1085494518219399334),(430,765124324423123877711798313013),(431,31133566511758590756855830),(432,140754602918104),(435,453124442385452960651038859326),(438,963886880704634934),(439,114859316620756203868667949),(440,8449626716382547722292),(441,1148544913002610889),(442,14496546936),(443,1148554810351353928),(444,500938017610984934290358384362959518777388),(447,76775866424604137023193254),(452,4612231004565539422268),(453,1711436583985127484),(454,224306412503116),(459,17114800329),(460,190833295062223471343208594443325012644270037744918572),(461,140754468774062),(463,170427993726998),(464,14294892596),(465,136905372393641),(467,4686035992510108082229),(468,9445818459157326856356),(471,63145226128560959319472702295252516908),(473,36573991008492346556457033),(474,1387177408398270484),(475,126035128889807458127224885),(478,6652929962923052896213875816955912),(479,124826276911211768623784006),(483,1144014918786932788),(486,16175022289),(488,8043753305820552560775),(490,25692736177649662017519660),(492,136901614182452),(493,10920981455022487576612),(495,959370085729984564),(501,38385170373721467460751082726156312638),(502,9335160512713877790870),(503,132506520821961),(506,5192918378791973297922174514561239),(507,314473646385444452012183388222),(512,17114734811),(520,1387141674538803220),(523,68916741670850387210559620),(526,69288544861295081010345010651770241068),(527,767592648014341266779396300853),(530,12215050373),(535,4650222623863016916914412688895564434901418028),(537,572025880273846364),(538,136903896260808),(539,5192923331761425184929978863206601),(542,1153061706836664521),(543,8458698249900374747293865508249653),(546,76775645023141755612676297),(547,9335133490566223437876),(548,69827377963095),(549,378322711073669126),(550,9335178530960543686844),(553,8782535928677774469136868375404584),(554,8449599697538193727694),(555,8486074299786130284597),(557,544997683157966889),(558,1153061709051461851),(560,999917878962077846),(562,9482734457606637142166),(563,1112490274037334068),(564,15384998935372755279892),(567,7647102322954005687761189808300073),(573,8154433775211216748692),(578,77380661434357071230984244),(579,27203967239142594794635270),(580,13909408028264298405941),(581,544997684231725141),(582,117657878831238),(583,517271738188315170049328972197987919831132),(584,846777896961876020),(585,8458066892923630353929916713107506),(587,9076798001594171318404),(588,130881457447814782899363881),(589,1697926885889466390),(590,8523364137141049639047),(596,8458299659202765941071749430304821),(597,257522661221276443965124845590),(599,14430150708),(601,63473212942078795389283487209023193132),(602,9187564037178329325775),(607,1153058410315030729),(612,1139543211775819981),(613,1153060606586601646),(632,633902378359595188228338614447),(639,563000536660877332),(642,1121500773102043188),(649,12544812841420775301140),(650,15237573608719084118071),(651,124826276857169123924754470),(652,12685000756),(655,77380587588826833606058184),(661,9445881516150320717996),(664,13909417057456000319541),(665,1040457421494190213),(666,14295834757),(672,13208337187766832455727),(673,136905372541112),(674,42374213577181429352227435052864430230),(677,130857387475110),(679,4685981958111746252841),(702,828760199582089268),(705,1148544913941913775),(712,74659618924862195027443764),(713,37480722248663321169739820),(720,139100905914420),(723,99136381775375726545264647),(724,139102516609076),(736,13134568225872583925796),(737,37782363340203725060161580),(739,9076626847213594787892),(748,16980295892),(750,76775645059170552631640265),(752,1022420481855488052),(753,53175367061161308051779955861036875782),(762,959367887646474292),(764,38387896273771601955577897),(765,8892303533760948240520),(781,9076694405056833142919),(789,1085484616305680487),(792,9408947487359112798260),(794,8449577176790337634356),(809,828762947757178932),(813,139104932782264),(822,108202919607636518030991401),(823,1148536666665402503),(829,139104396025908),(840,1878122549037973564),(843,125357748330601),(845,881489780646695517812570234948),(848,114860570999345522087223366),(852,1112492474402897972),(854,76473819184913245789143092),(855,139105000103988),(857,38387896287281850947977286),(858,76473450461726246140805320),(863,1153061708313116862),(864,10000318516),(866,34156250045217882449068076),(867,1540298698364862486),(877,213856219611140),(878,139100570148916),(879,213858904293420),(880,218254266122244),(881,126038966186406545745215548),(882,222652312633348),(883,224851335888900),(884,1032479775865302696978226421780),(886,1139511873076510772),(887,8449626715836416032917),(889,3547445),(890,12545173134338767101957),(892,2400521),(893,9445872502354264948909),(894,120960776315027),(897,53175367061161308051770947012514693126),(898,139095066730549),(901,102763269865144461029916692),(902,3252517),(903,11363757328498919055401),(904,519972560685230348484481522552444562128940),(905,16711614590),(906,15237582629110666403887),(907,3252519),(912,9298149899635568771125),(914,3547433),(915,314474553374966073163514363964),(916,140203907473598),(917,217707194990636),(918,126941269622481847775969294),(919,222105241501740),(920,224854020571180),(922,1139537163924217958),(923,1720444885033148487),(924,8449455563653923258420),(925,1787975784867209222),(926,126941712344346214680379418),(927,1139548160517644462),(931,14093884496544566591535),(937,1724948482110185510),(938,7932928714642998607924),(939,824251650474549300),(940,3547447),(941,31133049971391631775154196),(942,222657145061452),(943,218259904036963),(944,224307217989731),(945,115461677011617815458734142),(946,115460939060763134205345854),(947,8523251547150365327510),(950,1085494519158644788),(951,990910679573217332),(952,3547457),(953,114859316620751259287593005),(954,108203399250004584214224969),(955,54500619714578914413785312994496421958),(956,4612077878329112715317),(957,3318085),(959,116556286443604),(960,572025877991931974),(961,3252551),(963,99438207415430458393681993),(964,136901614297140),(965,9372062982215652008021),(966,3481929),(967,3514697),(968,513166913265659655461827211709876946812981),(969,113945944534685604750417968),(970,217709342736460),(971,1878068121400131634),(972,4464494902046164852741),(973,1697903792789823493),(974,4464575988282216226838),(975,63140865378312755798626622640855826476),(977,2250741493062791380996),(978,4686036011203483730014),(979,15384967400829044949012),(980,9076816018191838306482),(981,38387933167259749374681126),(982,8855464044823222714428),(984,9335088446873300566118),(990,1040449725382860936),(991,572025877991956502),(992,208915598770235),(994,140204712845525),(996,126034354072493372836585513),(997,125909249589285),(998,959377234770149510),(999,77077544396112542662516937),(1000,17114800343),(1001,1026930674324283433),(1002,762589200042650530362150666244),(1005,309519165997400627436425879556),(1006,3481957),(1007,4686036011203349512252),(1008,1153060608197492910),(1009,3383655),(1011,3449191),(1012,3481959),(1014,111225861386506744732450857),(1015,38387453524891682654838822),(1016,762589200042650530363560067078),(1021,4685968447862754172966),(1024,140204712976606),(1028,1153058408100339895),(1029,3481969),(1030,170430141227058),(1031,911216960371609822567739047981),(1033,9408965512754617852094),(1035,122060556394697),(1036,1108007568553976006),(1040,572025877991710773),(1044,1153054011731779789),(1046,1720444884227964975),(1050,111225344864161882050256969),(1051,63473212942080912411587014841348767788),(1054,14648255077280830267396),(1058,999918978473730247),(1061,224308895670348),(1072,125908779966665),(1073,15975159623998408925225),(1074,972891882211803271),(1075,1153042465517404364),(1076,1080990367829262441),(1078,140202162692246),(1080,140204713099486),(1081,1153060609002741961),(1082,1396149973036736519),(1083,983027153281842940166491512838),(1084,841856052795360005665344487476),(1085,139104932782281),(1086,1153060609606852813),(1088,113945944534685604750598229),(1089,4612190472718649008206),(1093,140204713017559),(1100,227057674674231),(1104,609136020643681736443536408710),(1105,14228070487),(1112,519972560624358360872851529183240877621292),(1118,9408924967162623992009),(1121,127008291610825),(1126,7261734061884462672133291944763462),(1129,572019281995948105),(1132,12618036868861838114889),(1135,1720444885033271358),(1136,1720444885033271351),(1141,3416421),(1143,3383639),(1144,2810185),(1145,3383607),(1146,3416445),(1147,14020966716627682312237),(1148,1153061708514427087),(1149,130857387319462),(1150,14093884496544566927422),(1151,1153061708313116883),(1153,77380661402831324217827543),(1154,38388007003775638369280070),(1155,13909876463652198326292),(1157,17114587340),(1158,1396149973036736534),(1159,572004986129932341),(1160,37782363308647188701167620),(1161,1531274456680013844),(1163,3383679),(1165,1540278907021344823),(1166,69824827531319),(1169,1153060609405583580),(1170,13208364209916567396422),(1171,119305065365576),(1172,14563606600),(1174,572025880273862718),(1179,15237402456538739040278),(1181,314465485176778209904411656236),(1182,391846156621488148),(1183,107598235323379625314820132),(1184,3416405),(1187,8523368657784919367830),(1189,108211478896886720404004943),(1190,4464580473187998277652),(1191,117112082899145),(1192,9445881522749269713084),(1193,1720444884831944759),(1194,38388006967746290587762736),(1197,1387138925356941332),(1199,9445872508951536042172),(1200,3320765255823988736044),(1201,1148557008704356527),(1202,140754200223928),(1203,7932928714643804070023),(1205,563016477566214180),(1206,544965795038658580),(1208,66526292402229),(1209,59152937982236026147248892086602645550),(1212,105015844151461),(1213,3416373),(1214,1153060609002676412),(1217,623994323798635246088541937828),(1218,257522057164249056065618214932),(1219,131956697145449),(1222,140200551833772),(1223,3514709),(1224,59485062437019035182344139724971720708),(1226,1153060607592603709),(1227,3449209),(1228,21542936680),(1229,4464580494630958309396),(1230,945824577467492357567846662188),(1231,314473646274736963223181254703),(1232,16980517086),(1233,139102919516314),(1234,269901155030468521481365495852),(1237,140754468667600),(1242,37783396443447943907213332),(1243,139104933036245),(1245,77077544414123640489361580),(1246,563017031751532604),(1248,972894631259349140),(1249,139104932765844),(1251,136901613240372),(1252,1396185707164614694),(1254,4685981958111276490793),(1258,32644797613767974040444964),(1259,9408979020254428192974),(1264,9445881522749001416924),(1265,31133160660864922755940356),(1267,9298240002969432588484),(1271,1387141674270367780),(1272,8276109586725004828985677803298892),(1275,1139536614974398628),(1276,886458763938104537795170590758),(1279,13134545706772720951337),(1280,9224412492627606724791),(1282,139104932765884),(1283,89464348029142593159110694),(1285,1148557009711120606),(1286,1711437685778645084),(1287,1396185707164639270),(1289,1108005919353659527),(1291,136903493566660),(1292,126459139006569),(1293,1153054011731607725),(1294,36573843389496062011432982),(1295,77380550699847784177729740),(1297,140204578291884),(1299,1711436586065731629),(1300,14020088513050473570349),(1301,1148538315932745878),(1303,1711436586065436741),(1306,1108003719927685321),(1312,4464575984433589985302),(1313,99136086627470547662479430),(1315,1031448573240516772),(1316,586846752337617685906125824068),(1321,631424986976031819071848169606),(1322,170430141227046),(1323,945894393560854487196821340198),(1325,11437445226701668032534),(1327,1031448573777313925),(1329,1711436586065690677),(1330,114361021866126),(1331,126035128835757662777286697),(1332,170427993727014),(1333,77380144848943670346965168),(1334,14020088513050473963612),(1336,9445881502405955821775),(1340,7969930299079092641925),(1341,140752388227165),(1343,14295408692),(1345,1153054011731583152),(1346,68626588210661664615649895393501167638),(1347,14093884496544566927454),(1348,314470926191642825358326612009),(1350,136905708413112),(1352,17047216301),(1355,77077544414117043620905126),(1357,1607853794636169276),(1359,1040450275608510671),(1361,972895730301067411),(1362,136905708085432),(1366,9076883578784056729766),(1367,38387490413869084560539692),(1368,487341179120531950215796066445626605879334),(1369,9335183037310157906092),(1370,279807698323500495343442067494),(1371,1071983720276877513),(1373,12617996332615759978518),(1374,124826276857169123924820030),(1375,1153040266158514377),(1376,7969930299079226704006),(1378,37783101318059662709833774),(1379,1153054010255270095),(1382,14020088513050473963580),(1387,4686036011203080978492),(1388,108211478896886720403791879),(1391,139104932765880),(1393,4686036011203080994878),(1397,1035937873579024425),(1399,76473450389659304911749296),(1400,1873620046371766342),(1401,1873567272162672702),(1404,77077913371533560258347208),(1408,1148536666665304214),(1409,1720444884832100399),(1411,108202919607636519171989542),(1413,572025878327517244),(1423,126034354072506568654004260),(1424,1396163717401862163),(1425,13208332683068834390054),(1428,1711437685778513980),(1429,1085486270942593160),(1431,139102651064453),(1432,1085493419445952713),(1433,1148550411634475184),(1435,1720444885033402430),(1436,140754200109240),(1437,8892371093802672259207),(1438,210015244755031),(1439,77380661402831873436532908),(1440,1080973869852729385),(1441,1720444885033214014),(1444,222657480679500),(1446,170430141227061),(1447,140752186958037),(1448,8855464076159304409142),(1449,9445881510652762874046),(1450,1080989268317249641),(1451,14295408774),(1452,1387199404939075637),(1453,563016480049291317),(1454,9445818455310043119823),(1455,15385134050510213914643),(1457,140204713033943),(1462,140203907596508),(1466,3136320334185749331972),(1468,1153060607526371543),(1469,15384967400829514850324),(1470,9445881516149850955948),(1472,10921224649951651635236),(1474,13134550211474074664996),(1475,37480722248671019093557292),(1476,1531274456948449300),(1478,1135037413527888044),(1479,1117018059497611305),(1482,1026935627428962436),(1484,108202698242201285109932073),(1485,108202698242202934377373737),(1489,13208440776058035019846),(1491,9335174032860353568969),(1492,421966752096624259329823143097241952206852),(1494,1148544913740849359),(1495,14020097521898996146236),(1497,1711436584052031547),(1498,9408965508355497582782),(1505,1040453574143418569),(1507,1148557009375387855),(1508,113945944440104512735600681),(1509,1148557009711145167),(1510,15385052987366054699085),(1511,208915598639163),(1514,9445818454210464374985),(1515,37783396483986388941447241),(1516,1035945576267456614),(1517,108202698242201286787850313),(1518,1396220891536703526),(1519,38388006967746290453504048),(1520,13134568226422474448964),(1521,13134550210374026240036),(1522,224857711657009),(1523,33853944789819433645621292),(1524,210015244501051),(1527,13134590742770001485897),(1529,990910129817288852),(1538,972895727079120967),(1540,972895723387936791),(1541,1720444884026351671),(1542,139104395829424),(1543,118209782145156),(1545,1035953266741813289),(1546,33853944789827131569438764),(1548,14094753694022032130095),(1549,222105241526313),(1553,114859316629765052390809620),(1554,37783433336941040001228877),(1555,31133566511758590756855849),(1559,9445872508951535780027),(1560,51177813418727111886528013115288862726),(1561,107599010140684363212816420),(1564,30829748465705265861550086),(1565,26105864236),(1567,981902929958609095),(1571,68916741666347340694356100),(1577,65289669010057028514799751),(1580,4686036011203349512284),(1581,1720444885033402462),(1582,1148556459619680463),(1586,140204444623064),(1588,107599010100150317097787465),(1589,1067478469435760772),(1590,60819442221792752143612676989767958574),(1592,1878069770868924493),(1593,1396172513025081391),(1595,886464203882927368394676707396),(1598,1148550411634417840),(1600,1076486768202145926),(1603,9335174030109695353016),(1605,13577375657532561621039),(1606,140204712845502),(1607,1139548160853377244),(1608,206716307038281),(1609,1148550411634647175),(1610,9445872513900143747292),(1612,8322211925),(1617,206716307120201),(1618,13208377720165357969481),(1619,14093884491596093440062),(1623,1540278906820042759),(1625,13577312604388730724400),(1630,129757876101284),(1631,129757876101316),(1637,124826276857168573564903465),(1638,222852783928990245327164710916),(1639,12654934865557425012774),(1643,140204444664024),(1650,17114800344),(1651,1396198906136027189),(1653,911231467998003576728762228781),(1656,10847144912193109417993),(1657,1139528367697477686),(1659,554009278781251606),(1660,9224480049372071608498),(1661,1387141674270367764),(1662,990910679573217413),(1663,544986138151632964),(1664,4612240023311276949550),(1665,11363649245956488470569),(1668,140753663410396),(1672,1148544913740783817),(1673,9445881521099398504670),(1677,1319623416538112078),(1681,13208364209366677250121),(1684,7261914757906635710466344683380773),(1685,8456732724),(1686,1130507972356915350),(1687,1441220604396478512),(1690,36875853429412795251048468),(1692,1139547609218302100),(1693,972894631594926228),(1695,1720444884832075831),(1696,9076798002144061571207),(1699,16712081623),(1701,1139543212245663908),(1702,1396185707164614678),(1704,9445872513350387933397),(1705,38388006967746290587762729),(1708,633902378359608698477062373582),(1712,1387190602873348146),(1715,206716306792489),(1716,1130525566757953671),(1717,15385134050509878386741),(1718,122060287877321),(1721,7261949420530040992541287413047369),(1725,8449581680389965119635),(1728,1148538865957093530),(1729,1080990367828746281),(1730,1135039063399170237),(1731,13577312605488242360361),(1735,140204712976591),(1736,9445881516149381390512),(1737,4990042282019735149658621567631494),(1743,1085486270942576776),(1744,1139543212379906212),(1745,1031444175731146949),(1746,89464975227449398050234376),(1747,4686036011203483729982),(1748,108202661339699891323461673),(1749,12618969118932506058807),(1750,126035018141776923609833493),(1751,1139529467276443844),(1752,1540282205959020614),(1754,13245334270803194994789),(1756,111225750706040102915383344),(1759,13758578836),(1760,6287802009404685512048074960191492),(1763,139102718173331),(1764,8523251547150365376678),(1765,490943492714561614),(1766,12544168821175697440773),(1767,1148550411634393254),(1768,135805055565988),(1769,140754200477909),(1771,175930383761456),(1772,28715308972093318854197292),(1773,108202919607636518232317959),(1775,1842018980395655174),(1776,14631444681),(1777,1153061706836607183),(1778,1531274456545263635),(1781,15385147558008279416877),(1783,12027736547755672788998),(1785,107598198429891477224464425),(1786,1400681610680434729),(1787,140204444295352),(1788,633892403171520873210995081276),(1789,206716307038249),(1790,107598235323386772274618404),(1791,1139543212782469326),(1793,136351858475049),(1796,77380661380312225092722871),(1797,1148554810687889592),(1800,140204444410040),(1801,140204444663992),(1805,15053052120388346691657),(1806,8523251547150365376551),(1808,206716307120169),(1809,9298240002969432629444),(1814,140754200477897),(1815,1040457422299799716),(1816,7261360160767892008836136314413060),(1817,1130524467044843668),(1818,1040457421293019176),(1820,954875284611965093),(1821,5192923292768438699446070352977961),(1822,139102651064468),(1823,1153054010523713741),(1824,972894631594336349),(1825,13208413752811003355174),(1827,4464566959640202780692),(1831,114860497212371975625351241),(1834,108202919607636519910301769),(1835,609133602644441523650286469254),(1839,16980353230),(1840,136905372541023),(1842,12618036865013211799574),(1843,1153060609002799278),(1844,51177306227248451100089599115793678342),(1845,1396163716931960851),(1850,108203546837467422882717769),(1853,56494725401866776300593047678365106182),(1855,1148536116573946006),(1856,140753663410381),(1857,13577312602188096593959),(1858,139102651064516),(1859,10920940892388331790341),(1868,572025880273813591),(1869,38386900045993434027507756),(1871,8458398706495536010598005502025769),(1872,1139547611097391305),(1873,119311306784854),(1875,30829305680793252013326340),(1880,9408695262138332397718),(1881,38085258954455229361668140),(1882,6247229764068414440926157362839558),(1886,945824577910272770929064509484),(1887,11363649242107862130708),(1888,7231929911395786563693),(1891,8855337975369738035254),(1892,418884249006489676),(1893,113945944521174806136946767),(1896,283750966988161028),(1903,963883583378350217),(1905,131956831363177),(1907,14093884498193834369086),(1910,3800421137435417001991),(1911,109959283875945),(1912,28715419661567709145317420),(1920,13577312604388730724423),(1922,38388006922700398239588400),(1923,31131795439656287464644612),(1926,1711436585126027349),(1928,131954818097257),(1929,126455112474729),(1930,1711437685778645052),(1931,125355600846953),(1932,4686036006804967055413),(1933,886468435344661454830715985993),(1937,11363649245956354228265),(1940,12544240880419607224340),(1942,1387177408666705956),(1943,1531292598890307652),(1944,12544348975607361216585),(1945,12618144960200965808201),(1948,126034354081518715711144013),(1950,210015244632123),(1951,126457259958377),(1952,122060556402889),(1954,13577312604388730732585),(1955,1441214007326769193),(1957,1711436585125765173),(1958,990910129817403588),(1962,14093884498193834369118),(1963,1441214007326769197),(1964,1441220607819104301),(1966,1787968085936906244),(1967,30829748429675369062522886),(1968,59485184133954048623229245442920431620),(1969,113945870734198511432958029),(1970,4686036011203685048382),(1971,990910679573217301),(1972,222109872152620),(1974,423386199433338933),(1975,544992733677715504),(1978,13577744987886713684072),(1982,13208337187768711503919),(1983,4464580474287509905430),(1984,111225344837124888237309997),(1986,140204444393656),(1987,37782363340203724858834988),(1988,1387137825308483604),(1989,13577312602189103489072),(1991,558497487125069900),(1992,206721608785961),(1996,1711436586065633325),(1997,12544240884268099321933),(2000,1720444884228038750),(2004,4575301488171192819785),(2006,13429788191944442880044),(2007,572025880273715260),(2008,1387164214124453908),(2010,9445881521099398504638),(2011,1783494178157273166),(2012,15975452381613688004649),(2013,26575626284),(2014,235235811505279897966051762182),(2015,99135754523020228232028167),(2017,1148550411634647206),(2020,11806479219254102499369),(2022,1950091627691679780),(2024,1085494517682479270),(2031,14832804046),(2032,1153054010255253709),(2034,1040457421293019302),(2040,2576175538829833489089161882615852),(2041,4686036006804967432262),(2042,238050106335270),(2044,13134644792563942072388),(2047,140754199961652),(2048,12544200348022625345556),(2051,6653437518339196800118881595760708),(2052,1031445275242733715),(2053,114859316620751256066301993),(2054,13909408043656387338281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753219 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab435782bf10b1 0x25c548851910ba 0x215c13c85c71092 0x1b0424e80dd12ce) (w 0xf1c42986450082 0x214a020c021043e 0x1efc64c4047878e 0x92436080dd10a6)) (q (w 0x17d4065885f10a2 0x1360108519043e 0xa946a9819310b1 0x1b04376824910ba) (w 0xb640128857043e 0x16c454440699092 0x100c1ff885910d2 0x212442b885f07c6))) (q (q (w 0x1f40ee808c80fb 0x394026885309b2 0x1a406e8045007e 0x217c16c885b004a) (w 0x215a026c0210082 0x1d5a034c02511a6 0x214c06e8c0f0d82 0x26c1d1885900d2)) (q (w 0x8442d885f009a 0x1c740ba404d8082 0x21642af81fb0a2e 0x8ac424810d151a) (w 0x1b0409c851902ae 0x215c13b85c7058e 0x9431c85050052 0x8410f885b10be)))) (q (q (q (w 0x3c5a014c04d0082 0x179c6d340418056 0x37e425182f3141a 0x3c4a026c3e309f6) (w 0x1e2442d827d0082 0xd9c42e40418052 0x217c16c85e50cf6 0x216c02384af10a2)) (q (w 0x142c01080290f12 0x1f607c885c80d3 0x215c03488591dce 0xb6413e88490056) (w 0x207447588270ee2 0x208c405881b122e 0x217c02080470c96 0xa43c4885b0042))) (q (q (w 0x2124440807c8057 0x23ac413877104fa 0x202c40d8917103a 0x12bc428864b1046) (w 0x8442f8041008e 0x2154014878910b6 0x13841ca40698056 0x1b544be807d89ba)) (q (w 0x215a041c2c11342 0x2f3c1f5858b013e 0x198c7cc82d9141a 0x4c10d8796810b) (w 0x401c7948503013e 0x1e0c427830101c6 0x220c2538fb7102e 0x133426d80850946))))) (q (q (q (q (w 0x21743318ae31f32 0x215403488590106 0x23d448b878f0056 0x206c41288231282) (w 0x12bc428864b103a 0x217c02383c705b2 0x216c13e88490042 0x4e02080290f12)) (q (w 0x2542010c6d512f9 0x33c67940298ce2 0x1b3c21e402b910e 0x1b3422e404188e2) (w 0x1a639a87b0808f 0x23e2042c63d1205 0x11dc55f40918d9e 0x27627487ce8137))) (q (q (w 0x3562057c4710879 0x1b3c5be40c1804a 0x38e00f8aee8193 0xeca072c5bd133d) (w 0x15a408340e98ada 0x3e60e681c881e3 0xc62083c2af0379 0x18ec2a2413d8c76)) (q (w 0x5763318c1882a3 0x12120afc56d0779 0xcd41df41638d92 0x61e0d589a482cf) (w 0x8ba0c4c61d07e9 0x1a046d640898112 0x63c281835f0406 0x1fa43c68d291092)))) (q (q (q (w 0x23ac5c2875b0f6e 0x155c2038e650f66 0x21220c7c3011932 0x81c4244193840a) (w 0x4960928848833f 0x21220d5c20b1091 0x804424417d82fa 0x6f60ff8848836b)) (q (w 0x21220c0c1811091 0x184424406780ce 0x16e02d884880c3 0x212202fc05f1091) (w 0x9f442441298252 0x54e0a988488393 0x21220aac1551091 0x564424415b82b6))) (q (q (w 0x49e093884882b3 0x2122096c12d1091 0x60c424406580ca 0x55e0ab88488307) (w 0x21220e6c3d91091 0x634424418b8316 0x5960b58164831b 0x4ca09ac16b0269)) (q (w 0x5ac145413382d6 0x5ae0b5819083b7 0x4ca0c8c12b0a51 0x7762948525037e) (w 0x8ba0efcfcd104d 0x786325881d055e 0x5920f2c1131c61 0x18cc705416583c6)))))) (q (q (q (q (q (w 0x85c0e984b283c7 0x34fc7cc825b04be 0x6320e9c66305a6 0x6320f3c1ab02b2) (w 0xff43de41eb824e 0x80626d870a83ff 0x81630886690d4e 0x1b40c98061011d)) (q (w 0x1724312854680db 0x6d40d142079a26 0x11cc25a4209833e 0x214c2098f4c8417) (w 0x20d2106c4b90636 0xf4045421b8b66 0x1e2c455403d811e 0x33c428408b916a))) (q (q (w 0x9b4224808f90ba 0xa42115c5e50d3e 0x1c5c41e800100aa 0xac59e8890845f) (w 0x2262c0808884cb 0x2b02134c2ad1ead 0x141c2ee83d3044a 0x8961a28641156e)) (q (w 0x38820f0c56f03c1 0x9ae2b78089103a 0x196032805f001d 0x50c1688df514a9) (w 0x131c18d844084db 0x185c5ee8bb484e7 0x1f8c3368b990b5e 0x152a13bc14311e6)))) (q (q (q (w 0x207213cc34902b6 0x253432580b10432 0x141c0968a5e84fb 0xa2e0e6865c850b) (w 0x2af2148c3130bf5 0xa7648b8ca7180a 0x74a151c0cd0f45 0x206c3ac88f5122e)) (q (w 0x19720e9c827103a 0x333c65742b5863e 0xaf61978565028a 0x194a15fc3e7170d) (w 0x114c38142eb8256 0x21d417c8b2118e6 0x1dc4167821110c6 0x1042167c6f30eb2))) (q (q (w 0x3acc7b142f18556 0x94e12982568627 0x23bc520810511b1 0x2cda12bc64d1036) (w 0x264218cc2d70b7a 0x1a0469a82151e0e 0x1704215858d094a 0x1d2c3f187dd131e)) (q (w 0xc1c18487430e92 0x156408a8985047a 0xc1e64c84070a06 0x249462d8f7d1bb1) (w 0x198c2818aaf0d46 0x163408d851c8613 0xc6e159858d1536 0x13c21a4c3cf14d5))))) (q (q (q (q (w 0xa434a85a10756 0x2782014c6710b36 0xd5631e84e7096e 0xd7e41384991035) (w 0x192a13cc5c904f1 0x24fc71d41df83be 0x5545564367822a 0x1d640a189f88747)) (q (w 0xeae40d87e3104e 0xbec1ca83cd0771 0x352c6068e38875b 0xa6431282090a4a) (w 0xa662ca895f192a 0x182a1d9c4e116b9 0x152c28086051492 0x5542e683a3036a))) (q (q (w 0x1bec01681328773 0x16640cf860c805b 0x138c3378d928267 0x286c05d43bd8c7a) (w 0xefe2e48b330177 0x175c0d18127148d 0x2d4c35f8679072a 0x10ea1e3c5070d7a)) (q (w 0x1af21e5c0c708f6 0x138c028c72900a2 0xfc46c843cd8c7a 0xf6647f8e7e879f) (w 0x97c19385af0196 0x138c0a1846f0756 0x81a12fc8270eb2 0x1822103c4e30c76)))) (q (q (q (w 0x22821eec3f90b3e 0x3f841ca43e19426 0xfce563839487d7 0x11ac5638b4f07d5) (w 0x13e42568de087d7 0x26c485847709fa 0x188431386ba8137 0x1afc26f8395129e)) (q (w 0x49c29343f58e52 0x3743aa44118b46 0x2da06ec1c902ae 0x329419b870d0c2e) (w 0x55e36289610e56 0xcde4428095110d 0x3e021c6cbe50719 0x320422f41a98352))) (q (q (w 0x1af435f86271ad2 0xa41ca443b8c7a 0x10f6009884c8053 0x178a224c0191999) (w 0x52653482d10292 0x1b24438887d1215 0xf4c27d444f8ce2 0x1b244eb8b630986)) (q (w 0x214c42e83d389c6 0x3df40ab44538036 0x41c11c85890c2e 0x23d4157838b05e2) (w 0x86c199891088bb 0x28a42c488cd0d1e 0xabc165815688df 0x185c1998c3088f7))))))) (q (q (q (q (q (q (w 0x6647be854106f2 0x1174059846f08f6 0x393c31e82af0716 0xe620ccc8f51282) (w 0x55c3e084890bde 0x664697826903e6 0x21644268e4f017a 0x1f8c41386f30ee2)) (q (w 0x2504411880b1036 0x23d4157838b0f36 0x1eb20abc651103a 0xabc0ab850b0602) (w 0x21645eb814882af 0x1dc40ab83b50166 0xabc41386f30eb2 0x215c42984e30ca2))) (q (q (w 0x526161801b08a6 0x329410d86851335 0x5260a4884e82af 0x6660a4869f1a55) (w 0x3740e486c105d5 0x13cc076803c8437 0x3b604284191b02 0x234038807b0729)) (q (w 0xfec051407b807a 0xf8203dc07b0147 0x16c03d839301da 0x18f416882f903da) (w 0x1e40d140ed8d82 0x13cc01e808d00de 0x1ec1c9808507c2 0x395a03cc63d00b6)))) (q (q (q (w 0x19dc20c835301ce 0x1ee31e83930722 0x294056846509f5 0x1cc6df83fb001e) (w 0x96a039c39506a6 0x3e1c33382170366 0x1e403d80730776 0x3d6417c81ed0396)) (q (w 0x18f427182c305a2 0x213442b88590fc6 0x128c4da40738946 0x209c3b880b101da) (w 0x329203cc2c30ca2 0x26f45e7838d0c1e 0x1dc4168807305f2 0x206c3f188270eb2))) (q (q (w 0x21644a08e4f10ae 0x207447a838b109a 0x1e415b82c30ca2 0x215410d884d0256) (w 0x1ce42c885717ae 0x39ea03ccf0d06f1 0x2c43608157005e 0x206c3f1881d1282)) (q (w 0x329203dc8231016 0x3cbc67f875d0c2a 0x3b0463982fb0e5e 0x1a1403d824d041e) (w 0xa9415882a900f2 0x393c10d884d00e6 0x215c5eb88550256 0x2504413875910b2))))) (q (q (q (q (w 0x206c3f1881d11ea 0xb0c32888231016 0x214a039c1990292 0x1ce03980798036) (w 0x213a03dc3630859 0x2b12039c85100e6 0x18542068a63194a 0x23d412b82cb0c22)) (q (w 0x1f8c1978541103a 0x3952042cca31036 0x18546978a630bd2 0x1dc412b80850c22) (w 0x1f8c40e88f5104e 0x222a042cca31036 0x236064885d0b3a 0x2f2c44583551bfd))) (q (q (w 0x18f403986cf10ba 0x1a72056c01b10a6 0x1b3c5e3859d1cbe 0x68c14d89a281db) (w 0x8407685d1072a 0x3b66468b63178e 0x2dea0a4c2a510ba 0x298c42a8b850466)) (q (w 0x198409983ad137a 0xfe42cf84c100ea 0x1ca41e686bd0722 0x138c15786cf012e) (w 0x23d4475881b0c7a 0x215c0648651103a 0x7f2064c0ad00e6 0xbe443a81a70e76)))) (q (q (q (w 0x31cc74083cd058e 0x8444a689ef10ae 0x1d6437980c9109a 0x179432888270ee2) (w 0x138c15780730d9e 0x158442b40ad815a 0x6c429884f015a 0x2f1c72f8298815b)) (q (w 0x1cc42e86cf02c6 0x1d40e240c9815a 0x49433b83950b3e 0x1b3c3948b3f0d7a) (w 0xbb203ac63d09c6 0x8fc6c085d10542 0x138c36784190962 0xf3c1ca41258c7a))) (q (q (w 0x55e367812b0752 0x18220b1c0ad0879 0xe5420185ad0b9e 0x7b40928e8102ae) (w 0x1b3c59f82c705f2 0x666128863d09c6 0x18f40ce82d103a9 0x209c3b8867f0332)) (q (w 0x112428941998c9a 0x80c07f8c770d0a 0xc046388f310a06 0x3fe475894110aa) (w 0x6ac03a812502ad 0xa9415880ff04a2 0x2b403988570332 0x1e3c40d87e3103a)))))) (q (q (q (q (q (w 0x3240b1864d104a 0xdb2039cf3f109e 0x1cc42940758026 0x397c4f040738036) (w 0x1ce0398850815b 0x35aa064c1390315 0x12c442240ff8816 0xffc0338f410706)) (q (w 0x1cc271816388e2 0x32cc1d785f68333 0x18b443c419d9e1a 0x15fc296852705f6) (w 0x2540cc8852834f 0x6640208ee28333 0xbec371404180e6 0x6663268389103a))) (q (q (w 0x214403980410005 0x1ce15281a68083 0x3a0c02b83e50679 0x1b6c75387850dee) (w 0x169c48680cd0dce 0xcda066ca6905a2 0x18bc16d41a79d8e 0x141c208898d1376)) (q (w 0x6ce0ac8fe50b06 0xd40e2c8751d69 0x9c39080fb034a 0x2cc086822d0a5a) (w 0xed44b582af0162 0x844227826110ba 0x104285863b109a 0x194441386f30eb2)))) (q (q (q (w 0x3bbc0208507175a 0x1bd4066403590b2 0x14bc427884d10aa 0x209c37987590036) (w 0x20943c7881d1282 0x2d5432888231016 0xd6020803510b2 0x1c840d282c90389)) (q (w 0x128c116852d004e 0x1e6c6b081990166 0x25ac15783b5021a 0x18ec285844f10ba) (w 0x1bcc3ac82110082 0xd40d3864d104e 0x5841db885c804f 0x15cc40e8027115e))) (q (q (w 0xd444b88b30c9a 0x13cc03640278036 0x89c4dd8463001e 0x56431d827b0c5e) (w 0x141c186858309c6 0x13dc7ba818c806b 0x303c22c812d00c2 0x208c130880b006a)) (q (w 0x25c6518573078e 0x138c42e884f10b2 0x16bc1378fe50366 0x18ec28381590a92) (w 0x17c201ac0270082 0x15fc24080e91f52 0x16bc265888b072a 0x2d8c6c7896305d2))))) (q (q (q (q (w 0x215442e86c9191a 0x1944411880b09c6 0xabc141885480db 0x2164328881d00da) (w 0x10401a8b55109e 0x9e00d8853004e 0x90c20d8275001d 0x230c1a283731602)) (q (w 0x9c429803588e2 0x612013c01b0082 0x344c31283bf175a 0x1b60b986cf09c6) (w 0x9e020802700f2 0x92a066c3010299 0xe8c37781a30442 0x3a6283876d0256))) (q (q (w 0x161408f86f900ad 0x545218f01065a 0x15e180815f07ca 0x34440d18229001d) (w 0x4ac0d085330746 0x9e431d85070eda 0x138c36480ac829b 0x57e2718800815b)) (q (w 0x37220c2c04110ba 0x87c0e48159012e 0x6140208027109a 0xb1c06581508333) (w 0x209c3ac825904ba 0x18a431781390c9a 0x8c126818d041e 0x16ac0dc81c10642)))) (q (q (q (w 0x149c29486ef0762 0x8e02085070256 0x54642c82f510a9 0x15c00c8d1b023d) (w 0x1ba4619833f0562 0x215418080f10b02 0x202c412878f11d6 0x2d54324881d1046)) (q (w 0xd44278859006a 0x57c0c281990046 0x9c02084e3006a 0x2f2c014402380f2) (w 0x60407440298d9e 0x18ec7e18157029a 0xa5407b403582e6 0x2e347da81c30536))) (q (q (w 0x286c1df86030412 0x31741ca83f91506 0x5cc3678029006a 0x10431d80230b92) (w 0x32bc7684023804e 0x8e0118850804f 0x3d2c30881711ebd 0x16043b98acd01b2)) (q (w 0x207447a88270de6 0x3612014c2af0c9a 0xc9c13b40358762 0x18f423184610c4e) (w 0x15e0598de48083 0x16bc2f9857f1115 0x2174271863d1416 0x208c405856303f6)))))))) (q (q (q (q (q (q (q (w 0x213a06cc0231bf6 0x361c13083e5102e 0x161c56286c50776 0x7ec16582d5033a) (w 0xabc8068fc90716 0x2504413877109c6 0x208c405881d11ea 0x8c6fd856301b2)) (q (w 0x296c065804081b3 0x215c06c88588083 0x1cec3ea40d980f2 0x14c196836a81d3) (w 0xd3c007405387ca 0x19dc1ca80e71456 0x1d8428a40e7872a 0x3a46ef84230e56))) (q (q (w 0x3fc37040f199f6 0xaac341872b0ebe 0xb840e840f181e2 0x208c09d81d703e2) (w 0x15d432888270eb2 0x2d6c39540f78422 0x30ca02bc0570dc2 0x3c47238115084e)) (q (w 0x206c06980f700ae 0x20744a088eb0eb2 0x209c379870f0f32 0x15e10885750ca2) (w 0x4ec48682a310c5 0x1d640698a6905a2 0x26542f940d38422 0x1dc440581fb1e8e)))) (q (q (q (w 0xb1c32888271046 0x2d8c6468e5f0b5e 0x15d406c86c91b1e 0x213a06cc85d0046) (w 0xeec130881700a6 0x3eec0ce80e9158a 0x34bc1c582d50596 0x250447a878f1016)) (q (w 0x40343cd87710de6 0x209c40e88251046 0xabc0fd85750ca2 0x216406c802309c6) (w 0x3c622d885281b3 0x22ca07bc0d90046 0x36407b80ff8036 0x543ed819c81b3))) (q (q (w 0xeac1ed8da50b6a 0x23d44a0872503f6 0x3d64411880b103a 0x15d432888270ee2) (w 0x209c3b88f470552 0x20200ac5750c92 0x10f2040c2d11eb2 0xd2c1ec40f781b2)) (q (w 0xe520a6c4e30baa 0x11c46b688c3013a 0x55e2f086ee813b 0xb4442e801510ad) (w 0xf4c01180f701b2 0x361c03d817a802b 0x9242d7810d0162 0x18bc2028bb5048e))))) (q (q (q (q (w 0x250441387250c4e 0x7ec411880b103a 0x57e360873880f7 0x1ac40868b810aa1) (w 0x18f4317807b048e 0x1ee0fd88270e4a 0x13cc54b806f010d 0x117c022804b007e)) (q (w 0x18f403d863108ca 0x39a01fc34f09c6 0x138c0a68261069a 0x18647438dcc808b) (w 0x114065825b0102 0xa940af8009007e 0x1d643b882d11e8e 0x20744a088270e4a))) (q (q (w 0x7ec2ba80f70c96 0x36400a85070046 0x1a7c4278d2b02a2 0x15d4325881d01b2) (w 0x8c07b82511c06 0x8843d4403f8c8e 0x138c04e803e808b 0x3c400ac859002a)) (q (w 0xf146c3403f8046 0x5401f80fe8097 0x2b142f9401590a2 0x50c1e184d11d66) (w 0x24dc50e82170276 0x35c4068a551eb2 0x1dc440d857505a2 0x208c40588270eb2)))) (q (q (q (w 0x17ca01fc1fb1c42 0xcd429c8b5f1a02 0x103c0a784510a6e 0xec55d407b800a) (w 0x20605c86e10472 0x21e0008e870fe1 0x1ee38b807b0101 0x12e6f7804b0675)) (q (w 0x114426b83131691 0x98c39787850096 0x186409d81430282 0x35c4068a550c26) (w 0x206c47788270eb2 0x12e15488231016 0x44c05a80170f4d 0x3eea00bc64d103a))) (q (q (w 0xe52040c2d501d2 0x73c678409d9662 0x2e608a8a0702f6 0x1a2c34484a717cd) (w 0xb1c646885c81b3 0x1a2a073c01b10a6 0xbcc40e88f514f6 0x19dc1ca83f90ca2)) (q (w 0x18f427186bd0cc2 0xb1c00a87290d9e 0x16bc7b040f181ce 0x3ed435d800517b2) (w 0x1984307801701d2 0xb1c2f280d90026 0x1bcc31f80150d9e 0x1f8c40e88f5104e)))))) (q (q (q (q (q (w 0xb2c01186511036 0x161798fbb05aa 0x281c05c81450101 0x1c5c17980130dea) (w 0x1bcc4a088871f76 0x1944413881d0e4a 0x3c444380050046 0x31f2002c01b01ce)) (q (w 0x1b3c2e48fb50176 0xb44002401787fa 0x189433b809c800b 0x1b435e8c1315d6) (w 0x1b3c011863d09c6 0x225a04ec0150e52 0x15e404e8bd9002e 0x27600a80230ac6))) (q (q (w 0x1b3c31e84e3167d 0x27400281a510a6 0x1600a82c70036 0x2e67e18c9302c9) (w 0xa94076808d1121 0x1400a899905f2 0x3dba046c09510a6 0x1b3c02840bb855e)) (q (w 0x91a028c4e30c7a 0x19e42478e0312f2 0x24435c84a30c52 0x4941ca83f10b9e) (w 0x4c1528e8100a2 0x20743b888f505f2 0x543678647104e 0x1944271863d0046)))) (q (q (q (w 0x1d4002808d0176 0x1d6002808d0176 0x209c3b8814905f1 0x23600a80050c96) (w 0x138c3678e8100a1 0x81c1a4839480a3 0x25e409a83dd037e 0x19e47018491048e)) (q (w 0x5cc05c8d130c52 0x215c27186cf0b92 0x97c04680bb00a2 0x94400a86cf0c8e) (w 0x209c3b882f9054a 0x1401180750c96 0x2222002c09510a6 0x2bc57540518172))) (q (q (w 0x1b3c011856317b2 0x382203ac005002a 0x5cc02888971bc2 0x15e403a85c900da) (w 0x5436780230ade 0x146002801b013a 0x1d403680b9115d 0x6c04e805104a2)) (q (w 0x5401180050ade 0x8e1558bb2800b 0x299c3e484270479 0x2db2028c2af022a) (w 0x7b41e7826109c6 0x214c00a80050d9e 0xe52002c8510036 0x172436781731052))))) (q (q (q (q (w 0x33ec152844c802b 0x34ec21c80b10762 0x1840074075898a 0x1dec187406180b6) (w 0x2461cf8890811b 0xb1c5da86610951 0x104c157884d121a 0xf5c43680cb08d6)) (q (w 0x244002863d1032 0xf5c505886d0196 0x27631e80051032 0xabc4668e411379) (w 0x215c42c885d017a 0x1d643f1809d181e 0x1944413881d1036 0xc9c235886d0826))) (q (q (w 0x1440c83d71416 0x104c1de82c30c7a 0x1204ec00508d6 0x1204ec09d095e) (w 0x33f204ec09d003e 0x192c330881d0d22 0x217404b82af176a 0x14a205ec0050826)) (q (w 0x3666d18bf316b2 0x19dc25080ab19f1 0x14209863d01b2 0x18f405640ab8a0e) (w 0x2ac13e8854815b 0x217442c8fdf055e 0x104c2358a9f015a 0x209c3798005013a)))) (q (q (q (w 0x3a055c84d0c96 0x83414283950142 0x19bc54f80ab16aa 0x2f0c209844308d6) (w 0x1102050c005013a 0xabc3d682fb0186 0x141428fdf10ba 0x2a7c4368c0f015a)) (q (w 0x104c04e80a108d6 0x2a7c1e540a1800a 0x284209846b0cde 0xfaa04ec005013a) (w 0x276002809d0d9e 0x24341638c8d0121 0x1443680cb109a 0x24632588270eb2))) (q (q (w 0x2a7c1da8fdf1ecd 0x14235841310ae 0x206c3ac86f30082 0x244426864b104e) (w 0x2742bc800508d6 0x2baa020c005095e 0x7c04e8b4100da 0x104427406d800a)) (q (w 0xca2020c005003e 0x36c0078857153e 0x11ac209866f10da 0xef41eb80bc8123) (w 0x206400f80910a5e 0x3c03687c50c7a 0x104c337886d01b6 0x10f4002804108d6))))))) (q (q (q (q (q (q (w 0x106271804104a2 0x373a036c30d1e7d 0x24c05b409182b2 0x75c35340938dc2) (w 0x21d43d1409d85c6 0x1d640fb82d310c6 0x215c2ae884e8143 0x1b5c5ea84348157)) (q (w 0x29c40c480c0815b 0x1b3402384e309ea 0x2f671f8394816f 0xb4c4798ce70539) (w 0x11cc36982968183 0x3e2408740c38946 0x1b5c05680bc81b3 0x11cc25180ad8416))) (q (q (w 0x36e16c8d52817b 0x9442b80e790b2 0xabc07340e9855e 0x11cc01280b681cf) (w 0x217c3668360816f 0x2f4074847301db 0x2f6061885d0946 0x2132056c4730159)) (q (w 0x3a678c865d063e 0x18dc012885710b2 0x217a078c0ad08e6 0x2f405680f1016e) (w 0x2b625180c310ba 0x216a05bc6d507d5 0xecc1ca40ad815a 0x2f636a84c916f2)))) (q (q (q (w 0x1152061c5b107ed 0x3fc2078c4dd09c2 0xacc39540f78b72 0x3c405e40ff8556) (w 0xa6205ec46b0976 0x44e26180b70daa 0x2de46068c3f01c5 0x3afa071c4710daa)) (q (w 0x8d458f41258422 0x516239885a8277 0x51421a86d303d1 0x3c64426414990b6) (w 0x215c074885e829b 0x21740a28637004a 0x3a642c885b0292 0x216c074863719ad))) (q (q (w 0x39c42e40e9828a 0x215c42f8149029f 0x52642d802501d2 0x10ec4b2812f02d5) (w 0x52401284e30d9a 0x3a642d814501d2 0x2a92097c45710bd 0x4bc0a2c84d063e)) (q (w 0x18dc012833110ba 0x2164074885b08ea 0x53a097c85b0fa2 0x4bc012885710f6) (w 0xe5c42f885b01d2 0xfca074c85b01d2 0x11cc21a86d70246 0x237a091c0e910b6))))) (q (q (q (q (w 0x20bc48b82d91cc2 0x217433182af0d16 0x48c75080ad10be 0x2ba056c85b01d2) (w 0x3a409180ad0d96 0x135435940ad90b6 0x1522057c663066a 0x294a074c50702b2)) (q (w 0x152447d861b0c4a 0x2ca46e586888247 0xc9c71a412f8cc6 0x393c1c58fbc8293) (w 0x23d465788d9021e 0x23bc3f1897b1282 0x3d1c0d287690ed6 0xabc20382c7131a))) (q (q (w 0xf403f410f9932 0xb140db806f14ca 0x36201ec0fb0e42 0x1edc05886f30fd2) (w 0xf6038803d0f76 0x12fc30e8621086d 0x1fe31c82b480e3 0x216c06cc02510ad)) (q (w 0x1fe23c807e829f 0x6320a8c6cd0135 0x148c03087e1037a 0x54c3108923142e) (w 0x1c428f839b0cae 0x11e46e386d30986 0x26da030c9c316ae 0x18456f816b0c72)))) (q (q (q (w 0x3264428885b10ba 0x3b2030c0ad10a6 0x215c25e84791e32 0x1fc4264071804a) (w 0x1c6030885b00e2 0x11e425e80e701d9 0x216c030807101b2 0x2b4429407190b2)) (q (w 0x39e038885080ff 0x213c203832f0f01 0x18403f80e701b2 0x384c42f40ed90b6) (w 0x1de44268639063e 0x216c030807f01ce 0x36203fc84f01da 0x18e40a240e7829a))) (q (q (w 0xdd406c8f1901ce 0x18442d807f08fa 0x22a41d3889a80ff 0x18442d802500e2) (w 0x2552073c0ad10a6 0x18415780e705b2 0x9b2073c07f03f6 0x2b4429814f055e)) (q (w 0xe52076c06100fe 0x133427288d9007a 0x3f2201ec0a309f6 0x6943b888ef004e) (w 0x1a2c5118839105e 0x2cc05a86610bb6 0x13ac27f86bd0d7e 0x43c01e84a304c2)))))) (q (q (q (q (q (w 0xabc203867f109a 0x9e02386cd0c66 0xd840518de304c1 0x217c3668047004e) (w 0x53c42880ed109e 0x216c056885301ce 0x9e030807f00e2 0xf606c82af01b5)) (q (w 0x9c01e839710bd 0x2164030885b00fe 0x1ca42e78e08804f 0x8e422589ee807b) (w 0x1e1c1b240618422 0x181417d85010b5e 0x16641f1852d0a4e 0x67c1978133024e))) (q (q (w 0x1fe20b800e80e3 0x28e42783ef10a9 0x18e442f890f1099 0x215c6e98ce5065e) (w 0x9c36b8853004a 0x36e42d80ad08f2 0x21ca073c6d71aa1 0x3b6013885b0dae)) (q (w 0x198c2d784a915e5 0x3b442e8a1f055e 0xff41698621129e 0x213c42f8dd307de) (w 0x216c01384790dae 0x213c0b5854281db 0x3b2087c85b004e 0x9c23c8c6501b6)))) (q (q (q (w 0x202442640ed90b6 0x1b5c06d80ed109e 0x36e428802710b6 0x214c06d87791931) (w 0x35c0c740ed815a 0x18e418f8658824f 0x216c36b80ed109a 0xe9c64c40ed804e)) (q (w 0x4ce06d80ad10a6 0x16fc60d80770e59 0x1b943f880810fce 0x3c1c15e853f090e) (w 0xbc41818617042a 0x25ec5bd82391f12 0x36c64c82af080e 0x15940568853065e))) (q (q (w 0x3b442d802510ae 0x23642668d0880ef 0x3efa040c4070f66 0x5162b28caf11e2) (w 0x185c583816f046d 0xd941b48c770782 0x23643db878d0fd2 0x109c0a2891109ae)) (q (w 0x25ec03b80b3016a 0x101c25184a50102 0x326415780270dae 0x2b4429832f01b6) (w 0x216c01288570aca 0x3e240f2407781da 0x1f943798239047a 0xabc48984690f5e))))) (q (q (q (q (w 0x214c19780db1932 0x9442b8565015a 0x31b2040c0ed10b6 0x14940ca87e90a02) (w 0x23642bf858f0f6e 0x1ff433284d10d1a 0x179443b84870fea 0x15941978c99055e)) (q (w 0x2154076802510ae 0x9c04080b310b6 0x10a417e82fb11ea 0x2b442984071282) (w 0x20606d813300ee 0x185c28087cb046d 0x20a42008394828b 0x1edc3f4853b0b5e))) (q (q (w 0x2041dd84d711b2 0x10a417d8145057a 0x1b5c203897b1282 0x214c1978c99055e) (w 0x3b401288570aca 0x36c03b885b10aa 0x2b4099885f004e 0x23640828e648103)) (q (w 0x36c20380810f66 0x9442b80ad10a6 0x1dc613408190b6 0x216c01288570102) (w 0x3b4056885301b6 0x2cc7768e6880ef 0xed44f782111e0a 0x11f418f835d109a)))) (q (q (q (w 0x215c20386d70a86 0x1dc157884f004a 0x36c64c885b004e 0x217a040c0ad10a6) (w 0x9c03b808106ee 0x7e4087408190b6 0x213c013885b0dae 0x1e52040c0770102)) (q (w 0x1cec4a08fb71f36 0x24f426884d70ea2 0x8447768f6d169a 0x101c2a1831f109a) (w 0xabc427802510ae 0x326442d802700ee 0x204056885301b6 0x278c3e48af081db))) (q (q (w 0x129c252842709ea 0x15642038c990946 0x217a087c0b50166 0x317412241339616) (w 0x1b5c1fe810f0266 0x142c07683071252 0x215c42782af0102 0x36c64c81bb004a)) (q (w 0x9c03b80ad10a6 0x39c0b0402790b6 0xdec432835680ef 0x401c13387848103) (w 0x9c542879c815b 0x40414940db865e 0xaac1098be905be 0x198c40d8917104e))))))))) (q (q (q (q (q (q (q (q (w 0x14ec0a5853c81cf 0x26ec0c981ea81db 0x3b7c0068049082a 0x38d409e85830baa) (w 0x18ec283828501d2 0x371c138404982b2 0x43e2358413165e 0x206c48b81050139)) (q (w 0xb7204ec0271946 0x2747af82a701fa 0xb4c6a6826910ea 0x1dc440e82111392) (w 0x9c65188270eb2 0x18443348200813b 0xb6410286a281fb 0x20744a080e90b5e))) (q (q (w 0x2164651881b122e 0x9c020885f0c82 0x215c42e810f10a2 0x10c40bb8f8e8267) (w 0x3ca41808bef0812 0xd64788813310aa 0x245c40e88eb1282 0x328c412878f1036)) (q (w 0x9c020885f10b2 0x215c42e810f10a2 0xf9c17e83648267 0x1a9c33484db12c2) (w 0x3cf416c82690d46 0xdfc2d78327038e 0x3c4428380e91c6a 0x245c413877106b2)))) (q (q (q (w 0x328c412878f1036 0x10442f864110b2 0x43c4288159004e 0x17b44ce40e990ae) (w 0x134c26d80ad07ce 0x19a43c840ad83e6 0x206c48b8be90d4a 0x4ea09ec2d9004e)) (q (w 0x4f405682f91b72 0x215418082d904d2 0x214409980b301d2 0x217404e884d021e) (w 0x207442b83591e22 0x206c48b88270ee2 0x208c40588250f1e 0x10442f88591946))) (q (q (w 0x14c204ec02710a6 0x217c04e80ad85b2 0x216465188530082 0x524018409d804e) (w 0x289c42688550b0e 0x2ebc78a815d059a 0x3c4429886630512 0x209c3b8885706b2)) (q (w 0x206c48b881d11ea 0x216465188250f1e 0x1c1442e82af004e 0x9545d44031813a) (w 0xec43e085ab034a 0x141c65e85290afe 0x43400c802910aa 0x8441da896b059e))))) (q (q (q (q (w 0x1d6442b8859004e 0x1c1442e82af0de6 0x1604086817e8053 0xabc083823d0afe) (w 0x1261ac804881d3 0x17c42f983e50719 0x4cc2d788128267 0xbfc3e086610cca)) (q (w 0x1eb42c08acd0432 0x3a4058804910aa 0x18ec014884d012e 0x2144157803110be) (w 0x110c382801b10ba 0x1bcc47a880b013a 0x328c413881d1046 0x9c1ac8f1110ae))) (q (q (w 0x2d4385402990b2 0x1c3426d88510126 0x329c23586110cd2 0x376c69f880f0e56) (w 0x31cc1698d4d0182 0x209c37987590422 0x202c3f1881d1282 0x206c48b8f3d1046)) (q (w 0x16c41ac8f110c92 0x9c429804110be 0xfb2018c02910b2 0x1263228b2f181e) (w 0xb647d080fd11f9 0x206c48b881d1282 0x10442f8f110c92 0x312049c859004e)))) (q (q (q (w 0xec0a586e71c36 0x145c55e84d309b6 0x2d416c8fa104d2 0x12442880930166) (w 0x1dc442a8031109a 0x245c79e885d104e 0x10442f85b11036 0x3c44014864910a6)) (q (w 0xc6013885906b2 0x19a43ae8f3910a1 0x34fc397846b0c22 0x1d641088c730182) (w 0x206c48b8f3d104e 0x20744758ceb0b62 0x208c405804110be 0x214201dc0270c92))) (q (q (w 0x18442bf84290e7e 0x20b41ad8db90cc2 0x31407c8b031916 0x329401d80ed038e) (w 0xc467585031746 0x23ac4a0885d1e7a 0x206c48b87e3103a 0x3c4432488231016)) (q (w 0x10442f85b106b2 0xa442c802710a6 0x3d8c51482e68063 0xc47aa86631dce) (w 0x206c48b881d11ea 0x16c41ac8f110c92 0x9c429804110be 0x212018c02910b2)))))) (q (q (q (q (q (w 0x122c04783591e22 0xc4013802910b2 0x1d8c03a83228053 0x32c6d78b2f07da) (w 0xa241698d4d10ba 0x215c32084130422 0x245c41386f30eb2 0x217c788864b1036)) (q (w 0xc623580270082 0xc4428879901a5 0x9c6b3882706b2 0x40044b0403b8052) (w 0x1a9426984db1b72 0x3ea421540759606 0x1984308866905ee 0x245c40e894100ea))) (q (q (w 0x3c44411880b1036 0x7ec261826906b2 0xb647a382a710ba 0xa46b388270ee2) (w 0xbba03ac02710b2 0x1d9c61c829b038e 0x1ac0378033181e 0x3ec07a817b02ea)) (q (w 0xa9c03a80b1046a 0x9a47a384c3054a 0x2134087885105b2 0x21740ed81fb0076) (w 0x21641ac8f110c8e 0x359c41387250ee2 0x10442f88570052 0x15c4284033804e)))) (q (q (q (w 0x214c01983590062 0xc642c80270052 0x3f7c0788cfd092d 0x104c0448a9f10aa) (w 0xee320885908d6 0x16dc07b8b8912c1 0xbc4398884b0f4a 0x84c2494057804e)) (q (w 0x245c571871109b6 0x1e92035c663004e 0x1ac16f82e701ee 0x3ebc3ef838b0846) (w 0x9c47a86631452 0x14c1ea879680d7 0x3fc118873b0ebe 0x2c0c02b806b0556))) (q (q (w 0x206c48b88270de6 0x198c51488250f1e 0x3344a088f51c9e 0x21440138d67103a) (w 0xcc018884d0076 0x3c44429804110be 0x359c40e885906b2 0xc642b8029004e)) (q (w 0xd64115803f1099 0x1c1442e88590052 0x3eea019c0270062 0x40347e48109045e) (w 0x1c1442e803304a2 0x21641ac8f110062 0x23bc41387250ee2 0xa40138d671036))))) (q (q (q (q (w 0x145c09f87308063 0x3e8416c884b04d2 0x16c46c38f3d07ce 0x3c44429804110be) (w 0x209c3b8885906b2 0x208c405881b122e 0x9c01880291ace 0xa4245808e8053)) (q (w 0xce0188859004e 0xc401980850051 0x9c42c83591e22 0x822018c0b70053) (w 0x2e54647860d0cea 0x12ec59780bd18d6 0xd6442986d51d0a 0x1b5435a82988067))) (q (q (w 0x3d2c6e580228077 0x15e091809080a7 0x2fa40b484db00a5 0xac44840538556) (w 0x47af8a0e8057 0x1c5407f870d0242 0x33ec42e82f10cc6 0x4343ac86f31b42)) (q (w 0x19344b688271036 0x10442f88570052 0x1ae426802710a6 0x253441381ad0685) (w 0x217203ac0270c96 0x62a042c10d1b42 0xa1c09c810d0356 0x191c1288a0f12b6)))) (q (q (q (w 0x209c37987590052 0x9c020885f0c96 0x2dec4ca851a8113 0x215479483010c2a) (w 0x397c01888510076 0x23ac4a083590daa 0xd44013864b103a 0x217a048c02902b2)) (q (w 0x24e0138041015a 0x2134049809110b9 0x9c42b864b0112 0x3c20d8a008113) (w 0x10440968ab30346 0x1b4049885d1b42 0xe8c2b6864d00d6 0xd6404486970a0e))) (q (q (w 0x214c3208029004e 0x21442a406b90ae 0x23d47d8823d1846 0xa4413881d0de6) (w 0x215c035864d055a 0x9c429804110be 0x2c471e885280d7 0xee4733406b80d6)) (q (w 0x1b5426188550602 0xd6403588510076 0x214c42b86410052 0x1ac056885c80d7) (w 0x214c020885f0c96 0xcc01d406b804e 0x193416c853110ba 0x10442f806b0d2e))))))) (q (q (q (q (q (q (w 0xa41ac802710a6 0x15b414f403390ae 0x198c48b8be71d36 0x1c1459e885c8077) (w 0xcc326881b122e 0x25c4019406b804e 0x25c02b406d804e 0x15e2e4863b02b2)) (q (w 0x217c02b806d1099 0x110c382885d00d6 0xd6401388570066 0xc442e40338052) (w 0x2fa4080873c80af 0x21dc372872b1ed2 0x184404c83650666 0xe945bd81c70c32))) (q (q (w 0xa9415d8f39179a 0x15fc63b869d035e 0x80c37a83011bfa 0x44c26188550a06) (w 0x217402b88510daa 0x217c01485e506b2 0x1bcc4cb88530082 0x20744758941104e)) (q (w 0x1e3c40d89170fc6 0xcc2b0864b104a 0x14c04f4057804e 0x206c48b842105b2) (w 0x298c1578ad7074a 0x23d4020885f0cc6 0x14e013864b103a 0xc046fe8bdb035d)))) (q (q (q (w 0xe2c75e88370a06 0x298c1d2805310a2 0xc6433182af15ae 0x23d43f1891700ae) (w 0x192c40e881b11d6 0xcc2b080290bca 0x9c429804110be 0x1ae281831a80af)) (q (w 0x2e12018c03110a5 0x44c42a811b0602 0xa41ac803110a2 0x2074475805710a6) (w 0x9c01985610c96 0x198c16c88f68063 0x1dc447a803110ba 0x15c3258827103a))) (q (q (w 0x1584429804110be 0x2442018c0270066 0x46430786111ae6 0x77c0688deb06de) (w 0x1bcc1088ad900ea 0x23bc40e88f5104e 0x1584327881b0fc6 0x18202bc2b3004e)) (q (w 0x646e082531642 0x84456c83b512d6 0x209c3798759012a 0x193c40d87e311de) (w 0x6615780270ac2 0x2540b38f33025d 0x206c477881d11ea 0xabc01385610c9e))))) (q (q (q (q (w 0xe542d7882880c3 0x14ac26684df1e36 0x1aea036c6cf00e2 0x2c8c2d781391a5a) (w 0x32c03688551a46 0x18fc367872901b6 0x213404b806110be 0x25404780290032)) (q (w 0x193c40d87e311de 0x9c01985610062 0x15c363836e8033 0x209c379832f0422) (w 0x206c477881d11ea 0x15e01385610c9e 0x236442a86111f31 0x14ac39484cd00da))) (q (q (w 0x1b3c02b884d012e 0x640d2806110be 0x23c47a88ef0fc6 0x193c04a881d1036) (w 0x9c01985610062 0x397c01640198052 0x141c6d08595197e 0x38f2016c6d5014e)) (q (w 0xd9c42884bb1d3e 0xa436a802d10aa 0x15e4325881d11d6 0xb642e80270032) (w 0x179415782d90e4d 0xb400c85790052 0x9c020885f10ae 0x1a9426689a0805b)))) (q (q (q (w 0x130c647866105b2 0x21446f988550b2a 0x20744758029016e 0x192c016881b122e) (w 0x9c020885f0af2 0xc6429885d0032 0x21446f9838b1161 0x298c56b83a500a6)) (q (w 0xa42f282af0632 0x245c40e88f511d6 0x642bc864b1036 0x217c0188663005a) (w 0xb601388530082 0x1dc40fa82ad1bad 0x10442f864b104e 0xb4013857910a6))) (q (q (w 0xe9401d402d8032 0x3c5456b815d059a 0x2e2018c9170e4e 0x2be41f880ef007a) (w 0x38cc7da40338d9e 0xbec25180b1012e 0x1f24533823d109a 0xcc42a81151a06)) (q (w 0x110c01483590d9e 0x209c3798851103a 0x23c15788570c9e 0x9c00c8579012a) (w 0x83c70e403b805a 0xdbc163884d0616 0x198c39381310062 0xabc0ed803b10be)))))) (q (q (q (q (q (w 0xa42f2864710ae 0x1dc404a808f1036 0x23d441386f30e4a 0x193c412878f103a) (w 0x9c00c8579005a 0x15e448287768063 0x3cb4184403b804e 0x59c482803b022a)) (q (w 0x209c37980951e66 0x206c48b87e311de 0x15e432788250f1e 0x27c201dc32f004e) (w 0x2545f3830f0d42 0x1f8c477881d11ea 0x193c412878f1036 0x1cc43be832f004e))) (q (q (w 0x1fdc4a5808c807b 0x42c6d88197182a 0x23d404a80231e96 0x206c3f188ef103a) (w 0x15e432788250f1e 0x2ac2011c32f004e 0x1ac3bb4053865e 0x3ccc0b389050076)) (q (w 0x206c47780950cc6 0x15e432788250f1e 0xbe201dc32f004e 0x1dd202bc1ef0a82) (w 0x42c401868b0b8a 0x8c01e8731070e 0x206c3f1881d11ea 0x15e432788250f1e)))) (q (q (q (w 0x8e01d832f004e 0x2c8c79183051e0d 0x209c379802313fe 0x206c3f1881d11d6) (w 0x8e01385790c9e 0x8c387861904ad 0xc419782af00ae 0x23c3b886f30fc6)) (q (w 0x193c04a88271036 0x179400c8579005a 0x3a00cc0270052 0x1ef2011c2852012) (w 0x892014c06707fe 0x13343b2402d9546 0xb4c507841f0272 0x206c48b88270eb2))) (q (q (w 0x4fc16b8a568063 0x22b201dc5630b7a 0x10fc013403d800a 0x162c5f04057903a) (w 0xb9c5434061945e 0x3d8c47a89171452 0x3d94325881d1036 0x198c01385b10ab6)) (q (w 0x137c188839480d7 0x31747ef406d8102 0xb2038c3ef117a 0x29e40ee402d868a) (w 0x7fa03ace2f0a0e 0x213c42b808580ce 0x2aba044c8590032 0x369c25384a501ce))))) (q (q (q (q (w 0x155418d8ad70c96 0x214433180890a06 0x6442782d9003e 0x226013804110be) (w 0x19c0b1829100f9 0x22442a807d88e2 0xabc00c884f10b2 0x841ca408990a6)) (q (w 0x2de426182bb0766 0x11c407181b50daa 0x22442e8019109e 0x3dfa010c85310b2) (w 0x32c22282e5130e 0x2a8c4a38a9f109a 0x37843de80650836 0x10442f88c3068a))) (q (q (w 0x11c401085e5004e 0x2264298019109e 0x3e84046c4cd102d 0x217440d84c3122e) (w 0x215c771806b0c96 0x217c00c884f0112 0x179401388530082 0x2cec3e640218042)) (q (w 0x22623b80651b3e 0x1bc033813703cd 0x3f7c24680a501e6 0x25c1138fd104f6) (w 0x2084426864302b2 0xfbc044800b001a 0x110c00c884f0006 0x8406a885d004e)))) (q (q (q (w 0x14367809a8017 0x213c013800b10be 0x3a64047400b8032 0x18ac013800d8036) (w 0x6442784430006 0x31740364067804e 0xfbc033885f00e2 0xc1fe8477019e)) (q (w 0x213c0108443004e 0x2e00588570032 0x160410c80b1020d 0x35ec0324067855e) (w 0x241c6f080b1070a 0x19c42a831510c2 0xc23b800b10b2 0x23c00c884f0886))) (q (q (w 0x84325881d0036 0x1b67718067804e 0x378425c88650045 0x141c18a886113ce) (w 0x110c00180cf08ee 0x6442780270042 0x844c380668043 0x9a010c0270016)) (q (w 0x2e005802100da 0x142010cc99011d 0x192c413881d0de6 0x61a011c0270ade) (w 0x39c1d284a509b6 0x1f7c56b8ae30176 0x215c2b182d90c96 0xabc01188550072)))))))) (q (q (q (q (w 0x213c00f88510016 0x9c020885f0032 0x213c23889aa8047 0x8c42e86d50032) (w 0x64427885907fa 0x15d402b864a8047 0x215a028c0270016 0x14442a802d00d6)) (q (w 0x217c2f28019109e 0x8ea028c0270082 0x45426182d9011a 0x206c48b881d11d6) (w 0x217c00585750c96 0x14442e80270082 0x11c400f88510046 0x164a02bc019109e))) (q (q (w 0x3cf41ce82d904d2 0x16c401d87ed1b0e 0x15c42a802d10ae 0x245c405805103f6) (w 0x206c41187710fc6 0x17942ba864b104e 0x2144238800b0046 0x217c00c884f003e)) (q (w 0xc2011c0270082 0x192c1af8857068a 0x217c00588550ade 0x6442780270082) (w 0x192c7dc8826805b 0xb401c88570ac6 0x217c0058019109e 0x282016c0270082)))) (q (q (q (w 0x1bcc09280b3016a 0x2c2ba864b104e 0x106c51a4031804e 0x11c43208445044a) (w 0x296c604866c8073 0xe442b85b11996 0x1d643f1803110aa 0x15d432588271036)) (q (w 0x8c426802d10b2 0x7c238885f10a2 0x2c00c884f0082 0x7840514023804e) (w 0x11dc42980210016 0x213c01380230006 0xc5403a402d8032 0x9ac42a88611bc2))) (q (q (w 0x2c23b802d10b2 0x8c00188530042 0xc600c884f004e 0x5e4075802f00b1) (w 0x1bdc37f807b097a 0xb5461d8fbb010e 0x3f2415781030212 0x1dc42ba801b03f6)) (q (w 0x202c40d88ef0e4a 0x213c00184771046 0x207447a900b0032 0x216471088270de6) (w 0x8c4298021005a 0xcc0270016 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,117661972897913),(2,17114497145),(3,216055242866692),(5,434216),(6,69827109388375),(9,1499188),(10,1148550411634647246),(11,1148550411634417854),(12,442421),(13,8120885333),(15,14430150857),(16,8322490455),(17,1761333),(18,2040039),(19,983093),(20,127008023060520),(21,963870384137904182),(22,1974325),(24,1892405),(25,77077913371533560258297897),(26,1135039063399112893),(27,933445177074616031321751191556),(28,9372026980363983839433),(30,116556689252436),(31,38085775548876929548869673),(32,17114521721),(33,69218973125758446107918388),(34,9076816018191838306356),(35,140204444614875),(36,1139536614236266679),(37,513166747193289821668385809645735462141993),(38,7707949541787817900423826721538129),(39,77380550699847784177729733),(41,59489890029361810329076668267288404006),(45,9195020328),(47,110510113611816),(48,940942028867070225683328049229),(50,110510717607976),(52,1139537163924963430),(57,841868443768254523571012345908),(59,9335174030109762560073),(60,14362288213),(62,1085493418707722280),(63,68916741670850387210453124),(64,69521204585165703364550852),(65,139104395911220),(66,1085494518219350056),(68,8892371092153404899368),(69,9372062999814012846200),(75,105015642398841),(81,132505446154312),(83,1085494519158989007),(84,14295834771),(85,126457259892841),(87,38388006967746293205229647),(94,1139543212245573845),(95,117107988783156),(97,314473646385435442613838282814),(99,117107988676660),(100,828759099465596967),(103,139102516093015),(108,2039910),(110,968374534258720808),(111,7748194943147648823081680478036012),(114,38387896246749454301323311),(120,1031446924980052181),(142,113945095885355379990126633),(147,3800484190580992712759),(148,90718635196456),(149,125905154768936),(154,1026915284114505769),(168,140204444393673),(170,127005338427432),(171,567040618440688148629901451316),(173,127004801294376),(176,139103523487817),(182,120411020501140),(190,97317987590184),(193,101716033871912),(198,792724804889280552),(200,1031448572635545640),(205,4575067281746565644332),(212,13577312602188096708653),(216,111232981829720296198225965),(221,16979255381),(228,101717106917416),(230,136901613223976),(233,933445177628139969417761447958),(236,1139536064412590180),(241,140204444623032),(257,13134568225872584286281),(270,4888650045273899197649841059971124),(271,12282388532),(273,12013690932),(288,103916265185332),(293,828760198978109492),(294,846774597487591476),(295,846777896022474804),(305,224858516987950),(306,115460311799385593163210806),(313,1031443076219510932),(319,136903694671924),(320,42540448221151261524202161870651097289),(325,1121531561641410600),(326,38388007003780588386484328),(327,1396149423549374486),(334,8377170021390408568896684271919166),(348,139100906020916),(349,16980091054),(351,2515298598248603967193475201966124),(352,16980090932),(353,1080990367828877417),(373,8449437548705657290792),(395,8523538487),(396,1720444885033345071),(398,51510160955242453305135406470371016710),(402,5132046385739734322360229523792007),(440,8449626716382547722292),(464,14294892596),(479,9445881521649154318544),(488,8043753305820552560775),(495,959370085729984564),(506,77380661380312225428349118),(526,69288544861295081010345010651770241068),(530,12215050373),(535,4650222623863016916914412688895564434901418028),(537,572025880273846364),(542,442420),(547,9335133490566223437876),(563,1112490274037334068),(589,1697926885889466390),(597,257522661221276443965124845590),(599,14430150708),(607,1153058410315030729),(650,15237573608719084118071),(651,124826276857169123924754470),(666,14295834757),(673,136905372541112),(679,4685981958111746252841),(702,828760199582089268),(712,74659618924862195027443764),(724,139102516609076),(737,37782363340203725060161580),(748,16980295892),(764,38387896273771601955577897),(794,8449577176790337634356),(813,139104932782264),(823,1148536666665402503),(829,139104396025908),(843,125357748330601),(845,881489780646695517812570234948),(852,1112492474402897972),(864,10000318516),(878,139100570148916),(879,213858904293420),(887,8449626715836416032917),(894,120960776315027),(905,16711614590),(914,3547433),(916,140203907473598),(917,217707194990636),(923,1720444885033148487),(931,14093884496544566591535),(937,1724948482110185510),(940,3547447),(950,1085494519158644788),(951,990910679573217332),(952,3547457),(959,116556286443604),(969,113945944534685604750417968),(975,63140865378312755798626622640855826476),(981,38387933167259749374681126),(992,208915598770235),(994,140204712845525),(1000,17114800343),(1001,1026930674324283433),(1007,4686036011203349512252),(1009,3383655),(1012,3481959),(1015,38387453524891682654838822),(1021,4685968447862754172966),(1029,3481969),(1030,170430141227058),(1061,224308895670348),(1072,125908779966665),(1075,1153042465517404364),(1078,140202162692246),(1085,139104932782281),(1100,227057674674231),(1105,14228070487),(1121,127008291610825),(1136,1720444885033271351),(1141,3416421),(1143,3383639),(1146,3416445),(1147,14020966716627682312237),(1150,14093884496544566927422),(1163,3383679),(1165,1540278907021344823),(1166,69824827531319),(1171,119305065365576),(1172,14563606600),(1174,572025880273862718),(1181,314465485176778209904411656236),(1184,3416405),(1191,117112082899145),(1193,1720444884831944759),(1200,3320765255823988736044),(1209,59152937982236026147248892086602645550),(1217,623994323798635246088541937828),(1248,972894631259349140),(1249,139104932765844),(1251,136901613240372),(1252,1396185707164614694),(1254,4685981958111276490793),(1258,32644797613767974040444964),(1275,1139536614974398628),(1282,139104932765884),(1286,1711437685778645084),(1292,126459139006569),(1294,36573843389496062011432982),(1295,77380550699847784177729740),(1303,1711436586065436741),(1325,11437445226701668032534),(1334,14020088513050473963612),(1343,14295408692),(1370,279807698323500495343442067494),(1374,124826276857169123924820030),(1378,37783101318059662709833774),(1391,139104932765880),(1393,4686036011203080994878),(1424,1396163717401862163),(1428,1711437685778513980),(1429,1085486270942593160),(1436,140754200109240),(1441,1720444885033214014),(1448,8855464076159304409142),(1451,14295408774),(1462,140203907596508),(1466,3136320334185749331972),(1478,1135037413527888044),(1479,1117018059497611305),(1485,108202698242202934377373737),(1491,9335174032860353568969),(1508,113945944440104512735600681),(1519,38388006967746290453504048),(1521,13134550210374026240036),(1524,210015244501051),(1541,1720444884026351671),(1554,37783433336941040001228877),(1559,9445872508951535780027),(1571,68916741666347340694356100),(1577,65289669010057028514799751),(1580,4686036011203349512284),(1586,140204444623064),(1588,107599010100150317097787465),(1603,9335174030109695353016),(1608,206716307038281),(1612,8322211925),(1617,206716307120201),(1630,129757876101284),(1650,17114800344),(1659,554009278781251606),(1673,9445881521099398504670),(1692,1139547609218302100),(1695,1720444884832075831),(1696,9076798002144061571207),(1699,16712081623),(1702,1396185707164614678),(1715,206716306792489),(1729,1080990367828746281),(1731,13577312605488242360361),(1747,4686036011203483729982),(1748,108202661339699891323461673),(1749,12618969118932506058807),(1754,13245334270803194994789),(1768,135805055565988),(1769,140754200477909),(1776,14631444681),(1787,140204444295352),(1793,136351858475049),(1800,140204444410040),(1808,206716307120169),(1809,9298240002969432629444),(1814,140754200477897),(1822,139102651064468),(1825,13208413752811003355174),(1845,1396163716931960851),(1850,108203546837467422882717769),(1869,38386900045993434027507756),(1873,119311306784854),(1880,9408695262138332397718),(1892,418884249006489676),(1893,113945944521174806136946767),(1905,131956831363177),(1912,28715419661567709145317420),(1926,1711436585126027349),(1928,131954818097257),(1954,13577312604388730732585),(1955,1441214007326769193),(1964,1441220607819104301),(1966,1787968085936906244),(1970,4686036011203685048382),(1986,140204444393656),(1989,13577312602189103489072),(1992,206721608785961),(1996,1711436586065633325),(2004,4575301488171192819785),(2006,13429788191944442880044),(2024,1085494517682479270),(2031,14832804046),(2041,4686036006804967432262),(2042,238050106335270),(2044,13134644792563942072388),(2047,140754199961652)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753219 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x215c00c80d714b5 0x388441387590062 0x8c429802d10b2 0x344a005c0270016) (w 0x541f884e5077e 0x2c02240158d9e 0x11dc71180428033 0x8e0058507062a)) (q (w 0x11b41a3805f0701 0x9e00583150c6a 0xb606780bd10a5 0x206c24d80cb0539) (w 0x215a017c5b105a6 0x3c40178d410c82 0x38f425d846b018e 0x214c020885f0826))) (q (q (w 0x2c42c8ca3019e 0x213c0168f110063 0x21740678853004e 0x37406382ea804f) (w 0x214c013884d0392 0x9e005885d019e 0x213a016c02f0ca1 0x2c009403b803e)) (q (w 0x2f4018884c808b 0xec2bc885d0092 0x33c4294027804e 0xa2a013c02710ba) (w 0x9c42d40318016 0x2b7c1208a04804f 0x30ba01dc00b1386 0x1962024c00b0572)))) (q (q (q (w 0x2172028c00b039a 0xe82013c0270076 0x15e18b803b8016 0x218423b8de10085) (w 0x17e202cc00b062a 0xb1c08e405f8b62 0x32f401a852880cf 0x2c09580270cfe)) (q (w 0x3d640258f46806b 0x12e413877105a2 0x215a02cc059109d 0x209c3ac80151b56) (w 0x164326881b11de 0x36aa035c04110a6 0x206c47788270eb2 0x217c02088530c9a))) (q (q (w 0x56c02d818c80db 0x16ac1ef81b906e2 0x32f401a81910762 0x1ac03688570a0e) (w 0x217c02c812b0cfe 0x216c02b800b004e 0x214c0258e20806b 0x3b8c025c85f0082)) (q (w 0x213c051802310b2 0x8e013867f0a16 0x50c197806700a5 0x214c01986cf10ae) (w 0x206c3f188ef06b2 0x10401f88528067 0xcc42c885b10be 0x8c1ac85791f22))))) (q (q (q (q (w 0x216c42f8041006a 0x92a011c057004e 0x3d92019c223017e 0x2c019403585a6) (w 0x14e5628f448067 0x10f2011c0231099 0x11401140578016 0x215c02f88588047)) (q (w 0x319442f4059909a 0xc453f846680b7 0x2c011812b039a 0x1dba033c02308f2) (w 0x1884035c00b097a 0x11e401186d71ba6 0x21846f0406d8046 0x10e00583150086))) (q (q (w 0x940218d8300b1 0x9c33180670046 0x9e011847900da 0x12aa021c05b0045) (w 0x219a036c0d7065e 0x1b3453f8273097a 0x217c0058023008e 0x1b2013c0270086)) (q (w 0x249c42b80438aca 0xec3238421004e 0x21340338023004a 0x2832009c00b0026) (w 0x8e0058b2900e6 0x1eaa013c55f00bd 0x16c401381430abe 0x4c0ab824e8077)))) (q (q (q (w 0x50c28b40478016 0x734023405f85a6 0x214a023c00b0256 0x18c00740679932) (w 0x4c428405d80ba 0x1be005824a80c7 0x93a038c00b0499 0x2c53f40738016)) (q (w 0x1ee00580be80eb 0x88a043c00b0481 0x2c08f408d8016 0x246005821e811f) (w 0x271a049c00b0581 0x2c7ff40958016 0x26e005857c8133 0x19ea04ec00b0335))) (q (q (w 0x2c354409f8016 0x28e00585908143 0x12ba052c00b0db9 0x2c10e40ad8016) (w 0x2ce00584468163 0x1db205ac00b04fd 0x2c2d440b78016 0x2ee00586c08173)) (q (w 0x73205ec00b0321 0x2c09540bf8016 0x20e00580828183 0x4a201bc00b006d) (w 0x2c0e440c58016 0x216404f885c8017 0x8c253879e813f 0x1dc44a088f511ee)))))) (q (q (q (q (q (w 0x209c40e85bd0b76 0x142c4278c91125a 0x4c002885f0cc6 0x217c06082d300fa) (w 0x4c6a3885b000a 0x28a011c063013e 0x1b5c05f80511672 0x8c429801b10b6)) (q (w 0x8e03180130182 0x10ba03ec7531685 0x1cdc47b8619042e 0x2f2416989c90632) (w 0x1d643b886630286 0x245c40e88f5104e 0x217c2b1864b1036 0x142c6a3885b000a))) (q (q (w 0x8c031809f0026 0x217c169807c818f 0x6c42d814319ca 0x1f4021892880fb) (w 0x8c06388530036 0x3742011c09f00c6 0x2162021c0a11306 0x71c0d140238046)) (q (w 0x17340d140198032 0x215c00980b70162 0x165436a88530092 0x2582024c85d1932) (w 0x1f041ca84a70032 0x165c1e48a0d1e1a 0x2c447b88e10afe 0x16bc3b888f5122e)))) (q (q (q (w 0x24b4413881d1036 0x141c00982d30c9a 0x19040538663016e 0x5400d885f10a6) (w 0x12442b802510b6 0x5642c802300c6 0x6633484830d49 0x22a011c0bf0a85)) (q (w 0x11cc01840498d3e 0x54426407d8c6e 0x6c47c582be802b 0x20146c385f30cd2) (w 0x16c44e680270ed2 0x15dc0fd82d300be 0x2fa4082828e8117 0x215c771802c813f))) (q (q (w 0xb600a85e508e2 0x1fcc2f88fad0851 0x258436f83e705fa 0x1844334832b028e) (w 0x6c447e8abd0a2e 0x2504413877105a6 0x302c411880b103a 0x192c40d89170b62)) (q (w 0xb4161850b109e 0x215c03180150bca 0xaec1078070805b 0x152409c81551392) (w 0x209c01b87590b5e 0xc8478880110c96 0x2f437789f705f6 0xb428386410072))))) (q (q (q (q (w 0x1a7c00a85e50026 0x46031885d0182 0x4442d80bf0cb5 0xd442b401190ba) (w 0x1f442d80150022 0x6942dc85c2805b 0xa3421987df1d96 0xec42d585730c9e)) (q (w 0x2144427885b0afe 0x141c01c80bd0a4e 0x4433f8663005a 0x1a7c00a85e50026) (w 0x215a008c07d0182 0x15d4325881b00be 0x216a016c011002a 0x142c045884f10f6))) (q (q (w 0x215c42e8011002a 0xe4427402d805a 0xde00a85e50d3e 0x2dd421480191f51) (w 0x2740d483e706c6 0x1a9a00cc5b90b6e 0x245c169849b020a 0x6442840399036)) (q (w 0x5d40bd814100aa 0xe42dc809d035a 0x245c4058f47013e 0x1dc43ac87251282) (w 0x209c40e881b1046 0x7ec16980131ace 0xdc00880150aea 0xb4012885b005a)))) (q (q (q (w 0x3d142c3884a8033 0x202c7a38263009a 0x16e4266877111ea 0x2b8c413881d1046) (w 0x15d47108da70db2 0x19fc34f85e50c8e 0x5400c801105a6 0x198c0138856805b)) (q (w 0x4600880150032 0xb4008802510b5 0x4c00188948023 0x260a001c01100f2) (w 0x187c6e880a10da6 0x11f405f80310cbe 0x30400988951156 0xc430f80428033))) (q (q (w 0x6ec42d80c1017e 0x444298929109e 0x542f280030032 0x4c00880488033) (w 0x7b4064402d8006 0x4c01d877e806f 0x9c06c802c8073 0x6401c80670cc6)) (q (w 0xe0088003002a 0x4442980131145 0xdc3f7401990b6 0x215c2d88bdf05a6) (w 0x144369885d0156 0x2fc02380a3054a 0x4c0608019004a 0x9e0018359002a))))))) (q (q (q (q (q (q (w 0x142c42e808b00d1 0xc0138019004a 0x4600980150022 0x942bb85e500b1) (w 0x9c00c86630006 0x22aa001c011002a 0x1442f4011807a 0x216c00180130033)) (q (w 0x4c05f87128027 0x6442d40278006 0xe001885e8033 0x1b2016c0130fa2) (w 0x38b442b884f0156 0x214c00186cd0c66 0x4c0128027002a 0xe022884d005a))) (q (q (w 0x2ec00780c500e5 0x21542a788568027 0x50c3fd40158006 0x11401540278b62) (w 0xb6022888c8057 0x1a6201bc09b0269 0x321c30e8087064a 0x2d5c42c86d1174e)) (q (w 0x8442d40398006 0x22fc0ec88c08077 0xc42a403d8006 0x11e05f865e8087) (w 0x2162024c55500c1 0x146429885d0106 0x74c12d804901bd 0x23ac4138759020a)))) (q (q (q (w 0x198c40e88f51f32 0x206c48b88e105a6 0x144024c0430c96 0x21450c405180ae) (w 0x216442980510d2e 0x15bc02840558006 0x216a028c04300aa 0x14442988591a8e)) (q (w 0x129c056885080a3 0x213202ac58b18b2 0x144010800b0092 0xd040c18b2a8017) (w 0x22437e8fdf1fa2 0x2c34b8a1908ee 0xc028801b10a2 0x12622182648017))) (q (q (w 0x181a006c00d00a1 0x2e342e58fd102fa 0x1bf4019809b1fbe 0x11dc044808d00f6) (w 0x1a5c50c867f07fa 0xc00d802110a2 0x216c028800b001a 0x6e18b80508017)) (q (w 0x10c005856f0019 0x2c00d888e8017 0xdc037400b808a 0x49c426400d8006) (w 0x10c42b8851109e 0x11e4011802500a2 0x2c36b8099008e 0x11e401c8d388043))))) (q (q (q (q (w 0x198c2d785f88047 0x253c011885d143e 0x25442b86210ab2 0x10c2a183fd097e) (w 0x8400586d7004a 0xc6449d40238006 0x31a447b89c911c2 0x23ac47a88430cc6)) (q (w 0x1fa442e87710eb2 0xb4c03b87eb0fca 0x21342818da90286 0x8c427857110ae) (w 0x9402884430086 0x13a011c0210016 0xe3c2fc80810b5e 0x32642ac82810cc6))) (q (q (w 0x25442888570bb2 0x1a7c2a1847d07fa 0x9402884430086 0xc010800b0dae) (w 0xde00181608067 0x2724634893b11c1 0x23ac47a884311ee 0x1f943f487710eb2)) (q (w 0x36a40a180e50fd6 0x15c4028877f0a06 0x247416980430cc6 0x191c019884f00a2) (w 0x217442680210016 0x8c019884f006e 0x262010c0510886 0x2e010800b0dae)))) (q (q (q (w 0x2e005801b0059 0xc00585e50165 0xbc01488568037 0x213423885670c96) (w 0x2c429885510b6 0x311a010ce030006 0x214c004834708e2 0x294049801300ca)) (q (w 0x2a004c00310ba 0xbec34d4013804e 0x174266837d12a6 0x206c27b88eb122e) (w 0x230c3258de1103a 0x215442d8471068a 0x2134009885710a6 0x840528009171e))) (q (q (w 0x6c00580930986 0x25ca004c00310ba 0x4146a68617042e 0x34fc4a985b709a6) (w 0x245c180869b0e8e 0x206c428875911d6 0x24c2618827103a 0x213c2b3864b015a)) (q (w 0x214c42a885b109a 0x2416c885d0016 0x192c42d40098006 0xaa41588ef08027) (w 0x15457185b90b6e 0x159c62c828d0fbe 0x214c42a885b0b02 0x2c004884d05a6)))))) (q (q (q (q (q (w 0xc2004c0450006 0x94005884d002a 0x2442984730c6e 0x244298473016a) (w 0x1b7c384808e8013 0x192c44c881a8037 0x110c01e800b0ace 0x110c01586470012)) (q (w 0x418e40218012 0x2f8c28d801b0c2e 0x1d6447588f5145e 0x209c40e85b91d36) (w 0x369c57182a90562 0x159c62c87df0c96 0xd433180090b02 0x10c16980210016))) (q (q (w 0xaa402680528003 0x1dc447a880b1e8e 0x1e4c2dc84cd099e 0x2b8c413881d1046) (w 0x15d471081fb1b4e 0x1b6400482d30002 0x8433f800b0bca 0x122000c69f0c8e)) (q (w 0x2d44325881b122e 0x2c2f280090002 0x227a000c0450006 0x179405f81610166) (w 0x2c00080090886 0x1a00dc0b90006 0x3fe428e87a1003a 0x1d6447583e91642)))) (q (q (q (w 0x30c423883f184a 0x160433182d31a7e 0x39d428185b1015e 0x2c7f983391b6a) (w 0x10c42680078012 0x216a00dc01b10ba 0x154c00d401d8002 0x10c005801d01b2)) (q (w 0x223c18b80088037 0x188432e40018002 0x1a010c47900d6 0x5404a40078aa6) (w 0x74010800b004a 0x326442840158036 0x2474453401b8012 0x215a004c0030012))) (q (q (w 0x6c0058009000e 0x400a884d004a 0x10442f4001808a 0x217a003c00110a6) (w 0xf4400740098002 0x5b44e0853500ca 0x1423b80750152 0x2db442c400b8012)) (q (w 0x13446348ec914da 0x33dc30b84cd09ae 0x35c168880d143a 0x2154067885d0842) (w 0x160018005097a 0x20743ac88eb11ea 0x1a5c4278013104e 0xc0058009000e))))) (q (q (q (q (w 0x2e022885b109a 0x2c05f8f8510a1 0x3844033400f8012 0x22009c00b017e) (w 0x5600580bf1bee 0x23bc429832f1235 0x213c10187d71c22 0x3c0098581002a)) (q (w 0x213442b885510b2 0x2fc012800903c6 0x2e02280030016 0x14d4701862f0019) (w 0x2c23b807500d6 0x382006c47718ca 0xe54758831118a6 0x14ec26f8139064e))) (q (q (w 0x1bf427a85031c86 0xfd47ef88570b5e 0x24404b8729002e 0x192c40d87e3001a) (w 0x214c42d803b0ade 0x11dc1fe86cf18ca 0x213c42a8859003e 0x2144001800b0012)) (q (w 0x2d5c212807e801b 0x3a8c209886d0cde 0x3e001800710a6 0x1d641ac87d30009) (w 0x207447a88eb104e 0x2134001800b1ace 0x1faa002c359001e 0x4e0a18da91fea)))) (q (q (q (w 0x213442d802510ae 0x2144007800510aa 0x2c00683590012 0x374a002c0450006) (w 0x22ea006c6330d9a 0x2e3c2b5855f004a 0x2132001c0030016 0x33c003400f8096)) (q (w 0x2174001800e802b 0x114000800b002a 0x54442d400f800a 0x2144007884f0012) (w 0xdc3e28008801f 0x2b445a401590ba 0x1e0008011000e 0x4005803f0029))) (q (q (w 0x14003885b109a 0x1140008011001e 0x21440068008800b 0x1e2108005800a) (w 0x1e00380010031 0x39ac0bc8f5d1735 0x1cac3a8871f0fca 0x27540888117083a)) (q (w 0x50c55a85b50b66 0x2c00185810a06 0x14544174003800a 0x101c28180030f82) (w 0x14005858103f6 0x1c3e880088007 0xe00188588013 0x16a006c00910a5)))))))) (q (w 0x6000800708fa 0x213a005c0130015 0x34021800b0002 0x3400180668003) (w 0x1400080430012 0x15c003802510ae 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h44 h58 h59 h64 h76 h79 h116 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u14 := (R u32 (R u16 (R u15 Z780 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z785 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z787 15) 16) 32)
  have u72 := (R (R (R Z3895 u8 8) u12 12) u76 76)
  have u78 := (R (R (R Z3918 u12 12) u14 14) u76 76)
  have u112 := (R (R (R Z3931 u12 12) u48 48) u76 76)
  have good : Claims4 f s2753219 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1215,(R u72 Z2056 72),Z2900⟩,⟨⟨(R u72 Z391 72),Z4049,(R u72 Z391 72),(R u72 Z391 72)⟩,Z1429,Z2276,Z3166⟩,⟨(R u16 (R u15 Z728 15) 16),Z1726,Z2488,Z3415⟩,⟨Z1020,(R Z1868 u116 116),Z2764,Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1268 121),Z2117,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z440 65),Z4112,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1493 85),Z2325,(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z906 u17 17),(R Z1760 u97 97),(R Z2567 u58 58),Z3510⟩,⟨(R u85 Z1066 85),(R u37 Z1911 37),Z2796,Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1326,(R Z2169 u122 122),(R u121 Z3039 121)⟩,⟨⟨(R u78 Z502 78),Z4146,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u78 Z1545 78),(R u112 (R u78 Z2370 78) 112),Z3262⟩,⟨Z944,Z1797,(R Z2619 u59 59),Z3560⟩,⟨(R u85 Z1111 85),(R u37 Z1961 37),(R Z2827 u53 53),Z3745⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4017,(R u72 Z179 72),(R u72 Z179 72)⟩,(R Z1367 u59 59),Z2218,Z3105⟩,⟨(R (R Z560 u76 76) u79 79),(R u15 Z1570 15),(R u112 Z2413 112),Z3321⟩,⟨Z981,Z1825,Z2655,Z3596⟩,⟨(R u85 Z1159 85),Z2009,(R Z2856 u117 117),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u72 Z1224 72),(R u57 Z2070 57),Z2909⟩,⟨⟨(R u72 Z402 72),Z4057,(R u72 Z402 72),(R u72 Z402 72)⟩,(R (R Z1445 u76 76) u96 96),(R u37 Z2287 37),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u16 (R u15 Z734 15) 16),Z1732,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3488⟩,⟨Z1036,(R u37 Z1875 37),Z2768,Z3653⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z1280 121),(R (R Z2138 u44 44) u58 58),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z447 65),Z4117,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1504 32),(R (R Z2351 u14 14) u48 48),Z3239⟩,⟨Z923,Z1770,(R (R Z2591 u116 116) u122 122),Z3519⟩,⟨(R u21 Z1078 21),(R u101 Z1932 101),(R Z2802 u117 117),Z3710⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3922 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1337 u122 122),(R (R Z2191 u44 44) u59 59),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z509 u76 76),Z4152,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u32 Z1554 32),(R u78 Z2374 78),(R u112 Z3293 112)⟩,⟨Z956,Z1801,(R Z2642 u116 116),Z3568⟩,⟨(R u21 Z1130 21),(R u37 Z1972 37),Z2837,Z3756⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4027,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1373,Z2222,(R u57 Z3117 57)⟩,⟨(R u78 Z654 78),Z1592,Z2425,Z3328⟩,⟨(R Z988 u81 81),(R Z1842 u44 44),Z2659,Z3614⟩,⟨(R u85 Z1170 85),(R (R Z2033 u8 8) u48 48),Z2863,Z3789⟩⟩⟩,⟨⟨⟨⟨Z35,Z3833,Z35,Z35⟩,(R u57 Z1239 57),(R u57 Z2083 57),(R u57 Z2924 57)⟩,⟨⟨Z406,Z4063,Z406,Z406⟩,(R u21 Z1458 21),(R u101 Z2307 101),Z3193⟩,⟨Z896,Z1749,Z2547,Z3495⟩,⟨(R Z1040 u116 116),(R u101 Z1891 101),(R Z2777 u53 53),Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1294,(R (R Z2143 u44 44) u58 58),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z459,Z4126,Z459,Z459⟩,(R u32 Z1515 32),(R u112 (R u78 Z2359 78) 112),Z3246⟩,⟨Z929,Z1774,Z2600,Z3525⟩,⟨(R u21 Z1085 21),(R u101 Z1937 101),Z2811,Z3716⟩⟩,⟨⟨⟨Z141,(R (R Z3929 u12 12) u76 76),Z141,Z141⟩,Z1341,(R Z2196 u59 59),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z528,Z4164,Z528,Z528⟩,(R u32 (R u15 Z1559 15) 32),(R u15 Z2395 15),Z3301⟩,⟨Z967,(R Z1813 u97 97),Z2646,Z3574⟩,⟨(R u21 Z1141 21),(R u101 Z1986 101),Z2841,Z3769⟩⟩,⟨⟨⟨(R u78 (R u72 Z288 72) 78),Z4033,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,Z1388,(R u112 Z2254 112),(R u121 Z3132 121)⟩,⟨(R (R u78 Z718 78) u80 80),(R u32 Z1608 32),(R u112 Z2475 112),Z3337⟩,⟨Z1001,Z1846,Z2663,Z3619⟩,⟨Z1189,(R u112 Z2045 112),(R Z2880 u64 64),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 Z1251 57),(R u121 Z2102 121),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z415 1),Z4106,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1482 85),(R u101 Z2316 101),(R Z3207 u122 122)⟩,⟨Z900,Z1754,Z2560,Z3505⟩,⟨(R u21 Z1050 21),(R u37 Z1906 37),Z2792,Z3668⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1311 u28 28) u58 58),(R Z2164 u122 122),(R u121 Z3029 121)⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4132,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,Z1533,(R u112 Z2366 112),Z3258⟩,⟨Z936,Z1785,Z2613,Z3543⟩,⟨(R u85 Z1106 85),Z1957,Z2815,Z3722⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z3936 u12 12) u76 76),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,(R (R Z1363 u28 28) u59 59),Z2205,(R (R Z3100 u116 116) u122 122)⟩,⟨Z532,(R u32 (R u15 Z1563 15) 32),(R u15 Z2401 15),(R Z3312 u96 96)⟩,⟨Z971,Z1818,Z2651,Z3579⟩,⟨Z1154,(R u101 Z1997 101),Z2851,Z3776⟩⟩,⟨⟨⟨(R u72 Z332 72),Z4043,(R u72 Z332 72),(R u72 Z332 72)⟩,Z1392,(R u112 Z2261 112),(R u121 Z3144 121)⟩,⟨(R u78 Z722 78),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u112 (R Z2484 u80 80) 112),Z3352⟩,⟨(R Z1014 u28 28),Z1859,Z2667,Z3637⟩,⟨(R u32 Z1197 32),(R u112 Z2051 112),Z2887,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u72 Z1218 72),(R u112 (R u72 Z2057 72) 112),(R Z2906 u116 116)⟩,⟨⟨(R u72 Z395 72),Z4053,(R u72 Z395 72),(R u72 Z395 72)⟩,Z1435,(R u37 Z2278 37),Z3168⟩,⟨(R u16 (R u15 Z730 15) 16),Z1727,(R u57 Z2490 57),Z3417⟩,⟨Z1023,(R Z1869 u116 116),Z2765,Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1271 121),Z2124,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z441 65),Z4113,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1496,Z2329,(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z908 u17 17),(R Z1761 u97 97),Z2586,Z3512⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1912 37),Z2797,Z3696⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1328,Z2170,(R u121 Z3040 121)⟩,⟨⟨(R u78 Z503 78),Z4147,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u78 Z1546 78),(R u112 (R u78 Z2371 78) 112),Z3263⟩,⟨Z945,Z1798,Z2636,Z3563⟩,⟨(R u85 Z1112 85),(R u37 Z1969 37),(R Z2829 u53 53),Z3746⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4018,(R u72 Z180 72),(R u72 Z180 72)⟩,Z1369,Z2219,(R u57 Z3106 57)⟩,⟨(R (R Z561 u76 76) u79 79),Z1571,(R u112 Z2414 112),Z3322⟩,⟨Z982,Z1831,Z2656,Z3602⟩,⟨(R u85 Z1166 85),Z2011,(R Z2858 u117 117),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u72 Z1227 72),(R u57 Z2074 57),(R Z2910 u116 116)⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4058,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,(R (R Z1446 u76 76) u96 96),(R u37 Z2290 37),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u15 Z736 15),(R Z1734 u33 33),Z2541,Z3489⟩,⟨(R Z1037 u116 116),(R u37 Z1879 37),Z2770,Z3654⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1282 u81 81),(R (R Z2140 u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z449 65),Z4121,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1507,(R (R Z2353 u14 14) u48 48),Z3241⟩,⟨Z924,Z1771,(R Z2592 u122 122),Z3521⟩,⟨(R u21 Z1080 21),(R u101 Z1933 101),(R Z2803 u117 117),Z3712⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3923 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1338 u122 122),(R (R Z2193 u44 44) u59 59),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,(R u32 (R u15 Z1556 15) 32),(R u78 Z2375 78),Z3295⟩,⟨(R Z957 u17 17),Z1808,(R Z2643 u116 116),Z3569⟩,⟨(R u21 Z1131 21),(R u37 Z1974 37),Z2838,Z3763⟩⟩,⟨⟨⟨(R u78 (R u72 Z284 72) 78),Z4030,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,Z1375,(R u112 Z2250 112),(R u57 Z3118 57)⟩,⟨(R (R Z670 u69 69) u79 79),Z1597,(R u112 Z2462 112),Z3331⟩,⟨Z989,(R Z1843 u44 44),Z2660,Z3615⟩,⟨(R u85 Z1171 85),(R (R Z2035 u8 8) u48 48),Z2866,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3835,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 Z1242 57),(R u121 Z2093 121),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z408 1),Z4064,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1470,(R u101 Z2310 101),Z3204⟩,⟨Z897,Z1750,Z2548,Z3496⟩,⟨(R Z1041 u116 116),(R u101 Z1895 101),(R Z2778 u53 53),Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1296,Z2152,(R u121 Z3026 121)⟩,⟨⟨Z469,Z4129,Z469,Z469⟩,Z1518,Z2361,Z3251⟩,⟨(R Z930 u81 81),Z1775,Z2604,Z3528⟩,⟨Z1102,(R u101 Z1938 101),Z2812,Z3718⟩⟩,⟨⟨⟨Z151,(R (R Z3930 u12 12) u76 76),Z151,Z151⟩,Z1352,Z2197,Z3088⟩,⟨⟨(R u15 Z529 15),Z4165,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u32 Z1560 32),(R u15 Z2398 15),(R u112 Z3302 112)⟩,⟨Z968,(R Z1814 u97 97),Z2648,Z3575⟩,⟨(R u21 Z1142 21),(R u101 Z1987 101),Z2842,Z3773⟩⟩,⟨⟨⟨(R u78 Z291 78),Z4034,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1389,(R u112 Z2255 112),(R u121 Z3137 121)⟩,⟨(R (R u78 Z719 78) u80 80),(R u32 (R u16 Z1609 16) 32),(R u112 Z2478 112),Z3339⟩,⟨(R Z1010 u28 28),Z1848,Z2664,Z3620⟩,⟨(R u32 Z1191 32),(R u112 (R u72 Z2046 72) 112),(R Z2881 u64 64),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3858,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 Z1254 57),(R u121 Z2106 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z420 1),Z4107,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1487 85),(R u101 Z2317 101),(R Z3209 u122 122)⟩,⟨Z901,Z1755,(R Z2562 u58 58),Z3506⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1907 37),Z2793,Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1312 u28 28) u58 58),(R Z2166 u122 122),(R u121 Z3036 121)⟩,⟨⟨(R u78 Z491 78),Z4141,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u78 Z1536 78),(R u112 Z2367 112),Z3259⟩,⟨Z941,(R Z1788 u33 33),(R Z2615 u59 59),Z3547⟩,⟨(R u85 Z1107 85),Z1958,Z2823,Z3724⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z3937 u12 12) u76 76),(R u72 Z173 72),(R u72 Z173 72)⟩,(R (R Z1364 u28 28) u59 59),Z2211,(R Z3101 u122 122)⟩,⟨Z554,(R u15 Z1565 15),(R u15 Z2402 15),Z3317⟩,⟨Z972,Z1819,Z2652,Z3589⟩,⟨(R u85 Z1156 85),(R u101 Z1998 101),Z2852,Z3778⟩⟩,⟨⟨⟨(R u72 Z333 72),Z4046,(R u72 Z333 72),(R u72 Z333 72)⟩,Z1393,Z2263,(R u121 Z3150 121)⟩,⟨(R (R u78 Z723 78) u80 80),Z1712,(R u112 (R Z2485 u80 80) 112),Z3353⟩,⟨(R Z1015 u28 28),(R Z1865 u116 116),Z2669,Z3639⟩,⟨(R u32 Z1200 32),(R u112 (R u72 Z2052 72) 112),Z2888,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u72 Z1220 72),Z2064,(R Z2907 u116 116)⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4054,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,(R (R Z1441 u76 76) u96 96),(R u37 Z2284 37),Z3178⟩,⟨(R u16 (R u15 Z731 15) 16),Z1728,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3418⟩,⟨Z1026,(R Z1870 u116 116),Z2766,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1274 121),Z2126,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z443 65),Z4114,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1500,Z2335,(R (R Z3234 u59 59) u64 64)⟩,⟨Z920,(R Z1763 u97 97),(R (R Z2588 u116 116) u122 122),Z3515⟩,⟨Z1076,(R u37 Z1913 37),Z2798,Z3707⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1331,Z2181,(R u121 Z3041 121)⟩,⟨⟨(R u78 Z504 78),Z4150,(R u78 Z504 78),(R u78 Z504 78)⟩,(R Z1548 u96 96),Z2372,Z3291⟩,⟨Z946,Z1799,Z2639,Z3564⟩,⟨Z1128,(R u37 Z1970 37),(R Z2830 u53 53),Z3747⟩⟩,⟨⟨⟨Z183,Z4022,Z183,Z183⟩,Z1370,Z2220,(R u57 Z3111 57)⟩,⟨(R (R Z563 u76 76) u79 79),(R u15 Z1572 15),(R u112 Z2416 112),Z3325⟩,⟨(R Z983 u81 81),(R Z1839 u44 44),Z2657,Z3603⟩,⟨(R u85 Z1167 85),Z2017,Z2859,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1230 u96 96),(R u57 Z2076 57),(R Z2911 u116 116)⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4061,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,(R u21 Z1449 21),Z2299,(R Z3183 u58 58)⟩,⟨Z883,(R Z1735 u33 33),Z2542,Z3491⟩,⟨(R Z1038 u116 116),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2771,Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3872,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1288,(R (R Z2141 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z450 65),Z4123,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1511 32),(R u112 Z2356 112),Z3242⟩,⟨Z925,Z1772,(R (R Z2593 u116 116) u122 122),Z3522⟩,⟨(R u21 Z1081 21),(R u101 Z1934 101),(R Z2804 u117 117),Z3713⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3924 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1339 u122 122),(R (R Z2194 u44 44) u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u15 Z524 15),Z4162,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u32 Z1557 32),Z2382,(R u112 Z3296 112)⟩,⟨(R Z959 u17 17),Z1810,(R Z2644 u116 116),Z3570⟩,⟨(R u21 Z1133 21),Z1983,Z2839,Z3765⟩⟩,⟨⟨⟨(R u72 Z285 72),Z4031,(R u72 Z285 72),(R u72 Z285 72)⟩,Z1376,Z2251,(R u57 Z3124 57)⟩,⟨(R u78 Z702 78),(R (R Z1600 u79 79) u96 96),(R u112 Z2466 112),Z3333⟩,⟨Z990,(R Z1844 u44 44),Z2661,Z3616⟩,⟨Z1182,(R u112 Z2042 112),Z2869,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3837,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1245 57),(R u121 Z2096 121),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z411 1),Z4103,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1475 85),(R u101 Z2311 101),(R Z3205 u122 122)⟩,⟨Z898,Z1752,Z2551,Z3500⟩,⟨(R u21 Z1044 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2790,Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1305,Z2154,(R u121 Z3027 121)⟩,⟨⟨Z479,Z4130,Z479,Z479⟩,(R Z1525 u14 14),(R u78 Z2362 78),Z3252⟩,⟨(R Z932 u81 81),Z1782,Z2606,Z3539⟩,⟨(R u85 Z1103 85),(R u101 Z1939 101),Z2813,Z3719⟩⟩,⟨⟨⟨Z157,(R (R Z3932 u12 12) u76 76),Z157,Z157⟩,Z1353,Z2200,Z3097⟩,⟨⟨(R u15 Z530 15),Z4166,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u32 (R u15 Z1561 15) 32),Z2399,(R u112 Z3304 112)⟩,⟨Z969,(R Z1815 u97 97),Z2649,Z3577⟩,⟨(R u21 Z1143 21),(R u101 Z1995 101),Z2849,Z3774⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4038,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1390,Z2257,(R u121 Z3138 121)⟩,⟨(R (R u78 Z720 78) u80 80),(R u32 (R u16 Z1614 16) 32),(R u112 Z2482 112),Z3341⟩,⟨(R Z1011 u28 28),Z1853,Z2665,Z3632⟩,⟨(R u32 Z1193 32),(R u112 Z2048 112),(R Z2884 u64 64),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3859,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1256 u17 17),(R u121 Z2109 121),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z434 65),Z4110,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1488 85),(R u101 Z2320 101),(R Z3210 u122 122)⟩,⟨Z903,Z1757,(R Z2563 u58 58),Z3508⟩,⟨(R u85 Z1060 85),(R u37 Z1908 37),Z2794,Z3680⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1314 u28 28) u58 58),(R Z2167 u122 122),(R u121 Z3037 121)⟩,⟨⟨(R u78 Z492 78),Z4144,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u78 Z1543 78),(R u112 (R u78 Z2368 78) 112),Z3260⟩,⟨Z942,(R Z1791 u33 33),(R Z2616 u59 59),Z3557⟩,⟨(R u85 Z1108 85),(R u37 Z1959 37),Z2824,Z3733⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z3938 u12 12) u76 76),(R u72 Z174 72),(R u72 Z174 72)⟩,(R (R Z1365 u28 28) u59 59),Z2214,(R (R Z3102 u116 116) u122 122)⟩,⟨Z558,Z1566,(R u112 Z2409 112),Z3318⟩,⟨Z979,Z1821,Z2653,Z3591⟩,⟨(R u85 Z1157 85),(R u101 Z1999 101),(R Z2853 u117 117),Z3780⟩⟩,⟨⟨⟨(R u72 Z336 72),Z4047,(R u72 Z336 72),(R u72 Z336 72)⟩,Z1422,(R u112 Z2266 112),(R Z3155 u117 117)⟩,⟨(R u16 (R u15 Z725 15) 16),Z1723,(R u112 (R Z2486 u80 80) 112),Z3359⟩,⟨Z1016,Z1866,Z2670,Z3641⟩,⟨(R Z1205 u8 8),(R u112 Z2054 112),Z2893,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3827,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1221,(R u57 Z2067 57),(R Z2908 u116 116)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4055,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,(R (R Z1443 u76 76) u96 96),(R u37 Z2285 37),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u16 (R u15 Z733 15) 16),Z1729,(R u121 Z2516 121),Z3420⟩,⟨Z1032,(R u37 Z1873 37),Z2767,Z3652⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1277 121),Z2135,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z446 65),Z4116,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1501 32),Z2346,(R (R Z3236 u59 59) u64 64)⟩,⟨Z922,Z1765,(R (R Z2589 u116 116) u122 122),Z3517⟩,⟨(R u21 Z1077 21),(R u37 Z1914 37),Z2799,Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1336 u122 122),Z2188,Z3052⟩,⟨⟨Z505,Z4151,Z505,Z505⟩,Z1553,(R u78 Z2373 78),Z3292⟩,⟨Z954,Z1800,(R Z2641 u116 116),Z3566⟩,⟨Z1129,(R u37 Z1971 37),(R Z2832 u53 53),Z3749⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4026,(R u72 Z186 72),(R u72 Z186 72)⟩,Z1372,Z2221,(R u57 Z3112 57)⟩,⟨(R u78 Z651 78),(R u15 Z1573 15),Z2420,Z3327⟩,⟨(R Z985 u81 81),Z1841,Z2658,Z3613⟩,⟨(R u85 Z1168 85),Z2023,Z2862,Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3832,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1235,(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4062,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,(R u21 Z1452 21),(R u101 Z2304 101),(R (R Z3184 u58 58) u64 64)⟩,⟨Z894,(R Z1737 u33 33),Z2545,Z3493⟩,⟨(R Z1039 u116 116),(R u101 Z1889 101),(R Z2776 u53 53),Z3658⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,Z1293,(R Z2142 u58 58),(R u121 Z2944 121)⟩,⟨⟨Z455,Z4125,Z455,Z455⟩,(R u32 Z1513 32),(R u112 Z2358 112),Z3245⟩,⟨Z927,Z1773,Z2594,Z3524⟩,⟨(R u21 Z1083 21),(R u101 Z1936 101),Z2806,Z3715⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3928 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1340 u122 122),(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u15 Z525 15),Z4163,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u32 Z1558 32),Z2394,(R u112 Z3298 112)⟩,⟨(R Z962 u17 17),Z1811,(R Z2645 u116 116),Z3572⟩,⟨(R u21 Z1140 21),(R u101 Z1985 101),Z2840,Z3767⟩⟩,⟨⟨⟨(R u78 (R u72 Z287 72) 78),Z4032,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,Z1384,Z2252,(R Z3129 u53 53)⟩,⟨(R u78 Z717 78),(R (R Z1603 u79 79) u96 96),(R u112 Z2467 112),Z3335⟩,⟨Z992,Z1845,Z2662,Z3617⟩,⟨(R u32 Z1187 32),Z2043,Z2875,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3841,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1248 57),(R u121 Z2100 121),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z414 1),Z4104,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1481 85),(R u101 Z2313 101),(R Z3206 u122 122)⟩,⟨Z899,Z1753,Z2553,Z3501⟩,⟨(R u21 Z1046 21),Z1905,Z2791,Z3666⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1310 u28 28) u58 58),Z2161,(R u121 Z3028 121)⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4131,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,(R u78 Z1532 78),(R u78 Z2365 78),Z3257⟩,⟨(R Z934 u81 81),Z1784,Z2610,Z3540⟩,⟨(R u85 Z1104 85),(R u101 Z1941 101),Z2814,Z3721⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z3933 u12 12) u76 76),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,Z1358,Z2201,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R u15 Z531 15),Z4167,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u32 Z1562 32),(R u15 Z2400 15),(R u112 Z3307 112)⟩,⟨Z970,(R Z1817 u97 97),Z2650,Z3578⟩,⟨(R u21 Z1144 21),(R u101 Z1996 101),Z2850,Z3775⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4042,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1391,(R u112 Z2260 112),(R u121 Z3143 121)⟩,⟨(R (R u78 Z721 78) u80 80),(R u32 (R u16 Z1620 16) 32),(R u112 (R Z2483 u80 80) 112),Z3351⟩,⟨(R Z1013 u28 28),Z1855,Z2666,Z3635⟩,⟨Z1195,Z2049,(R Z2885 u64 64),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1265 121),(R Z2112 u97 97),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z437 65),Z4111,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1490 85),(R u101 Z2322 101),Z3211⟩,⟨(R Z904 u17 17),Z1758,(R Z2565 u58 58),Z3509⟩,⟨(R u85 Z1062 85),(R u37 Z1910 37),Z2795,Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1325,(R Z2168 u122 122),(R u121 Z3038 121)⟩,⟨⟨Z495,Z4145,Z495,Z495⟩,Z1544,(R u112 Z2369 112),Z3261⟩,⟨Z943,Z1796,(R Z2618 u59 59),Z3559⟩,⟨(R u85 Z1109 85),(R u37 Z1960 37),Z2825,Z3742⟩⟩,⟨⟨⟨Z177,(R (R Z3939 u12 12) u76 76),Z177,Z177⟩,(R (R Z1366 u28 28) u59 59),Z2217,(R (R Z3104 u116 116) u122 122)⟩,⟨(R (R Z559 u76 76) u79 79),(R u15 Z1569 15),(R u112 Z2411 112),Z3319⟩,⟨Z980,Z1822,Z2654,Z3593⟩,⟨(R u85 Z1158 85),(R u101 Z2000 101),(R Z2855 u117 117),Z3782⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),Z4048,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1424,(R Z2273 u76 76),Z3158⟩,⟨(R u16 (R u15 Z727 15) 16),Z1724,(R u112 (R Z2487 u80 80) 112),Z3412⟩,⟨Z1017,(R Z1867 u116 116),Z2753,Z3642⟩,⟨(R u72 Z1214 72),(R u112 (R u72 Z2055 72) 112),Z2894,Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

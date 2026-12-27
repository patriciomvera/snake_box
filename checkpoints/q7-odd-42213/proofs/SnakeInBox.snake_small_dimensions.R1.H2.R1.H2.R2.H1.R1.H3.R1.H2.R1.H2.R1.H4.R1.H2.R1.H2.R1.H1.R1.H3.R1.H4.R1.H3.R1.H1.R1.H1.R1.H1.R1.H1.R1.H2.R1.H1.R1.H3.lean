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
private def s2712254 : Store4 := (node (node (node (node (node (lf 57349) (lf 8254890043) (lf 13134550210374361710628) (lf 3227975)) (node (lf 1220629) (lf 47834058006599) (lf 62129722662957) (lf 3252619)) (node (lf 56627600613383) (lf 6376005711) (lf 679987) (lf 131955757547606)) (node (lf 91277957943850287122137102) (lf 16711885001) (lf 3416479) (lf 91277957943850287122137102))) (node (node (lf 11074117765) (lf 12685107381) (lf 130857454854310) (lf 3375445)) (node (lf 5838659591) (lf 127008023109831) (lf 139104127393965) (lf 3506557)) (node (lf 1035927981531652230) (lf 62127843434569) (lf 25233924200) (lf 1035927981531652230)) (node (lf 132503030849705) (lf 1567320846287716428) (lf 3309861) (lf 132503030849705))) (node (node (lf 13355901063) (lf 4228341815) (lf 62129454227529) (lf 3342685)) (node (lf 221207) (lf 128107668906121) (lf 13503584176538181550126) (lf 2031736)) (node (lf 8560118009301034123400) (lf 6107603027) (lf 1711436586065559612) (lf 8560118009301034123400)) (node (lf 33538661834773) (lf 8523604059) (lf 3211569) (lf 33538661834773))) (node (node (lf 1679501) (lf 46734412161093) (lf 132506789404841) (lf 3457383)) (node (lf 10773132750418941878276) (lf 6241787981) (lf 13577312605488510992464) (lf 139650057355316)) (node (lf 90673421238059478307602444) (lf 1540278906820018198) (lf 141304359002353) (lf 90673421238059478307602444)) (node (lf 105015777091751) (lf 140752388325592) (lf 3359035) (lf 105015777091751)))) (node (node (node (lf 1204357) (lf 12685107355) (lf 61029942616135) (lf 3457353)) (node (lf 1243039678052057092) (lf 47833655336967) (lf 68726792429613) (lf 3449251)) (node (lf 10847144907794660253702) (lf 5302181903) (lf 2040021) (lf 139653278580836)) (node (lf 11745419407) (lf 8255152219) (lf 3383707) (lf 11745419407))) (node (node (lf 2617319431) (lf 16980091053) (lf 1908841) (lf 3490133)) (node (lf 118209782145159) (lf 1035941177416278150) (lf 1957999) (lf 3408255)) (node (lf 26940786647049) (lf 14027448521) (lf 8523849851) (lf 26940786647049)) (node (lf 16174686381) (lf 14832853205) (lf 3309863) (lf 16174686381))) (node (node (lf 40134925950981) (lf 69823216672815) (lf 57731139051561) (lf 3228003)) (node (lf 778255) (lf 8560262142083443769480) (lf 140203907735759) (lf 100066832859176)) (node (lf 483375) (lf 1744981) (lf 2089087) (lf 483375)) (node (lf 1387141674136125460) (lf 8523604047) (lf 3375413) (lf 1387141674136125460))) (node (node (lf 114358739894408) (lf 55530236715013) (lf 132506789388489) (lf 3309933)) (node (lf 125905692598437) (lf 5167947789) (lf 132507192107217) (lf 125356540198966)) (node (lf 12684992677) (lf 119311441649815) (lf 17249067249) (lf 12684992677)) (node (lf 104465954168982) (lf 6913040483) (lf 3309885) (lf 104465954168982)))) (node (node (node (lf 2483101701) (lf 4094124085) (lf 61029808136231) (lf 3244363)) (node (lf 14295408773) (lf 56630687883271) (lf 139104396091621) (lf 3187075)) (node (lf 100616656707719) (lf 14027448519) (lf 2072757) (lf 136355548954736)) (node (lf 16040452239) (lf 104576584825608357357961242) (lf 3326217) (lf 16040452239))) (node (node (lf 4765048839) (lf 516155) (lf 57731273498665) (lf 3473751)) (node (lf 14698373275) (lf 57729259987013) (lf 69826572574799) (lf 1474612)) (node (lf 10920940892388331913224) (lf 132505178579145) (lf 8523833403) (lf 10920940892388331913224)) (node (lf 3959857203) (lf 16980353229) (lf 3162411) (lf 3959857203))) (node (node (lf 110512261111943) (lf 140200551833775) (lf 66527500509225) (lf 3391845)) (node (lf 29140078370853) (lf 745551) (lf 1144046262788341966) (lf 131952670539816)) (node (lf 12483674284) (lf 1531274456545771540) (lf 1720444884026638398) (lf 12483674284)) (node (lf 1499191) (lf 17114587351) (lf 3506485) (lf 1499191))) (node (node (lf 1204243) (lf 11953940565911115702276) (lf 136905372803241) (lf 3309935)) (node (lf 810742502202318980) (lf 15906513101) (lf 9445818464107209818288) (lf 117661166649416)) (node (lf 8707709976289488437388) (lf 122060287959190) (lf 3162371) (lf 8707709976289488437388)) (node (lf 136901614297269) (lf 57731139264549) (lf 3522881) (lf 136901614297269)))) (node (node (node (lf 4630814725) (lf 8389107765) (lf 13208364209916567142438) (lf 3359055)) (node (lf 3691175955) (lf 127007486189767) (lf 139104396091565) (lf 3391869)) (node (lf 127005875364007) (lf 16040714439) (lf 2039929) (lf 127005875364007)) (node (lf 3288703017) (lf 1810525) (lf 3326229) (lf 3288703017))) (node (node (lf 13355786375) (lf 8523341879) (lf 66527500755017) (lf 3178845)) (node (lf 120958896783508) (lf 12101532526851584983048) (lf 61029808201775) (lf 1753174)) (node (lf 101716705222793) (lf 1712329) (lf 68727732019293) (lf 101716705222793)) (node (lf 3959840787) (lf 16980353229) (lf 3326251) (lf 3959840787))) (node (node (lf 13490266249) (lf 516157) (lf 128108608659657) (lf 3539301)) (node (lf 55528088969221) (lf 1794255) (lf 62129856946257) (lf 100067638165556)) (node (lf 7315267629) (lf 1761367) (lf 140754603065534) (lf 7315267629)) (node (lf 1396149973036711974) (lf 1144036915530088654) (lf 3424567) (lf 1396149973036711974))) (node (node (lf 5570207763) (lf 125907571875973) (lf 9150666052578913616040) (lf 3482023)) (node (lf 25841275035655) (lf 15906480269) (lf 1007699) (lf 136352864600136)) (node (lf 7449485359) (lf 119311441764553) (lf 3252619) (lf 7449485359)) (node (lf 136351858458792) (lf 59930430971973) (lf 3293509) (lf 136351858458792))))) (node (node (node (node (lf 155655) (lf 4228341811) (lf 13134568226422339960868) (lf 3342663)) (node (lf 46732801122323) (lf 56630151028807) (lf 68727060930637) (lf 3375481)) (node (lf 56628540203047) (lf 7449747535) (lf 1666398938913718322) (lf 126459138850916)) (node (lf 11879702695) (lf 1117012018962530504) (lf 3449251) (lf 11879702695))) (node (node (lf 13221601413) (lf 16980091067) (lf 1071984270166769830) (lf 3391829)) (node (lf 5838921751) (lf 127007486173319) (lf 1080994217999302828) (lf 3539325)) (node (lf 1384489) (lf 62127843418185) (lf 25233924200) (lf 1384489)) (node (lf 16174686383) (lf 14832853205) (lf 3326245) (lf 16174686383))) (node (node (lf 13356032135) (lf 69823216705591) (lf 62129454227497) (lf 3318163)) (node (lf 516123) (lf 8560262142083443769540) (lf 140203907735783) (lf 2064508)) (node (lf 8560118009301034107016) (lf 5704933395) (lf 14020088513050138345532) (lf 8560118009301034107016)) (node (lf 29140480991253) (lf 69825364418639) (lf 3244337) (lf 29140480991253))) (node (node (lf 5301985295) (lf 55530505183301) (lf 136904835915977) (lf 3211625)) (node (lf 10773348923201055662084) (lf 7315529805) (lf 13577312605488510992432) (lf 109963377180726)) (node (lf 11879686309) (lf 1540282755446259734) (lf 17249067261) (lf 11879686309)) (node (lf 105015777091735) (lf 140752388325584) (lf 3391803) (lf 105015777091735)))) (node (node (node (lf 1204359) (lf 12819325083) (lf 57731273252903) (lf 3490121)) (node (lf 12147925139) (lf 56629748359175) (lf 13429734148748914294828) (lf 3473785)) (node (lf 10847144912193109417990) (lf 7449862223) (lf 2039989) (lf 131956831289446)) (node (lf 16040452263) (lf 6241869851) (lf 3178761) (lf 16040452263))) (node (node (lf 4764803079) (lf 1135011022429913260) (lf 62129454243941) (lf 3359063)) (node (lf 100065692762246) (lf 1035945575865442438) (lf 69826572574823) (lf 3441023)) (node (lf 10920940892388331929636) (lf 16174948559) (lf 8389615707) (lf 10920940892388331929636)) (node (lf 16174686377) (lf 16980353243) (lf 3326247) (lf 16174686377))) (node (node (lf 1188972292462395396) (lf 8523341879) (lf 66528037642313) (lf 3309923)) (node (lf 778303) (lf 8560262142083443753096) (lf 140203907735727) (lf 109962437656616)) (node (lf 163831125229612) (lf 51132995624981) (lf 1720444884832075870) (lf 163831125229612)) (node (lf 1387137825643986964) (lf 14967070935) (lf 3391797) (lf 1387137825643986964))) (node (node (lf 114361021612172) (lf 55531042086981) (lf 132506789388457) (lf 3342701)) (node (lf 99517145063557) (lf 7315628109) (lf 9445818464107210014928) (lf 126456051843126)) (node (lf 11611185293) (lf 122609976533143) (lf 17249050873) (lf 11611185293)) (node (lf 101167352037526) (lf 194620404039779) (lf 3350935) (lf 101167352037526)))) (node (node (node (lf 4630585349) (lf 8389107771) (lf 13208364209916567371846) (lf 3260747)) (node (lf 14295670933) (lf 12027736546106405347334) (lf 132507057823949) (lf 3219847)) (node (lf 127005875314855) (lf 14966989007) (lf 1876181) (lf 138554572243056)) (node (lf 1450033) (lf 14967087323) (lf 3178773) (lf 1450033))) (node (node (lf 9597689991) (lf 8523341883) (lf 66528037642343) (lf 3490135)) (node (lf 119859250946194) (lf 40136939708425) (lf 69826572574767) (lf 1490998)) (node (lf 97318121824421) (lf 16174948557) (lf 8255135803) (lf 97318121824421)) (node (lf 3557187603) (lf 1810637) (lf 3195179) (lf 3557187603))) (node (node (lf 11342520453) (lf 105015844192430) (lf 108807751488355205487820840) (lf 3424613)) (node (lf 55528357437477) (lf 181425459019852) (lf 1080995317645164718) (lf 136350717116456)) (node (lf 1417261) (lf 1531270608053633044) (lf 141304358887615) (lf 1417261)) (node (lf 34638307680295) (lf 17114587343) (lf 3522869) (lf 34638307680295))) (node (node (lf 1543675923) (lf 117111747322053) (lf 132506789159081) (lf 3342703)) (node (lf 1026919682631049348) (lf 14832738501) (lf 9445818464106941382832) (lf 125357748158536)) (node (lf 1433647) (lf 118761685827734) (lf 3187075) (lf 1433647)) (node (lf 136901614297257) (lf 59930162520133) (lf 3547567) (lf 136901614297257)))) (node (node (node (lf 10000343173) (lf 8389107757) (lf 128108608413863) (lf 3178833)) (node (lf 5838659603) (lf 127008023060679) (lf 139104127590605) (lf 3416479)) (node (lf 127005875298439) (lf 16040845519) (lf 25233924200) (lf 127005875298439)) (node (lf 7583703085) (lf 68725718605909) (lf 3178789) (lf 7583703085))) (node (node (lf 10134610055) (lf 516143) (lf 66527500754985) (lf 3244381)) (node (lf 120958896783500) (lf 12101532530700077023240) (lf 13503584177088541540430) (lf 1867876)) (node (lf 6789194545579406164104) (lf 16174948553) (lf 68726792364093) (lf 6789194545579406164104)) (node (lf 11289668611578937106450) (lf 1826911) (lf 3391789) (lf 11289668611578937106450))) (node (node (lf 900812293645844612) (lf 499761) (lf 128108608659625) (lf 3359079)) (node (lf 29140078338053) (lf 14631420108) (lf 62129856946225) (lf 109963242962996)) (node (lf 4094009381) (lf 52232641372183) (lf 140754602934462) (lf 4094009381)) (node (lf 1396149973036711958) (lf 17248805081) (lf 3473719) (lf 1396149973036711958))) (node (node (lf 3422740499) (lf 954875284611965060) (lf 1941613) (lf 3359091)) (node (lf 56628003282983) (lf 8707854109071898083468) (lf 1007667) (lf 138551887888456)) (node (lf 4228243495) (lf 14564384969) (lf 3293443) (lf 4228243495)) (node (lf 1531963) (lf 59930162274341) (lf 3342661) (lf 1531963))))) (node (node (node (node (lf 141838207991812) (lf 94905178124558541550665754) (lf 1062977070777794724) (lf 3375433)) (node (lf 46732801122309) (lf 43435608825863) (lf 68727060930605) (lf 3408249)) (node (lf 56628540137479) (lf 6375989319) (lf 2072825) (lf 131956697071716)) (node (lf 16040468655) (lf 1794139) (lf 3514795) (lf 16040468655))) (node (node (lf 1105927) (lf 12685058221) (lf 127558852591782) (lf 3424597)) (node (lf 47832446984199) (lf 127008023044231) (lf 1135039063399170220) (lf 3359103)) (node (lf 26940786663461) (lf 1513254010252525640) (lf 16711884985) (lf 26940786663461)) (node (lf 11879686313) (lf 16980353243) (lf 3211559) (lf 11879686313))) (node (node (lf 1122313) (lf 8523341883) (lf 66527500738633) (lf 3514795)) (node (lf 778267) (lf 7969930299079227113608) (lf 132507192058063) (lf 2080894)) (node (lf 385069) (lf 6107619411) (lf 1711436585126035516) (lf 385069)) (node (lf 33538661720085) (lf 6376054863) (lf 3227955) (lf 33538661720085))) (node (node (lf 113261375774854) (lf 55531042054213) (lf 136904835915945) (lf 3228009)) (node (lf 10773348927599370608644) (lf 6241755205) (lf 13577312605488242360368) (lf 116560447045686)) (node (lf 12685025453) (lf 12617996332616565440534) (lf 141304358969585) (lf 12685025453)) (node (lf 101717107859607) (lf 140752388292816) (lf 3440955) (lf 101717107859607)))) (node (node (node (lf 9798992004) (lf 104466222637210) (lf 61029808365639) (lf 3162443)) (node (lf 14295408787) (lf 56630687948871) (lf 13429788193594314162220) (lf 3506553)) (node (lf 100617059377319) (lf 7449731087) (lf 2072805) (lf 138553901154406)) (node (lf 12819226767) (lf 6376087635) (lf 3211529) (lf 12819226767))) (node (node (lf 2617434119) (lf 1564735) (lf 66527500755045) (lf 3408215)) (node (lf 117657878806662) (lf 1646665) (lf 62129856897103) (lf 3539327)) (node (lf 10920940888539839889416) (lf 1712335) (lf 8389615675) (lf 10920940888539839889416)) (node (lf 1080961229026328744) (lf 14832804045) (lf 3408169) (lf 1080961229026328744))) (node (node (lf 1188989884648439812) (lf 8523341871) (lf 66528037642281) (lf 3342691)) (node (lf 4228079639) (lf 647245) (lf 140203773452495) (lf 125355600674856)) (node (lf 1433773) (lf 51132995510293) (lf 1720444884832075838) (lf 1433773)) (node (lf 1387141674136010772) (lf 17114587355) (lf 3424565) (lf 1387141674136010772))) (node (node (lf 114361021612168) (lf 55531042021381) (lf 128108474212521) (lf 3211631)) (node (lf 125906229469349) (lf 6241755149) (lf 9445818464107210014896) (lf 131953610063926)) (node (lf 15906349229) (lf 122060287959238) (lf 17249050865) (lf 15906349229)) (node (lf 104465886920854) (lf 1876069) (lf 3408193) (lf 104465886920854)))) (node (node (node (lf 2483200005) (lf 68723570860085) (lf 13208364209916567371814) (lf 3293515)) (node (lf 954862087049461892) (lf 12027736550504854511622) (lf 132507057823917) (lf 3342715)) (node (lf 127004935774343) (lf 16040730831) (lf 1876149) (lf 139654083887216)) (node (lf 3288719401) (lf 14832853147) (lf 3227925) (lf 3288719401))) (node (node (lf 10134560903) (lf 4228309039) (lf 62129454243913) (lf 3539287)) (node (lf 103364428988556) (lf 44535120453641) (lf 69826438291535) (lf 1638472)) (node (lf 101716168335497) (lf 1712333) (lf 13946306041455445753914) (lf 101716168335497)) (node (lf 3959873587) (lf 2072797) (lf 3244331) (lf 3959873587))) (node (node (lf 13490004101) (lf 139650796044462) (lf 108807456308923179341512744) (lf 3457381)) (node (lf 29139809902597) (lf 1695949) (lf 1144046262788145326) (lf 138549740404776)) (node (lf 3288703013) (lf 1531274456545656852) (lf 140203773386943) (lf 3288703013)) (node (lf 34638307680279) (lf 140202699612375) (lf 3359031) (lf 34638307680279))) (node (node (lf 1812111379) (lf 125907840344261) (lf 136904835670185) (lf 3408241)) (node (lf 1368103) (lf 13758931085) (lf 9445818463007429755056) (lf 126457259802696)) (node (lf 3288719399) (lf 122060220711062) (lf 3195139) (lf 3288719399)) (node (lf 101717040857256) (lf 59930162520101) (lf 3178821) (lf 101717040857256)))) (node (node (node (lf 11074084997) (lf 68723570810925) (lf 131407143297191) (lf 3211601)) (node (lf 47832446984211) (lf 118210990497927) (lf 139104127590573) (lf 3441021)) (node (lf 819750800968704134) (lf 16040714383) (lf 25233924200) (lf 819750800968704134)) (node (lf 7583703081) (lf 68725718556749) (lf 3195173) (lf 7583703081))) (node (node (lf 11208351879) (lf 8523341871) (lf 57731273269289) (lf 3277149)) (node (lf 990895282450497676) (lf 12101532530700077006856) (lf 13503521126143398363182) (lf 1884262)) (node (lf 8560081976655523119240) (lf 1974481) (lf 1711436586065690716) (lf 8560081976655523119240)) (node (lf 1482805) (lf 69825364451415) (lf 3440943) (lf 1482805))) (node (node (lf 1155205) (lf 175926021685296) (lf 136905372803303) (lf 3408231)) (node (lf 55528894341157) (lf 1679437) (lf 62129856716849) (lf 131953475846196)) (node (lf 7315234853) (lf 1540282755446358086) (lf 1153061708313116862) (lf 7315234853)) (node (lf 1396146124410372118) (lf 1153043565163249872) (lf 3506487) (lf 1396146124410372118))) (node (node (lf 10134659219) (lf 1026937276964839556) (lf 68727060930661) (lf 3391859)) (node (lf 30239321546759) (lf 1695823) (lf 811091) (lf 139651399532616)) (node (lf 7449468967) (lf 16711885015) (lf 3326211) (lf 7449468967)) (node (lf 4228358203) (lf 13134568226422340206660) (lf 3162439) (lf 4228358203))))) (node (node (node (node (lf 1106053) (lf 12819341499) (lf 1892455) (lf 3408201)) (node (lf 1243022085866012676) (lf 56630687899719) (lf 68726792429645) (lf 3424633)) (node (lf 10846928735012546469894) (lf 7449731143) (lf 2040037) (lf 138553766936676)) (node (lf 12819226791) (lf 6376104027) (lf 3547567) (lf 12819226791))) (node (node (lf 1543577607) (lf 16980091061) (lf 130857387475110) (lf 3473749)) (node (lf 118209782145171) (lf 963883583378350214) (lf 1135037413527748780) (lf 3383707)) (node (lf 22542605918217) (lf 1513271052884099148) (lf 1153058409375531192) (lf 22542605918217)) (node (lf 132503030833321) (lf 1810651) (lf 3227943) (lf 132503030833321))) (node (node (lf 40134925950983) (lf 4228309039) (lf 66527500738601) (lf 3195235)) (node (lf 778263) (lf 8560226109437932765320) (lf 132507192058031) (lf 98967321215016)) (node (lf 483373) (lf 5839151123) (lf 1153060608667254972) (lf 483373)) (node (lf 1387141674136125476) (lf 8523604055) (lf 3309875) (lf 1387141674136125476))) (node (node (lf 96766553849992) (lf 46734143692805) (lf 128108608430249) (lf 3178861)) (node (lf 99517413531813) (lf 7315497029) (lf 13577312604388730732592) (lf 117659958689846)) (node (lf 15906250925) (lf 122610110881991) (lf 17249067257) (lf 15906250925)) (node (lf 104465954168998) (lf 140752254075088) (lf 3522875) (lf 104465954168998)))) (node (node (node (lf 1409359877) (lf 1548349) (lf 56631493189671) (lf 3195211)) (node (lf 12147925125) (lf 56630151012359) (lf 13429788191944442740780) (lf 3539321)) (node (lf 127005338443943) (lf 100949364644900102929432590) (lf 2072789) (lf 139653412798566)) (node (lf 16040583343) (lf 8255168603) (lf 3227913) (lf 16040583343))) (node (node (lf 4764917767) (lf 4228341815) (lf 57731273498697) (lf 3424599)) (node (lf 14698111123) (lf 44535120453701) (lf 62129856897071) (lf 1376296)) (node (lf 10920940892388331929608) (lf 14027432137) (lf 8523833435) (lf 10920940892388331929608)) (node (lf 3691421747) (lf 1810645) (lf 3522857) (lf 3691421747))) (node (node (lf 11342520455) (lf 140200551866551) (lf 62129453998121) (lf 3375461)) (node (lf 1351717) (lf 745549) (lf 140203773452463) (lf 126455112319016)) (node (lf 1532077) (lf 1531274456545771588) (lf 1720444884831944766) (lf 1532077)) (node (lf 846777897163456660) (lf 14967038159) (lf 3473717) (lf 846777897163456660))) (node (node (lf 114361021595784) (lf 11953940561512800755716) (lf 136905372803273) (lf 3285391)) (node (lf 125905424130181) (lf 14027432133) (lf 8892402629997261095088) (lf 138550679928886)) (node (lf 15906218125) (lf 999917878962077846) (lf 17249018097) (lf 15906218125)) (node (lf 101717107974313) (lf 59930430972003) (lf 3440961) (lf 101717107974313)))) (node (node (node (lf 4630683653) (lf 4094074925) (lf 13208337187768711561254) (lf 3342667)) (node (lf 1237015) (lf 118211393167559) (lf 139104396091597) (lf 3375485)) (node (lf 100617059360903) (lf 14966972615) (lf 1745077) (lf 139654889193596)) (node (lf 7583703087) (lf 122060556427418) (lf 3293461) (lf 7583703087))) (node (node (lf 11208302727) (lf 516151) (lf 62129454243881) (lf 3359067)) (node (lf 120956615032972) (lf 12101532530700077023300) (lf 69826438291503) (lf 1736788)) (node (lf 101716705222821) (lf 16174948553) (lf 2072701) (lf 101716705222821)) (node (lf 3691405331) (lf 14832804045) (lf 3309867) (lf 3691405331))) (node (node (lf 110512261111941) (lf 4228358193) (lf 132506789404901) (lf 3506533)) (node (lf 55528894308389) (lf 1794253) (lf 1974385) (lf 139649252048936)) (node (lf 4094042157) (lf 990910679573102740) (lf 140754603065566) (lf 4094042157)) (node (lf 34638307581975) (lf 140202699579599) (lf 3408183) (lf 34638307581975))) (node (node (lf 3422724115) (lf 117111478853765) (lf 9150634525732254580904) (lf 3457393)) (node (lf 30239724216359) (lf 15906611405) (lf 1007715) (lf 131954818023496)) (node (lf 4228259887) (lf 14564384981) (lf 3227907) (lf 4228259887)) (node (lf 136351858475176) (lf 55531981545509) (lf 3227973) (lf 136351858475176)))) (node (node (node (lf 13221568645) (lf 11658900734477227950124) (lf 130857454854342) (lf 3342673)) (node (lf 3691175943) (lf 127007083520135) (lf 130307497500845) (lf 3473789)) (node (lf 1035923583082487942) (lf 1712209) (lf 3080313) (lf 1035923583082487942)) (node (lf 11216124826914795126824) (lf 1567303803656110156) (lf 3227941) (lf 11216124826914795126824))) (node (node (lf 11208417415) (lf 1040447) (lf 66528037642341) (lf 3293533)) (node (lf 120958896734348) (lf 119310502125705) (lf 13503584177088541343790) (lf 1966192)) (node (lf 8560118005452542083208) (lf 5839167571) (lf 1711436586065690684) (lf 8560118005452542083208)) (node (lf 33538661834789) (lf 6376087639) (lf 3522863) (lf 33538661834789))) (node (node (lf 1417357) (lf 1613893) (lf 132506789404873) (lf 3424615)) (node (lf 55528894275589) (lf 5436448837) (lf 62129722499121) (lf 138550545711156)) (node (lf 7315365933) (lf 1540282755446358038) (lf 140203706269886) (lf 7315365933)) (node (lf 1396149973036613654) (lf 122060556402896) (lf 3522871) (lf 1396149973036613654))) (node (node (lf 10403111059) (lf 1630279) (lf 62129722662989) (lf 3539315)) (node (lf 56628540153895) (lf 5436465223) (lf 811059) (lf 125358687682646)) (node (lf 7449600047) (lf 14564368585) (lf 3350935) (lf 7449600047)) (node (lf 4094124083) (lf 13134568226422340206628) (lf 3211591) (lf 4094124083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73a38cc28706b9 0x153a075c08f01d6 0x1c76125871b8a52 0x2d238fc33f06bd) (w 0xd3a0b4c16902d6 0x153a390c53d09f2 0x1a6c328472389f2 0x1c9e1eb836c8e4b)) (q (w 0x1814394c6a70c55 0x175635385d48c0b 0x2f2395c69b0d31 0x7b205ec2f505e6) (w 0x54412885590316 0x1cb62a382230452 0x52c12480f703b1 0x15e42cd85b501c6))) (q (q (w 0x142b885770ae6 0x1cc6255854c8e5f 0x17742a784fb03b5 0x18cc2c185850d56) (w 0x14041af45838c5e 0x1cce1e682da8b0b 0x6bc0ed473587a6 0x1a9239cc0a30e6f)) (q (w 0x1cf634b873b8d4e 0x14a41e385410a9e 0xf1c2c1835e8e7f 0x4823a0c33f0146) (w 0x104a090c18703c2 0xe0435a474387d2 0x1a9c34147458d82 0x1d1e28f86a58d4a)))) (q (q (q (w 0x1d2631586a70c41 0x183a3a5c69b0bd9 0x1d241a9474d8d26 0x162433d85028e9f) (w 0x173634485cc8b13 0x19ee33086790c61 0x149a3a8c5d50b91 0x13f4200475388ea)) (q (w 0x1d5e34d86228eab 0xa6c3acc1130849 0x1af435c86b50d5e 0x1d2c2e5475b8d66) (w 0x1abc233875a8e97 0xdca3adc6bd0d6a 0x1a24312475d8536 0xd7427c854a8c4b))) (q (q (w 0x1d8611c854e8ebf 0x149a3b1c6a70d2d 0x9cc1ab476588de 0x1da60d781ca8ecf) (w 0xb4c2db86430c29 0xc343af476b8296 0x39c0e743098612 0x52c2bf85b8861b)) (q (w 0x172c34d86848b73 0x1da43b6c51f0ebf 0x1dc627f84008edf 0x151a3b9c69b0b95) (w 0x17423bac3b9092e 0xd4c0e586290c8a 0x195433c86268eef 0x1dee20083530ef3))))) (q (q (q (q (w 0x1df635f843f0d75 0x18a23bfc24f02a1 0x11ec2a347818c8a 0x1e1634486868f07) (w 0x1a122f7c51d0bde 0x147c1a987878eae 0x1a9c32d4789867e 0x153a3c6c64f0f17)) (q (w 0x14041a9478f8a5e 0x16de2db814a8f23 0xb6a3c9c3b507cd 0xb2c16482f30532) (w 0x2bc1cb479588ce 0x17362e6869c815f 0x1d9a3cbc6890d39 0x175434b4799876e))) (q (q (w 0x14a411c854103b2 0x1ac40f886b28f37 0x1e7611c81d883e3 0x19b6169874d0cd9) (w 0x1a24317474d897a 0x17623cfc6ab0c5f 0x153c0ec86ab0d12 0x1e8634085768bb3)) (q (w 0x18423d1c0050b6a 0x1e8616980050f42 0x18423d2c1af038d 0x13dc1ff47a78d02) (w 0x1eae27f81d88f53 0x1a23d6c1af03b1 0x8a40a847af80c2 0x35c20042238446)))) (q (q (q (w 0x15f62bf857c8453 0xd3c2bfc4fd07f9 0x19462c086230ca2 0x1ec6047808b0019) (w 0x1774319c6450c65 0x110c06b812a8f67 0x1ede294853c8f6b 0x7223dcc2390f59)) (q (w 0xcfc1ae47bb8432 0x13cc0b384ea8f7b 0x149c1b3855682cf 0x13ac0b384a686cf) (w 0x1ece3d981dc8f7f 0x8643e0c4850a7d 0x182e322860a8f87 0x1a723e2c265069d))) (q (q (w 0x15dc00247c78c4a 0xc7c27545778af2 0x1f2610c85408af3 0x14f23e5c5b90ce5) (w 0x161c2d747cd85ce 0x177e2c385de8b5f 0x174a3e7c10f02a1 0x1e8c0a545878b0e)) (q (w 0x16d62da814a8ba7 0xb4a3d1c4f707f9 0x8840a846118c22 0x13e42a04221844a) (w 0x16043118699069e 0x19de33c86768c47 0x1f461328441056d 0x1ed23e9c7250c0d)))))) (q (q (q (q (q (w 0x19e430447b5833a 0x1f5627d854e8c13 0x15c400247d78f3a 0x1ecc1b045718ae6) (w 0x1ece11b81de8ae7 0x5fc25e82330f95 0x7723ecc54b0a9e 0x14041b047db835e)) (q (w 0x1f7e10c853e8fbb 0x15023f0c05f00d5 0x1a640e487e389f6 0x100a2c0c5810b96) (w 0x1d022e5c6450cae 0x8dc3d646458496 0x1d0611f854e8d33 0xd723f2c47d0a79))) (q (q (w 0x824115462f8c5e 0x1f9e35087e48457 0x15623f4c381054d 0x1fae021811d030e) (w 0xf9a3a8c7510391 0xf3439a832f0f2a 0x155c18b82a70702 0x10c20e87eb026a)) (q (w 0x4d41e88556826b 0x7842ac4135883a 0x1fa209ac41d026a 0x149c1b38557062e) (w 0x107420d8043026a 0x97c1ab41358d8a 0x15143e3834e86cf 0x159c362441b84ca)))) (q (q (q (w 0x1a9c3274135826a 0x1d061e38740883b 0x72c3cac4ff07fd 0x13cc17884ec8fd7) (w 0x13b6255854a85e3 0x1fb600480070159 0x14fc3f7c7970ca5 0xdb23f9c4030fe3)) (q (w 0xf2c1b647f5879e 0x1fe605383728fef 0x105429f87630cb5 0xd8232dc3e908fa) (w 0x7aa3b1c4190cf6 0x73a3fdc0410086 0xc6426a47fd819e 0x12d425b876a8fff))) (q (q (w 0x200e27e84169003 0x196e29484ab0cb5 0x104a402c3c70e39 0xcbc1f3480789ee) (w 0x194e34486529013 0x19823bcc77907f9 0xf3c1f246618cf2 0xecc1f3480b8656)) (q (w 0xf2c1d383e0901b 0x204623e853e901f 0x1fce132847d0fe5 0x172e23e85cb0c51) (w 0x149a314c6790ca9 0x1a1a32ac56f08ba 0x1a1e2a086798f2e 0x204e29487978a36))))) (q (q (q (q (w 0x1a0a401c80306c1 0x1a9428d48158e52 0x146c40a835e8d4b 0x1e7c38f4817867e) (w 0x206e352871a9033 0x73a40ec37706e1 0x107a00dc01b003a 0x2043fe401d8952)) (q (w 0x146c3c38350903f 0x114421d86f48f0f 0x107620e862a9043 0xa1c13283610802) (w 0x2064402462b87d2 0x109240cc0a3078e 0x18b41ae48238072 0xcdc27948258776))) (q (q (w 0x15f4002482788d2 0x20a608d81ea8afb 0x1cfa415c2870831 0x9443bf473f847e) (w 0x20b61f484148eff 0x138a417c29f0591 0x83c3fe48318956 0x17c62f985f08ffb)) (q (w 0xa1c419c3e9082d 0x1d043cf835e906b 0x15023cfc529078e 0x117c16448378a52) (w 0xf40334839866e 0x172c1a9483b806e 0x197e344865e8b97 0x18ba00ec27f0039)))) (q (q (q (w 0x1532317c6ab078e 0xe043b246898a52 0xa7e14f88388d57 0x17da3b2c5290e81) (w 0x1e9e13782d30f4e 0x20e6228844d0ded 0x20d2355c56f0d55 0x28c3d94835885e)) (q (w 0x196e215865a8f67 0x1fca184c3c30611 0x15ec00247f38882 0x162ba80048af7) (w 0x52a2bac5b10295 0x16ec0b0414b8b66 0x16c62de818082c3 0x6ea0c0c5bf0301))) (q (q (w 0x171c0dd45b38b8a 0x16ee2f082048377 0x8122dec5e30409 0x179c10245bf8bca) (w 0x171630682d2840b 0xb4a2e3c60f05a5 0x185416945e18c26 0xb4e30b82d28bc7)) (q (w 0xe42187c619061d 0x19241f543918c6e 0x179e32683ea8bcb 0xfaa306c64707d5) (w 0x19f428143eb8c96 0x140e33f85028c1f 0x16ea29ac6950a69 0x1a9c18745bb8d4e))))))) (q (q (q (q (q (q (w 0xe463538390861f 0x16f20b0c69b02c1 0x1a6c30745bd8d36 0x6062f981808c1f) (w 0x17f2102c5f30409 0x1a442ba45f38d22 0x171634885c48aeb 0x122cec6930b39)) (q (w 0x1a4c0a540058d26 0x171e34985c68297 0x163a2fec6930c19 0x1a042ca458f8d02) (w 0x167e340859e8b2b 0x17da2d3c6810b4d 0x1a0430045f78d02 0x183634086648c03))) (q (q (w 0x17922d9c6810b65 0x19bc2f045e58d02 0x165e32185968bc3 0x18fa2fcc6430bf1) (w 0x190c2bd46138c86 0x178e32185e28af7 0x16aa2d1c5eb0b45 0x17ac2c845ab8bd6)) (q (w 0x16662f585988b23 0x1faa2f5c42f0c55 0x35c201461581ae 0x35c3b881c68c2f) (w 0x18ae13b800c8c33 0x18de22884470de5 0x18fe0d981b10ba5 0x190e0e681c901aa)))) (q (q (q (w 0x18663b987250c31 0x11a419b82790595 0x194c3ca81c684f3 0x14fc351869d0b0e) (w 0x191e06b844308fa 0x192611b80a303b5 0x1ab4325c5df03b5 0x28c0d7824b100a)) (q (w 0x19961e982da8c9b 0x6bc28e875f0391 0xcdc23982c88cdf 0x156c0c782528cfb) (w 0xa242bb467f8aae 0x1a061af8363068e 0x1c22348c1af0c91 0x1bca349c6fd088a))) (q (q (w 0x1b8a34ac43f0896 0xf7234dc6e9088a 0x111437d46a78656 0x1d4439c47078e0e) (w 0x1c7a3a8c237035e 0x44c21045838b06 0x18a41ff475f8986 0x191c0e384f70b9e)) (q (w 0x13ec23e80d70886 0x13dc29e46478c8e 0x1dc6392872b07fe 0x1e561a183410f41) (w 0x13f40e780cf0801 0x1c941aa834f0102 0x1e440e447eb8eae 0x174a402c7730eae))))) (q (q (q (q (w 0x155a41ec0fb0202 0xd4241fc4a90776 0x6dc0ed48418682 0x21161cc87829087) (w 0x104a423c2970e4d 0x1ba424c3e90956 0x2042425c05d00aa 0x14b42a0484d8a52)) (q (w 0x5dc0bc854c909f 0x5dc0bc855090a3 0x1714333848c90a7 0x215e00b840290ab) (w 0xdb242cc5c50c35 0x564246485b8536 0x217e27f841690bb 0x21860bb817503bd))) (q (q (w 0x218e243826b0ca1 0x14f2432c213109d 0x219e24382df0f46 0x20b2434c02f082d) (w 0x1a2a435c17902ea 0x14841ff886d8c52 0xc2c209486f87d2 0x21a6016886890e3)) (q (w 0xff2439c4c309e5 0x36442b487587d2 0xb94175840290af 0x21e62dc866a90ef) (w 0x21ee11985310a9d 0x157243ec2eb07f9 0xa6c20f487f8986 0x100a441c45f1103)))) (q (q (q (w 0xfd42c448858912 0x1e8c29f48878a72 0x222e29d84029113 0x1942446c3bb06dd) (w 0x2232447c2df05c6 0x224604b888d84fe 0x155a449c5310a99 0xb8c39048958992)) (q (w 0x19a4245489785be 0x19cc25e48998bc6 0x227610d85d29137 0x227e0ca81990b6d) (w 0x228614e80a906e5 0xd3a451c77f0ab5 0x1fbc1fe48a58682 0x229e1bc885a8fdf))) (q (q (w 0x4ba454c29b0591 0x1cec3eb48ab81f2 0x22b625485508faf 0x1fae3f5820f0c45) (w 0x1aa457c29705b5 0x7c16148b18346 0x9f416148b38592 0x155c0c784d2916b)) (q (w 0xd416248b78ab6 0xa74054836e858b 0x22e6294854a86df 0x21c245dc4c90f7d) (w 0x121c1fe48718506 0x17e433448bd84c6 0x57c00b848b04de 0x9ac39048bf86a2)))))) (q (q (q (q (q (w 0x23063958757090e 0x40e11a810303b1 0x104a461c10503b9 0x1512462c30305fe) (w 0x11843af48c788f6 0x1e5e27c87968ebf 0x1082464c7850a35 0x4d62a4841f026a)) (q (w 0x10418b836b054d 0x1e1e19f878686d7 0x146a465c4390a35 0x22223f5c7eb0d0a) (w 0x99415c48cd88fa 0x208e01b8822919f 0x2332468c49309e9 0x1fbc2a248cd8432))) (q (q (w 0x146a3f7c21908fa 0xa0c20948d38896 0x12ac2a848d5895a 0x2366051871e91af) (w 0x1b3e36584390d9d 0xa1c38c883f0825 0x15c42fa826e907f 0x1b4622586d091b7)) (q (w 0x47a46ec6830a35 0x12c42a548df807e 0xc26184830e91c3 0x1cec39484b10502) (w 0x3842cf8610861f 0x19ee33d841691c7 0x47a472c2650ef5 0xcdc27a48e78306)))) (q (q (q (w 0x23ae3bc835291d3 0xffa476c3bb0e3d 0x1532477c3e90856 0xf923a3c5290e8e) (w 0x23ce1bd88f1866e 0x23d61c3838d06a1 0x146a47bc8150a3d 0x175434148f990da)) (q (w 0x23f60ed851f11f7 0xf7247fc2190c8d 0xd5a480c33706f6 0xff213bc09104ee) (w 0xf8a436c51d10da 0x24162b68903867a 0x107a483c8f706c1 0x242e26689098532))) (q (q (w 0x155a486c8f706b9 0xf4c2ae490f8986 0x1472489c4c91223 0x13342134915888e) (w 0x22d645988b4922f 0x23a419b837b092e 0x18d632586349233 0x1962325c32d07c9)) (q (w 0x17240e4491b8b0e 0x12a4209491d8b12 0x2486105855a923f 0xdc2491c2390a99) (w 0xdca492c36d0082 0xa94212803f06fa 0x24a611c81da924f 0x6ac279492b835e))))) (q (q (q (q (w 0x24be04081c8925b 0x148247ec4fb11f9 0x6bc307493188a2 0x24d619783de9267) (w 0x972252c16f0949 0xf341cb49378472 0x1f0610d87c09273 0x151249dc19d09c9)) (q (w 0x1324279493d8432 0x2506154836c927f 0x146a4a1c115027d 0xcdc1654945888a) (w 0x2526089813e928f 0xe641dd831f07c5 0x25360e1860e9297 0x22524a7c11303d5))) (q (q (w 0x169c085495187a6 0x3c60b580f092a7 0x15a416a832b1175 0xecc03080b682d7) (w 0x8bc03985d29177 0x7660ec810303ba 0x241a4aac18509a9 0xe41554907867e)) (q (w 0x255e16182cb0632 0x20d414381270571 0xbac1c382d292b3 0x21b623e886c92b7) (w 0x15f246ac43511a9 0xb6a4aec083010a 0x2586194895f865e 0x1c2e21c844b0e15)))) (q (q (q (w 0x76a4b1c77f0ab1 0x18fc0e445858b0a 0x259610e85408c7f 0x15124b3c45b0eb1) (w 0x1dcc10e81c702ba 0xc41b049698e56 0x1a0c2ef872903ba 0x1c7a4b5c0a50d1e)) (q (w 0x1ce405185dd0c66 0x17ae19f85ea92db 0x23724b7c2650801 0x48c0fb48dd8baa) (w 0x25c6261855883ef 0x14fa4b9c2e7056d 0x15a443f49758916 0x99422287ea90ff))) (q (q (w 0x108418c82a68fd7 0x14724bcc75912ef 0x130c09a497b889a 0x1e0e1078782826b) (w 0x128e17c816f0945 0x71a1b3c08106cd 0xc4c1f3476d8eda 0x4d622e81348627)) (q (w 0x21124bec3d107c1 0xccc27a4845841e 0xccc1f3497f892e 0x129617c84a49303) (w 0x2122419c42d1065 0x10b443748498856 0x23061ce88c090df 0xc3a436c43f10d9)))))))) (q (q (q (q (q (q (q (w 0x15b448c430f8786 0x218e1ce88629233 0x219a447c2e1111d 0xe7444b486785c2) (w 0xc3e190830e912f 0x1b3a114c3e90451 0x25341a946cf9042 0x1974316883e9043)) (q (w 0x1f144228616907f 0x1a143ab87250c32 0x2fa4c1c4450a42 0x155a251c5470946) (w 0x261e266898587a6 0x7f403988690ba5 0x4ac0e581c702ee 0x16bc2c387ad03ba))) (q (q (w 0x5de07f81af0bbe 0x5dc0958157038d 0x3fc0d785af0b0e 0x5dc00781ca82ef) (w 0x72a0bbc1af0b0e 0x158c2ab45d381be 0x262e2b489029313 0x182431489590801)) (q (w 0x1f1431086270f16 0x10024acc3e9067e 0xe0a48dc1cb1236 0x26361f083e3066e) (w 0x104a3d5c7ab0829 0x26461f4898f850e 0xec61d283b105b5 0x264e19b837f07b9)))) (q (q (q (w 0xff24cac28706c1 0x11fe27e826308fe 0x6de04e81b703b9 0x1d5c1ce87cd069d) (w 0x5c44e49978e56 0x1d5c1a8834f0a82 0x5f4260489d8e56 0x15c42c980869333)) (q (w 0x1ef418082ba9337 0x55407247bd8502 0x1c1422286f6933b 0x1ea440846958d2a) (w 0xc4e18983e08f53 0x267e04e80a51335 0x268619983b307c5 0x268e0ba817d09c9))) (q (q (w 0xf8a470c4f911c1 0x1852194c32907a6 0x1a1c28f49a58e4a 0xb9c240876a8d0f) (w 0x1fda4d3c40107fe 0xef42a549a98536 0x180c14949ab8a5e 0xef41e1876a935b)) (q (w 0x19463288684935f 0x16a62bd85a90211 0x1082440c4591101 0x162a4d8c11308b6) (w 0x15ec2d049b38ae2 0x169c08345a181c6 0xfa447241078b6a 0x26d6053837091cb))))) (q (q (q (q (w 0x72a248c49109e9 0x5b405f49b781ae 0x18e41cf49b982de 0x542d049bb8b8a) (w 0x13822d0c1c70392 0x1cec258854b0602 0x26f634586770d06 0x26fe1e1828106b9)) (q (w 0xa1c144895d0bcd 0x45415284249383 0x270e039899a854b 0x157a4e2c1790979) (w 0x9843d049c78efe 0x272e22b84209393 0x273630886010525 0x1cc24e7c0ff0f59))) (q (q (w 0xf0440049d18a52 0x1daa4e9c54d0e36 0x3fc09749d5890a 0x79c46f81e893af) (w 0x27661c3876a91bf 0x1f5a4d6c57d1359 0x1f5e34786830bbe 0xd3a3f4c37d0fd1)) (q (w 0xd6c0ef49db8732 0x56c0af83fe86b7 0x1d2e3a5825c82bf 0x27760d881b31079) (w 0x177c07f885f0f39 0x217e341878b0d1e 0x1324efc2650451 0x29440149b39366)))) (q (q (q (w 0x167c2da48038522 0x14ac1cd853c93c3 0x279641e812a93c7 0x217c3eb85df06b5) (w 0xd6e07f82390d1e 0x256242fc4af0ed5 0x14a429f4959887a 0x76c03985a093cf)) (q (w 0x4140d789cf0392 0x8643dc87c11022 0x1ab42c385df0a52 0x8e44e886a90e56) (w 0x27ae11689d093d3 0x1f4e1fe87d3056d 0x1f1e29e87c70f89 0xd4a4f6c0d7038d))) (q (q (w 0x6c40e349ef84ca 0x9941cd88a493e3 0xd141de835c93e7 0x216419349f5850e) (w 0x364136840090b3 0x404148883293ef 0x224e119889293f3 0x139a4fdc33907bd)) (q (w 0x67412e49fd833a 0x14ac1c3853c93ff 0x14b410a853e9403 0x28161fd81c69407) (w 0x1daa503c1ef03d1 0x3c2bb4a0982ae 0x283629484ec9417 0x21b61f4826510d9)))))) (q (q (q (q (q (w 0x86c507c19b04b9 0x284e12f87889423 0x139a50ac14b0b49 0xb842704a1785c2) (w 0x1a1439584830a7a 0x1d1a50cc68b0cee 0x28540844a1b8956 0x8f411985b6942b)) (q (w 0x201e4038730943b 0xb4a4cbc33f132d 0x17bc12e4a1f860e 0x288627b84148bdf) (w 0x15da511c4ab09da 0x4943d64a25814a 0x4144014a2784ba 0x5ec0bf84149007))) (q (q (w 0x6bc46e81da9453 0xfa40bb812c91bb 0x9943aa417781ae 0x28ae04285768eab) (w 0x4ba516c30709c9 0x28be149802b0062 0x1392516c2ff1459 0x270a518c30b0602)) (q (w 0xcfc40b835d005e 0x28ce29086830e52 0x28bc2ff809b0009 0x205c1ae8a2d005e) (w 0x19dc19f835304da 0x1d5c34187290d16 0x148434785af0d0a 0x11f419284e6945b)))) (q (q (q (w 0x171430d86390742 0x67451688f51462 0xd44172868b0cee 0x1a143ab833f06a6) (w 0x158c2ad461b8a42 0x80c0ff825c945b 0x21f41a741ff8376 0xc1c25f487d84d6)) (q (w 0x21bc092882d1066 0x21ac335867310ba 0xd7418388b8905b 0x18f41d048338786) (w 0xb441d045e18bc2 0x217629586868c7b 0x27cc149486f8736 0x28d62be860305a6))) (q (q (w 0xd3a51bc4890a7d 0x80c0dd4a3984d6 0x4c40ba810a8377 0xc40964203825a) (w 0x11a42b684909477 0x199c29689748923 0x25d61cd85c50ed6 0x42a51ec52d0a7d)) (q (w 0x2674072812f028a 0xacc46d499d8406 0x10442a84a3f8026 0x22e4183876a9483) (w 0x14a44cb82d29487 0x287a522c3bd0786 0x28742a785510712 0x5fc5214a1f8af6))))) (q (q (q (q (w 0x1d02521c8b91036 0x1a0c523c3890e76 0x14443614a498a42 0x28de10d8a368a23) (w 0x21ec28885291486 0xd7439d872b0d62 0xd4c17286830e52 0x1484342875706a2)) (q (w 0x1d5c1a88a49067e 0x292619f85210d0a 0x20b2525c5110d61 0x15ec2be81ff033a) (w 0x1e2c1f4858900f6 0x87e10f825c83ff 0x16441fb804d0405 0x1ec30185890b56))) (q (q (w 0xbc0ff89ad0526 0x7fe172872906ba 0x227c09580d3043d 0x3fc2c481d5036a) (w 0x15ec4d685e907d2 0xd7401781ff013a 0xb441c4839b0e52 0x17c43418817067e)) (q (w 0x9b4290868f0b5e 0x26c2be41d584ca 0x107a0ffc02f05a6 0x1afc22f821f8986) (w 0xd4c13286b50c36 0xcfc29086850eae 0x1b140ff828d0d7a 0xd7413f82e5102e)))) (q (q (q (w 0x75413686830e52 0x1d5c1a883531492 0x75619f85210d0a 0x7fe22f83370585) (w 0x26ac149840d0b11 0xe8439d82d10712 0x17d42fb85f30c76 0xb9446d826f00f6)) (q (w 0x1646394835d005e 0x18442cd85a71339 0xacc1438a470b8a 0xbc17285910502) (w 0x18422c8c72906ba 0x28fc46d83890f7a 0x164404e87610aee 0x182c39d868f0b5e))) (q (q (w 0xd7401782e50d1a 0xcfc29086830e52 0xce42484591902e 0x64c0ce86bf0923) (w 0x4c00c86b50262 0x16bc361859104ce 0x164635d85210d1e 0x16ac09584110215)) (q (w 0xc1c29f82d302ba 0x14a40a281990436 0xe6c52188b90e3a 0x1a3c2d7887b0b22) (w 0xb9439d86850e56 0x1a0c394835d005e 0x104640b833f0a42 0x1646017809b11b5))))))) (q (q (q (q (q (q (w 0x16ac2be809d1339 0xacc14382d30b46 0x164601785910502 0xca44c584930e65) (w 0xce42b4846909ea 0x4c40c9819d0d7e 0x99c00980190d6a 0x1b14525839b0b22)) (q (w 0x1a3c2d788170822 0xe64341872906ba 0x1d5c1a8835305ca 0x1aec19f85210d0a) (w 0x104645684228653 0x1e822c8c2131479 0xca22d1c2670502 0x15f450f41d583aa))) (q (q (w 0xa3407d876a8653 0x17ce4a985b48bd3 0x17d600780150261 0x6740cc87cb1389) (w 0xc1c0be8a330bea 0xd6c11c85510fae 0x1ca41ae868f0b5e 0x1a0c39d887b067e)) (q (w 0x8fc520435b8a42 0x6642da85a70406 0x542fa812d032a 0xd6c4e1802f001e) (w 0x1a3c2d781d510f6 0x1ca41ae802f0e76 0x205c19f85210d06 0x1dfc4dc84f086b7)))) (q (q (q (w 0x262c2b481ed0aaa 0x1b1435986bf067a 0xa0442c82bc8c37 0x67407a861a8c77) (w 0x542fa812d0326 0xe640408a33001e 0x1a3c2d78817012e 0xc1c270412d8a42)) (q (w 0x85c0e645f585fe 0x95c3ea461b81a2 0x640e581cd0262 0x5f42da47bd8026) (w 0x15440e282170256 0x15ec44f823f04ba 0x1f5e04280830aee 0x186c17287bd0651))) (q (q (w 0x85c49b432986a6 0x15dc2bd85b5113e 0x3440ab81cc8f7b 0x55c42985b482af) (w 0xc1c29782d282af 0x28fa416c5510a9e 0x73409884ff02be 0x9342da80d10396)) (q (w 0x55e43d8157105a 0x65412b85b91059 0x14bc18385e084af 0x4ba429c54f0aa2) (w 0x9bc15982870216 0x28742da85f90b4e 0x95e12b8853047a 0x1cbc2d182430f1d))))) (q (q (q (q (w 0x1da406b80d111b6 0x161c2ef81af013a 0xd74017873b0d1e 0xb9440b86830e52) (w 0x1d5c19f835106a6 0x1f5a397c5210d0a 0x14bc2c447d790f6 0x99413085a31382)) (q (w 0x1ef2456c083067e 0x17c443d87b901ee 0xd74017868f0bbe 0x1cec40b833f0e52) (w 0x20c04285210d06 0x35439747bd86b6 0x16bc0ab472f8ed2 0x1cec392868f0b0e))) (q (q (w 0x1d5c1a8835305ca 0xbc2be85770d0a 0x1484341872906ba 0x18620abc817067e) (w 0x21161a78617108a 0x80a49bc4b30aa1 0x179a159c2b3050e 0x95a2f3c57d146a)) (q (w 0xd7401785af10f6 0xd4c17288170e52 0x1a143ab833f06a2 0x161c0e486830e76) (w 0x290a12bc5210d1e 0x72412b839b042a 0x35c06881570366 0xd74347858701aa)))) (q (q (q (w 0xd441a982e50e52 0x1cec3428757067e 0xca20abc5210d06 0x16bc0ab81cb0366) (w 0xbc39d868f0b0e 0x205c341872906ba 0x1a143ab833f06a2 0xbc3eb41578a42)) (q (w 0x1a3c2d785f102ae 0x205c19f872906ba 0x55e29086830e76 0x148434785870e5d) (w 0x55e1ad81570f7a 0x152c0dd83070bc5 0x87a0ddc4fb0faa 0x8ec12e421f88ae))) (q (q (w 0x6c40df85b5113e 0x168c1f583890b12 0x15dc2bd88db050e 0xb9419f80d501ae) (w 0x26cc0984257805e 0x169444f82b30653 0xd6e01780050af6 0xd6c009825b0261)) (q (w 0x95c0e581cd0362 0x161c2d785f10c36 0x1d5c1a883530d1e 0x1a0c394835d0d0a) (w 0x95e40b833f0a42 0x95a12dc5e307d5 0x7560ea88170136 0x15ec44f89b3025d)))))) (q (q (q (q (q (w 0x95c11885ba84af 0x16244e083eb081e 0x15ec19f83890716 0x70c06b80850106) (w 0x20f412b472f838a 0x8441c4853484af 0x18423dec1c70b12 0x95a3ebc39d0736)) (q (w 0x6c40e0889f02c2 0x8544f841618af6 0x8c411d85b4907b 0xb8409482bc92a7) (w 0x1cbc4a983a104ba 0x257432080d1038a 0x8ec085499d869a 0x70444f812b04ba))) (q (q (w 0x26743de89ab8362 0x2704143895d067e 0x12fc51085ba8f7b 0x227c06089ad133b) (w 0x9741668125032a 0x71439789530742 0x15dc3c580d10386 0x19cc03980850af6)) (q (w 0x1cbe017895d0c82 0x16ea31ec2cd0c79 0x227c4a982110362 0xe241c583290332) (w 0x27924d9c57b0aee 0x71c10b8211113e 0xe8417682eb02c2 0x18f44d6857b1366)))) (q (q (q (w 0x1cbc4a989fe85db 0x1ef417680d1038a 0x16bc2f886830d0a 0x1a34305868f0b0e) (w 0x19042bd85770a36 0x21400285a512ba 0x227a397c073005e 0x254c245825d147a)) (q (w 0x3444d581c68f7b 0xc1c146893b0f7a 0x21bc1ce82d305fe 0x16bc2f8872f0432) (w 0x1a14395868f0b0e 0x15dc28d868b0cee 0x16944ae866b0af6 0x1cc0178085000a))) (q (q (w 0xad44d187b48e5f 0x844176848d0b6a 0x21dc1018219042e 0x35c30b82290c32) (w 0x16bc341834d0e5e 0x1a14392868f0b0e 0x15dc28d868b0cee 0x16944ae866b0c82)) (q (w 0x1cc0178085000a 0x14cc44f825c85db 0x7142c485a312a6 0x98415980d10386) (w 0x15ec2bb833f1382 0xace04280050b4a 0x4940ce80c11339 0x254c12b825d0292))))) (q (q (q (q (w 0x1e2c06881c3038a 0xd6a092c0730aee 0x5840e382578422 0xb9c17489ad024a) (w 0x21415988db059a 0xbc4ae867300e6 0x6c444f8328824b 0x35c3e28257038e)) (q (w 0xcfc176834f024a 0x161c2d785f10d06 0x146c34287570d1e 0x1cc01780850af6) (w 0x1ca41ae81d502ae 0x205c19f851b0d06 0x5c096834e824b 0x1d5c0ea81571466))) (q (q (w 0x49419f851b0d0a 0xb4c2d5810a824b 0x236a085c281050e 0x4b61a8835305ca) (w 0x55e1c482010a69 0x4940b0c0a3102d 0x75628686ba824b 0x132c27482230a8d)) (q (w 0x1c141da898907c6 0xa242d142018ac6 0x31c1b0825784c2 0xace041833f077e) (w 0x8061dd850d0401 0xb4c1b080a112b9 0x20c19f826104ae 0x49410086c285d3)))) (q (q (q (w 0x1c5c28687088403 0x184c31e42018402 0x21dc24688550cd2 0xd4430a88f50c36) (w 0x28ea176c0d7067e 0xca605083610056 0xf141df82d312ba 0x1236135835b867e)) (q (w 0x1d5c422453381ae 0xcfc2b185330e4a 0x1ca434785af0d0a 0xbb436185210d06) (w 0x161c34287570e4a 0x1b1409285210d1e 0xf1c09242018402 0x32c12e42018402))) (q (q (w 0x14ce17285e085db 0x28c41a8835311ea 0xb9c27345a3833a 0x28c415987a705be) (w 0x285a16fc3bf010a 0xd3c2d5c5e105d6 0x28c419f83bf05be 0x8601080f085bf)) (q (w 0x3c651883870b55 0xcfc0ce82df0b45 0x1ca43428757024a 0x148434586770d06) (w 0x2841b042018402 0x256c0d9857c85bf 0xd4c30a81cb04da 0xcfc1e280d706a2))))))))) (q (q (q (q (q (q (q (q (w 0x1d5c392848d0b47 0x35c19485870d0a 0x1a3c2d786830e52 0xe82246c33f0a42) (w 0x12341a78877070e 0xca42d1895d0c82 0x49419f820101ae 0x1d5c34785870b5e)) (q (w 0x1a0c39486850e4a 0x177c32442018a42 0x122a246c68f035e 0x199c2d5c2d31462) (w 0x190c2b8857d032a 0x6cc0e680d50c36 0x227c45546138392 0x1e9c2f1876b008e))) (q (q (w 0x199c0ca85748c2b 0x9c016848b025e 0xc0418583611276 0x184c30ac615060a) (w 0x35427d81b10a7e 0x86430d81cd0392 0x4a409381808c27 0x23d41ce86128253)) (q (w 0x161c2d7835106a6 0x1a0c394872b0d1e 0x1a143ab868b0cee 0xd6a0c0c33f0a42) (w 0x13ec1a6854305ce 0xd6a2a1c1c30382 0x150c1a78613873a 0x1cac34785af0386)))) (q (q (q (w 0x1a143ab86830e52 0x150e0c0833f0a42 0x25a42a282e70b55 0x864432889f10de) (w 0x1a2c33b86850e56 0x272a2d5c66b0a42 0x15ec2d546678986 0x150c041808512ba)) (q (w 0x18522a1c181069a 0x2194437854505ce 0x1cac34785af067e 0x19dc34187290d0a) (w 0x1e9a2d5c5210d16 0x16aa159c0850566 0x1ca419480d1038a 0xd342a1868f0b5e))) (q (q (w 0x21419f85210d06 0x150e09282010302 0x16ae4ae83c505a5 0x185614480470571) (w 0xe740ca819d12e9 0x1a3c2f883c505da 0x71429086850e56 0x150c1a7861301a2)) (q (w 0x1a3c2d781250302 0x1d5c10086830e52 0x60619f85210d0a 0x218c194835b0b45) (w 0x49419f818101ae 0x1d5c34785870b5e 0x1a0c39486850e4a 0x10620c0c2010a42))))) (q (q (q (q (w 0xf143eb420181fe 0xd6e4c686be85db 0x1e9c16fc28905bd 0x133c4c445438002) (w 0x184e04e88428b47 0x1aea072c15d01c9 0x604382c6b10a2a 0x1cbe11a85b68e13)) (q (w 0x1e9e097802706c1 0x1ed63b887fd0a89 0x1ef62f4886b0255 0xd8418289cd0ed6) (w 0xfec24483291386 0x21bc2a085450a5a 0x1a3c2d78181024a 0x1e2c39488630e56))) (q (q (w 0xd3c13687c50d06 0xcfc28d86850eae 0x1dc4cd452d8e12 0xfec1f983290b12) (w 0xe3e394838f1402 0xad609782b509cd 0x544fb83e90405 0xfce0438001001e)) (q (w 0x16240dc87bd0b6d 0x1e2c1ff85390912 0x13409747bd87d2 0x18442f1858f113e) (w 0xc14026c9cd0bd2 0x163e001807306c2 0x227c18280f90f4d 0x164c2cb85c50aea)))) (q (q (q (w 0x163c07cc0871336 0x14b4136821b071e 0x1e1c3e2834f10ca 0x16bc0c08125067e) (w 0x218c39587570d1e 0x1a0c39487090d0a 0x1644026438f8a42 0x27343de80d307f6)) (q (w 0x1ca42f1809b06c2 0xd6a026c003070e 0xd6e36286bf0ad2 0x49419f83c50099) (w 0x1cac392868f0b5e 0x1484341868510c6 0x1c24132826d071e 0x28bc2c8889e809b))) (q (q (w 0x27e4194836107f6 0x178c30085770142 0x99402683c50c22 0x1a3c2d7833f04da) (w 0x1c2434288630e56 0x1484341878b0e52 0x136092838f070e 0xfa43de888707f9)) (q (w 0x9740bd810a8653 0x32c2dd410b8256 0x14e429d810b113e 0xc144e685e30806) (w 0xad425d410b870e 0x4a62d781270252 0x4bc31d899909c5 0x227c11d80c90252)))))) (q (q (q (q (q (w 0x221c44482130ed6 0xca44e6810b01a6 0xd8418285e30ce2 0xc039807700ea) (w 0xe1c39485af0be2 0x16542d383f280eb 0x1341a9807505da 0x1a3c2d78181067e)) (q (w 0x218c39587250eae 0x182c34187090d0a 0x148434586770d1a 0x4941e38125071e) (w 0x326120876a80eb 0x99406480d31109 0x3dc07f8305139a 0x2740db861306c2))) (q (q (w 0x1a3c2ef833f0006 0x1ca434288630e4a 0x1c2403a89150d06 0x1922001c125070e) (w 0x1a3c2ef840109fe 0x2454342804d0e4a 0x3e2069c70900ea 0x34c00a8887036a)) (q (w 0x1a3c2d781810912 0xe1c341872910c6 0xd4c1c78003024a 0x1a143ab833f009a) (w 0x1d63848075122a 0x215c109821b01f1 0x1341a980751112 0xcfc1c783870006)))) (q (q (q (w 0x1a3c2d78181024a 0x218c39587250eae 0x245434187290d0a 0x60452540038e12) (w 0x13635780038006 0x146c342872b0f69 0x6bc4b5407588fa 0xc1418082b681a7)) (q (w 0x42e069895c81f3 0x1012092c7491329 0x4a623580e9092a 0xffa013c0270575) (w 0x13a4251418187d2 0xf8c2a3850d1312 0x42e19f810a856b 0xbb636c893d0ddd))) (q (q (w 0x265c2a2825911f9 0x1d5c1a782e70e56 0x13ec0e34259867e 0x9664cf82588653) (w 0x1ac21c7c1ef0099 0x21a1f9c6c30f92 0x166435982370c26 0x5c12c408785a6)) (q (w 0x96619f8757069e 0x1a3c2ef83c5010d 0x1a143ab834f002e 0xefc3c3833f0a36) (w 0x14543744017837a 0x6f400b826b04b2 0x1a143ab834f0f0e 0x5e361833f0a36))))) (q (q (q (q (w 0x1014209845b0dd5 0xacc37483050616 0x13dc0e380cf07f6 0x11ec2a0886f09f6) (w 0x1b2436c82ed0432 0x1cac34785870006 0xd44341878b0e52 0x1a143ab834f04be)) (q (w 0x21e19f80170a36 0x25a40e383fb0b41 0x34c0d7893d0432 0x1cac34785870106) (w 0x1a143ab834f06a2 0xc04386b1067e 0x962043c0170a36 0x21c17382ed127a))) (q (q (w 0x1d5c1a783510e56 0xcfc00b851b0d0a 0x16840aa825c802f 0x103c0844087838e) (w 0x84410b85b684b3 0x5e00b86c285db 0x69c0e7816d11d1 0x11cc2b488a301ce)) (q (w 0x1f1403a86b50d7e 0x13428a86c50d76 0x1d5c3c380810776 0xe3c19f851b0d0a) (w 0x8645024017802e 0xfcc35884fb127a 0x1cac347858700eb 0x146c3428757069e)))) (q (q (q (w 0x1af20b6c33f002e 0x33c209840508b6 0x11ec0e383050616 0x13dc49e82190566) (w 0xfcc35886bb09f6 0x1cac34785870f0e 0x97c341878b0e52 0x146c3428757069e)) (q (w 0x5b40268017067e 0xb9c49e86b082db 0x1d5c1a7872b02da 0x5c19f851b0d0a) (w 0x292a00bc6c3077e 0x6f400b816d8a6e 0xfce1f484008567 0x177c11b87390d61))) (q (q (w 0xacc29086b30d1e 0xad611182b48567 0x156c1288563076a 0x103e3c380810ac6) (w 0x103a251c47311d1 0x1b1415980170776 0x97429d84e2802f 0x6d43b5886102fa)) (q (w 0x8dc32487b31422 0x1a2c2f885df0cee 0x28c1ad851b0d1e 0x14641ac83490d66) (w 0xe741e283990776 0x5b43618017070e 0x6ac23981408567 0x13a623e84028977))))))) (q (q (q (q (q (q (w 0xc32296c59f0fad 0xc36128877f0442 0x2b4110807f0171 0x281c0f38111021a) (w 0x69409d458f861a 0x79c01a877f01ce 0x23c006811103d6 0xe3c1ac858f0116)) (q (w 0x5c1cc82b3009a 0xace2b182b48117 0x322045c08b0d61 0x1ce43378247043a) (w 0x146c34785df0216 0x166c07142b585a6 0xa444b386bc8b1f 0x28435d836104fe))) (q (q (w 0xcfc1a685ab119a 0x1c94359804d070e 0x1a0c39486850e56 0x15da2cac39d0a42) (w 0x6cc00c88110a86 0xd4c0e481cd09f6 0x1f5c10c835b0b2a 0xcfc1ac8349073a)) (q (w 0xe1c1cc83bb0a32 0x1a3c2c383c5002e 0x1ca4342872b0eae 0xd6e04585210d06) (w 0xd4c12880810565 0x1b0c17285630ab6 0x1a143ab835b0bc2 0xcfc1e286b30a42)))) (q (q (q (w 0x5c1c383990776 0xd6e04185a08567 0xe741c383c50569 0xad604582b3002e) (w 0x16222a1c8871111 0x1429a85a504b2 0xd4c04280830216 0xd84123824105ca)) (q (w 0x28c39c85e103ba 0xe1c00182b5078a 0x6bc19f80d3002e 0x1a143ab868f0bbe) (w 0xacc28e86830e52 0x155a00bc6c50116 0x22e15583170632 0x1622085c4990e59))) (q (q (w 0x174c2be83f702ae 0x55e1a981cb0392 0xc32085c5610215 0x7a40f581110f62) (w 0x205c04b804d0d66 0x1aca120c6b1002e 0x58412086b1071e 0xfec0964241802e)) (q (w 0x6cc00c82570a7e 0x7240e6835309f6 0x71a096c86f067e 0x16da123c21701ba) (w 0x9ba12cc5a10422 0x1d449e825705ce 0x14dc0de833f069e 0x1d6203ac21910de))))) (q (q (q (q (w 0xa3435a86bd08ce 0x17ec03a87d70502 0x1cc042895d0aee 0x13410c812d0d66) (w 0x1d5c395868f0b0e 0xbc13f85210d0a 0x17d419284e080eb 0x1afc35d84a90f8a)) (q (w 0x128424b849b12c6 0xf4c1e682db05ba 0x11ec2b1833f081e 0x158c4dc872c825b) (w 0x16f42db4257876a 0x65c0e281c312a6 0xe2c27184030336 0xe8435f86bb0712))) (q (q (w 0xb6c16e84970936 0x156c25483d3079a 0xd3412b877f12c6 0x158c396847b025a) (w 0x15dc30f8641076a 0x257435986c30af6 0x25c0408073010a 0x1d5c34586770e4a)) (q (w 0xd7403a802f0d0a 0xcfc29086830e52 0x4b61208017102e 0x3d408984150d79) (w 0x1dfc4b181ed0952 0x65c12e425789fe 0x15dc0df85b712a6 0x1aec13683ff0af6)))) (q (q (q (w 0x54c085849d0d7e 0x11ec27f81b104ae 0x55c0ea410b8e5a 0x26c08586c306a2) (w 0x13435986c30ac6 0x1a3c2c385f1012e 0x1d4017878b0e4a 0x205c341872906ba)) (q (w 0xd4c1a88399002e 0x1a143ab833f025a 0x5c0b082410a42 0x5ec08440178d8a) (w 0x42e13389c880eb 0x1532096c3c7002d 0x1cec3b241578966 0x90628d81bf8d06))) (q (q (w 0xe3c4a74257802e 0x13414386b30d7a 0x1ca419f835d012e 0x4b440b851b0d06) (w 0x1d5c1f4887c84df 0x1aec42982b38e4a 0x14544a7823f0d7a 0x1cec02686b3071e)) (q (w 0x1a0c394835d012e 0x1a143ab833f069e 0x95c00b88170a36 0xd3444e42b5825a) (w 0x1ec0dd438b80e6 0xe6c4e6840d0c1e 0x8f4183838b0f0e 0x14a440d88b9132e)))))) (q (q (q (q (q (w 0xbc39d887b0d0a 0x1a0c394833f06ba 0x144400b88170a36 0x584096826f056a) (w 0x1ffc4d84161825a 0x58435841bb92ce 0x9be0ae81c682c3 0xad62a689c504b9)) (q (w 0x138a183c85104b9 0x15dc3eb438b8966 0xd4c1a78083010a 0x85c25b8258871f) (w 0x21f415e80870526 0x1544416804b05c2 0x1d0411f84fb09ee 0x16342ff86390c7a))) (q (q (w 0x142b8857b0afa 0xd740418085005e 0x1ca439d860b06a6 0x17c42c387570e4a) (w 0x1a3c34286830d1a 0xc19f851b102e 0x95c0968161002e 0xb9411f88528007)) (q (w 0x1ca41ae873b002e 0x4b419f851b0d06 0xa4e2fa89ac84b3 0xe001825704b1) (w 0x20b427d80cd0721 0x9844df88ad0216 0x257439d8083069e 0xd44394835d005e)))) (q (q (q (w 0x11b416340cd867e 0x9ac19c80590d76 0x9fc12f823f105a 0xbc4ae80cd0d6a) (w 0x1ca439d834f06ba 0x1e1c34286830eae 0x4b400b851b102e 0x13419f81610006)) (q (w 0x7240ad80e28007 0xb8415b40178396 0x11944bb8424809b 0x4b63ff8420819b) (w 0x1e7a0b0c3810ea5 0x1b020e5c097067e 0x1f405642578006 0xb1e317876484b3))) (q (q (w 0x1082170c0590975 0x4943e24391898e 0x119c4a14125867e 0x11c42b785268743) (w 0x10363d187e487ef 0x264415b84a90af1 0x21441c5440f850e 0x12760aa84e28937)) (q (w 0xe8225dc50b04ad 0x120c4ea43a180a2 0x12ee25d86b0898f 0xe9c288c3b305b5) (w 0x15863bc834e8a6b 0x15843c084f70fcd 0x269a2bcc47d069e 0xc0c271459589ee))))) (q (q (q (q (w 0x63c111459789ce 0x103c23d85608b33 0x18843c5826507d2 0xcfc3e286270c12) (w 0x166e2668988881f 0x16ae24982750809 0x20822b0c2650ac1 0x26542f5862d0eae)) (q (w 0x16ee1f48265067e 0x183c1a981c30801 0x2392200c7570e4a 0x4fc16980cf12ba) (w 0x21a402288c501ea 0x197415c82b7106a 0x16ec14384010c0e 0x99425d833f07d2))) (q (q (w 0xc1e11e8306827f 0x17d414480830bcd 0x19dc1b0835307fa 0x1a7c39486250ca6) (w 0x16ec06f86970d3a 0xe7413287f31022 0x100619f847d0836 0xd842fa82891469)) (q (w 0x1ca43c08675132a 0x21432786570e4a 0x13dc47583fd0106 0x99420d839d0802) (w 0xa4a144c47d067e 0xfa40188083010a 0x19dc0ee81c906c2 0x177c2c387290b12)))) (q (q (q (w 0x204435186970d3e 0xa4e0d7847d067e 0xd8411a85f50191 0x19d4064c1db048e) (w 0x1c942ef85870e52 0xff41ce86590c9e 0x6bc23e833f0fde 0xa24149852b09ee)) (q (w 0x19dc06444018432 0x1a7c2ef85870e52 0x6bc19f86a30d2e 0x24f41a687508193) (w 0x14ac200826b0192 0x11f410c82890526 0xa4e0cb838a8193 0x1b121c5c56f0d7d))) (q (q (w 0x204434b873b0eca 0x1b12200c4bb0432 0x159c1c584010a52 0x16ee32286ee8803) (w 0x100612b84010d85 0x1aea2e2c4a90845 0xa43b144018802 0xae419084d9071e)) (q (w 0x1f7c2a0834d056e 0x1cac3ab82870432 0x265431886090c5a 0x200c4ae44d9867e) (w 0x18cc2f181c907d6 0x291430789970cc2 0x17741e183bd0ee6 0x76c2c185d70bb6)))))))) (q (q (q (q (q (q (q (w 0x86419f85290472 0x44c0664583835e 0x6600c8804819b 0x100612b85070801) (w 0x183c0e383f50a7d 0x321fac7730e56 0xa420b45db8ff6 0x182433084f70572)) (q (w 0xb7c050863109b2 0xada26cc287067e 0xf14190835d0c0a 0xd3426c857d05a6) (w 0xa1c19f839d0736 0x25b226cc0850106 0x64c27245e7846e 0xe6c3b545e9863e))) (q (q (w 0x9942bc45eb873a 0x17fe43c848a8af3 0x160c0ed83f50bad 0x6bc2948219067e) (w 0x14e41fe43f58472 0xba416f838e8b07 0xf141df87570c66 0x1ce44b685d70bba)) (q (w 0x86419f8751046e 0xe3e4a786bc85d3 0xe741cd8097027e 0x1ad410c873f0f3e) (w 0x7cc25d833f0d76 0x141c0b086c50a52 0x95c238840103e6 0x1acc05183f48c0f)))) (q (q (q (w 0xfd625d86070d8a 0x160a303c38111e1 0xe6c41f813f0e4a 0x99420783e9073a) (w 0x4d435d86b50d7a 0xcfc0f9850702c2 0x4fe12b84710802 0x1ad431988ed0c0d)) (q (w 0x192405182e90bba 0x12ec09f86b3035e 0x1b0c1fa82570802 0x136404b838e827f) (w 0x1afc35a85790512 0x86412b81f3067e 0x7cc0b086bb0976 0xa2620082570a0e))) (q (q (w 0x13fc31486a10a85 0x23ac31086270f02 0x11f413283530b96 0x1afc35a86bb0af2) (w 0x7cc0b0833f0512 0x95c25d82190a0e 0x3220b0c13f0802 0x141c35d40c98146)) (q (w 0x1afc12b80c90513 0x4fc0b086b30976 0x3743b540c98d86 0x1d6415f8140827f) (w 0xa343d041418226 0x9fc2e241618522 0xfd619182d2871f 0x1632200c6350e3d))))) (q (q (q (q (w 0x14cc1a8440f8b3a 0xa442b944d986a6 0x8bc3974291820a 0x150e11f88d68a67) (w 0x17822b9c1f3129d 0x141406445798646 0xeec2f340c984ae 0x11d623a86b484af)) (q (w 0x273a148c0a50521 0x104a2c1c5df0472 0x13fc3bd458d89fe 0xf1c12584008b3b) (w 0x171626284228803 0x10060d780a30801 0x153c25984b10b29 0x1b2a2cac87b0aa2))) (q (q (w 0x133c21045cb9072 0x188622386ba8c3f 0x1896357844d0d7d 0x189e3c5873b1445) (w 0x1712096c12d0849 0x1f3c30f45c58532 0x131416d461f82a2 0xe5e05883968c5f)) (q (w 0x60231ac5050d81 0x8cc40041818862 0x7c231cc54f0a96 0x15ec17641f183a2) (w 0x544250854685db 0x12b442f44a18446 0x18f606881c68c77 0x26a2097c047025d)))) (q (q (q (w 0x7bc4a7464f86f6 0x16ae23485aa8ca7 0x25422e2c45f0b89 0x10c411446578ac6) (w 0x11fe220847e8453 0x181a32cc56d12fd 0x10cc41846078ade 0x19d621d89d68ce3)) (q (w 0xc3234fc44913bd 0x119c0a0430d83de 0x124624889188283 0x2562350c42f1321) (w 0x9944c146c984ca 0x1ba61dd86068db3 0x105a384c1f30d65 0x10dc095471f82c2))) (q (q (w 0x13063e584c08e5b 0x1cc200ec01d0aa1 0x65c2dc472f9442 0x18dc36547398336) (w 0x188631086ae8d97 0x18dc36584450d99 0x20e436885ca8c6f 0x1b2e47b88d88b97)) (q (w 0xd72366c23f04b9 0xcfc11f83c7003a 0x9fc20f401d8852 0x130c48783bb06ba) (w 0x1a0c394856d0d8a 0xc214833f0a3e 0x10b435e46d18c6a 0x1aec31a80030e83)))))) (q (q (q (q (q (w 0xa368c6d10e93 0x1a0c39d8729003a 0x1b4431a801d8a3e 0x10241ae46d18e92) (w 0x1b4628686d08e93 0x1bd23a0c7410d75 0x1c0a3b1c445085a 0x1bce3b186f30872)) (q (w 0x1b44381c77d0005 0x1dfc0f346358c6a 0x63c0dd46d18226 0x18d628686348377) (w 0x1bd23b1c0971255 0x1ada37ac6f70866 0x1de636086f78a12 0x55a3c3c7731349))) (q (q (w 0x354101479f847a 0x1e8628786b68407 0x1043ac47a38c6a 0x25e2066c465019a) (w 0x6ec4d847a78226 0x1ed60d881c88377 0xb6a246c48d0a3d 0x3d40f340af815e)) (q (w 0x15c42c980888f7b 0x164e4b386ae8113 0x2862bb80a10d01 0x1f2612480f70f59) (w 0xd9e30c83670399 0x27b23e5c5b91135 0x6bc4f6474b8e96 0x1f9618b82a68f9f)))) (q (q (q (w 0x1a0c2ef87290b09 0x185a2c2c5210d1e 0xf34487461784be 0x125e24b82da8fcf) (w 0x166a37ac70b0de9 0x3fc0bb459b87a6 0x59c3bf41778b5e 0x24e04986b08e17)) (q (w 0x189a0d1c1a302a1 0x26c050462781fe 0xa343a1409b8d02 0x5fc25e40a1895a) (w 0xbc4e644bd8a96 0x222017c35d06be 0x274512435f802a 0xadc00982708a97))) (q (q (w 0x112c37e40138576 0x1bb422586e284e3 0x1af421986be8d03 0x1fce22586b48ddb) (w 0x9c438a47fd8d7e 0x1c3c21c86fc84e3 0x1af421c86b48e1f 0xb2c01c82c28e2b)) (q (w 0x15ec2a588c28fff 0x152e11785330b6a 0x79a40bc4f7131d 0x1652410c11303de) (w 0x8440e345958f1e 0x16a42d280df0296 0x76c05282470212 0x177c2c387ad0c26))))) (q (q (q (q (w 0x119c21240df835e 0x67427141098536 0x246c280877a8297 0x1e3e06b844904ca) (w 0xdb2416c6790a39 0x131420f483f86ee 0x211623d87de9087 0x2262bb87d70111)) (q (w 0x122a429c02d0b51 0x13f41ae42e785ce 0x138a42bc8c50602 0x22da221c47d0886) (w 0xe941f0485f8ac6 0x218614b836c874b 0x1532431c26510e9 0xdec43048699442))) (q (q (w 0x22cc0064861879e 0x21de47d87ac90d7 0xe92325c3cf0c95 0xa8420f43a58796) (w 0x29c0064879899a 0x168244dc0a9110b 0x157244ec48508fa 0x15762b4821f0fca)) (q (w 0xe3e45c838f06b9 0x1c623f2c3d11459 0x107619f8863083a 0x10e10f80430ccd) (w 0x222231ec21d0c79 0x1a76464869d11f2 0x123e2dc866b091d 0x2522455c21904b9)))) (q (q (q (w 0x1012456c1f308ca 0x72406784fb108a 0x1db2422c219039a 0x21c438c476d8432) (w 0x14a4352854c9187 0xd141c3835c9193 0x136172804c919b 0x262246cc2eb1375)) (q (w 0xe642a248db87a2 0xfee12f83fb06ae 0x23164628283056d 0x1daa472c3b31269) (w 0x170c0cf48eb860a 0x23b60418a2a8b87 0x23c6082828b0831 0x202247ac43b0a41))) (q (q (w 0x120c3904809875a 0xf4440e48f784c2 0x23e619a83e6903b 0x23ee1e583a307c1) (w 0x151247ec47d0d39 0x99434e4915869a 0xe6c2a0469d88fa 0x23de1ce88f69233)) (q (w 0xca2313c4370c4d 0xca63e1821d01ba 0x222248dc42b0191 0x1cac4f78403038a) (w 0x100e13287570e4a 0x109c20f811308f1 0xd14500835c926b 0x2526067876c9287))))))) (q (q (q (q (q (q (w 0x24924a8c3cf1249 0x15a448749598796 0x258e27c836092b7 0x4ea227c44f0e21) (w 0x158209dc1ef0222 0x257a2b0c4f909ee 0xf8418983e7079a 0x22d2189c3810ace)) (q (w 0x27b2231c4630532 0x1c463b9872b0fc6 0x1d5c3928755069d 0x210e15088428fc7) (w 0x1cb23edc0ff0fb5 0x674455472d833a 0x25ae2c387a492bf 0xdb24b6c4fb1021))) (q (q (w 0xb6a4bac41f0636 0x1fd21d4c3b70752 0xeb44c047f58542 0x1f403f80b4875b) (w 0xe561ca80b292ef 0x2fa3b6c1af0ed9 0x15e2115c0b70456 0xf2c1b845798642)) (q (w 0xcac2b783dc86e3 0x161c395884492f3 0x7fa422c68f0d0a 0x15a443941ff8536) (w 0x124c23584f490e7 0x260e17289ba92ff 0x1f1a0c8c19100c9 0x12c42f545618ac2)))) (q (q (q (w 0xa5c14d88b68f8f 0xdec2b383d106da 0x19c40aa88ee852f 0x10ac43a436d8902) (w 0xcc4468442b88fa 0x234641687b68ce3 0x1b720c8c31d0321 0xa9a18ec6db0896)) (q (w 0x1a1a10fc21f0086 0xc4439346878a52 0x1b460b186d08623 0x201a2fbc5f70025) (w 0x1b76255878b0e76 0xa6c22c818b0849 0x217a268c4d109aa 0x11cc496472787a2))) (q (q (w 0x115c421433b8676 0x12f625e854e900f 0xadc15e802b0529 0xa9622d82a49087) (w 0x222242fc55307c1 0x1352444c7250e56 0xbd413d418f831e 0x15fc4f740238046)) (q (w 0x1c943ab826508fa 0x135617f885685eb 0x161c3e084fb0c79 0x15fe342872b0d1e) (w 0x44c211836b03d9 0x114437e485788c2 0x19e43db46d78dae 0xcd403646798a3e))))) (q (q (q (q (w 0xd84063835c91df 0x1abc0a586be86c3 0x1adc31a86b88297 0x1b4c22786f8931b) (w 0xf6c2ac444f8b96 0x8417d43db8abe 0x145428381f88043 0x2f217dc00d0ff6)) (q (w 0x3a409e840502ca 0x1dfc12780b3093e 0x116c289809503da 0x145401c804105f6) (w 0xe600682db0236 0x25608d82a3122d 0x2ce13286510a45 0x102435e8113071d))) (q (q (w 0x1ca439d835d1172 0xcfc214851f0d06 0xe1c3a640bd8006 0x15340bc84db0616) (w 0x1a3c2f8825d0a9e 0x1f7c17586830e76 0x1cac10c88370a52 0xcc416541658d0a)) (q (w 0xad4175866c8547 0xe1c29488130a7e 0x1a3c2f885290a82 0x1a0c39d86850e56) (w 0x232440d830b0a3a 0x76c03a81dc856b 0x13dc48f855e80eb 0x9740ac853e8597)))) (q (q (q (w 0x9a415b42fb8436 0x178c18783030916 0x1edc1718972861f 0x182c342872b009a) (w 0x15da198c51b0d1a 0x1dac1878303004e 0xd8c1ae8345068e 0x16d44d7866b1172)) (q (w 0x1cec39485b70b72 0xc3e1da8904804f 0x7fa1aec4690ce1 0xee425041ff86f6) (w 0xee622288ce86c7 0x1a72204c2a112e9 0xb54231449f887e 0x128613287e288c7))) (q (q (w 0x5da2aec0430ab9 0x2343b341778862 0x1bec21c870c8b97 0x1b8c21c86ea8ca3) (w 0x19c631a86c28cdb 0xc2148a131089 0x26e4115469d8a3e 0x189400144a5894a)) (q (w 0x259c13f83608da7 0xd8434886b286c3 0x1ca434785df067e 0x1bb4369851f0d06) (w 0xd86001877d0006 0xd84369c5150d61 0x24cc34243618e06 0x1acc358851f0a52)))))) (q (q (q (q (q (w 0x1bae19f86350d86 0xe1437cc3c30b8d 0xb6c05e8685132e 0x1b0c14c851f0a52) (w 0x17f431a86eb12ce 0x135c09184550cc6 0xab428a840707da 0xa661b085ab0006)) (q (w 0x1b144ad890b0e65 0x10a41b085ab0532 0x265c37c42998006 0x14a437580bd0d0a) (w 0x18d436186c50a3e 0x1bac1de80bc8df3 0x18d436186c50df2 0x21cc0998666817b))) (q (q (w 0xcdc2148299017a 0x48c22a86630bfa 0xab4001836109ae 0x2f628a840707da) (w 0x241c116809703d9 0x115636182998e8e 0x8624980210b55 0x21bc4f188bf1149)) (q (w 0x1d5c19f82cf0736 0xb3e28f86850e56 0x10a4317890905b5 0x82317c3610006) (w 0x18bc13a85150766 0x8605e8361066e 0x1b1405ec5690fcd 0x7600e83610042)))) (q (q (q (w 0x28c3d9840b120d 0x147c34785df0006 0x1a12010c01d0d7a 0x84359440b8c46) (w 0x1d5c4ed83e28043 0x101412f851f0d0a 0x1dfc24a88e902c6 0x10a42b483cd0ab6)) (q (w 0x6fc28f4623866e 0xcfc31186c5037f 0x18d41b080210d86 0x1d2445c46238006) (w 0x1bae2b486c48c5f 0xb6a37cc01d0d79 0x23a426481630b56 0x58e19b849502ce))) (q (q (w 0x79a381c4291146 0x16ac1ae8133026e 0x1dfc35787030cca 0xd8421486c502c6) (w 0x1be421d80210c46 0x861b086eb0006 0x1ca439d83c70c5d 0x147c19f80030d06)) (q (w 0x7435e86710042 0xb3c1fc88a4803b 0x1d5c001839b13c6 0x8628f86850e56) (w 0x4ce001801d0e81 0x4de26185690675 0x101c017c3c7005d 0x7435d88c10042))))) (q (q (q (w 0x1b1441984d70d0a 0x1ca41b08133026e 0x1a0c39d86350d86 0x1884156833f0a3e) (w 0xb6a00ec01d0006 0x2f40b3832b0666 0x862b484290986 0x4f40a181210ab5)) (q (w 0x1c16d801f079a 0x13d4195833304f6 0x69c24a812901d2 0x10a401086cf0de6) (w 0x6ac4bf401f8ad2 0x1b3c37982db0666 0x215c2ae86368043 0xf4c1e680210986))) (w 0x15a41ac88a30efe 0xd24001801d003e 0xc365866c803f 0x21803a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(2,216055242866692),(9,6653432566578965862614287772098630),(11,762659319474213650280250245124),(12,126033652911562739270451205),(13,846777897163235461),(14,110509039476821),(15,9408924945715502440533),(16,8486321995565337600085),(17,116561655931021),(19,37728668508700704392638869975338438162888278786092),(23,6936898552049778977544348784754760),(28,5172586446448372684998147017162884),(33,1148550411634647175),(38,12101532537847171063878),(58,767611684168060962188527058950),(67,53175367061161308051770947012514693126),(68,37782363308647188701167620),(69,9445881510102470025350),(73,14295408692),(74,1148544912465518727),(77,14648255077280830267396),(80,108203030288100962368938063),(87,999920077381402771),(89,36573991008492346556457033),(94,140203907670235),(100,92915712581717),(102,75264155630653003640676503),(105,13909236889828251312135),(111,8782535928677774469136868375380008),(114,10773389486384832880644),(117,846777897163497605),(120,111225750706040102915383344),(124,12101532538946816909380),(129,1396172513025081391),(131,17531416839961858464342022),(132,1040449724912836774),(133,27203967239142594794635270),(146,31133566511758590756855830),(150,9372026980913873535142),(151,89464347903039054343880711),(154,140204444623079),(157,55315034761450421757214855),(159,250091091644622525645818544165),(160,69823472874997517238272169),(165,13577884594527158501480),(171,14093884496544566591535),(175,13134550210374361653293),(176,31133160660864922755940356),(178,13909417057456000319541),(179,9445818464106941382829),(180,95118830026900),(181,9408974517204690960591),(182,2072628),(187,130879428305966674848686121),(192,13134568225872583925796),(199,1144046262788145343),(200,16040190086),(209,132503634845868),(219,1396163716931960851),(221,76775645023141754001875113),(223,69827377963095),(229,680113371110629461),(234,2072676),(236,6287802009404685512048074960191492),(248,136901614297140),(251,136351858475049),(255,1085494518219350212),(256,108202919607636518030991401),(257,49187399129987718660791845226631184389),(258,130870721258093759498174490),(271,77077913371533560258347208),(272,12685058222),(273,16980091054),(276,13134545706772720951337),(277,9298149904035225960588),(288,572025880273813591),(291,1387164214124494893),(299,1004350551364132917),(300,117657878831238),(301,3763586205431351590988),(311,11363685274753373192237),(312,9372026963314640625769),(315,990910679573143685),(316,8892362086603417518213),(324,2039908),(328,3800421137435417001991),(329,13577375657532561621039),(331,1148554810285023433),(332,3712091991949305437612551069933638),(335,8892371093802672259207),(337,72846340893921841952358536),(338,1040457422433755271),(345,126034354081518715711144013),(346,314474553374966073163514363964),(354,65289669010057028514799751),(355,572025877991931974),(357,886442145340542829720847048774),(359,309521583959909493764610760776),(361,224306412503116),(367,1540278906820042759),(368,1085478023464296614),(371,13429734148748914237484),(372,4612077878329112715317),(374,2250741493062791380996),(376,9445818464106941358256),(378,1032479775865302696978226421780),(381,14020966716627682312237),(387,14094753694022032130095),(388,68629144009654251201440942259461283910),(390,9408699765738161119380),(391,16980517086),(392,1148536666665394383),(393,140204444451017),(398,8855337974270226407476),(404,114859316620751259287593005),(408,38388007003775638369280070),(429,51177306289147568795227908702914912262),(431,378322711073669126),(433,1153060606586601646),(435,567642167764628043597491691458048284762148),(437,122608969900183),(438,911231467998003576728762228781),(439,8191327264457543311495),(440,120411020517526),(453,17249017968),(455,63477573957288181621832027826392064082),(456,1085495069048692902),(458,121508518387858),(459,122060556427451),(464,8523301086745326813319),(466,1153060607526371543),(468,14832804046),(470,1153054010255253709),(472,16980353230),(476,99136381775375726545518600),(493,140203706228926),(501,222108194734179),(505,13134550211474074664996),(506,15053052120388346691657),(507,1121528812863422633),(509,7707850503865366739109016880250917),(512,572004987136565301),(513,8458074322377402419127344983253045),(516,1044962121640239311),(517,13909408032113662918716),(518,7708197100478707265419444872773700),(519,2400521),(520,945856316234855744563084771390),(525,309517654545131344502293340220),(526,267426484357436314166170918985),(533,13134644792563942072388),(545,111225787599531549271654441),(551,1117024662406365289),(554,5111620356349706928013187270484038),(561,616563963442890313427863593161),(570,136904835407944),(575,13134590742770001485897),(582,66526292402229),(583,37480722248663321169739820),(584,626470506219291841189572559024),(587,1139543212782469326),(589,945897415875457571913424764975),(590,111225344864161882049978405),(591,37783396483985288355979324),(592,126034354072506568654004260),(593,9445818463005349118121),(594,9298240007367076249748),(605,57180443811892),(606,945896811412547764048678862926),(608,38085258954455229361668140),(611,37783101318059662709833774),(616,76775645059170552631640265),(618,108211478896886720404004943),(620,102763269865144461029916692),(628,107599010140684363212816420),(630,14093884496544566927454),(641,1945622115810689074),(648,14832845006),(662,1319623416538112078),(665,222105577119788),(666,1810638),(673,1720444884228038750),(677,51509674140275275643758341775834628100),(688,309517654655852345189689081929),(696,213856219611140),(697,1121523313090568342),(698,213858904293420),(699,218254266122244),(700,4575301488171192819785),(701,222652312633348),(702,224851335888900),(703,13909408043656387338281),(704,15385147558008749203476),(705,15975452381613688004649),(706,36573843389496062011432982),(707,3547445),(708,1860053722890649650),(710,13208364209916567142451),(711,14315123785353289572356),(712,208915598770235),(713,1040457421293019176),(714,7748761920290473498058605715767332),(715,13577312604388730724400),(716,139104261497021),(717,140204712976591),(718,257522056684620191652565516308),(719,3252517),(720,6247229764068414440926157362839558),(721,1148557008704356527),(723,3252519),(724,30829305680793252013326340),(727,3547433),(728,126941269622481847775969294),(729,14646976032994075500562),(730,217707194990636),(731,222105241501740),(732,224854020571180),(733,9297978738109106020437),(734,126035017979635242799349786),(735,126941712344346214680379418),(737,14610325736477352624168),(738,1085494517682479270),(739,216060075294796),(741,8117540287063462060179),(742,3121461),(745,11363649242107861958661),(746,3383607),(748,38387896201690914952200230),(749,896317493198602372),(751,3547447),(752,558497487125069900),(753,222657145061452),(754,218259904036963),(755,423386199433338933),(756,13577744987886713684072),(757,37782363340203724858834988),(759,544992733677715504),(760,3547457),(761,30829748465705265861550086),(762,13577312604388730724423),(763,8052928732751245404908847303827526),(764,3318085),(766,216060880781411),(767,33853944789819433645621292),(768,3252551),(770,2810185),(771,136905372713161),(772,3481929),(773,3514697),(774,3252585),(775,1878068121400131634),(776,217709342736460),(777,1396163717401862163),(778,99135754523020228232028167),(779,107601666449312979251273769),(780,126034354072493372836585513),(781,1387137825308483604),(783,9408884439711497945257),(784,125355600846953),(786,131952670613609),(787,124826276857168573564903465),(788,3481957),(789,959377234770149510),(793,3514711),(794,16979255381),(795,1026930677478531177),(796,945824577910272770929064509484),(797,34156250045217882449068076),(798,11363757328498919055401),(799,762589200042650530362150666244),(801,762589200042650530363560067078),(802,69824827531319),(803,4612194980714644938793),(804,170430141227058),(805,140751985631439),(806,572025877991710773),(807,127008291610825),(808,9298194951023394496617),(809,1040432131384615062),(810,1121528813870317752),(811,140204713058511),(812,1139543212446818480),(813,38388006967746293205008422),(815,3449191),(816,3481959),(819,1148550411634647206),(823,4464580473187998277652),(824,8322211925),(826,89464975227449398050234376),(827,3481969),(828,572025880273846364),(829,12654934865557425012774),(830,8892303531561723437192),(831,1153061707239080118),(832,8855337975369738035254),(835,572025880273715260),(836,1720444885033402430),(840,170430141227061),(841,9371972920119112179817),(842,1080989268317249641),(844,170427993727014),(845,8412616117600708796470),(846,69215615403939337012158484),(847,107598198429891477224464425),(848,13208364209366677250121),(850,25703686248),(851,9445818455310043119823),(853,136905372541112),(868,31133566511758590756855849),(869,544987237797503031),(870,175930383761456),(871,1035937876733272169),(872,77077544224957612330131621),(873,1876020),(875,9371846801737359761513),(876,5192923292768438699446070352977961),(878,124826276857169123924820030),(884,136905372541023),(886,131956831363177),(890,1080990367828877417),(891,2039892),(898,819252),(899,9298185943824139755625),(900,136901614182454),(901,633902378027517761154866208951),(903,9371981927318366920809),(904,126035128835757662777286697),(906,126457259958377),(908,12618036868861838114889),(909,1720444885033271358),(910,1720444885033271351),(911,59485062437019035182344139724971720708),(912,114860497212369227316109380),(913,1720444882952806462),(914,3416421),(915,9408979020254428192974),(916,3383639),(917,3416445),(918,10920981455021548027940),(919,7748766872050630666602952947908646),(920,14093884496544566927422),(922,17114587340),(923,1396149973036736534),(924,224857711657009),(925,3383679),(926,3137917),(927,572025878327517244),(928,126459139006569),(929,13208364209916567396422),(930,14563606600),(933,30527664611779644701933609),(934,33854018585810625662386222),(935,1544781406935744532),(936,391846156621488148),(937,9445854480807251869865),(938,107598235323379625314820132),(939,3416405),(940,1044962120432017577),(941,459414445824065576),(942,1040450275608436886),(943,1148550411634270377),(944,1720444884831944759),(945,1396198906136027189),(946,210015244755031),(948,1387138925356941332),(949,3320765255823988736044),(950,563016477566214180),(951,544965795038658580),(952,126035128867289459990429732),(953,3416373),(954,1153060609002676412),(955,25692699239112873404039188),(956,983124),(957,257522057164249056065618214932),(958,131956697145449),(959,140200551833772),(960,3514709),(961,1153060607592603709),(962,3449209),(963,126034501659974902867107860),(964,544983389372448788),(965,3383655),(966,2941285),(967,30528992889953937791459348),(968,1531270607113969684),(969,140754468667600),(970,3136320334185749331972),(971,4612231011163079073852),(972,972894631259349140),(973,38388006873147058443141158),(974,1396185707164614694),(975,1720444884832100399),(976,2072660),(977,2072663),(978,1387141674270367780),(979,70126220897290829648175238),(980,7708197100478707265419444872511524),(981,886458763938104537795170590758),(982,1396149973036736550),(983,114362967769224),(984,12147925126),(985,170430141227046),(986,1387141674538803220),(987,1711437685778645084),(988,1396185707164639270),(989,1387177408264028180),(990,104465954168871),(991,633901471333153050184327495884),(992,1711436586065731629),(993,14020088513050473570349),(994,12544240884268099321929),(995,2576175538829833489089161882615852),(996,11437553313092724973609),(997,33854018585804027250196524),(998,14020088513049064480837),(999,11363649245956488470569),(1000,99136086627470547662479430),(1001,267426484283635819374929559620),(1002,1720444882952634419),(1003,1783494178157273166),(1004,945824577910313307724025806892),(1005,11437445226701668032534),(1006,1540278906014556182),(1007,1711436586065690677),(1008,114361021866126),(1010,140204712845502),(1012,1121515618052923526),(1013,455616642962588512646844817481),(1014,14362534021),(1015,309519165813126866775161995317),(1016,1607853794636169276),(1017,109959283875945),(1018,127008090284239),(1019,120411020517574),(1020,972895730301067411),(1022,131954818097257),(1023,8560262142083443753095),(1024,38387490413869084560539692),(1025,108211478896886720403791879),(1026,15384967400829514850324),(1027,1085494519158989007),(1028,1153040266158514377),(1029,1153054010255270095),(1030,140751985574093),(1031,140752186966231),(1032,14020088513050473963580),(1033,4686036011203080978492),(1034,3088727),(1035,108203399250004584214224969),(1036,572025877991956535),(1037,4686036011203080994878),(1038,140202162692246),(1039,846777897162416149),(1040,1040435979809628329),(1041,127558852092039),(1042,1873620046371766342),(1043,9445818464106739998896),(1044,1040432681274491015),(1045,108202919607636519171989542),(1046,25569468520),(1047,70126220906302428157116551),(1048,111225861386506744800010288),(1049,115465033918169381509677135),(1050,13208332683068834390054),(1051,1711437685778513980),(1052,1080973869852729385),(1053,96768231571591),(1054,1387177408666705956),(1055,122060220833990),(1056,1531274456948449300),(1057,6653437518339196800118881595760708),(1059,1148536666665377993),(1060,13208440776058035019846),(1061,114362699612293),(1062,14020097521898996146236),(1063,1711436584052031547),(1064,1720444884831576111),(1065,30829305680793252348968964),(1066,37480832969667857997201452),(1068,504452641725202508),(1069,1040453574210543817),(1070,563016480049553468),(1071,9408915959963369275583),(1072,14430101705),(1073,107598382910852910686052425),(1074,208915598639163),(1075,114861087508177387602452557),(1076,945894393560854487196821340198),(1077,70125667467947571359662214),(1078,37783396483986388941447241),(1080,108202698242201286787850313),(1082,13134568226422474448964),(1083,1697891148070559782),(1084,1148545463832207567),(1085,210015244501051),(1086,881516070503235683983752314957),(1087,1148550411634589886),(1088,1071983720276877513),(1089,1085498367583903945),(1090,968374535333134468),(1091,1022576255403432186992226877477),(1092,126035128867289459990233148),(1093,881451090740431394915691765796),(1094,972895727079120967),(1095,15385052987366054699085),(1096,972895723387936791),(1097,210015244632123),(1098,1153061708514443471),(1099,14021056788617746849869),(1100,33853944789827131569438764),(1101,118209782145156),(1102,51177813418727111886528013115288862726),(1103,222105241526313),(1104,972895730502393991),(1105,1153061707239055532),(1107,1040453574143418569),(1108,70126220906306276918108296),(1109,1441220604396478512),(1110,9187518980837935972488),(1111,981902929958609095),(1112,1085481871150792844),(1113,8560262142083443769477),(1114,574473094970082798742581878982),(1115,9445881515601102094542),(1116,1720444885033402462),(1117,13758578836),(1118,107599010100150317097787465),(1120,1878069770868924493),(1121,7261949420530040992541287413047369),(1122,886464203882927368394676707396),(1123,1711498158918041660),(1124,4686036011203483729982),(1125,206716307038281),(1126,1540282205959020614),(1128,4686036011203349512284),(1129,206716307120201),(1130,13208377720165357969481),(1131,14093884491596093440062),(1132,490943492714561614),(1133,140204713033943),(1134,4464580474287509905430),(1135,8486358059002946240680),(1136,14093884491595489370191),(1137,222852783928990245327164710916),(1138,122060287877321),(1139,1035925232349929606),(1141,28715308972093318854197292),(1142,1787975784867209222),(1143,112711754170504),(1144,108202919607636518232317959),(1145,1153054010657923273),(1146,206716307038249),(1147,114860497212371975625351241),(1148,140752254075085),(1149,1153041915627364565),(1150,37783396483986938697121852),(1151,563012082606710825),(1152,9445818455310043111625),(1153,140753663410396),(1155,544983389372465174),(1158,544987237797478470),(1159,1153061708514517214),(1160,1153061708312993982),(1161,1153061708514320574),(1162,114852565035843692616187925),(1164,14020088513048997437500),(1165,6235508460303348850773),(1166,36875853429412795251048468),(1168,1153061707239088283),(1169,1720444884832075831),(1170,122060287959175),(1171,1121523866067984519),(1172,1396185707164614678),(1173,1396185707164639254),(1174,9445818464106941382825),(1175,1387190602873348146),(1176,206716306792489),(1177,15385134050509878386741),(1178,614090803816416130057866100919),(1179,14093884491595489198127),(1180,140202498285722),(1181,13577312605488242360361),(1182,1711436585126035509),(1183,77380661380308926557970608),(1184,69521425955105635424600198),(1185,114860570999345522087223366),(1186,206716307021897),(1187,8892375597402300121224),(1188,743162666113474610),(1189,140743864459345),(1190,126035018141776923609833493),(1191,1040432681274646678),(1192,118761685901447),(1193,26575626284),(1194,1144046262788145329),(1195,591805464962424588981524570308),(1196,120411020517511),(1197,140203907670238),(1198,1842018980395655174),(1199,11806479219254102499369),(1200,14631444681),(1201,1540298698364862486),(1202,14020088513049064284205),(1203,1040457421293019305),(1204,15385147558008279416877),(1205,1950091627691679780),(1206,14020088508101865996339),(1207,107598235323386772274618404),(1208,1153061708514517182),(1211,103364227653772),(1212,9187564038278109397199),(1213,206716307120169),(1214,1153061707105108183),(1216,1153054010523713741),(1217,418884249006489669),(1218,140754603065551),(1219,140754603008207),(1220,140204713033950),(1221,140203907596508),(1222,16980295892),(1223,108202919607636519910301769),(1225,9445818455310043095241),(1226,12618036865013211799574),(1227,15385147574503235821645),(1229,234198726703366148),(1232,140753663410381),(1233,13577312602188096593959),(1239,38386900045993434027507756),(1240,1071983720276615337),(1242,999917878961954963),(1243,11363649242107862130708),(1246,113945944521174806136946767),(1247,12618144951404268740681),(1251,1148548761762848940),(1256,14093884498193834369086),(1257,7748194943148349920961368431214636),(1260,28715419661567709145317420),(1262,31131795439656287464644612),(1264,161082346160172),(1265,1711436585126027349),(1267,1711437685778645052),(1268,4686036006804967055413),(1269,14094172729670303096935),(1270,11363649245956354228265),(1271,12544240880419607224340),(1273,12544348975607361216585),(1274,12618144960200965808201),(1275,107598235323386772274356229),(1277,122060556402889),(1278,13577312604388730732585),(1279,1441214007326769193),(1280,1711436585126060123),(1281,1711436585125765173),(1284,27203708975711765798461486),(1285,1787940598146211846),(1286,14093884498193834369118),(1287,1441214007326769197),(1288,1441220607819104301),(1290,30829748429675369062522886),(1292,113945870734198511432958029),(1293,4686036011203685048382),(1294,222109872152620),(1296,13208422760010325221414),(1299,792375319181330021054232731685),(1300,13208337187768711503919),(1307,1711436586065633325),(1308,12544240884268099321933),(1317,1015860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712254,get4 s2712254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8410f86cb0d35 0x741ac83bb07a6 0x24b200fc01f0006 0x256c3678429067a) (w 0xc00e801f0ad2 0x4861d3898a8043 0x7c01084c905b6 0x15a419983e28043)) (q (w 0x841d9801f0042 0x2c0038038803f 0xb5c16a89670f4e 0x1bec22587128043) (w 0x4a64a484048073 0x4a434e80810949 0x1a040d783b30072 0x145418e84290042))) (q (q (w 0x146422786950dea 0xc31a801d003e 0x34c1ad412986b2 0x54c112831d035e) (w 0x2fc10782090c3e 0x1a3c0408587016e 0x10a419f851f0f12 0xfb441c8519089e)) (q (w 0x7c34086f50d2a 0x8c1798003003a 0x841a4812904be 0x146422786950dea) (w 0xc214801d003e 0x9fc486402186b2 0x1b2c340412992ce 0x113c34a86f50252)))) (q (q (q (w 0x7400f8519067e 0x217c0f641298006 0xc6416d8383074e 0x44c4d887a70082) (w 0x28c483413392ce 0xeec099868104fe 0x1a5437a80210252 0xd641a48429089e)) (q (w 0xc00e801f0a32 0x6bc28a831c826f 0x28c0ee41438d2a 0x4dc21280f50286) (w 0x1a3c2ef81330d02 0x8409483bb0a3e 0x7c22786950dea 0x10a428c834906b2))) (q (q (w 0x1a0200fc01d0006 0x113c1ac87a71032 0xe437a84290a32 0x183a010c0030c6a) (w 0xf1c1c7412984b6 0x1cec01081150267 0x9c428f86830e52 0x18d422786f50072)) (q (w 0xc214833f0a32 0x9fc25482988043 0x1e2201cc9671362 0x1b8c169810b12ba) (w 0x265c41983bd0072 0xc214833f071e 0x1ca434281b309f6 0x1b0c28f86830e76))))) (q (q (q (q (w 0xe608a80250c6a 0x26c413f84a908a9 0x178a09bc63512ce 0xfac4df838f077a) (w 0x265c30787290e76 0x14a428f86850d06 0xe409b86e30dde 0x10a419f86350d8a)) (q (w 0x4541f684070006 0x7400f84010073 0x18d434e8716826f 0x169405180748287) (w 0x50c0428083000a 0x4dc28f868f0bbe 0x7400f8039035e 0x160918025080e))) (q (q (w 0x1a0c394873b0265 0x1b8436f80398a3e 0x18d408a8515000a 0x7c0018429067e) (w 0x1bec22886d4800b 0x4ce28a86da80eb 0x4cc22885150d8d 0x18d434e80748267)) (q (w 0xb4a09bc0030266 0x257433984bd077a 0x1cec4198133026e 0x1a1434189970e52) (w 0x135c19f85290a3e 0x94203801f0042 0x18d400e800500ea 0xc00286d70006)))) (q (q (q (w 0xe2002c01f003a 0x18dc3838693022a 0x10a419f8635000a 0x1600f801d0006) (w 0x19ac3db89650915 0x214041895d0112 0x6fc38340258a52 0x7400f86930c6a)) (q (w 0x1ec08540398006 0xac41cd89070252 0x1d5c19f878906a2 0x1ee0018445132e) (w 0x1a0c394833f05bd 0x265c01741158a3e 0x1bf416785291066 0x1ca439d8115005f))) (q (q (w 0xcfc28f86850d06 0x7400f802109ae 0x45601c83ed080e 0x20cc294807b0d09) (w 0x147c341873b0e52 0x7c362407b867e 0x4cc3d386b2826f 0xd6440c807b004a)) (q (w 0xfb420384d70852 0x1ca441980030e56 0x265c19f86830e76 0x4dc28f86850a52) (w 0x8401c8115000a 0x1cec017801d003e 0x147c34286830e52 0x7c01084d7067e)))))) (q (q (q (q (q (w 0xe41f68407003a 0xd643d385ba804b 0x7c03a8717000a 0x940018429003a) (w 0x6fc32840058c6a 0x7c00e870f0c6a 0xb6a002c0050006 0x7fc403864f04ea)) (q (w 0x14ac1c38540803f 0xbe1e88924804b 0x22e201cc33d1161 0x106203ac3030602) (w 0xf9203dc17b02fe 0x1d3c4ca41158622 0x12a44914133867e 0xbcc45a41378842))) (q (q (w 0x16743bb41438586 0x5ee21b883082c7 0x22ba0ffc3af04ed 0x17c4513420991ca) (w 0x40c2a5425b8bbe 0xd041a1810a84e3 0x1e5213dc35506a2 0xe7442c429993ee)) (q (w 0x22f414c42b18736 0x129a14cc44909fa 0x279a0b7c16f05f2 0x1cac392848902be) (w 0xb3e2b4899282bf 0x175439487dd03b5 0xbe609c84a285af 0x251a0d1c1a90345)))) (q (q (q (w 0xbce17982f705f2 0x1daa17cc5eb0a79 0x135416943019126 0x232c40a8994863b) (w 0xd6e030806a8677 0x22da1aec2350ae9 0xdec104436185b2 0xe3e43b851c8413)) (q (w 0xb6a1dec2e50f99 0x23ea1e3c95912a2 0x90c2de43eb86ee 0x2262121c531036a) (w 0x1534185876b02ae 0x65c44c41578e36 0x96c3d243f98ed6 0x234006425b8b0e))) (q (q (w 0x14ec30b8356811b 0xf4445144018732 0x10de41689e68833 0x22ca17bc2f7094d) (w 0x1ae2227c45f0536 0xf9a00ec6b7003a 0x22ba1c9c3e50726 0xdec05387f906e2)) (q (w 0x12561e5890088ab 0x1daa251c37f0f31 0x9343b544bd9406 0xdf41d2424d848a) (w 0x13ec3ef45158ad6 0x14f62e687de8a63 0xafc4aa86d11159 0x1d6421081410632))))) (q (q (q (q (w 0x50608981f308ca 0xc643a98553031d 0x79c3ac84210282 0x50608981f308ca) (w 0x63c1b485530a4d 0x10844a78319019a 0x7cc23281e70eb2 0x1582066c1410226)) (q (w 0x1aca0a0c47d0882 0x20420040cd819a 0x35c39287710f0e 0xafe19a880c831f) (w 0x1aba200c8ff0d61 0x33428586b111fe 0x152e10d85b8819b 0x1aea2aec50b0d61))) (q (q (w 0x1002066c507019a 0x14c40e444018a16 0xf9c19a82da8a63 0x14542b0c3b50c96) (w 0x14562b5898d06fa 0x1b0c28780cd0d86 0x1dcc1b340cd819a 0xe64388436781ae)) (q (w 0x33435f436786ce 0x1e3c27e8162819b 0x1c9439587a882c7 0xe5405a457588fa) (w 0xb5419587be816b 0x1174283841f0fd2 0xe5606686550ade 0x2432a837d0159)))) (q (q (q (w 0xb6a20fc0cd000e 0x10241b5880f1342 0x15bc3f6837d084a 0x107c0f280cd08ba) (w 0xe0422780ac86d7 0xdac0038009066e 0x7cc357436b819a 0x241b580aa8813)) (q (w 0x4d4362436b800e 0xf72227c0cd083f 0xa9c19b856f0a6a 0xe4c1ec459d8082) (w 0x152415383370b3a 0x131444280410ade 0x149421284210082 0x33422e844f06d6))) (q (q (w 0x72c35b41e583ca 0x1954361837d0d72 0x113c35981e50a0a 0x1aa20e5c0cd0a12) (w 0x99410c854d0c32 0x146435d87450892 0x1b1429481e9045a 0x142432a86b7026a)) (q (w 0x1b0c283850b0d62 0x72c41483950952 0x15cc35780cd0a0a 0x5bc03541cb8396) (w 0x13cc27a89270322 0x1d940c986b9067a 0x18642f686a904ba 0x99435885370432))))))) (q (q (q (q (q (q (w 0x141c35d84490d6e 0x142411f81f30d5e 0x33422e856f0a16 0x1ae28286c30396) (w 0x72e1c9851107cd 0x1d1435a833708c6 0x146409a86c500d6 0x3342b785090a0e)) (q (w 0x11c14c406b8d66 0x11243048629057a 0x35c0b140cd84ca 0x9a0b1c2650892) (w 0x108a0f2c7d90502 0x110a140c4c50542 0x225c3b54299833a 0xa9e0d787ba8543))) (q (q (w 0x11f4392872b0819 0xe560ba80de86d7 0x1a5c07a873b026d 0x4de29488370f36) (w 0x14cc05280150af5 0x6dc0e381c9048e 0x177c2c387ad03ba 0x1f0c25e40a5835e)) (q (w 0x1aa418380de836f 0x6bc49985030bda 0x8e42948219067e 0xfbc29e87a481bf) (w 0x86429480df07e2 0x91e12b895a81bf 0x24cc1e186a90e39 0x183409b85fd0fae)))) (q (q (q (w 0x14a406f84530cc6 0x32410c82470d8a 0x48c20385190d7e 0x142c35881af08ca) (w 0x1ae437b833f00d6 0x261c29a8312848f 0x159c06484410d6a 0x37c06442578dee)) (q (w 0x48c20382570d8a 0x1ae4358806b0dee 0x3262858289048e 0xd24064898d0d85) (w 0x5d442940c98dee 0x24ac3dc8083010a 0x17c42ef880504ba 0x248c13286ad0d52))) (q (q (w 0x108408484a90d6a 0x37e11c8123080e 0x1cac1f0884d0715 0x1ee42ec85d70776) (w 0x141c35d80df01ea 0x8641cc85290472 0x3241be85050d86 0x1ac40d786f708ca)) (q (w 0x25f206fc06b0a16 0xdf406f86c50ace 0x1fba06fc3990192 0x99420d844109fa) (w 0xa5c35d847d0d6a 0x1bdc09a85070d7e 0x142c358821901be 0x4dc36240c98192))))) (q (q (q (q (w 0x8640d784650192 0x37c035850b0d62 0x24ac04b83748193 0x32428286c281bf) (w 0xbd41a584028193 0x4d6220847d06d6 0x4de1be86450d71 0x744293850b03e9)) (q (w 0x7d62b7845d00d6 0x1ac0fa8137083d 0x1ae28486b70192 0x1aec03584010d7d) (w 0x32435786c30a0e 0x32619682da80d7 0x1ae03585090a29 0x222209bc4cd1221))) (q (q (w 0x122a0fac47d04ca 0x19a40a281950e96 0xbac18585e30e9a 0x14fc38e854d070e) (w 0x96c35186ad106e 0x51610c81af0a52 0x11f444483fb0ae9 0x8e40a242478e56)) (q (w 0x95e411882e828b 0xb6a189c53507c1 0xdd647c880f0c96 0xbd4274820f103d) (w 0x1104132872503ea 0x874137853e8717 0xf661e888f284df 0xbcc13e80070115)))) (q (q (q (w 0x155c1ee89570286 0x5841b24007866e 0x177449986330a56 0xb7404180850bae) (w 0xb6c05187510d22 0x1c19f83bb079a 0x8641f483d90d72 0x141c36186bb02d6)) (q (w 0x1d1435a86b70a0a 0x14640f986bd0d66 0x142c358850900d6 0x1d141fb40078ace) (w 0x1aea003c519000e 0x1ae435e86bf1236 0x1ac0038507052e 0x11d428486b70d6a))) (q (q (w 0x22e39e884c800f 0x141c35d86c5141a 0xeec003806b0d7a 0x15720a1c6bf0d86) (w 0x50e36181430432 0x1cac44489150391 0x14140a141f38ee6 0x19f409c88268287)) (q (w 0xb5418b831b116a 0xbcc16d4139866e 0x4e419b83e70726 0x11c42b783810d56) (w 0x4e635a85090286 0x1ac35e89e90ab9 0x79c39d89ea8287 0x196c40880f50d2e)))))) (q (q (q (q (q (w 0x141c35886bb0432 0x50c38486b30a16 0x1b0c294806b0d7a 0x181c35f41438a0a) (w 0x1b1435a81390286 0x25b40f94007800e 0x1daa09cc47d0e56 0x3fc39641438682)) (q (w 0x8be117835c83e7 0x9f642383d1116d 0xa5e1db83790b95 0xb56240849d07fd) (w 0x25e216ec5170d61 0x214427242f3879e 0x89435843178966 0x39e07386b0844b))) (q (q (w 0x1ac20e7c1cf0d61 0x23c35840eb81d6 0x7be0f786b0811f 0x7e2076c0ed0d61) (w 0x6f407941f9837a 0x89e11386b081e7 0x1ac2110c2210d61 0x1fac358401b8036)) (q (w 0xd763d886b08637 0x1ac21b2c6530d61 0x2084358430d861a 0x8ae0de822a86f3) (w 0x129209dc13b0d61 0xe2c35841bd837a 0x9b43c885d28703 0x165443e813e8717)))) (q (q (q (w 0x1a143928757087e 0x12c42a784f70e46 0x1a0c39d85510966 0x278c24d81b6827f) (w 0x1cac294847d137a 0x19dc341873b0d0a 0xf0412641b78d16 0x23040db424d8792)) (q (w 0x3543b741b7887e 0x640e640d5810a 0x1a3c2c38685010a 0x13d417784048033) (w 0x214450442ef8926 0x26f42718a0103fa 0x19dc342872b086e 0x1cec45c88c90d16))) (q (q (w 0x14a428e8a190d06 0xe4e35288b883fb 0x1aec35f877d11f9 0x158c1bd827c876f) (w 0x1dac135836a84fb 0x11f439589e30bd6 0xf661bd88a886d7 0x8840c1818900d9)) (q (w 0x2584327836087cf 0xd861e883e511e6 0x3921f7c2130a95 0x39623e848513c2) (w 0x14c2090c3cd0241 0x2321f8c7730e56 0xa5c22a408d84ee 0x341bd81fe84ef))))) (q (q (q (q (w 0x7fe13b837b1142 0x9de14e82c506e5 0x9cc13b808d0945 0xdca046c37b065e) (w 0xf1c0558371115e 0xf2c16d40ab86f6 0x7fc05540af815e 0x2360468861015e)) (q (w 0x6d4055c52913a5 0x2361d7808c815f 0x279a0ffc3d50aad 0x34410e812b02b2) (w 0x9de0b2851e81a3 0x45214bc4d11101 0x2d405f411587a2 0x30406181da853b))) (q (q (w 0x3f404f81dc8183 0x1c9444584a0813f 0x36409885ad0187 0x36613284490092) (w 0x122a061c2650185 0x22c4e840fd85d6 0x776117858e8117 0x5fc1c7422f8f4a)) (q (w 0x35c07e417f82fa 0x161c0a3883d1406 0x3f6342872b0d1e 0x51e39588c70809) (w 0x15f2162c5691225 0x574271432f8056 0x66e10b819b038e 0x2172083c031020d)))) (q (q (q (w 0x27ea1b8c76b0bd6 0xe3e1e8837386f6 0x2fa1d7c23d126d 0x216a1e3c05d011e) (w 0x13821fbc3d106f6 0x256415443fb8642 0x2882154c37d0fee 0x1e2c25583171346)) (q (w 0x1a2c33b86830e76 0xaf41458a0a862f 0xd3c44b83310686 0x19e4173848b06aa) (w 0x1a1439587570872 0xb9e465868d0c16 0x22642ff830b1125 0xf041e482d28687))) (q (q (w 0x21440ba8a208803 0x1ac16c82a882eb 0x1eb401687368553 0x9ee476827a805b) (w 0x164414989bd06d5 0x1cac23e85290f82 0xa4e34586770d0a 0x236c3f285990a8d)) (q (w 0xe2a16cc3b50ac6 0xd0442a436b810a 0x1d5c40283530432 0xd2c3cb885486a7) (w 0xe2442a438b8682 0xe2c1a788870b12 0x1a0c1a981c50386 0x57429186850eae)))))))) (q (q (q (q (q (q (q (w 0x70e14a83b882bb 0xa5615e82ff0771 0x4ba07cc0f911c1 0x99435d412f88a2) (w 0x143c4c642ff86aa 0xa401883b886a7 0x75c1a389948713 0x6bc04341d784e2)) (q (w 0xd1e18681e684e3 0x135c12086d30ef9 0xb8435a438b8d8a 0x188422281ef0226) (w 0x1afc36986bb0482 0x144c3a0824085c3 0xd0c31c43b98d86 0x184442c85f68807))) (q (q (w 0x12d41e18308881b 0x1d639d872900ea 0xb8636182e10771 0xe2c17080050d6d) (w 0xd641a986c50d86 0xc26289874085c3 0x12ac3c5873b0e5d 0xee64bd86ae8717)) (q (w 0x74422384450eb5 0x99442143c3880e 0x187419388830d6a 0x18442e3860b0c02) (w 0xf0434684a9090e 0x147446488d10792 0x1435c83c31036 0x8b4193c4070d7e)))) (q (q (q (w 0x16cc03b83508837 0x16d4400838d0b12 0x122410c82130eae 0x1a1434184b7090e) (w 0x147446488d11026 0x1af43a083e91036 0x14a40e8822d0836 0xb0423b407787da)) (q (w 0x48c27783df00da 0x64c0c6819f067a 0x164412e825508f6 0x17ac2e083ef03f6) (w 0x1cac0af85c705a6 0x12a425a84b70be2 0x23241dd868f0d0a 0x1d041f4881b0a3a))) (q (q (w 0x152428c822d0d7a 0xe741cc83ed0d7e 0xac4421415f8736 0x1f5c35a860104ca) (w 0x12a418588830c16 0x206c28e88c90d1a 0x1ae40af84070786 0x1afc1168077000a)) (q (w 0x101c13b86d280ef 0x3402a827882bf 0x6361bd89b506de 0xb9a0cfc59105f1) (w 0x14ec1f785b50cd6 0xe7444c41fb8426 0x67c0fd8813004a 0x12dc0c686b50872))))) (q (q (q (q (w 0x153c2a683bb096a 0x17c4395873b05f6 0x147c34786850d06 0x1af429480050d72) (w 0x1dc35f86bb02be 0x86416e4077845a 0x1adc294854102bf 0x101c184418d80ee)) (q (w 0x57c46c8436833f 0x232425a818d070e 0x206c28e86850e56 0x1dc35b822d033e) (w 0x1aec22286b482bf 0x57c13b82dc831b 0x1de11680770d6e 0x1df437681bb0c49))) (q (q (w 0xa4c16e86b682bf 0x12ac0b286d30d76 0x135c0af88c90a3a 0x1de116854900ee) (w 0xb942dc8641073d 0x16440afc1970a56 0x1cac45587df127a 0x147434786850be2)) (q (w 0x1adc16e8219076e 0x11f426b877f02a6 0x8b403b86c50d76 0x7ee10c81388377) (w 0xc341b280a906b9 0x11e40f0842084ef 0x187419282ad0702 0x12a42cb88670b8e)))) (q (q (q (w 0x1abc0a5819d13fa 0x19dc4f181fb04ee 0x1a1434587250e56 0x1aec23e84d70a32) (w 0xc35c80770d8a 0x1f820a5c5230376 0x9fc02282bb063e 0x3a4152813d0322)) (q (w 0x44c22d89b112ce 0x257c0c986af0eb6 0x1a342f8860b1156 0xc35c85230d1e) (w 0x116369840703a2 0x1140ddc5130d6d 0x1b143bf822d0296 0xc0dd404580ee))) (q (q (w 0x24f429589828297 0x10ac05082dd0fbe 0x1adc0a586bb08fa 0x1a1439587250006) (w 0x1af428e86830f16 0x57c49e40a1808a 0xd2416e88ab0fbe 0x11f42c8868f0be2)) (q (w 0x1474342872b0d76 0x104c0cb81068297 0x18ec14c84e3082a 0x52c35b89e304d6) (w 0xfa423e842b0b22 0x1cac39281d10d76 0x19dc341878b0d0a 0x1ad20a5c51d0d16)))))) (q (q (q (q (q (w 0xbf41908535071e 0x138c27081970ed6 0x24f4369415f8c76 0x16444f1815f073a) (w 0x13fc07181c68377 0x89435a88d504ce 0x10140b8846d041e 0x16d4074805f0b3e)) (q (w 0x64c0cb83f90d5e 0x97c1f684e51276 0x7860a9863b08f6 0x17c413bc8ab0da5) (w 0x1af40a5851d0d1e 0x1b143bf8153008a 0x1ed213cc22d00ee 0x161c1098865069a))) (q (q (w 0xa96342872b0d1e 0x83c0f082d106e1 0x17c0b88225054a 0x65c26f86af01d2) (w 0x120c13c8193033a 0x1a3c2c381bb08f6 0x1a0c3c586850e56 0x1ae428e868b0cee)) (q (w 0x11435e814b0142 0x1dc362877f02a6 0x14ac48c40e9845a 0x23b4018841282e3) (w 0x16042da84f71442 0x86439588650a82 0xa3c2c681c683c3 0x167c04288ed01c6)))) (q (q (q (w 0xa2c141808881c7 0x20c1b986b5056e 0x7841cc8019100a 0x22ac0cb84db07a2) (w 0x1a3c2f886850432 0x1a3430586830f16 0x1b4c0f0c6b70a3a 0x137c13b427982a6)) (q (w 0x147434785f104f2 0x1af40a580a10d72 0x1b143bf8153008a 0x1adc074822d00ee) (w 0x1a1439586b70376 0x1ae428e868b0cee 0x11435e814b0142 0x1dc362877f02a6))) (q (q (w 0x8b40a58513045a 0x1dc362877f02a6 0x72022c0450d7a 0x1ad408480a18a26) (w 0x1bb4312844b0226 0x11626b80450efa 0xcc03281911309 0x15a402f87e100de)) (q (w 0x9740c98033867a 0x19628e868f0be2 0x1dfc02280330d7d 0x68c03b86c504a2) (w 0x1afc03b86c5049e 0x192c0e54033808a 0x1be2b7833d06fa 0xcba03bc42f10c5))))) (q (q (q (q (w 0x3a615e82b7001e 0xadc007802b1335 0x64117400f857a 0x1a3c2c38153041e) (w 0x42611c81648057 0x52e3ab872b0e41 0x147a0d1c3cb072d 0x3b435741bb8816)) (q (w 0x8be226800281db 0x5da13bc4330005 0x191c35741778f16 0x161c3b44007800e) (w 0x177c1ca87ac84f3 0x248c18587ca8507 0x882147c4fb0faa 0xaf60f781e7021a))) (q (q (w 0xf4c16d833506b5 0x62c0c489c7079a 0x7b4473811f029a 0x1b040f881ea8317) (w 0x62c1288033023e 0x62e2ae86c0823f 0x1cd42af42c18066 0x6a4196833509a6)) (q (w 0xdc02f883b00d2 0x1ebc16d41a9807a 0x1b2168c2c5067a 0xb440d688ef0192) (w 0x6a40a8820d0162 0xdc01e81170442 0xde08f82c103da 0xb7435b80050315)))) (q (q (q (w 0xdc054803d8d72 0x25dc14e406d9496 0x2c60a7822500be 0xcd416d83cd138d) (w 0x19c0348185065a 0x32419e81ac8193 0xf2033c06700d2 0x19c02e800d014e)) (q (w 0xb7400e86c0807b 0x3402d80a70aba 0x15a443686be80b7 0x1b04369855b0d76) (w 0xf4435a855d0d6e 0x16c3f6805505ba 0x2c43bf86bd007a 0x1fb41e889c6807b))) (q (q (w 0x32639a89c680b7 0x16c006807f1176 0xd74058803d0322 0xde525803700da) (w 0x544006807f0419 0xaf408680b101d6 0xd74186834703d2 0x39c09d403d83de)) (q (w 0x13c0f3877f034a 0xdc0f7803d0222 0x19c03080c8806f 0x12a401a803b0162) (w 0x24c34586770532 0x292c00286b70772 0x1b0435d86b90d7e 0xdc369806b015a))))))) (q (q (q (q (q (q (w 0x10421340358d5e 0xd426180ad007e 0x154c1894035806e 0x24d41c180950aaa) (w 0xd7407385db0742 0xc343bf82dd011e 0xd40f783790ebe 0xd601b86d300d6)) (q (w 0x1dfc1108169039d 0x157a01dc1e304a2 0x2e429a84cd07a6 0xf4c45d82da807b) (w 0x884267855f079a 0x1f403f803b007a 0x157a01ac037006a 0xee1e38535099a))) (q (q (w 0xec11084cf0abd 0x1b040068a4b0066 0x29c1e8803700d6 0x1ad201ac0350152) (w 0x20741fb86b7093e 0xf635f806b0d82 0x1741e3824f0169 0xee1ae800d0076)) (q (w 0x1c406c812f1335 0xf401d819d05ea 0x3d435d86210d7e 0x1a3c2d7868507a2) (w 0x1ae41fb86b51262 0x88416e86b7000a 0xcc0f6811b0232 0x1b0452586af0da6)))) (q (q (q (w 0xf4443f836500d6 0xb7435b80050d72 0x1ac3608a4b0066 0x1afa01ac037006a) (w 0x1ad424f81890072 0x6c02a820f0442 0xcf41f3401b80ba 0xa4c1cc86bf078e)) (q (w 0x1ad4222831b128a 0x6b201bc6b70036 0x64407588df1106 0x212c03483e70306) (w 0x1aec00d80370672 0x2a400686d300ba 0x7a40f380b1014e 0x1b140b686c30066))) (q (q (w 0xb8435c82dd0d6e 0xcc525401b806a 0x6c1ae80a903d2 0x6e01a82e10d72) (w 0x62a01bc2e10d71 0x1b4c310401b8036 0x6c0f886c103de 0x14741498a4a8073)) (q (w 0x1b1401c82dd0d6e 0x6c0f886c1006a 0xb6a01dc6d30d76 0x1dd401ec3cb079e) (w 0xfe113830f0ada 0xc9c24380ab0d79 0x28dc11f87b710ca 0x6e430740418a52))))) (q (q (q (q (w 0x27bc1f480ab001e 0x1ad413280cd1086 0xe743eb83730c02 0xf2402083990562) (w 0x14a440d8a370776 0xec35f803f0d86 0x1cec30586d30d76 0x1a3434587570e56)) (q (w 0x1adc28e86850d06 0xdc170823f05ba 0x7bc35780350d8a 0xe400d81f10d82) (w 0x6e2b68774801f 0xd61bd856906c1 0x202201bc4730d5d 0xf5c42d403986fe))) (q (q (w 0x1061bd83608077 0x1072027c06b116d 0x15a420c4055885e 0x186046849080b7) (w 0x7d2033c4450165 0x5e40ba40698882 0x1c610c83f080db 0xa5203ec529060d)) (q (w 0xa3403a408f888a 0x24e0ac83f880eb 0x253204ac18f06cd 0x494053c0770a72) (w 0xfcc09984bb07d2 0xcfc4ca862d0e4a 0x2a61328671085e 0x1aba056c1a70d5d)))) (q (q (q (w 0x116c35740b188d6 0x2d623686ae8167 0x1aba064c4610d5d 0x6ac35740cd88ce) (w 0x39e0d086ae81b3 0x1aba02cc0590d5d 0x144357405380a6 0x3ae08786ae80a3)) (q (w 0x1aba086c1130d5d 0x15c35740ef81de 0x43e09e86ae80af 0x7e2088c1230239) (w 0x1e344b741138246 0x1a3a08bc3e9106a 0x8641b3411992d6 0x44208dc51d0d0a))) (q (q (w 0x5f41474111830e 0x28dc0ed81df036a 0x47629482391246 0x36408680c9021d) (w 0x48e19b83d8823f 0x1544092c3c909b1 0x542097c4f90a5e 0xbca056c0ad01ce)) (q (w 0x12b41fd413386fa 0x4f63d086c28277 0x135c2a48021037e 0x402482028043) (w 0x252000c5a70136 0x85c507404988fa 0xc5412b886a812b 0xa6c440845909a2)))))) (q (q (q (q (q (w 0x46e223811a8137 0x3602b80510019 0x147404082470d09 0x11a415140518cde) (w 0x223436e405784ea 0xbb20a7c73b11ae 0x1cec08e41598132 0x1a1434185df0e56)) (q (w 0x19ec16f411d8d1e 0x406143843d0202 0x184c0818283010d 0x6bc12d802d04ba) (w 0x161c2ef85f1046a 0x5a610a87b4810f 0x1c620bac1d303ad 0x1a0c394833b018e))) (q (q (w 0x12dc34441798a3e 0x277438f417d847a 0xe6c29c891d0366 0x1e040c083510912) (w 0x173c2e8878b0c52 0x734135826d0b92 0xfa421880d70ef6 0x23aa0c0c671067e)) (q (w 0x15343a188b91452 0x60e29483e91002 0x1fc424480dd07fd 0x19fa0c2c21d0912) (w 0x61e1ea83ab072e 0x5de34781770d05 0x1b6208cc1190a39 0xe420c4c0d70eaa)))) (q (q (q (w 0x1eaa075c0c901d6 0x1e2c34785df01fe 0xf3c353418b8d06 0xf440178940831f) (w 0x6461e8855a805f 0xb6a0d0c3ad05b5 0xfac0d041a59016 0x25820d0c3771016)) (q (w 0xdfc1f283e10746 0x5a01cc0390e6a 0x2354071859f09fe 0x38e31d876b0b6a) (w 0x69e37280030dcd 0x1aca0d4c73905a5 0x5447141ab801e 0x8dc0828270835b))) (q (q (w 0xc541f141058d32 0x158c39388db076a 0x1ae436181b987a2 0x28a407141bf800a) (w 0x1c40e4848509fe 0x1cac10c817102d2 0x4ec1458088839f 0x1f0c24282cb0a8a)) (q (w 0x86411880e28277 0x13fc145889c83a7 0x524514807b02be 0x73c041813b03a6) (w 0x1d5c47b821902e2 0x137c0f0413b8e56 0x65c0718591054a 0x11409d88ab012a))))) (q (q (q (q (w 0x17c435f86b311ee 0x1a0c3c5868f0b0e 0x643ab868b0cee 0x1a14395821902e2) (w 0x9941db40e38a46 0x38e10c80e307da 0x20c35f886d0209 0x177c2f880e3054e)) (q (w 0x148c10c868f0b0e 0x6fc35e86b907a2 0x38e35a86f5000a 0x278c0af41059496) (w 0x1af443687048277 0x38e08280e30d7e 0x1ad2082c0050d71 0x131a071c6b701c6))) (q (q (w 0x13f41a287df11aa 0x1cac0bc823109f2 0x1e2c143807b0d0a 0x263a0a4c8d30d06) (w 0x13f445587df09b6 0x17c40bc814909f2 0x1e2c342872b0d1e 0xb620a4c8d30d06)) (q (w 0x16e02d86c30932 0x195c16c8187092d 0x38c2b4805b0d86 0x64202dc0050d72) (w 0x16c07185690066 0x55447685c282bf 0x644116825d005a 0x19bc3d286bd0206)))) (q (q (q (w 0x161c0af86b3035e 0x148c34785f10bbe 0x864071856909ae 0x10e435e415580b6) (w 0x1435c86b502aa 0xf442b4855a82ab 0x132c490825282bf 0x15a41d381ff1272)) (q (w 0xcac49f418787a2 0x2c407682ef05b6 0x5540d540b18ad2 0x129c26484f081db) (w 0x268405882db067a 0x8b412e8193030e 0x7441e885690ab6 0x53411b80648323))) (q (q (w 0x1a3c2f885370322 0x6b417f40658a3e 0x1dc06188c50a76 0x99446089f307d2) (w 0x30e39287570d76 0x3640af81870161 0x19410d80c303a2 0x1a140aa80e30d7a)) (q (w 0x1a3430586830f16 0x1ad402d80ed0a3e 0x1adc00286b90e2a 0x196254855e80b7) (w 0x822058c27d00b5 0x1644fd82c9074e 0x2d4061c37b0672 0xb541168064816b))))))))) (q (q (q (q (q (q (q (q (w 0xfa42c8813b1422 0x2d435d88c108fa 0x1c9439586770d7a 0x1a3c342868b0be2) (w 0x16c36183d10a36 0x139a032c4d70162 0x2c64f185970542 0x19402d80350d7d)) (q (w 0x1bb2032c0030d72 0xd602d8065006a 0x6ec342825f028d 0xd400e40658a3e) (w 0x70a01ac6b700b6 0x162c4d1804b0642 0x15f42b885a90c06 0x8dc1c487370132))) (q (q (w 0x1a040d3405b8d32 0x2d601685a08133 0x8ac05f81530056 0x33c0de84050046) (w 0x1db410c80810106 0x143429a86c3054e 0x2cc1f686b3035e 0x1a3c2c385df006a)) (q (w 0xd405988790a46 0x16a015c6bf0fe6 0x1ad435986bb06d6 0x161c2ef8005080e) (w 0x182c34287570d1e 0x148c34586770d1a 0xd401586bf0d2a 0x54c0ee80b48057)))) (q (q (q (w 0x6f420280230456 0x24bc03280830732 0x86415380cf0032 0x2cc28686c30eda) (w 0x177c0d7803507da 0x26428f868f0b0e 0x7ec36140238056 0x1a1401186ff06a6)) (q (w 0x1bc4380851f0896 0x7b2011c0050056 0x17a4087402b821a 0xda4077805307be) (w 0x14d433b802b1136 0xcc469844b0d16 0xf4436186b50d7e 0x12a443c84250a1a))) (q (q (w 0xd408680b30842 0x15e4270402b8046 0xb6c23d838500ce 0x93c254836305b2) (w 0x1f9446d859b0b46 0xf4435d86c30ac6 0x14e291868b0cee 0x14c10c81390d75)) (q (w 0x1ad435f85230d0a 0x8c01a802b0d2a 0x1ae2011c0050d72 0x1401a802307ee) (w 0x15a41e8890e8047 0x8e01a8023020a 0x12a015c2650269 0xa1424080e1081e))))) (q (q (q (q (w 0xc8400887d10bea 0x292a025c265011e 0xe0435d40538046 0x14b4070405b8d7e) (w 0x52c10d804b002a 0x1a423e82f509d2 0x182c39286bb04ca 0x1a1434586770d1a)) (q (w 0x1afc1fb86950a36 0x14c36983f70d6a 0x12e0828023006a 0x5bc10582070175) (w 0x13ac05682f712e2 0xb6c19982f102ce 0x15a40b686d302d6 0x12c26180c9017a))) (q (q (w 0x8e35b8023006a 0x280c27c80d31429 0x11f41948811014a 0x1a14395868f0b0e) (w 0xb6201ac2190a3e 0x262425484e308f6 0x10ec0ce86c307a2 0x8c47a868b0cee)) (q (w 0xc841b986b48097 0x18ec17e893b0a6a 0x8ec0588483098e 0x257c0b8819d0462) (w 0x17c41e882190afe 0x1a1439587570d1e 0x10ec025868b0cee 0x1af435f802311ea)))) (q (q (q (w 0x23b431f404b820a 0x11c14282ba80a7 0x56412d40478642 0x1a6411b80f70e6e) (w 0x1960d785df013e 0x6744ff878309c5 0x1a3c34585f10cee 0xec4254822d0a46)) (q (w 0x158c2cd88db0fca 0x1b0c011844d0096 0xdcc02386b48097 0x14c26382fd0a6a) (w 0x8ec11889530162 0x182c33b88ab02e2 0x17c42c387570e56 0x1a34345857f0032))) (q (q (w 0x1134291868f0d0a 0x8c1e88219033a 0x1ae200cc6bf0096 0x64011804b845e) (w 0x1a6002870080cf 0x2c200cc01900ce 0x19d4257801101ca 0x16bc0ce818b03e6)) (q (w 0x19dc342872b0eae 0x1a3c2f88a110d16 0x27fc109844d0a46 0x113428d868f0be2) (w 0x19e00c81aa8023 0x2394327803b05b5 0x4435e403b86f6 0x19c00c82370d86)))))) (q (q (q (q (q (w 0x1b4a008c1b90046 0x1ad4525805b0032 0x113428e86850032 0x8c03381d103ee) (w 0x441e8803b0a32 0x8c02580118d7e 0x4635b801100d2 0xefc26084c709c5)) (q (w 0x6d407b80ff060a 0x1ecc50882d70b0a 0x113411b80a30c92 0x1a3c2ef85f10d06) (w 0x6744bd868b0cee 0x8ec02989528033 0x199c02181108047 0x10e10c85ee8077))) (q (q (w 0x213a025c89505b5 0xd340e64053842a 0x86406b87110c32 0x4841d9804a80b7) (w 0x441e885691206 0x4a008c6b7020a 0x8b42af404b8bf2 0x207404b86b30e6e)) (q (w 0x19e008883f0632 0x1afc36180450abd 0x148c34785df00ce 0x4441f83191312) (w 0x441bb802f0dea 0x11416e8010808b 0x1140468010808b 0x19e2898010808b)))) (q (q (q (w 0x86403380510d75 0xddc28786c30d7e 0x1a52028c6b30022 0x11445380510a26) (w 0x2441ab40518022 0x1b0c10c83b704be 0x143c00885130752 0xddc3fa881d1136)) (q (w 0xb74008804500a2 0x15a40d040458022 0x1aea022c011008a 0x19e08d80518a26) (w 0x5a022c3d10089 0x154200bc57700e6 0xbb2034c24902fe 0x1f2411c825b005a))) (q (q (w 0x125415440738bbe 0xc44027408f8ade 0x13e2b383d107ba 0x53a048c98105b5) (w 0x26611c85d50ec6 0xe641be856b06e9 0x15bc0478090813f 0xdf4027408f8266)) (q (w 0x23e1be808e809f 0x141c35d823f0115 0x1ac35e82190d7e 0x13c362408b811e) (w 0x27c361808f0116 0x15b40d0404f8732 0x13e02786c08117 0x16d2047c4b30f8d))))) (q (q (q (q (w 0x182048c215043a 0x15b41d28659115e 0x6bc4db406186f6 0x28e0e284a0813f) (w 0x1582052c37d0d81 0x1b0405282a90ad6 0x1cec11f89d0815b 0x1b1410c88370d2e)) (q (w 0x1afc361806b0d7a 0xbc2b381148163 0x29405680b100d6 0xa22017c6c1009e) (w 0x864003c2ad000e 0xbc36085050d86 0xafc0d2402f8d7e 0x1b041be82a90ade))) (q (q (w 0x1ba438d40a5805e 0x150434b873b047e 0x1b1436185290432 0xbc0528505009e) (w 0x1594020404f8d82 0x1b0401780a5009e 0x4340598420805f 0x20dc46c853e8083)) (q (w 0x9fc2c9404f8a52 0x2b603586bc814b 0x4f2058c50f0d85 0xbc35c80b58ce2) (w 0x2f601786b88177 0x1ad419f8287058d 0x2ec05e8779015a 0x252c3e940cf8d82)))) (q (q (q (w 0xfa413280550282 0xa1c21a833f08fa 0x1b142b385070d76 0x2ec05e8779015a) (w 0x1c35a80cf0d82 0x1afc05d82190d82 0xb14264870a800f 0x7241af87a480ab)) (q (w 0xba433840ad835e 0x2ee01786b90ef2 0x1f1205ec5070d81 0x1d5c3928805014e) (w 0x3d408b88350cba 0x2ec359840903d6 0xfa4054842f012e 0x86405e86bb04ca))) (q (q (w 0xcfc338806b0d7a 0x1b0401786b90ef2 0x227c03185b0814f 0x190c011865f0972) (w 0x40420b810b0af6 0x99c27f81b313ba 0x20140e4861b02d2 0x19c410c833f0ee6)) (q (w 0xbc35c82870ef2 0x1b0403586bd087a 0xeec4814023814e 0x18e19f862d0e32) (w 0x10f416f86050c29 0x20ac09381c68153 0xae4462830309fe 0x18c43048661056e))))))) (q (q (q (q (q (q (w 0x2a404483c50e32 0x8c0418085069a 0xe641cd80630ee6 0x864003856f067e) (w 0x1ae414387790ce2 0x1ac35e843d005e 0x1b02011c0a70d82 0x8c36440638512)) (q (w 0x1b0403586bd00c6 0x29c01786b90ef2 0x1f5c51c86108047 0xf142eb88ed0eae) (w 0x179c3488751077e 0x102435981af0522 0x1ac35e833f0d56 0x1c01182190d6a))) (q (q (w 0x1ae43bc86710d82 0x2092053c063005e 0xd341ee81610c32 0x19c41cc839d0736) (w 0x2140418431067e 0x2ee39f86c48153 0x2a405d816b0395 0x6043a2856f066e)) (q (w 0x86403183ed014e 0x1ac35e86b508de 0x1ae43bc86710c6a 0x1b040038023005e) (w 0xb0c3ff82aa800f 0x210c07486028047 0x9140628204805f 0x1a3c10a81b110f6)))) (q (q (q (w 0x18e29486830e76 0x1ae20981070829 0x1a0c39d80c700d1 0x90a034c00711a6) (w 0x1a450a82110182 0x8e44948095005a 0x17c434281af0f3a 0x1c469868f0bbe)) (q (w 0x13e42978124805b 0x8fc097854c80d3 0x1a143ab80410952 0x1afc46986830e76) (w 0x1adc00380450d8a 0x29e35e86c30a1e 0xd041aa80f90bc1 0x1aec4f7826508fe))) (q (q (w 0x1d5c15687fd014e 0x1a0c39d86850e4a 0x1afc469868d0c16 0x1adc00380450d8a) (w 0xada053c6c30a1e 0xf243b5832304c2 0x2542a685510a5e 0x9fc0b98893047e)) (q (w 0x1042c9812d0952 0x17c415687fd0166 0x182c341873b0d1e 0x1b1435f88d30d1a) (w 0x1adc0868007008a 0xc02020c6bd0a1e 0xf24017832309ba 0x4fa017c1970782))))) (q (q (q (q (w 0x1cec43d854f0a5e 0x2a611f80070d06 0xbc12e80f10145 0x99411f80950152) (w 0x29c04180410d76 0xb4359850f0d6e 0x1a1415687fd0d86 0x1a0c39d868f0be2)) (q (w 0x1a2c33b868d0c16 0x11436286bf11a6 0x592016c0070d72 0x1b14016802f847e) (w 0x1afc46986b9008a 0x294013402d800e 0x1f0435986bb0906 0x21344f3807d0466))) (q (q (w 0x1ff40b285290212 0x1a3c2f886bd055a 0x1a0c39d86850e56 0x1afc469868d0c16) (w 0x1e8c3618219000e 0xd40284027805a 0x86435f8007010e 0x14201ac7a30d86)) (q (w 0x6a2020c07108fa 0x21e27084e30642 0x14ac04384a907b5 0x204412382630b22) (w 0x144c35d83b708fa 0x1acc01980410102 0x86401386c5006a 0x1e8c00286c30d6e)))) (q (q (q (w 0x1a2c3958677005a 0x1ff4469868f0d0a 0x9e35f8007055a 0x1adc00b808509b1) (w 0x13e4297859f0792 0x66c2da88d706ee 0x24a404c88f11246 0x177c0d781030472)) (q (w 0x1a143ab868f0b0e 0x224c34586770f16 0x1ff428d86830e76 0x11436284ab055a) (w 0x9c35f80070d72 0x150c0348730802f 0x1cec3428757047e 0x1b143fe851b0d06))) (q (q (w 0xb635f8007008a 0x41c2be83f5062d 0x1b741e083c90062 0x8fc2a180950716) (w 0x1adc0168083010a 0x1a3c2f880170a1e 0x1a0c39d88930d86 0x1ae402286c50956)) (q (w 0xab43fe80270a36 0x1ada00bc0070d7e 0x13e429785e30566 0x26449185b706ee) (w 0x1a3c2ef81af0206 0x12ac341873b1126 0x1b14342872506da 0x146c3458677008a)))))) (q (q (q (q (q (w 0xd3c3d0402d800e 0xebc15780f109f2 0x1ac18b806d0f3e 0xfa442488d5005a) (w 0x1b0c449801706da 0x1e2c34287250eae 0x1a2c33b86830e76 0x12ac15687fd0a36)) (q (w 0x1c35c80450d8a 0x93200bc0270d7e 0x14a44e88a190f86 0x1a143958017141a) (w 0x1ff428d86830e76 0x11436284ab055a 0x9c35f80070d72 0xab43fe8148802f))) (q (q (w 0x9c35f8277027a 0x2c200bc017000e 0x1b143fe851d0212 0x192013c007008a) (w 0xab401386b701aa 0x5c00389310d1e 0x1b0c0b181d4804f 0x5cc12a402d802e)) (q (w 0x226c0f485f30416 0x4c4095805d0052 0x2040e280bf0172 0xed41078211005a) (w 0x1adc11f809513fe 0x67401386b30a1e 0x1ff428c86c30226 0x16bc2f886bf055a)))) (q (q (q (w 0x1b1400b89310d1e 0x142013c007008a 0xa635f83770092 0x12c404788410ed5) (w 0x5a42dc84010726 0x6c4094402d800e 0x1cec40d81570792 0xe4a018c529000e)) (q (w 0xc4122824d011e 0x1a1c21b81710696 0x1c39585290f86 0x11c0a1860e8063) (w 0x2440e088ed0bca 0x1e7c0168031042a 0x1a0c39d868f0b0e 0x14a43e1868d0c16))) (q (q (w 0xac3ab872b11ee 0x1adc00389310d0a 0x11436280270052 0x1afc15687fd0d72) (w 0x5c00389310d0a 0x8400c86b2804f 0x1b0c35f8017055a 0x6600380270f46)) (q (w 0x257c065800112a5 0x1b0c00c81d10afe 0xab43fe80270f46 0x1a3c2d785f10d7e) (w 0x1c49886830e52 0x3ec2dc4001802e 0x8fc20080950716 0x24ec44983230a86))))) (q (q (q (q (w 0x1ae402286c50956 0x17c435f82ad0ffa 0x19dc341873b0d1e 0x400b89310d16) (w 0x9dc09e4017800e 0x435f8007002e 0x640a480168033 0x1afc15687fd0002)) (q (w 0x5e0458001800e 0xf2450188d900a5 0x6610a887b004a 0x19bc347815b04f1) (w 0x1b0a010c0070a3a 0x31c3b040258a1a 0x1cec34785df1256 0x9e003851d0d06))) (q (q (w 0x43414081a305b5 0x54427b80270d66 0x151c23d849907fa 0x99407582230036) (w 0x14342b683b50d76 0x4064850f0d6e 0x147434287250d7a 0x1c35c80450d8a)) (q (w 0x9c01786c2804f 0x1ae402286c50a3a 0x5940124027800e 0x9c0c6851f047e) (w 0x1c35c80450d8a 0x11140f24025855a 0x14a439d85ff135e 0x1e8c3b286c2804f)))) (q (q (q (w 0x9428f86830e76 0x12340124029800e 0x4342104025800e 0x1aca015c4c30192) (w 0xa4362802b004a 0x1b0a012c0010d7a 0x3142df4029802e 0x15ec2da8a1d10f6)) (q (w 0x1e415b828b04f6 0x20140b9850109f2 0x88c159888f05d6 0x23142a3815d041e) (w 0xdac132896f08f6 0xed435d83e900ee 0xa435b856d0a1a 0x1b1400084d70d86))) (q (q (w 0x161c3c286b9008a 0x1a1439287570d1e 0x182c341873b0f16 0x9421c851d0d1a) (w 0x640554029800e 0x1a0c39d8349047e 0x1f7c10c881305d6 0x1cac02286c50a52)) (q (w 0x66003851d0d0a 0x9944b7887102b9 0x5c431c834307d2 0x1f7c17580190d6e) (w 0x5f429482191026 0x1cac3c5873b0052 0x147434286830e4a 0x9421c800109ae)))))))) (q (q (q (q (q (w 0x1c35c80450d8a 0xae1f481848053 0xfca00bc0170d71 0x143435d80dd04ca) (w 0x1c9401480170d6e 0x9421c851d0d0a 0x8fc17d4017800e 0x1cac00b86c30a52)) (q (w 0x147434786850be2 0x1ae402286c50052 0x5e00380250872 0x13dc27c88c30111) (w 0x2744b4826f01b6 0x6bc40180210232 0x1a14395868f0b0e 0x1484341878b0e52))) (q (q (w 0x8610e80070872 0x7640ba86130159 0x200c153876d002a 0x161c2ef8003035e) (w 0x1a0c3c587290d1e 0x86400384390a42 0x1d44fa804e802b 0x1ca4342872b0006)) (q (w 0x1c21c85210d06 0x12a42ac40298432 0x15a428986bb0d42 0x1acc01980290d8a) (w 0x4f435b8001002a 0x1484341878b0006 0x1c0128439002e 0x844b1826e802b)))) (q (q (q (w 0x1a3c2c38287035e 0x1a0c39486850e56 0x8600384390a42 0x1c6435d84f9146d) (w 0x1acc45183bb0a26 0xa436285690042 0x1cac394801502a6 0x1a1434186b7027a)) (q (w 0x10e400b85210006 0x560008007004a 0x143435d81890f41 0x1a1439280010ada) (w 0x1c00a84510a3a 0x8fc15a40178d86 0x114400084d70432 0x1143628017002a))) (q (q (w 0x1a7c0ea4017800e 0x1c94000808b0d6e 0x114428e80170d0a 0x1ae43618015000e) (w 0x1a7c0b884028043 0x204c17580190d6e 0x135c10c817d0fbe 0x1a1439587250002)) (q (w 0x114428e86830e76 0x842948017002a 0x1c35c80450d8a 0x66410b86cc802f) (w 0x1b1428e868f0be2 0x1c22886b9008a 0x9a00bc015002e 0x204c03e823305d6))))) (q (q (q (q (w 0x6639d82b513ce 0xcac09b80550075 0x862b4821f08ae 0x1f3c359803312e1) (w 0xab42b480210d76 0x1a3c2c383590002 0x4f410c86bd0a42 0x1c00a84510006)) (q (w 0x1ef40684021802e 0x51400c822d0d66 0x44c01086c5056a 0x426b85190432) (w 0x17c4001813d0d06 0x1a14395868f0b5e 0x5c290868d0c16 0x66003801508a2))) (q (q (w 0x1c22883310819 0x35c41e81828043 0x27d403a83310042 0x1ca434785870006) (w 0x182c341873b0f16 0x1c22885210d1a 0x250c18e4021850e 0x1cac00185ff0026)) (q (w 0x1a0c3c587290d0a 0x1c290868d0c16 0x4e2dc85fb050e 0x226433484d50095) (w 0x280c02688cd01fa 0x1a14395800300a6 0x182c341878b0e52 0x1c22885210d1a)))) (q (q (q (w 0xac2064025850e 0x27d403a83310042 0x1a0c39480030a52 0x1144290868d0c16) (w 0x972010c287000e 0x205a013c19500f6 0x1343398541097e 0x9400985b9059a)) (q (w 0x1a0c3c586850e56 0x1144290868d0c16 0x4e0108287000e 0x20d44f6826913b9) (w 0x1a3c2c380130452 0x1a0c3c586850e4a 0x4e00384510a42 0x4c31e850102f1))) (q (w 0x641438219004e 0x4f42f885870f16 0x1484001868f0d06 0x135c00a8451002e) (w 0xc0070002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,598069),(2,8120885333),(3,983093),(6,110510717607976),(7,1499188),(8,17114497145),(13,139104395829436),(14,117661972897913),(15,1085494519158989001),(17,574473699433001613256558190788),(25,105015642398841),(27,132506789158952),(28,140754602860745),(30,14967038156),(31,139104395911220),(33,4612231011161065562160),(34,17114521721),(40,1744996),(43,8892362086603686486152),(44,13490004008),(45,1032535084664271924031998304297),(48,9335137996365008281776),(49,1697926886896132149),(51,7969952775290753556521),(55,16712081623),(56,1878069771338424340),(57,130870905694005449703178244),(70,14430150857),(73,32946918338680239438643249),(74,1441214007326711853),(77,628946084029577262529404018834),(79,11363649243207575085076),(80,125908444323961),(87,7748194943147648823081680478036012),(90,1015895),(97,1044957173770690600),(102,128108608430120),(111,93699942342885268139728949),(115,132503030849576),(121,1026915284114505781),(134,127005875298344),(142,933445177628139969417761447958),(143,8892371075658247372840),(145,8892375605649576894600),(158,1015892),(181,9408974517204690960591),(182,2072628),(187,13909308957867649703977),(189,111225861386506744732450857),(194,37783433336941040000999469),(198,125357748330601),(199,9445818454210263048399),(207,117106109390951),(213,442420),(219,8458698249900374747293865508249653),(254,38388007003780588386484328),(256,108202919607636518030991401),(273,16980091054),(288,572025880273813591),(291,8458299659200478544801664596746300),(294,572009384579162156),(300,117657878831238),(331,76775645023141755612676297),(335,8892371093802672259207),(359,9408924967162623992009),(366,1744948),(441,122060556394697),(466,1153060607526371543),(468,14832804046),(478,1711436586065436741),(492,8560329699926614810760),(520,945856316234855744563084771390),(539,4686036011203349512252),(583,37480722248663321169739820),(630,14093884496544566927454),(673,1720444884228038750),(686,2039860),(705,15975452381613688004649),(707,3547445),(714,7748761920290473498058605715767332),(738,1085494517682479270),(751,3547447),(760,3547457),(787,124826276857168573564903465),(789,959377234770149510),(806,572025877991710773),(807,127008291610825),(827,3481969),(873,1876020),(886,131956831363177),(910,1720444885033271351),(914,3416421),(917,3416445),(925,3383679),(928,126459139006569),(942,1040450275608436886),(958,131956697145449),(965,3383655),(969,140754468667600),(977,2072663),(988,1396185707164639270),(993,14020088513050473570349),(1005,11437445226701668032534),(1018,127008090284239),(1020,972895730301067411),(1024,38387490413869084560539692),(1033,4686036011203080978492),(1037,4686036011203080994878),(1072,14430101705),(1076,945894393560854487196821340198),(1082,13134568226422474448964),(1096,972895723387936791),(1097,210015244632123),(1124,4686036011203483729982),(1128,4686036011203349512284),(1134,4464580474287509905430),(1181,13577312605488242360361),(1187,8892375597402300121224),(1200,14631444681),(1260,28715419661567709145317420),(1292,113945870734198511432958029),(1293,4686036011203685048382),(1307,1711436586065633325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2712254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1042001c7f90135 0x1ee406f80f50776 0x1cec34785df0472 0x8f443440138d06) (w 0x5621d84b701f6 0x5e34281b7000d 0x661de848710e9 0x1cec3e1824d09d9)) (q (w 0x1a143418a190e56 0x12ac2198a1b0a3a 0xb6a010c529000e 0x8e01183cd04e6) (w 0x144c167816b0751 0xa6c0014025806e 0x9e02c81228007 0x435a80370d7a))) (q (q (w 0x18c40040298d7e 0x1474464839d0736 0xfa421681851026 0x23435b85290052) (w 0x1b1400086b5047e 0xf2014c007008a 0xdc02c80c300ae 0x1afc01486bb06f6)) (q (w 0x1ae410c80010d6a 0x63c00d82da8053 0x15b41d283b50446 0xdc1bd806101ce) (w 0xa436180010d6a 0x237200dc6b90d7e 0x25c14b824b0efa 0x1fe43ae87f50d66)))) (q (q (q (w 0xa6c4b083d9001a 0x11436280cd0c9e 0xdec00d84d7000e 0xa635c80010d6a) (w 0x150c015c3bb06e5 0x1b0c34183b50e76 0x1af437680210a3a 0x1b1400086b50052)) (q (w 0x135c00386b9008a 0xa7c315401b8036 0xdfc01b800d128e 0x164079811e801b) (w 0x96403f80b700be 0xcc2e281ed0752 0x2c32686b3021a 0x74289800d0012))) (q (q (w 0x1c1ac80010d6a 0x2600d87a30d86 0x1b1400885690071 0x435a80070012) (w 0x14120813c8013 0xd6400e819f000e 0x2e00380010d6a 0x1b14012816b0045)) (q (w 0xdfc28785130016 0xd64003801d066e 0x435a80370036 0x1c2004c0090d7a) (w 0x86423e82470102 0xdfc00486bf00a2 0x435a8359003a 0x14743428005027a))))) (q (q (q (q (w 0x282005c0070036 0x1ad4003801b06b2 0x1df4005400d8002 0x260038009001a) (w 0x1a3c342858700b5 0x2e00384470a3a 0xbac1cd83c90125 0x204c40d804300c6)) (q (w 0x10ec11f851d086e 0x2c35d801f0d7a 0x23435b80090432 0x11436280010d6a) (w 0xdec3c9400b800e 0x1b0c2b680010d6a 0x1ad435f83370016 0x5c28e400b8002))) (q (q (w 0x360038009089a 0x1aec00180210d79 0x135c00086b5001a 0x3600380450d8a) (w 0xed411f802b0b29 0x1cec342872501ae 0x24226851d0d06 0x1b0c00380450d8a)) (q (w 0x23435b800b001a 0x5e00086b506f6 0xb8c11f8095091d 0x540bd893b1126) (w 0x1aec00186bd0956 0x19dc006819d002e 0x1a2c2f8878b0e76 0x113428e868f0d06)))) (q (q (q (w 0xdec004800b09ae 0x435a808d0d6e 0xe00380450d8a 0x1af414d845f0025) (w 0x1aec223851d02ee 0x1c02286c50012 0x1a3a005c0010d6a 0x1af421d851d0b06)) (q (w 0x435a800b003e 0x1c02286c50012 0x20c04280728017 0x14743478587013e) (w 0x360038009089a 0x802009c861052d 0x12ac31387db1122 0x3435d80130d7a))) (q (q (w 0x1a3c34185df0f16 0x2c35f844d0a3a 0x1b1435b80030d66 0x1ad4022808d06f6) (w 0xe00380090002 0x1ae405a80670011 0x1c001801d06fe 0x1b4c000c0010d6a)) (q (w 0x1e000800e8007 0x6aa004c00105b9 0x42ae400b8002 0x3e000816c801b) (w 0x1aea000c001007d 0x10b400c40138006 0x1b0c00086be802b 0x5405740018d72)))))) (q (q (q (w 0x177c063811d03b6 0x1cac51b87250d1e 0x1c7411c85290d0a 0x4c28e86830e76) (w 0x1d02000c00b0002 0x4214818d004e 0x2e00186bf0d72 0x4c00584470001)) (q (w 0x1afc03786c08003 0x1ada000c0010d72 0x23441ce800b8012 0x140054013890e) (w 0x600686c10002 0x2762002c00f0d85 0x12cc25882130436 0x7f421b80131036))) (q (w 0x1b0423e843f11a2 0x1435982390d76 0x3400380030002 0x2400840018d8a) (w 0x686c10002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h44 h58 h59 h64 h76 h79 h122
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have good : Claims4 f s2712254 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1456 21),(R Z2565 u58 58),Z3645⟩,⟨Z459,Z1770,Z2766,Z3854⟩,⟨Z946,(R u37 Z1960 37),(R u57 Z2928 57),Z4129⟩,⟨Z1154,(R u112 Z2266 112),Z3331,Z1154⟩⟩,⟨⟨(R u65 Z67 65),(R u78 Z1532 78),(R (R Z2642 u113 113) u123 123),Z3707⟩,⟨(R u15 Z530 15),Z1808,Z2799,Z3878⟩,⟨(R Z988 u81 81),Z2017,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z988 u81 81)⟩,⟨Z1215,(R (R Z2353 u14 14) u48 48),Z3495,Z1215⟩⟩,⟨⟨(R u65 Z129 65),(R u15 Z1565 15),Z2659,Z3749⟩,⟨(R u16 (R u15 Z725 15) 16),Z1864,(R Z2832 u53 53),(R (R Z3937 u12 12) u76 76)⟩,⟨Z1040,(R u57 Z2070 57),(R (R Z3181 u58 58) u64 64),Z1040⟩,⟨Z1294,(R u15 Z2398 15),Z3546,Z1294⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z1723,Z2680,Z3789⟩,⟨(R Z904 u17 17),(R u37 Z1907 37),(R Z2880 u64 64),Z4049⟩,⟨Z1102,(R (R Z2194 u44 44) u59 59),Z3292,Z1102⟩,⟨Z1372,(R u112 (R Z2484 u80 80) 112),Z3589,Z1372⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1481 85),Z2600,Z3656⟩,⟨(R (R Z481 u12 12) u14 14),Z1774,Z2771,Z3861⟩,⟨(R Z959 u17 17),(R u37 Z1971 37),(R u122 (R u121 Z2975 121) 122),Z4147⟩,⟨(R u85 Z1167 85),(R u37 Z2284 37),Z3341,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u78 Z1546 78),Z2647,Z3713⟩,⟨Z558,(R Z1814 u97 97),Z2806,Z3882⟩,⟨Z1001,(R u112 Z2042 112),(R u57 Z3106 57),Z1001⟩,⟨(R u72 Z1224 72),(R u78 Z2362 78),Z3505,(R u72 Z1224 72)⟩⟩,⟨⟨Z157,Z1571,Z2663,Z3769⟩,⟨(R u16 (R u15 Z733 15) 16),Z1869,Z2840,Z4018⟩,⟨(R u21 Z1050 21),Z2117,Z3211,(R u21 Z1050 21)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u15 Z2402 15),Z3563,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z1728,Z2685,Z3816⟩,⟨Z922,(R u37 Z1912 37),Z2888,Z4057⟩,⟨(R u85 Z1107 85),Z2205,(R u112 Z3298 112),(R u85 Z1107 85)⟩,⟨(R (R Z1390 u89 89) u123 123),(R u57 Z2490 57),Z3603,(R (R Z1390 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1501 32),Z2613,Z3665⟩,⟨(R u78 Z503 78),Z1785,Z2790,Z3866⟩,⟨Z970,(R u101 Z1985 101),(R u122 (R u121 Z2979 121) 122),Z4162⟩,⟨(R u85 Z1171 85),Z2299,Z3359,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 (R u15 Z1556 15) 32),Z2651,Z3721⟩,⟨(R u78 Z654 78),Z1821,Z2814,(R (R Z3923 u12 12) u76 76)⟩,⟨(R Z1015 u28 28),Z2049,(R u57 Z3118 57),(R Z1015 u28 28)⟩,⟨(R u57 Z1242 57),(R u112 Z2369 112),Z3517,(R u57 Z1242 57)⟩⟩,⟨⟨Z177,Z1597,Z2667,Z3776⟩,⟨Z894,(R u37 Z1879 37),(R Z2853 u117 117),Z4030⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2140 u44 44) u58 58),(R (R Z3236 u59 59) u64 64),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1341,(R u112 Z2414 112),Z3569,Z1341⟩⟩,⟨⟨Z406,(R Z1737 u33 33),Z2691,Z3824⟩,⟨(R Z930 u81 81),(R u101 Z1934 101),Z2909,Z4104⟩,⟨Z1128,(R (R Z2219 u105 105) u123 123),Z3317,Z1128⟩,⟨Z1424,Z2545,Z3619,Z1424⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1513 32),(R Z2619 u59 59),Z3680⟩,⟨(R u15 Z524 15),Z1797,Z2794,Z3874⟩,⟨Z980,(R u101 Z1996 101),Z3052,Z980⟩,⟨(R u32 Z1193 32),Z2329,Z3420,(R u32 Z1193 32)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1560 32),Z2655,Z3742⟩,⟨(R (R u78 Z720 78) u80 80),(R Z1842 u44 44),Z2825,(R (R Z3930 u12 12) u76 76)⟩,⟨Z1032,(R u112 (R u72 Z2055 72) 112),Z3166,Z1032⟩,⟨(R u57 Z1254 57),(R u78 Z2375 78),Z3525,(R u57 Z1254 57)⟩⟩,⟨⟨(R u72 Z186 72),(R u32 (R u16 Z1609 16) 32),Z2676,Z3783⟩,⟨Z899,(R u101 Z1895 101),Z2862,Z4034⟩,⟨(R u21 Z1080 21),Z2170,(R (R Z3259 u123 123) u125 125),(R u21 Z1080 21)⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z2434 u79 79),Z3575,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z415 1),Z1754,Z2699,Z3830⟩,⟨Z942,(R u101 Z1941 101),(R u57 Z2924 57),Z4111⟩,⟨(R u21 Z1133 21),Z2251,Z3322,(R u21 Z1133 21)⟩,⟨(R (R Z1446 u76 76) u96 96),Z2553,Z3639,(R (R Z1446 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1458 21),(R Z2567 u58 58),Z3651⟩,⟨Z469,Z1771,Z2767,Z3858⟩,⟨Z954,(R u37 Z1961 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4141⟩,⟨(R u85 Z1156 85),(R Z2273 u76 76),Z3333,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u78 Z1536 78),(R Z2643 u113 113),Z3708⟩,⟨(R u15 Z531 15),Z1810,(R Z2802 u117 117),Z3879⟩,⟨Z989,Z2023,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z989⟩,⟨(R u72 Z1218 72),(R u112 Z2356 112),Z3496,(R u72 Z1218 72)⟩⟩,⟨⟨(R u65 Z130 65),Z1566,Z2660,Z3756⟩,⟨(R u16 (R u15 Z727 15) 16),Z1865,Z2837,(R (R Z3938 u12 12) u76 76)⟩,⟨Z1041,(R u57 Z2074 57),(R Z3183 u58 58),Z1041⟩,⟨Z1296,Z2399,Z3547,Z1296⟩⟩,⟨⟨(R u15 Z320 15),Z1724,Z2681,Z3794⟩,⟨(R Z906 u17 17),(R u37 Z1908 37),(R Z2881 u64 64),Z4053⟩,⟨(R u85 Z1103 85),(R (R Z2195 u44 44) u59 59),(R u112 Z3293 112),(R u85 Z1103 85)⟩,⟨Z1373,(R u112 (R Z2485 u80 80) 112),Z3591,Z1373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1487 85),Z2604,Z3658⟩,⟨(R u78 Z491 78),Z1775,(R Z2776 u53 53),Z3862⟩,⟨(R Z962 u17 17),(R u37 Z1972 37),(R u122 (R u121 Z2976 121) 122),Z4150⟩,⟨(R u85 Z1168 85),(R u37 Z2285 37),Z3351,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1548 u96 96),Z2648,Z3716⟩,⟨(R (R Z559 u76 76) u79 79),(R Z1817 u97 97),Z2811,Z3883⟩,⟨(R Z1011 u28 28),(R u112 Z2045 112),(R u57 Z3111 57),(R Z1011 u28 28)⟩,⟨(R u72 Z1227 72),(R u78 Z2365 78),Z3506,(R u72 Z1227 72)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),(R u15 Z1572 15),Z2664,Z3773⟩,⟨(R u16 (R u15 Z734 15) 16),Z1870,Z2841,Z4022⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2124,(R (R Z3232 u59 59) u64 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u112 Z2409 112),Z3564,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z1729,Z2686,Z3817⟩,⟨Z923,(R u37 Z1913 37),Z2906,Z4058⟩,⟨(R u85 Z1108 85),Z2214,(R u112 Z3302 112),(R u85 Z1108 85)⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3613,(R (R Z1391 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1504 32),(R Z2615 u59 59),Z3666⟩,⟨(R u78 Z504 78),(R Z1788 u33 33),Z2791,Z3868⟩,⟨Z971,(R u101 Z1986 101),(R u122 (R u121 Z2980 121) 122),Z4163⟩,⟨Z1182,(R u101 Z2304 101),Z3412,Z1182⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1557 32),Z2652,Z3722⟩,⟨(R (R Z670 u69 69) u79 79),Z1822,Z2815,(R (R Z3924 u12 12) u76 76)⟩,⟨Z1016,(R u112 Z2051 112),(R u57 Z3124 57),Z1016⟩,⟨(R u57 Z1245 57),(R u112 (R u78 Z2370 78) 112),Z3519,(R u57 Z1245 57)⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z1600 u79 79) u96 96),Z2669,Z3778⟩,⟨Z896,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2855 u117 117),Z4031⟩,⟨Z1076,(R (R Z2141 u44 44) u58 58),Z3246,Z1076⟩,⟨Z1352,(R u112 Z2416 112),Z3570,Z1352⟩⟩,⟨⟨(R u1 Z408 1),Z1749,Z2692,Z3825⟩,⟨(R Z934 u81 81),(R u101 Z1936 101),Z2910,Z4106⟩,⟨Z1129,(R (R Z2220 u105 105) u123 123),Z3318,Z1129⟩,⟨Z1429,Z2547,Z3620,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 Z1515 32),Z2630,Z3689⟩,⟨(R u15 Z525 15),Z1799,Z2796,Z3875⟩,⟨Z982,(R u101 Z1998 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z982⟩,⟨(R u32 Z1197 32),Z2335,Z3488,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z125 65),(R u32 (R u15 Z1561 15) 32),Z2656,Z3745⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1843 u44 44),(R Z2827 u53 53),(R (R Z3932 u12 12) u76 76)⟩,⟨Z1036,(R u72 Z2056 72),Z3178,Z1036⟩,⟨(R Z1256 u17 17),Z2382,Z3528,(R Z1256 u17 17)⟩⟩,⟨⟨(R Z191 u76 76),(R u32 (R u16 Z1620 16) 32),Z2677,Z3784⟩,⟨Z900,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2863,Z4038⟩,⟨(R u21 Z1081 21),Z2188,(R (R Z3260 u123 123) u125 125),(R u21 Z1081 21)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u112 Z2467 112),Z3577,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1760 u97 97),Z2753,Z3833⟩,⟨Z943,Z1957,(R u57 Z2925 57),Z4112⟩,⟨(R u21 Z1140 21),(R u112 Z2254 112),Z3325,(R u21 Z1140 21)⟩,⟨Z1447,Z2560,Z3641,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1470,(R Z2590 u113 113),Z3652⟩,⟨Z479,Z1772,Z2768,Z3859⟩,⟨Z956,(R u37 Z1969 37),(R u122 (R u121 Z2973 121) 122),Z4144⟩,⟨(R u85 Z1159 85),Z2276,Z3337,(R u85 Z1159 85)⟩⟩,⟨⟨Z88,(R u78 Z1543 78),(R (R Z2644 u113 113) u123 123),Z3710⟩,⟨Z532,Z1811,(R Z2803 u117 117),Z3880⟩,⟨Z990,(R (R Z2033 u8 8) u48 48),(R u122 Z3094 122),Z990⟩,⟨(R u72 Z1220 72),(R u112 Z2358 112),Z3500,(R u72 Z1220 72)⟩⟩,⟨⟨Z141,(R u15 Z1569 15),Z2661,Z3763⟩,⟨(R u16 (R u15 Z728 15) 16),Z1866,Z2838,(R (R Z3939 u12 12) u76 76)⟩,⟨(R u21 Z1044 21),(R u57 Z2076 57),(R (R Z3184 u58 58) u64 64),(R u21 Z1044 21)⟩,⟨Z1305,(R u15 Z2400 15),Z3557,Z1305⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1726,Z2682,Z3795⟩,⟨(R Z908 u17 17),(R u37 Z1910 37),(R Z2884 u64 64),Z4054⟩,⟨(R u85 Z1104 85),(R Z2196 u59 59),Z3295,(R u85 Z1104 85)⟩,⟨Z1375,(R u112 (R Z2486 u80 80) 112),Z3593,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1496 u89 89) u125 125),Z2606,Z3661⟩,⟨(R u78 Z492 78),Z1782,(R Z2777 u53 53),Z3863⟩,⟨Z967,(R u37 Z1974 37),(R u122 (R u121 Z2977 121) 122),Z4152⟩,⟨(R u85 Z1169 85),(R u37 Z2287 37),Z3352,(R u85 Z1169 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1553,Z2649,Z3718⟩,⟨(R (R Z560 u76 76) u79 79),Z1818,Z2812,Z3886⟩,⟨(R Z1013 u28 28),(R u112 (R u72 Z2046 72) 112),(R u57 Z3112 57),(R Z1013 u28 28)⟩,⟨(R Z1230 u96 96),(R u112 Z2366 112),Z3509,(R Z1230 u96 96)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R u15 Z1573 15),Z2665,Z3774⟩,⟨(R u15 Z736 15),(R u37 Z1873 37),Z2849,Z4026⟩,⟨(R u85 Z1060 85),Z2135,(R (R Z3233 u59 59) u64 64),(R u85 Z1060 85)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u112 Z2411 112),Z3566,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z1732,Z2689,Z3820⟩,⟨Z924,(R u37 Z1914 37),Z2907,Z4061⟩,⟨(R u85 Z1111 85),(R (R Z2217 u105 105) u123 123),(R u112 Z3304 112),(R u85 Z1111 85)⟩,⟨(R (R Z1393 u89 89) u123 123),Z2541,Z3615,(R (R Z1393 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1507,(R Z2616 u59 59),Z3668⟩,⟨(R Z509 u76 76),(R Z1791 u33 33),Z2792,Z3872⟩,⟨Z972,(R u101 Z1987 101),(R u122 (R u121 Z2981 121) 122),Z4164⟩,⟨(R u32 Z1187 32),(R u101 Z2311 101),Z3415,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1558 32),Z2653,Z3724⟩,⟨(R (R u78 Z718 78) u80 80),Z1825,Z2823,(R (R Z3928 u12 12) u76 76)⟩,⟨Z1023,(R u112 (R u72 Z2052 72) 112),(R Z3129 u53 53),Z1023⟩,⟨(R u57 Z1248 57),(R u112 (R u78 Z2371 78) 112),Z3521,(R u57 Z1248 57)⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z1603 u79 79) u96 96),Z2670,Z3780⟩,⟨Z897,(R u101 Z1889 101),(R Z2856 u117 117),Z4032⟩,⟨(R u21 Z1077 21),(R (R Z2143 u44 44) u58 58),Z3257,(R u21 Z1077 21)⟩,⟨Z1353,Z2420,Z3572,Z1353⟩⟩,⟨⟨(R u1 Z411 1),Z1750,Z2693,Z3827⟩,⟨Z936,(R u101 Z1938 101),Z2911,Z4107⟩,⟨(R u21 Z1130 21),(R (R Z2222 u105 105) u123 123),Z3319,(R u21 Z1130 21)⟩,⟨(R (R Z1441 u76 76) u96 96),Z2548,Z3632,(R (R Z1441 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1518,Z2639,Z3690⟩,⟨Z528,Z1800,Z2797,Z3876⟩,⟨(R Z983 u81 81),(R u101 Z2000 101),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R Z983 u81 81)⟩,⟨(R u32 Z1200 32),Z2346,Z3489,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1562 32),Z2657,Z3746⟩,⟨(R u78 Z722 78),(R Z1844 u44 44),(R Z2829 u53 53),(R (R Z3933 u12 12) u76 76)⟩,⟨Z1038,(R u112 (R u72 Z2057 72) 112),(R (R Z3179 u58 58) u64 64),Z1038⟩,⟨Z1288,Z2394,Z3539,Z1288⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2678,Z3786⟩,⟨Z901,Z1905,Z2869,Z4046⟩,⟨(R u21 Z1083 21),(R (R Z2191 u44 44) u59 59),(R Z3261 u125 125),(R u21 Z1083 21)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u112 Z2482 112),Z3578,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),(R Z1763 u97 97),Z2764,Z3835⟩,⟨Z944,Z1958,(R u57 Z2926 57),Z4113⟩,⟨(R u21 Z1142 21),(R u112 Z2255 112),Z3327,(R u21 Z1142 21)⟩,⟨(R u21 Z1449 21),(R Z2562 u58 58),Z3642,(R u21 Z1449 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1475 85),Z2594,Z3653⟩,⟨(R (R Z480 u12 12) u14 14),Z1773,Z2770,Z3860⟩,⟨(R Z957 u17 17),(R u37 Z1970 37),(R u122 (R u121 Z2974 121) 122),Z4146⟩,⟨(R u85 Z1166 85),(R u37 Z2278 37),Z3339,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u78 Z1545 78),(R (R Z2646 u113 113) u123 123),Z3712⟩,⟨Z554,(R Z1813 u97 97),(R Z2804 u117 117),Z3881⟩,⟨Z992,(R (R Z2035 u8 8) u48 48),(R Z3103 u123 123),Z992⟩,⟨Z1221,(R u112 (R u78 Z2359 78) 112),Z3501,Z1221⟩⟩,⟨⟨Z151,(R u15 Z1570 15),Z2662,Z3767⟩,⟨(R u16 (R u15 Z731 15) 16),Z1867,Z2839,Z4017⟩,⟨(R u21 Z1046 21),(R u57 Z2080 57),(R Z3208 u125 125),(R u21 Z1046 21)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u15 Z2401 15),Z3560,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z1727,Z2683,Z3810⟩,⟨Z920,(R u37 Z1911 37),(R Z2885 u64 64),Z4055⟩,⟨(R u85 Z1106 85),Z2201,(R u112 Z3296 112),(R u85 Z1106 85)⟩,⟨(R (R Z1389 u89 89) u123 123),(R u112 (R Z2487 u80 80) 112),Z3596,(R (R Z1389 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1500,Z2610,Z3663⟩,⟨(R u78 Z502 78),Z1784,(R Z2778 u53 53),Z3864⟩,⟨Z969,Z1983,(R u122 (R u121 Z2978 121) 122),Z4153⟩,⟨(R u85 Z1170 85),(R u37 Z2290 37),Z3353,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1554 32),Z2650,Z3719⟩,⟨(R u78 Z651 78),Z1819,Z2813,(R (R Z3922 u12 12) u76 76)⟩,⟨(R Z1014 u28 28),(R u112 Z2048 112),(R u57 Z3117 57),(R Z1014 u28 28)⟩,⟨(R u57 Z1239 57),(R u112 (R u78 Z2368 78) 112),Z3515,(R u57 Z1239 57)⟩⟩,⟨⟨(R u72 Z173 72),Z1592,Z2666,Z3775⟩,⟨Z883,(R u37 Z1875 37),Z2850,Z4027⟩,⟨(R u85 Z1062 85),(R (R Z2138 u44 44) u58 58),(R (R Z3234 u59 59) u64 64),(R u85 Z1062 85)⟩,⟨(R Z1335 u89 89),(R u112 Z2413 112),Z3568,(R Z1335 u89 89)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R Z1735 u33 33),Z2690,Z3823⟩,⟨Z925,(R u101 Z1932 101),Z2908,Z4063⟩,⟨(R u85 Z1112 85),(R Z2218 u105 105),(R u112 Z3307 112),(R u85 Z1112 85)⟩,⟨Z1422,Z2542,Z3616,Z1422⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1511 32),(R Z2618 u59 59),Z3670⟩,⟨Z512,Z1796,Z2793,Z3873⟩,⟨Z979,(R u101 Z1995 101),(R u122 (R u121 Z2982 121) 122),Z4167⟩,⟨(R u32 Z1191 32),(R (R Z2325 u105 105) u125 125),Z3418,(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 (R u15 Z1559 15) 32),Z2654,Z3733⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1839 u44 44),Z2824,(R (R Z3929 u12 12) u76 76)⟩,⟨Z1026,(R u112 Z2054 112),Z3158,Z1026⟩,⟨(R u57 Z1251 57),(R u78 Z2373 78),Z3524,(R u57 Z1251 57)⟩⟩,⟨⟨Z183,(R u32 Z1608 32),Z2674,Z3782⟩,⟨Z898,(R u101 Z1891 101),Z2859,Z4033⟩,⟨(R u21 Z1078 21),(R Z2165 u105 105),(R (R Z3258 u123 123) u125 125),(R u21 Z1078 21)⟩,⟨Z1358,Z2425,Z3574,Z1358⟩⟩,⟨⟨(R u1 Z414 1),Z1753,Z2697,Z3829⟩,⟨Z941,(R u101 Z1939 101),(R u57 Z2923 57),Z4110⟩,⟨(R u21 Z1131 21),(R u112 Z2250 112),Z3321,(R u21 Z1131 21)⟩,⟨(R (R Z1445 u76 76) u96 96),Z2551,Z3635,(R (R Z1445 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1525 u14 14),(R (R Z2641 u113 113) u123 123),Z3696⟩,⟨(R u15 Z529 15),Z1801,Z2798,Z3877⟩,⟨(R Z985 u81 81),Z2011,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z985 u81 81)⟩,⟨(R Z1205 u8 8),(R (R Z2351 u14 14) u48 48),Z3491,(R Z1205 u8 8)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 (R u15 Z1563 15) 32),Z2658,Z3747⟩,⟨(R (R u78 Z723 78) u80 80),Z1853,(R Z2830 u53 53),(R (R Z3936 u12 12) u76 76)⟩,⟨Z1039,(R u57 Z2067 57),(R (R Z3180 u58 58) u64 64),Z1039⟩,⟨Z1293,(R u15 Z2395 15),Z3543,Z1293⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z1712,Z2679,Z3787⟩,⟨Z903,(R u37 Z1906 37),Z2875,Z4048⟩,⟨(R u21 Z1085 21),(R (R Z2193 u44 44) u59 59),(R (R Z3263 u123 123) u125 125),(R u21 Z1085 21)⟩,⟨(R (R Z1366 u28 28) u59 59),(R u112 (R Z2483 u80 80) 112),Z3579,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z443 65),Z1765,Z2765,Z3841⟩,⟨Z945,(R u37 Z1959 37),(R u57 Z2927 57),Z4125⟩,⟨(R u21 Z1144 21),(R u112 Z2260 112),Z3328,(R u21 Z1144 21)⟩,⟨(R u21 Z1452 21),(R Z2563 u58 58),Z3644,(R u21 Z1452 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2720664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (lf 99517413531813) (lf 811075) (lf 2039977)) (node (node (lf 10268844169) (lf 3506559) (lf 10268844169) (lf 10268844169)) (lf 91277957943850287122137102) (lf 7449731143) (lf 2023635)) (node (node (lf 117108525670533) (lf 17047027838) (lf 117108525670533) (lf 117108525670533)) (lf 1396149973036711974) (lf 9076798002144061571270) (lf 9445881521099734106302)) (node (lf 720662262378037388) (lf 139101174472891) (lf 12913288357932669026382) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 125908377182341) (lf 68726792429613)) (node (node (lf 13892706439) (lf 11275534360) (lf 13892706439) (lf 13892706439)) (lf 35737416605713) (lf 53331750412305) (lf 16443416757)) (node (node (lf 47832446984199) (lf 16644571200) (lf 47832446984199) (lf 47832446984199)) (lf 136901614297269) (lf 15101272277) (lf 141304224686305)) (node (lf 855771900466610318) (lf 9298023808194401632412) (lf 17114587351) (lf 3375413))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (lf 385069) (lf 14027382921) (lf 62129856700463)) (node (node (lf 12013756563) (lf 123155772080156) (lf 12013756563) (lf 12013756563)) (lf 3691421747) (lf 15101206673) (lf 8389615707)) (node (node (lf 12282159239) (lf 138552827412566) (lf 12282159239) (lf 12282159239)) (lf 7084382990303170461848) (lf 1126021967331868826) (lf 3293443)) (node (lf 53330676293649) (lf 140200686117047) (lf 6913040483) (lf 3350935))) (node (node (node (lf 13745036271623) (lf 3219847) (lf 13745036271623) (lf 13745036271623)) (lf 15906250925) (lf 1679437) (lf 1657386792661942320)) (node (node (lf 46732801122309) (lf 16912769148) (lf 46732801122309) (lf 46732801122309)) (lf 29140480991253) (lf 5704933445) (lf 1153060609606975724)) (node (lf 7969822190145161576596) (lf 68723570860061) (lf 8389238813) (lf 3178773)) (node (lf 123708011454621) (lf 1441187619047702560) (lf 1892455) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3178845) (lf 1204357) (lf 1204357)) (lf 125906229502117) (lf 1859779) (lf 876643)) (node (node (lf 9887797121271134789636) (lf 10939924496) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040468655) (lf 14027448519) (lf 2056371)) (node (node (lf 7822122132367603810436) (lf 105565330604086) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11437260579116744491030) (lf 9076798002144061472918) (lf 9408965512754617893054)) (node (lf 846764701413179532) (lf 106115557138605) (lf 15101321435) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3391845) (lf 4630814725) (lf 4630814725)) (lf 100617059360903) (lf 56630687883271) (lf 139104396091565)) (node (node (lf 82209907429036952849072140) (lf 117657945423896) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 97318524493969) (lf 62128917192721) (lf 16712130743)) (node (node (lf 10268893331) (lf 15033983072) (lf 10268893331) (lf 10268893331)) (lf 136901614297257) (lf 14564368537) (lf 141303956119745)) (node (lf 999903581619536014) (lf 35738356211759) (lf 6510338129) (lf 3506485))) (node (node (node (lf 2617434119) (lf 3457393) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 1613961) (lf 140203907735759)) (node (node (lf 29138736029715) (lf 1376291) (lf 29138736029715) (lf 29138736029715)) (lf 3691405331) (lf 6107603027) (lf 114248139091603012690067514)) (node (node (lf 7896026202252887867526) (lf 16644882534) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8254890043) (lf 8389353557) (lf 3449251)) (node (lf 15100813469) (lf 12819325111) (lf 59930162520101) (lf 3473729))) (node (node (node (lf 92918464454791) (lf 3375485) (lf 92918464454791) (lf 92918464454791)) (lf 12684992653) (lf 7315497029) (lf 1007715)) (node (node (lf 99516071190675) (lf 1376323) (lf 99516071190675) (lf 99516071190675)) (lf 1387137825643986964) (lf 972894631594852500) (lf 1139548161054703804)) (node (lf 1270064576834273307) (lf 35738221912093) (lf 12839492374438240419868) (lf 3277079)) (node (lf 319523) (lf 106115691421873) (lf 1612349146651181126) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3342685) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 11953868503918561476612) (lf 1925347)) (node (node (lf 112710479093893) (lf 125353990062096) (lf 112710479093893) (lf 112710479093893)) (lf 12819226767) (lf 16040714439) (lf 16980582645)) (node (node (lf 7822230220957885309060) (lf 138550679928886) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 9076653869361651925158) (lf 136903762043093) (lf 141304359002305)) (node (lf 12819112087) (lf 139101174472877) (lf 140202833862863) (lf 3244331))) (node (node (node (lf 13221568645) (lf 3539301) (lf 13221568645) (lf 13221568645)) (lf 8486322024707295297670) (lf 13893165191) (lf 9298240007368016167084)) (node (node (lf 7674638256168252850316) (lf 16644243480) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318390276241) (lf 132506252353743) (lf 16577781975)) (node (node (lf 12282175639) (lf 16913031292) (lf 12282175639) (lf 12282175639)) (lf 136902151184565) (lf 136904298930329) (lf 9482770504547611443392)) (node (lf 35736342732825) (lf 69823216672815) (lf 141302345490649) (lf 3424567))) (node (node (node (lf 10134610055) (lf 3391859) (lf 10134610055) (lf 10134610055)) (lf 3288703013) (lf 745549) (lf 9372026984762366017710)) (node (node (lf 15944596496389) (lf 12886237248) (lf 15944596496389) (lf 15944596496389)) (lf 12148170899) (lf 14430150867) (lf 17114816731)) (node (node (lf 1261025489527685140) (lf 16912449643) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12550824091) (lf 8389402709) (lf 3178761)) (node (lf 12953329809) (lf 140200551833775) (lf 1603340847750594596) (lf 3178821))) (node (node (node (lf 11342520455) (lf 3473789) (lf 11342520455) (lf 11342520455)) (lf 3288719399) (lf 13758931085) (lf 811059)) (node (node (lf 117110136283283) (lf 15033761888) (lf 117110136283283) (lf 117110136283283)) (lf 9002857885867424759972) (lf 1098997070629994644) (lf 69826438225983)) (node (lf 120407060603027) (lf 68723570810925) (lf 53332690034775) (lf 3473689)) (node (lf 1368227) (lf 7121298999747529801888) (lf 9076870067985174806694) (lf 3342673)))) (node (node (node (node (lf 873787397950718084) (lf 3375457) (lf 873787397950718084) (lf 873787397950718084)) (lf 10846928735012479320070) (lf 13758931077) (lf 62129722662989)) (node (node (lf 113809185431687) (lf 138548129792016) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 16040714383) (lf 16980549845)) (node (node (lf 30238247673863) (lf 116561118134336) (lf 30238247673863) (lf 30238247673863)) (lf 9076653868811560468630) (lf 123709622509721) (lf 141304358772929)) (node (lf 12819062935) (lf 139100905971869) (lf 14967070935) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (lf 12416524455) (lf 127008023044231) (lf 62129856897103)) (node (node (lf 82814444134824463330082835) (lf 105563585773596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751733905) (lf 14027432081) (lf 141303956054201)) (node (node (lf 118209782161559) (lf 123159664394326) (lf 118209782161559) (lf 118209782161559)) (lf 106115288604825) (lf 745555) (lf 3195139)) (node (lf 53330676293661) (lf 12953575611) (lf 1153045214564909216) (lf 3178813))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 1679555) (lf 62129856716849)) (node (node (lf 46730922074117) (lf 15436374118) (lf 46730922074117) (lf 46730922074117)) (lf 6863008549520194945170) (lf 14430134419) (lf 8389615677)) (node (node (lf 101715094462613) (lf 17047683198) (lf 101715094462613) (lf 101715094462613)) (lf 35738222026781) (lf 8389402653) (lf 3178765)) (node (lf 106113677893785) (lf 35738356260913) (lf 15906676901) (lf 3211591))) (node (node (node (lf 92919001325701) (lf 3383707) (lf 92919001325701) (lf 92919001325701)) (lf 3154436111) (lf 5436465223) (lf 2056437)) (node (node (lf 99516071190661) (lf 1925288) (lf 99516071190661) (lf 99516071190661)) (lf 9002857885867424645268) (lf 1540282755446358086) (lf 1720444884026638398)) (node (lf 4093911069) (lf 95509714830349899919622172) (lf 69825498701903) (lf 3277083)) (node (lf 55528894341157) (lf 9445602264933327044768) (lf 2040037) (lf 3490133))))) (node (node (node (node (node (lf 155655) (lf 3473751) (lf 155655) (lf 155655)) (lf 99517145063557) (lf 1614019) (lf 1117024664420122792)) (node (node (lf 11342585993) (lf 3539327) (lf 11342585993) (lf 11342585993)) (lf 11879702695) (lf 5302181903) (lf 2023603)) (node (node (lf 117110136348821) (lf 100067638165556) (lf 117110136348821) (lf 117110136348821)) (lf 1396149973036711958) (lf 8191327264458147414166) (lf 9445881521099733975230)) (node (lf 846764701413228692) (lf 103916399665309) (lf 12913288357382577635406) (lf 3326245))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (lf 100616656707719) (lf 1630279) (lf 110016824881924623630434348)) (node (node (lf 927837190414786694) (lf 105563317338136) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446957) (lf 62127843434513) (lf 17114800375)) (node (node (lf 10256632912558071889926) (lf 138551351017536) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 106115288719529) (lf 136904298930389) (lf 141304224686273)) (node (lf 999887088542466190) (lf 1564735) (lf 17114587343) (lf 3391797))) (node (node (node (lf 1543577607) (lf 3375473) (lf 1543577607) (lf 1543577607)) (lf 483375) (lf 1777863) (lf 69826438291535)) (node (node (lf 7748434236364146507923) (lf 126454307012636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 132506252353681) (lf 8389615675)) (node (node (lf 14429642887) (lf 16644833376) (lf 14429642887) (lf 14429642887)) (lf 9150449853405433594008) (lf 6510305365) (lf 3326211)) (node (lf 10805813401) (lf 12953575599) (lf 106993846205060452603936802) (lf 3375425))) (node (node (node (lf 13745036271621) (lf 3277179) (lf 13745036271621) (lf 13745036271621)) (lf 12684992677) (lf 5436448837) (lf 1657386792527724592)) (node (node (lf 83418980732527781374738436) (lf 12080971828) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33538661720085) (lf 5704818709) (lf 9445872513900345131196)) (node (lf 7969822186296669536392) (lf 35738221977645) (lf 12839492374438240485452) (lf 3277077)) (node (lf 123705863905425) (lf 11806208975238779502624) (lf 61029808365639) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3195229) (lf 1335429) (lf 1335429)) (lf 125906229436549) (lf 1613893) (lf 1007723)) (node (node (lf 86321394720901) (lf 11275468816) (lf 86321394720901) (lf 86321394720901)) (lf 12819226791) (lf 14966989007) (lf 1859795)) (node (node (lf 7822230220957885309074) (lf 126456051843126) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 105015642742935) (lf 9076798001593970114710) (lf 141304359002361)) (node (lf 10805797015) (lf 106115557138589) (lf 123710025162959) (lf 3326247))) (node (node (node (lf 9463472261) (lf 3424613) (lf 9463472261) (lf 9463472261)) (lf 127005875364007) (lf 12027664488512300269574) (lf 139104127590605)) (node (node (lf 6493974569610265067656) (lf 123155503644696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 12396644407632502292496) (lf 17114783975)) (node (node (lf 100615582834835) (lf 15436636262) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297241) (lf 136903762026649) (lf 141303419248833)) (node (lf 999903581216882830) (lf 69823350956087) (lf 6510338081) (lf 3522869))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (lf 1532079) (lf 1777873) (lf 140203907735727)) (node (node (lf 46730922074131) (lf 1376419) (lf 46730922074131) (lf 46730922074131)) (lf 92484965266054652776169490) (lf 5704933395) (lf 17114833147)) (node (node (lf 1253401) (lf 138553901154406) (lf 1253401) (lf 1253401)) (lf 12819341499) (lf 6107602973) (lf 3514795)) (node (lf 10805780625) (lf 140200551866551) (lf 55531981545509) (lf 3506497))) (node (node (node (lf 9731907719) (lf 3391869) (lf 9731907719) (lf 9731907719)) (lf 15906349229) (lf 893005) (lf 1007699)) (node (node (lf 117108257235091) (lf 1597608) (lf 117108257235091) (lf 117108257235091)) (lf 1387141674136010772) (lf 1098997070630109332) (lf 1153060609204256956)) (node (lf 10537361555) (lf 68723839311917) (lf 12839492371139302883356) (lf 3375385)) (node (lf 417827) (lf 141300197744817) (lf 1612349146651181094) (lf 3178833)))) (node (node (node (node (lf 1597575) (lf 3211615) (lf 1597575) (lf 1597575)) (lf 30239724199943) (lf 11953940561512599404548) (lf 2056427)) (node (node (lf 918828891648401540) (lf 126453501706256) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 13893165199) (lf 16712114389)) (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (lf 9076653869361651925142) (lf 119311441764505) (lf 141304358969569)) (node (lf 14966595735) (lf 139101174472861) (lf 15101321423) (lf 3260715))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (lf 11342766245) (lf 15503909063) (lf 8855504637150434525356)) (node (node (lf 7674638256168252850312) (lf 10940022812) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833321) (lf 123709085573265) (lf 16577781943)) (node (node (lf 14429659287) (lf 123159530176596) (lf 14429659287) (lf 14429659287)) (lf 101716973658265) (lf 16711884953) (lf 9482761497348356702400)) (node (lf 53328528777241) (lf 11732696719620923932718) (lf 141302345490641) (lf 3473719))) (node (node (node (lf 11208351879) (lf 3424627) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 745551) (lf 8855513644349823500462)) (node (node (lf 29139004497941) (lf 1597603) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 14698586323) (lf 17114816699)) (node (node (lf 1261021641035644936) (lf 16644964464) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9224227824150620029082) (lf 6510256157) (lf 3211529)) (node (lf 15100813457) (lf 17114325175) (lf 1603336999258325028) (lf 3227973))) (node (node (node (lf 84122371432581) (lf 3506557) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 15906480269) (lf 679987)) (node (node (lf 86321931657349) (lf 15302197348) (lf 86321931657349) (lf 86321931657349)) (lf 9002857885867424759956) (lf 1761367) (lf 1720444884832075870)) (node (lf 12550627475) (lf 68723570810909) (lf 69825498701915) (lf 3490073)) (node (lf 1466531) (lf 9445602264933595545776) (lf 1892581) (lf 3375445)))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (lf 10847144907794593103878) (lf 15369674949) (lf 62129722662957)) (node (node (lf 11745239183) (lf 139647641436176) (lf 11745239183) (lf 11745239183)) (lf 35737416622097) (lf 8781650092566125265038) (lf 16980549813)) (node (node (lf 47830433718279) (lf 117660629778496) (lf 47830433718279) (lf 47830433718279)) (lf 106115288719541) (lf 16711885015) (lf 141304224751857)) (node (lf 14966546583) (lf 139100905906333) (lf 17114587355) (lf 3457327))) (node (node (node (lf 13221666949) (lf 3506535) (lf 13221666949) (lf 13221666949)) (lf 12416524453) (lf 8486466157489704943750) (lf 62129856897071)) (node (node (lf 10134659219) (lf 13087506460) (lf 10134659219) (lf 10134659219)) (lf 132504104607913) (lf 132506252353741) (lf 9445854497302812229816)) (node (node (lf 12282159251) (lf 125358687682646) (lf 12282159251) (lf 12282159251)) (lf 136902151184553) (lf 1007707) (lf 3227907)) (node (lf 35736342700049) (lf 140200686117051) (lf 1153045214564843680) (lf 3277117))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (lf 90673421238059478307602444) (lf 1794253) (lf 62129722499121)) (node (node (lf 46732801155093) (lf 1925283) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 14698569875) (lf 8389500989)) (node (node (lf 101715631349909) (lf 139654889193596) (lf 101715631349909) (lf 101715631349909)) (lf 68723839311931) (lf 8389304397) (lf 3522833)) (node (lf 123705863938201) (lf 35738356260897) (lf 15369543845) (lf 3227975))) (node (node (node (lf 10268778629) (lf 3408255) (lf 10268778629) (lf 10268778629)) (lf 7449468967) (lf 6376005711) (lf 2007251)) (node (node (lf 117108257235077) (lf 16107503728) (lf 117108257235077) (lf 117108257235077)) (lf 1499191) (lf 1540282755446358038) (lf 14093884496544365527102)) (node (lf 88521223397525) (lf 95509714816837451367415836) (lf 69825364451415) (lf 3326235)) (node (lf 55528894275589) (lf 9445602263833815416992) (lf 1876137) (lf 3539285))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490135) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229469349) (lf 1630403) (lf 893035)) (node (node (lf 11342651529) (lf 83572547584016) (lf 11342651529) (lf 11342651529)) (lf 12819243183) (lf 7449862223) (lf 2056419)) (node (node (lf 117110136283269) (lf 105565196386356) (lf 117110136283269) (lf 117110136283269)) (lf 1396146124410372118) (lf 9076798002144061571222) (lf 9445881521099197104318)) (node (lf 846764701413228684) (lf 139100906021045) (lf 123710025195735) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3309923) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 56630687948871) (lf 110016824868412175078228012)) (node (node (lf 44533509398537) (lf 13087473688) (lf 44533509398537) (lf 44533509398537)) (lf 62126769446929) (lf 62128917192781) (lf 16712130791)) (node (node (lf 10256777027746147745798) (lf 139650862661696) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 136902151184567) (lf 123709622493337) (lf 141304224555201)) (node (lf 999903581619568790) (lf 35738356244535) (lf 9371954918371161194702) (lf 3424565))) (node (node (node (lf 2617319431) (lf 3408241) (lf 2617319431) (lf 2617319431)) (lf 876603) (lf 1712325) (lf 69826438291503)) (node (node (lf 1220629) (lf 10469859356) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 1728595) (lf 8523833435)) (node (node (lf 14429905047) (lf 138553498501216) (lf 14429905047) (lf 14429905047)) (lf 4228358203) (lf 8389402715) (lf 3350935)) (node (lf 10805813393) (lf 140200686117039) (lf 8634112179769926238370) (lf 3408193))) (node (node (node (lf 1188959098322862084) (lf 3309947) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11611185293) (lf 663629) (lf 132507192107185)) (node (node (lf 83418980840616371454885892) (lf 12215189558) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1387141674136125476) (lf 1531270608053633044) (lf 1153060609606975676)) (node (lf 7969822190145161576584) (lf 35738221977629) (lf 12839366270349736509468) (lf 3326229)) (node (lf 123708011454617) (lf 1441187619047604256) (lf 56631493189671) (lf 3260747)))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 1597573) (lf 1597573)) (lf 6641602578041397330052) (lf 55531042086981) (lf 1941739)) (node (node (lf 95118293082253) (lf 13087408144) (lf 95118293082253) (lf 95118293082253)) (lf 11745419407) (lf 16040730831) (lf 1728691)) (node (node (lf 7822230218758660702340) (lf 12214689846) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 135802505322663) (lf 123709622509781) (lf 141304359002353)) (node (lf 12819112091) (lf 139101174472885) (lf 140202833862871) (lf 3162411))) (node (node (node (lf 10000343173) (lf 3457381) (lf 10000343173) (lf 10000343173)) (lf 127005875298439) (lf 12027736546106338197510) (lf 139104127590573)) (node (node (lf 7674566190327676371080) (lf 126454038577176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 15101206735) (lf 17114783959)) (node (node (lf 118207768879251) (lf 2031683) (lf 118207768879251) (lf 118207768879251)) (lf 106115288703145) (lf 16711950553) (lf 9482770506747171700960)) (node (lf 1318945) (lf 69823350956079) (lf 6510223393) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3539313) (lf 10134560903) (lf 10134560903)) (lf 1053944579064430754) (lf 972891882010476680) (lf 140203773452495)) (node (node (lf 29139004465171) (lf 12080930868) (lf 29139004465171) (lf 29139004465171)) (lf 12282405043) (lf 6107619411) (lf 16980599003)) (node (node (lf 10330320810210796666888) (lf 2031723) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12685107379) (lf 8389353501) (lf 3547567)) (node (lf 12953329817) (lf 17114325179) (lf 59930162274341) (lf 3522881))) (node (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (lf 15906218125) (lf 15906513101) (lf 1007667)) (node (node (lf 99516339626131) (lf 14228455508) (lf 99516339626131) (lf 99516339626131)) (lf 103916265447573) (lf 9002984002601856041108) (lf 2089087)) (node (lf 12550643867) (lf 68723839311901) (lf 12839492374437837766684) (lf 3408153)) (node (lf 811043) (lf 141300197728433) (lf 1612345298024710182) (lf 3211601)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 14295867589) (lf 1941613)) (node (node (lf 918828892453707908) (lf 131951059927056) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452239) (lf 16040845519) (lf 16712114357)) (node (node (lf 30238247673875) (lf 12885450816) (lf 30238247673875) (lf 30238247673875)) (lf 9076626847213796245654) (lf 15101272279) (lf 141304358969537)) (node (lf 14966841505) (lf 103915996946589) (lf 17114603743) (lf 3309867))) (node (node (node (lf 11074117765) (lf 3408231) (lf 11074117765) (lf 11074117765)) (lf 101716705222823) (lf 14430036103) (lf 1957999)) (node (node (lf 7674638256168252833928) (lf 11275567132) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 15101206733) (lf 16577650871)) (node (node (lf 100615582834823) (lf 16644735060) (lf 100615582834823) (lf 100615582834823)) (lf 136901614280873) (lf 1794139) (lf 3162371)) (node (lf 35736342732817) (lf 11732696719070832541742) (lf 1153045214564909264) (lf 3506487))) (node (node (node (lf 13355835527) (lf 3506547) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 12175328519692063703106) (lf 1974385)) (node (node (lf 46731190542357) (lf 14228414548) (lf 46731190542357) (lf 46731190542357)) (lf 12282388627) (lf 14295916691) (lf 2072701)) (node (node (lf 1261025489527685128) (lf 138554572243056) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1548349) (lf 8389402701) (lf 3227913)) (node (lf 15101075617) (lf 17114325167) (lf 1603340847750348836) (lf 3293509))) (node (node (node (lf 92918464454789) (lf 3539325) (lf 92918464454789) (lf 92918464454789)) (lf 7449485359) (lf 1062963875027648652) (lf 1666398938913718322)) (node (node (lf 99516339658901) (lf 15436415078) (lf 99516339658901) (lf 99516339658901)) (lf 9002839869819446395028) (lf 52232641470535) (lf 1720444884832075838)) (node (lf 1286173) (lf 68723570745373) (lf 53332690001999) (lf 3522841)) (node (lf 1859747) (lf 9445602264933595545760) (lf 2040039) (lf 3391829)))) (node (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (lf 10847144912192639614982) (lf 14295801989) (lf 68727060930637)) (node (node (lf 13892722831) (lf 85772107743256) (lf 13892722831) (lf 13892722831)) (lf 62126769446959) (lf 1712209) (lf 16443547861)) (node (node (lf 47832447000599) (lf 123158187999296) (lf 47832447000599) (lf 47832447000599)) (lf 101717107974313) (lf 14564384921) (lf 141304224751841)) (node (lf 14966546575) (lf 7084401006900703232156) (lf 140202699579599) (lf 3522863))) (node (node (node (lf 13221798021) (lf 3539303) (lf 13221798021) (lf 13221798021)) (lf 11342749833) (lf 14564335815) (lf 69826572574799)) (node (node (lf 10403094675) (lf 116558702215196) (lf 10403094675) (lf 10403094675)) (lf 8855234388183685070992) (lf 123709085556881) (lf 2056315)) (node (node (lf 14429642899) (lf 126458199326806) (lf 14429642899) (lf 14429642899)) (lf 136902151184537) (lf 8255135771) (lf 3252619)) (node (lf 53328528744465) (lf 106115691372719) (lf 9445746397715736690848) (lf 3211583))) (node (node (node (lf 7305658333200028598407) (lf 3162491) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686309) (lf 1794255) (lf 1657386792662171728)) (node (node (lf 29139004465157) (lf 2031651) (lf 29139004465157) (lf 29139004465157)) (lf 33538661834789) (lf 8043744303020015894674) (lf 1711436586065690684)) (node (lf 6789122479188201341064) (lf 33539064504349) (lf 5704884253) (lf 3391763)) (node (lf 106113677893777) (lf 35738356162593) (lf 130307497435301) (lf 3342663))) (node (node (node (lf 11342520453) (lf 3441023) (lf 11342520453) (lf 11342520453)) (lf 4228243471) (lf 7449747535) (lf 2007219)) (node (node (lf 117110136316053) (lf 2031784) (lf 117110136316053) (lf 117110136316053)) (lf 34638307680295) (lf 1540278906820018198) (lf 141304358756543)) (node (lf 86322065875085) (lf 106115557187765) (lf 69825364418639) (lf 3178789)) (node (lf 10773132750418740527108) (lf 565315) (lf 2040049) (lf 3359063))))) (node (node (node (node (node (lf 1106053) (lf 3539287) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 1728707) (lf 909419)) (node (node (lf 9887797112474236461060) (lf 85771570872336) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11879702671) (lf 6375989263) (lf 2056403)) (node (node (lf 6641530511650192507012) (lf 16644472884) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396149973036613654) (lf 9076770979996205891734) (lf 9445881518900173848766)) (node (lf 846763051944411276) (lf 139100906021021) (lf 140202833862875) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3375461) (lf 4630683653) (lf 4630683653)) (lf 127004935774343) (lf 47834057990151) (lf 139104396091597)) (node (node (lf 82209907356971112272592904) (lf 116558433779736) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 106114751783081) (lf 62127843418129) (lf 16712130775)) (node (node (lf 10256777044238822162438) (lf 14228676692) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 101717107875993) (lf 16711885013) (lf 141303956250849)) (node (lf 999903581619568782) (lf 69823350956091) (lf 1843297) (lf 3473717))) (node (node (node (lf 4764803079) (lf 3441009) (lf 4764803079) (lf 4764803079)) (lf 10994736881380318609442) (lf 1777861) (lf 140203907735783)) (node (node (lf 15944596496403) (lf 16644276252) (lf 15944596496403) (lf 15944596496403)) (lf 3959873587) (lf 5839167571) (lf 8523833403)) (node (node (lf 118209782145159) (lf 16644866148) (lf 118209782145159) (lf 118209782145159)) (lf 4094124083) (lf 6510305309) (lf 3416479)) (node (lf 12953329821) (lf 17114341567) (lf 1876069) (lf 3440961))) (node (node (node (lf 84122371432583) (lf 3342715) (lf 84122371432583) (lf 84122371432583)) (lf 15906218149) (lf 630853) (lf 17248952557)) (node (node (lf 86321931657363) (lf 12886278208) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136125460) (lf 1098997070630109380) (lf 1153060609606910140)) (node (lf 7969822190145161560200) (lf 68723839311925) (lf 12839492374438240485404) (lf 3211543)) (node (lf 303139) (lf 1441187618913386528) (lf 61029808136231) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3293533) (lf 1204359) (lf 1204359)) (lf 8412490009117514285188) (lf 55531042021381) (lf 1958123)) (node (node (lf 112710479126669) (lf 123154966773776) (lf 112710479126669) (lf 112710479126669)) (lf 16040452263) (lf 14966972615) (lf 9224480056518695862450)) (node (node (lf 7822230220957683957892) (lf 16644489270) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7010591510958326464662) (lf 14564384981) (lf 141304359002337)) (node (lf 14966595739) (lf 106115557073053) (lf 15101321431) (lf 3195179))) (node (node (node (lf 11074084997) (lf 3506533) (lf 11074084997) (lf 11074084997)) (lf 8486285992611741450374) (lf 14430101703) (lf 139104127393965)) (node (node (lf 7674638247921714299016) (lf 10201423896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766697) (lf 14027448465) (lf 17114783927)) (node (node (lf 10268893319) (lf 2031811) (lf 10268893319) (lf 10268893319)) (lf 106115288703129) (lf 15101272217) (lf 9482770506747171700928)) (node (lf 18143888220177) (lf 69823216705591) (lf 1585320401457250336) (lf 3408183))) (node (node (node (lf 11208302727) (lf 3359091) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 647245) (lf 140203773452463)) (node (node (lf 46732801122323) (lf 12215148598) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 5839151123) (lf 16980598971)) (node (node (lf 10330320810210796666888) (lf 2031851) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12685107355) (lf 6510256205) (lf 3383707)) (node (lf 15100813465) (lf 12819292335) (lf 1603340847750594628) (lf 3547567))) (node (node (node (lf 10268778631) (lf 3441021) (lf 10268778631) (lf 10268778631)) (lf 1433647) (lf 15906480325) (lf 811091)) (node (node (lf 117108525670547) (lf 14362673238) (lf 117108525670547) (lf 117108525670547)) (lf 6936804533563976614036) (lf 1098995421161226388) (lf 69827243532351)) (node (lf 14698127515) (lf 33538661785629) (lf 1826911) (lf 3424537)) (node (lf 1351843) (lf 141300197728417) (lf 1612349146650951718) (lf 3293521)))) (node (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (lf 56628540137479) (lf 15369609413) (lf 68727060930661)) (node (node (lf 9731956871) (lf 16644177936) (lf 9731956871) (lf 9731956871)) (lf 8781505959783715618958) (lf 14966972559) (lf 16980549861)) (node (node (lf 47830433718291) (lf 13087801408) (lf 47830433718291) (lf 47830433718291)) (lf 9076653869361651826838) (lf 136904298930391) (lf 141304358904001)) (node (lf 10403111055) (lf 139100905971885) (lf 140202699612375) (lf 3326251))) (node (node (node (lf 13221601413) (lf 3424615) (lf 13221601413) (lf 13221601413)) (lf 11879653543) (lf 127008023109831) (lf 69826572574823)) (node (node (lf 1543675923) (lf 100066027552796) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 16174948557) (lf 17249018041)) (node (node (lf 118207768879239) (lf 138552693194836) (lf 118207768879239) (lf 118207768879239)) (lf 136901614280857) (lf 778331) (lf 3187075)) (node (lf 53328528777233) (lf 106115691405495) (lf 1013431976446263456) (lf 3522871))) (node (node (node (lf 11208417415) (lf 3539315) (lf 11208417415) (lf 11208417415)) (lf 4094009381) (lf 1695949) (lf 62129856946225)) (node (node (lf 29138736029701) (lf 15033720928) (lf 29138736029701) (lf 29138736029701)) (lf 12550824083) (lf 14698602707) (lf 8389615725)) (node (node (lf 1261025489527668744) (lf 16913465468) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738222026805) (lf 6510190621) (lf 3326217)) (node (lf 88521223381137) (lf 1581121) (lf 15906676933) (lf 3342661))) (node (node (node (lf 9731907717) (lf 3359103) (lf 9731907717) (lf 9731907717)) (lf 4228243495) (lf 1695823) (lf 2023669)) (node (node (lf 117108525703317) (lf 1376363) (lf 117108525703317) (lf 117108525703317)) (lf 9002857884217955877012) (lf 52232641372183) (lf 1720444884831944766)) (node (lf 2214830101) (lf 95507501207548606221221916) (lf 69825498701911) (lf 3195163)) (node (lf 1351717) (lf 9445602264933595480224) (lf 1892521) (lf 3473749)))) (node (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 125908377247941) (lf 68727060930605)) (node (node (lf 11745222791) (lf 10939990040) (lf 11745222791) (lf 11745222791)) (lf 62125695688721) (lf 62128917192783) (lf 16443547829)) (node (node (lf 47832446984211) (lf 131954281152576) (lf 47832446984211) (lf 47832446984211)) (lf 101717107974297) (lf 136903762043033) (lf 141304224751809)) (node (lf 14966841499) (lf 9298023808194401697964) (lf 14967038159) (lf 3309875))) (node (node (node (lf 7231862348606289805445) (lf 3342701) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6789194545579406164104) (lf 1712327) (lf 69826572574767)) (node (node (lf 10403111059) (lf 117658213859356) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 16175079633) (lf 8523849851)) (node (node (lf 118209782145171) (lf 16644751446) (lf 118209782145171) (lf 118209782145171)) (lf 136901614182553) (lf 14967070875) (lf 3260675)) (node (lf 53330676293657) (lf 12953575607) (lf 1153045214162190496) (lf 3277119))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 12685025453) (lf 1053962173398220994) (lf 1657386792662171696)) (node (node (lf 46732801187861) (lf 2031779) (lf 46732801187861) (lf 46732801187861)) (lf 33538661834773) (lf 1744981) (lf 141304224653501)) (node (lf 7969714099905612644488) (lf 68723570860085) (lf 8389304349) (lf 3522835)) (node (lf 123705863938193) (lf 1441187619047702576) (lf 9003074083391570215076) (lf 3162443))) (node (node (node (lf 92919001391241) (lf 3473791) (lf 92919001391241) (lf 92919001391241)) (lf 7449600047) (lf 6375989319) (lf 2056439)) (node (node (lf 99516339626117) (lf 16912810108) (lf 99516339626117) (lf 99516339626117)) (lf 34638307581975) (lf 1540282755446259734) (lf 9445881521099734106334)) (node (lf 6936696433977169445004) (lf 106115557187741) (lf 12913153249393756520526) (lf 3227941)) (node (lf 10773348923200854310916) (lf 581699) (lf 1974441) (lf 3408215))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13e2364c60b0d91 0xc5a4aec4250aea 0xbe2187c30f0d06 0xe54177c2ef0cfa) (w 0xc4a103c0ff040e 0x80c17742f9859a 0x1afc37b431781fe 0x258626384fa92bf)) (q (w 0xeee1dd83c50499 0x20a24b1c66b0ded 0x2596422882990da 0x1b9a238c4710125) (w 0xb9a373c6eb0cf2 0x259e16086eb81b6 0x25a6356859d0a01 0x1eb24b5c8790ff9))) (q (q (w 0xc0c3b587ad90f2 0x36c4b6c2c102a2 0x25c6436886a92df 0xf44380828f0631) (w 0x1b9c1c3839b049a 0x1cdc3be81fe92e7 0x5424bac0050e6a 0x18dc37a4977823a)) (q (w 0x1a0434386fe92f3 0x25f64b5876a92f7 0x19b4181497f89f6 0x1ed44c1c6f71303) (w 0x20143a4874b10fa 0x19cc27d47499002 0x13c433d84e8930b 0x13c634384ea89d3)))) (q (q (q (w 0xc0a4c3c6990dc2 0x1b2c37049898582 0x14124c6c6991317 0x21da4c7c1330d5a) (w 0x264e434899190f2 0x140e28186810a11 0x13b24cac58b085e 0x21124cbc105083a)) (q (w 0xcfc473499992e2 0x19bc2f4499b9242 0x1ff441984f9133b 0x1c2c4c5499f8e9e) (w 0x1a6c4ab498b8d22 0x1c7448e49a18d2a 0x1ca449149a38e3e 0x1b824d1c9a3128a))) (q (q (w 0x73c0b249a58cfe 0xccc19788e6934f 0xee41e1824c9353 0x26b60e681649357) (w 0x24d24d7c5c10bd1 0x229a4d8c5330a52 0x26ce4d888b10a4e 0x26d6299852f1285)) (q (w 0x26d4458852d1155 0x26e630088a0936f 0xce44d649bb9162 0x1b2c38886e4937b) (w 0x270607e84ea937f 0x270e4a181d51241 0x213e3a7884f0ce9 0x266a4e2c86d0f89))))) (q (q (q (q (w 0x1c2c49149c7867a 0x1c7c49249c98e2a 0x1f824e4c9c912b6 0xce447e49cb90c2) (w 0x1b924cdc99b138e 0x1a6c4df49c78d96 0x21e440c49cd871a 0x27462d78877139f)) (q (w 0x274e1578201047d 0x7542ca87190b71 0x275e300890693ab 0xcdc47e49d991c6) (w 0x180449a49db8666 0x1b924efc8ed13bb 0x278638786cb072e 0x16ba3d2c85b0f49))) (q (q (w 0x207c2d749e39032 0x24724f2c7cb0e96 0x5940e788f1137a 0x25643888920937b) (w 0x200a4e4c9c912ae 0x244a4f3c8391096 0xc3a489c3c7077e 0x180448749e987a6)) (q (w 0xf4c18949eb91ca 0x21b43fa49ed8d5e 0x1ff64e787fc8feb 0x1e8a40fc821103d) (w 0x27b448449cf938a 0x10cc28349ef924a 0x228c19d88b093e3 0x1bca451c99b1142)))) (q (q (q (w 0x1a4435d49f38d7e 0x1d2c3d482e893eb 0x163c282474b8ff2 0x27e633586f293ef) (w 0x1bd24fdc41509cd 0xcfc48349fd8d7e 0x1b8a4edc9db11c6 0x27941f349ff8d96)) (q (w 0x168421a85089403 0x1a844e045098d5a 0x280e21a85029383 0x1afc502c3ab0ded) (w 0x28263008942940f 0x21e43e14a0b91e2 0x283e38789c6941b 0xf923bbc8610eed))) (q (q (w 0x21dc3a78a118f86 0x284e43c88688e9f 0x1f0a091c7670245 0x70c0d047678f5a) (w 0x285e34182f2942b 0x93250cc533118d 0x9e41804a1b855e 0x1054274427984fa)) (q (w 0x287615d83fa84fb 0x1ba250fc1c30345 0xb041744a2188e6 0x23b407e88e29447) (w 0x289e43c8842944b 0x28a648380fd1269 0x28ae33e86890dc5 0x28b634886991269)))))) (q (q (q (q (q (w 0x26a4482833911c5 0x26a64368844920b 0x11543ca88150fcd 0x88c18a4a2f848e) (w 0x28ce35486ba9463 0x3c451ac2d105e5 0x28e615d83f2946f 0xbba51dc4350031)) (q (w 0xe343724a3d8402 0x1d143cb4a3f8d36 0x19ec2834797848e 0x290e26884ea9483) (w 0xc3a522c6af0625 0x1a6c3724a478446 0x1b3c1264a498732 0x263e2d0898e9497))) (q (q (w 0x1be2526c1c302bd 0x1a642754a4f8c6e 0x238c193890294a3 0xccc18f88e49207) (w 0x97412649039206 0x295643687a294a7 0x24be46f892f0031 0x295e193833f121d)) (q (w 0x1b9a52cc67b0dc9 0x20843d44a5b8c4e 0x139252fc7f914bb 0x2986160874b8e96) (w 0x298e28e8533127d 0x2996416884b0fed 0x141a533c5d309ca 0x5ac0614a69886a)))) (q (q (q (w 0xbca536c2d514d7 0x87c1874a6f8732 0xf2e1e5824c94e3 0x1be2506ca0d10ed) (w 0x1a342774a738e9e 0x1fe641087f894eb 0x28ea53bc3bf0625 0x1a342834a3b880a)) (q (w 0x29ee0ed815e94f3 0x20ca53ec58f0a05 0x1a3418a487990f2 0x1b342a04a7f8d02) (w 0x2a0e33984e49503 0x1aea3cac795048d 0x289c43b4a858d46 0x289e37c866110ef))) (q (q (w 0x1b82543c8770de9 0x25ce4b98a898cfa 0x5c626d81710a81 0x13ea26dc74f12f1) (w 0x1ad418a474f92c6 0x233e0f881f3119e 0x258e166869b14dd 0x29be0ec839307f5)) (q (w 0x21ba545c76707c1 0x216c43747a58f4a 0x2a3e4e782e6951b 0x1b72548c08102bd) (w 0x1eb44344a939326 0xeac5458300952b 0x27164e2886a952f 0x169254cc0f302cd))))) (q (q (q (q (w 0x684247853f8a7e 0x216c40045a58352 0x2a6e27c887d1003 0x1ec254ec6cb0dfd) (w 0xc043d8c87d10b6 0x216439d4a9f8dee 0x2a8e00287911543 0x2a961c283970499)) (q (w 0x11540028aa10fc5 0x2a9e16082e49543 0x1742554c8590fc5 0xb3417a4aab8cd2) (w 0x2abe2bb84f8955b 0xf92558c16f0a81 0x19c41804ab38756 0x2ade1608300956b))) (q (q (w 0xe1e1c3839b0499 0x30a1cdc7450e85 0x98c126474385a2 0xbe417a82f30792) (w 0x20844024745859a 0x28d255dc7b51573 0x1af437b4a3581da 0x2afe169824c957b)) (q (w 0x2ada560c0ff12c5 0x1ed41834ac38756 0x2b1e26384f8958b 0xb9c564c9cf07c1) (w 0x2b36369824c9597 0xf9c4e2c9c50db9 0x2aec1824acf86ce 0x2b4e30f86dc95a3)))) (q (q (q (w 0x1dd256ac6570db9 0xe3c4d547758e9a 0x2b5e0e383fb07f2 0x1256cc4a90b5d) (w 0x259a39dc73d0e76 0x5b40d2473d86aa 0x2b7614c83e495b7 0x1eda56fc2cd05e1)) (q (w 0x88412647b78e9a 0x2b8e0b6818495c3 0x1eaa511c0db1445 0x2a8c1234ae58e9a) (w 0x2b9e1048ade9547 0x91a556c3211559 0x19a42e747918f22 0x1f8e3f1845495d3))) (q (q (w 0x932575c37d0499 0x2122576c3950706 0x2bbe40e88499096 0x2bc6368859b1561) (w 0x2bce3d1886d0ed9 0x1f34331874d1099 0x2bd601c82f28e9b 0xba2131c26305e5)) (q (w 0x30416c4af781b6 0xb663368a048183 0xf92502c32115bd 0x5b41a94af98f8e) (w 0x2bf619082f895f7 0x1db257fc66d0ded 0x1cd40024b018fea 0x5ac0d247358e6e))))))) (q (q (q (q (q (q (w 0x2c164b587a09607 0x4744bb897d09f9 0x2b4427e497d898e 0x184e3098acc95a3) (w 0x1cde39b875100c9 0x1f1c3b7c85b0edd 0xf94583c151159b 0xb4e16983529613)) (q (w 0x1cde22a87370fbd 0x2aba585c6cb0e01 0xe8c1834b0d898e 0x2c4638f88e6961f) (w 0xb9a32cc6590b5d 0x5523a3c7470f46 0x1c223d1c3e7159a 0x35c0ab4acd87a6))) (q (q (w 0x2c560b581829627 0x29763b98a5d05cd 0x1ff42d74b1782a2 0x108427447fd89fe) (w 0x23bc2bb89009633 0x135416a868e9637 0x29ae0778a6a963b 0x60a58fc0730159)) (q (w 0x72c0b24b2182de 0x2b241724b238102 0x2c9626885049593 0x2c9e30f83710db9) (w 0x204a32dc65b07cd 0x160c4e5c4551396 0x2c7e0458b1e8b07 0x28a1a7c34f073d)))) (q (q (q (w 0x2140b34b29851a 0xcfe299833f1657 0x2aee1848abb09f9 0x197a575c38915d5) (w 0x23c2596c6f310ee 0x1d9c1834b2f8a5a 0x163c2db476787ca 0x2cce20584e89663)) (q (w 0xf8259acb0707cd 0x4c41894b37835a 0x19c42e84b398656 0x1eac41582e91677) (w 0x21d443787cf10b6 0x2a1e543865e8f57 0x1bee2f486690df5 0x2baa4cec99d09f9))) (q (q (w 0x2cf61fc83f5055a 0x176637185d905e1 0x1b8c344825d05e1 0x26c0594b3f84c2) (w 0x2d0e31b86f29683 0x1aea5a2c85b10f9 0x9325a3c6930a46 0x97c15e4b498c9e)) (q (w 0x2d2e1fc83f50512 0x1402546ca8d1055 0x2bd45024b4d8b16 0x16142804af5859a) (w 0xe3c1264b4f89ae 0x16543814b5186fe 0x2d563ba814e96a7 0x17ac36e8a131065))))) (q (q (q (q (w 0x27ba419c5c10c2e 0x191451749ef8226 0x19bc2f64a138c86 0x197c42d884696af) (w 0x20ca5acc5eb106e 0xbd25adc6bf0c6e 0x2d7607c8167005e 0x17b25afc9650cbd)) (q (w 0x201433888211076 0xfec1de8b50900b 0x19a42f44b6187f2 0x13f44028aba96c7) (w 0x2d9625a85be900b 0x173a415c85b1055 0x2d1441b4a6594ca 0x20e64258838968b))) (q (q (w 0x16e25b3c58f0b79 0x1ec54c4b698b0a 0x2db630b86dc96d7 0x582416c84b1059) (w 0xfe25b7c165005a 0x2bac4d58b718506 0xad44d54b738712 0xa5a5bac3f507f6)) (q (w 0x2dcc4d582ad0136 0x2dce5ba838915d6 0x13f25bbc22b0621 0xedc1264b5796ae) (w 0x2dee2868b2496f3 0x2df6016802f05dd 0x13b2529c28514a5 0x11cc04a4b7f81fa)))) (q (q (q (w 0xe6e1cd80049703 0xfd25c1c5850a05 0xc425c2c3550746 0x19725c3c3bd16e2) (w 0x26c0d44b89908a 0x2e3604b80b29717 0xe821e5c3d10795 0x82c17a4b8f8496)) (q (w 0xa3c188420b8d3e 0x1b2c1e887011723 0xa2c18a4b938d5e 0x9345cac2cd05f2) (w 0x17aa5cbc67f0d9e 0x1acc17c4b998b82 0x98e13182f49737 0x2e7610883a3061d))) (q (q (w 0x21ae43589a90cbd 0x6a23e6c7cf0f99 0x26a61e7830f051a 0x1d125cfc283061d) (w 0x27424d4745972a 0xb345c98aa49743 0x13b420d820e9747 0x14c0554ba585ea)) (q (w 0x26ac1fc4ba7809e 0x15c1884ba983aa 0x2eb65a286f89757 0x93241bc85b106d) (w 0x2c2a5d7c3910702 0xfe25d8cbaf0512 0x13b25cfc3bd173e 0x2a4c4af44ed8062)))))) (q (q (q (q (q (w 0x24441b688b69527 0x252c1b688c29223 0x115455487d29767 0x4c44f64aa98826) (w 0xadc1fd4bb5859a 0xf3438142b78712 0x1c1a5dbc613049a 0x83a382c7050cfe)) (q (w 0x11c2383c03504ca 0x14c5944471806e 0x1c1e0f787069653 0x194a21dc4050875) (w 0x183c32846538c1e 0x102620485c48ca3 0x265226ec40709b9 0x7c411845c58a2a))) (q (q (w 0x8be0f8822e8463 0x18c2319c60d0c65 0x7bc107460d8c1a 0x8360f7820c841f) (w 0x2bf2318c6951409 0x1a5455649958d52 0x3061a880c0940b 0x294a1a8c31f1769)) (q (w 0x18143124a5383de 0x188e30286228c4b 0x86210ec1e90439 0x7a410d421983d2) (w 0x7ae0f582ca83d3 0x10aa10dc3fd0825 0xffc21642cb87fe 0x7f60f381fc87ff)))) (q (q (q (w 0x170a208c3fd0821 0x79c0ff44138c12 0x10ae34d89e083ff 0x2bd2216c1430a11) (w 0x1aa459c45098642 0x27860eb8b1e8b87 0x2cfa556c6a116fd 0x4744f74af5872e)) (q (w 0x2bf60e88b7493df 0x284a58fc3ed1761 0x7445b94a138c0e 0x25ce36589729673) (w 0x120f3c1e712e9 0x1ce400247418e82 0x1639f80048e73 0x2e239fc75d0171))) (q (q (w 0x1e3412340b98ebe 0x1d7e3c782468ebb 0x96a123c793048d 0x1e6c140425b8f32) (w 0xa063ce82808f1b 0x11520f5c79f03d5 0x1f8422a478f8fbe 0x1e663f284548f27)) (q (w 0x11523cdc7e708a9 0x209420944558fd2 0x1e7642886748827 0x19d23cfc8530ce9) (w 0x215433a47df90ae 0x1f8643186c88ceb 0x1b223f2c8670d91 0x217436447e790ca))))) (q (q (q (q (w 0x1cfe436873e8d93 0x96a3cec86d0f39 0x212c3c6425b9096 0x1e7e42d879e8f1b) (w 0x1d6a3b9c8210ee5 0x1f3c05c475b8f9e 0xa063e782808173 0x1e3a3aec85f0eb9)) (q (w 0x217c364478f90be 0x1f3e430880a8d93 0x1d7a39cc8610e71 0x21843c9475f90c2) (w 0x1d5642c87548f27 0x1e1a3bfc8590efd 0x21643e9478790b2 0x1f6e42c87da8fa7))) (q (q (w 0x91a002c8410009 0x21043cc42479082 0x1f5640a87d48f33 0x203a3f4c8150fdd) (w 0x20543a047ef902a 0x1e6e40a879a8e83 0x1dea3c1c7c10f05 0x1f043c5477b8f82)) (q (w 0x1d5e3e087568f17 0x623b2c7c10ec9 0x100c00c4407880e 0x101620280188807) (w 0x6222cc4590031 0x249c00c47c191d6 0x203e48b80189017 0x6240ac9310031)))) (q (q (q (w 0x229400c48219256 0x21064948018904b 0x62425c88d0031 0x5c22f40199176) (w 0x2146469845e802f 0x117a006c00d08bd 0x236c42840138026 0x7d60fa840888bf)) (q (w 0x1422060c1f30181 0x7b420944098d2a 0x104e46587c083db 0x203a284c8d51015) (w 0x238440a47c191a2 0x203e46c88209017 0x210240ac89f1049 0x2224425482191ae))) (q (q (w 0x664598018904b 0x2c7a420c69b15e9 0x1abc4b943e987d2 0x135420e84069097) (w 0x214634c84eb09d2 0x214e16282c31545 0xbd4131802f041d 0x4c00b892e90ab)) (q (w 0x24ba42bc94f001a 0xc0a42cc1350256 0x2176441885b8f6e 0x18cc42fc26b0dc9) (w 0x13a4237868710c3 0x218e4c3869909d6 0x1b4c13183a105e5 0xf2c52246d38d12)))))))) (q (q (q (q (q (q (q (w 0x3ac07d841290cb 0x21b610182f490cf 0x1b4a444c69b059a 0x218437046d38cf2) (w 0x12c625885b490c3 0x13a44e084d50805 0x139c2378860911b 0x227e34c898d0d96)) (q (w 0x4ae09a812b0825 0x1742452c74912c1 0xfe245dc7a7105a 0xf165d783e9078a) (w 0xfd415682b516f1 0xef41fc43e987f6 0xf161e283f491a7 0x104246ac03905e1))) (q (q (w 0x99c31948db8fa2 0x23ae33f86e491c3 0x29543fa8a8305cd 0x1b941308a4a922f) (w 0x1b2c38149278dce 0x24ae31a865e9253 0xbcc01c8267041d 0x1b9c372868905e2)) (q (w 0xad4156824c9263 0x25d608a873a92e7 0x270624f84a508a9 0x141a525c6190cb9) (w 0xb3c57d4a838d0e 0x198437885ae9547 0x166426b8ab08de3 0x1dd44264af58d9a)))) (q (q (q (w 0x136409e80c2963f 0x3b40b582d1167f 0x208c42686f096e7 0x49c00287688de3) (w 0x2dd61648302824f 0x51453b4b79822a 0x243c35a82cd0636 0x2dfe356892894ef)) (q (w 0x1b925d8c5cb0f39 0x91c3dd4bb58d9e 0xf1c5bf437b86f6 0x1d8a5dcc7110b42) (w 0x9741074763800a 0x40c28784ea84bb 0x2ef608184ea9777 0x10bc4b44bbf8d36))) (q (q (w 0x2f40828a3a9783 0x165c2a084eb0a02 0x143c5e089fb10ae 0x1b2c26888df0d36) (w 0x166442b4bc38d5a 0x31c3a04bc58b3e 0x170431b85e8978f 0x2f2e2e686629793)) (q (w 0x2f3604580770169 0x2e325e7c7111251 0xf1c1fb4b8d80d6 0x25c04680aa97a3) (w 0x2f5618d831297a7 0x280a4bac11912e9 0x26444c14bd78286 0x260e41188190f6e))))) (q (q (q (q (w 0xdda5ecc6bf16d9 0x91c3df43778f72 0x29a25edc3450766 0x167c2814a698286) (w 0x2f7e356870897bb 0x2f865e68b8d125d 0x24ba4cbc6a1132d 0x1bd25f1c13d0286)) (q (w 0x27fa5f2c27304ea 0x1c5c5e84be78e22 0x1fae3c787ea97a3 0x9c208839b0fad) (w 0xc6c1794be987fa 0x143c2824beb859a 0xf4c4944bed89a2 0x3963b180e497df))) (q (q (w 0x2e623b1c1c717a1 0x17a25e8c27504e2 0x2faa5f8c47f090a 0x10425f5c69b071a) (w 0x16844ad4bf388c6 0x2fd62e085ce92b7 0xc6c34d838d15bd 0x119c23585d48637)) (q (w 0x32c063856a97ef 0x1f8c3cc873b101a 0xbdc34486e497f3 0x2ff633885ce97f7) (w 0x173a5ffc4e317d1 0x1a6c5fd4c0188d6 0x300e30a86e097f7 0x301631082530db9)))) (q (q (q (w 0x2eee35084d11775 0x301e36b85c9109d 0x2f52574cae90db9 0x2aac6024bd5859a) (w 0x143c4f84c058c42 0x51418c49f189a2 0x108c2b785029813 0x303636386f49817)) (q (w 0x1a6c1cb862913fd 0x1a6c38689c6981f 0x304e00b84049823 0x2f8260ac70d181d) (w 0x1efc1da4be1838a 0x3c41318ba4876b 0x1efe4cb86a105a2 0x1ad421a81470a0d))) (q (q (w 0x12dc20a844c974b 0x141c2cb804d10ae 0x13443568bc10a02 0x134428544b7886a) (w 0x1dbc3e383e0982f 0x306e36786e89833 0x30765f18bc50a05 0x1eb44c882d90605)) (q (w 0x307e4c886f685b3 0x215a610c46110ad 0xa4c5db4a5b94b6 0x308e6078b7f153a) (w 0x1a5456f8409041d 0x1edc41e4c258642 0x27164e283e0984f 0x30a62bc85730f35)))))) (q (q (q (q (q (w 0x30ae2bc85730fc5 0x30b6268851109d5 0x27fa617c14513d9 0xa4c5754c318e16) (w 0x74457e8b39167a 0x7cc0f782f095fb 0x2cf660783ba9673 0x2ce2607c8290b9d)) (q (w 0x304a459c8b30716 0xc0a609c42f086a 0x265a619c7c30f5a 0x167c2804c3589a2) (w 0xeac16c4c37885e 0x2be63b78af885b3 0x28420fac61103e9 0xbca308c3ab05b2))) (q (q (w 0xa4c32948d591aa 0x2dfe5bf8a9d1423 0x136a61cc04d0899 0xb3461744db8d7e) (w 0x30ee313898c985f 0x30961908ba31849 0xbca5bbc3cf16ed 0x18c261ec10315da)) (q (w 0x2e8c61286e304ce 0xc8434a870b0d96 0x2f465e883e48dc7 0xb2a5f8cbf10b5d) (w 0x17fc39942cb8096 0xea410a8300984b 0x310610b8304987f 0x1e543c8874112ea)))) (q (q (q (w 0x11f423c85e89887 0x2c25f8cbf1188b 0xf9a015c0b30056 0x87c1884c478542) (w 0x312e2cb85009893 0x1aea626c3670db9 0xc3a28fc6a70a3e 0x3d41794c4f8226)) (q (w 0x314e25685bc98a3 0x1e7443d4c558b26 0x18dc35f8b2c98af 0x31663298700965b) (w 0x2db24fac71d13e9 0x59a62dc87b12e2 0x1c4c5424c5d8102 0x10ee247843a98bf))) (q (q (w 0x2a1e30b86bf150d 0x594073806f0825 0x31865b5812b02c2 0x318e03d80f902cd) (w 0x3196094812f0825 0x104a26ec4dd0d1d 0x1aa44fa4c67809e 0x1abc1e24c698a62)) (q (w 0x175c43043c58782 0x31b6424865c98d7 0x21243304c6f9006 0x146409989f698e3) (w 0x31ce018841293ef 0x58a542c7151509 0x13ea63ac315009e 0x18542e74c778cd6))))) (q (q (q (q (w 0xfcc3328be698f3 0x1996585864b175e 0x2c2a1e2c7110789 0x1cc0b34be78e22) (w 0x1a4438f86ba98f7 0x31fe4b5896098fb 0x320609c8a7f0a0d 0x318663081d71115)) (q (w 0x319e5b78c6702c9 0x101a641c4a90cc5 0x1a8c4804c8580de 0x32260978164990f) (w 0x104a645c0670396 0x176c1074c8d8252 0x1340b34c8f807a 0x1f4410d4c9182c2))) (q (q (w 0x98c10747d18e6a 0x3cc2094c9385ea 0xa0c0554c9581ce 0xa4c5c84c978136) (w 0x4ec0a084129723 0x326e26885069933 0x104a64ec0ed0825 0x265264fc10501e2)) (q (w 0x2eae16686a91756 0x1b2c3858ba30dc9 0x15c1174ba38d2a 0x26fe1c989be9943) (w 0x17a2651c63d0de5 0x329e27f8ca593ce 0x19724f3c9e70bd9 0x18dc5a1887790ee)))) (q (q (q (w 0x32ae26884e69953 0xfd4382828916a1 0x32b656b81c7078e 0x323a657c6a31251) (w 0x273447f4cb184c6 0x32d620d84e69967 0x14345214cb78a42 0x25ac43c899c9487)) (q (w 0x32e663f876a933b 0x1bd265dc283045d 0x29942724cbd968a 0x2b9e1ca8ae694cb) (w 0x174265fc25f0155 0x3fc64e4cc18b82 0x330e25f85bc993b 0x47427e4cc58a2a))) (q (q (w 0x28761968a1c998f 0x13aa664c2c105cd 0x1a4c665c4e70076 0x333e03c8a98999b) (w 0x542668c0d302a1 0x18044744cd3837e 0x335e06a897c99ab 0x33662bb83ab0e91)) (q (w 0x2b561ef8ad50de9 0x1c1252fca5f05cd 0x10742744cdb8c96 0x74c2db4cdd8202) (w 0x338626085b699bf 0x338e39084c30b75 0x3396199820505dd 0x263e2688513131d))))))) (q (q (q (q (q (q (w 0x339e2c584ad0b6d 0x1b9a674c0df05cd 0x7340b04ceb8726 0x33be0e6816699db) (w 0x13ba678c08502c5 0x165438245dd8bba 0x19242d1870499e7 0x33d634c86e88c93)) (q (w 0x20c267bc85b100d 0x7341fa4cf995ca 0x1414247850699f7 0x1a9c2888504891f) (w 0x303e60787fe99fb 0xb9a548c1cb1521 0x147a67fc84f0f42 0x1e743ff451f867a))) (q (q (w 0x72c03f815c9a03 0x32be3858cae80ff 0xf8266accd51259 0x34161b38d039866) (w 0x341e28080590a09 0x342626886a714d1 0x341a685c46f0c65 0x343635384d10a22)) (q (w 0x142a687c36712cd 0x15c283450b8286 0x173c4b2865c9a23 0x344e0e485b892cb) (w 0x13a268ac5930b69 0x1c0a68bc9870bae 0x1a8c37fc6ff1422 0x15dc5034d1998aa)))) (q (q (q (w 0x347634c89fa9a37 0x2b6268fc4d10a1e 0x1a1c52c4d21837a 0xbcc11d82f694b3) (w 0x19fc3438d069a47 0x163c28a8bd69a4b 0x34a6097815c9a4f 0x16ea695c4b50b6d)) (q (w 0x106c2744d2d8b2a 0x34c626a84ea9a5f 0x2a02699c5930b6d 0x6b45b24a818b0a) (w 0x297e52f84e49a6b 0x1c124dfc699137d 0x1b8269bc48b091a 0x73c2df4d398d0e))) (q (q (w 0x2b4e1b58ad29a77 0xc0a69ec1c90b6d 0x35061608d3f8756 0x274437c4d43823a) (w 0x351e58081529a8b 0xf82611c70d1845 0x106c6554d498372 0x135c2cc85049a97)) (q (w 0x353e26b85049a9b 0x4d46a8c06f02c9 0x31d609a8c749aa7 0x1aea566c6af1599) (w 0x173a6aac6910e16 0x1a642734c039806 0x3f435082f49aaf 0x356e0e781609ab3))))) (q (q (q (q (w 0x592592c6b51649 0x357e2978d5d810a 0x5726b0c13102b9 0xf4c18c4d6383b6) (w 0x5cc1a94d658d5e 0x35a618e82f29acf 0x25da6b5c36707c1 0x26141824d6d81b6)) (q (w 0x2a8e1e68aa29adf 0x142607480f90a11 0xc4250dc2a71435 0x14dc22a4d718d66) (w 0x1ac44f84d7388d6 0xebc1d88a2e93e3 0x2e862578ba09aeb 0x35de1c987230dcd))) (q (q (w 0x306e12683871835 0x35e606780e10735 0x1d0e26a80f10e85 0x2d4a540c4d71501) (w 0x35ee34386810e1e 0x35f625684b50025 0x1eb408e89850605 0xd2c1264d7f92d6)) (q (w 0x1b94370826b1b03 0xe4016823e9b07 0x214e42982e69b0b 0x312a6a5c69d1a95) (w 0x2932625c6ad09ae 0x2040ae4a4d825e 0xa5424c86529b0f 0x12663448b86852b)))) (q (q (q (w 0xe7e124824b073d 0x1f9a5c3c47907fd 0x21f437b4d898f36 0x18044644d8b8f3e) (w 0x306660c81509193 0x21b26c6c25f047d 0x28c26c7c6a1020a 0x143c61a4147828e)) (q (w 0x232646488dc9463 0x30a46ec6b316ed 0xf3c18740c38cf6 0x265a61ac21f16ef) (w 0x108c02e4d918a52 0x27e64fc84fa9b27 0x2c2a6cac68d05e9 0x17aa323c6470d56))) (q (q (w 0x1ec437a4bad975a 0x1afc2bb86f29b2f 0x1efe26a87be9b33 0x366e239826d0c65) (w 0x3582595c52f1655 0x2140ae4d61810a 0x31a61958c689b3b 0x2d0267dc33919f5)) (q (w 0x2140af4d9f8552 0x368e362879c9b43 0x16fa6d2c4650ad5 0x198a6d3c4bf0a42) (w 0x2f9a6d4c46b08ca 0x31f25f3c6af0782 0x14342754dab867a 0xfc26d6c4d10d32)))))) (q (q (q (q (q (w 0x2d145a14daf8646 0x77c2608bcc9b63 0x7b620081ec9b67 0x30b2200c6911861) (w 0xc845d54c2d8d26 0x30c62688cfc9757 0x1422323c70d0c8d 0x1a8c6aa450981fa)) (q (w 0x352e2878d4a99fb 0x2b9a444c31d1111 0x1a7465b4ae78d3e 0x32de28a8ce68d3b) (w 0x35ca0a3c6b5028d 0x14844284ce78c0a 0x1b4e36586d290a3 0x32023dfc0150f7d))) (q (q (w 0x1c3c44f4c818d6a 0x23ae33b88ea913f 0x271a446c0fd1119 0x143c25b4d558d32) (w 0x30f63508c3c896f 0x2e8a5bfc6ad16fd 0x1a6c4984ba38642 0x2cf638b8b3c9263)) (q (w 0x1992602c2511809 0x2408846658e22 0x1c2c4e3410b8216 0x271e3568c228223) (w 0x308e47e8083112d 0x35ce47e8071125d 0x36d62a1854f08a9 0x34646480d1178d)))) (q (q (q (w 0x1b9c5fd86870bb9 0x177608183990dca 0xbcc01e823b041d 0x1a1c344826709de) (w 0xe645248bfb0dce 0x622107c6990206 0xba211dc6e71b36 0x23243e84bc783f6)) (q (w 0x36de3878a9c8fa3 0x1c1e38381c90311 0x1b9a347c1f50d1d 0xc845194db988de) (w 0x2ab46588d589467 0x3f435d86810d06 0x35ba556c52b066e 0x174a658c7ad12d6))) (q (q (w 0x16ea6b7c2e919f2 0x1abc5f74dbb897e 0x32e665c815097df 0x9cc55acab50bd5) (w 0x14842da427584ea 0x11410c4dbd897e 0x31461998c509b7f 0x18ca6e0c11709f5)) (q (w 0x10945504dc388da 0x23244b084f9022e 0x1e4c40985809543 0x371630c85ce9027) (w 0x371e08f82c90609 0x31ea6e4c3331b39 0x3a40b04c7b81f2 0x7940b34dcb825a))))) (q (q (q (q (w 0x193c3844dcd8a4a 0x2aae5558b6c9b9f 0x13aa11ec23d19dd 0x1a8417a8cef8d1a) (w 0x8f4294832f01fa 0x8f619780fd0a52 0x1aac2f8860f1691 0x2d263858a9c8c1f)) (q (w 0x37461df8323061d 0x374e138827b0cc1 0x16ea651c66b1945 0x2d4a6eac4ad0b22) (w 0x27445a14dd7878e 0x35a61668d689bb3 0xf7a623c1bb188d 0x30ce1d582c11866))) (q (q (w 0x60c14882691b01 0x36060d28a1f0302 0xc0c18080490249 0x11a430d8a2e824b) (w 0x11a646485d30ba2 0x376e3588433169d 0x3776362857b0de5 0xffa6efc1d30345)) (q (w 0x15f45174de18fba 0x1baa6f1c8c90af6 0x12cc00646eb8586 0x1c3c5f74de5897a) (w 0x37a623285ae9bcf 0x1cd2509c8c91425 0x232400247359192 0x1ce64648738800b)))) (q (q (q (w 0x1cea1cdc8c90735 0x23243a0473b9192 0x1e5646487948e83 0x1e423cbc8c90f2d) (w 0x23243ae47919192 0x1d7e464875e8ebb 0x49a123c8c9048d 0x232451741279192)) (q (w 0xdee464837a945f 0x2fe25ffc8c917fd 0x23240724bf99192 0x2fa64648be881cb) (w 0x25d25edc8c917b5 0x232462149759192 0x35d64648d749887 0x35e2429c8c910a5))) (q (q (w 0x144c49f48c99192 0x14ac4544d799162 0x24ba6bccd790a22 0x7a26f5c0e701e6) (w 0x20323c4c7410f12 0x36966d28ded8f32 0x2b2a6f7c7410f29 0x84411f4df181b6)) (q (w 0x220c3e683e09be7 0xc5410f824c9beb 0x37de33f86890d9e 0x2eb62e086371759) (w 0x1d4603287350ea1 0x37e63c887870431 0x1be25a4c6a31691 0x145c4fa4dfb8afa))))))))) (q (q (q (q (q (q (q (q (w 0x1e7429d8d889bfb 0x37fe08e8cb89b13 0xe6c22a4e0181aa 0xec46cb8ab69c07) (w 0x14126cbc2150c8a 0x381626c86b5027e 0x61e0c3818f0311 0x6220c7c6891511)) (q (w 0x2b82544c26d04d6 0xc7c5ca4ae183e2 0x2c9609c8b249c0f 0x15963c788090ac9) (w 0xb94173802503cd 0xb8e17185d483cf 0xe72091c7390245 0x2b7a404c2490496))) (q (q (w 0x15c43f14e09863a 0x87c55f4e0b8aea 0x33a2432c30f10ca 0x14a42744abf86ca) (w 0x1132674c41d01f6 0xb620e84e9005a 0xc0a706c31d1b1d 0xffa707c2c1023a)) (q (w 0x7a2708c7e30fb6 0x2ec0b3427b84f6 0x1afc4bc4e1382ca 0x2a1e31b8a869c2b) (w 0x28ba3f5c7eb0955 0x32841894e178c3e 0x3ec6e64ca18622 0x12c39d4dcd80f6)))) (q (q (q (w 0x386e07d81669c33 0x23e647c8601129d 0x32c24a7c6ab0e01 0xe6c6f04cb1823a) (w 0x3876267879c9bc3 0x13ea70fc0f302b9 0x2f42024e21823e 0x474308403b8076)) (q (w 0x13fa308c577037e 0x1012711c57719b2 0x75c0af80f301ce 0x389e09889a69c4b) (w 0xc42714c0850a5e 0x9642e84e2b859a 0x6ec255425984ae 0x67e0cf81829c5b))) (q (q (w 0x38be1ab83630f2d 0x38c60c280330305 0xc424e7c9cf07bd 0x4845ab4e338cfa) (w 0x6fc1f24b578852 0x68437e8a1e9c6b 0x4bc056815d02fa 0x1dfc3c84a1f812e)) (q (w 0x2fce2a48bf29c6f 0x38e633b868305e1 0x28ba02dc05b1a21 0x2a2c7074d118c76) (w 0x261442e86f89517 0x15dc08e83ab19b2 0x26142f38a9e9c77 0x38ec2bb8cd91c46))))) (q (q (q (q (w 0x284a711c11d0756 0x316c37a4e3d8a8a 0x258262dc6370d7e 0xf644bc4c0f981e) (w 0x210c43f8b6d0cbe 0x20d443c883912e2 0x38fe35f86370c2e 0x390630d8619145d)) (q (w 0x281c3a4898510b9 0x2d0a3a4c3ab023a 0x1f34378485d9536 0x2a6e0648c428de3) (w 0x310e2c7850d0b6d 0x135416a813b14d5 0x390e2be845494d7 0x2cc2722c3a71819))) (q (q (w 0x328c27c4b318a2a 0x15144e04ca388f2 0x46c1cd4e478b5e 0xd7c36e4e49822e) (w 0x127c5174e4b8d86 0x393e18e82f89c9b 0x1972728c6bf1685 0x35aa729c66104aa)) (q (w 0x14842db4d6b837e 0x395e26085ba9cab 0x1e1272cc1fd0ba9 0x5145bd4e5b8ebe) (w 0x396e72d81e89cbb 0x1e5272ec6b51cb9 0x25e272fc3ad074e 0xc42744e6196c6)))) (q (q (q (w 0x33ae3928cea9cc7 0x2c624fbc67b13ed 0x19c5264b198202 0x17be10885ee949b) (w 0x17aa6e4c0f51b91 0x18dc5a18e658cd2 0x387e03c8e1e9ccf 0x2d5a734c1210e75)) (q (w 0x9fc2f54b57842e 0x3ec0b1427f84ee 0x49400287689cd7 0x49628e8cf0800b) (w 0x35723b4c5ff0e61 0x2144d64d5d8a3a 0x39be070873a9cdb 0x39c6242847b0cc1))) (q (q (w 0x24a26f3c5951bcd 0x10a427e4e738e1e 0x8ba73ace490736 0x39de0d48053051a) (w 0x1b9273cce5f1bf5 0x300273dc7210732 0x6ec0324c01881a 0x1e6440685689cfb)) (q (w 0x2f561df8bd4901b 0x2fac18d80390211 0x39fe7248db48637 0x1bca1d9c7bd0765) (w 0x1b0c36e47bd8d7a 0x3a0e1d586f49d03 0x54c23f80211551 0x5b40d04aa989fa)))))) (q (q (q (q (q (w 0x258429b8aa89d0b 0x2aa626384e508ce 0x1eea743c2a50cc5 0x7aa3ddc379048e) (w 0x156c22a41eb8e82 0xbaa744c57b0afa 0x39f2745c36303f2 0x178c4274e7d808e)) (q (w 0x114c29d8ddd07fe 0xc7c4b143ff9322 0xd6c74045e381ea 0xe3439283fa9d1b) (w 0x3a461a4884e9d1f 0x2e767338b9d149d 0x9325cbc8f9172d 0xc541db83bd03e2))) (q (q (w 0x213a749c8f90626 0x1972304c60b0c12 0x3a3a23cc4790902 0x115274ac32f03ca) (w 0x1be437b84810d8a 0x3a5e1df83f48903 0x17274cc63f0df1 0xd1437b4e9b812e)) (q (w 0x1abc18c4e9d8d8e 0x156c2a487e29d3f 0x14ec1a487e49d43 0x1f9619782ee8693) (w 0x39c429b8da91019 0x1abc1e08bce9b53 0x3a9616e884e9d47 0x7c60f981f10621)))) (q (q (q (w 0x1e02753c273156d 0x213a10dc21b0faa 0x47c5ba46ef8dde 0x1bbe16486ef0f03) (w 0x9321ddc8f90775 0x23e4425424d91f2 0x26ae47c89aa9097 0x2b5a3a2c8f90e89)) (q (w 0x23e41c34ad791f2 0x2bb647c8aec870f 0x2d42575c8f915d5 0x23e45b04b5191f2) (w 0x294e47c8a5296c3 0x2ea21e5c8f90795 0x23e45d74b7591f2 0x2a9647c8aa49753))) (q (q (w 0x325d7c8f9176d 0x23e41f4400d91f2 0x249e47c892687d3 0x4a4b9c8f912e5) (w 0x23e400b401391f2 0x271e47c89c6802f 0x19925dbc8f91879 0x23e457e466591f2)) (q (w 0x1b8e47c86e295fb 0x2cf25d1c8f91745 0x23e41e24b3d91f2 0x304e47c8c12878b) (w 0x360a61ec8f91959 0x23e450d4cad91f2 0x35f647c8d7c9437 0x379260dc8f91835))))) (q (q (q (q (w 0x23e46c04d8391f2 0x2b8647c8ae09b03 0x37da432c8f910c9 0xb1c42748f991f2) (w 0x37de1638e909bcb 0x48e66a80b70245 0x3792748c1291015 0x7544554de58d86)) (q (w 0x5041874ea9839a 0x3ab623f88129d57 0xdda757c3a90f29 0x35d440943778eba) (w 0x2a2654486329d63 0x62460886e908e6 0x12fc25a86329d67 0x1b2c21585b50dc2))) (q (q (w 0x3aca215c69b0e1e 0x3ace1cc86cb0d36 0x287275ac485135d 0x2dd250ec38b03c2) (w 0xade39582bb056e 0xfe41fd83890775 0x2bac1dd83f49d6f 0x3ade75b82a7055e)) (q (w 0x1c143b1864b16a1 0x192e1e387170576 0xfd41fd82af0775 0x1d8e1e988648e2f) (w 0xf4c4f686890e05 0xfc2432c6af0262 0x3aee4d58eb99436 0x104a51ccb3d1471)))) (q (q (q (w 0xfe259ec00d002e 0x3afe1dd8ebd9436 0x1c4438b83910702 0x2ce43888a389d83) (w 0x249a388c69b071a 0x1a6c1c68e8f054e 0xfd41db8a1a9473 0x286c4694ec387f6)) (q (w 0x234e76183811752 0x2a9466dc3d519b5 0x3b1e1ea824c9d8b 0xc4250bc677142d) (w 0xf5c61242338466 0x3b2602384fc984b 0x3682765c66d05c9 0x9441ef4da18a5e))) (q (q (w 0x1e52766c2e503ce 0x22d2767c35706c6 0x8943294ed186da 0x311c25586629da7) (w 0x7bc17a4ed58546 0x17042e941f383e6 0x3b6604786329daf 0x3b6e0c486e9011a)) (q (w 0x373e35583d51b9d 0x3b760e181cf1181 0x304276fc1c31169 0x3ada762c70d1d8a) (w 0x2caa75bc71903c2 0x32cc4734ee181ea 0x3b8e29789a69967 0x28f2772c6170ba9))))))) (q (q (q (q (q (q (w 0x3b9e1e883cb15da 0x58a774c11313d9 0x204a775c0850a5e 0x14dc2a88eed8ab6) (w 0xdfc1c78ebe9ddf 0x2aa1bfc7190e2e 0x6240cb83870552 0x2aa1c7c08b0302)) (q (w 0x89414a47178136 0x291e09a8a469d7f 0xaae15582b30499 0xb1417383571b11) (w 0x139420785c10e76 0x5b412642b38fea 0xe1c0c48183011a 0x6a475f87089de3))) (q (q (w 0x7347604ebf93d2 0xdfe0e4837e9d83 0x2392779c52f19c1 0x239a77ac8ff1bce) (w 0x3bde47f88e51d46 0xbbc50b82011d25 0xf3c1e4824c9df3 0x3b860ed8ee09df7)) (q (w 0x3b6a75cc16d1d71 0xbcc1778689040a 0x24a102c69b0732 0x39ec76d86e908e6) (w 0x62417786890402 0x3d418b8c5119ca 0x314634d83330732 0x2bea672c2bf1ac9)))) (q (q (q (w 0x70c6e44edb8cfa 0x22d42f188e29b93 0x80470445e391ca 0x1bf404d8a149dfb) (w 0x70c0c18d81070e 0x8942d18c589dff 0x27b44f488650d12 0x2b62432c6af07a6)) (q (w 0xaa41c34c598382 0x12e404780b50312 0x36060b58d809e03 0x227407680ff1029) (w 0x3c16207873a9e07 0x370a783cab909f1 0x214297844d0bf6 0xd8c0fc82e49b87))) (q (q (w 0x27bc4898a449e13 0x286c1fb49138226 0x183a4f7cb5102da 0x9345708dcf0d0a) (w 0x1a160098b3c8c1f 0xedc1264ae196ca 0x8de11b83f0876f 0x288259ec40f1c05)) (q (w 0x81410080930d12 0x1a6c177818905e6 0x3ae40c14093862e 0x69c02881a4840b) (w 0x28860b68eba80a3 0x14651089ab00a1 0x28e275dca210305 0x88c7554a398e4a))))) (q (q (q (q (w 0x3c361a9824c9e17 0x2a94787cefb14e1 0x234a789c3971e23 0x287278ac72503aa) (w 0x1b46944a1d8e56 0x36060948d809a53 0x33ec1fd82af1355 0xe0450d8b7499f7)) (q (w 0x2dd63928cfb0722 0x28e21dbc3bd076d 0x354a1dec69b1672 0x1e2c0f44f178a5e) (w 0x3bec33b8c4883d3 0xc5c10382f515da 0x208278cc2cd0406 0xe6a78dc13b0282))) (q (q (w 0x360278ec0cb01b2 0x2147714d81802a 0x20a42e08c009dc7 0x3bae0988eea9e3f) (w 0x9325bac1cf16e9 0x3ae2790cefb15b6 0xc9c7144eb996a2 0x2f965f283de9e47)) (q (w 0x3782792c63f0cbd 0x76c6d04f2788f2 0x2adc13d86f89b43 0xa42e587d084f7) (w 0x1f4627282e908ce 0x3b0c5b082a716a1 0x356e0988d5a9d87 0x7bc4668a0511bd)))) (q (q (q (w 0x2336098874483df 0x98c5768efb1891 0xb34354869505e6 0x50409d892e9893) (w 0x285c77d82f89e53 0x26a457682ef0402 0x312678c8c491e52 0x3cae46380d51161)) (q (w 0x24bc12680bf06a5 0xbbc18b86790402 0x87c1118aed1ad2 0x1abc7738e4f0622) (w 0x5826b4c2cd12b2 0x32b2773c1db0a62 0x2bbc3304f2d87a2 0x31260e48c489e5f))) (q (q (w 0x2e5417c8aed033d 0x98c7878aec833f 0x3ca40cf8677142e 0x7bc0e48f191892) (w 0x15444a1419f859a 0x258c4ab819f03df 0x250a624c0c5033f 0x231c7958eeb0aa6)) (q (w 0x22aa624c0c51892 0x3122775c8c101aa 0x231a624c9d70c02 0x119c4064f0f8abe) (w 0x3bec5768efc9e33 0xc3c33b8efd879e 0x24bc1118f29062a 0xb340cf80ed01fe)))))) (q (q (q (q (q (w 0x157c4ab419f91be 0x3c42444c8891e63 0x26844ab82f304c6 0x237c1668f290abe) (w 0x38e2788c8c71112 0xc5477d82011b1a 0x24bc0368a470446 0xb3409880f901d2)) (q (w 0x36fc0a74d8d91be 0x1f1c43c876f0bd6 0x36fc5aa4f338f86 0x186c32f8b59109a) (w 0x170479983e31cbe 0x1f8c3cd87870c6e 0x36fe2bd857d16ab 0x329c2a5842516a9))) (q (q (w 0x251c2e0855d1b7e 0xaac4a986370bf6 0x23746c289490532 0x2a941c2826f043e) (w 0x44c79488d506aa 0x237c49682cd05f6 0x26846c688b10362 0x3c32155c55f12ae)) (q (w 0x2f477d8b9714e2 0x235470481090402 0xb3426f82ab1e26 0x255c4d08d8d11be) (w 0x67c78888c70abe 0x3ca418a419f9892 0x3b407f892f0446 0x1abc46f82cd1ad2)))) (q (q (q (w 0x3ca2155c19f12b2 0x2a9479843859112 0xb341c289ec9113 0x237c4444385918e) (w 0x23542af89a09113 0xf4c188821f1112 0xb3426f80bb0212 0xe144f688c70d5e)) (q (w 0x67c4ac82ab06a2 0x3bf4188419f859a 0x1aa41668aed043e 0x3bec11942ab8d2a) (w 0x8ce10082cd0d52 0x4220cfc601033d 0x42605d8007026a 0xe161c583171e51))) (q (q (w 0xeda444c2cd1df1 0xc541878e390402 0x2224076892f0446 0x24841c58317070a) (w 0x18c21c2c2cd11be 0x2342119c2ab0466 0xe1434a82331166 0x3cc2119c19f02ea)) (q (w 0xc6c79842ab97d6 0x2ec084892f01f2 0x248446382ab09be 0x2bac1db8a708213) (w 0x19dc5ea431b8712 0xd4c05e892e870b 0x29c4187824d0446 0x80474983b70cfe))))) (q (q (q (q (w 0xc6c1c288d51c12 0x248446382ab0212 0x8cc30082cd11be 0x69a084c9d7033e) (w 0x93c517419f852a 0xaae2fd89468467 0xc6e194831d120d 0x26645b641098212)) (q (w 0xe16026814886a7 0x156c3ce82c71bc5 0x21ec5cc82710546 0x38fc70a8637150e) (w 0x17dc4a989490b82 0xeac35f84c70bfe 0x335477088b10e92 0x22ce7878889921e))) (q (q (w 0x2346094812f125d 0x23761c58a3d1d75 0x1441578057047d 0x2584772856f03ee) (w 0x1fdc026896b105a 0x2ec27281490fe6 0xc5c46888dd018a 0x13cc46f84c70716)) (q (w 0x16c422649078226 0x26ac02883f50b66 0x35cc02b805913a6 0xc5c05d840b0292) (w 0xe2c77088dd120e 0x237c15b895309e6 0x22cc49089c31e1e 0x16608485511286)))) (q (q (q (w 0x3c741648f0509c9 0x131c2e084290f3a 0x22240f742b78fea 0x1132444cf0f0212) (w 0x16c415c805508e2 0xfc40d081850b66 0x26ac510805107ea 0x2d145cc4051838e)) (q (w 0xe8c4a486371c2a 0x274c1f885f70422 0x254c6b98051055e 0x24bc2a88943143a) (w 0x71c18b88dd01da 0x248402c88df0716 0x215a028cf0f1112 0x1e5202cc4b3097a))) (q (q (w 0x39d43a087f11daa 0x379460080290592 0x10a466085cf109e 0x11fc30789490b82) (w 0x212466389610846 0x21c43e6896b1056 0x2db443a886910de 0xb2630b88df098e)) (q (w 0x204a238c47f1dd9 0x200c2ad88391d6a 0x11c62638471198e 0x6ec44b82a91be5) (w 0x138c0a9897700be 0xc142e785d103ee 0x1ffc3db87751052 0x25242388961100e)))))))) (q (q (q (q (q (q (q (w 0x1af433486c11b9e 0x254c30b82c90cda 0xe0c1ca826f0bfe 0x22c42d3835515da) (w 0x237c75b89211dc2 0x2a8a1cac9590b2a 0x210a259c24d0c26 0x11fc2428e71133a)) (q (w 0x6ec6ff45b19026 0x17dc44b89490b62 0x15c11f82990562 0x5246b9855b0a92) (w 0x80417780c50176 0x243c458811319aa 0x11fc2c045b189e6 0x209c4b58cc70a6e))) (q (q (w 0x173c01481fc8b03 0x31fa2d9c5c11982 0x25242d988270b02 0x1d7440b877d0bee) (w 0xb241ad836b0f2e 0x16c4259824b04de 0xc5c45885a7098e 0x33544878113072a)) (q (w 0x16542ff89530c2e 0x237c75b89211dc2 0xb2602889590212 0x25240dd84711bfd) (w 0x8fc15885f7112e 0x2ec0a48d7300ae 0x335410082ef018a 0x15e279890f1162)))) (q (q (q (w 0x2ec1448d73047d 0x7dc71c82ef0e12 0x20a418285d10422 0x258440387ff0f6e) (w 0xf542fb894908e2 0x19a436080570966 0x185c164866d0d7a 0xe5418b85ff12a6)) (q (w 0x44c77088b10b2a 0x169c084890f19aa 0x1444ac8eb71242 0x2c044bb405791be) (w 0x331a164c4c709ca 0x11fc23d848518de 0xac45f044719026 0x14dc238447b8982))) (q (q (w 0x6ec1648dff081a 0x314076847b112e 0x169c263820105de 0x237c75b89211162) (w 0x3b842ff89530c2e 0x27c497458192b2 0xf540d281a902d6 0xe5418b85810966)) (q (w 0x256446f81c90b2a 0x15c77088b1023a 0x144084890f19aa 0x15e15c889680a3) (w 0xbca1cac9e7198d 0xb44076816b0186 0x14602881ee8187 0x26dc0e78c6311a1))))) (q (q (q (q (w 0x3c3a2c0c5a71162 0xa6c1f1405180a2 0x16c62ff895287c7 0x2baa2d9c1cb1b0d) (w 0xae41f880b30136 0x237c24e84a9112e 0x1b342c98a5a8c1f 0x39ec6718721102f)) (q (w 0x22264ab83991342 0xaa40568ed91835 0x24bc23d8be1012e 0x1304444809301da) (w 0x22c40dd88971846 0x237c1cc8c51062e 0x6b44ab89a10b8e 0x16062c08ee288f7))) (q (q (w 0x11ec46381b11162 0x205c6dd447b9286 0xe644d08e7b0e42 0x203240bc1c912ae) (w 0x15ec2be8889881a 0x24c0628dff0592 0x283c4588959102e 0x5d41cc81c918a2)) (q (w 0x205e4a189571342 0x16064a1814b0b01 0xeac3c08e19060d 0x1dac40987e30f5a) (w 0xb240a8847f081e 0x3cac4588cd71c02 0x231c2ae854b0b02 0x22c223dc47b102e)))) (q (q (q (w 0x11ec089811d1dc6 0x11ee4a1890f19aa 0xe646e4831711a1 0x93415880b28b03) (w 0x22ce2cd8856902f 0x1604483c553118d 0x15dc66c89608b03 0x154c52488c69333)) (q (w 0x283e365870d13a7 0x197439d85e71b8d 0x1043d688491c22 0x1dc42ba85a91c16) (w 0x37fc497840f0ed6 0x3b4164815112fa 0x150c2a7811d018a 0x252250ec553118e))) (q (q (w 0x373c4148a3d9982 0x11cc3318187108a 0x12cc31984a9054a 0x7140fb8201112e) (w 0x185450e8eb305de 0x231c1cc83170dd2 0x6fc2e388df0aa6 0x256450789530d96)) (q (w 0x1604458811d1332 0x26844878cd508f6 0x270c51c418792ae 0x11ee49088df1286) (w 0x2ae44e988811579 0xfcc2bb83a312c2 0x1c4415d872312b2 0x7640494711871a)))))) (q (q (q (q (q (w 0x36d2049c38d01ea 0x18f431f830903d2 0x7a637c8aff149e 0x16bc15c81bd112d) (w 0x7a41d1860f07e2 0x3b449780411ae6 0xc5c46f81c711ba 0x24c4588553118e)) (q (w 0x2ae43db88191102 0x15dc4b0880712d6 0x154c4e688c712b2 0x24e3888953071a) (w 0x24820f4c0b3112d 0x24e4ab847b0126 0x24c08e85811161 0x1444ab818708f6))) (q (q (w 0x146084890f19aa 0x1fd43b98ab91551 0xaaa049c7af0f6a 0x1a45e9405180a2) (w 0xc2631b8b62830f 0x3cac0d883ab1831 0xe341cc8921118e 0xfc223dc8b106aa)) (q (w 0x2bb4259458183ba 0x1c465ab839a8c1f 0x202a46ec95d08aa 0x38524e6c07900da) (w 0x283e43489d39322 0x287607a8aed05dd 0x14251cc73b1c15 0x11b469d40518c02)))) (q (q (q (w 0x213252dc8610dc2 0x73c0b34aa38f9a 0x2c065fe8302957b 0x216a118c2311b09) (w 0x378242dc7fb0ce2 0x25ac1838cc70096 0x47441888270f6e 0x2d563d78302968b)) (q (w 0x5440a98e7d198d 0x2d8e08e87731572 0xb225e9c1690171 0x197a5eac0d50362) (w 0x85c4024beb84a2 0x315c60648058852 0x1bd25fec6c7058e 0x306e4c883030cda))) (q (q (w 0x2de2624cd7d0b6d 0x31461cd8b630f6a 0x15242718471181d 0x185c08e84c70ab6) (w 0x61e1588186981f 0x39d4214821713cd 0x315e21287fc93cf 0x2992637c575093e)) (q (w 0x17aa63fc40d08d6 0x385a671c63b042a 0x2a8c1f24d3b8c3a 0x35a60dd82a50cc6) (w 0x275a4f3c5c113cd 0x7c6a3405180a2 0x1b6c72c4d4789ca 0x35a444b4d7386d6))))) (q (q (q (q (w 0x7242dd849d0982 0x1b5478786170e5e 0x35a64a988b11242 0xbdc3448a890dd1) (w 0x2d140fb8bf69513 0x31406580d91512 0x31fa544c461098e 0x72454484e510b6)) (q (w 0x131c5ea88c7101a 0x26844a18947023a 0x12c562485b92ae 0x6c466b8b6318a2) (w 0x138c22a880d0eae 0x474263840d081e 0x11ac2328b888eaf 0x216c40686371e3e))) (q (q (w 0x255c23d875717aa 0x15bc3768cd51ad2 0xeac452857b0afa 0x243c08e832d1242) (w 0x254c4ed88b10212 0xcd44a389430bfe 0x5bc42b447b80a2 0x1fcc2388d7e8eaf)) (q (w 0x19c467b485b89ca 0x131c2388c0f12c2 0x15242ad8617023a 0x216e263885a9513) (w 0xc1c5bc80450ea1 0x1dac0dd87b702a6 0x25846bf8dff100e 0x216c2078471023a)))) (q (q (q (w 0x156c30b84c71512 0x38dc6b9485b8a92 0x3642718ae906d6 0x197c23e87ea9513) (w 0x37fc0dd83dd0cc6 0x20a44b888491512 0x11c44b087ff1006 0x152442d83a50752)) (q (w 0x185c08e84c70ab6 0x17dc4a444719162 0x248466a847088fb 0xcd448789db065a) (w 0x3802238c10900a2 0x152c2ae8cd71d5a 0x1c3c52488c70362 0x254c23889570d96))) (q (q (w 0x250c23d89590bfe 0x22c4196892119aa 0x251c084890f13b6 0x1544238c051066a) (w 0x12cc12781fc88f7 0x25245a28dcf0baa 0x3642718bf913ce 0x185446f84c70196)) (q (w 0x1b2c1cc89a10dd2 0x12c18344b392ae 0x1dac20787ad18a2 0x12cc66982c912fa) (w 0x382c6da87550efe 0x6fc263856f0aea 0x153c08e899912b2 0x1edc58044b38a86))))))) (q (q (q (q (q (q (w 0x37fc403882709c6 0x6fc25989611afe 0xe644d086e90c2a 0x26644ac89570d96) (w 0xadc66344b3823a 0x2114421894912d6 0x1f9c15186630bee 0x382c6da879b145e)) (q (w 0x153c26385750b52 0x185460889530a86 0x1b2c1cc89a10dd2 0x4744cc895912ae) (w 0x7142548896856f 0x31440c8eb30b5e 0xadc4b08dff12d6 0x254c25983a50752))) (q (q (w 0x25640df8cd51822 0x11ec4ab83991332 0xcb44908471120e 0x22c4084890f023a) (w 0x14419a894713b6 0x42614e83e480a3 0x1464eb85fb00a1 0x2ae441c88810df5)) (q (w 0x15f432184f91006 0x78476142b7884a 0x161c2c8885688e3 0x12ce2d188b288f7) (w 0x1e7427282e10ba5 0x2982321c7f51052 0x39d467346fb83f6 0x301c4b082c50afa)))) (q (q (q (w 0x29943ff87f303f6 0x131c32184e514ce 0x190e06d85c10d7e 0x25c417585cd1899) (w 0xd9c40387ff15ca 0x15f40238e108eab 0x1ffc0a9896109fa 0x2f92023c4c70eda)) (q (w 0x7ec429877f875a 0x1fec57282eb1d16 0x139448b87c510f6 0x333c46881648fd7) (w 0x169c4da808503b6 0x258423c8eee90b7 0x22ce4b5884909fa 0x131c5b6886910e2))) (q (q (w 0x14449683670c2e 0x1e8445987a693af 0x22c406d88b385ce 0x24b44eb885b0cda) (w 0x185c2af88c706ce 0x3ba24ebc4c700a2 0x474173890f057e 0x2b9442d88b101b6)) (q (w 0x3afa4f3c36710ea 0x1abc1e985950392 0x216c458811d121e 0x44c4f38c4d0d7a) (w 0x1442af88c713ae 0x275e37689530c2e 0x12c06780e11e4d 0xc1417384fd0b82))))) (q (q (q (q (w 0x2b944b5884f1092 0x21d443488710f6e 0xb0430b84c716da 0x258423c8eb0909f) (w 0x21141818f0909fa 0x20a43db8ae512d6 0x173c2ad8831104e 0x19a41608617098e)) (q (w 0x173e1b3884f0d82 0x13f44b084791025 0x1e9c4f3c96b1092 0x103427182e70f42) (w 0x131c42786c10b9e 0x173e160861706ce 0x2b9417380c51b41 0x231c1b38b6d10ea))) (q (q (w 0x1b0602882c10abe 0x212444b849d1d0d 0xb9c3d38ef30b6e 0x16544da8da1018a) (w 0x76c16085cf0226 0xd9c49685a714ae 0x185c2af88c70dda 0x279c43845cf80a2)) (q (w 0x22ca4f3c4c710d2 0x131c4f38c4d0cda 0x15242ad80db06ce 0x190432f48b380a2) (w 0x214c724829d08aa 0x2b9442481fb03f2 0x46c43a88710f56 0xa8c14e87908c83)))) (q (q (q (w 0x103c424865f0e76 0x1c2453287a70c6a 0x19b435e866905ce 0x16543208c4d1d02) (w 0x22cc08b811b07a6 0x36c357855b0a92 0x131c2e788b10686 0x24b42d383d705b6)) (q (w 0x1bb430b805106ce 0x254c39789d70b9f 0xf5c4ab89470bfe 0x275e14e8f249167) (w 0x378c517842709f1 0xb9c16189d710a6 0x245c3218046884f 0x390a321c5490ab6))) (q (q (w 0x131c02389611cea 0x2a260978e9093cf 0x1fca459c6011165 0x299e2728a671d4a) (w 0x2b162be8425194d 0x1c22580c6571899 0x22ca5a2c1a9052a 0x12d442b48b38bf6)) (q (w 0x26164c282e696c7 0x2e263e68ae51d99 0xb9c0f68b571191 0x156c41c8ab90f36) (w 0x15ec52a8e890f3a 0x1ebc3d987b50afa 0x1afc1d58303114a 0x7b61608367098e)))))) (q (q (q (q (q (w 0x2d5e27e8ead12c1 0x25ac3b987f91551 0x259c3fcc7a10f52 0x245c3b681529553) (w 0x2b5248bc029003e 0x295443a88830f8a 0x48408f82e71712 0x1afc1b382c10756)) (q (w 0x36c08e8aa895ab 0x2e261d68df89553 0x31406f8da1118d 0x5bc624892e97ab) (w 0x2f9605e81cf01e6 0x1b72459c8b31849 0x25c43ce82e50b92 0x180445945c994aa))) (q (q (w 0x2fde65e8b989167 0x333a603c1c31c3d 0x22e2607c8c11dba 0x30462af87c101ce) (w 0x66610281990305 0x23444db8ccf1e1d 0x357c4a181e50296 0x266c4a1892103ca)) (q (w 0x333c2af88b8840b 0x73c09781290f82 0x303a3e0c7290a62 0x4a441089b70abe) (w 0x266c0a587c1025e 0x5823e0c8b3040a 0x73c03c806d1822 0x26f63948531137a)))) (q (q (q (w 0x26f448e89b71cd9 0x52c4cd82050f82 0x1c08642059166 0x28ba086c0bb0292) (w 0x17dc51e47c18c7a 0x21bc11f882b03ee 0xfb45a886dd043e 0x157c463819906aa)) (q (w 0x237c2fd89470c2e 0x20ae794807d12a6 0xabc1f68a210309 0xfc410f8b5087db) (w 0x124c226491d9b0a 0xcc1f6891c8927 0xefc794882b0216 0x1cac46f82db09be))) (q (q (w 0xfb638c89590d7e 0x36c4b3884f0ff1 0x20ac1aa81989057 0x243c086855f118e) (w 0x256435f89c307da 0x22c4395871912a6 0x137c49688df1242 0x22cc02882db09e6)) (q (w 0x28ba1f6c113040a 0x2b14427c55b0a92 0x52248ec6370b82 0x2fc0b785b71afa) (w 0x22e40e481830336 0x526415855f06aa 0x24720c1c60107d9 0x11f40cdc6bf1b2e))))) (q (q (q (q (w 0x144487892d0226 0x20ac1af83710556 0x254c4ac890f0d7e 0x248439587190646) (w 0x1444518113125a 0x242435f814887db 0x245448f8925021a 0x1c4c39383290d72)) (q (w 0x60c45183ed0e52 0x14416d84f309be 0x282408982051166 0xae42c98b28821b) (w 0x3ae41f881a50342 0xefc6e88a7116a2 0x13920a4c32303c2 0x1fd43ce8a230b96))) (q (q (w 0x156c2a4804714aa 0xb0406d84c70336 0x474415837106be 0xa46a340478d7e) (w 0xec43ae877d03fe 0x24c3fc8e0f1446 0x20ac1af8371008e 0x524023c90f023a)) (q (w 0x256435f855f118e 0x1cac38c80db12a6 0x24b446f89211162 0x22cc3008051098e) (w 0x24e102810d1412 0x22cc04989a312ad 0x43613b8bda8127 0x255a0a4ce0f060a)))) (q (q (q (w 0x24e30080930aa2 0x2ae441c88811739 0x3cc46841839006 0x250a0cdc55f118e) (w 0x1eba102c3271c52 0x131c0f683030b92 0xeac16086bf06ce 0x254c3608ad483db)) (q (w 0x7b40898bd50bfe 0x24b435f8205121e 0x7b64a1805112ae 0x17fc4a985cf0555) (w 0x231c0f6895910b6 0x250c4ab89210abe 0xf3456d41ed9162 0x1d8c1248864840b))) (q (q (w 0x15440f64329864e 0x7e421341ed92ae 0x1eac3aa8ae51092 0x2db4321887510e2) (w 0x36c1b384c70c2e 0x245c2a4855b0d7e 0x185c5b686410f56 0x156c35f80db06ce)) (q (w 0xf3c18c43ed8a92 0x254c1f682aa884f 0x14449689590bfe 0x17261e9890e87db) (w 0x2cd4340811d16a6 0x6ec15286d115e2 0x12b425a889710ae 0x16540e485bb0982)))))))))) (q (q (q (q (q (q (w 0x17fc4a9855f118e 0xd9c049894307da 0x24840f680db12ae 0x7b64ab855100a2) (w 0x7946af819b1655 0xf5c45189571286 0x7b44ab85511162 0x11c19184708337)) (q (w 0x256435f855f118e 0x36c46f892d098e 0x7542dc404780a2 0x2bc43408dd687db) (w 0x16ec25a88570da2 0x11c62ca81d51baa 0x3c3a2e7c9ef034d 0x255c049804708e2))) (q (q (w 0x17fc4a9819b03da 0x24e2c38856808f 0x18044ab804703dd 0x66e2968cc2808f) (w 0x16e20f6ca55157d 0x165468c4471936e 0x4361b8810c8c83 0x190e21484251c05)) (q (w 0x1eba360c78504f5 0xc0c46381ed83da 0x2cac08988d101e6 0xb041d581cf1dc6) (w 0x1c944908e29121e 0x1da23aac04700a2 0x1da63aa86ed07ae 0x37445388ba9046d)))) (q (q (q (w 0x237c09881cd077e 0x8de02387691242 0x237c46880f30331 0x154c463839303b2) (w 0x7e42344199808e 0x1e6c3638ce30f2a 0x150c414879d1072 0x2b143ff88030a9e)) (q (w 0xb042bb84c712c2 0x2372234c6370b82 0x200441b8bc70d8a 0x21f45728f1f0f3a) (w 0x131c527888310f6 0x47c2e082c10aee 0x12a433047ab88d2 0x225c415c8430ff3))) (q (q (w 0x2e6414c82b910f2 0x1eac1d182ff07e2 0x17dc4a4863708d2 0x24b402380510726) (w 0x7346ce8907018a 0x8dc48789430332 0x1da4490872312a6 0x66615580470eaa)) (q (w 0xd5c40288c905cd 0x11543cc87e1074a 0x131c52a8f1f0f3a 0x14416080470daa) (w 0x2f3444b42378b82 0x197a3aac299054a 0x13f41d285e71c82 0x21141818c3f060a))))) (q (q (q (q (w 0x15c411b87af0ffe 0x14416084c70aea 0x14f406780b88ed3 0x91c3c887e10e76) (w 0xc1478483a5042e 0x2b943ce8303187e 0x258440387ff0f6e 0x2dac22587550ed2)) (q (w 0x1b5446881c30036 0x231c1608113125a 0x11c098890f0aa6 0x25242e084c700a2) (w 0x16ac1f2444b8bee 0xa941c788968a7b 0x1f0c29e438f91be 0x14f616083030f5a))) (q (q (w 0xe941d4854f145d 0xb0452a8f090a7a 0x1c24720892a8a7b 0xc0c1d183a50752) (w 0x1aac29e87af108a 0x15d42b887691292 0x2564365892d0ade 0x14f602882c1008e)) (q (w 0x241a225c44b0555 0x291c16a892f180e 0x112c4ac83d313da 0x1c3c4a1870d12a6) (w 0x11c36a89c912b2 0x8dc5aa47558332 0x382a11bc0510582 0x131c52a8f1f0566)))) (q (q (q (w 0x15d402386d500a2 0x70415283e48567 0x25c21e805c8ed3 0x8443b48897143e) (w 0x10f60e18165156e 0x2994126840d0465 0xe940d48e41013e 0x1ebc61f843d0746)) (q (w 0x25242e082b30f8a 0x39c49780410bee 0x301c6ce8205018a 0x15bc2ba85710386) (w 0x112c04288df125a 0x231c160870d12a6 0x250c3aa890f0aa6 0x6644e489590e1e))) (q (q (w 0x131c02880470daa 0xea410a8aba8467 0xe6c3cb8425023e 0x2f1c1ab83491b12) (w 0x1e7478f8f0905ce 0x11c36a84c714aa 0xace2e080510582 0x2994206840f0c85)) (q (w 0x150c2e084c71c82 0x257408f843d074a 0x1ffc61f8961158e 0x252415987c50f5e) (w 0x39c49780410bee 0x24b46ce8e1f018a 0x1c344a9844b010a 0x243c2a988c70582)))))) (q (q (q (w 0x256438789430eaa 0x11c36a81991392 0x70c11984c700a2 0x1c3c4a18553118e) (w 0xaac023819912b2 0x21246e941999162 0x2b0c13d878910fe 0x8ce39c87850756)) (q (w 0x13dc29e83d90605 0x7fa21ec0510582 0x112e17382e906c6 0x12d41aa8b210019) (w 0xe3c2db8c33095a 0x2f54463811311a2 0x73c04280c501be 0x2afc44484e48eab))) (q (w 0x2cf23f0ca550fea 0x2f2423e4805881a 0x1ebc41a830309ee 0xb0449684c70fc2) (w 0xaac2bd857d0756 0x11c36a856f0eaa 0x3aac94300a2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,51509329287318229683920247373133037572),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(21,7674638256168252850309),(22,972894631460651141),(29,7342691439533838475398),(35,1135000021944164437),(40,761166616981053492),(43,1116998822339616784),(44,1117016417277452433),(45,9076770979996205637767),(63,6789163011584847675537),(73,9408956494009484296396),(92,130869245464505973024653331),(96,100067639189659),(97,6936804533562567213203),(104,14942159953224739758086),(114,207993875794555023565875363844),(132,11806425149670294937632),(133,954862087519273109),(134,311998672742776795077575876647),(136,1148557009912496316),(145,1992356458997481521156),(146,7932928706945544798356),(147,25994340335139282386731012),(149,824251101054427268),(163,7932928714643804070023),(164,3456787025699210412184038061023333265229160470),(184,1126021967331434643),(193,849282484289657082271209676894),(195,6383334645811997974663),(199,140754468831411),(204,636376140382664554049077682200),(205,9445854494552758141088),(207,72544367756494956485935258),(243,6247229765882061438279230744051718),(244,74961075454363176883257360),(245,163425616602537183589726994436),(246,11474257655553352679453),(247,136354475253845),(248,1107989974287311011),(249,1098979476296196244),(250,15436906723),(254,1315079681447600132),(255,1315106069726666756),(258,9408839379524223475862),(259,828761848849604741),(261,8449437547608159715461),(262,810742502202318980),(263,9445872501803636400285),(268,1324087980348203014),(269,1319609671501783044),(270,1324114369164140550),(279,1035923583082487942),(280,4665409825786960047547857780129925),(281,28318010474430930146720917414030171569074005393412),(283,126472324182442057207432827447823089703240273318305814),(285,633901773527669405504108732564),(286,959372835650085017),(291,1806001728584532012),(294,102266259734690),(300,1603336999258267693),(301,128452353101016640017170444),(302,1026918033095172228),(305,9002839869819446468756),(314,108210298300736012535848998),(316,1396146124410445839),(317,63476925073653995207123740383540322310),(318,118761551667348),(319,1612345298024652847),(320,130870278536229392593764366),(330,131957436235919),(341,16644382820),(345,38092271007425860431774410803049463441614795079686),(347,4685936913318104653886),(356,26297272829385728552280084),(357,1468220762757849127),(361,9224227824150620070042),(364,15237582613718174720022),(369,107598382897322867665838101),(375,846777897163456660),(380,9076653869361651949718),(388,13208440781556264263750),(391,855785096552431766),(395,6936804533563372576901),(397,101717107875892),(404,633902377990376540390238134422),(415,1121489226686472340),(420,1837537925522219069),(423,9298023808193998979227),(424,140200014946457),(425,13614260143428863828028),(443,262462633392378466706752110620),(445,307041168527758110209454997532),(447,77077322904561673680732317),(450,7896026202252887867529),(451,1139514621251829917),(455,2821381855805296383611770857610012815327240241),(458,255045269985471697525504524313),(461,1842008532686258180),(463,1135012671898681519),(473,14462814842529937571886),(474,14757962747159199006766),(475,869299743725289634),(477,1148524020670759074),(478,626465669077045732339084501152),(482,77078355922229802355146912),(485,1148522920622260386),(497,96716463925156081618386961),(500,633883637721715641268445642897),(502,1153045214564909249),(511,8377442341600506425073592768544774),(512,1148557009912430780),(513,887298196832829572),(514,896305396087570564),(515,950348591616016516),(516,1121499673590669445),(520,1459212463857246212),(521,92368775725188),(531,9076622340865188479126),(533,77078356079878331919171765),(534,140202229817479),(541,1035950524204638342),(542,1900480061744120058173705815507934838656563341073377108023),(549,762659319474267695125717221380),(554,15053020595190753755202),(556,923326993851793540),(559,119860593524899),(564,1416251145350903116105522590553621598931689494),(568,9445746397711977676824),(572,1657386792527716423),(573,1148554259522642124),(574,16644382822),(576,8276168942867201469388755357417534),(583,9076770979996205965462),(585,7969930302377627345032),(588,633901169285962898889598427296),(600,9445818456959444779215),(601,140204377366732),(603,9408956502805040504967),(621,314474553079777614144353992736),(622,5071211541165059919798140304507026),(628,118761551593620),(630,73752444949314401467441285),(632,1130537661385842836),(641,999917878962077846),(644,815235655193903188),(645,9076798001593970114695),(655,9445854496201354256537),(670,185591070417873809355501841551450969326826266504331286),(671,9371954918370892693659),(690,262472305868963647901279993884),(704,58337681405931764137042065),(705,311992929939422362203222278210),(722,628941247698974383220416757902),(728,16644382832),(729,828746454143238289),(737,1121500773102272665),(738,123709488226454),(740,140204377104438),(743,42539799037951604164572558274747146382),(748,5192923331761572799399570076770482),(750,77380587606841781669765277),(753,9334809190150695190556),(759,1612380483202375750),(772,227056332455986),(774,1135039063399366828),(775,9408654724793481052317),(776,38386973832963681350451225),(777,1148555905367113890),(785,13429788193594314162220),(786,13429788191944442740780),(792,1121499673590669476),(793,1080994217999302828),(800,5192928283521914457924095165792416),(801,2150190460839210870385628521054212),(803,1148557009375518910),(804,1153061708514320574),(805,77077913330981369382453405),(808,1144046262788341934),(809,1080995317645164718),(812,106389641590200916993515552),(813,96718235024267886302036000),(818,5172640920948995363406938360971426),(826,1927607717301207090),(834,119860593524904),(839,75566940623003356736667826),(846,125909182619858),(864,65139920441490684225656192207755321350),(868,14352134411077055889466),(873,77078282130749907755303060),(881,631425893781140035533712720034),(883,140754468831420),(885,11363577188362718978073),(887,8377402727519507583353374466564115),(888,794795892785387954768441638944),(893,250089580634885929502739955717),(895,633902378359595187678180262094),(898,1153061708313116862),(899,68917073599636132253114516),(904,8296391996328619533850687310020612),(907,6494042131851214160008),(922,1751936540138848260),(923,2150158270771006118218735340797956),(924,1769950938648330244),(925,1787965337157812228),(926,11364045576467592421401),(927,126033542186047456325828627),(928,1823994134176776196),(929,959366236768223379),(930,609140250592629665003625169044),(931,1878034033519509524),(932,38388006882169101775986713),(933,25692699239112873404039188),(934,1445717610041311280),(935,115465033918152339079282710),(936,2435051291319650533380),(938,22655684089166740639576014734703415084665312649271),(939,1117005970977038491),(941,3547409),(942,1751958533056086060),(943,1769972931565568044),(945,77075810226505036154028182),(946,3350805),(947,19647332212727234408218646),(948,11806425167262682431505),(951,3449113),(953,3514649),(954,3547417),(955,3219739),(957,3350811),(959,115464222261428487545389103),(960,1396163717401862163),(961,3350821),(963,3252519),(964,30830043577577798159613956),(965,3350823),(966,128452426897000134244352014),(967,14352044320389790793794),(968,1783483730447679532),(969,14499618272979467206722),(970,1819512527466643500),(971,1842030525603495980),(972,14794766178158820032578),(973,14942340130748496445506),(974,1878068121400131634),(975,1896082519909613618),(977,19647258394216945212899336),(978,3121461),(981,11601929382714598327136441061815268142296825503764),(982,3383607),(984,3137847),(987,3547447),(989,307041168638452088749129302044),(990,1720513054888542302),(991,7969952807730374049939),(992,21103786620225480697436294949256937516),(998,3547457),(999,3219805),(1000,462835196298483054924904660332433415225350),(1001,3252549),(1002,3318085),(1005,3252551),(1007,1945622115810689074),(1008,312047773396463396696696267480254773803723568001204244),(1009,14610298737421724516418),(1010,7121289988698641997972),(1011,14905536733288342437946),(1012,3318097),(1013,11602029736067659083385934140875356967766721724422),(1015,3318109),(1018,3416405),(1020,13577312605487772336145),(1022,29319919505397767626555414),(1024,3449175),(1026,2150185509078979950894333829464070),(1028,864795044384989340),(1029,1134987379439861884),(1030,307041169819174324852864073756),(1031,1035908187637710950),(1033,311992929976338370547801489474),(1034,684627416702812184),(1035,4219201763848670492047683966058632),(1039,3514721),(1040,1008886589873487968),(1042,657604719426961424),(1044,3416421),(1045,15200626083974212878353),(1046,3481957),(1049,309521886228302928163606331430),(1051,3449191),(1052,3481959),(1056,9445872477612233072813),(1060,3481969),(1061,633902378470230584783518539926),(1063,309517049491862665987245850668),(1064,9335065928322052685958),(1065,51177427936563469212387987540404125700),(1066,604183654732200676539210301577),(1067,136354073264332),(1068,1116993323170717828),(1070,314473646385412919117069566022),(1071,9445872513900345139373),(1072,77380587633871627583520972),(1073,77380587588826833606058132),(1075,959359089875525766),(1077,1715933587817988144),(1078,73751264213560905203613829),(1083,1724940787072729168),(1084,3383655),(1094,65289853387405978967785604),(1103,631425893449098665299034153170),(1105,12415664152),(1106,38386863152510234679238678),(1117,1391671665264181284),(1124,15089819494550180372486),(1126,609140250592629665003625193620),(1127,968375085894385718),(1128,136349710737540),(1129,633901771793477301443631530144),(1130,9002857885867424759941),(1133,1747442840008957956),(1134,32704912707004740883904877098631510030087232831492),(1136,1080994217999302821),(1141,140754468921532),(1148,626473526762809309505936179350),(1153,101715093667892),(1154,101715093749812),(1155,136349911621717),(1160,9297978754048064987190),(1161,42372874782151121582560242882410913815),(1171,77380587606819239265419426),(1172,9445881522749001416894),(1175,136349240836228),(1176,77380587534761645697310888),(1191,9445881521099197178046),(1197,1135029716073300092),(1198,12618036870511105556559),(1199,1720444885033271358),(1200,1540282755446382614),(1201,9334881264245931221140),(1202,34156213174253781957345348),(1203,11363577188362450542617),(1204,9408812373322977894598),(1205,3383639),(1206,18740379584583234373206036),(1207,25691961310803128658108438),(1208,3416445),(1209,869296994543485073),(1210,14647012062339038109700),(1211,10330568524683647590420),(1212,14093884496544566927422),(1213,1153061708313116883),(1214,26297272838392927807021076),(1215,1265563178176757782),(1216,1396183508611162134),(1217,13023973324872827199510),(1218,846844077627690166491336065044),(1219,9445872506201884500116),(1220,1396149973036736534),(1221,140204713124076),(1222,1153061709319864533),(1223,140202162692249),(1224,3383679),(1225,3137917),(1226,1121500773102297238),(1227,972894631594729605),(1228,38386973832974677137874966),(1229,12416393280),(1230,15237506057473788264470),(1231,15237506057474258165830),(1232,16443154556),(1234,1153060609405649132),(1235,8302007711854148894856),(1236,8191183131675536392342),(1237,106115691282594),(1238,7969862735735947444360),(1239,1612349146651205702),(1240,14563876948),(1241,14563311640),(1242,14563876960),(1243,14563409944),(1244,16711352344),(1245,1245208),(1247,1148557007496159389),(1248,123314603042287727034376258),(1249,136350247157824),(1250,37783433354935644885319712),(1251,77078356138423477337497762),(1252,141295700901952),(1253,12950091770787864870978),(1254,9297920205609078169724),(1255,1391648023146627120),(1256,1724931989905735712),(1257,15237582630763826569278),(1258,140202833805505),(1259,13577375657532561301551),(1260,1474612),(1261,12416393268),(1262,14228463700),(1263,1736788),(1264,7674552683927042113669),(1265,1855536379099480096),(1266,1445708813008764960),(1267,311319397752123237189764623737832414283680897604665348),(1268,1148519072331514006),(1269,1490998),(1270,1148519072331612310),(1272,127008023158934),(1273,1720444885033402462),(1274,9335174032859279851704),(1275,1108020213608800409),(1276,115465033918161135642271766),(1277,1098997070630109389),(1278,1720444885033402430),(1279,9445881522748867313852),(1280,29319919473864323226796064),(1281,999917878961684615),(1282,1121496924677243028),(1283,14093884498192558989367),(1285,1835104),(1286,3137857),(1287,14056991010046415265854),(1288,1080995317645164735),(1289,314470321470415540720478142508),(1290,7010469897823791005838),(1291,1112492474403037332),(1292,119307481849884),(1293,869296994543542434),(1294,55617266207344130883035289),(1297,11363577185613537116185),(1298,756688860037677108),(1299,38387564232372776082063408),(1300,1116976830227316788),(1301,1153060608666992819),(1302,16980549716),(1303,262470492037476332793191841836),(1304,118211795656837),(1305,9445854496201421283509),(1306,9002857885867424587923),(1307,9002970478057333629075),(1308,2150175607069896720337864199553028),(1309,968383332164452484),(1311,1153060609606557877),(1312,9076901584935490994326),(1313,1099002018566676628),(1314,9408695262688423854230),(1315,7010591510957722378375),(1316,1153060609606459549),(1317,13577312605488041033805),(1318,7969700589106596290695),(1319,14093884491596093440062),(1320,1139529467276443796),(1321,105015844151461),(1322,3416373),(1323,101716168220726),(1324,140754468626620),(1325,5192923331761572848961158962151577),(1326,1265544484197122068),(1327,25692699239116721896177684),(1328,25692699239113973116993556),(1329,14563876950),(1331,2474704065155258334920596617863188),(1332,1108004270019068039),(1333,117110270566547),(1334,7748456756011550802067),(1335,77380587377133459179020441),(1336,7010591510958125162646),(1337,38387453479834795660148768),(1338,1098995420221563028),(1339,1117010918041362486),(1340,9076770979995400429718),(1341,68010047053911997807755400),(1342,1013428677844189334),(1343,950360688727212182),(1344,1139534415481462938),(1345,9261373529272213880982),(1346,9408961008054002262200),(1347,38388006967746293205024816),(1348,1134991228871409788),(1349,215421214167891416914290016281),(1350,3121509),(1351,1445688469291941908),(1352,972861642219094161),(1353,38388007008281438160666684),(1354,3121463),(1355,38385793119740276106379296),(1356,65288783381671362859958405),(1357,28317776302989068642130713966038496449290116964356),(1358,9445881522749001547998),(1359,38387896201690914952200230),(1360,31240779577655527425639675988981227375052806209540),(1361,3023169),(1362,1139514621721690274),(1363,1387141674270367780),(1364,2150183032292206961374668081504281),(1365,940942028867029695485570416676),(1366,77380440032880393752739993),(1367,12618144956902162448454),(1368,1126021967331868829),(1369,11806488200064608370720),(1370,108210298332287599078989862),(1372,3514711),(1374,8302007711854148878472),(1375,11363577191111095369757),(1376,9334881264245931221125),(1377,11437553318590417379366),(1379,1540282755446382662),(1380,19647332235247982129479712),(1381,19647332235247982129446932),(1382,1148555359906676919),(1383,37783433354935644281241632),(1384,26297162157928486757777430),(1385,14020088513050473668653),(1387,9445602261634255175837),(1388,12987016787982039646225),(1390,1441249191900200992),(1391,9002857885867559002276),(1392,77379554472072916327792800),(1393,846779545021554828),(1394,3547445),(1395,8449437548707872874653),(1396,114861087508179586625601596),(1397,869298644079460514),(1398,851279847053607069),(1399,3023201),(1400,140202431103133),(1401,2531609),(1402,139102919516317),(1403,11363577184513824161817),(1404,1265547233580154912),(1405,9224227824150620029085),(1406,9445602261634590720145),(1407,1720444882952634419),(1408,940872213290266487855325290545),(1409,8191210140627708854419),(1410,2810165),(1411,1445673074249875476),(1412,19647332181193240051105812),(1413,9445881522749001547966),(1414,12618144956902162473030),(1415,1396220891536605206),(1416,1157564209166614592),(1417,10330415389651463372805),(1418,846764701413179539),(1419,18135842874288826065534996),(1420,1031443076219117701),(1421,1144031964371361887),(1422,75566940623001156706558099),(1423,3023129),(1425,972878684850667665),(1426,8191327264458348617881),(1427,14020088513050473570349),(1428,113260906021007),(1429,8301863588420205617300),(1430,38388006967749042118574128),(1431,136903761657952),(1432,123709488234656),(1433,118761551200325),(1434,19647258394216945212899348),(1435,1441240395807178812),(1436,1098981675520925859),(1437,1603340847750209572),(1439,968371786755506323),(1440,7674638264415596716168),(1441,14093884496544566927454),(1442,5172633493308612027649046307143830),(1443,9445854497301537136824),(1444,1148557009912447198),(1445,5192891141994123632034088530215056),(1446,74357239914028594649227462),(1447,9076811514592278274246),(1448,869298643609600157),(1451,465527215438950560121555613528082893783062),(1452,34156213174254881468710950),(1453,38388006967746293205008422),(1454,604180027954741832651149353093),(1455,1607847196761096240),(1456,633883637574137181230851162269),(1457,1117016417277452494),(1458,1153045214162165920),(1459,9445746394417134698656),(1460,9445746396066469306528),(1462,14020088513050473963580),(1463,7969822190145161576581),(1464,77378373754333815083688096),(1465,118209647976595),(1466,76472859994754359093379225),(1467,828762948495523990),(1468,1396149973036507155),(1469,9076811516241478590614),(1470,846777897163235461),(1471,633902378470248625024578281678),(1472,1067447680156934276),(1473,8302021240249378193558),(1474,9445602261633180622909),(1475,1468229559052197894),(1476,2576128482599459764189059174686726),(1477,8191210148874247389329),(1478,936845490254913671),(1479,9298023808193663434908),(1480,9076874545743393079471),(1481,77380661434325732129390767),(1482,9076626847213997645974),(1483,626473526762809314453939830934),(1484,1612349146651205670),(1485,8523251547150365401238),(1486,7748766889280406320438368174661726),(1487,77378373727311667563593878),(1488,1071978770998018193),(1489,9408979025199076122786),(1490,972895731106373767),(1491,6494006103054195196039),(1492,1139516821281816738),(1493,1121500773102297223),(1494,38387564200851427920691238),(1495,77380661402821424854696098),(1496,126035018155287723565793317),(1497,9298194926832661831741),(1498,1153060609203863739),(1499,64382089111547529435299997),(1500,140204712845505),(1501,118211795656861),(1502,9002984002601855918237),(1503,9335025395928627847325),(1504,1148536666665402575),(1505,9408979024651468054709),(1506,136354408882380),(1507,11363649242107861958661),(1508,13208440776058035019846),(1509,111225344823614089892069413),(1510,7674638256169058181253),(1511,9408979023552426025150),(1512,886461785994385625646570528800),(1513,71950185134220793582696167568776003603),(1514,614086267798590569366935740437),(1515,122060287959175),(1516,14020097521898996146236),(1518,972895730905170070),(1519,9408965508355497582782),(1520,9150521906049991196817),(1521,136353871487108),(1522,614086269754229171809661690005),(1523,1148557009173881015),(1524,3099395315889445421062),(1525,13577312605488510509093),(1526,1108007568553975958),(1527,1153061709319749815),(1528,108211847827261846859669536),(1529,11954053159750426206212),(1530,1603340847884836932),(1531,38387896273771052065603622),(1532,20605184092936967036127233118293770244),(1533,9445872479811256221844),(1534,38387453497858540018556983),(1535,342311506240749574),(1536,1603336999258464333),(1537,881490688558824627346430771268),(1538,14021128846212858257453),(1540,9076766462650871070886),(1541,972895727079120967),(1542,1720444884026376251),(1545,8043748802220791185540),(1546,1148557009375109293),(1547,9076798001594171441302),(1548,19647332235236435579551764),(1549,124833028428553792187195414),(1550,9150557956290641444996),(1551,1860056473280430142),(1552,136354073264205),(1553,16644120592),(1555,2941239),(1556,122408425186410819356295234),(1557,119688342092277903713206338),(1558,136903627808916),(1559,1148536114828992693),(1560,1121518367436087446),(1562,828762948495548566),(1563,1108004270019068111),(1564,7969930297429825085575),(1565,9445881522748665798861),(1566,77380661294719091550208157),(1567,11437445232199360462895),(1568,11437445226701466550279),(1569,1013428127954239648),(1570,1612345298024800335),(1571,11806208974138261053457),(1573,1148538315999994054),(1574,14020088513050138124341),(1575,855785096552431639),(1577,9445746397715736682656),(1578,1153045214162182304),(1579,255044968012293734397450125334),(1580,12987016787982039916561),(1581,38388006967746293205024828),(1582,7969822190145161560209),(1583,9408961008054606430392),(1584,65288783485260201872007184),(1585,7969822201690503454853),(1586,92369245626500),(1587,534845713757844749573837471890),(1588,1139547610023387289),(1589,633901773896676373164807782597),(1590,1914091971422290000),(1591,34155954870289456265691158),(1592,1914091971422060592),(1593,887301495367737478),(1594,609131788111892360949530787975),(1595,1540298698834763798),(1596,1603411766250586180),(1597,65288783476248604302254213),(1598,9335174032858675683512),(1600,65289927250955564112724121),(1601,13577312604388260708369),(1602,7785255666367503343748),(1603,136905774923902),(1604,7969822190145161461895),(1605,972878684850626695),(1606,756688860172304516),(1607,108313439436965),(1608,7969822190145161560199),(1609,604183654732200676539210301572),(1610,756691059329900678),(1611,6457112614906776092808),(1612,100616589467780),(1613,9076770979996407218326),(1614,815243902068105350),(1615,959366237707739270),(1616,609136019573626447386241253544),(1617,945889557857589533980372901967),(1618,1544795152240623686),(1620,38387896287284599861264464),(1621,1098997070764351684),(1622,77380587633871624294744226),(1623,1148557009912316094),(1624,15237433991081509568537),(1625,1148517422057095232),(1626,1099004217657041106),(1627,123709488226464),(1628,28412966877236173258014740),(1629,1035925232349929606),(1631,57128128270896396512624776),(1632,1603340847884836900),(1634,9445818456959444770976),(1635,12617964804669589348377),(1636,1387141674270367764),(1637,1098997070630109317),(1638,1121515068766961797),(1640,10330415389651731947542),(1641,10330613566177009647636),(1642,67),(1644,103670074941846170930438166),(1645,1153061708514443439),(1646,118761551274117),(1647,1013431976446263441),(1648,1013431976445870225),(1649,13208377720165357772847),(1650,1148518521434718259),(1652,14295441541),(1653,1139540463197888669),(1654,7969862735735947444372),(1655,1098997070629855380),(1656,7969822195092963901588),(1657,1153061708313141438),(1658,1139548160517644476),(1659,1544768760739938326),(1660,2924853),(1661,633883637721715633571864248473),(1662,1148557009912266936),(1663,36875853429412795251048468),(1664,1544801748974714930),(1665,19647332235249081641074710),(1666,309504657153557798708773650454),(1667,9076798002144061571207),(1668,1121515068901204103),(1669,1080994217999245484),(1670,1121518367436087431),(1671,93091900179186579986096153),(1672,18777597050402363529304283675741339692),(1673,1153045214564909213),(1674,1153045214162190543),(1675,9445872502353593802900),(1677,115457101809195093984813111),(1678,1139529467276443853),(1679,139102651064525),(1680,12987016787982039588881),(1681,9002857884217955917972),(1682,1130525566757953671),(1683,15101255815),(1684,6789163015433339699335),(1685,1013431976446238880),(1686,1153061707440586912),(1687,125908578640020),(1688,1098997070629601427),(1689,1013428677374501024),(1690,1153045214162165793),(1691,1153061706366836926),(1692,1153060609204256979),(1693,2535581007852476998544656895000622),(1694,1013431976446263453),(1695,11437553318590417354774),(1696,11437553318590417379350),(1697,93696436884977388666396697),(1698,38387453493361538668937248),(1700,11806353092076257116189),(1701,15369691349),(1702,1108005919353659542),(1703,9076798003793396162710),(1704,7969822190145161576583),(1705,7969822202790015082631),(1706,1153061709319676092),(1707,1139529467276443844),(1708,7859141737249454194841),(1709,8302007711856162185364),(1710,7932928706946014584982),(1712,6789226070776395014292),(1713,68008866462291280396451976),(1714,1148518522240155798),(1715,9224227824150620029075),(1717,96718677692073663508422681),(1718,84628017489329076144701465),(1719,30528992813381748808515604),(1720,8523251547150365376678),(1722,2576128490155799620174094440783916),(1723,1139543212715155613),(1724,119311306506264),(1725,1148557008301613246),(1726,123709689569415),(1727,15237433991081979469849),(1728,8191075030989351846035),(1729,1013429776952729733),(1731,6789122479188201341073),(1733,38387896219722907459764274),(1735,7859141737249454235781),(1736,959382181498790021),(1737,6124994650490130194503),(1738,9002961468658854166676),(1740,14093884498193632993367),(1741,131957302001805),(1742,6789163015433339715732),(1743,7674633757517434462344),(1745,15385156568508619440178),(1746,2515281261345065992355733280669724),(1747,1153054010859233440),(1748,7464233777429623036575459525918748),(1749,9335174032858675683481),(1750,1139534415213011092),(1751,58337681405931214381326496),(1752,13245334269153927553118),(1753,1013406683718885509),(1754,15053020599039514230850),(1755,9408979023553500029150),(1756,1153060606586691772),(1757,1153054010859307168),(1758,1153054010859307221),(1760,12617996332616565071891),(1761,594282856013721352389382185113),(1762,13134590742771008118852),(1765,65289927187903518518485139),(1766,8301994206005149507717),(1769,1657386790648406055),(1771,9445881521099733999809),(1772,314473646385412920766806753312),(1773,1040455223679320279),(1774,1720444884026613847),(1775,8302034716959037333646),(1777,2576128491667288936085707345477676),(1779,140204712927415),(1780,1585320401457225760),(1781,1116979029519540358),(1782,12876304794493026664514),(1783,262463237744553761983627837444),(1784,210469454010749894714980565017),(1786,1724914395572043808),(1787,15237452002731642806327),(1788,32038674285319895036256262),(1789,14093884489945752133694),(1790,9335174032859279843512),(1791,28412966877248818111520788),(1793,262470492037476332790507159556),(1794,999917878961954963),(1795,9076622342514455814294),(1797,119687567288493311217205314),(1798,7859137233649826865285),(1799,11437373172956055117849),(1801,7969822190145161552008),(1802,14093884498193834369086),(1805,65289853400915678338285701),(1806,15385134050510213890067),(1807,55616823422432118175875205),(1808,12617996332616565317651),(1809,314473646016451012195346997273),(1810,4381493223491685054086858595696774),(1811,8302007711856162185352),(1812,1013411083510423705),(1813,9076653869361651949734),(1814,831924723608170158330090889241),(1815,15089914069593136472110),(1816,846764701413228677),(1817,9076901570639759335590),(1818,11806353092076257017881),(1820,1112492474403037348),(1821,38387453493357689371549721),(1822,2576175538225075449386119186563116),(1823,108505778346419773397311553),(1826,1720444884026400827),(1827,8276094665860639745236720700375072),(1828,15089828501747556081668),(1829,1711436585125765173),(1830,18777495616067495222851165422361100332),(1831,9076653868811761819798),(1832,14093884498193834369118),(1833,1657386792661942317),(1834,1013431976244936864),(1835,1153045214564450449),(1837,32040297616812779986280454),(1838,1013431976379195575),(1839,14905541226988472623148),(1840,945894393560868001294238400574),(1841,972894627433619589),(1842,1612356293946564646),(1843,115465624213973144219402278),(1844,119989097627488584571437060),(1845,65289853400911829846261893),(1847,119989023840511190087385094),(1848,1657386791655301168),(1849,9408979023552627589310),(1850,8296352310013454361379438493581316),(1851,69521425837986203972141206),(1852,8195039304452742415694799407947820),(1855,2150175604651971303139510736576516),(1857,14093884496544365289527),(1858,7010605009111415439502),(1861,11363649248705133256724),(1862,1711436585125814331),(1863,76472859994754359898800288),(1866,9335065917328211706009),(1867,9445602263833815474336),(1868,14093884491595489198127),(1869,7305658333200229924999),(1870,1720444882952626235),(1871,9408695262138332397718),(1872,14610384314611207356482),(1873,1148557008100139191),(1875,11437229052819774234662),(1876,106113677393944),(1877,855785096552431751),(1879,122105418783589787358388268),(1884,3914975526336708766734282332020891),(1886,633883637795511625312764182688),(1888,77078355922229801415622809),(1890,9408979020803646857378),(1891,1148522920823586978),(1892,12617964804666367746055),(1893,1387176309222187044),(1895,14905446628856040955950),(1896,756690507694350397),(1897,72544367648387123878633639),(1899,1603338098971279396),(1901,9224475523229704216733),(1903,92369782513692),(1906,13134644792563807584292),(1907,75263934134592488791523476),(1909,8264843990133075779605),(1912,76470978287234057325674641),(1913,1013431972687716497),(1914,1148541611312906294),(1915,9408839369076446330934),(1917,105015642783906),(1919,42706622005485980760060997551237791889),(1920,5131957236223072967631589717713032),(1921,6678405983748827086872),(1923,1932095923027591238),(1924,11363649248705133297709),(1925,855785096552456327),(1927,136349911851093),(1930,76472859994754360032960674),(1931,8301863596116787011719),(1932,307041169819174324852394311708),(1933,1008906931979452512),(1934,15089819494548301324294),(1935,1878057676241018957),(1936,549700692219197857197966205078),(1937,123707340431513),(1940,136351724003460),(1942,633902378470293668715352744098),(1943,1589832798251384880),(1944,138555108794397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720664,get4 s2720664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264439c8a4f0d81 0x1fec3f981fb0f6e 0x1b061d584e514c2 0x293c22a8da310f5) (w 0x11f442dc5c1056e 0x1b04206840f0736 0x144160892d098e 0xeac452811f0242)) (q (w 0x22940898bd50556 0x25644a983ab0eaa 0x250c4db870f0e42 0x66452b88a3008e) (w 0x11f2360c8b100a2 0x21964968755846e 0x28bc0b7809d1841 0xe8c1d281a50352))) (q (q (w 0x70c4328889925a 0x15d42b78553118e 0x225c14e82a30ae2 0x22c452b853d054a) (w 0x1c344a981991146 0x11c360857712b2 0x21941c788d090cb 0x154c46381c3010a)) (q (w 0x254c4588a570a7a 0x228c02389590e1a 0xe3e36085770332 0xe3c0ac88890ea9) (w 0xa94151829d112e 0x231c0e1892d0a7a 0x228c4588a570aa6 0x15c42ba856f0332)))) (q (q (q (w 0x15dc4ac870d12a6 0x1bea1c7c0470d82 0x23241cd853d881e 0x48408f8db50df7) (w 0x24b402884c7071e 0x15d4458819914ae 0xf7a1c7c2ab0d82 0x1f34414862305c6)) (q (w 0x220c43d824104e2 0x36d415b827b0f12 0x1b542638ac30a9e 0x232441f83ab008e) (w 0x266409087390f0a 0xb8e02880cf01c2 0x220c586854f0901 0xb8c3da87b71572))) (q (q (w 0x266409088c90756 0x33dc4b042e380a2 0x7044f287688c47 0x3bfc78087568eab) (w 0x1d5e0e1808511be 0x205a3aac4a90ea9 0x12bc04e82051b3e 0x1d5444b87570b46)) (q (w 0x21446f86230226 0x85c23e42058386 0xc1478487910e76 0x258440387b715ca) (w 0x38406782c1125a 0x1d5e1d483a500a2 0x2b1c6608b870cc5 0x1e9c4b5882d1092))))) (q (q (q (q (w 0x7e430d82a30f42 0x1cec3ee87911e12 0xea43ab81211192 0x19543988205074a) (w 0xce449680470b62 0x154c46385a70582 0x228c4588a570d82 0x33c062838f0332)) (q (w 0x9ea3abc05101c2 0x264458686f90bce 0x1d5c155427b92d6 0x2b0c3c2827a8bcf) (w 0x1fcc0fd87b70e72 0x131c2728a610ff6 0x266408f81210756 0x2b1c1088d9284f7))) (q (q (w 0xacc3d787ff0602 0x24bc04b85f71292 0x48444b80e701e6 0x188c3aa82050226) (w 0x231c042892d008e 0x295c02882c10aa6 0x254c2f3838f1146 0xce42ff87310dda)) (q (w 0x1b042d388b10332 0xc147848e5a840b 0x1ffc3db8ae50566 0x1441608961100e) (w 0xd8c0fd8dee8567 0x1d5e1608a5f14c2 0x1f1404381c107cd 0xa8c3d38a5504b6)))) (q (q (q (w 0xd8c74581f90c36 0x1cd439d87590f22 0x47c3ab840d081e 0x131c02885530566) (w 0xf6c4e087fc810f 0x3c24173804b0f2e 0x201c3db8ae5060a 0x21c09089610a86)) (q (w 0x24b410283a50752 0x14452b82c11146 0x1bb44a985e7071e 0x66419c85ff0e62) (w 0xaac36085a71162 0x1c942bb8942810f 0x66636a89211392 0x1d4c3bb8bd30e71))) (q (q (w 0xd5c5728bc700ca 0x1962728a5f0ff6 0x194206840f0e6d 0x5440a981b10376) (w 0x19606d87e10eda 0x19c43368a670fd5 0x96e1628805040b 0x11543c8861913ad)) (q (w 0x2b945e3839b0e76 0x297c3fd836306ae 0x45c159c80509ca 0x96c3f08065108a) (w 0x36c02386d5098e 0x3b240a9406580a2 0xe3e08d876d0ffe 0xd940d88e5f1831)))))) (q (q (q (q (q (w 0x1394206880d0f36 0xe3c52a87f51d16 0x1b5426380650236 0x21c0cc80db125a) (w 0x15f4390895300a2 0x250c38789590af6 0x397a1c7c2ab008e 0xd5c0b445e78e82)) (q (w 0xe6c162873f05ce 0x1fd43bd84e5081e 0x5d43b68db514aa 0x36c496890702a2) (w 0x153c51c46c1837e 0x1cde3fd8ae5178e 0x131c272840f1cfd 0x359411289488e7f))) (q (q (w 0x1cdc43c82bf135e 0x1c2431a873f0fe6 0x13dc48786af07a6 0x1b04089811d022e) (w 0x15bc06d892d098e 0x21c2b8857500a2 0x15dc4ac86cb0332 0x198a360c047071e)) (q (w 0x39d423e4737853a 0x5443b58db512d6 0x1b0400180010236 0x14406d892d098e) (w 0x66404381bf0aea 0x61558047071e 0x15a431e87ef1cf1 0x12ac5e541999e32)))) (q (q (q (w 0xf6c1ee87e905d6 0x114c36286f71cbe 0x3a2c272840d0332 0x2b943fa88491102) (w 0x200c55c81b10376 0x258465c88070ffe 0x36c02386d5098e 0x2114159419980a2)) (q (w 0xf9a159c25b0fc2 0x295472f87c50546 0xd940d88abf1596 0x39243a088110ad2) (w 0x36c26384e5081e 0x19821c7c11b022e 0xb9c6518dfb07b2 0x2b944b589911092))) (q (q (w 0xe3c3fd87f30fee 0x46c159863d089e 0x1b5406d8199022e 0xe3e2638051008e) (w 0x120c10e829d0501 0x13e455087951cbe 0x2b9440087851d16 0x220c43e87390e82)) (q (w 0xb0c10286f3081e 0x113c31e838f0cda 0x11c36a84c70566 0x45c08e805101b6) (w 0x362a10ec1990236 0x1d0474587d11cbe 0x13e2140c4e5081e 0xa043d0896b07fe))))) (q (q (q (q (w 0x13942078e490fba 0x46c08b80db098e 0x179c37b42818d8a 0x2b944c88e8b178e) (w 0x36c14087fb0fe6 0xa06362811b022e 0x18fc5398e2d144d 0xe3e3ca8e5f053a)) (q (w 0x3a2c0fc861b1175 0x39243a087f1071e 0x19c41618205081e 0x87422984510502) (w 0x131c0cc81170236 0xaac0ccc05101b6 0x1c844ac892112a6 0x11c4a1870f0e4a))) (q (q (w 0x8160008087125a 0x1fec5728bc71cfd 0x1e5210ec0db0e7e 0x1d041ab85cd0e6e) (w 0x2f1c1738af709ca 0x2b943fa88491d16 0x16bc411881b103a 0x36c263821d093e)) (q (w 0x87608d8117037e 0xafc4f682391d3d 0x32e408983d3043a 0x243c2d886550e62) (w 0x24b41eb81bf1bfe 0x169c000805101b6 0x1e3a11cc087040a 0x17343dc865d0c7a)))) (q (q (q (w 0x2bdc74e825706f2 0x36ba140c0db05ce 0xb0457f890f0746 0x16b444b82b90502) (w 0x139465c81ad037a 0x2b943fa88491102 0x201c3ff88031572 0x24b44b0854f0a86)) (q (w 0x154c463839301b6 0x1440008087040a 0x254c36a89c9098e 0x11c11c89210e46) (w 0x3ae447c82d28003 0xfc453882af1436 0x243c19183bf038e 0xe4c0008113023a))) (q (q (w 0x237c02382391242 0x21c1028553118e 0x21e0df8cb88003 0x11c2000c0010555) (w 0x11c2102c8c703b6 0x15bc4588001039e 0x228c5ba42399286 0x10a456842819242)) (q (w 0x232423e82d3842e 0xb0449684c71b6a 0x40238bef121e 0x15dc4ac857500a2) (w 0x10f42d843798ade 0x1fcc3db896b09fa 0x131c2728a5f0ff6 0x15bc5f7890f0582))))))) (q (q (q (q (q (q (w 0x42bb8959008e 0x2e43ef438f80a2 0xe9439d87e702d2 0x131c2e0823705a6) (w 0x14416080470daa 0x1e6c3cc877908fa 0xe3c206840f1c16 0x15d4496855306f2)) (q (w 0x25645f7890f0ae2 0x15bc00080470aee 0x24844518ec08173 0x36d20b4c8b111be) (w 0x48408f86fb125a 0x2fbc48781690172 0x8e42bb857512b2 0x11c02884c70ade))) (q (q (w 0x38a205cc001125a 0x1edc6a0890f14ae 0x1444ac8961100e 0x5a46f3804682d3) (w 0x8de4a188b10172 0x8e64a189b716c9 0x2b9455f85950409 0x243c1608961100e)) (q (w 0x40288169046e 0xa044a180b91162 0x250c45888df008e 0x5a40898bd482d3) (w 0x81602888b11286 0x344c62a858910ad 0x22c40e789b70472 0x120456342379286)))) (q (q (q (w 0x103c4b589910736 0x2afc52f87a1081a 0x47c11b88c706ca 0x243c16083ab0242) (w 0x14426389591e46 0x2e44588001125a 0x5a610281691286 0x32b2102c47708a9)) (q (w 0x8de18783150cfa 0x11c21bccde71285 0x40b481cf0b2a 0x250c14089431162) (w 0x5a645888df008e 0xa062a981c3118d 0x17fc4a4818312a5 0x358407988590bee))) (q (q (w 0x35044878a570502 0x154c40388c70f6e 0xe3e028895912c2 0x24bc1248223046d) (w 0x367470f876301ce 0xc9c36588df0262 0xa9464142378d5e 0x17fc30a895307bb)) (q (w 0x200c42481311096 0x75c44b88df12c2 0x11c1c78001046e 0xe1c11d4237920e) (w 0x253c323864f0477 0x3843a082d31292 0x24b426380c5019e 0xffe16086cb11be))))) (q (q (q (q (w 0xba427283491761 0x1e543cb83ff05ce 0x2b943fa81c31e12 0x1ffc1d183a50752) (w 0x258431188c7100e 0x8dc48782c10aa6 0x144263838f0dda 0x171c00080470daa)) (q (w 0x7641c98cfa846f 0x228c46f8553118e 0x402382371242 0x8de0b480b91162) (w 0x21ea171c4e305c5 0x131c527885b1e3e 0x2324171847d0693 0x295c16083ab0242))) (q (q (w 0x24b406282811b3a 0xa0602889590226 0x1e2c30a89d70431 0xe1c4248db50dce) (w 0x293c5d6829110fe 0x110c1d1895d00ba 0xbec52382230306 0x237c4968047098e)) (q (w 0x17dc4a480410002 0x39c497806d02ca 0x154c4638e1f1b3a 0x60e2ff895312b2) (w 0x243c148c3ab0f55 0x25242ff89530306 0x1444ac892d0bee 0x37ec3d882328307)))) (q (q (q (w 0x150c6da89c10c7a 0x1eac1cd83ab00a2 0x47c20785ff12a6 0x295c13d83ab0242) (w 0xa044ac892d00a2 0x9ec0e1818284f7 0x44c2a988c70502 0x18e4652895c8307)) (q (w 0x153c2a18db50c86 0xe94757427b898e 0x9ee2e0827a8503 0x23242d880e1019e) (w 0xb8e028892d0242 0x1aac32783d51615 0x195417189490476 0x446f80470b62))) (q (q (w 0x37c46381830b8e 0x3140898d9d14ae 0x37c46381c300a2 0x17fc194423b80a2) (w 0xb8e00088df121e 0x14429e839b04f5 0x47c2d8847d098e 0x44c49682e30242)) (q (w 0x3af20c1c23b0306 0x33ec1c883811356 0x60c49088a3039a 0x11c05c8169046e) (w 0xaac458800111be 0x5a631689fe8173 0x46c0a88b1f1b51 0x225c03281bb054a)))))) (q (q (q (q (q (w 0x36ec2dd89530982 0x1b542b7857d0af6 0x2e406d8001125a 0x724023817500a2) (w 0x6644a940659286 0x256403281838bfe 0x2e449680471bce 0xf8c3cb40659286)) (q (w 0x1f2c74586eb1cbe 0x36c3b6877314aa 0x39220ccc1b106ca 0x6640a8815700c6) (w 0x36c2ae84550f36 0x6662bd857d0362 0x66444b81d31cad 0x60c463892d0ade))) (q (q (w 0x24b40238de712b2 0x19402889430002 0x274437940658172 0x19b412d863d093e) (w 0x46c2638543043a 0x36c0df85771972 0x14449685b10307 0x66605c890f00ca)) (q (w 0xafc6b2821f1da5 0x212c3138953043a 0x168c25980870226 0x2fbc1e987010ade) (w 0x6644ac86cb0d5e 0x446f892d008e 0x19402880b901b6 0x243c0328907121e)))) (q (q (q (w 0x11fc78c40658556 0x215c164897d0a6a 0x225c25a84ad0376 0x1b542b78e570b76) (w 0x250c0e48175125a 0x201c5728966810f 0x37fc4b0862307b6 0x66608e82c101b6)) (q (w 0x6c455f8af31ad9 0x36c04342378582 0x21e11b88c70332 0x29543cb836312cd) (w 0x1db46da83a50752 0x6fc669857512de 0x19408e8199010e 0x36c000892d008e))) (q (q (w 0x3c52032c0510172 0x248446f80470646 0x19ec2a0408780ca 0x1b341c9816f0dca) (w 0x35d41b789668333 0x119c23f8a551026 0xb244be896f0eda 0x66446381af1ada)) (q (w 0x12d425688570a6a 0x24b472b85bb112e 0x7542b7811d01b6 0x95c3dd41999286) (w 0x5e411dc345035f 0xc144b38a2304ee 0x188c40387b715ca 0x4740cc8dff12c2))))) (q (q (q (q (w 0x250c043890f0582 0x36c00080470daa 0x19449080510172 0x234c0e38906810f) (w 0x173a0ccc8df0646 0x192c1fb8295054e 0x1aac38281c70726 0x15dc4ac83c7179e)) (q (w 0xfda12dc8df0ade 0x6b40de83a300ae 0xe4c12d8dff0c46 0xb0408e8553118e) (w 0x24840438199121e 0x405c80db00ca 0x1804000c04700a2 0x15e3368978808f))) (q (q (w 0x12a41528f2f18b1 0x14f41cd8db4810f 0x266408f8121098e 0x26743b581508173) (w 0x37e20ccc11b0852 0x96e1d383ad0546 0x137213dc3870dc9 0x16ba060c0c102d6)) (q (w 0x1ef2164c65d15de 0xd5412b86e51426 0x2b9444089671446 0x150c2a788071572) (w 0x15dc31184fb075e 0x1cf212bc2c1098e 0x13ec40386e515ca 0x16ac4b742e3898e)))) (q (q (q (w 0xb8c2b787030746 0xca634886cb0d46 0x1eb44b586ef13cd 0x1e8452a840d081e) (w 0x36c263896714be 0x6821c7c57b0582 0x104c05e8ba9050e 0x5841fa83f900de)) (q (w 0x44c1d1816516de 0x73446584690f56 0x324403d8c8c817b 0x2f4062816702c2) (w 0x17e447d88f3039a 0x335445085330bfa 0x17f42fc8a5a817b 0x1aec33f88a111e2))) (q (q (w 0x2f634880bd136e 0x2f2143c12105a5 0x17d447a40bd8c02 0x228c30080bd05a7) (w 0x2e7205ec60111ce 0x264427d83db8226 0x21721f1c96b10f2 0xffe33682c50c86)) (q (w 0x1aa421ec5331b55 0x2f4450860111ca 0x2f630088e70c02 0x26e43008c870879) (w 0x125449440bd817a 0x239a221c6cb0e02 0x238a05ec601017a 0x23ac21e444f871a)))))))) (q (q (q (q (q (q (q (w 0x2f430088a1089e 0x10f61c68930817b 0x93436782cf0bb1 0x239a227cb391082) (w 0x18045888601017a 0x13942e588f2817b 0x19d457287f51446 0x1af440387ff1572)) (q (w 0x47416082e312c2 0xfda229c0db098e 0x224c46c839312e6 0x95c36783a31186) (w 0x22942a981ad037a 0x4746ff8cd505c6 0x239212bc0db0aee 0x1c7c2fa82570c02))) (q (q (w 0x3a5a12bc691017a 0x154c45a8393038e 0x1c7c3008257064a 0x222c0d68ad884af) (w 0xe8c57e881907ea 0x4744b088a512d6 0x239447d8331071a 0x1c7c2fe88e31196)) (q (w 0x1c7c21e44698aee 0x11a42fc88e3064a 0x95e05e860104ae 0x17e4229856f07d9) (w 0x239438f86910a5a 0x2cbc35d43ed91e2 0x1c7c34883ed064a 0xfd41e1844e87db)))) (q (q (q (w 0x10f41c681d51d1e 0x1a4447188f10662 0x180412b83ed0e3e 0xe344754257817a) (w 0x10f61aa86e487db 0x47417185c1071e 0x10f455442e38d22 0x1a4447288f505c6)) (q (w 0x19fc38f80bd0c02 0x95c3548cd50d4a 0xe3e38f83ec85c7 0x19fc1718a3f11c5) (w 0x95e38f860104ae 0x32e2171c11d0651 0x17d4329828f189e 0x19940d687010886))) (q (q (w 0xc941e283c10ade 0x1b2c17188e51dee 0x1b5406d89011196 0x1c7c05e86010d22) (w 0x32cc48040bd84ae 0x180436a80bd11c6 0x95c3008c8704ae 0x1b2c3518dd6817b)) (q (w 0x2f4480871f11e2 0x2eba05ec60104ae 0x24a41ea8aa502d2 0x180405e88e682d3) (w 0x95e30088f6817b 0xb8c48040bd817a 0x2bec12642e391ca 0xf1629988a08653))))) (q (q (q (q (w 0x28ba04fc09f0499 0x447e43ed8c7e 0x605e894d017a 0x399a05ec4910899) (w 0xbaa21ec8791322 0x18a4126444f95e6 0x11a61e6824c88a7 0x2bfa238c2c31bdd)) (q (w 0x17f447e447d941a 0xf361e68ec68903 0x1aea241c6cd0d09 0x2b226ec6a90656) (w 0x194c58544e3895e 0x13f65af8cc089f3 0x44c10e828f19c9 0x168c5858cb90ca6))) (q (q (w 0xb8c5f783d30ade 0x447488f7037e 0x87648086a311f6 0x60414a81591429) (w 0x116c1ea80c11616 0x1b84430838708e6 0x137435d8edf0dca 0x1a8c10e88a1078a)) (q (w 0x13cc26f89010d96 0x7d40ba88cb0d22 0x23920acc8f30bea 0x22841e284dd0522) (w 0x17d447a81590306 0x23cc47488f70d22 0x22d20acc8fb0002 0x5660ac821d8aa6)))) (q (q (q (w 0x2d9462a85890d09 0xa3e29681c91a26 0x436a82371de9 0x22840e786408523) (w 0x17d429686cb0522 0xa941088b588523 0x64c1a6888b0632 0x32b41ce85b503a6)) (q (w 0x1854135846d16ca 0x1b9437088611012 0x23cc2e088cb07ae 0x12b468a419391f6) (w 0x15bc2a583fe85c7 0xb8c34284b50b6a 0x33fc3f5840f081a 0x1aa40c986bd0d9a))) (q (q (w 0x8dc0d888e50332 0x14b447488f7098e 0x18dc00083650b82 0xa3c45a82911202) (w 0x17d447a88fb11e6 0xaca0c9c69111e2 0x1e8436287ad0f02 0xa1c55f8cff056e)) (q (w 0x31a447282c10756 0xa4448081931142 0x170414788b506ca 0x56447885f511ea) (w 0x23dc00086d5098e 0x56647988fb11d2 0x11cc22d80c10301 0x1b2c35186e110c2)))))) (q (q (q (q (q (w 0xeac1a440c18d22 0x3b7c06089011636 0x23dc00084f309be 0x239416088b511d2) (w 0x2182060c8fb11e6 0x76c5b28c550906 0xa1c46480c111e2 0x239447a81f50582)) (q (w 0xf1445a84dd0bea 0x31406d80df1142 0x120426388e902b2 0x4c40b240c18d22) (w 0x18fc3e041598656 0x23a447b81828327 0x447888f311f6 0x21c63041839202))) (q (q (w 0x17d419588f50c6e 0x23ec0c188a1078a 0x154c45a84f31636 0x60e480800111e2) (w 0x220c3d587b70465 0x47c24f863d1bf6 0xeac4cc80b90242 0x131c0c188e50a7a)) (q (w 0x23ec47488f70002 0x13cc4788b1b11e6 0x75c62e40b99202 0x23d431b80871116) (w 0x222a0c1c5f50656 0x26643aa81131522 0xf140c188e50756 0x2e406280db1142)))) (q (q (q (w 0x240458d8553116a 0x1c7438588fb11e2 0x424084f30182 0x30631586e08173) (w 0x2e20c1c59b0d09 0x1ec452740b98bf2 0x8ce0df8dfe8333 0x28ba05cc0b911c5)) (q (w 0x11b443042378586 0xa3e22184f8850f 0x1b82148c34b0739 0x8ac2134287850e) (w 0xace14e8ece8457 0x11d215bc6391a21 0x18ac20b84b9011e 0x24e04985b88693))) (q (q (w 0x2b2a1a6c1c11401 0x2e447e43ff88fa 0x8ae359822a882f 0xb041d589cf05cd) (w 0x4463488110884f 0x3832236c5151bb5 0x1a9c6fe447d859a 0x13e62898b248907)) (q (w 0x1772289c46717fd 0x724621453d8d3e 0x78e0f18ef28a97 0x3020cdc7270335) (w 0x16844e340c18d2e 0x15a63498aac8abb 0x1d121dec32d0779 0x17fc6e141f383e6))))) (q (q (q (q (w 0x16ee3028d3a8b63 0x9d215bc607056d 0xbec4894275842a 0x17361d78bfc8b8f) (w 0x28d22e7c52f17c9 0x13aa2ecc69b0732 0xbcc34684ef088e 0x111e1cc81030d36)) (q (w 0x1b9413585fd0c65 0x1a04273846f0bae 0x2d1c33f86e10a46 0x83a135c71d0d22) (w 0xe341de420f8a7a 0x61e0e28186877b 0x171a29ec0e71b01 0x14b44fa45c78dda))) (q (q (w 0x2e4c1e98ca08baf 0xb3435483210e16 0x17762fa80b91202 0x179e1cc80f5142d) (w 0x1dac49487ad161d 0x41198cd30ade 0x34d46ff4607823a 0x10ac2fe856f10c2)) (q (w 0x1c2c36586910a5a 0x1e0420788dc8857 0xe8c4798c031802 0x20a43d6896b10f2) (w 0x1db43b5892902d2 0x15bc2b8897d0bca 0x8cc0df860719a6 0x23dc3658001098e)))) (q (q (q (w 0x10aa119c11d1196 0x228411988f10bf2 0x335434888f511ca 0x1774480870b0d46) (w 0x33f2119c0b90bea 0x8cc0a58337078a 0x3152119c0b91202 0x8b464e442b839e)) (q (w 0x2eb42a988f5116a 0x3bec56f820911e6 0x265455282110746 0x44c5ca81f3062a) (w 0x23c42bb81bf1972 0xc8435482cd0bae 0x17f447d88cb0d22 0x1dac3d68c1a8413))) (q (q (w 0x22d431b81b112ee 0x17d42968d1311ea 0x2294478856f0e3a 0x23941d5811d1332) (w 0x42fe88fb0412 0x31a42a988f08413 0x23c2116c8e50bc6 0x179c45a855314b6)) (q (w 0x1a442fc86bb0cfe 0x222a2ebc5fd066e 0x26643aa81131646 0x175c38e88f10aee) (w 0x8b41d585fd11f6 0x82445083c5066e 0x8cc05c82db0002 0x1b9c36784528413))))))) (q (q (q (q (q (q (w 0x1804104422d8dca 0x19fc34483188413 0x253403288fc8467 0x82610480658002) (w 0xf1677d8b8b1e41 0x23f2155c2ab11f9 0x309c2f644538bf6 0x17760d881508baf)) (q (w 0x1c3c11c8c550125 0xffc1f040939286 0xffe06a88b48473 0x22722f1c0c512c6) (w 0x3144b185e30aa6 0x6e40df889c8bc7 0x178e2f18eea8bcb 0x2b422f3c9991201))) (q (q (w 0xe5608e83950ce2 0x4472811d0bcd 0x258c2f145e79142 0x23c42f380c50642) (w 0x7ca2f1c2090172 0x82406280b90262 0x1a442f186a90656 0x222c0e581608bcf)) (q (w 0x23ec4cc87550226 0x24042bb88e50756 0x17f419b8533018a 0x82405c88f10002) (w 0x647e85e70bc6 0x1c2c351869b02d1 0x35452488b482d3 0x105c36582091142)))) (q (q (q (w 0x33f206ac0010e16 0x105c06a83370a66 0x1cc0af40018002 0x105e04e84e281ab) (w 0x2fea000c00111f9 0x138e38e83990e0e 0x27d434188551579 0xcde34883370a62)) (q (w 0x138c19b83ff1141 0x2e40008209018a 0x18fc53940018bf2 0x180400088fc8173) (w 0xa8c14e87968003 0x600080648413 0x34ca032c5890b71 0xeac4724337895a))) (q (q (w 0x2a945da824c87ff 0x447644e38d36 0x179e4bf81508bc7 0x2e672f80b90f29) (w 0x179e26781170bcd 0x23f22fdce5f0471 0x1b3443046078bea 0x189e79785ae8c47)) (q (w 0x18b607784d514a1 0x13a2320c32518f9 0xab449340398072 0x217c4c6464387ee) (w 0xf92323c6990d96 0x397c159c3e10566 0x22c08081888c97 0x65c6c180ac8c9f))))) (q (q (q (q (w 0x2740d4419782de 0x2ca332c5930ca7 0x19c604e81a90916 0x932123c2470769) (w 0x347442b4285850a 0x397a1dac6870d9a 0x67405646758546 0x22c0e48196833b)) (q (w 0xd641b48794832f 0xf8433a83e68d2f 0xd741b787948ceb 0x1a7e01085d286bb) (w 0x192c33a82411d9d 0x1a9616182e68c97 0x24ba355c0ef1629 0x9441f346c181de))) (q (q (w 0x18ca377c36305d6 0x220c37b46f388c2 0x17dc30346fb8f6e 0xd8c15184268c0f) (w 0x9ee34c827a8e0f 0x34ba39bc52110c5 0x100a39bc7370a42 0x107c22f8013002e)) (q (w 0x134c558441f8842 0x1ec43a744218d9a 0x15dc1d58d4119b2 0x1cfe31a8acc8e7b) (w 0xc601b80310159 0x15ec266c4cd09f5 0x1cd43b080e28e8b 0x133c710473599aa)))) (q (q (q (w 0x1d4e0e28ef08e9f 0x1cd409184cf09f5 0x1d5e152888a8247 0x2b23b0c2fb1205) (w 0xce46944763812e 0x1de606e8bc68eef 0x1a643bdc4d309cd 0x1e262a088568f0b)) (q (w 0x1e2e0a88af31991 0x4740d980d3162d 0x25ac4c247998582 0x5443b6876b14aa) (w 0xc423d7c0d30f57 0x6a23d8c6810d1a 0x26c33881a10a7e 0xcb410082f08a7f))) (q (q (w 0x101c08384ee8ce3 0x117c00b800d0026 0x13be34c862b083e 0x18ae36583d51959) (w 0x55a3dcc673155d 0x113e1b280d3089e 0xd940698a5d19a5 0x19bc2eb47bb8582)) (q (w 0xe543398ad1060a 0xcc41c786ba872b 0x175e34384e6871f 0x8b23dec5a319b5) (w 0x1484171422d9752 0x1f462948d1c8f83 0x10421cac11d0729 0x12b42da47d78fae)))))) (q (q (q (q (q (w 0x2ec08347dd8a42 0x19c431986e68fbf 0x1a644308689071a 0x148425a85b48c67) (w 0x1f8629584dc8ce3 0x355a3f3c5231a2d 0x1a6420f84ef1a72 0x1fa622f840689df)) (q (w 0x2c6434380c10026 0x107c2778d570c5a 0x15602a81a88183 0x107e32487bd08d1) (w 0x32120c1c5a30305 0x33a4275815f09aa 0x4a420144698a52 0x14a423484e9025e))) (q (q (w 0x18b607b84ef99d2 0x11a60e180f708d1 0x25da324c1d10161 0x1d3c39a47bd8366) (w 0x2d0c33583e28fd7 0x1a642eb86e487c7 0x3f418f88cc8baf 0xf8415182808fdf)) (q (w 0x2e3420947f187ce 0x15aa3f9c1c5179a 0x10944d7456b9bda 0x12bc34247f78c72) (w 0xd7417347fb8972 0x16bc2a389c086bb 0x201631b8ddc9007 0x422316c6990c59)))) (q (q (q (w 0x4263f886970752 0x4c403f480d8f36 0x33c203fc8b7110e 0x47c73448118a52) (w 0x205e2ab880c823f 0x3342316c1c30c59 0x3241cd4841823a 0xb74660484b81ae)) (q (w 0x19bc27a85e885bb 0xf8e4c883e289eb 0x1a7e58981fb0d3d 0x175600f80210ba9) (w 0x1a5a42cc00d080d 0x18ac6bd485b81a2 0x134c578462b8e1e 0x21960ea8da690bf))) (q (q (w 0x18cc1c684150bad 0x3102319c5210e4a 0xa043c88741023e 0x10a427f4889874a) (w 0x133c6e044ff8236 0x22760ef8ce0899f 0x229608d84291339 0x22ce37488e105ed)) (q (w 0x89418e86b31c55 0x2de05b87348d67 0x22de38d87231241 0x22e61b281b91591) (w 0x31da45dc7cb1019 0x15dc08e8e2319b2 0x6e40e088869193 0x23361d18d70910f))))) (q (q (q (q (w 0x22ca1ffc3ff1201 0x1a1c3468cf508de 0x1ae4459cbbf09d2 0x1a6408184470732) (w 0x59c6488c728d73 0x1b1c1d786f691a7 0xc961928a848def 0x253246ec07b1cd5)) (q (w 0x1434280425784ae 0x19ec28048e189a2 0x23ae34a8a3291c7 0x23e61d181450625) (w 0x1cd2481c0db02a1 0x1cec3f18ea10a9a 0x2c0437a473599aa 0x1e84572899110ea))) (q (q (w 0x1afc16082e7084e 0xec410a8bf69213 0x245633c8eda9227 0x2dc248bc5951879) (w 0x1c3c5bf428b8516 0x12fc34e8286923b 0x10fc281491f8d9a 0x16d42dc8a810316)) (q (w 0x28b4269891e924b 0x249449f491f926a 0x247e2da891f0002 0x1a4425f85f9050d) (w 0x247e2da891f0d9a 0x243c16081ed1a81 0xe461c886e683db 0x28b2492c6771c65)))) (q (q (q (w 0x1402493c93f0002 0x20a45fa4929885e 0x24c600088ee9257 0x24a62c585151251) (w 0x253e28a858b18a5 0x23b24b1cb650d0a 0x1ab46db49319262 0x147e348851e92df)) (q (w 0x247a4bbc6771349 0x19dc47149798b0a 0x214153823e91c7 0x25e45b2828b0d0a) (w 0x1c940f2894f0a32 0x14644bc89628517 0x33aa4b1c1e50e4a 0xef4157810f0b62))) (q (q (w 0x2ea41fd89631656 0x101c2018d571826 0x34009801708be 0x253c28c897916ca) (w 0x43a2d8c72503ca 0x2cac1de82a714de 0xfd2087c1e50e4a 0x83474a838d14a6)) (q (w 0x924125828b021e 0x101c2018d570b62 0x34009801708be 0x1c945b2894f12f2) (w 0x1a12087c51903ca 0x25e45b2810f0672 0x1c940f2894f0a32 0x83633f8a82821f))))))))) (q (q (q (q (q (q (q (q (w 0x8344bb8a410dc1 0x15e431e86f88517 0x117e3cc88a2877b 0x760aa801d02a1) (w 0x16c610b84290729 0x1b861b5835b1bc5 0x1dbc5bc801d0735 0x1e663e187c70f5a)) (q (w 0x20640aa80a50b5d 0x258e08e8d7f0ed6 0x15d44bbc55508a9 0xd6c14d879712c6) (w 0x15141f083e506d6 0x15540228e028537 0xc1c2ba801d02aa 0x1eb46bf876f16f2))) (q (q (w 0x151414d87c30f8e 0x16347394045823a 0x1b2c398429b8d5a 0x359a183c6e70dd2) (w 0x33ba1c0c6cf0702 0x1fac09149638cfa 0x5ce0b983a08247 0x290a1d0c54508a9)) (q (w 0x18923f5c6a10206 0x292a312c797107e 0x307c3e1483f894a 0x261615b865c92ff) (w 0x237a4cccb5107e9 0x2c00884130c02 0xd9c1ef4011802a 0x1a8c385828e933b)))) (q (q (q (w 0x15fe4e5857e9347 0x104a4b7c58d12dd 0x38400249a58bee 0x39ba002c2c1019e) (w 0x180420949af819e 0xebe1d78c0c9373 0xb2e2f582cb0bd1 0x29544148b3b178d)) (q (w 0x2c1466349bd83f6 0x272e0ea8b66938f 0x18dc35f83530cbd 0x6ec1f343538c2e) (w 0x75469649cf854a 0x130459849d18e32 0x27960a283c493af 0x279e28c813314f9))) (q (q (w 0x63c373822b070d 0x8ae1608d04831f 0x1d024f7c9b9125d 0xb2a065c0cb01b2) (w 0x139a4fac7e30fb6 0x2340bf49ff8d42 0xdc40fc8eca9403 0x149c2734a09964e)) (q (w 0x28562918c5e9427 0x341a50fc58b1a0d 0x1c3c48f4a218b0a 0x397c74c87949447) (w 0x28ce07a8d62944f 0x9fe2e0827f17a1 0x5c51ec00d13dd 0x161c51fc4b51afa))))) (q (q (q (q (w 0x1c4c2dc8c550b7e 0x1ac3b14a418a5a 0x131c4e389669487 0x148c3f38862938f) (w 0x1a1c2378c6a8fcf 0x1a6427584e9130e 0x218e04b80ae88df 0xe2227c1b1089d)) (q (w 0xab45a84039807a 0x261e1b38ac8807b 0x21c4172866d16d9 0x3304418882d15ca) (w 0x12542814a478c2e 0x10dc5a644918922 0xccc09244378d62 0x12560e1853c824b))) (q (q (w 0xd3e0c0834f0311 0x14f61b681b507cd 0x3a6a358c5851a9d 0x25c2d2853f0506) (w 0x135407884ea8a7f 0x94417545a58d42 0x34c565425384a6 0x1bd2525c2c10362)) (q (w 0x264439a8a07090a 0x1f0c01280cd0092 0x261c5658d030ac2 0x1afc1608a9707c2) (w 0x1cd61b683ab1496 0x141a4c3c9cd11fd 0x10bc0064507825a 0x2e1454349cd9826)))) (q (q (q (w 0x283c36e4a4b86a6 0xfec1fc83550746 0x1afc30b8a4b0532 0x292e079815e87f7) (w 0x295e4e2866d1a05 0x213a52dcb4b0e01 0x18f44274a5d86d6 0x298671f8bc894bf)) (q (w 0x1ec257849313c1 0x12440c885bc8927 0x30ac3628b428323 0x12463ec87db0f26) (w 0x8442118a790631 0x27d24f0c5eb0bd2 0x41a4fac54f17e2 0x20dc55a4a65800e))) (q (q (w 0x7541fd4a678f6e 0x29be30b8bf487f7 0x1bd44418a6710f9 0x124624882ca94cf) (w 0x27ca538c16f034d 0xf41f44a798c6a 0x71c0d2403d96c2 0x67c38443e9828a)) (q (w 0x12244bd8968833f 0x6fc0224489891a 0x29c0118156808b 0x1344280402380c6) (w 0x28ba053c6a70a22 0x2644730496992ba 0x26b24bdc63710f2 0x2a42482c133120a)))))) (q (q (q (q (q (w 0x26047414a7d8266 0x12e0258df89303 0x27d248ec58d1239 0x24423a49f58a86) (w 0x26ac19440918832 0x8b431486790cfa 0x8b61c387231aee 0x252194c1c513c9)) (q (w 0x4fc18a409584d2 0x13b2134c6b505aa 0x3ec73144ed81f6 0x24ae495884493cb) (w 0x101253dc0f714f5 0x29c6868c310176 0x10160078a64814f 0xee273803b0a81))) (q (q (w 0xfc2532c6790a81 0x25c0584a8196a2 0x25cc5a88ae29507 0x1b4437f42ad855a) (w 0x284e3498a128dff 0x2a72548c70d1875 0x1b2c3818cad0526 0x33340538c2c8527)) (q (w 0x13aa053c4d10a22 0x25c45744a9d9af2 0x24ac32f4aa19052 0x3672554c6371257) (w 0x1e6a556c339039a 0x1b742be8e5f08d6 0x21d46ee89f30dea 0x1afc3d08ae51322)))) (q (q (q (w 0xd2c12f8284955f 0xd2e25c8a42850b 0x7144b983b91d09 0x108c2f78c08956b) (w 0x51428285030d1a 0x2ade01084108bdf 0x159a337c66f1add 0x377a228c56d08a2)) (q (w 0x91a2b3c16f0b12 0x27ba123c29d0546 0x24fa2b6c0ed01fe 0x139a55dc9350002) (w 0x1a843f74abd8d1a 0x237629488dc8fdf 0x69a1c8c62f0721 0x1a44493462f82da))) (q (q (w 0x1f8634987e0924f 0x147a320c6a90c81 0x1a8451b451f8e3e 0x2afe2c78e5c946f) (w 0x10aa511c5871445 0x74c332442b8a5e 0x1dde0e687768ccb 0xe024fdc52113f5)) (q (w 0x135c51043818772 0x275e0e989d69443 0x141a3f3c71d0fcd 0x1674244450789b2) (w 0x2b1635a8c088913 0xe3a53dc52514f5 0x19ec315438f8d22 0x189630286248c57))))) (q (q (q (q (w 0xf121f4c3bf07d1 0x26dc04943c5838a 0xab60ee82ac8127 0x27824dbc4651b49) (w 0x335400249e18d6a 0x205e0dc8816800b 0x1152563c36b188d 0x47472481eb0c12)) (q (w 0x914626811b022e 0x392422a86050c16 0x5bc0b58a3c83d7 0x18161248b8e848b) (w 0x163438788e30525 0x55408c8f1c8c13 0xd14181460b82ae 0x23c1a54345868e))) (q (q (w 0xeac6fa8e82868f 0x3bc698434b8362 0x252430088f491c7 0x2b2630088fe947b) (w 0x254647f8951008d 0x16c41cd4ad1926e 0x21fc4c04ad588aa 0xeac41e88390f6e)) (q (w 0x2b6609981649303 0x2ace0dd82a51565 0x21b203dc07b1495 0x1a7218ec2cd063a) (w 0x147453e486d89a6 0x170e16a85c29497 0x67a444cc3f1111 0xaf20cfc6d102de)))) (q (q (q (w 0xfd412f8a5b0932 0x56212fc3c107f2 0x1a344cb41598a66 0x14a44088a891b1e) (w 0x23fc1998951126e 0x13b43468b5c857b 0xe6c70588028933 0x202a072c0e50e76)) (q (w 0x23fa276c137025a 0x1efc4c345338666 0x1efe07e81631022 0x3f409982bd1281) (w 0xaf629485330f7e 0x25444a081330249 0x2262092c2bd126e 0x18dc4a28923010e))) (q (q (w 0x256c0e781cd1916 0x15bc1998d5d12aa 0x3a440584350a06 0x250407c84ed0a3a) (w 0x252c15e893712a2 0x49609285f70bfe 0x354215ec67b1b29 0x23fa199c1370a3a)) (q (w 0x14844594125824a 0xe6434d86b90e62 0x25da276c103041e 0x14ce72385750ae2) (w 0x14f22fbc0f702cd 0x130466f453d854a 0x1e3e3c788da8d73 0x1e5451787d517e5))))))) (q (q (q (q (q (q (w 0x15dc3a4446388c6 0xd6c1638d028f7f 0x207c3cc8532858f 0x38d43b387cb0426) (w 0x84e0df811d053a 0x1e523cccb911941 0x20471240cb8196 0x1cac43247d5886a)) (q (w 0x1c2611987089007 0x1c2206ac0f301a9 0x17a42f686350422 0xf412f45ed8d5e) (w 0x241201ec71906fe 0x9b45c0425f8a3a 0x16540e48e5484db 0x117622e86fe86ff))) (q (q (w 0x223221fc43f0b6d 0x2bac4ec44998932 0xe361c689d88dff 0x4a384c60111dd) (w 0x1e3a405ca21143e 0x1c842da4027804e 0x1a0418f81f29023 0xab438b431f8cf6)) (q (w 0x1804479471796a2 0xf0c5a84865928e 0xad44d5862e911b 0x6c457c42b592e6) (w 0xc245a1462f8bba 0x1b4e36989d88613 0x22662fe860111f5 0x27ba459c06f1911)))) (q (q (q (w 0x241645988db8252 0x27ba491cad11281 0x2a4a4a2c10101de 0x25d4615494b8d7e) (w 0x256e69389ee92ab 0x2cfa4bbc5891561 0x3bc0b58bed0d06 0x33744f74987827a)) (q (w 0x261e2878bd7130e 0x191410a82750f19 0x28ea13ac3b104f2 0x5c6368859702e2) (w 0xc0c1a28277035d 0x6be0a881b3060a 0x353a091c0250245 0x254a13cc6ad0b2e))) (q (q (w 0xccc4f7478d9132 0x236a50fcc631b96 0x1f941018aad0eee 0x4c2cc81a88eef) (w 0x2cc04684af1356 0x25c1a38ab50156 0x38723f2c14300d6 0x10cc3014a21858a)) (q (w 0x296e28a84b5005a 0xc3a53ec21f1249 0x9f2544c04f009a 0x392c5174a938a42) (w 0x15442ac88bc955b 0x2b462aa8e3c9563 0x2b9440087b905c9 0x1ee66cc888310fa))))) (q (q (q (q (w 0x79a375c3570dd5 0x36620f3c2e70192 0x145c4bc4adb9322 0x19b43a34ae38e3a) (w 0x31323a3cacf0f8a 0x449c4ae98cda 0x2bae3d28c4c9273 0x27ba577cb071c69)) (q (w 0x192a578c64f0d56 0x238c4f74af39852 0xdac3cb4afd99ba 0x2ba657482e68f2f) (w 0x14ca01ec1e10079 0xefc7554aff8736 0x234e46984e89603 0x185c41489711555))) (q (q (w 0x2040e581589557 0x35ac506895e8103 0x2542506c57702b3 0xbda582c0010aa2) (w 0x101a168c2d101e2 0x19e0af80d500ce 0x3561a7809d197d 0x139a1a7c5710999)) (q (w 0x133634984d10a22 0x383c182810d05cd 0xb0408e87b50f52 0xc161b38cc8821b) (w 0x582163c3a5058d 0xa941a64b0791b6 0x2ab65938aac869b 0x12484c3ab1211)))) (q (q (q (w 0xd8c0c940058092 0xc0c00283008327 0x24e449940058582 0x4c00b89ee8603) (w 0x4cc5ee4939801a 0x2c3626984ea9617 0x2c3e30b8b331541 0x72c6458c7b160d)) (q (w 0x2c463858292960f 0x26443a086f7144d 0x7e406687c30092 0xf8454b8d0303f6) (w 0x6e41b288b90472 0x23c410e88ec819b 0x19664c18658843b 0x69e04d83d5034d))) (q (q (w 0x69c3078aed1401 0x21620d3c0ed02d6 0xf5625a84ad1afa 0x23fa37bc00d0fd1) (w 0xe46ca47e99da2 0x239a01cc997020a 0xea452e47e98fd2 0xb1c5848b3508fe)) (q (w 0x47466a8dff12fa 0x22e62a68a2e90b3 0x23ea37bc0130ded 0x23dc4738cd5102e) (w 0x23ba40bc7730f96 0x26ac32149838a36 0x19bc3a543918722 0xd5e1ab8aca8c87)))))) (q (q (q (q (q (w 0x2422337c63d1ae9 0x1e94664474b86ce 0x12240c847a58dba 0x6462c6891d12de) (w 0x2f6219ac33513b1 0xb9a244ce511326 0xdb4160873502ee 0x11e40fd846282ef)) (q (w 0x244c6548bf51c96 0x335430b8bc91982 0x21f441b88290c6e 0x1afc593887f1092) (w 0x118e728887b12e2 0x197c3318465056d 0x242668e886088f3 0x6646a1469d8d3a))) (q (q (w 0x1afc56741998756 0x73c6318904923b 0x247a4b7c9d9134e 0x4f4282491f8e3a) (w 0xeac115499389b2 0xb041d58aca932f 0x96e214825a934f 0xa8c30d81f909f9)) (q (w 0xef441f84909403 0x1e9c43c89911092 0xef62e086370f42 0x1e443db8883075d) (w 0x2902002c9af000a 0xb6c1a088f1039e 0x8ba1d7c2fb07ae 0xb541898315079e)))) (q (q (q (w 0x1a12248cc990826 0x16fc2dc84b50b0a 0x11724d7c94f0a2a 0xec2754a278d5a) (w 0x276252ec6cd0d32 0x195444c455d8aba 0x2b2e1c589d89133 0x16e2584c5f911e5)) (q (w 0x2c5639481d50a5a 0x315458a858915c1 0x162639481d50a5a 0x1172311c45b0c45) (w 0x2b862fa86a30b0e 0x149c58ac55111d9 0x178a58cc58911e2 0x2c6447f89830a4e))) (q (q (w 0x2c662a888fe8bc7 0x2bea58fcbb911fd 0xe2e1c582cf0772 0xee62c4855111e1) (w 0x23bc08e8c6f15a9 0x9406280c9185a 0x23dc47482e505ce 0x2b5616085f511ea)) (q (w 0x2b9443a8b6d1611 0x338c5564afb95aa 0x208c41e887517e2 0x8547538b589643) (w 0x15d405388ee9647 0x28bc24f82c90ade 0xadc59087b71646 0x2bec36d837106be))))) (q (q (q (q (w 0x23d446588f711d2 0x2bee2aa85450bea 0x17d447a85c11611 0x197c6028b089643) (w 0x93c1dd87010c6a 0x21d46718bf1145e 0x21e44168849103e 0x1e843d387a915ca)) (q (w 0x1b0c36b86d915aa 0x15545908afb0d7a 0x232c47b88e90a8a 0x226447d858911e2) (w 0x1a8c38a83d71146 0x17d447a832511ca 0x1a4c542833113b2 0xcc62f183b911da))) (q (q (w 0x2d4404d84b90161 0x2c604782ad07ee 0x6a415a83850165 0x168c04e8d37014e) (w 0x232c47180b10d0a 0x2a1419e8715064a 0x217c1e385e30d26 0x6cc0de88b51116)) (q (w 0x2a144518331035a 0x178c2c488f107ae 0x2c61dc88ed0d26 0x234a156c56913b1) (w 0xad645088a301ee 0x17e44148a6f11e5 0x23bc2058d9910f6 0x23d431b8c2d09d2)))) (q (q (q (w 0x1fca192c8fb0bea 0x185c49584450532 0xee4476841b11e6 0x23d405889010c6e) (w 0x102c44c88fb0bea 0x6b415a81bd1116 0x178c34988e307ae 0xee4476858911e2)) (q (w 0x1ac3fd844c8663 0x2c6c262885d0846 0x13343bd84e711de 0xc9408084130662) (w 0x238c15a81bd1116 0x178c2fa88f507ae 0x226447d858911e2 0x1afc1dc88ed0d26))) (q (q (w 0xad60d680b11202 0x5840b389e518c9 0x228c4458c8b10ce 0x22d40d981b71142) (w 0x23c41eb81ad056a 0xee447685e30b12 0xad62ac88b4836f 0x2b6c3b5433191e2)) (q (w 0x44c0a1815111de 0x25c55a87f2867b 0x376424e84a91116 0x17d447a88cb1636) (w 0x1624478889911f6 0x18dc19e8d091202 0x31435f85f511ea 0x40420980f71142)))))))) (q (q (q (q (q (q (w 0x238c4788901064a 0x162405881b70662 0x23b4349889911f6 0x2c7c058c5e30772) (w 0x21e441189f4836f 0xc9631b876b0eea 0x351440c82ff0879 0xbfe31b84a91a42)) (q (w 0xcc620781fb1add 0x30ac28184611399 0x25d43a882ff0ade 0x44c08c81151a9a) (w 0x13cc192890302ae 0xa2401542ff81b6 0x27426c84070ca2 0x27342cf8c371742))) (q (q (w 0xe443fd88cb0d0a 0x222c1c98af50fca 0x6b40d981bd116a 0x6dc480833105fe) (w 0x232c47b88e901b6 0xb042c488f111f6 0xe3c4ec864111ca 0x178c353851f1142)) (q (w 0x2c447f871f0d22 0x23d447985c11132 0x30dc342409d8bea 0x23b42688d1f0c46) (w 0x178c3538899013a 0x2c447f871f0d22 0x106c311409d8bf2 0x22d20dbc6910f0a)))) (q (q (q (w 0xd541c986bb08be 0x105468e85d70d02 0x22641eb81b70d0a 0x2394348858911e2) (w 0x1c7c1c789d90c82 0x27449888ef0bc6 0xb9a17fc0b111fe 0x1edc3ba8ae5035e)) (q (w 0x2d0c20588831ade 0x170434386bd09ce 0x228c4798861023a 0x1a4447b86bb0bf2) (w 0x17d447a85770582 0x23fc23780c511f6 0x1a0465a8860835f 0x23fc34881af0cfe))) (q (q (w 0x1624478889907ae 0x239438f838f13b2 0x23bc49885e30c82 0x115c05888ff013a) (w 0x6cc4b641af85fe 0x22d41d1811d01a6 0x2a144df84431146 0xbfc0d789010d46)) (q (w 0x276404e88ef1262 0x1c7c320838f11ca 0x178c05888ff0d22 0x2761eb858911e2) (w 0x2282058c4151955 0x6be0628a250f7a 0x9f217fc13319d9 0x4f4581432581ee))))) (q (q (q (q (w 0xcc60e383c70b42 0x194a19ec8d513b1 0x27447e43858b46 0x85410b80ca871f) (w 0x10bc28e8b0a8197 0x186c5f585d08723 0x193c35584128773 0x103e29688fc8777)) (q (w 0x2762221c7eb13b1 0x1fa41b384458206 0xb4a22bc8e70daa 0x240447d872f0c6e) (w 0x117e25d881085a7 0x2c225dcb1511fd 0x2c625d85110d26 0x40e4ec81030569))) (q (q (w 0x40c266c52704f9 0x323c274451f91fe 0x276c4b18d5904c6 0x1fec3f945698a56) (w 0x23a439d80631116 0x23c0e287628b13 0x16bc24e80a51116 0x23a414c85891c16)) (q (w 0x10422d846111ee 0x7aa02fc05f022e 0x1514339801f12ba 0x29544b882e705d6) (w 0xd9c3e187c512d6 0x94c1618790814b 0x16244118ae505ce 0xf9c14c827300be)))) (q (q (q (w 0x17d447a80a51ad6 0x6fc2ac88b508b6 0x118404e88e706ce 0x45c02088e911ee) (w 0xb0c139896880bf 0x15146b583e70ce6 0x25ac3e582e70dde 0x1db43b5877314aa)) (q (w 0x55a0f5c1bf06ce 0x104c0f5815100be 0x1334062810101de 0x23a40df8559116a) (w 0x11842fa88f511ee 0x133202fc09d11ce 0x22842ac88b501ee 0x23fc28f88ef00be))) (q (q (w 0x3d44ec405f8162 0x23fc02f8b148163 0x23b407b82b480bf 0x23ea07ac8ff1632) (w 0x1664342445b8bfa 0x13443538c31091e 0x23944cb89d8891f 0x44c0a18145193e)) (q (w 0x27447381bf091e 0x232c2d080a6891f 0x17c450848f1202 0x23fc07a8b1911da) (w 0x13364ca89d8891f 0x1544476885f0569 0x6ac0bd81a8856b 0xf4c54588e482f7)))))) (q (q (q (q (q (w 0x104c050817b0746 0x156445a810101de 0x1a1408185a3037e 0x115c47788e7056a) (w 0x5ee04e855111da 0x23a4081855503d5 0x239c2fa88f511ee 0x3142a888ed11de)) (q (w 0x2bac37741ab813a 0x7c3dc425584aa 0x28bc5688741084a 0x2941f382551cbe) (w 0xe9c1d685450aaa 0x240435f8103141a 0x44c08d811702f6 0x115c0d5815102ae))) (q (q (w 0x23a4477855111da 0x3142fa88f511ee 0x40e04e88e7037e 0x40c2798983091d) (w 0x17c47f80f51142 0x40e2cf868481eb 0x5ee07a8c2d0975 0x3264450874911c9)) (q (w 0x15bc477890118ca 0xad62d189008357 0x14ac648849902cd 0x6b40df88a113b6) (w 0x1a4c04e88e71196 0x176c649448f93b2 0x276434985688933 0xe424c82bc8977)))) (q (q (q (w 0x1a4c275868d09d2 0x239446482b48073 0x134c34280390642 0x23d404e88e709d6) (w 0x276425d88a10bea 0x55a15ac5270d26 0xf9a0f5c1bf03d6 0x35c0f580a504aa)) (q (w 0x155451784551c92 0x28341d383ad0a8a 0x23a42d189010d7e 0xd9c2fa88f511ee) (w 0x27447381bf08ee 0x10466e8412814b 0x155445a84550736 0x1eac06480d301ae))) (q (q (w 0x23a40df80a50a8a 0x239c1b3856f11ee 0x2882052c477013a 0x28bc0ff86c30b82) (w 0x38c16282e504a2 0x38e22a87650f06 0x2a9c472832b18e9 0x38c00d80250826)) (q (w 0x17d447a88f711d2 0x228404e88e706ce 0x1bbc11b82e681c7 0xf841f3827301c6) (w 0x201c3ff87cd15ca 0x151427d85590aaa 0x239c1b388f711d2 0x232c23440e3813a))))) (q (q (q (q (w 0x44c2ac88b50d26 0x1a0426f856f01c6 0x29445084770d1a 0x1a4c27584c509aa) (w 0x6ac03340e391de 0x22d444585a30062 0x38c0d681b90382 0x125c24580a51142)) (q (w 0x13ac26984d50d0a 0x1a4c15a852709d2 0x27447388ff1196 0x5ec47780f500be) (w 0x28ba018c8ff162a 0x9fc43882a31d1a 0x1f1441a882d07ce 0x116c30b8b0f17ea))) (q (q (w 0x106c34288f308ee 0x149c2748b0d0816 0x27447388f711d2 0x3d42fa88f500be) (w 0x23b434985550a8a 0x116a033c8ff0aa2 0x1e6c51782810426 0x1a14190847711ca)) (q (w 0x23a42938b0d0072 0x1a4c2aa854511ee 0x22844ec835b06d6 0x27447383670976) (w 0x17c033855111da 0x23fc07a817b11de 0x279401b80d48073 0x2c3420983bb0d0a)))) (q (q (q (w 0x14ac24a8a4d09d2 0x123c44588a105b6 0xe40d681c1037e 0x156447688b50d26) (w 0x17c04e88e70aa2 0xc647f80f50062 0x4c42e18c67061d 0xde29881cf0656)) (q (w 0x23bc30f8aaf03cd 0x16c1b38acf16b6 0x276415f868d0422 0x5045d58313061e) (w 0x1afc47b88e90082 0x1aa426d83a30c6e 0xd5420489d88073 0x23cc30b8353123a))) (q (q (w 0x1aa401c84910bf2 0x136c1d180371142 0xf54282403991ea 0x23bc70281451a9a) (w 0x39442b78de30b6e 0x187c30e87c31322 0x27641b38acf07ce 0x23dc47480390642)) (w 0xeb41d386bf1196 0xe635488f509b6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,95042731471617848091569129998354697651034539937669126),(6,119860593524869),(8,163),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,1261025489527685125),(17,693328631907169929454030012421),(19,262470492258846274375257702421),(21,7674638256168252850309),(22,972894631460651141),(24,138555176583265),(27,9187491963089402003609),(28,22747184122950030783033885345528454480870093750304),(29,340322912878047118435229522254512094617734),(30,5172623587974355446208614662160541),(34,20771337609743961784390301034488209425),(35,92915846799445),(37,32039153918684608174850087),(40,761166616981053492),(42,8191250689517230932103),(43,14093884491596093177907),(44,1117016417277452433),(50,1153045214363582624),(61,7969714102104837243013),(63,455613017328971942353361403920),(64,136901479833745),(67,4169459609949992132625),(72,1062963875027329157),(73,9408979024647776108568),(74,918838238302544004),(78,16711688360),(79,837764099563708551),(83,1121518367436087458),(88,86321931657268),(91,25388475337674377253666820),(92,67128589932964404224782479367636090912),(94,8818516559115780128904),(96,5192923325413752957197884228796568),(97,6936804533562567213203),(101,17614360242809067532637432951517421589),(102,11601929382714265939000422430406207455094871834653),(104,14942159953224739758086),(114,263407994123709836569747424195309331632810708187529220),(129,1004422578101125288),(132,1000352269977598010409147957277),(133,954862087519273109),(134,71116253667620108876413680918311673876),(135,1139534415212847257),(136,140204713124028),(143,14647106643980540108804),(145,6936816843473492732752789715984390),(146,138550613057660),(147,25994340335139282386731012),(149,824251101054427268),(163,7932928714643804070023),(164,3456787025699210412184038061023333265229160470),(172,314474552489441271389002047513),(180,77078356174456123116920994),(184,77077101642720226835669124),(185,76169411036720840517574803),(187,762609452206730449539865944093),(189,1135044009724805217),(193,140202699489448),(195,779215654804922503),(199,633901773380108960964669579414),(200,5192928284428276736202994618130623),(201,172882219992887137873398128228162129575989),(203,68007870329103000978653317),(204,2576145825245948874594892160344089),(205,1121528813467713696),(206,67405289009711401925705864),(207,5172623587974540044272982874652829),(211,631416522096983577911708770449),(215,5679490681911733447332183637655581),(219,77380587629365827523510485),(241,123709957546129),(244,74961075454363176883257360),(246,614073270296196918405652258838),(247,136354475253845),(248,1107989974287311011),(249,74357940746170613403664532),(250,15436906723),(254,1315079681447600132),(258,15053475467550016503874),(259,828761848849604741),(260,15089945617330784911409),(261,8449437547608159715461),(262,1130522268155822230),(263,1153060607123431581),(268,1324087980348203014),(269,1319609671501783044),(270,123159530766492),(277,37781330218940160975044630),(278,9335137974921779757213),(279,1035923583082487942),(280,4665409825786960047547857780129925),(281,1130507972356915350),(284,314465182133603519358027694100),(285,307041168638461097597651427356),(286,959372835650085017),(290,927853683961716870),(291,311995045965322454789477810225),(294,102266259734690),(297,1387137825576951828),(299,107),(300,1603336999258267693),(301,172882219891467661308025227170367893020711),(302,1026918033095172228),(303,7932969230544956555316),(305,9002839869819446468756),(308,968375087236694163),(309,1139547610023633080),(310,130302598029444),(314,1052357243690982082456530075695),(316,1148538315999994006),(317,77380587633854580723564701),(318,118761551667348),(319,108210667235642776568061984),(320,14905446628856175190060),(322,105016045478050),(323,77380587633871627583520977),(325,77380587570805837959577750),(327,633902378470275652120437309614),(328,7084410015749225414812),(329,77380661434359821083852962),(330,131957436235919),(333,1148557008301646014),(341,2031716),(342,9445854479155769581620),(345,1000352269977598010409617891360),(347,279808000370424893023302664236),(350,950360688592978068),(355,4611978784842451255318),(356,34156213174251582665654304),(357,108210888628097960200814670),(360,9002970478057132163219),(361,77682855991268429306069103),(364,15237582613718174720022),(366,107598382906348208862437427),(369,140752589619407),(375,846777897163456660),(380,9076653869361651949718),(383,7969961819877632319636),(384,1139533865390080096),(386,11363757335096324431892),(387,626472622282310627746024784060),(388,115465624213973144219402310),(391,855785096552431766),(395,6936804533563372576901),(397,101717107875892),(398,9002835366219214913669),(399,7785350257353310781588),(402,972894631258988697),(404,67103315912816914985099409),(408,1148536115432759443),(409,968375085693083783),(410,136901614182452),(411,123709555335328),(414,9002857885867223064628),(415,1121489226686472340),(418,1396149423549374486),(419,923325895078453383),(420,1139536613564719249),(421,314473646274561299195126587417),(422,34155733495845923638968337),(423,1540284404982276118),(424,140200014946457),(425,38388006967746293205008432),(427,19647332230744382502076436),(430,1000348642941646050462498267156),(443,262462633392378466706752110620),(444,1148557009844887648),(445,307041168527758110209454997532),(447,1148541614333493405),(448,1139516821147631763),(450,9408771827179080302737),(451,1139514621251829917),(453,1126006022265544861),(454,139101174472756),(455,1581224),(456,14430101657),(458,3800421130838347137049),(461,1842008532686258180),(463,1135012671898681519),(464,123315045764145495258267714),(471,631424682493866915655531814965),(473,14462814842529937571886),(474,9335183041157442216142),(475,869299743725289634),(476,111234309995293603084910637),(478,51344007483018528566253314883191324734),(482,67102135271651103778979985),(485,1148522920622260386),(486,140200551743650),(490,8302016733900568805522),(493,7748766889280406216847879492583447),(494,13577312604388260847633),(497,1022594089789506730268404990039),(500,8191322748762079862938),(502,21103786620225480697445307646606786604),(509,5192853989889965819905063466623077),(511,1144014372185055295),(512,1148557009912430780),(513,887298196832829572),(514,810733705035423879),(515,950348591616016516),(519,15101272232),(520,1459212463857246212),(521,92368775725188),(523,932333093527847048),(527,9445881516149313994914),(528,1139532766214004893),(531,38385793119740276307787796),(533,140752589545625),(534,140202229817479),(539,8523409190731657134287),(541,1035950524204638342),(542,15237582624166085640230),(543,1013431976446189728),(545,1013428127953821748),(546,117108525670452),(547,1139527816062607517),(549,762659319474267695125717221380),(551,2398315440155648008200),(552,1567320846488993820),(553,2031845),(554,15053020595190753755202),(555,7859177758897701101629),(556,923326993851793540),(557,16711483504),(558,77380661402831324217852123),(559,9335137992517187469517),(561,2576175538829649066693219569819701),(566,127008694296791),(567,9445872508400907755668),(568,2150098842092411620113823582699524),(572,7464206541237490776189141799796780),(573,1148554259522642124),(574,959367338091946117),(576,1974440),(577,1139547610023649464),(580,38388006967746293205286972),(584,74357424237336548663672964),(585,65289632094028340084744325),(600,9445818456959444779215),(601,140204377366732),(603,9408956502805040504967),(614,1121500773102043188),(615,1540282755445891091),(622,9445854496201421283481),(625,9445872475962495828130),(628,118761551593620),(630,628950013370527898150555263133),(631,9002970463762071625876),(632,1130537661385842836),(634,13208364209366274596947),(636,999917329071923353),(638,34156213174254881670037540),(639,12618036868861837647879),(641,999917878962077846),(643,9076770979995400216723),(644,815235655193903188),(645,9076798001593970114695),(649,37934560591878),(665,8276094665860639745236720230613024),(670,11806479219254303629329),(671,42207532655818064186526375102639046791),(677,1013428127954239645),(686,9408979020803176939572),(690,262472305868963647901279993884),(691,8302021207809422663822),(693,307041169597786374370585231388),(694,99516339626118),(703,262472306053458114634320543810),(704,58337681405931764137042065),(705,311992929939422362203222278210),(722,118761551470739),(728,463918594066161671),(729,828746454143238289),(733,309519165997544756919495245870),(738,123709488226454),(739,631405037375556232685008658455),(740,140204377104438),(742,4685968444562810036279),(743,74961702850825617472168085),(746,1603340847749865477),(747,9445872495206566756540),(748,1139511872942481555),(750,10330469431197724491796),(754,702645111263600673),(755,3468379716618840866835),(758,7261734054629727131314445433454662),(759,7261711771709979369298513823121511),(763,65289853400915678606860424),(765,67128589915629615827394634609185783828),(770,1135012671898640540),(771,231),(772,631425893670446078436797104290),(773,1012719580079057849254460727304),(774,1135039063399366828),(775,9408654724793481052317),(776,38386973832963681350451225),(777,1148555905367113890),(785,9445872510601541746907),(786,37480722248663321169739820),(787,34156213124710336557350944),(789,1148557008301613218),(790,1139527814586015897),(791,19647332181191590783664148),(792,1121499673590669476),(793,626470203840308021488094978217),(801,30528513198035832360173588),(803,1153061709319676077),(804,7674714826158011170956),(805,1000352270494138392211066626080),(807,7859159740101682143365),(812,21103786620222760761853058180589027350),(813,96718235024267886302036000),(818,1013423728363749521),(823,21103786620225480697436294949592555564),(824,1153045214564884685),(826,1000352270494138392211066683424),(834,119860593524904),(839,75566940623003356736667826),(843,14905446628856040898589),(846,5192923331761572848959509090705618),(847,881497936505247464562423439365),(850,1387141674538803220),(856,9076811514592278274198),(857,1040435979809628329),(860,123709958062225),(864,9150544413602230616196),(868,14352134411077055889466),(873,77078282130749906077515828),(880,21104029996757999467943174895263260718),(881,631425893781140035533712720034),(883,140754468831420),(885,11363577191111498047513),(887,96725429056282854917668884),(888,794795892785387954768441638944),(889,1080994217999040589),(891,981900731069595794),(893,1400689311288639550),(895,869298643609600052),(898,1153061708313116862),(899,38387564029689350561570836),(900,16711860310),(904,8296391996328619533850687310020612),(907,477901982886599319483235532936),(922,314474552821352054828417941533),(923,9445872508401511735444),(924,1769950938648330244),(926,38386973832963681350492182),(927,1148555358832615535),(928,1823994134176776196),(929,959366236768223379),(930,1540300897656692758),(931,6510963000425403027725480324497428),(932,38388006882169101775986713),(933,38388006967725399397015572),(934,1445717610041311280),(935,1540282755446136851),(936,2435051291319650533380),(937,9334836216703174738065),(938,4169401061503622692881),(939,756683909819277361),(941,3547409),(942,1751958533056086060),(943,1769972931565568044),(944,101717107744820),(945,7674566190327542120583),(947,19647332212727234408218646),(948,11806425167262682431505),(951,3449113),(953,3514649),(954,3547417),(955,7121289988698977542292),(956,11363649242107862032389),(959,115464222261428487545389103),(960,1396163717401862163),(963,3252519),(964,75567014310889463180001434),(965,18135916674775919785852948),(966,1966192),(967,262470492258846274375257702404),(968,1783483730447679532),(969,14499618272979467206722),(970,1819512527466643500),(971,123617277219031559224901678),(972,609138741132487128346504085672),(973,14942340130748496445506),(974,1878068121400131634),(975,1896082519909613618),(977,19647258394216945212899336),(978,37783433354932895636430868),(982,3383607),(983,232759023736076107085114449942),(984,950363987329343654),(987,3547447),(989,29318849450111458238210070),(990,84628386433217747979804692),(991,38388006895679900658098201),(992,140752589594831),(998,3547457),(999,3219805),(1000,1139527817807634585),(1001,3252549),(1002,534855084076622375872529350801),(1003,1837514832556367876),(1005,3252551),(1006,1153045214564884687),(1007,6641530511650326749316),(1008,1153058408100192409),(1009,14610298737421724516418),(1011,9335174029560744943764),(1012,1135012670489198653),(1015,9076757451603191283865),(1016,1000352269977598010409483690016),(1018,3416405),(1019,13208377720165559361615),(1020,13577312605487772336145),(1021,119860794556561),(1022,29319919505397767626555414),(1024,3449175),(1025,132506252386497),(1026,14093884491596093415511),(1028,864795044384989340),(1029,74357239914028594649202823),(1030,435580207154399965940830382033066233430045),(1031,1035908187637710950),(1033,311992929976338370547801489474),(1034,684627416702812184),(1035,5699951367879614256070743099367453),(1039,3514721),(1040,1008886589873487968),(1042,657604719426961424),(1044,3416421),(1045,15200626083974212878353),(1046,3481957),(1049,309521886228302928163606331430),(1051,3449191),(1052,3481959),(1055,13577312605488041173069),(1056,84628017354219986402648089),(1060,3481969),(1061,15089733919008555704326),(1063,309517049491862665987245850668),(1064,9335065928322052685958),(1065,51177427936563469212387987540404125700),(1066,604183654732200676539210301577),(1067,136354073264332),(1068,20771337584984556498834356380100665364),(1069,2150098845719558013830939430526982),(1071,140202431127709),(1072,77380587633871627583520972),(1073,7674638247921580048519),(1074,1867876),(1075,959359089875525766),(1077,1715933587817988144),(1078,125909182669013),(1083,1724940787072729168),(1084,3383655),(1091,702640713217089569),(1092,3456759802611396243640586916833859183545827332),(1094,869299744127860893),(1102,1013431976445845649),(1103,631425893449098665299034153170),(1106,15237506057473787895815),(1113,972878685320454279),(1115,141304224686144),(1116,2535563667321644988465622114730013),(1117,582582189664245382157008212443590100779037),(1124,38387195238940657437827097),(1126,8523224525002509697087),(1127,968375085894385718),(1128,136349710737540),(1133,84122774061188),(1134,959367885968556165),(1136,9076811516241478590662),(1137,1098997070629675155),(1141,1153058408301519029),(1148,9076766459352336187455),(1153,10330559516384881221654),(1154,7969822190145161584772),(1155,136349911621717),(1156,5192923331761572848961158358147282),(1160,9297978754048064987190),(1161,38387896273771052065546287),(1162,1103486374928408733),(1163,77380661308229890432319645),(1167,9335174021314206458072),(1169,138552828133500),(1170,1103486374659940518),(1171,16980549846),(1172,1108009217821393103),(1175,136349240836228),(1176,139102583947432),(1180,14631420108),(1186,117108525670534),(1189,4686036004055584063548),(1191,1153045214095073440),(1192,138546787311701),(1194,21103644608692608973194863281422131204),(1197,123709487726724),(1198,12618036870511105556559),(1199,1720444885033271358),(1200,1540282755446382614),(1202,34156213174253781957345348),(1203,11363577188362450542617),(1205,3383639),(1207,8302007711854148780084),(1208,3416445),(1209,869296994543485073),(1210,14647012062339038109700),(1211,1126023616599310493),(1212,9445872500154771898583),(1213,15237582624166085443646),(1214,26297272838392927807021076),(1215,1445725307562344510),(1216,13245334262553636167702),(1217,136903761657942),(1218,61146779985817524438604509915531132972),(1219,122060220833949),(1220,1396149973036736534),(1221,140204713124076),(1222,1153061709319864533),(1223,140202162692249),(1224,3383679),(1225,1108007568621101203),(1227,38388006751547119590703126),(1228,633883637795502612615481524381),(1229,12416393280),(1230,11806479192865823432752),(1231,15237506057474258165830),(1232,16443154556),(1233,77078356174462170967818414),(1234,127003392000132),(1235,38385793119740276307656724),(1236,8191183131675536392342),(1237,106115691282594),(1238,7969862735735947444360),(1239,1153045214094753952),(1240,14563876948),(1241,14563311640),(1242,14563876960),(1243,307041169597786376019986890780),(1244,136898996650116),(1245,1245208),(1246,15385071001762416197637),(1247,1148557007496159389),(1248,123314603042287727034376258),(1249,136350247157824),(1250,37783433354935644885319712),(1251,26297272838395678129823769),(1252,141295700901952),(1253,9445746394417134698689),(1254,981902929958592674),(1255,11806425149670160539665),(1256,140202833739969),(1257,15237582630763826569278),(1258,140202833805505),(1259,15101255825),(1260,1474612),(1261,12416393268),(1262,14228463700),(1263,1736788),(1264,7261637493191042687327402715832418),(1265,1855536379099480096),(1267,123709488152729),(1268,1148519072331514006),(1269,1490998),(1270,1148519072331612310),(1271,9798992004),(1272,127008023158934),(1273,1720444885033402462),(1274,487342837693925946801428306417017550290976),(1275,1108020213608800409),(1276,115465033918161135642271766),(1277,1099002018432434381),(1278,1720444885033402430),(1279,972894631594852533),(1280,34156213151735781605679149),(1281,999917878961684615),(1282,1121496924677243028),(1283,14093884498192558989367),(1284,114859316620751259287593005),(1285,1835104),(1287,14056991010046415265854),(1288,1080995317645164735),(1289,136903493566660),(1290,9408961008054606405816),(1291,1112492474403037332),(1292,119307481849884),(1293,869296994543542434),(1294,55617266207344130883035289),(1295,7969961814929628725401),(1296,15385134050510213914643),(1297,1148557008301678808),(1299,77380661375804228358594775),(1300,1116976830227316788),(1301,1153060608666992819),(1302,16980549716),(1303,262470492037476332793191841836),(1304,118211795656837),(1305,68008866570379870677942408),(1306,9002857885867424587923),(1307,959370087072440467),(1308,2150175607069896720337864199553028),(1309,968383332164452484),(1310,1884262),(1311,123709689569486),(1312,140204444491936),(1313,936836693155217543),(1314,9408695262688423854230),(1315,37783101291044111051563044),(1316,1153060609606459549),(1317,118207768854673),(1319,14093884491596093440062),(1320,1139529467276443796),(1321,105015844151461),(1322,3416373),(1323,309517653216830649460676886550),(1324,140754468626620),(1325,5030631861841544968928933786747013),(1326,5131999341297973902823682334802054),(1327,21104030014093996422233764457689235500),(1328,38388006967746293205090369),(1329,14563876950),(1330,1103503969195016346),(1331,38387896273771049448300582),(1332,1108004270019068039),(1333,117110270566547),(1334,7748456756011550802067),(1335,13134644792563942072388),(1336,8191340761509778399374),(1337,38387453479834795660148768),(1338,1098995420221563028),(1339,1117010918041362486),(1340,1720506457818898526),(1341,8301994186211859808392),(1342,9039760381214232797353),(1343,950360688727212182),(1344,477902285929783029324777259165),(1345,7674638256168252833927),(1347,38388006967746293205024816),(1348,855785096552194183),(1350,3121509),(1351,1445688469291941908),(1352,1148557009375371469),(1353,123709353992340),(1354,3121463),(1355,38385793119740276106379296),(1356,65288783381671362859958405),(1357,28317776302989068642130713966038496449290116964356),(1358,9002970490149544837144),(1359,38387896201690914952200230),(1360,15385147566807593812028),(1361,3023169),(1362,1139514621721690274),(1363,1387141674270367780),(1364,38387564223370526038982704),(1365,15385147569556372815908),(1366,4237311749177297981555786200275051154778791982),(1368,116558702551137),(1369,96718751551107551914565649),(1371,1459212463857246217),(1372,3514711),(1373,139104865665236),(1374,1098997070629994675),(1375,123709488275639),(1376,9334881264245931221125),(1377,11437553318590417379366),(1378,968378385771675814),(1379,11806479192864682352657),(1380,16913473660),(1381,106115556941876),(1382,1148555359906676919),(1385,14020088513050473668653),(1387,9445602261634255175837),(1388,7969961814928219381896),(1390,1441249191900200992),(1391,9002857885867559002276),(1392,9445881520549575532763),(1393,1139547610023682263),(1394,3547445),(1395,8449437548707872874653),(1396,940927521757171778295085572116),(1398,851279847053607069),(1399,240180014953544966570481205268),(1400,7859159740101682143366),(1401,435582533445409076593525453312685498605600),(1402,139102919516317),(1403,11363577184513824161817),(1404,1265547233580154912),(1406,1098997070629675142),(1407,479138344104290253687573984152316280881156),(1408,869295895434543239),(1410,6510272597),(1411,7969822201690033651857),(1412,16711483492),(1414,1098998720098902164),(1415,1032507282617245916113484423228),(1416,77078356174465470442487970),(1417,10330415389651463372805),(1419,18135842874288826065534996),(1421,1144031964371361887),(1422,75566940623001156706558099),(1427,14020088513050473570349),(1428,113260906021007),(1429,8301863588420205617300),(1430,38388006967749042118574128),(1432,123709488234656),(1433,118761551200325),(1434,19647258394216945212899348),(1435,1441240395807178812),(1440,7674638264415596716168),(1441,14093884496544566927454),(1442,5172633493308612027649046307143830),(1444,1148557009912447198),(1447,9076811514592278274246),(1448,869298643609600157),(1451,465527215438950560121555613528082893783062),(1452,34156213174254881468710950),(1453,38388006967746293205008422),(1457,1117016417277452494),(1458,1153045214162165920),(1460,9445746396066469306528),(1462,14020088513050473963580),(1465,118209647976595),(1467,828762948495523990),(1468,1396149973036507155),(1469,9076811516241478590614),(1470,846777897163235461),(1473,8302021240249378193558),(1476,2576128482599459764189059174686726),(1482,9076626847213997645974),(1483,626473526762809314453939830934),(1484,1612349146651205670),(1485,8523251547150365401238),(1487,77378373727311667563593878),(1489,9408979025199076122786),(1490,972895731106373767),(1491,6494006103054195196039),(1493,1121500773102297223),(1497,9298194926832661831741),(1499,64382089111547529435299997),(1500,140204712845505),(1501,118211795656861),(1502,9002984002601855918237),(1504,1148536666665402575),(1505,9408979024651468054709),(1506,136354408882380),(1507,11363649242107861958661),(1508,13208440776058035019846),(1510,7674638256169058181253),(1515,122060287959175),(1516,14020097521898996146236),(1519,9408965508355497582782),(1520,9150521906049991196817),(1521,136353871487108),(1523,1148557009173881015),(1524,3099395315889445421062),(1528,108211847827261846859669536),(1530,1603340847884836932),(1532,20605184092936967036127233118293770244),(1541,972895727079120967),(1546,1148557009375109293),(1547,9076798001594171441302),(1548,19647332235236435579551764),(1550,9150557956290641444996),(1553,16644120592),(1557,119688342092277903713206338),(1558,136903627808916),(1559,1148536114828992693),(1562,828762948495548566),(1563,1108004270019068111),(1564,7969930297429825085575),(1567,11437445232199360462895),(1569,1013428127954239648),(1570,1612345298024800335),(1573,1148538315999994054),(1574,14020088513050138124341),(1579,255044968012293734397450125334),(1580,12987016787982039916561),(1581,38388006967746293205024828),(1583,9408961008054606430392),(1585,7969822201690503454853),(1588,1139547610023387289),(1590,1914091971422290000),(1591,34155954870289456265691158),(1592,1914091971422060592),(1596,1603411766250586180),(1600,65289927250955564112724121),(1605,972878684850626695),(1610,756691059329900678),(1611,6457112614906776092808),(1612,100616589467780),(1613,9076770979996407218326),(1616,609136019573626447386241253544),(1620,38387896287284599861264464),(1623,1148557009912316094),(1624,15237433991081509568537),(1627,123709488226464),(1629,1035925232349929606),(1632,1603340847884836900),(1634,9445818456959444770976),(1636,1387141674270367764),(1637,1098997070630109317),(1641,10330613566177009647636),(1642,67),(1646,118761551274117),(1647,1013431976446263441),(1649,13208377720165357772847),(1652,14295441541),(1657,1153061708313141438),(1658,1139548160517644476),(1660,2924853),(1662,1148557009912266936),(1664,1544801748974714930),(1665,19647332235249081641074710),(1669,1080994217999245484),(1671,93091900179186579986096153),(1677,115457101809195093984813111),(1678,1139529467276443853),(1679,139102651064525),(1680,12987016787982039588881),(1681,9002857884217955917972),(1682,1130525566757953671),(1683,15101255815),(1685,1013431976446238880),(1691,1153061706366836926),(1694,1013431976446263453),(1695,11437553318590417354774),(1697,93696436884977388666396697),(1698,38387453493361538668937248),(1700,11806353092076257116189),(1701,15369691349),(1703,9076798003793396162710),(1704,7969822190145161576583),(1705,7969822202790015082631),(1706,1153061709319676092),(1709,8302007711856162185364),(1717,96718677692073663508422681),(1720,8523251547150365376678),(1724,119311306506264),(1727,15237433991081979469849),(1731,6789122479188201341073),(1736,959382181498790021),(1741,131957302001805),(1750,1139534415213011092),(1752,13245334269153927553118),(1753,1013406683718885509),(1754,15053020599039514230850),(1756,1153060606586691772),(1758,1153054010859307221),(1762,13134590742771008118852),(1766,8301994206005149507717),(1769,1657386790648406055),(1772,314473646385412920766806753312),(1779,140204712927415),(1780,1585320401457225760),(1781,1116979029519540358),(1782,12876304794493026664514),(1784,210469454010749894714980565017),(1787,15237452002731642806327),(1788,32038674285319895036256262),(1794,999917878961954963),(1795,9076622342514455814294),(1797,119687567288493311217205314),(1801,7969822190145161552008),(1802,14093884498193834369086),(1805,65289853400915678338285701),(1811,8302007711856162185352),(1815,15089914069593136472110),(1816,846764701413228677),(1818,11806353092076257017881),(1820,1112492474403037348),(1821,38387453493357689371549721),(1823,108505778346419773397311553),(1826,1720444884026400827),(1828,15089828501747556081668),(1829,1711436585125765173),(1830,18777495616067495222851165422361100332),(1831,9076653868811761819798),(1832,14093884498193834369118),(1833,1657386792661942317),(1834,1013431976244936864),(1842,1612356293946564646),(1848,1657386791655301168),(1851,69521425837986203972141206),(1857,14093884496544365289527),(1861,11363649248705133256724),(1862,1711436585125814331),(1868,14093884491595489198127),(1869,7305658333200229924999),(1873,1148557008100139191),(1876,106113677393944),(1890,9408979020803646857378),(1899,1603338098971279396),(1903,92369782513692),(1906,13134644792563807584292),(1907,75263934134592488791523476),(1917,105015642783906),(1921,6678405983748827086872),(1923,1932095923027591238),(1924,11363649248705133297709),(1925,855785096552456327),(1927,136349911851093),(1931,8301863596116787011719),(1933,1008906931979452512),(1934,15089819494548301324294),(1940,136351724003460),(1942,633902378470293668715352744098),(1944,138555108794397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x276202dc32f13b1 0xbc44ec405f8402 0x29617a89d880cf 0x276206ac20713b1) (w 0xbcc4ec40e385f2 0x6ae19089d881eb 0x27620f3c37d13b1 0x3f44ec41eb8712)) (q (w 0x7fe17b89d881fb 0x2762100c2ef13b1 0xb6c0834207862e 0x3fe07f89d8820f) (w 0x2762076c0ed13b1 0x3c44ec40e981d2 0x3e607c89d881e3 0x2762109c2ed13b1))) (q (q (w 0x1a544ec4105820a 0x94634d89d8846f 0x276212ac6a113b1 0x80c4ec42b5865a) (w 0xafe16689d88407 0x2762166c2db0739 0xe0c4ec42cf859e 0xbbe16d834085db)) (q (w 0x2762178c2db0685 0xe5c4ec42f38732 0xbde4d089d885eb 0x276217cca4913b1) (w 0x18c44ec431795be 0x7ce0f989d88643 0x2762196cac113b1 0x28144ec432f95da)))) (q (q (q (w 0xd0e5be89d88683 0x27621a8c35113b1 0x2a944ec426384c6 0xe0e5ca89d886fb) (w 0x2762105c20b13b1 0x2dcc4ec438994ee 0xe6642a89d8872f 0x27621cecbc313b1)) (q (w 0x2edc4ec43bb982a 0x11a65d589d88813 0x2762245c6e313b1 0x318c4ec448f9746) (w 0x126661789d8892b 0x276225dcbbb13b1 0x14244ec44c595ce 0xe7e16d839e89b7))) (q (q (w 0x2762284c74313b1 0x36444ec451f9462 0x8f611e89d88a57 0x42a107c20f13b1) (w 0x11f44ec410b85b6 0x15a671c89d888fb 0x20222c4ce0713b1 0x393c4ec459f85b6)) (q (w 0x170e5cb89d88b47 0x27622edcb9b13b1 0x3c0c4ec45e39d8a 0x183e30789d88c3b) (w 0x2762061c0c313b1 0x28744ec4631942e 0x194651a89d88c83 0x2762223c44713b1))))) (q (q (q (q (w 0x17644ec416982d2 0x138e27189d88bb3 0x2762148c2db0521 0x1acc4ec46539a46) (w 0x30616d80c08cbf 0x2762319c63313b1 0xb6c3ef468791d6 0x1a6e51989d88d2b)) (q (w 0x27622d2c5a513b1 0x28dc4ec46a193fe 0x1ace3f789d88d57 0x10122b6c56d13b1) (w 0x4944ec42db85b6 0xaf615e89d8824b 0x276218ec31d13b1 0x1ddc4ec440589da))) (q (q (w 0x1aee50f89d889db 0x276218fc31f13b1 0x2c1c4ec42d185a2 0x69e0d389d88daf) (w 0x276236ccbbd13b1 0x19cc57b438b8716 0x19ce010801f09ca 0x1b8e2e086370595)) (q (w 0x26622bfc4850afd 0x18044984701973e 0xa6a38acac90fce 0x14b456487150322) (w 0x182238ac5f50e26 0x182635685150866 0xa6c38785150321 0x145430481908e3f)))) (q (q (q (w 0x1c3c0088abb0536 0x1c544ab870f0e6e 0xa6e2fc84528323 0xdb458787c50a79) (w 0x182644b8921118e 0x254c72a81d30a42 0xa6c4a38a9308f6 0x130430447158322)) (q (w 0xa6c4a385210e2a 0x1f12304c19112a6 0x227444b89cf161e 0x2484549847b0a42) (w 0x193427e89488e2b 0x194c301464d8c6a 0x193424d80530be2 0x4c0ff843103ee))) (q (q (w 0x1a04346868b07aa 0x16942758afd161a 0x1c541aa836704aa 0x182444e8897054a) (w 0x14844dd80111242 0x251c30b8a9308f6 0x27540c889530536 0x16443ee41918a42)) (q (w 0x1c4c5498ae11272 0x12b451f41918322 0x11ec2ca85b488f7 0x126e296871315c2) (w 0x6ec1528747139d 0x5ac22c45f186ce 0x6a40d28857012e 0xf4c794819f070a)))))) (q (q (q (q (q (w 0x2ca301c0110d5e 0xcbc0ef8283051a 0x18260f088c6851b 0x331423d846d144d) (w 0x16fa2dec58d0b7a 0x253c28a8b6916c6 0x127425481e88c9b 0x194e3568c1683d3)) (q (w 0x1e5a38ac5770879 0x7e4523473786b6 0x337436041f986e2 0x29544b88ae886e3) (w 0xb45a7847a8d83 0x29c4a4473b8a2a 0x29e236858511b2 0x13ac05d8d27101d))) (q (q (w 0x24a4217802d0cee 0x14542e284ad086e 0x163c5bd442f89a2 0x10bc0538938886f) (w 0x10545098948814f 0x27ba217c4d1014e 0x1cec05d844d009a 0x19dc21789f10866)) (q (w 0x12d420a8a9313f6 0x29e2688515014e 0x10be21a8c391935 0x92413082f10461) (w 0x11d4621860d03aa 0x27bc674803314b6 0x178455f8d4b0176 0x284c5498d1f014e)))) (q (q (q (w 0x27ec33b842f0d42 0x145425a841509a2 0x13444fd8677086e 0x3ac0088458814f) (w 0x199c23a423199d2 0x19c45bd86950066 0x8c405386a10b1e 0x13444fd8677085e)) (q (w 0x2a4c28a84b5082a 0x32019c4b50a96 0x1a540c58ccb14ca 0x134428a892916f6) (w 0xec00b400d8066 0x41c2e28503002a 0x19dc33f8ccb0d2a 0xee01984d10a2a))) (q (q (w 0x4a006c00d087d 0x10d428a85c51706 0x161401d8d4e814f 0x169405d85c5002e) (w 0x3e0198515001e 0x19dc3538ccb125d 0x3c69384d10a2a 0x349c28f89ee8077)) (q (w 0x163c01d88e1001a 0x27ba006c515001e 0xcc26885151016 0x29a007c0eb19d2) (w 0x19dc2738403026e 0x33a40758011001e 0x3e01984d10a2a 0x3bc28a8cdd12b5))))) (q (q (q (q (w 0x24ba006c00f001a 0x202c274841d185a 0x134400684eb0cee 0x1502007c5150066) (w 0x5c2c28d4f017e 0x19dc33c8929001e 0x1454019800d09d6 0x136c0b0400d89a2)) (q (w 0x3e24a88b3120a 0x254200bc17908a1 0x1a0c05240338002 0x39c22c403b8cee) (w 0xd9468140a781e6 0x19b41a540bb8582 0x24fa05fc3ab1a06 0x283c62640ef8e12))) (q (q (w 0xc5418782bf0746 0x1afc71f8b990422 0x3992083c6170c6e 0x18dc3d98a671072) (w 0x23f20bcc3ab1586 0x134c37b418b8bf2 0x1ac431423189aa 0x25ac4c889f885e3)) (q (w 0x18e4212899e8807 0x7457f44158aea 0x13fc217c773103e 0x12bc49c44379572) (w 0x15dc31b8402887f 0x1b2c37e8f2c889b 0x23c401888fc88a3 0xb4403b89ee88b3)))) (q (q (q (w 0x366c13382f1015e 0xd9414c840102d2 0xf94246888b06aa 0x28441e6876907c2) (w 0x2d2465782950746 0x6e42fa86991196 0x195447e809d11ce 0x276c0e5800e82d3)) (q (w 0x222c1b289b31142 0x24043b483e11192 0x137c472816907fe 0x239c0dc85f511ea) (w 0x123a007c8fd013a 0x9241258111059a 0xf4c46588fd1346 0x2a440c14169871e))) (q (q (w 0x23f42fa8caf02d2 0x29d20b4c3d31262 0x127466f41838cfa 0x166408142499116) (w 0x24e452e85008207 0x347461b8a690206 0x1a9c28884d11196 0x34478410391fa)) (q (w 0x40e47e810302f6 0x2c220bdc58f11e1 0x27447383ff18b6 0x23f42fa88f50dda) (w 0x273c124865c8497 0x21d443887cd1092 0x16ec01b86dd1142 0x20142be83a3075a))))))) (q (q (q (q (q (q (w 0x23a45a18e450dea 0x40c477809d11ce 0x23d431b86bf0a46 0xde12588fd0bea) (w 0x21ec4b88bd91611 0x36f201bc8fd006e 0x23ea124c8fd0e4e 0x16da01bc0370902)) (q (w 0x238c0e486d907aa 0x115c3f48367161a 0x239c34988cb006e 0x1b5447e8523013a) (w 0x16d422e847a806f 0x1c4c35185f50492 0x23f401b89010a46 0x92623d85b4806f))) (q (q (w 0xdc564871d123e 0xa4a01bc8fd0a46 0x1a4c38588cb0d46 0x23f401b88f10062) (w 0x1a5c14e80b88497 0x1e6c33a836906b2 0x1f0c40c85af093e 0x2a3c32540b98372)) (q (w 0x13343cd80d306ca 0x19b433583a312ba 0x100c5a186f90226 0x151c05c896b1322) (w 0x17f447d86370aae 0x23a447b88c911ca 0x40c47785f511ea 0x23f404e88e70372)))) (q (q (q (w 0x21c040888a8173 0x2e4450809d11ce 0x17f447d86371636 0x40c47e85f511ea) (w 0x92c480803711e2 0x220c3e6800e8103 0x23bc2fa88f5149e 0x40c58d89010062)) (q (w 0x2041ff803711e2 0x23f404e88e70496 0x18b2007c8fd08b6 0xc400788b51196) (w 0x20647e803711e2 0x2282125c6a31621 0x23d447280811192 0x23bc04e88e70bea))) (q (q (w 0xc412589010206 0x23f4349803711e2 0x5f40d140819196 0x71464c80971486) (w 0x11bc043888b0ff6 0x149c66e8afd036e 0x17d447a86550c6e 0x2c6c480809d11ce)) (q (w 0xc400788b50496 0x23f404088cb0d26 0x116c01b88f10206 0x2343b141a391fa) (w 0x1ac0e287fb078a 0x108464c80871116 0x18dc58d809d11ce 0x23ec2938afd19ba))))) (q (q (q (q (w 0x23d404081a30e36 0x92c48081030bea 0x23c4018800f116a 0x23f44658693006e) (w 0x1d5c22480ae801f 0x1a1431b8a73092e 0xffc6858d9b04c2 0x1b9c2eb8db91202)) (q (w 0x56c17782130222 0x188c23d85bf035a 0x1a4c135871d0fce 0x27447385f511ea) (w 0x149c32a800f0ade 0x1b5a01bc18b11fa 0xd9444589db01fa 0x1f3445a8d490ed2))) (q (q (w 0x293c45088830c5a 0x23d446583ab1192 0x23bc04e88e70bea 0x149c007856f0206) (w 0xdc47888e511fa 0x205c0d7846e8103 0x179408e8c6f0a8e 0xab410788a1116a)) (q (w 0x23bc04e88e709be 0x23d429386550206 0xdc47888e50bea 0x23f404089010e16) (w 0x167c14889a2806f 0x444323846f01ee 0x1c2c67e803705de 0x2742fa80811202)))) (q (q (q (w 0xde47e85270caa 0x40c05c81691201 0x20645a800f0ade 0x8441f387150f85) (w 0x6540e5830f0eae 0x1c2c0958d531202 0x1f8419580fb10ce 0x6e41b280811142)) (q (w 0x23bc04e88e7116a 0x23d4293800f0206 0x2be01b88fd0bea 0x209c325869f0e81) (w 0x2e22088c7c30ed6 0x264438a86f91c8a 0x170431b8a010222 0x326418c4111837e))) (q (q (w 0x9ec6858229157a 0x1c2c228898b0c8e 0x179c08889010d96 0x3dc02088a1037e) (w 0x3140578cdd15fa 0x1a4c47488cb11ee 0x40c477809d11ce 0x3c2b785f511ea)) (q (w 0x62c47985270caa 0x23f401b86a905f6 0x1d4c1e7853e815f 0x222c64c806b038a) (w 0x2040438cdd15fa 0x27447386931196 0x40c2d3800f0ade 0x11bc38589010c6e)))))) (q (q (q (q (q (w 0x19542938037015e 0x20647e85f511ea 0x58c46e806f0921 0x204450832b0262) (w 0x1aa429385f5015e 0x2282037c8fd006e 0x240445a86b30172 0x1bc0d5848b088e)) (q (w 0x62c007856f1196 0x1be47e80370d52 0x10ec26a802d080d 0x72434282db1a3a) (w 0x40c2fa88cb05c6 0x149c38e85bf001e 0x6ac311847b11fa 0x9ac38e87e718d2))) (q (q (w 0x62c01b806f11e2 0x116c32a88fd0d26 0x5dc091402d91fa 0x2b944008cc905ca) (w 0x2a7c441887d042e 0x24041ff86bf12be 0x40c47784df11ee 0x17d447a800f0ade)) (q (w 0x23f404e88e706ce 0x2394160802d11fe 0xdc1d78c5e806f 0x52c3f082ad11ca) (w 0x148c04e88e70d26 0x23f4016803111e2 0x239c3a48900806f 0x23f4007856f013a)))) (q (q (q (w 0x228408188ef11ca 0x165401688ff006e 0xb401888f1001e 0x1654007403791fa) (w 0xb447e803111e2 0x2404244845a80df 0xdc343836700de 0x239c2fa88f511e6)) (q (w 0x23fc007856f013a 0xb401888f10a46 0x2cca01bc18b11fa 0x148c2448a6f08ae) (w 0x27cc43d882911f6 0x2404393809d05a6 0xc447880370e26 0xb447f800f0ade))) (q (q (w 0x3e47e85f511ea 0x3e007818b11e5 0x23f443c898313c1 0x5141d18b430cd2) (w 0x1bb431b86f907fe 0x135c4bb402d91de 0xeb474c40378da2 0x2062c788ee80df)) (q (w 0x21e1d185ef07fd 0x1b942dc8355166d 0x1bd447f86bd0e3a 0x27447386371c2a) (w 0x210c4c8884d0f9a 0x1bb44218879010e 0x239c35385170c6e 0xa743304087813a))))) (q (q (q (q (w 0xa940dd8038815f 0x66c44e88fb1116 0x27447385f50a5a 0x2e61b289a68073) (w 0x239a02ec0a100b9 0x110459840a1871e 0x3254099815f13ce 0x40e69381db0a3a)) (q (w 0x1a4446585a10495 0x1417341118062 0xb040bc83bd042e 0x137413788e507fe) (w 0x23dc1aa86df070e 0x1a440a588e91196 0x240431b8a010062 0x27447385f511ea))) (q (q (w 0x62c479800f11da 0x83435b86e4800b 0x325421a81370666 0x62c6cd80050312) (w 0x23ec348851d09e6 0x23f408880310bfa 0xcca002c10311e2 0x147428384130d6e)) (q (w 0x21e441541238d4e 0x1f545e4888b0eae 0x23c428e88cb0846 0x18dc0c588f30206) (w 0x4ac091828a8257 0x1474002813300f6 0x27447385f511ea 0x240401885fd11f6)))) (q (q (q (w 0x40c47888fd0222 0x144ed86ba800b 0x160ba8edf0a3a 0xc62c685151a79) (w 0x11b422e871311f9 0x12042c6803108f6 0x44447840318d5a 0x28ba018c8fd0062)) (q (w 0x15cc2bc883f0772 0xb4424827f1c8a 0x20743e688791322 0x23a447b88231032) (w 0x18dc0c588f30b82 0x16a40578a2e805b 0x39342d7407b8af2 0xee4722807b00de))) (q (q (w 0x21e441c884310fe 0xb42a1854f13ea 0x23b447488f71052 0x62c47985c1001e) (w 0x20d44fa402d8c6e 0x170431b802d1036 0x23dc47e85f511ea 0x13cc0c588f311d2)) (q (w 0xc4480848111f6 0xb6050800f11da 0x282037c6cf0715 0x14450802d037e) (w 0x23d40438478805b 0x23f447485f5046e 0x3a340bd889d0eae 0x23b45698549189a)))))))) (q (q (q (q (q (q (q (w 0xb44788515001e 0x23cc30b838f11ce 0x1afc24088fb0316 0xe203dc0311202) (w 0x23d44728e510ade 0x23f416985f51d06 0x21a44c881c9135e 0x23ec00288a100f6)) (q (w 0x239c01688f10902 0x240447f86bf071e 0x7244d740058062 0xb447880050e3a) (w 0x31e4374400591fa 0x2162016c6bd0cd2 0x222c3ab88e50376 0x72478e889d0072))) (q (q (w 0x15f42ad842908aa 0x126c4808a610af6 0x23d447488f70ade 0x23f404e88e70bea) (w 0x23cc24088fb081e 0x1447780330316 0x213a018c00f11da 0xa74151803986b6)) (q (w 0x38fc59684890fee 0x240203dc0330c2e 0x23dc018807b0936 0x23d40c588f311d2) (w 0x23f404e88e70bea 0x14477800f11da 0x41a018c48111f6 0x21e19586a90262)))) (q (q (q (w 0xffc67186e118b5 0x1ec2ad808711ca 0x76c52089011c7e 0x120447d80311142) (w 0x27447a88e70b82 0x23a447b88fd0bea 0x23bc019818b11e6 0x116400788ed000a)) (q (w 0x1600780051262 0x23b4018c55f0065 0x1ee00288b5001e 0x22d4007855f11d9) (w 0x1ec0404087800a 0x1c74571847b0b6a 0x23bc28d808711fe 0x3c10e407b80f6))) (q (q (w 0x922002c07b000a 0x14542c6870f1446 0x1ee23d89ca801f 0x272002c00511f9) (w 0x25e403d40818c02 0x11ea03dc7250a2a 0x14bc39285bf00ca 0x204458408783ca)) (q (w 0x20455d4087810e 0x17fc319407b80f6 0xe342eb841b000a 0x20603d85210e4a) (w 0x27639287c100f5 0x286290886d0181 0x188c23d81d50b7d 0x200c29086990e4a))))) (q (q (q (q (w 0x52c392809d0142 0x1ee040807b010e 0x12040c2a70009 0xcec00240878672) (w 0x9b436686e8813b 0x2ac25e8059012a 0xe6c3eb40958166 0x174c2e880210c32)) (q (w 0x2ae6d88bc88143 0x4dc2798a631405 0x3066cd8184815f 0xcbc328833d125d) (w 0x237c2d18c350cee 0x40e18d8f0b057e 0x81c18e8a7d065d 0x237c0818f2901fe))) (q (q (w 0x197c00241038636 0x44618d8004820f 0x12091c2250009 0x1854164412b8c02) (w 0x5a643b86f482b7 0x120bbc0db162d 0x8f400241798bfe 0x626101800482f7)) (q (w 0x120c5cacb0401 0x1b4002405f80be 0x73409b8d5080db 0x68e11380048337) (w 0x141eb808504bd 0x4dc49741af81de 0x8fc0024137825a 0x80e1108004836f)))) (q (q (q (w 0x255c109c559118d 0x8862768004843b 0x896002823d1265 0x16c0f28b2b0009) (w 0x8a650d8004844f 0x494565817b1561 0xfe20bdc225071a 0x52c75489ab0452)) (q (w 0x440f381eb00b6 0x4940bd85510442 0x16e1108227071a 0x5ee11083ef067d) (w 0x24d4028c94d00a1 0x16c0bd81af047a 0x17fc3c6405b800a 0x1804028417b800a))) (q (q (w 0x3f44ee8005035e 0x213a028c00500b6 0x29744e6405b884a 0x6be21a84d11a3e) (w 0x262205bc025016d 0x17d449e41e78df6 0xc4410f832e83d7 0x7c618d82bf03e2)) (q (w 0x183c045802f192d 0x4ec1a08263102a 0x11a426683110c3a 0x1abc15f82370356) (w 0x22142f288b107a6 0x6b40dc81c106a2 0x148466e42218022 0x89e23e8004844b)))))) (q (q (q (q (q (w 0x1c4c67980470f31 0x1abc15f88b10356 0x2852114c3d3115e 0x328211ec2550356) (w 0x8fe15f833d0c0a 0x8a4453823d1161 0x88445581451152 0x168c73b83188453)) (q (w 0xafc2ca83d30452 0x88445586af035a 0xc6c4f6422186a2 0x81a114c2bf000a) (w 0xf4c478831b03e2 0x8f635788c11e36 0xc6c0f8820713dd 0x4ec00283d30d5e))) (q (q (w 0x8fa0f8c2290282 0x231c11b81ab008e 0x231435783d7117a 0x4ec00c8227117e) (w 0xf4c6f381450282 0x6c4114823d03e2 0x41a023c221037e 0x62023c04707a6)) (q (w 0x3c5a00cc8210372 0x27ba083c761035a 0x225a0d5c0f901d2 0x14c446381b50b66) (w 0x4c408381ab1ab6 0x19dc13141078ec2 0x2a240278efb062a 0xec07141ab857e)))) (q (q (q (w 0x24bc06a802f1df6 0x1a6c18f8a6d0356 0x443b081311dce 0x2302083c1070162) (w 0x1904443888f036a 0x1cc017803b0b12 0x1d840d680f902ba 0xee09881070022)) (q (w 0xc7c0d58a6d1041 0x443b080b102ba 0x8dc35481f280e7 0x223c3b085b283e3) (w 0xec03988c1036a 0x7ce08381ad0262 0x24cc180855f0249 0x51e0a38004824b))) (q (q (w 0x3f40748019024a 0xafc03988c103e6 0x4c40838761035a 0x286464540738076) (w 0x2c407488870032 0x6e401d81070ec2 0xbec03f80048033 0x1cc00c81c10372)) (q (w 0x1d846c3407f8ec2 0x6ac53688248163 0x57418f807f0162 0x6b403981c10032) (w 0xec09880110ec2 0xee15f81468033 0x4c0be84bd0ec5 0xc3402786650342))))) (q (q (q (q (w 0x25c340867f12ee 0x3bec0c380048027 0xd0c0cb817e809f 0x6fc44740738116) (w 0x704455407f910a 0x294c5d340b18376 0xcbc04688210642 0x3bec1e480ff01da)) (q (w 0x13340f883150706 0xafc46b89430d52 0x2e9c12e8320820f 0xcbc262808d030e) (w 0xe0c77d80ff0c3a 0x1aa426681f1062a 0x41c0df80111162 0x1fc0ba81ad057e))) (q (q (w 0xc42083c0190162 0x3bec197802f192e 0x98c07a80a50116 0x205411b86a9005f) (w 0xafc00888b10c3a 0x3fc017412582ea 0x250c78d82370d52 0x4ec09281bf11ae)) (q (w 0x2c403f81070282 0xbe00c81ad057e 0xae04d84c10055 0xa0c01589b91e51) (w 0x2b203fc13b0282 0x3fc105808b0732 0x25dc79480590206 0x24943d8867f0d52)))) (q (q (q (w 0xf3c04d807f0622 0x3fc039407f857e 0x4ec0a0832f13de 0xbc0d6807f0022) (w 0x205418e800480e7 0x8dc0a0813b0c3a 0x1fe0ba80191162 0x8445ad85fd1129)) (q (w 0x2b2477d83550622 0xcb406a833d1122 0x224c00580ff0416 0x17d411b86a9104a) (w 0x225c44d81410276 0xafc039807f0376 0x88c002400b808e 0x3fc0768825008f))) (q (q (w 0x225c35481f1062a 0x1ce00582bf0376 0x7c418a80470c39 0xafc03988b10d52) (w 0x1ce00581750032 0x3fc03fc04713dd 0x1aa40f8831501da 0x24ba058c00b057e)) (q (w 0x3bec19780d50186 0x24ba061c8df079e 0x8bc65d8a6d0056 0x176c18781030d02) (w 0xae2b680c301c6 0x2a24009828d0c61 0x16402780e3061e 0x237c01580970ace))))))) (q (q (q (q (q (q (w 0xbc00580730162 0x6c4458400b835a 0x3c2c0024013918e 0xbe02f83168057) (w 0x64005812b0025 0x167449c400b8222 0xcd400240198b2e 0x16616b8380809f)) (q (w 0x2d92039c1c5068d 0x95436c40b18a42 0x3b628a85bc8187 0x244a081c719122d) (w 0xff43c741078c8a 0x9e1fe8026824b 0x69a0a3c1c515e1 0xd9c3604015802a))) (q (q (w 0x5fe2cd819e82fb 0x1c5a0c3c6bf0efd 0x12a41a6419783a2 0x68634c869c833f) (w 0x2bba0d3c6991211 0x36433941ab837e 0x746157800481b3 0x120f8c2b10009)) (q (w 0xaec00241f38572 0x82e1918004840f 0x12110c2b50009 0x8d400242238552) (w 0x20e0418004844f 0x12042c0850009 0x1d4002407980f2 0x1a6034800480eb)))) (q (q (q (w 0x12038c0710009 0x87c0024229864e 0x1603e8004843f 0xc3a03ec3b71501) (w 0x87c5a8422f8416 0xefc467830f07e2 0x8d617d820b028a 0x35c0a9801f05d1)) (q (w 0x8de0f9823482a7 0x231c00980d30f15 0x182a11ec3671162 0x214a11fc3a915f2) (w 0x55c021801f0dde 0x9bc06d890305d6 0xe4c1c382f31242 0x1f3446f894d06aa))) (q (q (w 0x10e4838ae50eea 0xfca124c6071291 0x20ec184424b8442 0x11c640425d9102) (w 0x4e40b18deb086a 0x97e11480850a3a 0x1fc20afc08502bd 0x2e941b84267951e)) (q (w 0x9b6268850f14a2 0xd623980350bbd 0x62e11084450315 0x384c0b2813513dd) (w 0x87c046807c826b 0x1f60f981b7016a 0xba213dc0eb13dd 0x312a141c0c9058a))))) (q (q (q (q (w 0x236a0b8ccdd02e2 0x21c0cd428b825e 0x293c605897a810f 0x386c09a419b9322) (w 0xa360898d3e826b 0x27b44f482d500fd 0x5b404f89ee80ff 0x27e0d281a902d6)) (q (w 0x2824725875f0765 0xd7c35242918c2e 0xc0648852854f 0xaa62c584b08007) (w 0xa4a156c07b1231 0x163400886ad13ee 0xabe0e8824c8527 0xac603285931271))) (q (q (w 0x24e215ac5210b71 0x2c415a85910b0e 0x1b403c89ee8573 0xee088803a8577) (w 0x94408882f5005d 0x8261048454805f 0x2cc04780991271 0x88c12640999506)) (q (w 0x744040860e8167 0xb361e381c707e2 0x261201ec20b0079 0xb462a285550db6) (w 0x24e2169c1d91531 0x4cc0af8279014e 0x14740088391085a 0x70c0af40a78386)))) (q (q (q (w 0xb5615287f884f3 0x153c014821b0895 0x8440db421b89ca 0xb6e23d8b3085af) (w 0x142a16bc1f705ad 0x804346856d086a 0x10346e242e380ce 0xbc6297896e85df)) (q (w 0x6de1858285036d 0x7cc5e6809913dd 0xbd625c843e850b 0x7cc2c04285850a) (w 0x2b2c11082cc8603 0xa4e3878292859b 0x4a60b381290575 0x2692167c2cf00cd))) (q (q (w 0x2d2184c071000a 0xc2e0e2808d03e2 0x68c03481431d35 0x28ec28540698872) (w 0x14020d1c01113de 0x1ab468f8019035e 0x66287801109a2 0x27ba168c84905a1)) (q (w 0x9941db430d81f6 0x7cc03e8301016a 0x63e008818e80fb 0x8ee173823b05d1) (w 0xb22132c2c306ad 0x181c5a242e78c7a 0x168436586b5038a 0xb52174c3d3028a)))))) (q (q (q (q (q (w 0x225c18cc7691546 0x1684566863505d2 0xc6e09589590d96 0x86c27285cb0f3d) (w 0x132c16282830d92 0x18404481270eb2 0x1bac37780a90046 0x1d6c3fa81571206)) (q (w 0x121c3e6877515ca 0x213442288470b06 0xa9425482d50c4e 0xba45ef88970c6a) (w 0x95c0ba86d50b42 0x1b2c49684f305f6 0x6fc06d812b12b2 0x153c2a1831b0746))) (q (q (w 0x8e095825f1162 0x3514539849f0411 0x82463887c880c3 0x2262bc85a915e6) (w 0x99411c819300c1 0x18dc0c7894880c3 0x212433186610c2a 0x16a457982090f92)) (q (w 0x1cc40a280610af2 0xf5c132812b125a 0x95c2a785430b4e 0x6fc06d80230dda) (w 0x1e6c30a82e68153 0x1f34021864b0dce 0x24b40df85af1046 0x3a2c1a489468087)))) (q (q (q (w 0x1f141948a55178a 0x28bc44b864b049e 0x95c24f84a90f36 0x1bc2093c011125a) (w 0x10c2bc8af30412 0x4ac4968731024e 0xf5c05483a7075a 0x95c2a785430b4e)) (q (w 0x6fc06d80230dda 0x4ac12f88b08047 0x2b62011c78d0046 0x2b7405a40438386) (w 0x71425c808f0f9a 0x16bc61188971046 0x5b405940a98eaa 0x23c1858185016a))) (q (q (w 0x308c44b81c50972 0x215c05484850632 0x2a60088477093e 0x25d452a87f501b1) (w 0xacc0d5823f0f8a 0x1e6c3f18209145e 0x9942a785431b6a 0x6fc6f8836301b6)) (q (w 0x2bd405440b38582 0xb046f883550166 0x25d2054c94d037e 0x1fd40ab890301b2) (w 0x2134422877515ca 0xd8c1ec87910cc2 0xe941d481bf01b6 0x7c3218624816b))))) (q (q (q (q (w 0x394c32e81570042 0x46442487730e82 0x99c3d387a9022a 0xb0405a896702ee) (w 0xe941d481bf01b6 0x1e6c7178266803f 0x18d400f849f1382 0xe8c1d485a117be)) (q (w 0x25644a686cb0152 0x1b5406d81bf0256 0xb0466a854f0a86 0x29c458401f93d6) (w 0x8c00f812b12b2 0x9940448060803f 0x182010c54f0a86 0x153c2a180b30af2))) (q (q (w 0x243c1d581bf01b6 0x22666a812b129a 0x184010857907d9 0x153c2a1870704ca) (w 0x292c44b40218756 0x12454b40618632 0x36d4717839b1a06 0x384030863f0c7a)) (q (w 0x253401080c5019e 0x37aa010c3ab0582 0xe44525885700e6 0x840e0889715ea) (w 0x224095890f1162 0x1e340118cd5003e 0x1f3457286ee803f 0x7e0bc801e8043)))) (q (q (q (w 0x2b944818bc712e9 0x8e06d82c10eea 0x7c49a801912b1 0x44c2b781e68033) (w 0x1af41068d250756 0x238c0d38a3b121e 0x143c66e8afd04da 0x1cc400884d108a6)) (q (w 0x24d40bc80190dda 0x7c51685a707ae 0x6bc60e40198256 0x143c68f8ccb178a) (w 0x28b4008801f89a2 0x231c024c553126a 0x215a00cc12b0032 0x2f040b8837104fa))) (q (q (w 0x44268850f096e 0x231c2a8893512b2 0x18600c89570ab2 0x265c0ac80d712a9) (w 0x6fc1b383ab134e 0x143c07b82788113 0x2e9453589ee814f 0x29c4588089121e)) (q (w 0x1842878cdd17c6 0x231c2aa892d129a 0x154449a84d10ab2 0x2522030c01912ae) (w 0x16844f889590912 0x251c4c38be30ade 0x254c229850f19ba 0xd9c49a88c700c2))))))))) (q (q (q (q (q (q (q (q (w 0x644ab85510ab2 0xa8c0128a9a8033 0x30fc5538305074a 0x1edc5728d6b07ce) (w 0x9616083670f9a 0x16da00cc12b0031 0x25fc1f0406188f6 0x29e00689348113)) (q (w 0x163c0e48af500c1 0x145409580191286 0x18609580191286 0x250c0e484bf1661) (w 0x1932054c12b0032 0x1cbc00c89430392 0xf5c09580610152 0x72416d40618dda))) (q (q (w 0x1844ac8037806e 0x18600c812b1286 0x135c358867f12ed 0x25e415489388153) (w 0x29a059c72108be 0x33e4ab80b58abe 0x1842c788c70166 0x145409580191286)) (q (w 0x2ce09580191286 0x4c55f80b9121d 0x2e646388b101a6 0x2f2401f8035128d) (w 0x27344a48419000a 0xbac0fb84331476 0x1f0c3e2887914aa 0xb6c0e98897139e)))) (q (q (q (w 0x1ac4211867b0d16 0x51470285030a0a 0x42c4d3890f0d6a 0x34c00983650172) (w 0x442c788c71162 0x254c00c894300c2 0x250c28a812b0166 0x33a01ac12b0032)) (q (w 0x250c01a8959001e 0x4ac03088c70032 0x44c09c81ec801f 0x37c6d68934806b) (w 0x73c16d403f818a 0x269c48786b50d62 0x225a059c51906ca 0x6b40da85b70982))) (q (q (w 0x163c05380350166 0x146403088c7007e 0x640958943001e 0x642c78942806b) (w 0x130c44b403f8256 0x1cd40d681b50b6e 0x253401f84f9121e 0x644a1800f0a32)) (q (w 0xd44ab855f126a 0xfe0958061118e 0x16e448781ad0e69 0xfc397858f09f2) (w 0xd44ab855f126a 0x231c4a683d70dda 0x250c007851900c2 0x24d201ac0190256))))) (q (q (q (q (w 0xa4c4ab855f131e 0x231c007803512b2 0x64095894300c2 0x6631b8168801f) (w 0xefc0a281c70e01 0x12c12e40358022 0x2b9411d403f887a 0x16bc6a288230762)) (q (w 0x94c435404b8582 0x1dc2030c61f164e 0x1e2c0a8835f05a2 0x71c1e183f6814f) (w 0x26ac5e2809e8167 0x26c02c824c8173 0x4434c801e80b3 0x304374401f8256))) (q (q (w 0x306367816d122a 0x8c41e86e30491 0x16ac2bc8c2b0fb6 0x153c496894d09e6) (w 0x1f8a067c94712a6 0x16bc31e88230046 0x162011c0db0096 0x7cc5f081e90616)) (q (w 0x127425488971846 0x2e2025c011038e 0x5ac0c2808f011a 0x308c1428009027a) (w 0x12c01181bd112e 0x25340e38af5019e 0x153c2a186d5125a 0x24842a988c70726)))) (q (q (q (w 0x251c4a18953001e 0x26a415740098022 0xefc0a282350182 0x82c1c9856f038e) (w 0xf6c4a440238022 0x21e44c886071206 0x16bc41188190eea 0x1661058953126a)) (q (w 0x225c61181dd00f9 0x254c02c849d0952 0x225a02cc0110416 0x1640d681bd046e) (w 0xe4c004890f0046 0x250c49a8553118e 0xfa004c00f1242 0x207c363861b04e6))) (q (q (w 0xb243138d451032 0x8e31b85af1bb2 0x7c458829b0011 0x2cc11640098256) (w 0x22dc10380110726 0x24d42a988c70012 0x4ac4908943003e 0x2ee44ac4009801e)) (q (w 0x4ac00789210012 0x15444c389348013 0xfe2b78559118e 0xd6487820b0069) (w 0x2c9c4f9866f12bd 0x206c40c89711322 0x264453c40598d7e 0x26c1018869052e)))))) (q (q (q (q (q (w 0xd545a8888d17b2 0x440f98069028e 0x1a4231894880d3 0x348444b8453128e) (w 0x2534007892100b2 0x24d42a28555125a 0x254c2ac88c70aa2 0x3c490803f006a)) (q (w 0x1cb44ab8559118e 0x4ac4a180091162 0x1d40cb40358dda 0x440e3864f0116) (w 0x1662878cdc807f 0x231a01ac1790069 0x154449a855900b2 0x4ac4a1800912ae))) (q (q (w 0x27bc02a865280b3 0xf1c19881c717c6 0xd44ac80590b42 0x154449a8559118e) (w 0x24844a1800912ae 0x231a004c12b001e 0x248403d8957016a 0x1e9201ac009001e)) (q (w 0x2f8c4878e3106aa 0xb6c12280a907d2 0x14546938cb71a56 0x24d406d81e10d7e) (w 0x1ec4ab89470c2e 0xa6c4a9800f1242 0x22c44ac8035001a 0xd6004858f0012)))) (q (q (q (w 0x157c49a850d13a9 0x248403d8957118e 0xf202ac009001e 0x784076403d8022) (w 0x248401a871900aa 0x297a01ac009001e 0x157c30440558c7e 0x145425f89350b7e)) (q (w 0x1cac03d8957001a 0x240078921006a 0x21c13d40098256 0x13446bc8a9d1996) (w 0x52c2798935145a 0x16628e8008806b 0x10c17f806d1bd5 0xd42a988c700b2))) (q (q (w 0x3c49080091336 0xaea01ac9571286 0x266c0b38161025a 0x764021c009001e) (w 0x24d44638d7901ee 0x250c01a85510ab2 0x2484004814b09e6 0x373413d4035801e)) (q (w 0x354202cc519010e 0x231c0798deb026e 0x10c02c89350abe 0x255c0f285191336) (w 0x24840048035021e 0xd72004c12b001e 0x29543d6887904ea 0xb043b6876b0ee2))))) (q (q (q (q (w 0xd6008824c801f 0x2b5a021c0111355 0x4430940598022 0x1d6008832e80d3) (w 0x2d4203ec0110dfd 0x441e540878022 0x2a6008837c811b 0x2142059c01112e5)) (q (w 0x442ae40b58022 0x30600884088173 0x178a067c0110b85 0x4477d40d98022) (w 0x386008860e81bf 0x138a076c0110789 0x443a940f38022 0x43e008862c8217))) (q (q (w 0x18aa08ac01109dd 0x4408141198022 0x49e008841e8207 0xb3204fc011013d) (w 0x440db412d8022 0x4de4bb89388023 0xaea09cc04307e9 0x39e0b2816101ce)) (q (w 0x1640e381d10271 0x34c00788408273 0x54434f8e48801f 0x82c1f1876b104e) (w 0x1e6c22a800f121e 0x6cc06985570a8e 0x24fc2bb894d125a 0x2592007c5c10012)))) (q (q (q (w 0x15ac4db846b08ce 0x8441df822e827b 0x1d145cc890f0226 0x1e7440088370582) (w 0x14e4402887b10fa 0x24fc4ac86370d8a 0x4f20a3c5c10012 0xcc4a6892d001e)) (q (w 0x1ec4a18009127e 0x3e2e0863712ae 0x9743358ab912b9 0x55e2bb84250156) (w 0x250c0ab8147001d 0x24fc4ac895700f6 0x252422989470012 0x3e49088b10c0e))) (q (q (w 0x20a4510869f0735 0x10a42d689c10eea 0x1704654888310f6 0x24b44a48b430156) (w 0x15142bb86bf129a 0x185c004893f12b2 0x254c22989470c0e 0x229410c85ea828f)) (q (w 0x1e1c556886910f2 0x9dc4e941598fc6 0xa7c23c8b591086 0x1afc0ac82430482) (w 0x5962a4855b0c6e 0x2b941538061145d 0xd4a030caad10ea 0xdcc0308b5b04e2))))))) (q (q (q (q (q (q (w 0x18dc35f856501a6 0x11944b241698c2e 0xe8c00c416d88ce 0x82c44b84ab0602) (w 0x41c043890f02ca 0x157c03088c704de 0x1e4c0b487ed01b6 0x2449f894d125a)) (q (w 0x185c2e0816d0d7e 0x2aa030c9590c6e 0x59635f84250afa 0x21ec41482dd0f39) (w 0x15ec29c88050912 0x185c2e0816500c2 0x2449f829b128e 0x9244ac86bf1242))) (q (q (w 0x254c00788b1028e 0x1866f68562801f 0x1820a3c46b02d9 0x5a601985370aee) (w 0x6e41b280d30bf5 0x51c09e879b00c2 0x5c3e787ec80c3 0x38d41ef81bb0956)) (q (w 0xeb414e827f1ba6 0x21241618b991bf2 0x10a43e6879d106e 0x220c43d887d10fe) (w 0x1b1429c88050156 0xcc0b4819900c2 0x18dc2e081471402 0x9743358f06802f)))) (q (q (q (w 0x5c212857d0156 0x181c4a48453128e 0x2449f894d125a 0x56200bc9591162) (w 0x18dc2e08805028e 0x24fc4a6892d1292 0x264430b86bf0012 0x181c4ac8bd910d2)) (q (w 0x1edc4c88d43030e 0x2f6443a88690f9a 0x25641b38453128e 0x5c4588009127e) (w 0xaaa030c953001e 0x27cc43d897116da 0x1afc030863d0afa 0x254c007801706ce))) (q (q (w 0x3e004893f12b2 0x15dc4a185210d71 0xa409240178ade 0x474160814880c3) (w 0x52633c84f08157 0x32c46bf82770521 0x21144218ae512e2 0xf44634159909a)) (q (w 0xdbc3d680aa807b 0x6cc3de8b170ed6 0x1ec463894301a6 0x25344ab8abb137e) (w 0x47416089210dda 0x29a055c009127e 0x16ac2d484551096 0x15542a2811d0aea))))) (q (q (q (q (w 0xd7c15b40a78b62 0x16b4335865d0f4a 0x1dcc55c815109f6 0x185c08e8159021a) (w 0x7e405385550a8a 0x115431c8964814f 0x32442585131382 0x15142aa85b1014e)) (q (w 0xae2053c5c10c2e 0x4364a187191386 0x24b42298947014e 0x24843768953129a) (w 0x2449f82490156 0x11ea053c8b1001e 0x33cc4e8829514e2 0xf1c0f087190b2a))) (q (q (w 0x15442af8943118e 0x178449080a7126a 0x22c400782490156 0x12a43248896814f) (w 0x185423981b30592 0x15bc31a82950512 0x218414388c71286 0x2f9c147898d08a6)) (q (w 0x1b2c4df807b1d46 0xcc4e48abb145a 0x1bb44a9893f12ae 0x2ae35789210782) (w 0x20a44de812514dd 0x56630b81510eda 0xadc43886c31559 0x2fd44b2882d0c76)))) (q (q (q (w 0x2c4a0b4c5c10c2e 0x49455b89bd0eda 0x185c0fc8169004e 0x16ac2d48e0b0fa6) (w 0x137c4a6892d0aea 0x254c49f8453128e 0x243c05585550a8a 0x3c12485e1014e)) (q (w 0x562092c0091162 0x3ca403f415998de 0x60a01fc20b007e 0x1fc2e3841d0202) (w 0x1042080c1130416 0x1f4c0a78a6f0baa 0x1f8c3ba88291096 0x208c40d842908aa))) (q (q (w 0x6f469087fd18de 0xfc08088970952 0x24844a6892d024a 0x114c4a3861709be) (w 0x15542a28953127e 0x243c0558559118e 0x3c12485e1014e 0x2fd201fc0091162)) (q (w 0x3240138437105e 0x406637861702b2 0x3c490803f0219 0x157c01e8942807f) (w 0x2ac01f89350aa2 0x9242f089211162 0x29c48786af0012 0x3243a8403d801e)))))) (q (q (q (q (q (w 0x334c0a9815507ba 0x20a43ba8ae5108a 0x11ac2338bf51062 0xd3a01fc2c1037e) (w 0x15ac29d85391a02 0x16c401982c1007e 0x251c08e87bb0b82 0x31bc4a6892d08a6)) (q (w 0x243c08e86071292 0x22c44a9803d037e 0x14ca01fc009127e 0x20f406b80c90e22) (w 0x943c588071046 0x181c4a4803f06ce 0x2534496890f023a 0x6fc004893f12a6))) (q (q (w 0x822012c8b1007a 0x34c58b8b350586 0x18d40a3813d06ca 0x24b42b78571159a) (w 0x1b2c4a385c1129a 0x31bc22984df12ae 0x2449f8953037e 0x6fc1b287ae807f)) (q (w 0x16bc32d8cc0814f 0x20640a882e105be 0x1f343ba88290f3a 0xd3c40387ff12d6) (w 0x17042b5853b0a72 0x29e05381bf18de 0x7426783dd0ea1 0x1dd44b5884902aa)))) (q (q (q (w 0x208c40c881d0852 0x18642528de90ffa 0x2534496803f014e 0x137c004893f037e) (w 0xfe229894712a6 0x210c34f883f1471 0x20d443c87751052 0x2b342f68635107a)) (q (w 0x44c2e0856f09ee 0x29e1e981170236 0x113c1758cf90141 0x11541b28e4903f6) (w 0x28608b811b0ad6 0x2ae20a849f13c5 0x2862b580d30141 0x21e413f869f08e1))) (q (q (w 0x1dd401088290f3a 0x208c40d88190f9a 0x1dc0ce40218b82 0x23c4a289ef0302) (w 0xe145a2885700e6 0x348424e8897038a 0x3b5a039c9530b5e 0x20a43ce8be905c2)) (q (w 0x231c039881b0042 0x14d429d85390a8e 0x137c4a6892d0142 0x1b2c22989470b82) (w 0x45c08d811312ae 0x254c0df85e10156 0xb22010c009127e 0x186425284b30e7e))))) (q (q (q (q (w 0xf4c053802108c2 0x28b43658b1d007e 0x24fc4a6892d12ae 0x137c35781bf0012) (w 0x114c0fa894712a6 0xc21740218bc2 0x21cc13b8ae5114a 0x20cc4e2887510d2)) (q (w 0x1c1435e8635189a 0x24b42b783d30e06 0x24fc35781bf129a 0x7ec0fc86170012) (w 0x402001c367148e 0x253449680030aaa 0x6fc004893f0a8a 0x10542aa80268007))) (q (q (w 0x206c40c8aa102fa 0x7ec0018e490a66 0x185c52387330a8a 0x251c01086d506ce) (w 0x253449684df08a6 0x24fc2d383d712a6 0x24d2001c1bf0012 0x9240018021960a)) (q (w 0x22c4004893f004a 0xdfa001c03d001e 0x9611e885f08f6 0x1c3c08c85210341) (w 0x474012403f8d96 0x243c458803f12ae 0x3c004893f007a 0xde2012c0031286)))) (q (q (q (w 0x9600780250006 0x306459a82c3048d 0x1ae444b403f962e 0x251c06286170be2) (w 0x165422981910a42 0xf400789531162 0x944ab80031286 0x1ce3a683e6804b)) (q (w 0x692047c59519bd 0x286089811d0b92 0x10944b5881312c1 0xd9c68789c70f42) (w 0x98403440a78066 0xa5404d8091159a 0x22c20b80ad10ae 0x11ec3018db300ee))) (q (q (w 0xf4c0dd817f112e 0x29c487803f0d5e 0x254c4a6892d1292 0x15242ad80db0dda) (w 0x231c0e4859506ce 0x2449f80330abe 0x81201fc6071286 0x2f8400d8b291c92)) (q (w 0x2914029822713de 0x24b45a286890466 0x1abc050816b129a 0x47448783d30352) (w 0xc2c076401b8226 0x185c18485f1112e 0x11ec00d85f3128e 0x284487816b02de)))))))) (q (q (q (q (q (q (w 0x72401f8113023a 0x250c00789530b2a 0x15242ad80db0006 0xf4458855f118e) (w 0x24fc01289350066 0x172001c1790012 0x3ec468400f8862 0x6e0e689ad02ce)) (q (w 0x14a449080851336 0x255c55d80258006 0x204043403d8012 0xd201fc0590272) (w 0x14a400d405383a2 0x154449a401b8006 0x266c042801b00b3 0x6e490803d0006))) (q (q (w 0x57201ec5290bed 0x5e44a9405d8576 0x1de021809e80d3 0x21e1d582c10199) (w 0x3dc192814910c1 0x114c4a38087118e 0x24b44a987310a52 0xf5c2d38003129a)) (q (w 0x2aec4ac85770036 0x24fc0198957145a 0x2da043c1790012 0x1cf418282e50242) (w 0x15644418b0515ca 0xb0404383671a36 0x256400d80030296 0xc32043c009127e)))) (q (q (q (w 0x29ac02e408b81d6 0x3dc11481310386 0x6343e8878880bb 0xc3c53f83b5032a) (w 0x24bc4ab8047001e 0x58c46380eb0ab2 0x26c402e88dd026a 0x2449f8b05126a)) (q (w 0xc09880850452 0xa02007c087121e 0x47c52a80bb1e12 0x2034705879b0f8a) (w 0x15d42b882c10372 0x1e6c06e826680bb 0x15c41b282c100ba 0x2224124405d8aea))) (q (q (w 0x24b42ab805c810f 0x243c004893f129a 0x314133405d8036 0x151c24f81150f36) (w 0xd9416085570b5e 0x1de43a780868123 0x2b944b58d491e12 0x208c40c87cd0f6e)) (q (w 0x2449f894d125a 0x21e00d83650582 0x1564048892712ad 0x67c44b81cb010e) (w 0xc4a6892d00ba 0x114c4a3890f0012 0x1764a9801b06ca 0xe8c3828d370179))))) (q (q (q (q (w 0x44c468822b083a 0x255c39984b310ae 0xc940e1885f02be 0x17446380f7021e) (w 0x3c1eb85a7010a 0xc294890f0036 0x1074249405d82f2 0x217c0af885711a2)) (q (w 0x225c46380f7064a 0x1740d681c10372 0x3c00d80030a52 0x176582893e8037) (w 0x6e00d89350012 0x4c411488dd00fd 0x8400d800f0006 0x3cc2007c009127e))) (q (q (w 0x3c4a1892100f6 0x6e4638025126a 0x39c468807905a5 0xc49081e51336) (w 0xc4da800f1286 0x215a00dc01b001e 0x73c032842b0162 0x25c04a40218a5e)) (q (w 0x109c14c82a5112e 0x45467480c50116 0x137c010872f145a 0x231c0e7836512a6) (w 0x3c4a1800307ae 0xc449a402192b2 0xc49f80850042 0x231c487801b0012)))) (q (q (q (w 0x3140be87c48043 0x234444b815f0a7a 0x14bc0e78ce903c6 0x250c14d89470c2e) (w 0x16544a98003001e 0x231c0e7809312ae 0x3c01089430036 0x24d2012c0030296)) (q (w 0x24c4ab80250abe 0x52c46381cf0042 0x8600789430006 0x2672012c8d114f5) (w 0x8940124065854a 0x3c4a18003126a 0xe8c0328896804b 0x16542e781a5113a))) (q (q (w 0x1d2c0be89590f8a 0x76c487815f018a 0x3c4a180030a5e 0x2f6454a8d3e80cb) (w 0x2ae42a48b5680f3 0xcc26387b50ab6 0x38c41cf80a2810f 0x227442b824514e2)) (q (w 0x14bc0ed8d2b066e 0xe8c00789430006 0x253449680870606 0x1654468812f0002) (w 0x194089807912b2 0xa6c4a383d70c2e 0x214012803306ce 0x2449f80210006)))))) (w 0x243c160801b12a6 0x60bc800f1286 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644489269),(1,16644243509),(2,1122437),(5,100609676443681),(6,15101255893),(7,16643792949),(8,57733181584621353059934344),(9,1116978479695929377),(10,77077212075463598836686900),(11,9150544407003684134999),(12,38387896287284599861149758),(14,1261025489527685125),(15,16980304085),(17,21103786607845174016140741836808831008),(19,32039855012066195602448405),(21,104465954168967),(22,107603733097184965008597060),(23,139100503253044),(24,5839167517),(25,8322211925),(26,12483674284),(27,140202833797277),(28,2535563669437338959771367306018860),(29,118209782014004),(30,7859141725703172726920),(31,140750441873565),(33,12953575596),(34,20771337609743961784390301034488209425),(35,12282290311),(36,1139547059595780125),(37,76473708544966902567149649),(39,16711622708),(40,12953264180),(41,106115355779246),(42,2576175538829833547635957575401516),(43,14093884491596093177907),(44,136353669947489),(45,20771337624599242956818162931229638700),(46,136353803935829),(47,11611185204),(48,32039855012066195602448421),(51,9002857885867223318580),(52,2031728),(54,10268778631),(55,1139516821147459636),(56,1122439),(57,34156139261156903793066016),(58,103915527053364),(59,67102504206531478458384516),(61,16980385985),(62,106115557081140),(63,1148519072331382916),(64,12953460911),(65,1187977),(66,1253513),(68,38387896201692564689485856),(70,140200551833772),(71,1148541614534819985),(76,539804727765020336780639010951),(78,16711688377),(82,9002839868169239298100),(84,139100905914420),(87,122060220342407),(88,1153045213960839328),(89,106115355779217),(90,1139534415078260870),(92,1148557009375387700),(95,2576138386119663353243921593606166),(96,7859141735599918260276),(97,972894631594532916),(101,17614360242809067532637432951517421589),(103,76473819184913245789143092),(104,14942159953224739758086),(106,828757449729155124),(108,1148557009375445044),(111,12819292332),(112,1148513574035103796),(113,9076653869361651695668),(114,263407994123709836569747424195309331632810708187529220),(116,84122639949876),(119,1753174),(120,117107988783156),(121,1153060604506112052),(122,9002857885867223187508),(124,84122639835188),(126,117108257234996),(127,86321663090740),(129,1148541612991119517),(130,117107988668468),(131,4686022490508392587311),(132,1000352269977598010409147957277),(133,1139506373773656209),(136,12416639028),(140,140204712927443),(145,15503646887),(147,1153061708514320556),(148,7969822190145161584788),(149,249),(150,140200685838388),(155,9224385462233481183389),(156,1153027620096901277),(164,138003206545556),(171,38387564200851428122222671),(173,71633024271776728593596448),(178,38388006967746293205229647),(185,76169411036720840517574803),(188,241),(189,112),(196,11074052148),(197,959372834509135924),(200,9408920465211793801364),(205,1022603762376758858507896021054),(209,9076798001593969688708),(245,136903559790678),(247,136354475253845),(248,11879686289),(249,12953460881),(250,15436906723),(254,1315079681447600132),(255,9002857882567748780084),(256,846777896022474804),(259,16174817457),(263,1153060607123234868),(265,136349911851105),(270,138555109376097),(271,12282355879),(272,12953526324),(273,11879702673),(276,12416639129),(280,117112150016204),(292,2031718),(293,9445602264933595480116),(296,16980549684),(298,16443416628),(300,1603336999258267693),(301,172882219891467661308025227170367893020711),(305,9002839868169843277876),(308,968375087236694163),(309,1139547610023633080),(320,14905446628856175190060),(325,10268893316),(326,11437661439067005837362),(333,229),(341,2031716),(342,1139534415010627648),(344,9445746398265492471968),(346,1153045214564884640),(350,950360687451996212),(351,12282388532),(355,4611978784842451255318),(357,108210888628097960200814670),(359,9002857887516893413428),(362,13577312605487772475409),(363,828759097586540581),(364,15237582613718174720022),(369,4990076944340798125206684914917428),(374,103916399468596),(375,13134590742771008184397),(376,1013411081496887348),(377,139100905775156),(378,14631444625),(379,16442687540),(380,1153060609606262836),(387,626472622282310627746024784060),(389,936843840786145416),(391,855785096552431766),(395,9002857885867558862900),(411,123709555335328),(414,9002857885867223064628),(418,1396149423549374486),(421,314473646274561299195126587417),(423,1540284404982276118),(425,38388006967746293205008432),(443,262462633392378466706752110620),(445,307041168527758110209454997532),(452,1117010918040322100),(454,139101174472756),(458,3800421130838347137049),(459,118208037281844),(462,9408979024651468054580),(464,123315045764145495258267714),(476,111234309995293603084910637),(477,1148557009375043636),(494,13577312604388260847633),(497,1022594089789506730268404990039),(509,5192853989889965819905063466623077),(514,628950013370527898150555066420),(534,140202229817479),(545,1013428127953821748),(546,117108525670452),(547,1139527816062410804),(550,124826276857168573766492182),(554,15053020595190753755202),(577,1139547610023649464),(580,38388006967746293205286972),(586,7969822190145161437236),(588,1148536114828992564),(605,118211795460148),(628,118761551593620),(634,13208364209366274596947),(638,34156213174254881670037540),(644,959351393092788276),(661,959382179619577908),(692,1112492474402897972),(694,86321663098932),(703,274854728797776962301364633666),(705,311992929939422362203222278210),(728,463918594066161671),(742,4685968444562810036279),(746,1603340847749865477),(748,1139511871331786804),(750,10330469431197724491796),(771,231),(773,1012719580079057849254460727304),(776,38386973832963681350451225),(791,19647332181191590783664148),(792,1112492474402766900),(806,1153057859149947040),(812,21103786620222760761853058180589027350),(826,1000352270494138392211066683424),(839,75566940623003356736667826),(843,14905446628856040898589),(853,959370087072161844),(873,77078282130749906077515828),(875,7969822186296535294004),(889,1080994217999040589),(911,9408979020254428274903),(923,15089999660526313381934),(924,1769950938648330244),(928,1823994134176776196),(938,4169401061503622692881),(942,1751958533056086060),(947,19647332212727234408218646),(951,3449113),(953,3514649),(954,3547417),(960,1396163717401862163),(969,14499618272979467206722),(970,1819512527466643500),(973,14942340130748496445506),(975,1896082519909613618),(977,19647258394216945212899336),(982,3383607),(987,3547447),(990,84628386433217747979804692),(991,38388006895679900658098201),(1001,3252549),(1009,14610298737421724516418),(1016,1000352269977598010409483690016),(1039,3514721),(1044,3416421),(1051,3449191),(1060,3481969),(1063,309517049491862665987245850668),(1069,2150098845719558013830939430526982),(1071,140202431127709),(1074,1867876),(1084,3383655),(1103,631425893449098665299034153170),(1113,972878685320454279),(1116,2535563667321644988465622114730013),(1117,582582189664245382157008212443590100779037),(1126,8523224525002509697087),(1128,136349710737540),(1148,9076766459352336187455),(1155,136349911621717),(1160,9297978754048064987190),(1162,1103486374928408733),(1169,138552828133500),(1170,1103486374659940518),(1180,14631420108),(1189,4686036004055584063548),(1205,3383639),(1208,3416445),(1210,14647012062339038109700),(1214,26297272838392927807021076),(1216,13245334262553636167702),(1224,3383679),(1225,1108007568621101203),(1241,14563311640),(1249,136350247157824),(1250,37783433354935644885319712),(1252,141295700901952),(1255,11806425149670160539665),(1259,15101255825),(1261,12416393268),(1263,1736788),(1269,1490998),(1271,9798992004),(1278,1720444885033402430),(1283,14093884498192558989367),(1285,1835104),(1300,1116976830227316788),(1301,1153060608666992819),(1303,262470492037476332793191841836),(1310,1884262),(1319,14093884491596093440062),(1323,309517653216830649460676886550),(1324,140754468626620),(1328,38388006967746293205090369),(1329,14563876950),(1333,117110270566547),(1335,13134644792563942072388),(1347,38388006967746293205024816),(1350,3121509),(1352,1148557009375371469),(1353,123709353992340),(1360,15385147566807593812028),(1364,38387564223370526038982704),(1365,15385147569556372815908),(1369,96718751551107551914565649),(1371,1459212463857246217),(1373,139104865665236),(1378,968378385771675814),(1379,11806479192864682352657),(1380,16913473660),(1381,106115556941876),(1385,14020088513050473668653),(1402,139102919516317),(1408,869295895434543239),(1422,75566940623001156706558099),(1434,19647258394216945212899348),(1440,7674638264415596716168),(1441,14093884496544566927454),(1453,38388006967746293205008422),(1467,828762948495523990),(1468,1396149973036507155),(1484,1612349146651205670),(1497,9298194926832661831741),(1500,140204712845505),(1510,7674638256169058181253),(1515,122060287959175),(1516,14020097521898996146236),(1520,9150521906049991196817),(1528,108211847827261846859669536),(1532,20605184092936967036127233118293770244),(1553,16644120592),(1570,1612345298024800335),(1579,255044968012293734397450125334),(1580,12987016787982039916561),(1581,38388006967746293205024828),(1590,1914091971422290000),(1591,34155954870289456265691158),(1641,10330613566177009647636),(1642,67),(1649,13208377720165357772847),(1658,1139548160517644476),(1680,12987016787982039588881),(1706,1153061709319676092),(1720,8523251547150365376678),(1772,314473646385412920766806753312),(1787,15237452002731642806327),(1811,8302007711856162185352),(1818,11806353092076257017881),(1821,38387453493357689371549721),(1832,14093884498193834369118),(1848,1657386791655301168),(1857,14093884496544365289527),(1862,1711436585125814331),(1899,1603338098971279396),(1906,13134644792563807584292),(1927,136349911851093),(1934,15089819494548301324294),(1940,136351724003460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720664 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8a429780851c4d 0x3c4a180030002 0x255c03d89208003 0x609580008007) (w 0x16002807113dd 0x27ba004c14113dd 0x1fc0a0807f0276 0x6e03d891a801f)) (q (w 0xc42010c2ad126d 0x6c4a04025843e 0x14e04080528037 0x2b12010c0211265) (w 0x88c5a0406581be 0x71408582f500f3 0xac203fc08310be 0x20629082b50162))) (q (q (w 0x2f344f7806b0131 0x20e17a80b300d7 0x202043c5550741 0x8c409b408183aa) (w 0x148454983370292 0xbd4035408b8392 0x41798cf480d7 0x24e34b86748123)) (q (w 0x1ef43b985571175 0x40c54095837e 0x26600080c2812f 0xfa037c00100dd) (w 0x20a01fc0010442 0x71c1cb8af500de 0xbb4167406f8002 0x403340838002)))) (q (q (q (w 0x26e00080a480cf 0x38a04fc00101a9 0x407a40a18002 0x29600081fe8147) (w 0x1112053c0010401 0x407440ab8002 0x2c600080f0815b 0x412059c00101f1)) (q (w 0x40fe40b78002 0x2f600082508177 0xafa061c00104a9 0x41c640c58002) (w 0x33600082f28193 0x28a2069c00105ed 0x417c40d58002 0x36e000831681af))) (q (q (w 0x1f203ac00100e9 0x4131407d8002 0x2a600080a881bb 0xe5a071c0010711) (w 0x436940e78002 0x3ae000839c81d3 0x2e2076c0010775 0x41bd40b98002)) (q (w 0x30600080c081e3 0xcf207ac0010929 0x424c40f78002 0x3ee00084ba81f3) (w 0x14aa080c0010a11 0x410741058002 0x43600085688217 0x362067c001019d))))) (q (q (q (q (w 0x407040d98002 0x43e000863081c3 0x1762089c00106ed 0x407941158002) (w 0x45e000844281e7 0x39208dc0010d55 0x415e40e58002 0x4860008404823f)) (q (w 0x1b5a092c001088d 0x407e412f8002 0x4c60008aca81fb 0x15b200ac0010029) (w 0x407f41358002 0x13e000804e81ff 0x276a028c00100a1 0x411041378002))) (q (q (w 0x4f600081888277 0x442005c0010015 0x402f41118002 0x506000824a80bf) (w 0xb8a096c0010259 0x401741478002 0x52600082f0805f 0x582000c0010075)) (q (w 0x3d414589ef015a 0x854427403b9166 0x3d60278482815b 0xeac3d6828d0335) (w 0x2acc4eb889682a7 0x255a03dc07b1242 0x2140a441559592 0x2aea0a4c8b1026e)))) (q (q (q (w 0x24fa0acc9230256 0x18c0a6415d83d6 0x2b4c3ca80cb0e82 0x1dbc1818b790cda) (w 0x85410b87ad12e2 0x1d9c3e187c50f8e 0x6ec16382a507ca 0x2b4212897c80c7)) (q (w 0x1152056c0330196 0x156c2a48f1d0946 0xdac30f8b3500e6 0xe52065c2a50376) (w 0x16c406580ad00b6 0xe941d4811d0066 0x3fc052405b8376 0x3ec00f821c814b))) (q (q (w 0x27ba00fc93f126a 0x2b6061811b01ee 0x2c605880b713dd 0x2dc04dc13d0135) (w 0x2a405640cb8186 0x37c187821f008e 0x2b608880c5005e 0xd200fc01f1285)) (q (w 0x7c411186e50d9e 0x2bd40354035817a 0xd4035c0e7038a 0x3341d58755112e) (w 0x68c09e80a4806b 0x1a2401a856f01ce 0x33452c80d70cfe 0x1cc42a8895701a6)))))) (q (q (q (q (q (w 0x1bb44a180690caa 0x7c4a18907121e 0x2cc4f740359242 0x27bc04f80de814b) (w 0x3140a280e70626 0x27e00081110d6a 0x2ce35a80c511f1 0xd44a1809f120d)) (q (w 0xfc200fc93f003e 0xd609881c70086 0x32410387230281 0x3ee09e80a681af) (w 0x81c01a40ff93de 0x50609c805f0e5a 0x2de4f780b701f5 0x3fa07dc10d028d))) (q (q (w 0x4c40a040ff826a 0x2da04bc13b012e 0x28ac03340b78236 0x35c021805f0c52) (w 0x32405e813b0e46 0x1cb401f82128087 0x255c37680690caa 0x31b201fc01f1286)) (q (w 0x16bc4a4881d0c6e 0x1ba430a804b0c0e 0x1af40648953017a 0x6f4037889680cf) (w 0x3ea034c0511162 0x71c0a1807700be 0x1a4033806f8ade 0x45407f8007017a)))) (q (q (q (w 0x10c4a1813b0192 0x19e00f803f127e 0x12c3038dd91291 0x10c4a1895300d2) (w 0x3fc003806700de 0x45406480bd127e 0x7e01f801f0276 0xfc49f80491285)) (q (w 0x7e095801f118e 0x2dda01fc1371161 0xaa021c111043e 0x2a405b402b8222) (w 0x126088821f008e 0x12e4a480df1ae1 0x212416a812f112d 0x15dc31b8a4f10fe))) (q (q (w 0xcc4d982490756 0x5ec45880fd1242 0x38ea033c01f007e 0x6fc08e86110cb2) (w 0xeac0bd801f0aee 0xcc49a892100ce 0x9bc0494067803e 0x1f0c2a3879b01e6)) (q (w 0x8c1f18157094a 0xbc088800b0aee 0x24b44a688c70096 0x255c0858049005e) (w 0x5ec32a87310222 0x248415580c50dda 0x24d400f8067121e 0xf2011c01f0066))))) (q (q (q (q (w 0x2dc44b806d03ae 0x231c40f835518b2 0xeac2ac88811296 0xfc30b8921140e) (w 0xf62bb88b10556 0x7c01e87bf1241 0x252201ec02302f6 0xd54244894b119a)) (q (w 0x304055821f0146 0x15640628111118e 0xf41558617121e 0x8c0bd801f0aee) (w 0x4ac01180590186 0x2e6416b8ed68047 0xb45a1887d106e 0x113441386370aee))) (q (q (w 0x9c55b814e805b 0x225c3e981f3005a 0x1c42ab8d210fc6 0x55c226876b1032) (w 0x2dc06184df0aee 0x151c4a6892d0192 0x49446381b3023a 0x2c02013c2490276)) (q (w 0x2dc013890f0092 0x22c415589570192 0x4ec028817b003e 0x231a013c12b0046) (w 0x1b543768559012e 0x8e0958023004e 0x8c00f803313bd 0x282c095802300b2)))) (q (q (q (w 0x8e027826a803f 0x582013c00d003d 0x4dc0e7802d8252 0xf607e801f0a4a) (w 0x10a024c0ab0115 0x32c0608a6b0012 0x48c3474009818a 0x136409f8269019e)) (q (w 0x401780f713de 0x2f406286b50222 0x87c05440018536 0x314017800100ca) (w 0xbe03e80b68003 0x15fa025c0b10169 0xd2c04485610a9a 0x169c009836d0756))) (q (q (w 0x253435f814b003e 0x14648788c7125a 0x73c29280fd0059 0xf601e88b0805b) (w 0x2b2032c049003d 0x231a033c0cb1e52 0xd541b680a30156 0x5cc08040698186)) (q (w 0x2dc05889ef01ba 0x3ca2036c0cb0186 0x43c05380a1027a 0x26a037c02b026a) (w 0x10c10f8f29124a 0xac037813500ea 0x14bc454406f818a 0x4dc01d40718a2a))))))) (q (q (q (q (q (q (w 0x22c400f8071039e 0x55403d803b8256 0x54a038c17b003e 0x1c43e1899100ae) (w 0x7c28a83ab02f6 0x193202bc90f0492 0x3449a8f0f03be 0x195436a872f003e)) (q (w 0x3637683d702f6 0x225a028c0510075 0x360bd8ab3001a 0x27f45698e8d00a9) (w 0x1f0c3e2899112e2 0x340bd86170d7e 0xeac0288117126a 0x15c4a3894d121e))) (q (q (w 0xa6c01d801f19aa 0x60aa8001001b 0x27141b6809f118d 0x1afc00581110166) (w 0xa6c0bd89470c2e 0x2b22000c00d0002 0x4ac000400b81ea 0x1df405d400181de)) (q (w 0xc00f400d8eba 0x400d800b0002 0x39c07f400b803e 0x219200dc13b0262) (w 0x4ac490403b8536 0x6a02ac00100a3 0x5ec728856f17ae 0x44a00dc01f0a2a)))) (q (q (q (w 0xee45ec84e10b9a 0x20a44b8884914de 0x231c00d887b10fe 0x170431b894d0abe) (w 0x1afc0bd803b020e 0x4095802713be 0x6c3038a3c8037 0x2c02a812b121e)) (q (w 0x14409580e28037 0x6e00d800105f6 0x24ec005872907f5 0x24fc04e815d02f6) (w 0x6c00f80011236 0xa400640018536 0x36027803e8017 0x34135802d1161))) (q (q (w 0x5c44b401b803e 0x18bc3b582a505b2 0x2604671885b02a2 0xec66a86370b82) (w 0x231c08e83ab129a 0x19541eb81210026 0x1040a586ed02f6 0x7c000890f0096)) (q (w 0x5e31b80bf0536 0x231c00986071292 0x13c487811d0242 0xf5c00086550dda) (w 0xa6c00d814b02f6 0x47400b817a804f 0x181c4a48001121e 0x9ac09288c70026))))) (q (q (q (q (w 0x7c00d814b004e 0x1fb40148738802f 0x12ac3c08a6f0ba2 0xa9423287b71052) (w 0x2a1c00c888310f6 0x7c2d383ab1d06 0x18dc0b286170d7e 0x5ec53084290b82)) (q (w 0x33544f5801b8002 0x9e00b81550076 0x7c2fa802d1159 0x3601e8027001a) (w 0x231c009836d1389 0x9e48783ab00ca 0x55430b86bf009e 0x52c01d817b002e))) (q (q (w 0x1afc0134029801a 0x5ec00b81550c2e 0x9e006814b0076 0xd547728a8d17b1) (w 0x47c20580a303ee 0x2ac04c84e90d1a 0x7c29180c302f6 0x2ecc0d88a56805b)) (q (w 0xeac08e801b1186 0x5ec0aa86170002 0x298412d8c5a807b 0x24344858b5b06a6) (w 0x17d4016803d1222 0x5540068029004e 0x3354000817b002e 0x6c124400d8076)))) (q (q (q (w 0x2aec487894702aa 0x3466a800109e6 0x82006c12b0536 0xcc0aa80030046) (w 0x5e000801f0b4e 0x18dc554800b09f9 0x119445c400b82f6 0xa641f883a30032)) (q (w 0xd841ba89c30016 0x335400f85a706aa 0x185c490813b129a 0x251c083800102ca) (w 0x3400b86bf02f6 0x1e7a005c29b121e 0x21bc17e887909ea 0x316c2448b5b10d2))) (q (q (w 0x18dc2e0800b17b2 0x243c35f800102f6 0xa6c0068017128e 0x7c02488c70492) (w 0xe8c0898c5a8017 0x5ec01a83f1049e 0x66098801f03aa 0x13f448a81f70105)) (q (w 0x6414c805307d6 0x18dc2e081070b9a 0x5c0bd86170d7e 0x924098813b0272) (w 0x24d4263855f118e 0x253448789470016 0x3400b80011242 0x19a005c12b0536)))))) (q (q (q (q (q (w 0x55400580c50222 0x360008033126a 0x252401583a318b5 0x24794860700da) (w 0x251c0bd83d700d2 0x314065800d0daa 0x2614d800b0222 0x3ca40158043005d)) (q (w 0x32c0048921077e 0x260058111018a 0x2484127829d0071 0xefc06f8c5b150e) (w 0x157c463806f0746 0x34496894d02ca 0x2c088894702f6 0xa6c0008009126a))) (q (q (w 0x412000c12b0492 0x58c468813d023e 0x35409b80850a52 0x292004c8b109be) (w 0x2bc04281631326 0x1ab42d0813314c6 0x564019813712b2 0x400489351162)) (q (w 0x24e42cd80d88017 0x2a4438680ed024e 0x24fc0758956801b 0x38200bc00112b2) (w 0x1ac00cc30b0446 0x34842d78897093a 0x144ac80b912a6 0x160a002c00101ce)))) (q (q (q (w 0x25342a780050a86 0x175200dc001127e 0xd1471a89750cae 0x96416580f10502) (w 0x1f8c3f8860b0fb2 0x6fc3cd84550f26 0x7e2e082ef19c6 0x206412c8df701e1)) (q (w 0x1aa010c81b1052 0x273c1f388970532 0x44ac80b912a6 0x84264801e8047) (w 0x206c3db88290eea 0x253466a801b1046 0x6fc4638023126a 0x338c2f0871f1286))) (q (q (w 0x5c05c8953121e 0x24fc4ac89570016 0x7e00082ab0b82 0x17a4183847f02b5) (w 0xf5c00f8639093e 0x250c0df80d30b82 0x2e44a985e10e3e 0x24fc4ac82ab0016)) (q (w 0x44ab88c7019a 0xa940358896803f 0x1400d8e710532 0x20ec43c881f1086) (w 0x24d466a88c7003e 0x178438f8943037e 0x2c00b80b912a6 0x449f895912ae))))) (q (q (q (q (w 0x1c7c4a189350aa6 0x255c00b80b90bc2 0x16000893f12b2 0x207c4638bf10035) (w 0x1f0c3e5855310f2 0x1c7c4a181bf000a 0x170466a85e10172 0x255c4ac800b0556)) (q (w 0x400b8935127e 0x2aec0068958800b 0x1bca006c00109e6 0x338c0788bf9049e) (w 0xd14669801d069e 0x1edc3ba896b10f2 0xf74039884d1086 0x225c30a82a50952))) (q (q (w 0x231c055807f0122 0x2564365894d0b82 0x6fc63784f31576 0x344a985b1023a) (w 0x243c00289570556 0x414d8cd50016 0x4240688094802f 0x31c072401b837e)) (q (w 0x207c2ee801d0aae 0x6c3e387cb0ede 0x31bc2d880170a8e 0xcc4a68cd5037e) (w 0x255c0068953023a 0x2e002800b121e 0x250c2908119113d 0x2aec4ac800d0016)))) (q (q (q (w 0xa6c4ab800509e6 0x2c427540058002 0x143c268842d0186 0x2e0008959127e) (w 0x162006c01917c1 0x250a00bc0050016 0x24fc4ac8017006e 0x2c49a8f0f0002)) (q (w 0x7bc002400b800a 0x260a48009126a 0x5e05581790321 0x129c622854d00c1) (w 0x1cc43c8aab1542 0x273c15287c30f8a 0x6630b836d0b82 0x6444b84c1011d))) (q (q (w 0x21a00cc17912a6 0x315a00dc3a90e6e 0x2a8200ec5750942 0x1f4c3e287a3156e) (w 0x1f8c3108ac70542 0x6fc00d8555145e 0x474022801d0752 0x1e4070401b837e)) (q (w 0x308c0e282f50616 0xb1c42f801b112e 0x5c4a181bf0a8a 0x253400282ab19aa) (w 0x2408e814b12b2 0x426f800b121e 0x250c2908018802f 0x5c46380130ab2)))))))) (q (q (q (q (w 0x253400282ab09be 0x4004814b12b2 0x5e00280590027 0x3200cc05b00c5) (w 0x225c61184c1002a 0x40e489590b2a 0x250c0bc89530032 0x24d401888c7002e)) (q (w 0x25340028cd50026 0x2c4878009023a 0x27bc0748b1c800b 0x3141e880248013) (w 0x22005c6af0222 0x2635780c30162 0x23402f801101b5 0x11c18a8311009a))) (q (q (w 0x30c06580c10012 0x2c3578111018a 0x4d403a80a68013 0x44407c893e801b) (w 0x46000800512b2 0x144ac8111001d 0xc4463400f8002 0x3c003813d001a)) (q (w 0x2449a81110016 0x17840fa800512b2 0xa6c000801107ae 0x2562002c12b0492) (w 0x3246aa40078002 0x248400389c912ae 0x1a000c001000a 0x84c0028921025a)))) (q (q (w 0x24d2000c9350002 0x44a187190102 0x600380051242 0x144908bb912ad) (w 0x44a18551000e 0x26000894300ba 0x248409d81031e1d 0x1c00080090006)) (w 0x12b000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h46 h58 h59 h64 h79 h100 h116 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,Z920,(R u37 (R u1 Z1678 1) 37),(R u116 (R u100 Z2693 100) 116)⟩,⟨⟨(R u100 Z185 100),Z3885,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1154,(R u37 Z1970 37),(R u121 Z2937 121)⟩,⟨⟨Z503,(R Z4033 u20 20),Z503,Z503⟩,(R (R Z1363 u28 28) u59 59),Z2217,Z3259⟩,⟨(R Z719 u110 110),Z1530,(R Z2406 u15 15),Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,Z1758,Z2771⟩,⟨⟨(R u79 Z344 79),(R Z3922 u20 20),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1196,Z2020,(R u121 Z2982 121)⟩,⟨⟨Z532,(R Z4076 u60 60),Z532,Z532⟩,Z1424,(R u100 Z2260 100),Z3304⟩,⟨(R u79 Z771 79),Z1550,(R u79 Z2427 79),Z3563⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,(R u21 Z1044 21),(R u100 Z1851 100),Z2816⟩,⟨⟨(R u65 Z449 65),Z3952,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1239 57),(R u100 Z2055 100),(R u57 Z3111 57)⟩,⟨⟨(R u79 Z555 79),Z4131,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1441,(R Z2325 u110 110),Z3325⟩,⟨Z797,Z1586,(R u57 Z2490 57),Z3613⟩⟩,⟨⟨⟨Z146,Z3868,Z146,Z146⟩,(R u85 Z1106 85),Z1905,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z479,Z4014,Z479,Z479⟩,Z1296,(R u46 Z2122 46),(R Z3205 u110 110)⟩,⟨Z614,Z1510,(R u46 Z2349 46),Z3412⟩,⟨Z819,(R (R Z1629 u28 28) u64 64),Z2594,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3742,(R u65 Z21 65),(R u65 Z21 65)⟩,Z927,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z272 u5 5),Z3899,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1159 85),(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨⟨Z507,Z4050,Z507,Z507⟩,(R Z1367 u59 59),Z2221,Z3263⟩,⟨(R Z723 u110 110),Z1537,(R u79 Z2412 79),Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,(R u1 Z45 1),(R u1 Z45 1)⟩,Z979,Z1785,Z2794⟩,⟨⟨Z377,Z3930,Z377,Z377⟩,Z1214,Z2031,(R u121 Z3029 121)⟩,⟨⟨(R u79 Z539 79),Z4086,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1429,(R u100 Z2264 100),Z3309⟩,⟨(R u79 Z775 79),Z1558,(R u46 Z2437 46),Z3569⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),(R u116 (R u100 Z1860 100) 116),Z2840⟩,⟨⟨Z462,(R Z3981 u20 20),Z462,Z462⟩,(R u57 Z1251 57),(R u57 Z2070 57),Z3129⟩,⟨⟨Z562,(R Z4151 u60 60),Z562,Z562⟩,(R u21 Z1456 21),(R u46 Z2335 46),Z3333⟩,⟨(R u79 Z807 79),(R u79 Z1591 79),Z2548,Z3617⟩⟩,⟨⟨⟨Z173,Z3873,Z173,Z173⟩,(R u85 Z1110 85),(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨⟨Z488,(R Z4020 u20 20),Z488,Z488⟩,(R (R Z1312 u28 28) u58 58),(R Z2165 u110 110),(R Z3209 u110 110)⟩,⟨(R (R Z642 u5 5) u15 15),Z1514,(R u46 Z2353 46),Z3427⟩,⟨(R u21 (R u1 Z842 1) 21),Z1634,(R (R Z2615 u52 52) u59 59),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3749,(R u65 Z26 65),(R u65 Z26 65)⟩,Z936,(R Z1734 u36 36),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z291,Z3910,Z291,Z291⟩,(R u85 Z1169 85),(R u101 Z1996 101),(R u121 Z2973 121)⟩,⟨⟨Z511,Z4063,Z511,Z511⟩,Z1389,Z2252,Z3294⟩,⟨(R u79 Z756 79),Z1541,Z2416,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R u65 Z65 65),(R u65 Z65 65)⟩,Z988,(R u100 Z1798 100),Z2801⟩,⟨⟨Z403,(R Z3937 u60 60),Z403,Z403⟩,Z1220,Z2045,(R u121 Z3039 121)⟩,⟨⟨(R u79 Z544 79),Z4100,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1433,Z2268,Z3315⟩,⟨Z789,Z1571,Z2467,Z3575⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3835,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1077 21),(R u37 Z1875 37),Z2854⟩,⟨⟨Z470,Z3988,Z470,Z470⟩,(R u121 Z1271 121),(R u121 Z2093 121),(R u121 Z3143 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4158,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u85 Z1490 85),(R u46 Z2341 46),Z3351⟩,⟨(R u79 Z811 79),Z1597,(R (R Z2563 u52 52) u58 58),Z3632⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3877,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1130 21),(R u101 Z1938 101),(R u57 Z2927 57)⟩,⟨⟨Z495,(R Z4025 u20 20),Z495,Z495⟩,Z1336,(R Z2169 u110 110),Z3231⟩,⟨Z651,Z1518,Z2383,Z3436⟩,⟨(R u85 (R u65 Z868 65) 85),Z1653,Z2646,Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3758,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z957 u20 20),(R u100 Z1751 100),Z2765⟩,⟨⟨Z333,Z3916,Z333,Z333⟩,Z1182,(R u101 Z2000 101),(R u121 Z2978 121)⟩,⟨⟨Z520,Z4068,Z520,Z520⟩,Z1393,Z2256,Z3300⟩,⟨(R u79 Z762 79),Z1545,(R u79 Z2421 79),Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u116 Z1024 116),Z1811,Z2812⟩,⟨⟨Z429,Z3946,Z429,Z429⟩,Z1225,(R u100 Z2050 100),Z3097⟩,⟨⟨Z548,Z4124,Z548,Z548⟩,Z1437,(R u46 (R u37 Z2281 37) 46),Z3319⟩,⟨Z793,(R u79 Z1582 79),(R Z2484 u110 110),Z3598⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1085 21),(R u101 Z1890 101),Z2869⟩,⟨⟨Z474,Z4004,Z474,Z474⟩,Z1282,(R u121 Z2106 121),(R u46 Z3168 46)⟩,⟨⟨Z594,(R Z4166 u60 60),Z594,Z594⟩,Z1503,(R u46 Z2345 46),Z3372⟩,⟨Z815,Z1608,(R u116 Z2580 116),Z3644⟩⟩,⟨⟨⟨Z181,Z3881,Z181,Z181⟩,(R u21 Z1141 21),(R u37 Z1959 37),(R u121 Z2931 121)⟩,⟨⟨Z499,(R Z4029 u20 20),Z499,Z499⟩,Z1340,(R (R Z2191 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u46 Z687 46),Z1524,Z2390,Z3446⟩,⟨Z901,Z1657,(R u116 (R u100 Z2687 100) 116),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3721,(R u1 Z9 1),(R u1 Z9 1)⟩,Z923,(R u101 (R u65 Z1692 65) 101),(R u116 Z2695 116)⟩,⟨⟨(R u100 Z186 100),Z3886,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1156 85),(R u37 Z1971 37),(R u121 Z2938 121)⟩,⟨⟨Z504,Z4034,Z504,Z504⟩,(R (R Z1364 u28 28) u59 59),Z2218,Z3260⟩,⟨(R Z720 u110 110),Z1532,(R Z2408 u15 15),Z3496⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,Z970,Z1765,Z2777⟩,⟨⟨(R Z349 u69 69),Z3925,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1197,Z2021,(R u121 Z3026 121)⟩,⟨⟨(R Z533 u15 15),Z4077,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1425,Z2261,Z3305⟩,⟨(R u79 Z772 79),Z1553,(R u79 Z2428 79),Z3564⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3826,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1050 21),(R u116 (R u100 Z1852 100) 116),Z2823⟩,⟨⟨Z455,Z3954,Z455,Z455⟩,(R u57 Z1242 57),Z2057,(R u57 Z3112 57)⟩,⟨⟨(R u79 Z556 79),(R Z4138 u60 60),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1443,(R u46 Z2330 46),Z3327⟩,⟨(R u79 Z804 79),(R u79 Z1587 79),Z2511,Z3614⟩⟩,⟨⟨⟨Z152,Z3870,Z152,Z152⟩,(R u85 Z1107 85),(R u37 Z1906 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z481,(R Z4017 u20 20),Z481,Z481⟩,Z1305,(R u46 Z2135 46),Z3206⟩,⟨Z615,Z1511,(R u46 Z2350 46),Z3417⟩,⟨Z821,(R Z1630 u64 64),Z2606,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3743,(R u65 Z22 65),(R u65 Z22 65)⟩,Z929,Z1712,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z284,(R Z3900 u20 20),Z284,Z284⟩,(R u85 Z1166 85),(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨⟨Z508,Z4058,Z508,Z508⟩,Z1384,Z2222,Z3291⟩,⟨(R u79 Z751 79),Z1538,Z2413,Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,(R u65 Z62 65),(R u65 Z62 65)⟩,Z980,(R Z1787 u36 36),Z2796⟩,⟨⟨Z400,Z3931,Z400,Z400⟩,Z1215,(R Z2033 u36 36),(R u121 Z3036 121)⟩,⟨⟨Z541,Z4090,Z541,Z541⟩,Z1430,Z2265,Z3310⟩,⟨(R u79 Z776 79),Z1560,(R u46 Z2439 46),Z3570⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1066 85),(R u116 (R u100 Z1861 100) 116),Z2841⟩,⟨⟨Z463,(R Z3982 u20 20),Z463,Z463⟩,Z1256,(R u57 Z2074 57),(R u121 Z3132 121)⟩,⟨⟨Z565,Z4152,Z565,Z565⟩,(R u85 Z1475 85),(R u46 Z2336 46),Z3337⟩,⟨(R u79 Z808 79),Z1592,Z2551,Z3618⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3874,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1111 85),(R u46 (R u37 Z1913 37) 46),(R u57 Z2924 57)⟩,⟨⟨Z489,(R Z4021 u20 20),Z489,Z489⟩,(R (R Z1314 u28 28) u58 58),(R Z2166 u110 110),(R Z3210 u110 110)⟩,⟨(R u79 Z645 79),Z1515,(R u46 Z2354 46),Z3432⟩,⟨(R u21 (R u1 Z847 1) 21),Z1641,(R (R Z2616 u52 52) u59 59),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3752,(R u65 Z27 65),(R u65 Z27 65)⟩,Z953,(R Z1735 u36 36),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z296 u69 69),Z3911,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1170 85),(R u101 Z1997 101),(R u121 Z2975 121)⟩,⟨⟨Z512,Z4064,Z512,Z512⟩,Z1390,Z2253,Z3296⟩,⟨(R u79 Z757 79),Z1542,(R u79 Z2417 79),Z3522⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u116 Z1019 116),(R u100 Z1799 100),Z2802⟩,⟨⟨Z404,Z3942,Z404,Z404⟩,Z1221,Z2046,(R u121 Z3040 121)⟩,⟨⟨(R u79 Z545 79),Z4115,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1434,(R u100 Z2269 100),Z3316⟩,⟨Z790,(R Z1577 u15 15),Z2469,Z3577⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3837,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1078 21),(R u37 Z1879 37),Z2855⟩,⟨⟨Z471,Z3992,Z471,Z471⟩,(R u121 Z1274 121),(R u121 Z2096 121),(R u121 Z3144 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4162 u60 60),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1496,(R u46 Z2342 46),Z3352⟩,⟨(R u79 Z812 79),(R u79 Z1598 79),(R (R Z2565 u52 52) u58 58),Z3635⟩⟩,⟨⟨⟨Z178,Z3878,Z178,Z178⟩,(R u21 Z1131 21),(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨⟨Z496,(R Z4026 u20 20),Z496,Z496⟩,Z1337,Z2170,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u79 Z656 79),Z1519,Z2385,Z3437⟩,⟨(R u85 (R u65 Z873 65) 85),Z1654,(R u116 (R u100 Z2676 100) 116),Z3707⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,Z35,Z35⟩,(R Z959 u20 20),(R u100 Z1752 100),Z2766⟩,⟨⟨(R u79 Z334 79),Z3917,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1190,Z2009,(R u121 Z2979 121)⟩,⟨⟨Z521,Z4069,Z521,Z521⟩,Z1421,(R u100 Z2257 100),Z3301⟩,⟨(R u79 Z763 79),Z1546,(R u79 Z2424 79),Z3540⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3791,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u116 Z1030 116),Z1817,Z2813⟩,⟨⟨(R u65 Z434 65),Z3948,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1226,Z2051,Z3101⟩,⟨⟨(R u79 Z550 79),Z4125,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1438,(R u46 (R u37 Z2284 37) 46),Z3321⟩,⟨Z794,Z1583,(R Z2485 u110 110),Z3602⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1102,(R u101 Z1891 101),Z2875⟩,⟨⟨Z475,Z4008,Z475,Z475⟩,Z1288,(R u121 Z2109 121),(R u46 Z3178 46)⟩,⟨⟨Z603,Z4167,Z603,Z603⟩,Z1504,(R u46 Z2346 46),Z3399⟩,⟨Z816,Z1609,(R u116 Z2583 116),Z3645⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3882,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1142 21),(R u37 Z1960 37),(R u121 Z2933 121)⟩,⟨⟨Z500,(R Z4030 u20 20),Z500,Z500⟩,Z1341,(R (R Z2193 u44 44) u59 59),(R Z3237 u59 59)⟩,⟨Z698,Z1525,Z2394,Z3449⟩,⟨Z903,Z1658,(R u116 (R u100 Z2689 100) 116),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3722,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z924,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u100 Z187 100),Z3895,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1157 85),(R u37 Z1972 37),(R u121 Z2939 121)⟩,⟨⟨Z505,Z4035,Z505,Z505⟩,(R (R Z1365 u28 28) u59 59),Z2219,Z3261⟩,⟨(R Z721 u110 110),Z1533,Z2409,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R u1 Z43 1),(R u1 Z43 1)⟩,Z971,Z1782,Z2778⟩,⟨⟨Z372,Z3927,Z372,Z372⟩,Z1202,Z2025,(R u121 Z3027 121)⟩,⟨⟨(R Z534 u15 15),Z4078,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1427,Z2262,Z3306⟩,⟨(R u79 Z773 79),Z1554,Z2429,Z3566⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1057 21),(R u116 (R u100 Z1856 100) 116),Z2824⟩,⟨⟨Z459,Z3955,Z459,Z459⟩,(R u57 Z1245 57),Z2064,(R u57 Z3117 57)⟩,⟨⟨(R u79 Z557 79),Z4139,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u21 Z1449 21),(R u46 Z2332 46),Z3328⟩,⟨(R u79 Z805 79),Z1588,Z2537,Z3615⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3871,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u85 Z1108 85),(R u46 (R u37 Z1907 37) 46),Z2889⟩,⟨⟨Z484,(R Z4018 u20 20),Z484,Z484⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),(R Z3207 u110 110)⟩,⟨Z616,Z1512,(R u46 Z2351 46),Z3420⟩,⟨Z822,(R (R Z1631 u28 28) u64 64),Z2610,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,(R u65 Z23 65),(R u65 Z23 65)⟩,Z930,Z1729,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z287,Z3905,Z287,Z287⟩,(R u85 Z1167 85),(R u101 Z1987 101),(R u121 Z2944 121)⟩,⟨⟨Z509,Z4059,Z509,Z509⟩,Z1385,Z2250,Z3292⟩,⟨(R u79 Z753 79),Z1539,Z2414,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R u65 Z63 65),(R u65 Z63 65)⟩,Z982,(R Z1788 u36 36),Z2797⟩,⟨⟨Z401,Z3933,Z401,Z401⟩,Z1216,(R u100 Z2042 100),(R u121 Z3037 121)⟩,⟨⟨Z542,(R Z4097 u60 60),Z542,Z542⟩,Z1431,(R u100 Z2266 100),Z3311⟩,⟨Z777,Z1562,(R u46 Z2450 46),Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1866 100),Z2849⟩,⟨⟨Z465,Z3984,Z465,Z465⟩,(R u121 Z1265 121),(R u57 Z2076 57),(R u121 Z3137 121)⟩,⟨⟨(R Z586 u28 28),(R Z4156 u60 60),(R Z586 u28 28),(R Z586 u28 28)⟩,(R u85 Z1478 85),(R u46 Z2339 46),Z3339⟩,⟨(R u79 Z809 79),(R u79 Z1595 79),Z2560,Z3619⟩⟩,⟨⟨⟨Z175,Z3875,Z175,Z175⟩,(R u85 Z1112 85),(R u101 Z1934 101),(R u57 Z2925 57)⟩,⟨⟨Z491,(R Z4023 u20 20),Z491,Z491⟩,Z1326,Z2167,Z3211⟩,⟨(R u79 Z647 79),Z1516,(R u46 Z2355 46),Z3433⟩,⟨(R u21 (R u1 Z849 1) 21),Z1647,(R (R Z2618 u52 52) u59 59),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,Z954,(R u100 Z1749 100),Z2753⟩,⟨⟨(R Z298 u69 69),Z3914,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1171 85),(R u101 Z1998 101),(R u121 Z2976 121)⟩,⟨⟨Z515,Z4065,Z515,Z515⟩,Z1391,(R u100 Z2254 100),Z3297⟩,⟨(R u79 Z760 79),Z1543,(R u79 Z2418 79),Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1020,(R u100 Z1800 100),Z2806⟩,⟨⟨Z405,(R Z3943 u20 20),Z405,Z405⟩,Z1222,(R u100 Z2048 100),(R u121 Z3041 121)⟩,⟨⟨Z546,(R Z4121 u60 60),Z546,Z546⟩,Z1435,Z2276,Z3317⟩,⟨Z791,(R Z1579 u15 15),(R Z2482 u110 110),Z3578⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3840,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1080 21),(R u37 (R Z1888 u5 5) 37),Z2859⟩,⟨⟨Z472,Z3996,Z472,Z472⟩,(R u121 Z1277 121),(R u121 Z2100 121),Z3158⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4163,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1500,(R u46 Z2343 46),Z3353⟩,⟨(R u79 Z813 79),(R u79 Z1599 79),(R (R Z2567 u52 52) u58 58),Z3639⟩⟩,⟨⟨⟨Z179,Z3879,Z179,Z179⟩,(R u21 Z1133 21),(R Z1957 u110 110),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z497,(R Z4027 u20 20),Z497,Z497⟩,Z1338,Z2181,(R (R Z3233 u59 59) u64 64)⟩,⟨Z671,Z1520,Z2387,Z3439⟩,⟨(R u85 (R u65 Z875 65) 85),Z1655,(R u116 (R u100 Z2681 100) 116),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z960 u20 20),(R u100 Z1753 100),Z2767⟩,⟨⟨(R u79 Z335 79),Z3918,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1191,Z2011,(R u121 Z2980 121)⟩,⟨⟨Z522,Z4070,Z522,Z522⟩,Z1422,(R u100 Z2258 100),Z3302⟩,⟨(R u79 Z765 79),Z1547,Z2425,Z3543⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3792,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u116 Z1031 116),(R u100 Z1849 100),Z2814⟩,⟨⟨(R u65 Z437 65),Z3950,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1231,Z2052,Z3105⟩,⟨⟨(R u79 Z551 79),Z4126,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1439,(R u37 Z2296 37),Z3322⟩,⟨Z795,Z1584,Z2486,Z3608⟩⟩,⟨⟨⟨Z139,Z3865,Z139,Z139⟩,(R u85 Z1103 85),(R u101 Z1895 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z476,(R Z4011 u60 60),Z476,Z476⟩,Z1293,Z2112,(R (R Z3180 u58 58) u64 64)⟩,⟨Z612,Z1506,(R u46 Z2347 46),Z3403⟩,⟨Z817,Z1614,Z2586,Z3651⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3883,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1143 21),(R u37 Z1961 37),(R u121 Z2934 121)⟩,⟨⟨Z501,(R (R Z4031 u20 20) u60 60),Z501,Z501⟩,Z1352,(R (R Z2194 u44 44) u59 59),Z3247⟩,⟨Z702,Z1527,Z2399,Z3488⟩,⟨(R Z904 u20 20),(R u37 (R u1 Z1666 1) 37),(R u116 (R u100 Z2690 100) 116),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R u65 Z19 65),(R u65 Z19 65)⟩,Z926,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z269 u5 5),Z3896,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u85 Z1158 85),(R u37 Z1973 37),(R u121 Z2940 121)⟩,⟨⟨Z506,(R Z4047 u60 60),Z506,Z506⟩,(R (R Z1366 u28 28) u59 59),Z2220,Z3262⟩,⟨(R Z722 u110 110),Z1536,Z2411,Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R u1 Z44 1),(R u1 Z44 1)⟩,Z972,Z1783,Z2793⟩,⟨⟨Z375,Z3929,Z375,Z375⟩,Z1213,Z2027,(R u121 Z3028 121)⟩,⟨⟨(R Z538 u15 15),Z4082,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1428,(R u100 Z2263 100),Z3307⟩,⟨(R u79 Z774 79),Z1557,Z2435,Z3568⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3828,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u116 (R u100 Z1858 100) 116),Z2837⟩,⟨⟨Z460,(R Z3958 u60 60),Z460,Z460⟩,(R u57 Z1248 57),(R u57 Z2067 57),(R u57 Z3118 57)⟩,⟨⟨Z558,(R Z4145 u60 60),Z558,Z558⟩,(R u21 Z1452 21),(R u46 Z2333 46),Z3331⟩,⟨(R u79 Z806 79),(R u79 Z1589 79),Z2541,Z3616⟩⟩,⟨⟨⟨Z172,Z3872,Z172,Z172⟩,(R u85 Z1109 85),(R u46 (R u37 Z1910 37) 46),(R u116 Z2896 116)⟩,⟨⟨Z486,(R Z4019 u20 20),Z486,Z486⟩,(R (R Z1311 u28 28) u58 58),(R Z2164 u110 110),(R Z3208 u110 110)⟩,⟨Z617,Z1513,(R u46 Z2352 46),Z3424⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1632 u28 28) u64 64),Z2613,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3747,(R u65 Z25 65),(R u65 Z25 65)⟩,Z932,Z1732,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z288,Z3909,Z288,Z288⟩,(R u85 Z1168 85),(R u101 Z1995 101),(R u121 Z2945 121)⟩,⟨⟨Z510,(R Z4062 u60 60),Z510,Z510⟩,Z1388,(R u100 Z2251 100),Z3293⟩,⟨(R u79 Z754 79),Z1540,(R u79 Z2415 79),Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,(R u65 Z64 65),(R u65 Z64 65)⟩,Z985,(R u100 Z1796 100),Z2799⟩,⟨⟨Z402,Z3934,Z402,Z402⟩,Z1219,(R u100 Z2044 100),(R u121 Z3038 121)⟩,⟨⟨(R u79 Z543 79),(R Z4098 u60 60),(R u79 Z543 79),(R u79 Z543 79)⟩,Z1432,(R u100 Z2267 100),Z3312⟩,⟨Z788,Z1566,(R (R Z2460 u44 44) u64 64),Z3574⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3833,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,(R u37 Z1873 37),Z2850⟩,⟨⟨Z469,Z3986,Z469,Z469⟩,(R u121 Z1268 121),(R u57 Z2080 57),(R u121 Z3138 121)⟩,⟨⟨(R Z587 u44 44),(R Z4157 u60 60),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u85 Z1481 85),(R u46 Z2340 46),Z3341⟩,⟨(R u79 Z810 79),(R u79 Z1596 79),(R (R Z2562 u52 52) u58 58),Z3620⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3876,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1129,(R u101 Z1937 101),(R u57 Z2926 57)⟩,⟨⟨Z492,(R Z4024 u20 20),Z492,Z492⟩,Z1335,(R Z2168 u110 110),Z3227⟩,⟨(R u79 Z648 79),Z1517,Z2382,Z3434⟩,⟨(R u85 (R u65 Z862 65) 85),Z1648,(R (R Z2619 u52 52) u59 59),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,Z956,(R u100 Z1750 100),Z2764⟩,⟨⟨(R u79 Z331 79),(R Z3915 u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1180,(R u101 Z1999 101),(R u121 Z2977 121)⟩,⟨⟨Z516,Z4066,Z516,Z516⟩,Z1392,Z2255,Z3299⟩,⟨(R u79 Z761 79),Z1544,Z2420,Z3525⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u116 Z1022 116),Z1808,Z2811⟩,⟨⟨(R u1 Z408 1),Z3945,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1223,(R u100 Z2049 100),(R u116 Z3096 116)⟩,⟨⟨Z547,Z4122,Z547,Z547⟩,Z1436,(R u46 (R u37 Z2278 37) 46),Z3318⟩,⟨Z792,Z1580,(R Z2483 u110 110),Z3579⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3841,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1081 21),(R u101 Z1889 101),Z2863⟩,⟨⟨Z473,Z4000,Z473,Z473⟩,(R u121 Z1280 121),(R u121 Z2102 121),(R u46 Z3166 46)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4165 u60 60),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1501,(R u46 Z2344 46),Z3359⟩,⟨Z814,Z1606,(R u116 Z2579 116),Z3641⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3880,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1140 21),Z1958,(R u121 Z2930 121)⟩,⟨⟨Z498,(R Z4028 u20 20),Z498,Z498⟩,Z1339,Z2188,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u46 Z684 46),Z1521,Z2388,Z3443⟩,⟨Z883,Z1656,(R u116 (R u100 Z2683 100) 116),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,Z967,Z1755,Z2768⟩,⟨⟨(R u79 Z343 79),Z3921,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1192,Z2019,(R u121 Z2981 121)⟩,⟨⟨Z528,Z4075,Z528,Z528⟩,Z1423,Z2259,Z3303⟩,⟨(R u79 Z766 79),Z1548,(R u79 Z2426 79),Z3560⟩⟩,⟨⟨⟨Z87,Z3817,Z87,Z87⟩,Z1036,(R u116 (R u100 Z1850 100) 116),Z2815⟩,⟨⟨(R u65 Z443 65),Z3951,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1235,(R u100 Z2054 100),(R u57 Z3106 57)⟩,⟨⟨Z554,(R Z4130 u60 60),Z554,Z554⟩,Z1440,(R u101 Z2317 101),Z3323⟩,⟨Z796,(R u79 Z1585 79),(R Z2487 u110 110),Z3610⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,(R u85 Z1104 85),(R u101 (R Z1904 u69 69) 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z478,(R Z4012 u60 60),Z478,Z478⟩,Z1294,Z2117,Z3199⟩,⟨Z613,Z1507,(R u46 Z2348 46),Z3410⟩,⟨Z818,(R (R Z1628 u28 28) u64 64),Z2592,Z3661⟩⟩,⟨⟨⟨Z184,Z3884,Z184,Z184⟩,(R u21 Z1144 21),(R u37 Z1969 37),(R u121 Z2935 121)⟩,⟨⟨Z502,(R Z4032 u20 20),Z502,Z502⟩,Z1358,(R (R Z2195 u44 44) u59 59),Z3258⟩,⟨Z718,Z1529,(R Z2404 u15 15),Z3491⟩,⟨(R Z906 u20 20),(R u37 (R u1 Z1672 1) 37),(R u116 (R u100 Z2692 100) 116),Z3718⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

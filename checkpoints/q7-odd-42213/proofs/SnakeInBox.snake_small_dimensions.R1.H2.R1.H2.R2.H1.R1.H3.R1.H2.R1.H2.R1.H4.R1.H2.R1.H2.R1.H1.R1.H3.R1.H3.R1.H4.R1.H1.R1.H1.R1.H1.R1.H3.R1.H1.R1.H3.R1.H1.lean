import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2355589 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 8855301943827497320616) (lf 136904835915945) (lf 15033417824)) (node (lf 97317584773257) (lf 11806208975238779502624) (lf 16846119099) (lf 97317584773257)) (node (lf 50029859676187) (lf 15906480269) (lf 3473717) (lf 50029859676187)) (node (lf 88859811120685952352403462) (lf 14832738461) (lf 15771861020) (lf 88859811120685952352403462))) (node (node (lf 11074117765) (lf 846776247694688404) (lf 139104396091621) (lf 11074117765)) (node (lf 801725406134829203) (lf 15369576645) (lf 141304224751857) (lf 801725406134829203)) (node (lf 122606218076311) (lf 53331750395977) (lf 3293515) (lf 122606218076311)) (node (lf 15637749925) (lf 1008928926708908190) (lf 16912769148) (lf 15637749925))) (node (node (lf 1122313) (lf 35738222026781) (lf 1080995317913600174) (lf 1122313)) (node (lf 12147925125) (lf 8486430125394151096454) (lf 3416479) (lf 12147925125)) (node (lf 53330676293649) (lf 8855378520966094717072) (lf 3342703) (lf 53330676293649)) (node (lf 12685025453) (lf 1603340847951945796) (lf 15033172022) (lf 12685025453))) (node (node (lf 110512261111941) (lf 9298023808194401697948) (lf 2056419) (lf 110512261111941)) (node (lf 118208171532423) (lf 1679555) (lf 3227943) (lf 118208171532423)) (node (lf 55528894308389) (lf 16846135515) (lf 3383707) (lf 55528894308389)) (node (lf 62125695688745) (lf 1044962122311188646) (lf 136352327729216) (lf 62125695688745)))) (node (node (node (lf 1597573) (lf 837768498751226002) (lf 136904835899561) (lf 138553901154406)) (node (lf 7674638256168252850316) (lf 1441187619047604256) (lf 208915598770236) (lf 7674638256168252850316)) (node (lf 85835946946058649289785356) (lf 14966989007) (lf 3375425) (lf 85835946946058649289785356)) (node (lf 1384489) (lf 1826911) (lf 105563719991326) (lf 1384489))) (node (node (lf 13221798021) (lf 16711590057) (lf 139104127590573) (lf 13221798021)) (node (lf 29138736029701) (lf 15369543813) (lf 141303956250849) (lf 29138736029701)) (node (lf 8191210140627843072142) (lf 62128917192721) (lf 3375457) (lf 8191210140627843072142)) (node (lf 1433773) (lf 12986944728738600452128) (lf 105564391079976) (lf 1433773))) (node (node (lf 40133852209157) (lf 35738221977629) (lf 13577312605488510992464) (lf 40133852209157)) (node (lf 30238650343447) (lf 12101532530700077023240) (lf 3178765) (lf 30238650343447)) (node (lf 88521357598865) (lf 1802388) (lf 3482023) (lf 88521357598865)) (node (lf 15906218149) (lf 125909316706469) (lf 1925174) (lf 15906218149))) (node (node (lf 7379454317793297612932) (lf 35738356244535) (lf 1040505) (lf 7379454317793297612932)) (node (lf 1261025489527685140) (lf 1794243) (lf 3457321) (lf 1261025489527685140)) (node (lf 125905424130181) (lf 1810525) (lf 131951059927056) (lf 125905424130181)) (node (lf 62126769446957) (lf 62129454243913) (lf 1597566) (lf 62126769446957)))) (node (node (node (lf 1335443) (lf 169328347742228) (lf 893035) (lf 1925246)) (node (lf 1543675923) (lf 17248559281) (lf 141304224768237) (lf 1543675923)) (node (lf 121508719763613) (lf 16040714439) (lf 3506497) (lf 121508719763613)) (node (lf 10920940888539839889416) (lf 69825498701855) (lf 442403) (lf 10920940888539839889416))) (node (node (lf 10134560903) (lf 16711491737) (lf 9298226494919463764140) (lf 10134560903)) (node (lf 10537312403) (lf 127007486189767) (lf 3187075) (lf 10537312403)) (node (lf 53328528793625) (lf 123709085573265) (lf 3514795) (lf 53328528793625)) (node (lf 1925307) (lf 141302345490641) (lf 12080037940) (lf 1925307))) (node (node (lf 40134926082057) (lf 68723839311901) (lf 13577312604388730732592) (lf 40134926082057)) (node (lf 47832447049751) (lf 114912455614601) (lf 3375385) (lf 47832447049751)) (node (lf 303139) (lf 1761367) (lf 3187075) (lf 303139)) (node (lf 4228259887) (lf 1062977070778040484) (lf 1032246) (lf 4228259887))) (node (node (lf 112710479126669) (lf 35738356211743) (lf 1040439) (lf 112710479126669)) (node (lf 10268893333) (lf 7315529805) (lf 3195179) (lf 10268893333)) (node (lf 8412526040113757855906) (lf 15101305051) (lf 10201579544) (lf 8412526040113757855906)) (node (lf 62126769446929) (lf 57731139051561) (lf 131954818023496) (lf 62126769446929)))) (node (node (node (lf 4630683653) (lf 12148170901) (lf 1925347) (lf 4630683653)) (node (lf 12013707411) (lf 1859779) (lf 1153060609606910172) (lf 12013707411)) (node (lf 8117414157133615890572) (lf 16040714383) (lf 3424585) (lf 8117414157133615890572)) (node (lf 11879653543) (lf 123710025162911) (lf 15301640227) (lf 11879653543))) (node (node (lf 11208417415) (lf 12819325083) (lf 110621361574202983892762670) (lf 11208417415)) (node (lf 12147957909) (lf 127007083520135) (lf 3260675) (lf 12147957909)) (node (lf 53330676293661) (lf 123709085556881) (lf 3457381) (lf 53330676293661)) (node (lf 4094042157) (lf 15504023779) (lf 548918) (lf 4094042157))) (node (node (lf 110512261111943) (lf 139101174472861) (lf 9445818464107210014896) (lf 110512261111943)) (node (lf 87421443301511) (lf 1044949476249747592) (lf 3490073) (lf 87421443301511)) (node (lf 1466531) (lf 14430027926) (lf 3441021) (lf 1466531)) (node (lf 11745419407) (lf 127008828350631) (lf 125357211287616) (lf 11745419407))) (node (node (lf 87420906365063) (lf 105565935583406) (lf 2039929) (lf 87420906365063)) (node (lf 10805780617) (lf 15906480325) (lf 3178801) (lf 10805780617)) (node (lf 1368103) (lf 15101305037) (lf 105563585773596) (lf 1368103)) (node (lf 97318390276241) (lf 128108608659625) (lf 15772336214) (lf 97318390276241))))) (node (node (node (node (lf 1106053) (lf 12550840499) (lf 136905372803301) (lf 131956697071716)) (node (lf 6493974569610265067656) (lf 1441187619047702576) (lf 1135045110511911098) (lf 6493974569610265067656)) (node (lf 87421711769747) (lf 1695823) (lf 3506485) (lf 87421711769747)) (node (lf 127005338443943) (lf 16980353181) (lf 138548935098396) (lf 127005338443943))) (node (node (lf 13221601413) (lf 1396149973036613654) (lf 132507057823917) (lf 13221601413)) (node (lf 1220629) (lf 13490495621) (lf 141304224751841) (lf 1220629)) (node (lf 7010483411371519295630) (lf 62128917192781) (lf 3342667) (lf 7010483411371519295630)) (node (lf 8560081976655523119240) (lf 1843297) (lf 1032227) (lf 8560081976655523119240))) (node (node (lf 22541666164743) (lf 68723839311931) (lf 1076488969238724782) (lf 22541666164743)) (node (lf 6641530511650192507012) (lf 1646665) (lf 3449251) (lf 6641530511650192507012)) (node (lf 88521357631641) (lf 8855446076609906966672) (lf 3408241) (lf 88521357631641)) (node (lf 15906250925) (lf 1603340847951945764) (lf 15301640246) (lf 15906250925))) (node (node (lf 110511187435657) (lf 9298023808194401632412) (lf 2056371) (lf 110511187435657)) (node (lf 711652314142883974) (lf 1794253) (lf 3375401) (lf 711652314142883974)) (node (lf 55528088969221) (lf 16846151899) (lf 9664118800) (lf 55528088969221)) (node (lf 62126769446959) (lf 1071984270166769830) (lf 12885934144) (lf 62126769446959)))) (node (node (node (lf 1204359) (lf 1482805) (lf 136905372803273) (lf 15436071014)) (node (lf 7674638256168252850312) (lf 1441187618913386528) (lf 208915598639164) (lf 7674638256168252850312)) (node (lf 85837127663781805736280084) (lf 16040730831) (lf 3408193) (lf 85837127663781805736280084)) (node (lf 57727649128487) (lf 53332690001999) (lf 131951999451166) (lf 57727649128487))) (node (node (lf 1105927) (lf 16711590041) (lf 130307497500845) (lf 1105927)) (node (lf 10182836931262867980292) (lf 8412634141899923931268) (lf 141303956250817) (lf 10182836931262867980292)) (node (lf 1318945) (lf 123709085573321) (lf 3408225) (lf 1318945)) (node (lf 1532077) (lf 1585320401457250336) (lf 117659019165736) (lf 1532077))) (node (node (lf 22541666230281) (lf 68723839311925) (lf 13577312605488510992432) (lf 22541666230281)) (node (lf 47830836387863) (lf 12101532530700077006856) (lf 3293455) (lf 47830836387863)) (node (lf 123705863954577) (lf 1605780) (lf 3539313) (lf 123705863954577)) (node (lf 15906349229) (lf 128108474179749) (lf 16107044918) (lf 15906349229))) (node (node (lf 9887797121270329483268) (lf 35738356244511) (lf 991287) (lf 9887797121270329483268)) (node (lf 1261021641035644936) (lf 1925339) (lf 3506473) (lf 1261021641035644936)) (node (lf 125906229502117) (lf 53332555816989) (lf 9664708624) (lf 125906229502117)) (node (lf 35737416572945) (lf 62129454243881) (lf 117661166649416) (lf 35737416572945)))) (node (node (node (lf 1597587) (lf 1387141674136010772) (lf 909419) (lf 16107159664)) (node (lf 1812127763) (lf 17248559265) (lf 141304224768221) (lf 1812127763)) (node (lf 121508719730829) (lf 13893165199) (lf 3522881) (lf 121508719730829)) (node (lf 10920940892388331929608) (lf 123710025195735) (lf 1335350) (lf 10920940892388331929608))) (node (node (lf 11208302727) (lf 105565197238424) (lf 1957999) (lf 11208302727)) (node (lf 12147925139) (lf 113812943986823) (lf 3219847) (lf 12147925139)) (node (lf 53330676293663) (lf 123709085556937) (lf 3539297) (lf 53330676293663)) (node (lf 1053944579064430754) (lf 141302345474257) (lf 117659824472116) (lf 1053944579064430754))) (node (node (lf 92918464454791) (lf 68723570810925) (lf 141303419363565) (lf 92918464454791)) (node (lf 84023517546408279781031942) (lf 114912455598217) (lf 3408153) (lf 84023517546408279781031942)) (node (lf 319523) (lf 1540282755446259734) (lf 3219847) (lf 319523)) (node (lf 11879702695) (lf 1044961022799544484) (lf 13087801408) (lf 11879702695))) (node (node (lf 918828891648401540) (lf 69823350956087) (lf 843863) (lf 918828891648401540)) (node (lf 10268893321) (lf 14027432133) (lf 3244331) (lf 10268893321)) (node (lf 8412490009117514285188) (lf 16980353243) (lf 86871887822876) (lf 8412490009117514285188)) (node (lf 91882494582086001678942224) (lf 62129453998121) (lf 138551887888456) (lf 91882494582086001678942224)))) (node (node (node (lf 10000343173) (lf 12685058213) (lf 2056427) (lf 10000343173)) (node (lf 10403111059) (lf 1613893) (lf 1139548160517701820) (lf 10403111059)) (node (lf 1302559) (lf 1712209) (lf 3457353) (lf 1302559)) (node (lf 11342766217) (lf 123710025097375) (lf 15302156388) (lf 11342766217))) (node (node (lf 13355901063) (lf 9224227824150620029082) (lf 132507192058063) (lf 13355901063)) (node (lf 99516339626117) (lf 127008023109831) (lf 3293443) (lf 99516339626117)) (node (lf 35736342700049) (lf 123709085524113) (lf 3506533) (lf 35736342700049)) (node (lf 7315267629) (lf 8634112179769926238370) (lf 1597494) (lf 7315267629))) (node (node (lf 84122371432581) (lf 103915996946589) (lf 8892402629997261095088) (lf 84122371432581)) (node (lf 118208171548823) (lf 1044949476249731208) (lf 3522841) (lf 118208171548823)) (node (lf 1859747) (lf 1794139) (lf 3506557) (lf 1859747)) (node (lf 16040452263) (lf 131407143297191) (lf 126456722931776) (lf 16040452263))) (node (node (lf 96217938927759) (lf 105565935583390) (lf 17249018089) (lf 96217938927759)) (node (lf 720660063086346376) (lf 13758931085) (lf 3211569) (lf 720660063086346376)) (node (lf 30239724216359) (lf 16980386013) (lf 13087506460) (lf 30239724216359)) (node (lf 132503030833321) (lf 136905372803303) (lf 131955757547606) (lf 132503030833321))))) (node (node (node (node (lf 1204357) (lf 12148170899) (lf 132506789388457) (lf 15301853284)) (node (lf 7674566190327676371080) (lf 1441187619047702560) (lf 2072701) (lf 7674566190327676371080)) (node (lf 120407194837147) (lf 6376005711) (lf 3522869) (lf 120407194837147)) (node (lf 127004935774343) (lf 139103053652125) (lf 10470015004) (lf 127004935774343))) (node (node (lf 11074183301) (lf 12953493657) (lf 139104396091597) (lf 11074183301)) (node (lf 29138736029715) (lf 15369609413) (lf 141304224751809) (lf 29138736029715)) (node (lf 8191075032088930599054) (lf 62128917192777) (lf 3359063) (lf 8191075032088930599054)) (node (lf 385069) (lf 1585320401457348688) (lf 1335422) (lf 385069))) (node (node (lf 40133852209159) (lf 68723570860085) (lf 1974385) (lf 40133852209159)) (node (lf 1237015) (lf 12101532530700077023300) (lf 3514795) (lf 1237015)) (node (lf 88521357631633) (lf 14832672917) (lf 3441009) (lf 88521357631633)) (node (lf 12684992677) (lf 1603338648727093284) (lf 15435874358) (lf 12684992677))) (node (node (lf 110512261177481) (lf 9298023808193998979228) (lf 1859763) (lf 110512261177481)) (node (lf 1253401) (lf 1925325) (lf 3408169) (lf 1253401)) (node (lf 55528894341157) (lf 14967070875) (lf 105562780467216) (lf 55528894341157)) (node (lf 35737416605737) (lf 1908841) (lf 16913031292) (lf 35737416605737)))) (node (node (node (lf 1335431) (lf 169328817643556) (lf 136905372803241) (lf 16913358972)) (node (lf 7674638256168252833928) (lf 12953559201) (lf 1711436585126035516) (lf 7674638256168252833928)) (node (lf 103914654638229) (lf 14027448463) (lf 3440961) (lf 103914654638229)) (node (lf 10920688686960707141640) (lf 69825498701911) (lf 138549069316126) (lf 10920688686960707141640))) (node (node (lf 1543577607) (lf 16711688361) (lf 8855504637150434525356) (lf 1543577607)) (node (lf 10268876947) (lf 1630279) (lf 141303956119745) (lf 10268876947)) (node (lf 18144022470681) (lf 132505178595529) (lf 3440993) (lf 18144022470681)) (node (lf 1532079) (lf 1585320401323032608) (lf 15771959336) (lf 1532079))) (node (node (lf 40133852274697) (lf 35738221912093) (lf 13577312605488510795824) (lf 40133852274697)) (node (lf 47830433718279) (lf 114912455614661) (lf 3277077) (lf 47830433718279)) (node (lf 88521223381137) (lf 14765555860) (lf 3252619) (lf 88521223381137)) (node (lf 15906218125) (lf 130307497435301) (lf 16643981366) (lf 15906218125))) (node (node (lf 86321394720901) (lf 69823350956091) (lf 1040487) (lf 86321394720901)) (node (lf 1261025489527685128) (lf 1053962173398220994) (lf 3522857) (lf 1261025489527685128)) (node (lf 125906229436549) (lf 53332555702301) (lf 86871619387416) (lf 125906229436549)) (node (lf 62126769446953) (lf 62129454227529) (lf 125357748158536) (lf 62126769446953)))) (node (node (node (lf 873787397950718084) (lf 12685058227) (lf 1941739) (lf 16644030584)) (node (lf 10134659219) (lf 1614019) (lf 141304224653533) (lf 10134659219)) (node (lf 6936696433977169445004) (lf 16040845519) (lf 3547567) (lf 6936696433977169445004)) (node (lf 10920940892388331913224) (lf 123710025195679) (lf 12886237248) (lf 10920940892388331913224))) (node (node (lf 13355786375) (lf 136352328220824) (lf 69826572574823) (lf 13355786375)) (node (lf 10537345173) (lf 127008023060679) (lf 3227907) (lf 10537345173)) (node (lf 35736342732825) (lf 132505178579145) (lf 3391845) (lf 35736342732825)) (node (lf 1417261) (lf 1013431976714698912) (lf 12080627764) (lf 1417261))) (node (node (lf 110510650499207) (lf 68723570810909) (lf 141303419363537) (lf 110510650499207)) (node (lf 87421443301523) (lf 1044949476249747652) (lf 3424537) (lf 87421443301523)) (node (lf 1351843) (lf 14899929286) (lf 3391869) (lf 1351843)) (node (lf 16040468655) (lf 1892455) (lf 109964048269376) (lf 16040468655))) (node (node (lf 918828892453707908) (lf 69823350956079) (lf 843831) (lf 918828892453707908)) (node (lf 10805780629) (lf 14832771277) (lf 3309867) (lf 10805780629)) (node (lf 8412526037914533249156) (lf 14832853149) (lf 10940022812) (lf 8412526037914533249156)) (node (lf 132503030849705) (lf 136904835916005) (lf 13422805064) (lf 132503030849705)))) (node (node (node (lf 11074084997) (lf 12685058197) (lf 1941613) (lf 11074084997)) (node (lf 12013723795) (lf 13758963909) (lf 1153060608667254972) (lf 12013723795)) (node (lf 86441664369572614550798358) (lf 53331750412361) (lf 3490121) (lf 86441664369572614550798358)) (node (lf 11879653541) (lf 122610245099679) (lf 1925283) (lf 11879653541))) (node (node (lf 13356032135) (lf 1548349) (lf 132507192058031) (lf 13356032135)) (node (lf 10537312389) (lf 127008023044231) (lf 3326211) (lf 10537312389)) (node (lf 53328528744465) (lf 132505178546321) (lf 3539301) (lf 53328528744465)) (node (lf 7315234853) (lf 1876069) (lf 13422362678) (lf 7315234853))) (node (node (lf 92918464454789) (lf 139100905971869) (lf 9445818464106941382832) (lf 92918464454789)) (node (lf 118207768879239) (lf 12175328519692063703106) (lf 3391773) (lf 118207768879239)) (node (lf 1351717) (lf 6376087579) (lf 3539325) (lf 1351717)) (node (lf 1450033) (lf 1071984270166999238) (lf 15772155968) (lf 1450033))) (node (node (lf 113810124972175) (lf 105565935485086) (lf 17181909224) (lf 113810124972175)) (node (lf 17044376608787) (lf 15906611405) (lf 3391797) (lf 17044376608787)) (node (lf 30239321546759) (lf 15101304989) (lf 117658213859356) (lf 30239321546759)) (node (lf 132503030833297) (lf 132506789404873) (lf 138552827412566) (lf 132503030833297))))) (node (node (node (node (lf 1335429) (lf 12550824083) (lf 136904835899593) (lf 15772467302)) (node (lf 7674638247921714299016) (lf 11806208975238779502624) (lf 208915598770268) (lf 7674638247921714299016)) (node (lf 1286173) (lf 14027448519) (lf 3359031) (lf 1286173)) (node (lf 783718705347707014) (lf 9298167940976811278492) (lf 10603642910) (lf 783718705347707014))) (node (node (lf 13221666949) (lf 16711688373) (lf 139104127590605) (lf 13221666949)) (node (lf 29139004497941) (lf 13758931077) (lf 141304224555201) (lf 29139004497941)) (node (lf 8191210140627843104918) (lf 53331750363153) (lf 3318163) (lf 8191210140627843104918)) (node (lf 10994736881380318609442) (lf 1585320401457348640) (lf 11274731560) (lf 10994736881380318609442))) (node (node (lf 22541666164741) (lf 35738221977645) (lf 62129722499121) (lf 22541666164741)) (node (lf 30238247673875) (lf 12101532526851584983048) (lf 3547567) (lf 30238247673875)) (node (lf 123705863954589) (lf 1802436) (lf 3457393) (lf 123705863954589)) (node (lf 11611185293) (lf 13134568226422339960868) (lf 876598) (lf 11611185293))) (node (node (lf 6198790635083801870468) (lf 1564735) (lf 16779067570) (lf 6198790635083801870468)) (node (lf 10330320810210796666888) (lf 1794255) (lf 3424553) (lf 10330320810210796666888)) (node (lf 125905692598437) (lf 1126021967399051418) (lf 109960827043856) (lf 125905692598437)) (node (lf 62125695672361) (lf 62129454243941) (lf 1032259) (lf 62125695672361)))) (node (node (node (lf 1597575) (lf 169328817643540) (lf 132506789159081) (lf 1032299)) (node (lf 1204243) (lf 17248559293) (lf 1711436585126035516) (lf 1204243)) (node (lf 121506840682637) (lf 14966972615) (lf 3473729) (lf 121506840682637)) (node (lf 10920940892388331929636) (lf 53332690001951) (lf 10604232734) (lf 10920940892388331929636))) (node (node (lf 4765048839) (lf 16711688345) (lf 9298240007368015970476) (lf 4765048839)) (node (lf 99516339626131) (lf 118211393167559) (lf 1157563658807279808) (lf 99516339626131)) (node (lf 35736342749209) (lf 114912858284177) (lf 3490145) (lf 35736342749209)) (node (lf 1925295) (lf 141302345490653) (lf 11275321384) (lf 1925295))) (node (node (lf 40134926016521) (lf 68723839311917) (lf 13577312605488242360368) (lf 40134926016521)) (node (lf 47832447000599) (lf 110514274869385) (lf 3211543) (lf 47832447000599)) (node (lf 106113677893777) (lf 14765555860) (lf 3449251) (lf 106113677893777)) (node (lf 3288719399) (lf 1062977070778040516) (lf 16912449590) (lf 3288719399))) (node (node (lf 95118293082253) (lf 35738356211759) (lf 1040471) (lf 95118293082253)) (node (lf 1261025489527668744) (lf 1679437) (lf 3162411) (lf 1261025489527668744)) (node (lf 6641602578041397330052) (lf 68725987057693) (lf 10200989720) (lf 6641602578041397330052)) (node (lf 62125695639569) (lf 62129454227497) (lf 126457259802696) (lf 62125695639569)))) (node (node (node (lf 2483101701) (lf 12148170917) (lf 1958123) (lf 16912466044)) (node (lf 10403094675) (lf 1630403) (lf 141304224522429) (lf 10403094675)) (node (lf 8117414157133615939732) (lf 14966972559) (lf 3408201) (lf 8117414157133615939732)) (node (lf 11342766245) (lf 123710025162959) (lf 1597603) (lf 11342766245))) (node (node (lf 13355835527) (lf 4228341787) (lf 69826572574767) (lf 13355835527)) (node (lf 10268876933) (lf 118210990497927) (lf 3252619) (lf 10268876933)) (node (lf 53328528777241) (lf 114912724066449) (lf 3424613) (lf 53328528777241)) (node (lf 3288703013) (lf 1153045214430625952) (lf 12885426230) (lf 3288703013))) (node (node (lf 110511187370119) (lf 103916399665309) (lf 141303419363505) (lf 110511187370119)) (node (lf 118207768879251) (lf 1044945627757707400) (lf 3473689) (lf 118207768879251)) (node (lf 1368227) (lf 14899929238) (lf 3416479) (lf 1368227)) (node (lf 12819226791) (lf 128108608413863) (lf 117660629778496) (lf 12819226791))) (node (node (lf 9961593105863934074886) (lf 69823350956063) (lf 712759) (lf 9961593105863934074886)) (node (lf 10268876937) (lf 14832738501) (lf 3326251) (lf 10268876937)) (node (lf 8412526040113556504708) (lf 139103053766813) (lf 10469425180) (lf 8412526040113556504708)) (node (lf 132503030849681) (lf 128108608659657) (lf 125358687682646) (lf 132503030849681)))) (node (node (node (lf 13221568645) (lf 12148056213) (lf 68727060930661) (lf 13221568645)) (node (lf 12013756563) (lf 125907840344261) (lf 1720444884026638398) (lf 12013756563)) (node (lf 86441664369572614550765582) (lf 62128917192783) (lf 3539273) (lf 86441664369572614550765582)) (node (lf 11342749833) (lf 122609976598687) (lf 16107462768) (lf 11342749833))) (node (node (lf 7305658333200028598407) (lf 35738222026805) (lf 131407143362735) (lf 7305658333200028598407)) (node (lf 12147990677) (lf 7896134315035445444742) (lf 3350935) (lf 12147990677)) (node (lf 53330676293657) (lf 8855446076609906966728) (lf 3285391) (lf 53330676293657)) (node (lf 11879686309) (lf 59930162274341) (lf 14362001462) (lf 11879686309))) (node (node (lf 110510650499205) (lf 9298023808194401697964) (lf 9445818463007429755056) (lf 110510650499205)) (node (lf 118208171532435) (lf 1695949) (lf 3359007) (lf 118208171532435)) (node (lf 55528357437477) (lf 14967087323) (lf 3359103) (lf 55528357437477)) (node (lf 35737416622121) (lf 1071984270166999206) (lf 131954281152576) (lf 35737416622121))) (node (node (lf 1187857) (lf 1581121) (lf 16980599003) (lf 1187857)) (node (lf 32437673631771) (lf 14832738445) (lf 3424565) (lf 32437673631771)) (node (lf 56628540153895) (lf 16980353229) (lf 126454307012636) (lf 56628540153895)) (node (lf 132503030800529) (lf 136904835915977) (lf 14362329174) (lf 132503030800529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14b230cc2710509 0x187626a861b8a9e 0x1ca29ac5570a69 0x1584283407385f6) (w 0x1552310c4d10c3f 0x189629586238aae 0xd2401380b10029 0x15842af4627868e)) (q (w 0x304151834a8c53 0x18b6053820e8c57 0x17862f082310b51 0x142a317c55709b9) (w 0x8bc2f046318aae 0x185c25285e28bc3 0x14a62b085288c67 0x185231ac54f09fd))) (q (q (w 0x14a429246378c66 0x14a6298852e8a4b 0xa1c1d586398a22 0x18ee31884fc850f) (w 0x18f626084fd0421 0xd5a31fc2b506b1 0xa741a346418732 0xfe0c2803e8c87)) (q (w 0x1422322c5610a11 0x108424e46478c3e 0x2e605c85b48c93 0xb7427a85270a41) (w 0x2cc00a4521834e 0x69c25f84f68c97 0x19361c1834889ef 0x193e1ba838105d9)))) (q (q (q (w 0xb62328c6390511 0x13f2329c2d705e6 0x109424e46558aae 0x195e2988502884b) (w 0x157a32cc2b706b1 0x18ec145455f8c8a 0x196e11885ae8c8b 0x110a27ac4f5034d)) (q (w 0xbdc176465d8622 0x35c00a465f86be 0x6b4104466181ba 0x55c1168227030e) (w 0x199623885f48cc7 0x18d42ac46678b7a 0x19a6245820f0c6b 0x19ae053836f04aa))) (q (q (w 0x1562327c64f0c4d 0x18d4245466d8a9e 0x192a338c2130cdf 0x1914109464b8182) (w 0x17fa339c16103da 0x1304285828504e6 0x16fc2eb820f09fa 0xdbc2454675845a)) (q (w 0x19e625086778bfa 0x19cc2eb84a50ced 0x130c2ac86790bf6 0x16ac0b0821309fe) (w 0x12942eb46738cea 0x19d612a82490bfa 0x5bc33bc0250695 0xf3c1e981970392))))) (q (q (q (q (w 0x19d433985f70542 0x11f40ab85b3014e 0xd8423345b3826e 0xa7400a82ed040a) (w 0x192c1a583490546 0x17e40ab85b30bef 0x10c422d84ae8b67 0xb3417683730ce7)) (q (w 0xd2c1a4829d0542 0x2b400a42cd852e 0xa5c1668675816e 0x19e623885fe859b) (w 0x193c1538361070d 0x824233834b0692 0x198607880d70cc2 0x197e1a5865f0691))) (q (q (w 0xd8c24146758cea 0x116a33dc1af035a 0xa9c339467d8862 0x54060834b0552) (w 0x88a153c29701be 0x19d41ab46478c8e 0x15bc11585b08ce7 0x19cc0d686608ceb)) (q (w 0x19860ab85c9030e 0xd24104849308cd 0x6bc33980f101ae 0xd5a078c187035a) (w 0x11c42b846738cbe 0x18c42aa467f8ade 0x1392340c2850c63 0x8340c784fd0aae)))) (q (q (q (w 0x1a0e0b081ed07de 0x1432342c6350419 0xd22343c4e70a9e 0xb32344c4670926) (w 0xf5c01e81570562 0xa841e942cd87b6 0xdbc337820c8d17 0x55c2fb466f84aa)) (q (w 0x9c04a80148bef 0xd8c1a3834906ae 0x264339468d86c2 0x198e1198663013a) (w 0x55c0c381ad0905 0x15b6099856c8ce7 0xf40ab82970c9d 0x1a461b483468d1f))) (q (q (w 0x14b428cc54f0a31 0x1a561d582c90d27 0x4279854d0969 0xf4c0e4842e8d2f) (w 0x153c2734699879e 0x122234ec5450d37 0x1554245469f883a 0x189424546a18982)) (q (w 0x1222352c3ad0d47 0xd9a353c4c10aaa 0x9e21b3c10506ee 0x49609481250472) (w 0x119a11cc4bf0979 0x18941d6427988fe 0x5841f883c4897b 0x1896340848a897f)))))) (q (q (q (q (q (w 0x83c31dc63b0509 0x1aa619283ac8d03 0x11f2351c6a3074d 0x6640c346ab87ae) (w 0x18c4244419983a6 0x1abe23885be8d5b 0x172a358c4770ba1 0x14c428e46b388e2)) (q (w 0xb24275c4eb0a3b 0xfcc35ac3250326 0x131c26d46b783da 0x235cc0ef09b7) (w 0x1ada25ac4b7096a 0xfc416344b780a2 0x1af6014816e8d77 0x150235fc0510d75))) (q (q (w 0x1b06127824309ee 0x116a361c0c501d1 0x186c27346c58636 0x131c276461b875a) (w 0x60e0c181b289db 0x1b1e19283f30591 0x131c28246c980a2 0x1a5e34b81a6898f)) (q (w 0xc9c0c6c61b0319 0x14435b856903d6 0xca40c64569827e 0x17c42b381ed0096) (w 0x69a0c6c13f0ad2 0xfc430144f389e6 0x96c12b81b28acf 0x96e2ee857904af)))) (q (q (q (w 0x184a2a3c5490a8d 0x134a2b4c6170942 0x642301c4fd0aae 0xfcc363851f09da) (w 0x17542d485df00a2 0x1a600e80688b53 0x135c28dc5490a35 0x27e04f82088c37)) (q (w 0xeb2365c61b01dd 0xf42366c0ef0c3a 0x4dc2bc44298852 0x188407646cf827e) (w 0x1b46272818e8c43 0x135c274c54909d1 0x1b5609b83a68da7 0x143436bc54f09a9))) (q (q (w 0x15dc23885848db3 0x6660ab81988db7 0x16fa36ec6030421 0xe3435746df8cf2) (w 0x1b861b483488d5f 0x1b8e10481b105d9 0xd2417b809d06e6 0x119a372c34b0d12)) (q (w 0x124c1bf83730dc6 0x25400a8027068e 0xa5c15d83570dca 0x124e1ec803d02ae) (w 0x1aba2bec5b30af9 0x17aa2d9c3890926 0x175c2fd85ab096e 0x11c42e445ab88de))))) (q (q (q (q (w 0x193c237857c8bd7 0xa5c15a82b10bd6 0xf641eb803d02ae 0x17ee23885768afb) (w 0x1ac06980930211 0x12cc17784c9099e 0x13bc27882ed0962 0x7a42c381a7073a)) (q (w 0x13413b826d04ea 0xa141458017005a 0x144410980e901de 0x131426e84fd09aa) (w 0x14b429784c10986 0x29c19283ab0a56 0x172c15d84930492 0x171c2e485b10b7a))) (q (q (w 0xa5c23885bf0b22 0x12842d985fb0d9e 0x11c42db4017894a 0x189a00bc4a5002e) (w 0x55c14b80170706 0x1aac237857d007a 0x11bc2df40178cfe 0x83a035c471005b)) (q (w 0x24e29584c109fa 0x92409f83250756 0x1a3c2c280d3814e 0x17fc15a82bb0bea) (w 0x17fa084c61108ee 0xe2424982ef88ee 0x16d42b485d10212 0x1aac24280170c66)))) (q (q (q (w 0xac42fb40178cfe 0x16bc25b85f50213 0x18cc2b486110452 0x12141ec8179055a) (w 0x422249c297007a 0x4261ec803d052e 0xd2417b837305d9 0x16aa258c2970696)) (q (w 0xaec15681790312 0x128425281090962 0xa5c0ab803d0c96 0x19fc35580170926) (w 0x12cc0d781868967 0x12ce01e81570312 0x42425882bb0b55 0x192c0bc82ad0b5a))) (q (q (w 0x8a414b8157007a 0x128400b84930966 0x5e33f86ab094a 0x8a42d384710b5d) (w 0xb9c00b84828927 0x12c601e8297057e 0x119a259c2a907a5 0x6b41ec82150962)) (q (w 0x98a10ac1af0212 0x85415d864f044e 0x5c01e8157052e 0x8560d781ad0352) (w 0x38c1d6831b054d 0x119c26182050a5a 0xbb4076836109aa 0xda417b80c50d9e))))))) (q (q (q (q (q (q (w 0xd2c1ab822700a2 0x193c32f86670692 0xf5c1d182bb08fa 0x5c33f83d907b6) (w 0xa5c0ab803d0c96 0x4240e981a90926 0x192c1a44263835e 0xa5c0ab803d054f)) (q (w 0x12bc0b6867c8963 0x12bc259867c896f 0x130e10b8205002a 0x634045810f010d) (w 0xd2c1e6845b0b52 0x57403484b702e6 0xe1c23e84c30442 0x5e415684b106d2))) (q (q (w 0x19fc1ec83db07ae 0x5c11481570c96 0x7640d484930746 0xb9c16f821503a6) (w 0xa5c13182bf060e 0x89c01e81af0212 0xa2c36c80ec80d3 0x8a40348186821f)) (q (w 0x642034c03d02ae 0x19ca0c6c16107e2 0x8b433184670d1a 0xa5c23885c90b6e) (w 0xd5a10ac03d02ae 0x3a41d380c50712 0x155426084d30a56 0x15dc053836f0916)))) (q (q (q (w 0x173c2e4824b0c9e 0xa5c10a8471027e 0xf6415d803d02ae 0x85603480170cfe) (w 0x1aa131c5f90d1d 0xf362e88215842a 0x1405882ab0695 0x119c0cb820907a2)) (q (w 0x98a249c157052e 0x61c24982b508ee 0x6c417284150836 0xf40ab868f035e) (w 0xbba0d8c3d907ae 0x1a40d882638576 0x16120d8c3cd042a 0x19fc33581b1042a))) (q (q (w 0x136432b820e8363 0xd5c06280e90927 0x92405380d30712 0xaec2f9868f0b06) (w 0x183433f813f056a 0x11dc2fe40d3802e 0x5c0d8856901a6 0x8542f183cd042a)) (q (w 0x1614131868e802f 0x184433f866b01a7 0xf3400b827f0c66 0x14941d54017842a) (w 0x3b20d8c38d06a6 0x57410642158c36 0x28c35c853284c7 0x11c42da4353874e))))) (q (q (q (q (w 0x5c258c5b1079b 0x5e1eb847d00d2 0x39433a822b0799 0x138a1e6c01700d3) (w 0x3c225bc5070ac2 0x55c15d847d0462 0xf641eb803d052e 0x3c61e6820b002e)) (q (w 0x5a260c4710b4d 0x9dc14344c38462 0x52436d85870492 0x158c045812b029a) (w 0x1adc1928041009e 0x7b41c684710b7a 0xc1c15686b30dbe 0x128422e414d8626))) (q (q (w 0x13040e9814d050f 0x55c0bc84c3030e 0xf3400b83db07ae 0xa5c07882bf060e) (w 0x3442c4414d807a 0x34609581490362 0x3dc02d864d00e9 0xab4068808b0112)) (q (w 0x16e189830705be 0x159402781ef0d69 0x177c19283f300b6 0x12942eb85d50b6e) (w 0xa5c15f82ad02f2 0x6240c381d30352 0xa1c23e803d02ae 0x55c0c4818703a6)))) (q (q (q (w 0xf414b82bf060e 0xf5c23c814d0bc2 0x13e078801707b6 0x13c02dc6b10bfd) (w 0x6bc166404f81e2 0x8bc0cc81870352 0x55c027847d0462 0x5c1d183d7007a)) (q (w 0x185c23885ce809f 0x18ec106404f809e 0x34612581330117 0x1982078c41f090d) (w 0x1ac15d823108e2 0xe8c1ec803d052e 0x82c0278485002e 0xf442aa869e80d7))) (q (q (w 0x58428586050aae 0x4cc068828502ba 0xeb2068c24b04e2 0x17d429883270a5e) (w 0x7ac14582cd0a22 0x5242c2856b06de 0x92c30883a30286 0x19ec233414d8bc6)) (q (w 0x36c0918129013e 0x55c177809f835a 0x7642e8820b07b2 0x4ac0a6412383ae) (w 0x6a4068858f0246 0x17440c385af0bc6 0x55c118822f0332 0x5c1ec83d7007a)))))) (q (q (q (q (q (w 0x5e035804f090a 0x1a0a027c1eb0515 0x5c1e6406b8496 0x9840d58264802f) (w 0xf5c00b847c81a3 0x48e3238288802f 0x8ca0a6c3990769 0x5ba0d7c0e50416)) (q (w 0xf3c1e9801d0856 0x76199829f05b6 0x5c30084ad035d 0xad417741af8d56) (w 0x107c1e886048363 0x29c06941d3883a 0x178c1258611041e 0x18042518617095a))) (q (q (w 0x34e2e886ab002e 0x13fc2a785590911 0xf5c0cb81d301a6 0x92c254861307b2) (w 0x128c30b84ad0bc6 0x6bc35580170c02 0x4ac04f858e81a7 0x1744141828b04e2)) (q (w 0xf4c17c83d0813f 0x155c27e820d02ba 0x7415f809f0a16 0x92c105829705be) (w 0x16bc0f684a30c2e 0x178c25486130462 0x1af41e8401d895a 0x181400e842f0d32)))) (q (q (q (w 0x6a40ec81d700d6 0x5e411881870b5e 0x178c308803d02ae 0x184c2518617095a) (w 0x34c2b8820b0952 0x5c30083d907ae 0xdf4153401d8d56 0x1612035c2510b0a)) (q (w 0xc1c1da409f86fa 0x1614347837d061e 0x1ac145812b026a 0x64c273854f0a1a) (w 0x4242fa805107e6 0xf414b815702f2 0x15c425186170c22 0x8a42d781ed0456))) (q (q (w 0x12a4309801d0b6a 0x5c30084ad0bc6 0x4d4145401d8d56 0x1414108406b84a2) (w 0x4262ae80d38a2a 0x6be1f980510325 0x74e1fa83b907c1 0xd520ebc66d0a6d)) (q (w 0xc4422041d9872e 0x99614b864a84c3 0x1222143c1d70785 0x152429c429f883e) (w 0xb361bd849c854f 0x2189c03507c1 0x7bc2b542398472 0x107c356438d8c26))))) (q (q (q (q (w 0xf5e28a8512879b 0xf721ecc37b0691 0x9442bb43db8772 0x71c0b9445d8b9e) (w 0x8c03940218042 0x860aa802080e7 0x120a104c1590411 0x105c221441b8836)) (q (w 0xb0614b82c08887 0xafa1ddc2990775 0xa5415542bf852e 0x61e0ab81868557) (w 0x10b2220c4170881 0x1054217442d882a 0x105620a8430885f 0x5ba0b9c15502e5))) (q (q (w 0x5540ba416f82aa 0x5de0aa817682eb 0x19720aac15502e1 0x105c1304171882e) (w 0x6060a9818084c3 0x96a20bc4130871 0xba4346425b8b2a 0x10c625d800085d3)) (q (w 0x69a000c4b90001 0x13c40d3443989de 0xb7629182dc834f 0x1362241c56109bd) (w 0x154421c44b98a62 0x69e2a981a68873 0x225dc54d09c1 0x149c26540018a7e)))) (q (q (q (w 0x10c629384308983 0x5214ac2950029 0xa6400a4297852e 0xb8617080148533) (w 0x52261c5d30029 0x17a400a44c58bca 0x132e2dd80148993 0xbb200ac57b0029)) (q (w 0x165c17640138026 0x2600482ec899f 0x133a007c00f05d9 0x56c1dd42ed8b3a) (w 0x56e0ad82988777 0x131214cc5950985 0x169426444c38b42 0x13262c984ca898b))) (q (q (w 0x84200ac5750029 0x5841e344cb82c2 0x13560b0820c899f 0x122226cc5350785) (w 0x13760b0841f0d0a 0x137e13b82710ba1 0xca40ca869d08a1 0x12720f7c1ef0096)) (q (w 0x191410644e18706 0x139e09f86a889c7 0xa2a277c0c506b1 0x18521e6c1ed079a) (w 0xc9416544f188e2 0xc7c19182dc89fb 0x10b4231849a85bb 0x8403780710442)))))))) (q (q (q (q (q (q (q (w 0x7b414540718232 0x1044209844a8647 0x11fc1ce83668827 0x118e26d854a86cf) (w 0x40c10280df0141 0x1e414a40af815e 0x600084cc8207 0x1742266c2fb00e9)) (q (w 0x15e227fc46b08d2 0xd22282c565028a 0x144e1c18507817e 0x173228ac37f0c85) (w 0x13fe27f84f189e2 0x2400780130531 0x2400784c48a47 0xcbc04645258c22))) (q (q (w 0x149e036805f0012 0x1be03c806f0105 0x5460a883c30b31 0x14be1aa82b50c15) (w 0xd3417d80230555 0x1962298c0bf0232 0xad41aa453781c2 0x14fe28985848a73)) (q (w 0x121a2a4c46b0ba1 0x6e424744118822 0x1536121848a8373 0x604880010155) (w 0x246121826b0509 0x652055c1bb0371 0x15da0b1c163008e 0x141c2c241b98a0e)))) (q (q (q (w 0x90e2ee85228377 0x9ae1a582f7070d 0x13d2291c013052d 0xb2a2a7c1df03ca) (w 0x64a2a8c3ab0d26 0x1b2a2a9c2890d0e 0x1b6407745558146 0xa242af849e8aaf)) (q (w 0x157e31082228ab3 0xb620ebc1d70781 0xaaa2b0c3fd056a 0x15d61a4834b05ee) (w 0x2122bdc0050166 0x11d42f7457d828a 0x165e02886648b07 0x38a2ccc0510b7a))) (q (q (w 0x15ec1ab83550076 0xb1a2d0c0e50b3b 0x146c1a582c78536 0x3b414b84d70182) (w 0xd5406280e1055a 0x16842d4c57b06ae 0x16f42e1859307e2 0xda41a945a18b32)) (q (w 0x1a8a1a9c3470696 0x16ae2bb845d06de 0x1a8a2d6c0090555 0xd2c1b480bf08ba) (w 0x173a2d9c5cf068e 0x38c1ac45ab8b56 0xe84155830f0006 0x2fc1a4835f05ee))))) (q (q (q (q (w 0xe241d185b30b56 0x11b42e245bb8af6 0x16ec250847d07f6 0x16ee2db80e50ba2) (w 0x16b405f82f70691 0x16ae2e485b30b56 0xd241a582f70b59 0x3c1bf84248b67)) (q (w 0x16cc060821d0992 0xe741cf85ab0942 0x16dc1c4857b0b76 0x109627f85a10b92) (w 0x17d42d283f10b51 0x1686072859d08e2 0x9cc111818b0511 0x166c2f686050b52))) (q (q (w 0x187c072859d0b42 0x3b436b850d09a2 0x18920c5c357018a 0xa122cdc36f04a2) (w 0x16a42ce45a18d5a 0x17642ca85d507e2 0x10942cc80e50316 0x184400985248317)) (q (w 0xa6c1c483528a4b 0x146c15686ba8b3b 0x3bc07084d706b2 0x16b405180c105c2) (w 0x163c1ce839f0b66 0x15ec2fa85a50c22 0xe24139827106a6 0x1afc2aa85b285c3)))) (q (q (q (w 0x163c156830f073a 0x15561ac85f50c22 0x157c06280c908e2 0x13ba2cec59d05c2) (w 0x9cc30244ef855a 0x167423886048b57 0xd4c14d82e08b3b 0x11f2170c5ab0712)) (q (w 0x3042d945ab87f6 0x3841ce839f098a 0xa6c2bd85550b1e 0x1556308838906a6) (w 0x24403b84c10a9d 0x120c286811f0512 0x32407684d10dae 0xfec23e85690aaa))) (q (q (w 0xc9c18e860f0c16 0xb8422283f10aa2 0x17d41c483530536 0x5ec0a984710c0a) (w 0x13fc2ce817f02fa 0x24623885e280ef 0x62c212859900ee 0xe741cf824280ef)) (q (w 0x62e02885bc823f 0x1b242cf85a90b15 0x31407684d70a36 0xb861aa8357055a) (w 0x184a18ec3f30acd 0x3b426b851b0d92 0xd541ab82ad018a 0x64c36980ec884b)))))) (q (q (q (q (q (w 0xd4c28d82c68983 0x1094076839109ae 0xd541ab82ad018a 0x16f4170c31d05c2) (w 0x1542212c0770316 0xc941a9c3530536 0x62c2de831d0b96 0x62e03b84250712)) (q (w 0x62c332859705c1 0x11c430942e180ee 0x153e03b818b084b 0x153c192838906a5) (w 0x165c332831d05c2 0xeaa03bc0770316 0xb86077818b8c3a 0x3841a9c2bd06b1))) (q (q (w 0x13fc11380768a9f 0x1f4183808480ef 0x90c1aa806d003e 0xbdc1ba811f0556) (w 0x159405f834b0692 0x4fc09586cf0b12 0x5208fc13d0262 0x15ca121c0bf0182)) (q (w 0xc1e05f824301c2 0x1dc27f8227023d 0x47e29a83c080ef 0x148e15782b70a45) (w 0x116c11081c90829 0x163a040c1110102 0x9cc2cd411188e2 0x446088858684e7)))) (q (q (q (w 0x45611080210229 0x95c08981f70111 0x81404d8081022a 0xc5c02a84c50103) (w 0xd541ac82d9062a 0xbdc1ba85250a46 0x18ac05f81bb0696 0xcf430885a50b0a)) (q (w 0x11ec03b81890ad6 0x1322044c4ff0942 0xc5418b80550102 0xd541ac82d90742) (w 0x2fc1ba83810a46 0x15dc2e481b90b26 0xe8c238833d0c56 0x11c42b140818312))) (q (q (w 0x11ec25080890102 0xa52040c4ff00ee 0xe041a58013001e 0x6e42c980bf06ea) (w 0x12ba044c5770b92 0x17ea04dc3a30a7e 0xe8c04d84af0a26 0xc7c36084168137)) (q (w 0x112c0bf817b079a 0x88c0a8841308a2 0x143c30f85350a8e 0x107c14485090a16) (w 0x26a089c3ef03da 0x9c42cd40818102 0x11142f185d10ad2 0x173c26f859a822b))))) (q (q (q (q (w 0x45423881518b6e 0x136436841158942 0x10c0af869683ef 0x154c0c780ff01fa) (w 0xf8c0628179023a 0x1a6c15a816306b2 0x142428685c50906 0xa242198435086e)) (q (w 0xe441f781ed0ab2 0x16e42e3859109be 0x16dc2e885c30b96 0x8e416e844e81ff) (w 0xf8c08080fd0866 0x182c1c482b5023a 0x58c20985e70a5e 0x5f4238860507de))) (q (q (w 0x88c0a9817902fe 0x120c30f869b0a8e 0xa24284850d0a1e 0x324138842503da) (w 0x11ec08a80ff0122 0x13fc03b80810222 0xabc1cf83548103 0xd9414e85228203)) (q (w 0x2841a5835706b2 0x18ac10280b301be 0x44429b84c88223 0x4562c985c90c56) (w 0xb620a9c2030441 0xcbc16c415f80aa 0x1c41c28009055e 0x1c612e805f0176)))) (q (q (q (w 0x80e040811500ed 0xd2c14e82ed0529 0xd641ce80df060e 0x404315811b06aa) (w 0x8e605982428237 0x5414b837505d9 0x2bc2c08110802b 0xa7400a42438022)) (q (w 0x46c11c834b0692 0x46e12181010c56 0xd6406f84710989 0x131413984c28487) (w 0xb941c3425d8532 0x4441a4835706ca 0x81405980df0142 0x18ac1d1825d0022))) (q (q (w 0x28629b811b020e 0xa5c0ac827905d9 0x1064344411b82b6 0x4410280b30222) (w 0x90c05085150236 0x44631581010a6e 0x56619e805f05b1 0xf841ee81db030d)) (q (w 0x96c0a981b282b7 0xb6c03d81fd0052 0x2ec0368085011a 0x15e4282833d00be) (w 0x1b600385dd0aca 0x15e4282836700e1 0xb62038c5dd0aca 0x80a03dc055067a))))))) (q (q (q (q (q (q (w 0x20603b80810222 0xd6416c803100cd 0x26c04482af065a 0x216315818901ca) (w 0x2140a884a101fd 0x13fc23d80770b0e 0xd0a042c08100fe 0xe82044c2d90ca6)) (q (w 0xd5416c835f065a 0x181c1ba80128137 0xabc00a84750afe 0xd2414e809b056a) (w 0x39411c80670696 0x18ac03f81890746 0x26c23881ba802b 0x5415b83590062))) (q (q (w 0xeec23340158746 0xad417582e90177 0xd2414e809b070e 0x4410280b30696) (w 0x18ac1d1806704ba 0xd8c05d40ff820e 0xe841f1821905d6 0x26c19684550692)) (q (w 0xd64018803905b2 0x5407f82b706aa 0x6241d180e50942 0xb6200ac47b00fe) (w 0x2261aa80890612 0x2cc34484190775 0xad4157811b040a 0x145431580670112)))) (q (q (q (w 0xd64018808880cf 0x542578067056e 0x11ec0c483a301ca 0x7c16a401580fe) (w 0x54042406785b2 0x5604084ff00ee 0x1dc00a81110229 0x137c1c88558802b)) (q (w 0x9c40bf812280ff 0x2162c686090103 0x11c42c780810c15 0xd2a040c42503da) (w 0x32404240898166 0x11b42e840858b1a 0x9c4089409b8b8a 0x11c4302858f0192))) (q (q (w 0x24421281ed010a 0x102c1ff809b0142 0x1dc27f801508fa 0x1fc08a8586810b) (w 0x17142e881ed086a 0xffc20585b70b96 0x1dc27f801508fa 0x163c064808080ff)) (q (w 0x37c08d408188e2 0x40428a835706aa 0x11c429240a18a6e 0x20408080a1073a) (w 0x1fc04885150c56 0x11f420583ff010a 0x5627f8077002a 0x5203fc3610835))))) (q (q (q (q (w 0x182a00ac4ff044e 0x216238808188ea 0x2460ac807b0531 0x15940488513095d) (w 0x1c42574091815e 0x24415b829700da 0x1b6057859508fa 0x1b41ff846d0bb5)) (q (w 0xe8c36785890bc6 0x4c409f81370312 0x1dc00a8227027a 0x1b62df801589fe) (w 0x5603680150cf1 0xaaa036c30b0881 0x741ef407185f2 0x1de1258488803b))) (q (q (w 0x24609e83270755 0x28613d81ad04f9 0xc4a05dc0db0c81 0xca422840ff8066) (w 0xd5c18782c08203 0xf2c0b9410786b2 0x12f424741118052 0xf7400b83de8227)) (q (w 0xfd41dc83ce822b 0x452091c41d0237 0xb5209ec3f50772 0xa841a34151856a) (w 0x5661f383c282a7 0x2ae12780ab0515 0x13720b9c3b908cd 0x9c1a441bb8496)))) (q (q (q (w 0x4fc07441fd868e 0x2f4151834e8407 0x90e18681288473 0xd2a127c2590939) (w 0xad416b42598542 0x16e423885e684b7 0x9ce263853c84bb 0x9e61ab830f06b1)) (q (w 0xd2a13dc3ff08f9 0xd2213ec34905ee 0x9cc106426b84d6 0xa661258161097e) (w 0xade15a83ff0ca5 0xd3a160c3f508f9 0xdf41a442e586f2 0xd5401d835685d3))) (q (q (w 0xbae17c842c8077 0x11f2183c03906b1 0x14434a43138952 0xc7e215816e862f) (w 0xa121b3c0b50c99 0xd3a1c2c271025e 0x73421743bb8542 0xf361cd83b4839b)) (q (w 0x104e17a82f3068d 0x113a20cc4770029 0x102c23e441b83da 0xb62215c4a1084b) (w 0x4e4142442d8562 0x10de1bd8346886b 0xa12171c2e30741 0x1e401f43a18496)))))) (q (q (q (q (q (w 0x754220403f857a 0x714014816e8897 0x126423083d1079e 0x108625084210c92) (w 0x82222ac13f0ad9 0x123a10cc0990432 0x1954129820d037a 0x6b412f41bd8c46)) (q (w 0x11c42c8425f8352 0x944351446d8b46 0x11bc00a448986de 0x12f620f83c28933) (w 0xeb201fc053007d 0x18f427244bf864e 0x13a4280820c8987 0x141606b863e89ff))) (q (q (w 0x116422f830b0885 0x116602081908887 0xfa0e6c3010399 0x2c083403f81c2) (w 0xc06251847c820f 0x108222fc1390b35 0x2541ac44218806 0x127617c849c8a13)) (q (w 0xdec060821d0556 0xf12286c3d9086e 0xaaa291c21104e6 0x44a1e5c0290796) (w 0x3aa089c325083e 0x35c26240eb819e 0x2042e840d781ba 0x32c09780ec8103)))) (q (q (q (w 0x12d623684b48a5f 0x13d2218c46d0861 0x11b427b44f588da 0x13ce23684f289ef) (w 0x69a21cc46d0871 0x11b429041a788da 0x623680008a43 0x144429486e1074d)) (q (w 0x9dc09980a3050a 0x9dc09986810722 0x113e192844e88db 0x60a24ec2f70939) (w 0xaf41f0415782ae 0x2dc1a74183830a 0x119411d45358546 0xd415f423b88c2))) (q (q (w 0x154e0b081948a7f 0x58427fc4ff0329 0x15661bd81fc8aab 0x159628586550419) (w 0xa22271c16109c5 0x1440ca4567827e 0xf601e83068adb 0xa2a183c5eb0c21)) (q (w 0x6400045578aae 0x6602882ca8003 0x5f6279817d0969 0x1b52165c13f0741) (w 0x9b427a43a186de 0x73c0c0426d84ea 0x13ca0c0c191032a 0x8320f3c1e703c2))))) (q (q (q (q (w 0xc1c0d94275848a 0x95e18382568367 0x22279c3070d31 0xc1c0074009860e) (w 0x4e1838012801f 0x149a2b9c3070b65 0xc1c2d64527860e 0x55e18381568af3)) (q (w 0x112420b81e108a1 0xc1e0f6845083c3 0x132220bc26f09e9 0x14922bfc0090026) (w 0xf42195c3330656 0xcce20281670846 0x13d2202c24b091d 0xf1a11fc23f048e))) (q (q (w 0x7ec0d94423883e 0x7d620781a303ea 0x59612381650419 0xf7a0fdc00f0afd) (w 0x59c214440f84c2 0x15fe21e83de8853 0x3a225fc141097d 0x14c0374581819e)) (q (w 0xf4417c842e80a7 0xbe61eb854a80df 0x14a2a5c08f0991 0xbe4144405383f2) (w 0x6cc0ab857e83f3 0x36406a84c482af 0xeb431c828a81ab 0x6ce30180e881b3)))) (q (q (q (w 0x48e224829b0245 0x4ec02681f10aad 0x105e13484168aff 0x10fc18a83190249) (w 0x65425d81e6824b 0x131c10741818302 0x12ee11385b0887f 0xf822c4c43b07c5)) (q (w 0x940ba40398072 0x163630182128b17 0x14922c4c2b10b11 0xddc24d45918876) (w 0x10c076437788fe 0x14409a85568087 0x155e0f1823e88ff 0x1332275c4eb09f9))) (q (q (w 0xff42c444cd8046 0x14e0a2805287fb 0x3aa0a2c4a304f5 0x78c2b340eb80a2) (w 0x1626118856e8acf 0x165609d804d01dd 0x165e2fa84070c09 0x16aa0c7c3eb031d)) (q (w 0x195426545998942 0x17422cdc0ef09a6 0xab4163446f88de 0x1676058864c858f) (w 0xeac2cfc61d01d1 0x93a065c38f0196 0x941a7424f8706 0xa142ab8288871f))))))))) (q (q (q (q (q (q (q (q (w 0xfdc345455784da 0x7a413643f78772 0xee40b484b284db 0x90412684f48b47) (w 0xa14136828a8483 0x9b40d2823e84db 0x11dc23741a58aae 0x84c0db828a84db)) (q (w 0x4c14a41b7848e 0xaa415282ed001e 0x10e0668042848f 0xc742f883ef0bd9) (w 0xa561f98018819b 0x3b2176c64d0b09 0xc2c007418b8316 0xaac21b431d85e6))) (q (q (w 0x15c411785e289eb 0x16a61b983468aaf 0x16b62db82490aed 0x4c00480c30699) (w 0x132a009c427048e 0x6ce05381370366 0x29c1a6c58d01dd 0x85416444278492)) (q (w 0x29c2498202842b 0x7f427a42038492 0x25406142c986f6 0x3ae36e80ea8927) (w 0x104c24e828d076d 0xa361bd82c9068e 0xb361668071086d 0xeb2164c4130591)))) (q (q (q (w 0x1602190c32106da 0x704100436d826e 0xa140f484168383 0x79414542018516) (w 0xcbc29241e5849a 0xdac16e424d866e 0x131216ec3ab074e 0x10c4120407980f2)) (q (w 0x2e605c85708483 0x65219bc43909f1 0x7b427e8307077e 0x151c28d84e9064a) (w 0x4e412484e286d7 0x104e12585a0877f 0x104a1edc43b07b5 0x5f2209c12f04ee))) (q (q (w 0x11c430b417d82f6 0xe6c12183b4886f 0xd0404b81028487 0xed409381290692) (w 0xa841218247072a 0x174204bc2a9054a 0x7b41df410388da 0x4a61b78112824f)) (q (w 0x1742121c2f90899 0xaa62f1858f0c32 0x1440c681cf0329 0x95431641cf82c2) (w 0xee41fa83dc85f3 0xe5614b83548683 0x11b21cdc3f507a5 0x12a42d543d38496))))) (q (q (q (q (w 0x113623884c88873 0x3400380110991 0xa0a003c5a508e2 0x103c0e9400d8496) (w 0xe241aa401187ea 0x113a141c2ad074a 0x58426c41f983f2 0xedc08682cc874b)) (q (w 0xdec1ec82c90186 0x7c409d828a821b 0xb261be850683e3 0x1102166c44d0989) (w 0x76e1f083dd03b6 0xea1f0c62301e1 0xe4c01d4397872e 0x3b400080ee881f))) (q (q (w 0x165c0dd86128003 0x17fa226c2c30816 0xac4157860b08e6 0xabe1b883790a4a) (w 0x113e24686310645 0xd2a239c251026a 0x13a1e5c27d0796 0xce4292404f8282)) (q (w 0x8ac2da43398662 0x185411485b4891b 0x62e028818a893b 0x91c30582bb07b5) (w 0x1a241b0817f095e 0x14423e84670abe 0xd2c2fa81110792 0x541a4816b04b2)))) (q (q (q (w 0x32426f84770bfe 0xe8c2d7848d0ae2 0x89c2f1821f042e 0x1312064c5b50ba2) (w 0x91c057839f0076 0x119c344836104d6 0xd2c08883c908fa 0x541a4816b02da)) (q (w 0x2be1d185af0bfe 0x6a40df81c90885 0x87c23b80ae8223 0x3242c785d1042e) (w 0x12742da848d0ae2 0x89c2f140af8c2a 0x15c4057813f0193 0x2be30a85b5091a))) (q (q (w 0x41412383390799 0xd3c08c81170042 0x163c2b5837d017e 0x4d4097813b0b0a) (w 0x7da010c0c90256 0xb0c1e540c982fe 0x185c20f80c882d7 0x182c30983d903da)) (q (w 0x17d42cb827b0816 0x87c23d85d102d6 0x178c2d7815d07ca 0x11cc2c240c9844e) (w 0xd241b4837d02d7 0xabc16a416d883e 0x18141dd82a10766 0x185c254861302da)))))) (q (q (q (q (q (w 0x15c410f830108fa 0x32411385e30b5e 0x1cc19c83b482db 0x25c0828121038e) (w 0x45c08c834f0a62 0x163c2c2814706fa 0xc8c13384df04a2 0x654274850f0512)) (q (w 0x12a430981ed07e6 0x87c180847d0c2e 0x3240b685f500a2 0x180401082270bc6) (w 0x12742d7821b015e 0x16942da848d0ae2 0x11f2010c61502ba 0x13fa039c2c30796))) (q (q (w 0x185c0f683f30496 0x12a425185e30c26 0x130c0c840af895a 0x5d41fa860b02fe) (w 0x1cc1f280a3004a 0x82c0ae80af08fa 0x109a039c5af00a2 0x1cc2e840af826a)) (q (w 0xeec014817480e7 0x54c0ba40c9869e 0x5d2064c0c9004a 0xabc16a80670542) (w 0xdc419585af089a 0x17d4064837b0c2e 0x19e105857100e6 0x12b4040c27b0101)))) (q (q (q (w 0x1cc2fa80670bc6 0x95433840678ae2 0x53c2934073814e 0x5d40f781bf0ad6) (w 0x165c203841f02aa 0xb0c2d7815d07ca 0x15aa082c4ab0c26 0x107c0ba81ef0a4e)) (q (w 0x16bc0ae83bd07de 0x13a422c82d6822f 0x84426285010566 0x94058817f07d6) (w 0xee412c860b0146 0x45c30282a109e6 0x57414982910ba2 0x184c29284850b5e))) (q (q (w 0x19c30081050956 0xe04040820b0ae2 0x574039858506ea 0x202012c3690ae2) (w 0x962f180250c66 0x82c012827f0465 0xd5c1878524804b 0x3141ba838106b2)) (q (w 0x4fc05780ed0b0a 0x20614186c680e7 0xe0c30b824b0d41 0x2be1b480af0b0a) (w 0x1cc07680cf0bfd 0x1ce09f80af09a6 0x5f414d84eb0321 0x28c05280a90696))))) (q (q (q (q (w 0x1a840de8211048a 0x2be1f980510caa 0x2bc28b852b0101 0x162a040c051064a) (w 0x12ac23e83cb0806 0x29c09b86cc815f 0x20430b83830b0a 0x1441b485e70c1e)) (q (w 0x17fc0578613064a 0x174403985e308ee 0x57401285f500a2 0x18042b885af0416) (w 0x147a012c61500ce 0x28c14d84fd01a6 0x1440ae8349068e 0x19c300802507e6))) (q (q (w 0x1ce2b885af0c2a 0xd32040c029071d 0x11f2057c13f0496 0x28c05785e30956) (w 0x108420186170692 0x17d402880730c26 0x9404081750192 0x15c42d7820b02ba)) (q (w 0x9630a80670c02 0x20a033c4030221 0x1ce0a7808d061a 0x92430b84e10b09) (w 0x7240e282630496 0x8bc2f1820b02de 0x184c0f6818e815f 0x2bc28084e900ce)))) (q (q (q (w 0x574160860b02fe 0x5d411785e30b5e 0x1e2033c20b02de 0x52407d8083015a) (w 0x14fc1ce835680f3 0x3fc092815b048e 0x20e15083b901f2 0x11142c2866f0ad1)) (q (w 0x49407d8441016a 0x9242b2804e815f 0x15ac05781430b0a 0x178c2d7808300f2) (w 0x22a03cc13d08f6 0xfcc0fc40838496 0x137c041856903da 0x35403c40af8266))) (q (q (w 0xa842fa80af0b1e 0x182c09e811b0866 0x7240e3806708ea 0x5d40b781a9037e) (w 0x178c2d7820b02ba 0xd2a03cc5d1045e 0x1e603c80b70052 0x128c1bd808100cd)) (q (w 0x32033c0790c02 0x182c21c861303da 0x195426f850b08ea 0x92c05d820d0b1e) (w 0x19c23b86170bfe 0x178c03c86010ba2 0x5742d78025045e 0x137c041400d8c2a))))))) (q (q (q (q (q (q (w 0x1854118800c804b 0x1e60d0847c80cf 0x34041c22d0bc5 0x53417740af8c2a) (w 0xbba05dc60106fa 0x2c4064c4c5081e 0x174405d83390692 0x16142b5837d0102)) (q (w 0x4fc09a813b0c02 0x25406440d38256 0xce41a38349012e 0x52c25485a50766) (w 0xbfc1a340978c02 0x23405d8075099a 0x18040a58177012e 0x59c14f860480eb))) (q (q (w 0x15740f8856b00ea 0x195426382670a16 0x6742e8820d0116 0x34c105815d033e) (w 0x92c25486130ae2 0x1e430084a30c2e 0x107c2ae840480eb 0x8343028369098e)) (q (w 0x92c03a81690102 0x12a425186130c2e 0x1d603c815d0c02 0xeb2014c0290ced) (w 0xf14223829b0d22 0x140415383e702b2 0xb72045c5030a52 0x13dc2c283570712)))) (q (q (q (w 0x1314134859d01be 0x22c305803f0ba2 0x140c29485e70c1e 0x9b42ff81e903c6) (w 0xa140f8856b0052 0x15c4069815d0516 0x111425786550a16 0x2bc03a83a304fe)) (q (w 0x84006806700f2 0x16542b5408b8c2a 0x131429b80530bea 0x2042ce80a302ee) (w 0x161402d83830692 0x1114257808b0492 0x15c403c827f0416 0x19c05780750746))) (q (q (w 0x843028615001a 0x1312029c5030972 0x17d2040c0df01c2 0xd5c31f83890122) (w 0x69c27d81f30102 0x22e3078177036a 0xe240b886c50755 0x6a40e4835706b2)) (q (w 0xa40bb80810116 0x82c02d85d104d2 0x774309840d0312 0x92c165828b03a2) (w 0x14a428580530ad2 0x1e406985030caa 0x19c05780750ae2 0x14e30a8021001a))))) (q (q (q (q (w 0x92405182ed0c2d 0x57410682110496 0x14e01080af00a6 0x149203ac08105dd) (w 0xd5c13e835f073e 0x46c083408b8692 0xbd417e80c305b6 0x149412383470702)) (q (w 0x22c0cf839f073a 0x1d423b85ff06ae 0x174420480670416 0x84006805302d2) (w 0xf9c29140538c2a 0xd2405181530c0a 0xb1203ac3470536 0x136c28c80e909de))) (q (q (w 0xc941d585330a5a 0x28c03a85f507d2 0x1d61a3829b0692 0xc54045c1a90881) (w 0xaf40e983e302ee 0xe2403a860b0802 0x1674262803b007a 0x180435885ff0052)) (q (w 0x57425184a10ad2 0x4bc1c184850416 0x185404180790ae2 0xf62c78067001a) (w 0x8b42f1812f0049 0x18540ae803d0c2e 0x163c0338571001a 0x195428582a8804b)))) (q (q (q (w 0x8b42f182490426 0x15c409680a702ba 0x14c01285850b1e 0x1854010800d00ce) (w 0xc3c123400d8a92 0x861ab835906be 0x961ee831506a9 0x56a01ec3750b09)) (q (w 0x1cc00440398072 0x22029c38106ea 0x762004c38106ea 0x4dc2cd40678576) (w 0x29c12a821280e7 0x7cc134833680eb 0x20e0b0852280f3 0x11f420081070219))) (q (q (w 0x156411a82330946 0x25e253828c8123 0xee41cd40918122 0x2ee09b8316815f) (w 0x9242c283670c2d 0x2cc1a440c38496 0xee400e83408193 0xb7c1738386803b)) (q (w 0x35615282e481a7 0xe52071c39f01c5 0x37e1ab80e101be 0xd5406282ad0429) (w 0x13bc34a40e186ae 0x38607083890316 0xd1c0fe8071049d 0x8ca038c4a50706)))))) (q (q (q (q (q (w 0x2c424940f981b6 0x156404883d9021a 0xd8c23340918946 0x3ee04a809906ae) (w 0xd84010809d08cd 0xee407d83490696 0x27606d83568043 0x14402180010031)) (q (w 0xe4413b849e8003 0x10e16f82e28033 0xa5a07dc11f0a85 0xd5401d8357012a) (w 0x4160fe83490077 0xfb422486a70a85 0x4e42444107883e 0x4460598220821b))) (q (q (w 0x1f603e8331010d 0x2ba08bc247079d 0xee41238117063e 0xbc4290411987ea) (w 0xa2c142848f03a2 0x72055c0ab0a9a 0xfe42d1401d87ea 0x2761ce809c8237)) (q (w 0x42012c2bb0049 0x4c406540118772 0x4861f8836a8197 0xd22055c4110155) (w 0xe6408241258162 0x4ce1f88552825b 0x88a07ac0f5076d 0x57a0a1c1af096e)))) (q (q (q (w 0xffc0a841498572 0x74c16380ae829b 0x64c2b6817902ba 0x53e02885190d36) (w 0x4a201dc03b0ae9 0x362094c13904a2 0x36609c825106de 0x10cc20d814f0a89)) (q (w 0xfcc0f68325027a 0x94405583ac827b 0x55a055c13906de 0x53e1dc84810666) (w 0x3e2078397001d 0xf642ac80ad0599 0x54e359861282a3 0x16f2084c109090d))) (q (q (w 0x54c25585ab0b06 0x54e0a984ab084a 0xafa0aac4ab0881 0xec419d83b3020a) (w 0x52c03e808d03b6 0x15741eb81f10ac6 0x1dc2c381850336 0x174425784130022)) (q (w 0x6a42c482c10b26 0x107419981cd0b96 0x92c0b383d10386 0xfd41dc84290b9e) (w 0x8b42db82290962 0xee403780ae8023 0x414016406f87ea 0xd2410c81730cf6))))) (q (q (q (q (w 0x9840d6859306e2 0x74c1dc83f507be 0x8b416084af032e 0x18d4109407d8ba2) (w 0x35420e80a300ee 0x92c03e81fb022e 0x12c416085cf095e 0x57411685b70452)) (q (w 0x65c1ef81d30622 0x4a03ec3b907ea 0x16740fd811705fa 0x16fc0c182cd0042) (w 0xf7c188807d04da 0xfd41dc819703a6 0x4e08d82290462 0xd24166809908cd))) (q (q (w 0x125413685bf0306 0x4c1e8806f0922 0xb041fa83b90236 0xaf401640138022) (w 0x74c23382070992 0x45c08d8197029e 0x454229843b07a2 0x12a40ab85d10b82)) (q (w 0xfd41dc80110026 0x16fa008c2c10b26 0xe41a9401388de 0x22408c402d857a) (w 0x132401081fb048e 0xfd4008802d004a 0xa425940118772 0x4c1fa83b90022)))) (q (q (q (w 0x4e121828a8023 0xc941f9812309f9 0xfd41dc81150866 0xc940f680128043) (w 0x92c09f81128027 0xa6c08f852a805b 0x4141c483470756 0x14fc01b857c8073)) (q (w 0x10cc1f185870ac6 0xbcc0c280cb0afe 0xb34051810705be 0x7f41a482ab05f6) (w 0x49419282c3068e 0x16fc2e181290aee 0x92c01683690072 0x4fc00385cf083e))) (q (q (w 0x8a4258822d0b6e 0xfb420082310ade 0x172c19280110b86 0x152c218402d8b82) (w 0xf5c2b181a5007e 0x14cc02680450092 0xaac1d585510086 0xd1c0fe83890536)) (q (w 0x4fc2e3825d020a 0x15bc16182290962 0x442e183ed0462 0xde2e885c1064a) (w 0x9e405384db0d85 0x139c0fd85770a66 0xda41bf838306e6 0xb423785bf006e)))))))) (q (q (q (q (q (q (q (w 0x15bc09f85cb000e 0x8b42db85c10462 0x15da016c2290962 0xde05180a70c9a) (w 0xca416c80650ac5 0x10cc00c40398636 0x61429b83e30b0e 0xd240fe8509059a)) (q (w 0x18a429983a906d2 0x14e41c484d109b6 0xbaa00cc2b50072 0x6141bb83e30116) (w 0x142423682cd047a 0xe741a485870926 0xa8c18481fb06e6 0x39c020825b05b2))) (q (q (w 0x14e406280370032 0x16fc31f82b50a2a 0x172c008826d0ba2 0x1004118856f027e) (w 0x12c411685b70b82 0x12bc01685bd0452 0x66116840108fa 0xbe405182e90aed)) (q (w 0x1dc2ae84c7041e 0x128c2e7841f0496 0x8a42c484b108fa 0x172c11685b70032) (w 0x6600884010b86 0xdf409281fd0599 0xac01786c90b82 0x1d413a85770302)))) (q (q (q (w 0x13b4263851d031a 0x5841e1853d0a76 0x107c1f785c70962 0xa7a016c5a700a2) (w 0xd3c11e829b03ae 0x161c0a380bf0a62 0x136c035852f0aee 0x170c20f83ef07ae)) (q (w 0x169c0f680510586 0x117423f8576805f 0xa6c1a780a3017e 0xfbc017853d0782) (w 0x7b42e1841f090a 0x4bc2d0402f8b4e 0xb242c3845d09be 0x121401785bf025a))) (q (q (w 0x15da017c5c3083e 0xbc1b4837d08e6 0xbe2e1841f0b4e 0x135c2a285190001) (w 0xc940948121060e 0x107c1f78015027e 0x1702000c20b00a2 0x89c2db8001005e)) (q (w 0x169c2e1825d005a 0xa7c318806a8003 0x2016c45d0aee 0x172c00c800707aa) (w 0x49416640018022 0xa1c07840078472 0x169c1f7800706d2 0xbe00885c3083e))))) (q (q (q (q (w 0x12d426380a50995 0x114426781e70a7a 0xb5c18d80470536 0xae402a81490302) (w 0x13942a1802f0056 0x9141d285630aee 0x58426e81ef04aa 0xfbc2e3825d07aa)) (q (w 0x442e1841f0b4e 0x12ec257402f87fe 0x172c2428019005e 0xe8c00085bd04f6) (w 0x7b4164802c805f 0x170425685b70466 0x42de827b005e 0x172c00885c3090a))) (q (q (w 0x607280190b4e 0x12942e884990465 0x169c0a2827b0b82 0x173c07280110032) (w 0x128c286402d8002 0x15da017c0150b82 0xdc03885c100e6 0xbc2588233012e)) (q (w 0xb42de826d00a2 0x442e180190b4e 0x600085cf01ca 0xd4c0a883bf0b81) (w 0x173c1b3857703da 0x170c2e585b70376 0x161c08185c0805b 0xb406e80f902a2)))) (q (q (q (w 0x11bc2df83670b5a 0x8bc2db81bb0b9e 0x42b786750456 0x169c2e580110b86) (w 0x2b426440018032 0x29c21f40198aea 0x92c245402d84aa 0xde02880e0805f)) (q (w 0x170201cc01706b1 0xfe00083fb0626 0x11e11580150add 0x9e42b980b70031) (w 0x161c07c809d06a6 0x17442db823307a6 0x11bc2df847d0956 0x41fd80110416))) (q (q (w 0x660c482c3007e 0x4423780470961 0x169a00cc03f0032 0x169a026c0190b12) (w 0x15da032c019045a 0x13241c480b1021a 0x153c2c980df0aea 0x7fc02e81a280e3)) (q (w 0xc9c1aa8563002e 0xda435186a50712 0x161c03881fd0052 0x11bc2df85d107a6) (w 0x4fc11484b10496 0x169c02680650b6e 0x41fd82c30032 0x7ea00bc011007e)))))) (q (q (q (q (q (w 0x8ca00cc32d066a 0xff40cd85a7008e 0x158414e80f303f6 0xfc0088019029a) (w 0x18fc000844502a6 0x12c2008c5bf0b7a 0x137c1e9845f0372 0x441af839d0b0e)) (q (w 0x54c2db803f0a72 0x16f42df85d1088a 0x8ca008c001002e 0x5e01a826501ee) (w 0x173a008c46f0021 0x600080110b32 0x184a008c57f0ad5 0x184a00cc601027a))) (q (q (w 0x8600e84530042 0x68c1f181f50895 0x8f40c281830476 0x28c2848681059a) (w 0xd7c1b282710692 0x1804050858f08aa 0xc241d880810a4a 0x96c15b82d90546)) (q (w 0x178c118827b0b4a 0x12c400083ff045a 0x18fc29c800d0452 0xd7c2924029856a) (w 0x142418a834904fa 0x1840cd84c507c6 0x14e415a802900b2 0xa600082ef07fe)))) (q (q (q (w 0xa9c31b83ef0845 0x8cc280827f02a6 0x28c05681610996 0xd1c1a484b10536) (w 0x149201ac4790192 0xdd41c0824d085a 0x7bc12a856b0b0a 0xfbc26e860102c2)) (q (w 0x155c31b84b1083e 0x9fc1138153095a 0xffc13d82c308f2 0x16bc00683f70c0a) (w 0x1414177403f8052 0x7ac08740478466 0x72c20a404d8096 0x33c026856a80b3))) (q (q (w 0x12bc09f8015067a 0x1762f183b30c02 0x125c02e81b105b1 0x2cc2b88221047a) (w 0xfc023822b040a 0x181401485af006a 0x9ec1ff800d07ee 0x702023c0010586)) (q (w 0x6641f1845703aa 0xb240b5405d851e 0x9ec30984af083e 0x16bc00683f70c0a) (w 0x15c430b85e30052 0xe2c05540618456 0x188c28885330742 0x161426984b909b6))))) (q (q (q (q (w 0x95c1ad80cf01da 0x10f42c8813f002a 0x18421c845b0c02 0xb4c167805900ba) (w 0x2cc044857104fa 0x2c2d2825d0456 0x178c023804106d2 0xd424b8617051e)) (q (w 0xb0c1ff80290b5e 0xfdc302827b0002 0xff42924059801a 0x61c1ba83810c26) (w 0x12c412f80d10376 0x125c2f1861700b2 0x16bc01a800b051e 0x341fb86050052))) (q (q (w 0x44202cc2c304f6 0x10e4309405d840a 0x155402783ef0c02 0x15ac32a81eb0a16) (w 0x8cc061806309aa 0x16bc1fb86050bc6 0x12c402380410052 0x13e006805900ba)) (q (w 0x6440be80a90211 0x1364129824509ca 0x18dc20f83ef09ba 0x13c13f81530aae) (w 0x16402e84b102c2 0xd41b480470082 0x412e8479011e 0x181413d82c30c1e)))) (q (q (q (w 0xa42d7800d07ee 0x17c02a84c4806b 0xd240518522808f 0x1c15c82d70536) (w 0x15ac2c28047007e 0x13740b081ef04aa 0x12c420f83ef0c02 0x54c25685570c6e)) (q (w 0xb0c23c827f044e 0xfdc30283ff04f6 0xd401485af001a 0xdb42318306800f) (w 0x5424d8585083a 0x12c405c821d0a26 0xdcc1a480a30106 0x180425783ef08c2))) (q (q (w 0xcec309829b03b6 0xb5c18d832f049a 0x415c814900f6 0xfdc30283ff04f6) (w 0x178c01485af001a 0x16a4257403f800e 0xb6c19e824d0676 0xffc01f82cd0546)) (q (w 0xfe003803504f6 0x14d41a780c10465 0xc6c06c8600809f 0x16a430b83b300ab) (w 0x2417a85850a4a 0xae415882cd009e 0x15ac0f582db05ae 0xf2004c5e30b5e))))))) (q (q (q (w 0x12bc196852500aa 0xf61d985e30c2e 0x119411081270961 0x15a418e8585022a) (w 0x12141b98383092e 0xecc1a28601007a 0x7ac00683f70c0a 0xa742f185af0ad6)) (q (w 0xa8c16682b905b2 0xa4003803f0012 0x13e1ff803504f6 0x2e4067804b0981) (w 0x5e41a480a30106 0xc2c29c83e30bfe 0x15a41a183ef0612 0xfdc30284850856))) (q (q (w 0xa6c2d781eb001a 0xb3415c82d9053a 0x9ec01480090546 0x13c1ff80350002) (w 0xfc2b586010282 0x8ca025c0070bc6 0x16141a480b5017e 0x7ac025861700aa)) (w 0xb642f185af0ad6 0x2415182cd0572 0x9ec0148007007e 0x12e02783ff006a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16711999542),(3,1121523314298724478),(4,349848825492336832584441365173075786662014),(6,1351806),(7,123709488201863),(8,356564816646800339159262371860),(9,2292184664665857668310315525546016),(10,8412530502476195242009),(11,7342668924834706268297),(12,41377089719107900362760205326646321177),(14,1121527164602982526),(16,4103783609701535200741770329151901454330830856),(18,1044962122311327951),(20,1121523314298527870),(22,1950127361685168153),(23,1711436584052072501),(26,1121523314298347646),(27,532345652543052176969934569497),(28,9187518998429987684449),(29,8412715214939754872964),(30,5213203256719142322188903022313520),(31,9187518990731929780350),(33,123160269267102),(35,905303799182205054),(37,9187519003380071596158),(38,19647258362691747821305873),(41,547227834528895546174341185669),(45,1753214),(51,127008694264015),(52,16711360564),(53,11806479192864883712025),(54,131957436063918),(55,76171514195261264894460068),(60,18611342037358057015839153180461301776),(63,138555311235258),(64,968361341193584766),(65,3837377668280903606292),(66,1884215),(68,13154820243),(72,626472923923402155503719448728),(73,194067829268500),(77,1884214),(79,123709890215964),(87,1121523316177797284),(92,81922072412184),(93,2109610787560103656660682154418201),(97,689120016582811701),(100,14765432979),(102,1080989268317118505),(105,1135030266232430748),(107,968358042658701438),(113,67405547475795967481102470),(117,215423631761244696245591810068),(122,9445746396615687741589),(125,1661887643107762244),(127,1044962122310688903),(128,111225344855152483302244369),(130,122060556394658),(146,14765236371),(147,34155881083301065054822429),(150,1013430876867149983),(153,89464237222577361335427080),(161,2292093043198753985496359578574870),(162,1139547610426384585),(170,9482747981599390310574),(173,8560329705973257404550),(177,89464348029139843910148101),(178,1387164214929825837),(185,137454457495730),(217,30528955852333008499712022),(219,96725429056282854917668884),(221,4612194980714980483113),(230,138554573168781),(231,732891939054826197901163962393),(233,1121523316177813670),(240,61151911480016112704235382378603331625),(242,11806208965891655467037),(254,1802373),(256,1000352269977598010409483690016),(257,3578961113414436593686),(260,102266662445202),(287,14905446628856040955950),(288,2150098845719558013830938960642052),(291,125908712800453),(302,67),(304,131957435981998),(310,87),(313,2924853),(316,14430101654),(317,140754200355017),(330,99136086532888357612363801),(332,37782658434060211594895401),(339,3481957),(341,1026932878649892996),(352,140754200355045),(357,96718677692073663508422681),(358,9798992004),(368,29319919473846178935898120),(375,14362329143),(384,139104932921569),(387,111225344855152482161532969),(400,12986944719391476154397),(425,127008022642823),(450,11806208974138932191257),(454,1080943083862237225),(464,12987070831177568067609),(466,15385071003414905135145),(491,3547457),(492,16980385940),(496,1878069771674361948),(507,127008962584740),(519,123709756727431),(523,14905446628856175190060),(524,8412530502474114867225),(529,107599010140684363212816420),(533,139104932995273),(535,1135039063399170220),(536,1823994134176776196),(538,11806353092076257116189),(539,16912449591),(540,136905372786913),(544,131957436039342),(551,309519165960660268824102510624),(577,3383583),(600,1474612),(604,3514649),(606,13134644792564009181220),(607,12986944727637813633041),(610,80273342496894),(611,3547445),(613,1387164214124421140),(620,1878060425221546020),(621,3547417),(622,4612194980714644938793),(628,3481897),(632,2031736),(635,1842030525603495980),(638,99136086640987943144554504),(653,3481929),(656,262470492037476332793191841836),(658,119860593524862),(660,3514721),(675,3481969),(679,127008022716551),(683,136897653899288),(691,96718234970215894479134745),(692,1157562001888608368),(697,1026940575633965204),(698,125357748551812),(700,8412697195593711812805),(701,125357748822163),(719,1589788262325731348),(725,140754200436967),(791,3416349),(795,1157494381789249600),(799,127008023060630),(808,1589806406750830624),(810,3416373),(813,136899466346536),(820,563000534983155732),(852,12987016787981905764384),(871,864776896871931929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2355589,get4 s2355589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2355589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xfbc20f80fb060d 0x51421c84370c26 0xae416c831b0096 0x2414d82a3059a) (w 0x9ec1ff8001007e 0x16bc00683f70c0a 0x1c2f180350052 0xfe1d983468013)) (q (w 0xd2c019801b0989 0x10ac1a1830b07c6 0xfc1a382f5007a 0xffc13d82d105a6) (w 0x24023856b03d6 0x178c01485af006a 0x8f4026401b800e 0x5c1a540338442))) (q (q (w 0xa41ff85a505aa 0x5e00d8009000e 0x16bc00683450065 0x3fc23280290466) (w 0x11c2b5813b07fe 0x17fc06780070bc6 0x15c2b880310c7e 0xd400b82a3098a)) (q (w 0x40200dc0010012 0x126c1f78601083a 0x1ac30b8569028a 0x135c25c85470a22) (w 0x87405f80e70b0a 0x33c00d83490146 0x118431f813b0bfe 0x3fc01885710466)))) (q (q (q (w 0x5c15184c500ae 0x104023856b03d6 0xd400385e30012 0xfdc30280290b5e) (w 0x3400083ff04f6 0x6406684fc800f 0x1c2fa80510c26 0x8dc29040098c02)) (q (w 0x77c1d6830506ba 0xdbc1d0810b086a 0x16ac2b4825100d6 0x7941908009088a) (w 0x18bc28d85110a66 0x134c26b84b909b6 0x1614367805101de 0x97410580bf0172))) (q (q (w 0x180400385f50c1e 0x8ca00bc5e30146 0x20a00cc18901ca 0x6e00385f507e2) (w 0x107422980130c25 0x7416083d10866 0x6c30283b907ea 0x30c05a85850272)) (q (w 0x5c25880190ae2 0x180400385f5001a 0x68a009c5e30146 0x33c0ee85ff0072) (w 0x3a41458041018a 0x195425c850b01de 0x34125820f0a06 0x4fc11484b10002))))) (q (q (q (q (w 0x5e20082310ae2 0x80411f84170acd 0x3a40db80c70862 0x1141eb84db098e) (w 0xeac17085330092 0xc942ff81050712 0x4fc00b856904da 0x8c423e84b10ae2)) (q (w 0x4c2d784010452 0x1694000825d0146 0xa6c00385f50c1e 0x4e1a486010bc6) (w 0x58c14080fd0481 0x120c2748511023a 0x134426b84b902f6 0x9c430280e70286))) (q (q (w 0xe242c78247018a 0x4b4033840f06a6 0x4d413685ff020a 0x13142c280510056) (w 0x28c01380bf0172 0x16bc1f981ed0692 0x97410582290192 0x17d430785a50002)) (q (w 0x10e430985e3000e 0x3d404840198026 0xbcc0dd86170946 0xe4c12385790c0a) (w 0x1c2d2810500ce 0x4c21c86130bc6 0x6e02d80190962 0xe142c7812d05dd)))) (q (q (q (w 0x92c10786550a16 0x8c418085710c2e 0x28c00d85af0802 0x6425880130b4a) (w 0x2009c0010bc6 0x6e2ff801988ee 0x145a009c0130691 0x155c20f8295074a)) (q (w 0x17d41f982c10c0a 0x15040f04027800e 0x12ac2d5402989ee 0xf1c22382948057) (w 0x13a428d82a70266 0x1440b084cb0a02 0x155c2d786050962 0x8b416083e5044e))) (q (q (w 0x9fc00385f508fa 0x108a018c02b0c26 0xce0b084cb04e6 0x1bc01281a902a9) (w 0x341dc83f5003a 0x15c2012c4a50056 0x2b415685850176 0x2042628359024a)) (q (w 0x9415580430a9e 0xc9411685af07e6 0x184c01884ad0c02 0x7f405183890056) (w 0x642ff8349020a 0x1c2fa85a50026 0xcc25840138536 0x92019c015004b)))))) (q (q (q (q (q (w 0x18040198571044a 0x8b425686370b5e 0xfb414d847904fe 0x9600385f50c0a) (w 0x163c1d482710ca1 0x4e41aa80db0712 0x15cc2c282bb04f2 0xc9425783730706)) (q (w 0xda400385f50746 0x7b40008013068a 0x15ca019c6130bc6 0xda01ac37100ce) (w 0xfb401985710d9e 0x184c30083250c0a 0xd425783830bea 0xce0098007068a))) (q (q (w 0x16bc1aa823101c5 0x15cc01982bb04f2 0x9401a84af06e6 0xc002861306a2) (w 0x4c00383450aea 0x12bc128809e8007 0x6a002c6170bc6 0x4ec22740038006)) (q (w 0x15ac2f180050ae2 0x82404382270456 0x16bc0ad800b01fe 0x2e30b861306d2) (w 0x178c00280870021 0x8c4116819b0ae2 0x74c18c81730016 0x1b4130844100fe)))) (q (q (q (w 0x10bc0d481ab0386 0xf4420e8495039a 0xc1dc83f5003a 0xbdc00385f5001a) (w 0x22001c6130026 0x145c2b8806b013e 0x12c41f0822b0a16 0xda414d81ed0376)) (q (w 0xc2002c6130026 0x1a2004c0030536 0x4e401b8571024e 0x18042c285ff064a) (w 0x185c1ec838304da 0x24002c5e3000a 0xf9420086050b5e 0x184c001847d0582))) (q (q (w 0x4c1a280070bea 0x2612586688007 0x10641dc802107a1 0x3bc26b851b0a8e) (w 0x8ac2b88051027e 0x5c2d780090962 0xac30085690bc6 0x11141fd84390b56)) (q (w 0x17d400680010006 0xe0098369000e 0xee400e845307a1 0x15c2004c3fb001a) (w 0xa64258822b0832 0x9bc03c40118c0a 0xb2c1458165097e 0x156c1eb84c70a52))))) (q (q (q (q (w 0x4fc125802f0aba 0x8c411485710962 0x2430280110b5e 0xac30085690bc6) (w 0x422284390b56 0xa6c00385f50c1e 0x15c2004c01306d2 0xdf41188585014e)) (q (w 0x12140dd84af0b5e 0x15c2008c5e30c26 0x161405381270cb6 0x185c1ec83830c02) (w 0xc00983450022 0x462f180090c26 0x8a42d7803300b5 0x2430280110962))) (q (q (w 0x23409586a88023 0xe3402980d3067e 0x14ac2a1845103ba 0x18041f0841f064a) (w 0x129425686370b5e 0x8c008827f045a 0x18142ba83ed003e 0xda400385f508f2)) (q (w 0x184c00982f7068a 0x29c04f40118012 0x8b42b884b1095e 0x5cc00582310452) (w 0x984220807f0632 0x6a40d581c300da 0x107424a81cd085e 0xee41fa801d07a2)))) (q (q (q (w 0x4c17b800d0022 0x17d2005c0090006 0x184c1a28007000a 0xb0430283e50012) (w 0x2c23e84010b5e 0xc9401340058026 0xd41c186010c2e 0x6405385ff0b0a)) (q (w 0x9fc11385570962 0xb0420085af000a 0x24309800b08fa 0xa6c00983450006) (w 0xa2001c0070bea 0x9142728543039e 0x58426e84d904a6 0x183c11385570962))) (q (q (w 0xc0c20f83f104fe 0x180430b8525064a 0xdf41c183750702 0x17d411685af07aa) (w 0xc0578605000e 0x3140d94005801a 0xdfc292860104f2 0x12f430b837306f6)) (q (w 0x3ac28085ff054e 0x12c40b080a70996 0x142c282270aae 0x16bc1f8827f0002) (w 0x181400385f5045a 0x160068003015e 0x160028003068d 0x1600285ab0c25))))))) (q (q (q (q (w 0x18042628379001d 0x8cc00a80890182 0x262d785ff01ca 0x2dc06b83530989) (w 0x242b8800b815a 0xd2c23e83470802 0x2bc00280190bfe 0xe9a002c00d0006)) (q (w 0x3142c781310b3e 0xda405183530a9e 0xd1c1d786010712 0xd2c0058571000a) (w 0xb429940098006 0x4dc1bf83a70c2e 0x12c413c85850a4a 0x13142bd80950162))) (q (q (w 0xd7c1d786010012 0x1c2d2803b0712 0xda4002800d015e 0xd2c0058571068e) (w 0x95404940078006 0xdfc09b8617074e 0xd7c1d785250c02 0xda413c83570712)) (q (w 0x178c11685ae8013 0x2bc30282030366 0x161400480c5001a 0x1c06084b1017a) (w 0xd2c051800b0ae2 0x160028003068e 0x19c1b883790a49 0xc1a380050c02)))) (w 0x600084710036 0x13c4000809b010a 0x2001c46b0003 0x185d108d2)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h59 h64 h91 h92 h105 h106 h108 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2355589 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1230,Z2682,(R Z4140 u127 127)⟩,⟨Z396,(R Z1627 u28 28),(R u121 Z3150 121),Z396⟩,⟨Z622,(R u101 Z1941 101),Z3568,Z622⟩,⟨Z962,(R u106 Z2373 106),Z3956,Z962⟩⟩,⟨⟨(R u65 Z67 65),(R Z1339 u122 122),Z2790,(R u65 Z67 65)⟩,⟨(R Z455 u105 105),(R u106 Z1752 106),Z3301,(R Z455 u105 105)⟩,⟨Z763,Z2022,Z3668,Z763⟩,⟨(R u92 Z1030 92),(R Z2432 u127 127),Z4014,(R u92 Z1030 92)⟩⟩,⟨⟨Z141,Z1503,(R Z2856 u127 127),Z141⟩,⟨(R u106 Z505 106),Z1814,Z3331,(R u106 Z505 106)⟩,⟨Z797,Z2060,Z3825,Z797⟩,⟨(R u85 Z1104 85),(R (R Z2562 u49 49) u58 58),(R Z4056 u91 91),(R u85 Z1104 85)⟩⟩,⟨⟨Z183,Z1549,(R u121 Z2939 121),Z183⟩,⟨Z556,(R u101 Z1890 101),Z3501,Z556⟩,⟨Z898,(R u101 Z2310 101),Z3881,Z898⟩,⟨Z1189,(R Z2644 u123 123),Z4076,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1282 u91 91),Z2688,Z4152⟩,⟨Z403,(R (R Z1631 u28 28) u64 64),(R (R (R Z3180 u58 58) u61 61) u64 64),Z403⟩,⟨Z692,(R u101 Z1986 101),Z3614,Z692⟩,⟨Z989,Z2382,Z3966,Z989⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1435 92),Z2797,(R u65 Z71 65)⟩,⟨Z473,(R u106 Z1758 106),Z3307,Z473⟩,⟨Z775,Z2031,Z3758,Z775⟩,⟨(R u85 Z1060 85),(R Z2459 u64 64),Z4019,(R u85 Z1060 85)⟩⟩,⟨⟨Z156,Z1512,(R Z2880 u64 64),Z156⟩,⟨Z518,(R Z1843 u44 44),Z3372,Z518⟩,⟨Z808,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3830,Z808⟩,⟨(R u85 Z1109 85),Z2577,(R Z4060 u91 91),(R u85 Z1109 85)⟩⟩,⟨⟨Z191,Z1554,(R u59 (R u57 Z3000 57) 59),Z191⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1898 101),Z3512,(R (R Z588 u28 28) u44 44)⟩,⟨Z925,Z2329,Z3914,Z925⟩,⟨Z1197,Z2653,(R Z4102 u127 127),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1312 u25 25) u28 28) u58 58),(R u37 (R u21 Z2710 21) 37),(R Z4161 u127 127)⟩,⟨(R u1 Z408 1),(R u92 Z1650 92),Z3186,(R u1 Z408 1)⟩,⟨Z713,(R u101 Z1996 101),Z3618,Z713⟩,⟨(R Z1013 u28 28),Z2392,(R Z3985 u91 91),(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1440 92),Z2804,(R u65 Z116 65)⟩,⟨(R u106 Z492 106),Z1797,Z3318,(R u106 Z492 106)⟩,⟨Z784,Z2046,Z3763,Z784⟩,⟨(R u85 Z1073 85),Z2469,(R Z4034 u91 91),(R u85 Z1073 85)⟩⟩,⟨⟨Z161,Z1516,(R Z2885 u64 64),Z161⟩,⟨Z531,Z1851,Z3432,Z531⟩,⟨(R u21 (R u1 Z836 1) 21),Z2170,Z3866,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1131 21),(R Z2589 u122 122),(R (R Z4064 u91 91) u127 127),(R u21 Z1131 21)⟩⟩,⟨⟨Z288,Z1559,(R u59 (R u57 Z3012 57) 59),Z288⟩,⟨(R u92 Z594 92),(R u37 Z1908 37),Z3519,(R u92 Z594 92)⟩,⟨Z931,(R u106 Z2356 106),(R Z3939 u127 127),Z931⟩,⟨Z1202,Z2663,Z4110,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u92 Z1317 92),(R u101 (R u85 Z2745 85) 101),(R u1 Z44 1)⟩,⟨(R u65 Z440 65),(R u101 (R u65 Z1704 65) 101),(R Z3205 u122 122),(R u65 Z440 65)⟩,⟨Z723,(R u101 Z2000 101),Z3654,Z723⟩,⟨(R u92 Z1020 92),Z2415,Z4001,(R u92 Z1020 92)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1487 85),Z2832,(R u65 Z128 65)⟩,⟨(R u106 Z501 106),Z1801,Z3323,(R u106 Z501 106)⟩,⟨Z793,Z2052,Z3780,Z793⟩,⟨(R u21 Z1078 21),(R u121 Z2516 121),(R Z4051 u91 91),(R u21 Z1078 21)⟩⟩,⟨⟨Z177,Z1542,Z2907,Z177⟩,⟨Z543,(R Z1869 u108 108),Z3437,Z543⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3876,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1167 85),Z2636,Z4071,(R u85 Z1167 85)⟩⟩,⟨⟨Z331,(R (R Z1601 u91 91) u127 127),Z3052,Z331⟩,⟨(R u92 Z608 92),(R u101 Z1937 101),Z3545,(R u92 Z608 92)⟩,⟨Z936,(R u106 Z2366 106),Z3946,Z936⟩,⟨Z1220,Z2677,Z4128,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1268 121),Z2684,Z4144⟩,⟨Z400,(R (R Z1628 u28 28) u64 64),(R Z3155 u127 127),Z400⟩,⟨Z645,Z1958,Z3569,Z645⟩,⟨Z969,(R u106 Z2374 106),Z3959,Z969⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1362 u25 25) u28 28),Z2792,(R u65 Z68 65)⟩,⟨Z459,(R u106 Z1753 106),Z3302,Z459⟩,⟨Z771,Z2025,Z3670,Z771⟩,⟨Z1038,Z2435,(R Z4015 u127 127),Z1038⟩⟩,⟨⟨Z149,Z1504,(R Z2858 u127 127),Z149⟩,⟨Z506,Z1818,Z3333,Z506⟩,⟨Z804,Z2061,Z3827,Z804⟩,⟨(R u85 Z1106 85),(R (R Z2563 u49 49) u58 58),(R Z4057 u91 91),(R u85 Z1106 85)⟩⟩,⟨⟨Z185,Z1550,(R u121 Z2941 121),Z185⟩,⟨(R Z559 u91 91),(R u101 Z1891 101),Z3508,(R Z559 u91 91)⟩,⟨Z899,(R u101 Z2316 101),(R Z3902 u91 91),Z899⟩,⟨Z1191,(R Z2645 u123 123),(R Z4078 u127 127),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1288,Z2690,(R Z4153 u127 127)⟩,⟨Z404,(R (R Z1632 u28 28) u64 64),(R (R (R Z3181 u58 58) u61 61) u64 64),Z404⟩,⟨Z694,(R u101 Z1987 101),Z3615,Z694⟩,⟨Z996,Z2387,Z3977,Z996⟩⟩,⟨⟨Z88,(R u92 Z1436 92),Z2798,Z88⟩,⟨(R Z484 u42 42),Z1761,Z3308,(R Z484 u42 42)⟩,⟨Z777,Z2042,Z3759,Z777⟩,⟨(R u85 Z1062 85),(R (R Z2460 u44 44) u64 64),Z4024,(R u85 Z1062 85)⟩⟩,⟨⟨Z158,Z1513,(R Z2881 u64 64),Z158⟩,⟨Z519,(R Z1844 u44 44),Z3388,Z519⟩,⟨Z812,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3832,Z812⟩,⟨(R u85 Z1111 85),Z2583,(R Z4061 u91 91),(R u85 Z1111 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1556,(R u59 (R u57 Z3003 57) 59),(R Z270 u5 5)⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1901 101),Z3514,(R (R Z589 u28 28) u44 44)⟩,⟨Z927,Z2333,(R Z3917 u127 127),Z927⟩,⟨Z1199,Z2654,Z4104,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1314 u28 28) u58 58),(R u37 (R u21 Z2716 21) 37),(R Z4164 u127 127)⟩,⟨(R u1 Z417 1),(R u92 Z1651 92),Z3187,(R u1 Z417 1)⟩,⟨Z717,(R u101 Z1997 101),Z3619,Z717⟩,⟨(R Z1014 u28 28),Z2409,(R Z3986 u91 91),(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z117 65),(R u92 (R Z1441 u91 91) 92),Z2806,(R u65 Z117 65)⟩,⟨(R u106 Z495 106),Z1798,Z3320,(R u106 Z495 106)⟩,⟨Z787,Z2048,Z3764,Z787⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2475,Z4040,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z173,Z1518,Z2887,Z173⟩,⟨Z538,Z1857,Z3433,Z538⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2192 u41 41) u44 44),Z3868,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1156 85),(R Z2591 u122 122),Z4066,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1560,(R u59 (R u57 Z3013 57) 59),(R Z296 u69 69)⟩,⟨(R u92 Z599 92),(R u101 Z1932 101),Z3521,(R u92 Z599 92)⟩,⟨Z932,(R u106 Z2361 106),Z3940,Z932⟩,⟨Z1205,Z2666,Z4112,Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u92 Z1325 92),(R u101 (R u85 Z2746 85) 101),(R u65 Z63 65)⟩,⟨(R u65 Z443 65),Z1712,(R Z3209 u122 122),(R u65 Z443 65)⟩,⟨Z724,Z2011,Z3656,Z724⟩,⟨(R u92 Z1023 92),Z2417,Z4002,(R u92 Z1023 92)⟩⟩,⟨⟨(R u65 Z129 65),Z1496,Z2838,(R u65 Z129 65)⟩,⟨Z502,Z1808,Z3325,Z502⟩,⟨Z794,Z2055,Z3782,Z794⟩,⟨(R u21 Z1080 21),Z2537,(R Z4052 u91 91),(R u21 Z1080 21)⟩⟩,⟨⟨Z178,Z1543,Z2908,Z178⟩,⟨Z545,(R Z1870 u108 108),Z3439,Z545⟩,⟨(R u85 (R u65 Z875 65) 85),Z2276,Z3878,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1168 85),Z2639,Z4072,(R u85 Z1168 85)⟩⟩,⟨⟨Z334,(R (R Z1602 u91 91) u127 127),(R u92 Z3096 92),Z334⟩,⟨(R Z613 u108 108),(R u101 Z1938 101),Z3546,(R Z613 u108 108)⟩,⟨Z941,(R u106 Z2367 106),Z3948,Z941⟩,⟨Z1221,Z2678,Z4129,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1271 121),Z2686,(R Z4147 u127 127)⟩,⟨Z401,(R (R Z1629 u28 28) u64 64),Z3158,Z401⟩,⟨Z648,(R u37 Z1960 37),Z3570,Z648⟩,⟨Z972,Z2375,(R Z3960 u127 127),Z972⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1432 92),Z2793,(R u65 Z69 65)⟩,⟨Z462,(R u106 Z1755 106),Z3303,Z462⟩,⟨Z772,Z2028,Z3716,Z772⟩,⟨(R u21 Z1044 21),(R (R Z2456 u44 44) u64 64),(R Z4016 u127 127),(R u21 Z1044 21)⟩⟩,⟨⟨Z150,Z1507,Z2859,Z150⟩,⟨Z512,(R Z1839 u44 44),Z3337,Z512⟩,⟨Z805,(R u106 Z2161 106),Z3828,Z805⟩,⟨(R u85 Z1107 85),(R (R Z2565 u49 49) u58 58),(R Z4058 u91 91),(R u85 Z1107 85)⟩⟩,⟨⟨Z186,Z1552,(R u121 Z2943 121),Z186⟩,⟨Z565,(R u101 Z1892 101),Z3509,Z565⟩,⟨Z901,(R u101 Z2317 101),Z3903,Z901⟩,⟨Z1193,Z2647,Z4100,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1310 u25 25) u28 28) u58 58),Z2691,Z4159⟩,⟨Z405,(R u92 Z1644 92),(R (R Z3182 u61 61) u64 64),Z405⟩,⟨Z709,(R u101 Z1988 101),Z3616,Z709⟩,⟨(R Z1010 u28 28),Z2388,Z3979,(R Z1010 u28 28)⟩⟩,⟨⟨(R u1 Z90 1),(R u92 Z1438 92),Z2802,(R u1 Z90 1)⟩,⟨(R u106 Z489 106),Z1765,Z3309,(R u106 Z489 106)⟩,⟨Z778,Z2043,Z3760,Z778⟩,⟨(R u85 Z1066 85),(R (R Z2461 u44 44) u64 64),Z4029,(R u85 Z1066 85)⟩⟩,⟨⟨Z159,Z1514,(R Z2883 u64 64),Z159⟩,⟨Z521,Z1845,Z3417,Z521⟩,⟨Z814,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3854,Z814⟩,⟨(R u85 Z1112 85),Z2586,(R Z4062 u91 91),(R u85 Z1112 85)⟩⟩,⟨⟨Z284,Z1557,(R u59 (R u57 Z3010 57) 59),Z284⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 (R Z1904 u69 69) 101),Z3515,(R (R Z590 u28 28) u44 44)⟩,⟨Z929,Z2344,Z3919,Z929⟩,⟨Z1200,Z2659,Z4106,Z1200⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u92 Z1315 92),(R u101 (R u85 Z2736 85) 101),(R Z4166 u127 127)⟩,⟨(R u65 Z434 65),(R u101 (R u65 Z1692 65) 101),Z3198,(R u65 Z434 65)⟩,⟨Z718,(R u101 Z1998 101),Z3620,Z718⟩,⟨(R Z1015 u28 28),Z2412,Z3988,(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z118 65),(R u92 (R Z1443 u91 91) 92),Z2811,(R u65 Z118 65)⟩,⟨(R u106 Z498 106),Z1799,Z3321,(R u106 Z498 106)⟩,⟨Z789,Z2049,Z3776,Z789⟩,⟨Z1076,(R Z2483 u108 108),(R Z4049 u127 127),Z1076⟩⟩,⟨⟨Z174,Z1519,Z2893,Z174⟩,⟨Z539,(R Z1865 u108 108),Z3434,Z539⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3874,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1159 85),Z2594,Z4067,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1562,(R u59 (R u57 Z3014 57) 59),(R Z298 u69 69)⟩,⟨(R u92 Z603 92),(R u101 Z1933 101),Z3524,(R u92 Z603 92)⟩,⟨Z933,(R u106 Z2362 106),Z3942,Z933⟩,⟨Z1215,Z2675,(R Z4113 u127 127),Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u92 Z1326 92),Z2753,(R u65 Z64 65)⟩,⟨(R u65 Z446 65),(R u106 Z1749 106),(R Z3210 u122 122),(R u65 Z446 65)⟩,⟨Z747,Z2016,Z3658,Z747⟩,⟨(R u92 Z1026 92),Z2421,Z4008,(R u92 Z1026 92)⟩⟩,⟨⟨(R u65 Z130 65),Z1500,Z2839,(R u65 Z130 65)⟩,⟨(R u106 Z503 106),Z1811,Z3327,(R u106 Z503 106)⟩,⟨Z795,Z2056,Z3783,Z795⟩,⟨(R u21 Z1083 21),Z2541,(R Z4053 u91 91),(R u21 Z1083 21)⟩⟩,⟨⟨Z179,Z1545,Z2910,Z179⟩,⟨Z547,(R u37 (R Z1888 u5 5) 37),Z3452,Z547⟩,⟨Z883,(R u37 Z2291 37),Z3879,Z883⟩,⟨Z1182,(R Z2641 u123 123),Z4074,Z1182⟩⟩,⟨⟨Z335,(R (R Z1604 u91 91) u127 127),(R (R (R Z3099 u108 108) u122 122) u123 123),Z335⟩,⟨Z619,(R u101 Z1939 101),Z3564,Z619⟩,⟨Z944,(R u106 Z2368 106),Z3951,Z944⟩,⟨Z1224,Z2679,Z4131,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1280 121),Z2687,Z4149⟩,⟨Z402,(R Z1630 u64 64),(R (R (R Z3179 u58 58) u61 61) u64 64),Z402⟩,⟨Z671,(R u101 Z1985 101),Z3572,Z671⟩,⟨(R Z983 u91 91),Z2379,(R Z3965 u91 91),(R Z983 u91 91)⟩⟩,⟨⟨(R u65 Z70 65),(R u92 Z1433 92),Z2796,(R u65 Z70 65)⟩,⟨Z471,(R u106 Z1756 106),Z3306,Z471⟩,⟨Z773,Z2029,Z3756,Z773⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2458 u44 44) u64 64),(R Z4018 u91 91),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z155,Z1511,Z2875,Z155⟩,⟨Z515,(R Z1842 u44 44),Z3339,Z515⟩,⟨Z807,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3829,Z807⟩,⟨(R u85 Z1108 85),(R Z2567 u58 58),(R Z4059 u91 91),(R u85 Z1108 85)⟩⟩,⟨⟨Z188,Z1553,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123),Z188⟩,⟨(R Z586 u28 28),(R u101 Z1895 101),Z3510,(R Z586 u28 28)⟩,⟨Z922,(R Z2325 u105 105),Z3906,Z922⟩,⟨Z1195,Z2648,(R Z4101 u127 127),Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1311 u25 25) u28 28) u58 58),Z2692,(R Z4160 u127 127)⟩,⟨Z406,(R u92 Z1645 92),(R (R Z3184 u58 58) u64 64),Z406⟩,⟨Z712,(R u101 Z1995 101),Z3617,Z712⟩,⟨(R Z1011 u28 28),Z2389,(R Z3980 u127 127),(R Z1011 u28 28)⟩⟩,⟨⟨(R u1 Z104 1),(R u92 Z1439 92),Z2803,(R u1 Z104 1)⟩,⟨Z491,Z1796,(R Z3314 u127 127),Z491⟩,⟨Z783,Z2044,Z3762,Z783⟩,⟨(R u85 Z1068 85),Z2464,(R Z4033 u127 127),(R u85 Z1068 85)⟩⟩,⟨⟨Z160,Z1515,(R Z2884 u64 64),Z160⟩,⟨Z522,Z1848,Z3424,Z522⟩,⟨Z817,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3861,Z817⟩,⟨(R u21 Z1130 21),(R Z2588 u122 122),(R Z4063 u91 91),(R u21 Z1130 21)⟩⟩,⟨⟨Z287,Z1558,(R u59 (R u57 Z3011 57) 59),Z287⟩,⟨(R (R Z591 u28 28) u44 44),Z1905,Z3517,(R (R Z591 u28 28) u44 44)⟩,⟨Z930,Z2345,(R Z3924 u91 91),Z930⟩,⟨Z1201,Z2660,Z4107,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u92 Z1316 92),(R u101 (R u85 Z2742 85) 101),(R Z4167 u127 127)⟩,⟨(R u65 Z437 65),(R u101 (R u65 Z1698 65) 101),Z3200,(R u65 Z437 65)⟩,⟨Z720,(R u101 Z1999 101),Z3653,Z720⟩,⟨(R u92 Z1017 92),Z2413,Z3992,(R u92 Z1017 92)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1461 21),Z2815,(R u65 Z127 65)⟩,⟨(R u106 Z500 106),Z1800,Z3322,(R u106 Z500 106)⟩,⟨Z790,Z2050,Z3778,Z790⟩,⟨(R u21 Z1077 21),(R Z2487 u108 108),(R Z4050 u91 91),(R u21 Z1077 21)⟩⟩,⟨⟨Z176,Z1532,Z2894,Z176⟩,⟨Z542,(R Z1868 u108 108),Z3436,Z542⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3875,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1166 85),Z2630,Z4069,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1563,(R u59 (R u57 Z3015 57) 59),(R Z323 u5 5)⟩,⟨(R u92 Z605 92),(R u101 Z1936 101),Z3525,(R u92 Z605 92)⟩,⟨Z934,Z2365,(R Z3945 u91 91),Z934⟩,⟨Z1218,Z2676,Z4125,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u92 Z1328 92),Z2764,(R u65 Z65 65)⟩,⟨(R u65 Z449 65),Z1750,(R (R Z3235 u61 61) u64 64),(R u65 Z449 65)⟩,⟨Z749,Z2019,Z3660,Z749⟩,⟨(R u92 Z1029 92),Z2426,Z4010,(R u92 Z1029 92)⟩⟩,⟨⟨Z139,Z1501,Z2851,Z139⟩,⟨(R u106 Z504 106),Z1813,Z3328,(R u106 Z504 106)⟩,⟨Z796,Z2058,Z3823,Z796⟩,⟨(R u85 Z1103 85),Z2560,(R Z4055 u91 91),(R u85 Z1103 85)⟩⟩,⟨⟨Z180,Z1548,Z2911,Z180⟩,⟨Z551,(R u101 Z1889 101),Z3460,Z551⟩,⟨Z896,(R u101 Z2304 101),Z3880,Z896⟩,⟨Z1187,(R Z2642 u123 123),Z4075,Z1187⟩⟩,⟨⟨Z353,Z1606,(R u121 Z3137 121),Z353⟩,⟨Z621,(R u101 Z1940 101),Z3566,Z621⟩,⟨Z945,(R u106 Z2372 106),Z3954,Z945⟩,⟨Z1227,Z2681,(R Z4132 u127 127),Z1227⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

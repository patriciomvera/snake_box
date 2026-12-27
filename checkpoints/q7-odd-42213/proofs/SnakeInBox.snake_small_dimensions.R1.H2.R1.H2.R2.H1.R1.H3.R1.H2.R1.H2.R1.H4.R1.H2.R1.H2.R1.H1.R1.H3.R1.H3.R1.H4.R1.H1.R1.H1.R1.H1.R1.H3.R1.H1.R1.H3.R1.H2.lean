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
private def s2733395 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (lf 7084274890716363292816) (lf 15369543813) (lf 136904835916005)) (node (node (lf 84122371432581) (lf 117657945423896) (lf 84122371432581) (lf 84122371432581)) (lf 1925295) (lf 8707854109071898083468) (lf 13577312605488510992432)) (node (node (lf 10537312403) (lf 1925155) (lf 10537312403) (lf 10537312403)) (lf 12550840499) (lf 122060220711062) (lf 1157561459784024256)) (node (node (lf 85837127663781805736280084) (lf 16643981379) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810925) (lf 53332555735073) (lf 3244331))) (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (lf 55528894275589) (lf 8486430125394151096454) (lf 8855486620552901755048)) (node (node (lf 112711552868493) (lf 10469531676) (lf 112711552868493) (lf 112711552868493)) (lf 15906218149) (lf 13893165199) (lf 991335)) (node (node (lf 10256777031044682629126) (lf 117659019165736) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1466535) (lf 68725718605853) (lf 3547567)) (node (node (lf 8117414155484147122316) (lf 123159664394326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905971885) (lf 8634112179769926238370) (lf 3211583))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (lf 10847144907794593103878) (lf 647245) (lf 110016824881924623630434348)) (node (node (lf 44533509398537) (lf 105563719991326) (lf 44533509398537) (lf 44533509398537)) (lf 8781505959783715618958) (lf 123709085573321) (lf 208915598770236)) (node (node (lf 18143619751945) (lf 126455917625396) (lf 18143619751945) (lf 18143619751945)) (lf 16711688373) (lf 123709890863261) (lf 3227927)) (node (node (lf 8191210140077751713934) (lf 15033417824) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115691307167) (lf 1062977070777794724) (lf 3342663))) (node (node (node (lf 13356032135) (lf 125353990062096) (lf 13356032135) (lf 13356032135)) (lf 10920940892388331913224) (lf 6241787981) (lf 62129856897103)) (node (node (lf 12013707411) (lf 12080930868) (lf 12013707411) (lf 12013707411)) (lf 97318524493969) (lf 8855446076609906966728) (lf 69826438225983)) (node (node (lf 120407194837147) (lf 131954281152576) (lf 120407194837147) (lf 120407194837147)) (lf 16845856923) (lf 69825498701855) (lf 3178789)) (node (node (lf 53328528744465) (lf 16643981419) (lf 53328528744465) (lf 53328528744465)) (lf 581699) (lf 57731273498665) (lf 3342673)))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (lf 303139) (lf 47833655336967) (lf 132506789404873)) (node (node (lf 110511187435657) (lf 10201423896) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 5436465167) (lf 141303419363537)) (node (node (lf 12147957909) (lf 16107462768) (lf 12147957909) (lf 12147957909)) (lf 12550824083) (lf 6376087579) (lf 3227907)) (node (node (lf 121506840682651) (lf 1032259) (lf 121506840682651) (lf 121506840682651)) (lf 95509714816837451367415836) (lf 1585320401457250336) (lf 3178801))) (node (node (node (lf 78582687194285503361908741) (lf 3252619) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905692598437) (lf 12101424440460528091144) (lf 909419)) (node (node (lf 25840603766799) (lf 123155772080156) (lf 25840603766799) (lf 25840603766799)) (lf 1433647) (lf 1712209) (lf 843863)) (node (node (lf 118208171548823) (lf 11275165736) (lf 118208171548823) (lf 118208171548823)) (lf 1368215) (lf 68725718491165) (lf 3244301)) (node (node (lf 52231030431767) (lf 15772336214) (lf 52231030431767) (lf 52231030431767)) (lf 1564735) (lf 1603340847951945796) (lf 3408193))) (node (node (node (lf 1543626759) (lf 3359103) (lf 1543626759) (lf 1543626759)) (lf 11745419399) (lf 745551) (lf 132507057823917)) (node (node (lf 97317584773261) (lf 117658348077086) (lf 97317584773261) (lf 97317584773261)) (lf 62125695688745) (lf 123709085573265) (lf 1711436585126035516)) (node (node (lf 1261021641035644936) (lf 136351522422836) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16711688345) (lf 16980353181) (lf 3408153)) (node (node (lf 35736342749213) (lf 131956697071716) (lf 35736342749213) (lf 35736342749213)) (lf 1581121) (lf 131407277777063) (lf 3490121))) (node (node (node (lf 40133852209159) (lf 138548129792016) (lf 40133852209159) (lf 40133852209159)) (lf 11342749833) (lf 7315497029) (lf 110620845065368920025317422)) (node (node (lf 1220629) (lf 1335363) (lf 1220629) (lf 1220629)) (lf 132503030849681) (lf 1802436) (lf 141304224751809)) (node (node (lf 981871590655615122) (lf 13422362691) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026781) (lf 123710025195679) (lf 3211559)) (node (node (lf 106113677910173) (lf 1032299) (lf 106113677910173) (lf 106113677910173)) (lf 1613893) (lf 66527500754985) (lf 3244381)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (lf 1466531) (lf 113812943986823) (lf 128108608430249)) (node (node (lf 15944059559941) (lf 138548666662936) (lf 15944059559941) (lf 15944059559941)) (lf 4094009381) (lf 7449862223) (lf 9445818464107209818288)) (node (node (lf 12147925125) (lf 16912769148) (lf 12147925125) (lf 12147925125)) (lf 169328817643540) (lf 14832853147) (lf 3318163)) (node (node (lf 121506572230797) (lf 125357748158536) (lf 121506572230797) (lf 121506572230797)) (lf 139100906021045) (lf 123710025113761) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (lf 125906229436549) (lf 114912455614601) (lf 2056427)) (node (node (lf 96217938927759) (lf 131951865233436) (lf 96217938927759) (lf 96217938927759)) (lf 4228243495) (lf 53331750395977) (lf 17181909224)) (node (node (lf 118208171532435) (lf 138549740404776) (lf 118208171532435) (lf 118208171532435)) (lf 1482905) (lf 123709890977949) (lf 3457297)) (node (node (lf 88521357582479) (lf 14362329174) (lf 88521357582479) (lf 88521357582479)) (lf 69823350956079) (lf 128108474425541) (lf 3522881))) (node (node (node (lf 10134560903) (lf 83572547584016) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 1679555) (lf 139104127590605)) (node (node (lf 7674638256168252850316) (lf 10604077086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695672361) (lf 114912724066449) (lf 139105067180253)) (node (node (lf 720660063086346376) (lf 13087801408) (lf 720660063086346376) (lf 720660063086346376)) (lf 4094124059) (lf 53332690034775) (lf 3522841)) (node (node (lf 53330676293663) (lf 15435915366) (lf 53330676293663) (lf 53330676293663)) (lf 1441187619047702560) (lf 1071984270166999238) (lf 3244363))) (node (node (node (lf 40133852274697) (lf 10200834072) (lf 40133852274697) (lf 40133852274697)) (lf 385059) (lf 14832771277) (lf 132507191861423)) (node (node (lf 15944596496389) (lf 14362001443) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607917) (lf 14765555860) (lf 141303956250849)) (node (node (lf 33537051025429) (lf 15033983072) (lf 33537051025429) (lf 33537051025429)) (lf 68723570860061) (lf 122610245099679) (lf 3326247)) (node (node (lf 123705863954577) (lf 16107159664) (lf 123705863954577) (lf 123705863954577)) (lf 11953940561512599404548) (lf 66527500738633) (lf 3162463)))) (node (node (node (node (lf 1597587) (lf 3211631) (lf 1597587) (lf 1597587)) (lf 55528357437477) (lf 127008023109831) (lf 136904835899593)) (node (node (lf 95117487743109) (lf 10940022812) (lf 95117487743109) (lf 95117487743109)) (lf 11879686285) (lf 16040730831) (lf 2056371)) (node (node (lf 47830433718291) (lf 105564391079976) (lf 47830433718291) (lf 47830433718291)) (lf 99517816152213) (lf 1126021967399051418) (lf 3449251)) (node (node (lf 6936696433977169445004) (lf 131954818023496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557073053) (lf 1153045214564941984) (lf 3178813))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (lf 8412526040113556504708) (lf 8560226109437932765320) (lf 68727060930605)) (node (node (lf 927828394321764486) (lf 10603487262) (lf 927828394321764486) (lf 927828394321764486)) (lf 16040452263) (lf 53331750363153) (lf 1135045110511911098)) (node (node (lf 14429708439) (lf 109963242962996) (lf 14429708439) (lf 14429708439)) (lf 2040001) (lf 15101305037) (lf 3277077)) (node (node (lf 8191075032088930599054) (lf 15772418144) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12953575611) (lf 1062977070778040516) (lf 3227973))) (node (node (node (lf 11208351879) (lf 105562780467216) (lf 11208351879) (lf 11208351879)) (lf 10920688686960707141640) (lf 1794243) (lf 9298240007368015970476)) (node (node (lf 1543675923) (lf 10604232734) (lf 1543675923) (lf 1543675923)) (lf 62125695639569) (lf 132506252353737) (lf 1153060609606910140)) (node (node (lf 50029859676187) (lf 125357211287616) (lf 50029859676187) (lf 50029859676187)) (lf 16845873339) (lf 69825498701911) (lf 3490077)) (node (node (lf 35736342732817) (lf 138553901154406) (lf 35736342732817) (lf 35736342732817)) (lf 17248559293) (lf 1071983720075411622) (lf 3178833))) (node (node (node (lf 92918464454791) (lf 105563317338136) (lf 92918464454791) (lf 92918464454791)) (lf 1532077) (lf 13758931085) (lf 1080995317913600174)) (node (node (lf 10182728842672787832836) (lf 15301640227) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132504104607889) (lf 14899929286) (lf 1157563659344281824)) (node (node (lf 51131384569877) (lf 15436636262) (lf 51131384569877) (lf 51131384569877)) (lf 35738221912093) (lf 1843297) (lf 3506473)) (node (lf 123708011454621) (lf 13490495621) (lf 66528037642281) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 286725) (lf 286725)) (lf 8265006124671624773784) (lf 8412634141899923931268) (lf 128108608659657)) (node (node (lf 92918464454789) (lf 123155503644696) (lf 92918464454789) (lf 92918464454789)) (lf 1532067) (lf 1695823) (lf 13577312605488242360368)) (node (node (lf 12147925139) (lf 1335403) (lf 12147925139) (lf 12147925139)) (lf 12148170899) (lf 1794139) (lf 3162371)) (node (node (lf 85837127663781805736280076) (lf 16644595832) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723570810909) (lf 1585320401457348688) (lf 3260715))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (lf 88255274378863047984037892) (lf 8486466157489704943750) (lf 9150634525732254580904)) (node (node (lf 918828891648401540) (lf 13087506460) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906349229) (lf 16040845519) (lf 991319)) (node (node (lf 87421443301523) (lf 123156577386536) (lf 87421443301523) (lf 87421443301523)) (lf 1466519) (lf 68725987057741) (lf 3383707)) (node (node (lf 8117414157133615890572) (lf 125358687682646) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905971869) (lf 1876069) (lf 3277119))) (node (node (node (lf 1543577607) (lf 3473789) (lf 1543577607) (lf 1543577607)) (lf 127005338443943) (lf 630851) (lf 110016824868412175078228012)) (node (node (lf 82209907429036952849072136) (lf 10603749406) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450033) (lf 132505178595529) (lf 208915598639164)) (node (node (lf 10330320810210796666888) (lf 12080472116) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16711590057) (lf 139103322218653) (lf 3277079)) (node (node (lf 1318945) (lf 126459138850916) (lf 1318945) (lf 1318945)) (lf 12819325087) (lf 1892455) (lf 3408201))) (node (node (node (lf 7305658333200028598407) (lf 126453501706256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11342766245) (lf 7315529805) (lf 69826572574799)) (node (node (lf 10403111059) (lf 12885426211) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 8855378520966094717072) (lf 1720444884026638398)) (node (node (lf 102814874558611) (lf 136352327729216) (lf 102814874558611) (lf 102814874558611)) (lf 9224227824150620029082) (lf 69825364353055) (lf 3227941)) (node (node (lf 53330676293657) (lf 16644923512) (lf 53330676293657) (lf 53330676293657)) (lf 1614019) (lf 62129454243913) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (lf 319523) (lf 98531217821735768159698950) (lf 132506789404841)) (node (node (lf 110512261243017) (lf 15771828248) (lf 110512261243017) (lf 110512261243017)) (lf 3288703013) (lf 6375989319) (lf 141303419347153)) (node (node (lf 99516339626117) (lf 16643981347) (lf 99516339626117) (lf 99516339626117)) (lf 1482805) (lf 1558297154291458074) (lf 3252619)) (node (node (lf 103914386186389) (lf 1597566) (lf 103914386186389) (lf 103914386186389)) (lf 106115557187741) (lf 1585320401323032608) (lf 3211569))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (lf 125906229469349) (lf 12101532526851584983048) (lf 1941739)) (node (node (lf 9961593105863934074886) (lf 125354795368476) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288719399) (lf 53331750412361) (lf 2039929)) (node (node (lf 118207768879239) (lf 15771959336) (lf 118207768879239) (lf 118207768879239)) (lf 104465551376534) (lf 12839492372788972978204) (lf 3326221)) (node (node (lf 86441664369572614550798358) (lf 131955757547606) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356244511) (lf 1603340847951945764) (lf 3440961))) (node (node (node (lf 2617434119) (lf 3383707) (lf 2617434119) (lf 2617434119)) (lf 15503581351) (lf 876623) (lf 139104396091597)) (node (node (lf 6493974569610265067656) (lf 123155906297886) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446959) (lf 132505178595473) (lf 141304224768237)) (node (node (lf 1261025489527685128) (lf 138550545711156) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16711491737) (lf 139103053652125) (lf 3424537)) (node (node (lf 53328528793629) (lf 136354743648356) (lf 53328528793629) (lf 53328528793629)) (lf 35738356260913) (lf 128108608413863) (lf 3539273))) (node (node (node (lf 22541666164741) (lf 9664708624) (lf 22541666164741) (lf 22541666164741)) (lf 8560081976655523119240) (lf 7315628109) (lf 110621361574202983892762670)) (node (node (lf 15944596496403) (lf 1597603) (lf 15944596496403) (lf 15944596496403)) (lf 97318390276241) (lf 1802388) (lf 141304224686305)) (node (node (lf 981886983952629915) (lf 13423370312) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723839311931) (lf 123710025162959) (lf 3227943)) (node (node (lf 123705863954589) (lf 1925246) (lf 123705863954589) (lf 123705863954589)) (lf 55530505183301) (lf 57731273269289) (lf 3277149)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (lf 1859747) (lf 127008023060679) (lf 136905372803301)) (node (node (lf 42333143965709) (lf 10201579544) (lf 42333143965709) (lf 42333143965709)) (lf 7315365933) (lf 7449731087) (lf 9445818464106941382832)) (node (node (lf 6641530511650192507012) (lf 1032227) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 169328347742228) (lf 16846151899) (lf 3326211)) (node (node (lf 103914654638229) (lf 126457259802696) (lf 103914654638229) (lf 103914654638229)) (lf 139100906021021) (lf 141302345490593) (lf 3473717))) (node (node (node (lf 10000375941) (lf 3506553) (lf 10000375941) (lf 10000375941)) (lf 6641602578041397330052) (lf 128107132035209) (lf 1941613)) (node (node (lf 113810124972175) (lf 136349911810076) (lf 113810124972175) (lf 113810124972175)) (lf 7449468967) (lf 62127843418185) (lf 16980599003)) (node (node (lf 14429642899) (lf 11275321384) (lf 14429642899) (lf 14429642899)) (lf 2039989) (lf 16980353243) (lf 3522833)) (node (node (lf 122606352326799) (lf 125359358771296) (lf 122606352326799) (lf 122606352326799)) (lf 69823350956063) (lf 130307497681093) (lf 3547567))) (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (lf 26940786663433) (lf 1794253) (lf 139104127590573)) (node (node (lf 7674638256168252850312) (lf 131951999451166) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446957) (lf 132506252353741) (lf 141304224653533)) (node (node (lf 1269787) (lf 109964048269376) (lf 1269787) (lf 1269787)) (lf 4228341787) (lf 69825498701915) (lf 3277083)) (node (node (lf 18143888220177) (lf 15772467302) (lf 18143888220177) (lf 18143888220177)) (lf 1441187619047604256) (lf 1071984270166999206) (lf 3260747))) (node (node (node (lf 40134926016521) (lf 10939990040) (lf 40134926016521) (lf 40134926016521)) (lf 483375) (lf 15906513101) (lf 131407143362735)) (node (node (lf 29139004497941) (lf 14362632278) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833297) (lf 1761367) (lf 141303956250817)) (node (node (lf 51129237069845) (lf 15301640259) (lf 51129237069845) (lf 51129237069845)) (lf 35738221977645) (lf 122609976598687) (lf 3408169)) (node (node (lf 123708011454623) (lf 138555109113976) (lf 123708011454623) (lf 123708011454623)) (lf 13758963909) (lf 66527500738601) (lf 3211615)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894308389) (lf 118211393151111) (lf 128108474212521)) (node (node (lf 112709673787525) (lf 92369446043676) (lf 112709673787525) (lf 112709673787525)) (lf 15906250925) (lf 14027448463) (lf 1859763)) (node (node (lf 17044108140551) (lf 11274838056) (lf 17044108140551) (lf 17044108140551)) (lf 12685058197) (lf 1810525) (lf 3457285)) (node (node (lf 8117288054694580748428) (lf 136352864600136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472877) (lf 1153045214564843680) (lf 3195197))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 1044945627757707400) (lf 68726792429645)) (node (node (lf 927837190414786694) (lf 10940039198) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 62127843385361) (lf 2072701)) (node (node (lf 14429642887) (lf 117659824472116) (lf 14429642887) (lf 14429642887)) (lf 1384601) (lf 16980386013) (lf 3293461)) (node (node (lf 8191210140627843104918) (lf 131956428636256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405471) (lf 1062977070778040484) (lf 3293509))) (node (node (node (lf 13355835527) (lf 109960827043856) (lf 13355835527) (lf 13355835527)) (lf 10920940892388331929636) (lf 1053962173398220994) (lf 9298226494919463764140)) (node (node (lf 1812127763) (lf 11274616867) (lf 1812127763) (lf 1812127763)) (lf 62126769446929) (lf 123709085524113) (lf 1153060609606779068)) (node (node (lf 10404369013426501148690) (lf 126456722931776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819325083) (lf 53332690001951) (lf 3522845)) (node (node (lf 53328528777233) (lf 15436071014) (lf 53328528777233) (lf 53328528777233)) (lf 9445602264933595480224) (lf 1908841) (lf 3211601))) (node (node (node (lf 110510650499207) (lf 10201096216) (lf 110510650499207) (lf 110510650499207)) (lf 1925293) (lf 15906611405) (lf 1076488969238724782)) (node (node (lf 10182836931262867980292) (lf 15302156388) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 7084346957107568115856) (lf 14899929238) (lf 1157563659344281792)) (node (node (lf 51131384569869) (lf 1597547) (lf 51131384569869) (lf 51131384569869)) (lf 68723839311917) (lf 53332690051153) (lf 3522857)) (node (lf 106113677861009) (lf 125907571875973) (lf 62129453998121) (lf 3440993))))) (node (node (node (node (node (lf 155655) (lf 3391845) (lf 155655) (lf 155655)) (lf 8265006124671490523280) (lf 1630279) (lf 128108608659625)) (node (node (lf 110510650499205) (lf 125354526933016) (lf 110510650499205) (lf 110510650499205)) (lf 1925307) (lf 6376005711) (lf 13577312604388730732592)) (node (node (lf 10537345173) (lf 1925283) (lf 10537345173) (lf 10537345173)) (lf 1532083) (lf 6376104027) (lf 3187075)) (node (node (lf 85837127663781805736230924) (lf 16912449603) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570745373) (lf 1585320401457348640) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (lf 88255274414894044026257412) (lf 1646665) (lf 9150666052578913616040)) (node (node (lf 918828892453707908) (lf 109961632350236) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218125) (lf 14966972559) (lf 1040487)) (node (node (lf 118207768879251) (lf 125355600674856) (lf 118207768879251) (lf 118207768879251)) (lf 1564839) (lf 53332555702301) (lf 3178765)) (node (node (lf 1302559) (lf 126458199326806) (lf 1302559) (lf 1302559)) (lf 139100905906333) (lf 59930430971941) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (lf 15503532199) (lf 745549) (lf 139104396091621)) (node (node (lf 82209907429036952849055752) (lf 13087522846) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416622121) (lf 114912858284177) (lf 1711436585126035516)) (node (node (lf 10330320810210796666888) (lf 15772057652) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16711590041) (lf 16980353229) (lf 3293463)) (node (node (lf 18144022470681) (lf 15301697636) (lf 18144022470681) (lf 18144022470681)) (lf 12819226783) (lf 61029808136231) (lf 3424585))) (node (node (node (lf 1122313) (lf 131951059927056) (lf 1122313) (lf 1122313)) (lf 11879653543) (lf 5436448781) (lf 69826572574767)) (node (node (lf 12013723795) (lf 12886237248) (lf 12013723795) (lf 12013723795)) (lf 106114751783057) (lf 8855446076609906966672) (lf 141304224751857)) (node (node (lf 120407060603027) (lf 138551351017536) (lf 120407060603027) (lf 120407060603027)) (lf 1548349) (lf 105785658223678075989245982) (lf 3326245)) (node (node (lf 53330676293649) (lf 16912449643) (lf 53330676293649) (lf 53330676293649)) (lf 1630403) (lf 62129454243881) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (lf 1351843) (lf 118211393167559) (lf 136904835915977)) (node (node (lf 6198790635083801870468) (lf 131951596797976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094042157) (lf 7449731143) (lf 9445818464107210014928)) (node (node (lf 10537312389) (lf 16644333688) (lf 10537312389) (lf 10537312389)) (lf 33538661720085) (lf 14967087323) (lf 3260675)) (node (node (lf 121506572230805) (lf 117661166649416) (lf 121506572230805) (lf 121506572230805)) (lf 139101174472891) (lf 141302345490653) (lf 3309873))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 12101532530700077023240) (lf 1958123)) (node (node (lf 87420906365063) (lf 126454307012636) (lf 87420906365063) (lf 87420906365063)) (lf 4228259887) (lf 62127843434569) (lf 25233924200)) (node (node (lf 14429659287) (lf 131952670539816) (lf 14429659287) (lf 14429659287)) (lf 1581237) (lf 15101305051) (lf 3211535)) (node (node (lf 86441664369572614550798350) (lf 136353804124246) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 69823350956091) (lf 1603338648727093284) (lf 3473729))) (node (node (node (lf 4764917767) (lf 3408255) (lf 4764917767) (lf 4764917767)) (lf 15503515783) (lf 12175328519692063703106) (lf 139104396091565)) (node (node (lf 7674566190327676371080) (lf 125354929586206) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416605737) (lf 123709085556937) (lf 141304224768221)) (node (node (lf 1261025489527668744) (lf 12080627764) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1116998272785121432) (lf 9298167940976811278492) (lf 3473689)) (node (node (lf 35736342749209) (lf 138553766936676) (lf 35736342749209) (lf 35736342749209)) (lf 11806208975238779502624) (lf 127008828350631) (lf 3162443))) (node (node (node (lf 40133852209157) (lf 85772107743256) (lf 40133852209157) (lf 40133852209157)) (lf 385069) (lf 7315496973) (lf 132507192058063)) (node (node (lf 29138736029715) (lf 13422362659) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833321) (lf 1605780) (lf 141304224686273)) (node (node (lf 981886983952621714) (lf 14362001475) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064504349) (lf 123710025162911) (lf 3260711)) (node (node (lf 106113677910169) (lf 136355548954736) (lf 106113677910169) (lf 106113677910169)) (lf 55530236715013) (lf 62129454227529) (lf 3293533)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (lf 1351717) (lf 118210990497927) (lf 132506789388489)) (node (node (lf 9887797121270329483268) (lf 86871887822876) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686309) (lf 14027448519) (lf 9445818463007429755056)) (node (node (lf 1237015) (lf 1335422) (lf 1237015) (lf 1237015)) (lf 1387141674136010772) (lf 14967070875) (lf 3350935)) (node (node (lf 121506840682645) (lf 13422649416) (lf 121506840682645) (lf 121506840682645)) (lf 106115557138589) (lf 1153045214564942032) (lf 3506485))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (lf 8412490009117514285188) (lf 1044949476249747652) (lf 68727060930661)) (node (node (lf 96217938911367) (lf 138548935098396) (lf 96217938911367) (lf 96217938911367)) (lf 11879702671) (lf 62128917192781) (lf 16980598971)) (node (node (lf 10671546503) (lf 105565196386356) (lf 10671546503) (lf 10671546503)) (lf 1581225) (lf 14832853149) (lf 3178773)) (node (node (lf 122606218076303) (lf 126458870415456) (lf 122606218076303) (lf 122606218076303)) (lf 69823216607263) (lf 130307766132933) (lf 3178821))) (node (node (node (lf 13355786375) (lf 92368640737296) (lf 13355786375) (lf 13355786375)) (lf 26940786647049) (lf 1695939) (lf 139104127393965)) (node (node (lf 7674638256168252833928) (lf 136350046027806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416572945) (lf 123709085556881) (lf 139104127525053)) (node (node (lf 17044376608787) (lf 117660629778496) (lf 17044376608787) (lf 17044376608787)) (lf 12819341499) (lf 53332690034719) (lf 3391773)) (node (node (lf 35736342732825) (lf 131956831289446) (lf 35736342732825) (lf 35736342732825)) (lf 1441187618913386528) (lf 1044962122311188646) (lf 3293515))) (node (node (node (lf 40134926082057) (lf 92369177608216) (lf 40134926082057) (lf 40134926082057)) (lf 10994736881380318609442) (lf 14832738501) (lf 1080995317913796814)) (node (node (lf 29138736029701) (lf 15033172003) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607913) (lf 52232641372183) (lf 141303956119745)) (node (node (lf 33537050976269) (lf 15302418532) (lf 33537050976269) (lf 33537050976269)) (lf 35738221977629) (lf 1008928926708973774) (lf 3424553)) (node (node (lf 106113677893777) (lf 16644030584) (lf 106113677893777) (lf 106113677893777)) (lf 125907840344261) (lf 57731139051561) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (lf 55528088969221) (lf 127008023044231) (lf 136905372803273)) (node (node (lf 95118293082253) (lf 98966515908636) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 14966972615) (lf 16779067570)) (node (node (lf 47830836387863) (lf 13087604776) (lf 47830836387863) (lf 47830836387863)) (lf 12148056213) (lf 68725987057755) (lf 3482023)) (node (node (lf 8117414157133615939732) (lf 138551887888456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472861) (lf 1153045214430625952) (lf 3277117))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (lf 56628003282983) (lf 1044949476249747592) (lf 68726792429613)) (node (node (lf 927837191354310790) (lf 92369580261406) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040583343) (lf 62128917192721) (lf 68726792364093)) (node (node (lf 1253401) (lf 123157382692916) (lf 1253401) (lf 1253401)) (lf 2039977) (lf 15101304989) (lf 3326229)) (node (node (lf 8191210140627843104910) (lf 136354475212896) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12953575599) (lf 1044961022799544484) (lf 3342661))) (node (node (node (lf 11208417415) (lf 117657408552976) (lf 11208417415) (lf 11208417415)) (lf 10920940888539839889416) (lf 1679437) (lf 1957999)) (node (node (lf 10134659219) (lf 11275624488) (lf 10134659219) (lf 10134659219)) (lf 91882494582086001678942224) (lf 132505178546321) (lf 1139548160517701820)) (node (node (lf 87421711769747) (lf 12885778496) (lf 87421711769747) (lf 87421711769747)) (lf 16845889723) (lf 69825498701903) (lf 3359007)) (node (node (lf 53330676293661) (lf 16107044971) (lf 53330676293661) (lf 53330676293661)) (lf 1597507) (lf 62129454243941) (lf 3260753))) (node (node (node (lf 110511187370119) (lf 13087473688) (lf 110511187370119) (lf 110511187370119)) (lf 1433763) (lf 14832738445) (lf 1974385)) (node (node (lf 10268876947) (lf 15435874339) (lf 10268876947) (lf 10268876947)) (lf 8855301943827497320616) (lf 14430027926) (lf 1157563659344150720)) (node (node (lf 85835946946058649289785356) (lf 16107044931) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 68723839311901) (lf 53332690051105) (lf 3162411)) (node (lf 123705863905425) (lf 15369609413) (lf 66527500509225) (lf 3473761))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424613) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1335331) (lf 47834058006599) (lf 136905372803303)) (node (node (lf 110512261111941) (lf 126454038577176) (lf 110512261111941) (lf 110512261111941)) (lf 1053944579064430754) (lf 7449747535) (lf 141303419363565)) (node (node (lf 10268876933) (lf 16107044899) (lf 10268876933) (lf 10268876933)) (lf 1466515) (lf 6241869851) (lf 3195139)) (node (node (lf 88521223397525) (lf 16913031292) (lf 88521223397525) (lf 88521223397525)) (lf 95507501207548606221221916) (lf 12986944728738600452128) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3539313) (lf 4630814725) (lf 4630814725)) (lf 95119098552453) (lf 12101532530700077023300) (lf 893035)) (node (node (lf 17043571204103) (lf 117658213859356) (lf 17043571204103) (lf 17043571204103)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 1040471)) (node (node (lf 87421443301511) (lf 126455112319016) (lf 87421443301511) (lf 87421443301511)) (lf 1564823) (lf 68725987057693) (lf 3195149)) (node (node (lf 17044242358287) (lf 14362173526) (lf 17044242358287) (lf 17044242358287)) (lf 7084401006900703232156) (lf 59930162274341) (lf 3375425))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (lf 127004935774343) (lf 876621) (lf 132507057823949)) (node (node (lf 97316511015053) (lf 109961766567966) (lf 97316511015053) (lf 97316511015053)) (lf 26941189333009) (lf 132506252353743) (lf 1711436585126035516)) (node (node (lf 1261025489527685140) (lf 131953475846196) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16711688361) (lf 14832738461) (lf 3375385)) (node (node (lf 18144022470673) (lf 15772450916) (lf 18144022470673) (lf 18144022470673)) (lf 864796144299262110) (lf 131407277777095) (lf 3457353))) (node (node (node (lf 22541666164743) (lf 136349106503696) (lf 22541666164743) (lf 22541666164743)) (lf 11342766217) (lf 6241755205) (lf 69826438094895)) (node (node (lf 801725406134829203) (lf 1597475) (lf 801725406134829203) (lf 801725406134829203)) (lf 132504104607919) (lf 14832672917) (lf 141304224751841)) (node (node (lf 837756402579759250) (lf 12885934144) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222026805) (lf 123710025195735) (lf 3162407)) (node (node (lf 88521357631633) (lf 16913358972) (lf 88521357631633) (lf 88521357631633)) (lf 1859779) (lf 66527500755017) (lf 3178845)))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1597573) (lf 1597573)) (lf 1368227) (lf 127007486189767) (lf 136904835915945)) (node (node (lf 7379454317793297612932) (lf 136349643374616) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7315267629) (lf 5302181903) (lf 8892402629997261095088)) (node (node (lf 12147990677) (lf 16912449571) (lf 12147990677) (lf 12147990677)) (lf 169328817643556) (lf 16846135515) (lf 3293443)) (node (node (lf 103914386186381) (lf 123158724870216) (lf 103914386186381) (lf 103914386186381)) (lf 103916399665309) (lf 123710025212065) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (lf 125906229502117) (lf 12101532530700077006856) (lf 1925347)) (node (node (lf 96216999387271) (lf 10469859356) (lf 96216999387271) (lf 96216999387271)) (lf 7449485359) (lf 62128917192783) (lf 17249018089)) (node (node (lf 10671546515) (lf 136350717116456) (lf 10671546515) (lf 10671546515)) (lf 1482921) (lf 139103322218715) (lf 3293455)) (node (node (lf 86441664369572614550765582) (lf 138552827412566) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738356146207) (lf 13134568226422339960868) (lf 3506497))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (lf 8486285992611741450374) (lf 1695949) (lf 132507057627309)) (node (node (lf 7674638247921714299016) (lf 126454441230366) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 26941055115281) (lf 132505178579145) (lf 141304224768189)) (node (node (lf 10805780629) (lf 12885450816) (lf 10805780629) (lf 10805780629)) (lf 4228358203) (lf 1826911) (lf 3490073)) (node (node (lf 53328528793625) (lf 15301853284) (lf 53328528793625) (lf 53328528793625)) (lf 1441187619047702576) (lf 131407143297191) (lf 3195211))) (node (node (node (lf 22541666230281) (lf 86871619387416) (lf 22541666230281) (lf 22541666230281)) (lf 483373) (lf 14027432133) (lf 132507192058031)) (node (node (lf 29139004465171) (lf 13423108168) (lf 29139004465171) (lf 29139004465171)) (lf 106114751766673) (lf 14765555860) (lf 141304224555201)) (node (node (lf 1286173) (lf 14362894422) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 123710025097375) (lf 3309863)) (node (node (lf 106113677910161) (lf 138554572243056) (lf 106113677910161) (lf 106113677910161)) (lf 11953832472922519257092) (lf 62129454227497) (lf 3342685)))) (node (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (lf 29140078370853) (lf 127007083520135) (lf 132506789388457)) (node (node (lf 86321394720901) (lf 10469269532) (lf 86321394720901) (lf 86321394720901)) (lf 12685025453) (lf 14966989007) (lf 2056419)) (node (node (lf 17044108140563) (lf 98967321215016) (lf 17044108140563) (lf 17044108140563)) (lf 12148170917) (lf 16846119067) (lf 3416479)) (node (node (lf 121506572181645) (lf 15772221512) (lf 121506572181645) (lf 121506572181645)) (lf 139101174472885) (lf 1013431976714698912) (lf 3522869))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (lf 8412526037914533249156) (lf 936859236700815496) (lf 68727060930637)) (node (node (lf 113810124955783) (lf 10470015004) (lf 113810124955783) (lf 113810124955783)) (lf 16040468655) (lf 62128917192777) (lf 16846119099)) (node (node (lf 118208171532423) (lf 13087703092) (lf 118208171532423) (lf 118208171532423)) (lf 1581209) (lf 139103053766813) (lf 3195157)) (node (node (lf 7010483411371519295630) (lf 15033262176) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 11732696719070832476190) (lf 128108474179749) (lf 3195205))) (node (node (node (lf 10134610055) (lf 98965710602256) (lf 10134610055) (lf 10134610055)) (lf 57727649128485) (lf 1794255) (lf 8855504637150434525356)) (node (node (lf 1204243) (lf 138549069316126) (lf 1204243) (lf 1204243)) (lf 62126769446953) (lf 132505178579089) (lf 1153060609606910172)) (node (node (lf 32437673631771) (lf 123158187999296) (lf 32437673631771) (lf 32437673631771)) (lf 12685107355) (lf 53332690001999) (lf 3440925)) (node (node (lf 53328528777241) (lf 136354877866086) (lf 53328528777241) (lf 53328528777241)) (lf 12953559201) (lf 1071984270166769830) (lf 3342667))) (node (node (node (lf 84122371432583) (lf 98966247473176) (lf 84122371432583) (lf 84122371432583)) (lf 1433773) (lf 15906480325) (lf 1080995317913796782)) (node (node (lf 29139004465157) (lf 15033720928) (lf 29139004465157) (lf 29139004465157)) (lf 132503030800529) (lf 1540282755446259734) (lf 141303419248833)) (node (node (lf 51129237020685) (lf 15435874371) (lf 51129237020685) (lf 51129237020685)) (lf 68723839311925) (lf 1008928926708908190) (lf 3457321)) (node (node (lf 123705863938193) (lf 16912466044) (lf 123705863938193) (lf 123705863938193)) (lf 15369576645) (lf 66528037642313) (lf 3375457)))) (node (node (node (node (lf 1409359877) (lf 3408241) (lf 1409359877) (lf 1409359877)) (lf 55528894341157) (lf 7896134315035445444742) (lf 136905372803241)) (node (node (lf 112710479126669) (lf 105563585773596) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 16040714439) (lf 1040505)) (node (node (lf 47830433718279) (lf 109962437656616) (lf 47830433718279) (lf 47830433718279)) (lf 846776247694688404) (lf 53332555816989) (lf 3514795)) (node (node (lf 8117414157133615939724) (lf 13422805064) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103915996946589) (lf 15504023779) (lf 3309885))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56627600613383) (lf 1044949476249731208) (lf 110016382146554406048989228)) (node (node (lf 44533509398541) (lf 98966650126366) (lf 44533509398541) (lf 44533509398541)) (lf 16040452239) (lf 101553901283135817486237712) (lf 208915598770268)) (node (node (lf 13745439023113) (lf 125356405981236) (lf 13745439023113) (lf 13745439023113)) (lf 2039961) (lf 139103322218701) (lf 3162391)) (node (node (lf 8191210140627843072142) (lf 138553498501216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12953575583) (lf 1062975421309026468) (lf 3293511))) (node (node (node (lf 13355901063) (lf 123154966773776) (lf 13355901063) (lf 13355901063)) (lf 10920940892388331929608) (lf 5436448837) (lf 69826572574823)) (node (node (lf 10403094675) (lf 12080021539) (lf 10403094675) (lf 10403094675)) (lf 91882494649641645491191824) (lf 132506252353681) (lf 1153060608667254972)) (node (node (lf 102815008792731) (lf 15772155968) (lf 102815008792731) (lf 102815008792731)) (lf 12550824091) (lf 53332689936415) (lf 3522847)) (node (node (lf 35736342700049) (lf 16108052592) (lf 35736342700049) (lf 35736342700049)) (lf 565315) (lf 66527500755045) (lf 3293521))) (node (node (node (lf 110512261111943) (lf 109961363914776) (lf 110512261111943) (lf 110512261111943)) (lf 1532079) (lf 15906480269) (lf 13577312605488510992464)) (node (node (lf 99516339626131) (lf 15436374118) (lf 99516339626131) (lf 99516339626131)) (lf 1482931) (lf 122060220711062) (lf 1157563658807279808)) (node (node (lf 85837127537679366701088780) (lf 16107724912) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 33538661785629) (lf 53332689952801) (lf 3195179)) (node (lf 123708011454609) (lf 13758931077) (lf 132506789404901) (lf 3490145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd436e85491165 0x20bc3fd49f986ca 0x27f62c289fb8e96 0x13da402c83f1009) (w 0x52c3a387230fc6 0x28a500c55b13ff 0x156c27b40a388f2 0x281641f883c9407)) (q (w 0x161435f8a078ff2 0x282e34d85d29413 0x13ac322803b0805 0x283635986d709d2) (w 0x59e0c380df02cd 0x66c0d1835702d9 0xec080801a941f 0x2122508c4e909d6))) (q (q (w 0x49c00d4a139096 0x103427f4a158246 0xfe42764a178ad6 0xc4250dc1111433) (w 0x4745014a1d81e6 0x1db640d876c9407 0x287e37486e712ad 0x287c4df86f512c9)) (q (w 0xeec1e08286943f 0x1d5641f87549443 0x1d5e3c8882f0ead 0x259a511c83f0f51) (w 0x1f3a512c9f70dd2 0x212c3fb4a279072 0x28ae2c488491453 0x16e2516c82f0f21)))) (q (q (q (w 0x28a43f14a2f8c8a 0x28c612285d49453 0x1ebc519c8010ffd 0x288c3c74a358b12) (w 0x28e65198586946f 0xc4a51dc7f90b0d 0x13f251ec7170f1e 0x15b427d4a3f8826)) (q (w 0x290e1f984e89483 0x1e9a522c41509fd 0xfcc2784a479096 0x292e32286de9493) (w 0x1d62388c7110e89 0x1fd43ea471f8e3e 0x1d1613a844d0f0a 0x6a3acc1030035))) (q (q (w 0x1c543c34a4d882a 0x1a9c4fa478784ea 0x294635a8286949f 0x13aa3a0c8290e81) (w 0x151c22d4a538a92 0x11bc21e4a558a6a 0x20fc3c74a578876 0x24344c1801a94b3)) (q (w 0x152c32586de9307 0x2976400879494b7 0x13c252fc41509f9 0xfcc2a38a618202) (w 0x2126523884894c7 0x2932523ca3707a9 0x18cc36f4a4d87ca 0x1eac417882c94cb))))) (q (q (q (q (w 0x29a629f859494cf 0x116a3c2c78504e9 0x1274535c50d08ea 0x6a536c59b0b3a) (w 0x494462c8bb118a 0x2322537c1290256 0x29bc479896f142a 0x1064207898c942b)) (q (w 0x29c619484fa94df 0xc44516ca2d1081 0xe0c53ac6c314e7 0x29e6079852714ef) (w 0x210252aca551421 0x28b43614a7b905e 0x1d6253fc31514fb 0x29e449c87598222))) (q (q (w 0x151423a899d09da 0x2954452850d08b6 0xc52540c20f132e 0x2a0e10d82d7148e) (w 0x99413182a7050d 0xdd4541891f0486 0x1ad436789531332 0x29e44ce86e90dca)) (q (w 0xff423b84791322 0x24e434e851308b6 0xec00d810301c2 0x2a0427584e901d2) (w 0x29c452a88a503ae 0xf944cb841f0d62 0x17342e58061041e 0x1b3e29386c284cb)))) (q (q (q (w 0x2a163728a81935e 0x2a0c4aa86e91501 0x1c644208a851356 0x248410d83150f22) (w 0x1ba44aa4a81848a 0x2a161c18375135e 0x8cc543c03909d9 0x16e42de82630542)) (q (w 0x2a1454089a307ee 0x1ac4107893b01e6 0x143c34e426383ae 0x6c22d83031503) (w 0x13b427583f907e6 0x26a410782630eb2 0x98c52a88a684c7 0x29262a38a4884c7))) (q (q (w 0xc42542c68f0dfd 0x2240a84a89946e 0x13b453584ea8113 0x9fc28986b894d7) (w 0xccc43b42818502 0x191c4424a8b867e 0xb0c254821b0d1e 0x1e441ea8587062a)) (q (w 0x1c5c38c87a90ff2 0x1bfc22d883d1082 0x29ac28986c301d2 0x1a740ee85270a9e) (w 0xca4190886d09f6 0x222c4488a5506ee 0xf241078579067e 0xff44424a8d9516)))))) (q (q (q (q (q (w 0x21d2547c4e91506 0x288c41e4a91848a 0x1dca549c3d11447 0xc3a54ac78f107e) (w 0x20bc3d54a97945a 0x14542ba4a998eea 0x2a6e0df81b7093a 0x2a7634e86cd09d5)) (q (w 0x1a7254fc3f70b79 0x29f41874aa18d6e 0x2a8e1c1852714fb 0x2204552c6a71125) (w 0x1ba44484aa78826 0x2aa61ba838310f2 0x1c5c10a878f0629 0x1b0c0748a729557))) (q (q (w 0xec06e801a955b 0x144c27484eb09f6 0xc8434e4aaf8a1e 0x106422d8aaf1563) (w 0x83c1f28aa51102 0x2ace44585cd00c2 0x1b942a28a8f1119 0xce443c81dd151a)) (q (w 0x2aa44458a6b01d2 0x2a44538844f0d62 0xf94559844f083e 0x2a9c2e685cf00c2) (w 0x21ba538c8770b96 0x16140e08a8d83a2 0x224c35c855906c2 0x1b0c41e87170ff2)))) (q (q (q (w 0xce4192887906ee 0x152444088910652 0x128420c849d0a36 0xf9452a8a1108ae) (w 0x21dc4458061041e 0x2952538ca7110da 0x2a3e030820f07ca 0x29c653885cd1561)) (q (w 0x29c6538830b1515 0x744548c3b307a5 0x2aa641787c4954f 0x2ace2168ab18ff6) (w 0x1cc4284ab58b12 0x1e044148708956f 0xa8432c4ab9800e 0xa1a55dc5b90b7a))) (q (q (w 0x20bc3ba43a18742 0x13ba55fc821157b 0xe441d04ac18a36 0xe8635388808723) (w 0x1b0a561c6330d81 0x1b0a562c717107a 0x2b262c58ac7940e 0xc3a565c4011575)) (q (w 0x14dc28c4acd86ee 0x19442dc4acf82c2 0xe4c1d2828695a3 0x2b4e10d85ac8727) (w 0x39a389c7150e25 0xddc54547158606 0x1adc182869c95ab 0x2b6610d825a95af))))) (q (q (q (q (w 0x1acc34e4adb8bde 0x2b7e503858a95bb 0x2b8610d85f50b59 0xf42549ca930d85) (w 0x162a571c311146e 0x2b1c2c24ae5896e 0x234c50189aa95cf 0x280c514858495d3)) (q (w 0x172c3584aeb839e 0x2bbe51186c095db 0x2802578c6a713e1 0x28143a44a01823a) (w 0x1f22579c14d0d92 0x2bd63bc87c99002 0x17ec25b825f085a 0x1c843a84af785ae))) (q (q (w 0x52a57cc14d0ea3 0x12f42c44afb822a 0x1c26384800695fb 0x27f40a6470b8e16) (w 0x2bde03a8af693fb 0x2bfe49289591392 0x6ea580c5f50855 0x1bc0a54b0382be)) (q (w 0x2c0603a8b00960b 0x1afa583c115028d 0x1d44524b0988d2 0x1c843bd4b0b9136) (w 0x12dc2fd842c8ef7 0x67a587c075161b 0x57c1434b1182be 0x1c8639087969627)))) (q (q (q (w 0x162a55ccab904e9 0x12dc2134b159562 0x1e063c08274962f 0x10ac58cc5f51391) (w 0x113258dc075161a 0xe3c1434b1d8fa2 0x288c364438f873e 0x12dc03a892c873f)) (q (w 0x208e4128822963f 0x162c3428b218ffa 0x2c9655884269647 0x2c9e4fb86e513e1) (w 0x1d22594c1610a31 0x2b6a595c78f107e 0x24e44c88b2d85ae 0x1f1a597c91f1332))) (q (q (w 0x2cc63a687c7904a 0x2ac42c44b33829a 0x6fc0f38854966b 0x1d45998b0c90ab) (w 0x5344fd858a966f 0x2cee32985ba9673 0x2cf60f181d7113d 0x1c0e3828703000d)) (q (w 0x1d34382c8250eed 0x86c2de89cc967f 0x156c5754b41842a 0xf5456287a895d7) (w 0x2d162a785849687 0x1eac5a3c82f0e95 0x2d2e18283629693 0x280e4d88a0311b1))))))) (q (q (q (q (q (q (w 0xe9a5a6c33912a9 0x2cac1894b4f8546 0x12dc59a8b0c96a3 0x2cd63538932961b) (w 0x3a45a9c51b09d5 0x29bc131898c96ab 0x26a44d5892115ee 0x83c20283e512aa)) (q (w 0x17342e580610476 0x91419484fb04c7 0x1ba42a7855916af 0x2ccc58d4b598dca) (w 0x2c942c44b3380ea 0x2ccc49684b70bda 0xfa41fe8aff167a 0x3a4547845b09d2))) (q (q (w 0x2a7431886b30d9a 0x2d5c24e82650d3a 0x8ec20283e50d4e 0x2d6437286e90b9a) (w 0xc841228a7115da 0x1b34521845a953b 0x98a366c69d0d66 0x91454e84130d4e)) (q (w 0x29c457686e50dd2 0x2a7625b89aa84c7 0xc42592c6a712a9 0x1fe4599c7170f1e) (w 0x103c19086cc96af 0x9144998af7133e 0x98c5128b2713d6 0x173411d840507ca)))) (q (q (q (w 0x98e57686bb14e2 0x29ba366c4010b79 0x52a5acc99f0d4e 0x1d40a54b5b9692) (w 0x2d7e07a814c96bb 0x2d8610d85f504b9 0x29564af8a55113d 0x4545b1c54f09f5)) (q (w 0x2d963fc81470b0a 0x6725b3c6a7135d 0xea45714b6982ba 0x106454e8a6e96d7) (w 0x1d3c52e8310953b 0x13dc514858894bb 0x12dc57588c689ef 0x52a514c405153a))) (q (q (w 0xbcc0684a9d9662 0x2cc6353896695d7 0x1d225b6c33912aa 0x149c1c1814d158a) (w 0x295403a8b3d01e6 0x104c20c8953151e 0xce44af891916da 0x29c4030820f07ca)) (q (w 0xce44b24a55848a 0x29561318a5516db 0x2c9a5b7c40109e1 0x103c4ce8af716ce) (w 0x29c452a823b080a 0x2bde13182451262 0x2a7a5b3c6a7164d 0xf544e687a91556))))) (q (q (q (q (w 0x3cc5b382d71506 0x2a3c20f88b506ea 0x1841f289af15ee 0x29540f185cd0b96) (w 0x91449889e714e2 0xff44e64aab84c6 0x1ddc18a8b611682 0x116c38b871d0f1e)) (q (w 0x53455787490e9a 0xc841ba80f30d3a 0x26745478075116a 0x24c455584130832) (w 0x8ec10783e513ce 0x98c2e685cb00c2 0x29c452a81e3048a 0x53459f8b608e3b))) (q (q (w 0x226c1fe80751156 0x2b9c28d852709d2 0x2a3c535845b01d2 0x1a742a78631155e) (w 0x994194832109f6 0x83c1f284130832 0x9142e680610476 0x1c741bb8a7103c6)) (q (w 0x144c2ba477794aa 0x1a9c45b4575893a 0x18c45478aab914e 0x37c0e08894955f) (w 0xec03a801b1402 0x13ac45388a51136 0x83c20283e51422 0x215445e4a0180c2)))) (q (q (q (w 0xc540d480c104aa 0x5341e883d50b16 0x1ea43fc8791028e 0x210438b87190e92) (w 0x15343618ae7107a 0xddc0f185790a36 0x30450084e88183 0x15d40f18329064a)) (q (w 0x128422b844f0af2 0x1c743bb8aaf081e 0x29c4131824514aa 0x109c2f6892c8183) (w 0xf245978b1b15fe 0xf541618a8490ab 0x15e43a587190f56 0x1bfa3a5c1e30792))) (q (q (w 0x3240ce4a018af2 0xd6417d8b0b0342 0x1a3c35c827906c2 0x18cc3a5814b1402) (w 0xf2436186c10a36 0x32608a863103c6 0xbee46380751179 0xbee17d83b31405)) (q (w 0x1a3c35c82790cb5 0x2c7c59743598c62 0x10041ac88550e97 0x2b2c3a5485587d2) (w 0x16f410a830e8e97 0x146c2c5874b06b2 0x4bc00d885509de 0xf441ea82c305f6)))))) (q (q (q (q (q (w 0x1f0c3fc87910296 0x1f8c3a487730f52 0x210439187170e32 0x454064883b107a) (w 0xddc0f1840507ca 0x39c00d40c98c62 0xd6435c840106c2 0x2ba217dc6990c62)) (q (w 0xd6620784051452 0xd640e08189037d 0xf542c582c305f6 0x1c5c3f187a90ff2) (w 0x1b0c41d883d0e46 0x13ac276851b0a9a 0x30407480c9064a 0x115c2508495081e))) (q (q (w 0xf942ba8aaf089e 0x18411d820f0af2 0x98c2e685cf0b96 0x78c12582450666) (w 0x295438e837714e2 0x16f44d140c18eee 0x1dd41878b61042a 0x1eac38b87190f1e)) (q (w 0x1d41d983d10f52 0x8ec53789211192 0xddc0f185cd0b96 0x10143f18a030d4e) (w 0x2b0c34740c9848a 0x1e9c41d83d50586 0x172c06487230313 0x12541bb81e30b9e)))) (q (q (q (w 0x6261bb81888193 0xb540df81e710d5 0xbee1e883d50752 0x2d844e78ac30b71) (w 0x20fc417883d0eea 0x1d41bb87a90f56 0x34c015801a86b3 0xbec0f3812f01a2)) (q (w 0xf5416a886b0586 0x3cc2938af28057 0x1a3c319802b116e 0x1d41ac83d50586) (w 0x8ec499899f1406 0x212c3f18377041e 0x6fa015c1e30312 0x1d40f3814b022a))) (q (q (w 0x3244c6885d114e 0x128424e82d514f2 0x29c40f1840f0832 0x1b0441e883f0e92) (w 0x172c161868f0c66 0x15e413183c90dfe 0x1c741bb85cf092a 0xf541d486a71242)) (q (w 0xac0f1837707a2 0x15e413183c90dfe 0x12542508419081e 0x17342e78a71093a) (w 0x10141f280610b96 0x1a9c49040c98e3a 0xbee03a8b608313 0x624353898d1346))))) (q (q (q (q (w 0x1dd436086330b72 0x1eac41f882f107a 0x1bfc01580c90f52 0x1841f284050476) (w 0x15e42e785cd0b96 0x128424a849d04c6 0x29c41e4840f0832 0x24ca015c71d06ee)) (q (w 0x267a064c9210ab2 0x6262078a6f0ab2 0x1d42158257061d 0x1ecc3cb80c90312) (w 0x1a3c31986c9108e 0xf542c282c30dfe 0x10143d487c30ff2 0x98c2bc85cf0b96))) (q (q (w 0x78c1e48419092a 0xfa438e837714e2 0x1c741bb8ac50056 0x626183869c8193) (w 0x1d45808af516c1 0x46408f870884af 0x15643e889ff1052 0x25cc4e289a3089a)) (q (w 0x1d412b89cf11f2 0xd66353899e84af 0x24822bac40f16b1 0x742ba8257166a) (w 0x3040c4801b0802 0x32429385230a3a 0x8ec38e802b07d2 0x1841f28405041e)))) (q (q (q (w 0x78c20c84830b9a 0x574073402b94e2 0x2532064c1010183 0x15d649d82578d4e) (w 0xae20c83330056 0xccc0158a550ae9 0x27da015c2450832 0xac57645cd8d4e)) (q (w 0x1c2657c88028057 0x153c535858501d2 0xca448b84fb00ea 0x1841f2841f067a) (w 0x22740eb8527128a 0x1ddc4a58945151e 0x29c41f2841f04ca 0xac358833304c6))) (q (q (w 0x2d0a132c0610b96 0x15644a6471785ae 0x1a3c31986c48e33 0xb5c42b894709ba) (w 0x21141ea82c305aa 0x16143ff88010f5e 0x2274293837d0e32 0x245c49a8a8f03c6)) (q (w 0x29c42e7893b128a 0xcf4209802b0666 0x1c8e2e582650672 0x29c23a5c7950621) (w 0x2a3c555872314f2 0xae132802b0826 0xac4d486a713d5 0x252a015c2650826)))))))) (q (q (q (q (q (q (q (w 0xccc358802b0e3a 0x2a2a015c5cb04c6 0xcfc0154263827a 0x9960b0819c8057) (w 0x1afa38ec0df0371 0xd7c34e47238c6a 0xe04360435f86c2 0x289c3f947758c72)) (q (w 0xf523bbc565089a 0xe0c44f478f85aa 0x16f423b85ba8f23 0x1f8e1f484f08fa3) (w 0x1fce1be81d507a9 0x1e5e3d987970625 0x2cfc0a647ff908e 0x20ee03a85fb04be))) (q (q (w 0x17ec41ec07504bd 0x9dc13c83c6907f 0x18042cf85d490ab 0x280653d880690af) (w 0x13e2501c56b09f1 0x4cc27e4a118ace 0x28a60998982944f 0x172634885c90d29)) (q (w 0x216a0a2c1150289 0xa1a52ac07500de 0x1eda535c38b0732 0x29c63ed87b79072) (w 0x1d62542c49f0cf1 0x167c2e9475987ca 0x2aae4178820951f 0x166a403c82f100d)))) (q (q (q (w 0x15ac2cd482f8ada 0x15042ce4aaf898e 0x159c29885988a83 0x29c0548ab88a63) (w 0x6ac0d7815702aa 0x18d436040a7838e 0x55641288088153 0xb020d7caab0f89)) (q (w 0x29ec41641c78162 0x57c1b147c58d86 0x202629d86de86c7 0x1752416c6450db1) (w 0x4242764a7b80aa 0x2b0e1f4842e9557 0x1a574c4730b39 0x17fc2ea47138e26))) (q (q (w 0x17cc4e44aed8b3e 0x2c40df4af38bf2 0x2be605680d295ef 0x219616b82d510c9) (w 0x1a123d8c7b30f61 0x16406544bb8976 0x14ec275405980a6 0x191c1fa85b895ff)) (q (w 0x2c6e2a785989617 0x2c7e1cd838d050d 0x1d7a597c59f0ba1 0x16d436b475f8f66) (w 0x2d063518a4e8b6b 0x2d0e2fe85f91331 0x2d6636b86970b7d 0xd601a829f0469))))) (q (q (q (q (w 0xd2051c0370145 0x18c435c4035841a 0x19ee316867a853f 0x108a33ac62d0ce9) (w 0x18b433b442387ca 0x10861f284208cef 0x107a2d0c3e70b41 0xf8c201441f87ca)) (q (w 0x93e107824e8807 0x195a33cc62d0cf1 0x18ac32c46578c56 0x196e315865a8cb3) (w 0x8ca11ac20d0469 0x83411b4233841a 0x8e61068238846f 0x190a35cc62d1509))) (q (q (w 0x189c32046438c4e 0x18fe313863e8c83 0xfc2120c20b0481 0xf8420543f187be) (w 0xfbe1ef83ee8817 0x19a2335c6290cd5 0x82411146698c52 0x89610482248447)) (q (w 0x2832536c3e314d9 0x1c3c0034a0d88b2 0x1c1e38380068e1f 0xa2003c70d000d) (w 0x1df413a40298e36 0x1c6e3bf82748e1b 0x113213ac78304e9 0x1f3c226477d8f9a)))) (q (q (q (w 0x1e0e3e9844c8eff 0x11323e6c7d50899 0x1f94285444d8fae 0x1d76425875c8a17) (w 0x1cc2285c84b0a15 0x20940144731904a 0x1d3e400874e8053 0x1cca3adc7b30eb5)) (q (w 0x20dc39f47338f66 0x1d9e41b87668e7f 0x205a3d9c8370fe1 0x20dc38647cf906e) (w 0x1df641b877c8e1b 0x1cda393c8390e4d 0x20e43cd47379072 0x1f4e41c880e8f37))) (q (q (w 0x1c6a383c8390e0d 0x20e43bf471b9072 0x1d8e41487628eff 0x1ee23b5c8290ed5) (w 0x206c3ee47b99052 0x1e40d80068fab 0x1e0a13ac81b04e9 0x1fd439747839036)) (q (w 0x1cee3fa873a8e5f 0x1efa3ddc7f50f75 0x1fd43ef47bf8fea 0x1f763fa87ec8faf) (w 0x1f32387c7f50e1d 0x1e943b247cd8fea 0x1dc63d287708ecb 0x1caa39ec7a50e79)))))) (q (q (q (q (q (w 0x115400d472b8f4a 0xf8e1f1801a88ab 0x6a3d2c8e70035 0xf7400d47df92f6) (w 0xf961f2801a87bb 0x6a1f3c3e70035 0x116400d445188a2 0x1f9648e801a88b3)) (q (w 0x6a3f6c9750035 0x254400d47f192d6 0x20064c3801a8feb 0x6a407c98b0035) (w 0x25bc00d481792fe 0x20964bc801a9037 0x6a414c87d0035 0x24dc00d483792e2))) (q (q (w 0x6e451801a9073 0x116a00cc01908b5 0x3c22d484b91d6 0x5600a845a801f) (w 0x168222dc9051095 0x81c3d245a18426 0x1e9648187de840f 0xf9a1eec8e907b9)) (q (w 0x23743f243e78426 0x1f9647d87ec8fbf 0x1fd23f6c8ef0fe1 0x244440047f191ca) (w 0x200648a880e8feb 0x206a407c909102d 0x23fc412481791e6 0x209643988289037)))) (q (q (q (w 0x20e2414c8f7106d 0x226400d483791c2 0x20e62298a0c8037 0x16ba425c21b0625) (w 0x86c187487d8436 0xdd41bb88b49147 0x17f42f9899091cf 0x241652c88a291d7)) (q (w 0x3c00a80191305 0x20142d5491d93c6 0x18d454b86c0926f 0xa8c36d49518436) (w 0xfa4276496b8cae 0x25c653383d092df 0x12ee16d86350975 0x189c14784690e89))) (q (q (w 0x273a4bac5ab0b5a 0x22724bcc99f0be2 0x1b5a4bdc37706fa 0x131c2ca496b92d6) (w 0x25fe1f485a8898f 0x1a124c3ca050151 0x1bc25e8261157e 0x291c187498b85b2)) (q (w 0x291e0f18ae4941b 0x266a542c11509f9 0x2a5e2028413161e 0x68a55fc36507a9) (w 0x12dc2174b67806a 0x2c5658a842e96e3 0x1b7c36d829b14a1 0x8f411f8ab894a3))))) (q (q (q (q (w 0xbbc1728286847b 0x98403280d49573 0x2dce1288215006a 0x2dd625784b50899) (w 0x195c5bbc6990db9 0xd404e809f063e 0x3c40a64b798346 0x2df62aa858496f7)) (q (w 0x1e841c483b70a3e 0x1c3438d8b750f32 0xd8a5bfc34f0f0e 0xf6c55c86b50602) (w 0x1a0c37085888603 0x2e0e16b83d49703 0x2e1631386290d01 0x2e1e105820904b5))) (q (q (w 0x2b3e3598571159d 0x39a5c4c751104d 0x3fc0ae83030262 0x278c55c886681ff) (w 0x209c5c04b8b921a 0x1c3a14b819006 0x12c5c6c1210e87 0x1f344098642971f)) (q (w 0x2e4638288308c87 0x17bc4e54b938d5a 0x154c2c24b958bf2 0x1a1428d8a64972f) (w 0xefc46c4a658b16 0x2e6e08b81469733 0x2e760748215063d 0x1e725cfc0b301a1)))) (q (q (q (w 0x28a5d0c38904ea 0x68c2778b79054a 0x28e2a4810f0dba 0xc7a5d1c0ad07c5) (w 0x152408781a3006a 0x15240878b78974b 0x2de634f88b710d6 0x19f40e181d703c2)) (q (w 0x1a640514ba784a2 0x1c39c40a3974a 0x2e5e28f8b968e73 0xc0c27d813707c5) (w 0x2dcc14a8234974b 0x16142a78ba5063e 0x13ac276851b07f2 0x28cc41a877b04a2))) (q (q (w 0x40c1f14b739066 0x2dcc4cf4ba5882a 0x2e3a5d4c91510d6 0x52c12f80eb01e2) (w 0x2e3e3bd8751029a 0xfba5d5c11514bd 0x2eb62d485ab043a 0x2de25d7c0eb02fd)) (q (w 0x10544004b7984a2 0x4e4081811109fa 0x2dfc1d788d91752 0x267c1e983d506f2) (w 0xc2c5bc869f12ce 0x2e1c3d886bb0cfa 0x12a45c288350ef6 0x208c53284bd096e))))))) (q (q (q (q (q (q (w 0x1ab44198a331062 0x43c2754b79974e 0x22da5d8c5491753 0xaa41274bb38d3e) (w 0xcac5bf8413082a 0x4e41d4837909fa 0x267c1e983d505fe 0x80c5d9869f12ce)) (q (w 0x299425b8b791762 0xc2c2bc813d0e02 0x2e9c35d867d04a2 0x2e1c4198a330f62) (w 0x208c5c288350ef6 0xcb45ca86ad1062 0x2de608887f08407 0xf725bfc2931741))) (q (q (w 0x40c08881471756 0x85417f831f01d2 0x25cc58789690b5a 0x2e9c10183e107be) (w 0x20ac40288350ea2 0x2e5435688330f92 0xf7634f89b08407 0x104421b42038406)) (q (w 0x75c05188b2974f 0x151452140a38386 0x13ec2b9891c9767 0x23545ba81390a06) (w 0xde41d883b30f0e 0x258c1ea83d3069e 0x278448587b1065a 0x4442754bb59302)))) (q (q (q (w 0x4ec2c283e70a36 0x289c27c84fd0a9e 0x2a5e4f185a1152e 0x289c27e813b1305) (w 0x286c48e840d176f 0x200c54b869d0d66 0x2ecc4598bb50f96 0x28c25b899b1762)) (q (w 0x2a5e17f82510cfa 0x2ed62b985711239 0x258a5dcc13909f6 0x200c3d8832d1522) (w 0x2ee2548c5610b12 0x209c5324bb99766 0x266c03a8b8f1006 0x235419687011772))) (q (q (w 0x2a5c5d888b31522 0x242c5ca857913ea 0x94433e80a31302 0x275a051c203135a) (w 0x299620982038d4a 0x3c00a80190fe1 0x9842d386849523 0x2a5e03a84b7085e)) (q (w 0xf545ddc69f12cd 0x2e5435688350f62 0xe5c1d18b3d06ca 0x286c4c14bbd8146) (w 0x299451384fd0276 0x2a5c4cd8bbf93ea 0x2aa441189cb172a 0xf543d587ad157a))))) (q (q (q (q (w 0x2cf45de89ad12c6 0x28c1b283970746 0x3c00a88008147 0x21406a439793d6) (w 0x1ec57c4bbd812e 0x2f0604e80ca95f3 0x25625e1c32d1679 0x12d42c54bc5865a)) (q (w 0x19c08d814a978f 0x8242d588f89793 0x2f36248867e9797 0x23025e7c0fb0291) (w 0x3a45604bd18272 0x10bc0a6858b07d2 0x2eea560c075096e 0x4ec4004bd385ae))) (q (q (w 0x2f4e1968bd297ab 0x2f5e58e87b91759 0x29125e9cbd30145 0xcb44b14a45826e) (w 0x2f4c0518bd985ae 0x261431a85a88147 0x16225e9c3df12e6 0x2dd422686830922)) (q (w 0xcb44b24bdb970a 0x27625efc2d717bb 0x2f8e2098be18d42 0x13ba5f2c0e909d5) (w 0x2f0c4bfc10f12fe 0xdc2014be78c6a 0x43c0d184ef08f2 0x1afc28d8be697d3)))) (q (q (q (w 0x20145ef8635140a 0x2f9e5ca86ad1056 0x2f5a5f5c7b51759 0x162433f86290922) (w 0x20c4411882b100a 0x1d443e48ac10c6a 0x1ab44198a33106a 0x12bc31a8bd68923)) (q (w 0x2fb45d488ae97db 0x2ea444f4bed97a6 0x148c5f6849097df 0x1afc28d85270a3a) (w 0x20145e98bdf0c6a 0x2f9c560882b140a 0x28cc41a87510f92 0x12465ca86ad1066))) (q (q (w 0x22aa5efc2d71789 0x2f9e29384eb021e 0x12445ef4bed8a36 0x4dc52f44918146) (w 0x13b41fc87f514bf 0x22d446b810f01fe 0x13e25efc1d7039e 0x2eac3fa4be397c6)) (q (w 0x3a40818111028e 0x153c2c2851b09d6 0x2a5c4ce8bdf17c6 0x20d43bd8751139a) (w 0x208c4198a330f92 0xfba5d5c6ad1062 0x2f7e13085af00d6 0x12d435f851d17ad)))))) (q (q (q (q (q (w 0x18d454b8685095e 0x1f244158a05100a 0x2e1441a877b1066 0x2a5e35688311046) (w 0x2dca5ebc1e31789 0x15545f1c8cd03ce 0xdac1b2878717b6 0x1ec4196895907aa)) (q (w 0x208c5c2877b170e 0x2b044c888fb1062 0x161441a87510f92 0x12f443084b50952) (w 0x1ab44198a330b16 0x2f8a5c2c8ab021e 0xcb44ac83d3075e 0x43c5c282a9071e))) (q (q (w 0x271c47d87b11156 0x1d443e48ac11322 0x12f443084a9106a 0x1ab44198a330b16) (w 0xdc61b886c28553 0x2814361837d1789 0x2f5c15486ad1056 0x18e435f42a9952e)) (q (w 0x12445d58a050552 0x1ab4415880517a6 0x2a5c5f68b950146 0x20145e984911756) (w 0x2e5405186ad1056 0x149c5d488a68553 0x268c31a86bf0a36 0x20ac50282a9135e)))) (q (q (q (w 0xaa60518b950d5a 0x260a1c7c2150b55 0x2472248cbbd15f2 0x3a427646398a6a) (w 0x2b061548bd8952f 0x146c2938ba91165 0x27d453284f8970b 0x25bc2d44a65935a)) (q (w 0x286c20a89830206 0x2eae39189ca92df 0x299427585471769 0x299608788d5135a) (w 0x1a1453284b71335 0x22cc5d588431046 0x27cc31a81d7039e 0x2e5405189cb1582))) (q (q (w 0x151c48e4a658552 0x2c8e25b8b229757 0x2f4e09881371305 0x2eda514c13b1451) (w 0x1c8c420880712de 0x2994591899b1436 0x272c31a89ad172a 0x2b0405182a913e6)) (q (w 0x28c15489f3170a 0xaa6074814c8147 0x9724b7c2ff063d 0x1d44033814b0096) (w 0x4e427e4a658ef6 0x1df440686409583 0x2ede035825c9647 0x2f0a591c6271645))))) (q (q (q (q (w 0x1c343c44bd79762 0x2f5c5ee4bd985be 0x1df43ec4bd783c6 0x1edc5d64bdb897e) (w 0x13e25eec4bf0fb6 0xa3c3204be38826 0x1f6c3e98bdd17db 0x20142128485097e)) (q (w 0x118c2d44bf19056 0x20ac4028bf108be 0x1c4c3de4bf18d5a 0x2fce1ef802507de) (w 0x13ea0e3c3c5038d 0x940a64bf58272 0x2fe608a84fa97ef 0x2ff60378bfb8296))) (q (q (w 0x20d43a880a317e2 0x2f5c2c2854f0b16 0x2fc635688331466 0x2ffe1f083df1601) (w 0x2c02600c24b0721 0x484532804d0b4e 0x2c8c40685550e7e 0x1f245ff828f0c82)) (q (w 0x52c0a680d91066 0x2c0641a875100ea 0x25ba601c9e90eed 0x6a41e88365071e) (w 0xfb43a1438f9806 0x201453285af0242 0x20cc3e48bff1056 0x1d40a5814d01b2)))) (q (q (q (w 0x276a3a1c8350ea2 0x1a8410789eb1802 0xf441d482ff0656 0x1d0c10a896f06ca) (w 0x2f2c4b3838f0aaa 0x52c07481151602 0x1d42588bff029a 0x1d443d880a3133e)) (q (w 0x1f244158805106a 0x1a7c24286ad1066 0x162c2c28bf1065a 0x1ab44198a3317ae) (w 0x4ec09987f4871f 0x2c0634f89f68e87 0xcb44b3438f871e 0x14025f8c1e317af))) (q (q (w 0x189c35f4c018272 0x2fc634f8bf09807 0x3016105820904b9 0x18f4603c28d0d91) (w 0x302e1b586c29813 0x1554606c0010241 0x52c3bf80d901f6 0x12fc03a8bff029a)) (q (w 0x1cfc3eb86bf0c76 0x1e243c683710e6e 0x1d4416f8bd90f16 0x302460187c9106a) (w 0x162c242882b140a 0x1cde35688331466 0x1cfe41a875117f5 0x1c1c04a8baf070d))))))))) (q (q (q (q (q (q (q (q (w 0x12fc3ed87270f36 0xe1e03a806b00ce 0x1ddc36185090e7e 0x300c41a875b0616) (w 0x153c356882b140a 0x1c2a393c989090a 0x97408b811b043a 0x1f6425f80750296)) (q (w 0x1c9c2aa877d163a 0x300c41a877b0ea2 0x2624242882b140a 0x1ab44198a330b16) (w 0x1cfe31d86be8e4f 0x1cdc13982ab0e4d 0x2fc439f8c090616 0x9ce356882b140a))) (q (q (w 0x1d41f787bb0f19 0x9c460285ad05be 0x1dec13980030412 0x281439f8c09106a) (w 0x9c6356882b100a 0x1b0c1be8c0d01f5 0x52c3a280d90aaa 0x12fc03a8bff029a)) (q (w 0x1e1439d87110fae 0x300c3e488350ea2 0x28cc2c5873f090a 0x20ac5028c0b1066) (w 0x29c425f42738d5a 0x16b403a83ef05bf 0x9cc0018209180a 0x1dec1858271058a)))) (q (q (q (w 0x1cfc2428c09106a 0x20cc5198bf10b16 0x1ab44158805140a 0x3ee39c80fa8007) (w 0x2fc434f8bfd0005 0x20d43a880a30a9e 0x25ba001c6ad071e 0x2fc42c24271842a)) (q (w 0x1ab44198a330006 0xe3e0358bf68007 0x5340a580d90e25 0x20d2388c255043a) (w 0x117c1f747278ea2 0x1ce603a825c8e6f 0x20543818711176d 0x111425f4711901a))) (q (q (w 0x11ac59144458892 0x9be4ba85ab04de 0x1cee233846b0b5d 0x1fac3bbc0eb0a55) (w 0x1e3658e87830e16 0x20523cdc64d1441 0x189c5f687d78f0e 0x29c623585a892eb)) (q (w 0x52c393c7270d59 0x2ebe1968bee9647 0x3ac3dc87e90a55 0x51a3f4cbf307de) (w 0x1a7c5eb4bb797ca 0xf441a881ac97af 0x2f2438587810756 0x5345aa800286a3))))) (q (q (q (q (w 0x1ab441a875104aa 0x9ba5f8cbd703c6 0x2fb42d7426f8a0a 0x1f6c3db87d307de) (w 0x9bc2c487b7897e 0x201439d88331466 0x52c03580751056 0x1f4e35688350ea2)) (q (w 0x204c38887dd0eed 0x11243f485af17da 0x1d403582530fa6 0x1dec3a8814b028e) (w 0x201439d883514ca 0x1eda129c6ad1056 0x1a8412047118e76 0x36438387690eef))) (q (q (w 0x16223dbc25d029a 0x10e2137c26f0e22 0x21ac304841309ba 0x1c464f8899f13b6) (w 0x254295836902f9 0x2054409872b0fba 0x1c420becbed12ea 0x1cec0be85af07d2)) (q (w 0x2e3406d86a102fb 0x201441a875b0abe 0x1c4622486ad1056 0x5f23e9c3511719) (w 0x122435087d301b6 0x112422587110b12 0x19403a813f04de 0x1d443d882cd0f6e)))) (q (q (q (w 0x28cc3ad875f0ef6 0x201441a8a651066 0xb1412986ad1056 0x16b20bec1e305aa) (w 0x2fc40be8253871e 0x78c34f80030146 0x20ac40288350ea2 0x244c4c48bd70d5a)) (q (w 0x1d4216417d8d3e 0xe3e31385aa84df 0xa3631e828d0d81 0x2282225c3ad07a1) (w 0x43c3f147119752 0x82444b85ad0f6f 0x205628d8bae8fd3 0x20524bac4ab0859))) (q (q (w 0x2d540a648158a4e 0x1d4412a881503c6 0x3ea12ac6ad106a 0x12242c4481581b2) (w 0x2e34226855f06a2 0xf8a1a8c1e30e26 0x1af42d74489807a 0x1ed41db83ef07a2)) (q (w 0xe3c38d870d0f42 0x2f5e5d4889487df 0x1bf425485c90655 0x162417f89f113b6) (w 0x1aec2bc84fb0a9e 0xdac1e883a90792 0xdac36086330d42 0x28c1a8811707de)))))) (q (q (q (q (q (w 0x1d443d8851d0a46 0x1c445198a050ebe 0x146c29387e91066 0x29944158805071e) (w 0x454356883503c6 0xfbc03a814c87df 0x1d441858253102a 0x20ac40287e90e22)) (q (w 0x78c532851b0a4e 0xf42129c6ad106a 0x2eda1f7c36b0756 0x78c28d875104a6) (w 0xb1416686ad106a 0x5f412a869f0586 0x12e421742538006 0x149c1298bae84ab))) (q (q (w 0xe001851b02fa 0x273a0bec51b17ce 0x92c19542538d3e 0x105408187e48b93) (w 0x1fa627e8a1b09d6 0x53406c80f106a1 0x4543f4899100ea 0xd464b988f9138a)) (q (w 0x10b43b084ab0ef9 0x1345328991044a 0xd443f4800100ce 0x147c2928bb7022a) (w 0x1f245198bb11156 0x20cc3d887510ebe 0xb1416686ad106a 0x146c4b989c50616)))) (q (q (q (w 0x2e740a64001978a 0xd463a8806714ca 0xc02000c0011399 0xe8c37686df0f36) (w 0x22ac4ac88cd10c2 0x75c0f181cf03c2 0x5f44e680010386 0x27244e388fb0a36)) (q (w 0x2642000c0a30006 0x52c3f280751436 0x13ec08a813b0266 0x1ab441a81e30ea2) (w 0x20cc51985850a9e 0x5f65e281e30d5a 0x3c00c80150fc9 0xc000817c8603))) (q (q (w 0xe1478c068003 0x5f62ae81a9076d 0x5f42c484ab1759 0x1c3438d87b50f42) (w 0x28cc41588050e8a 0xd3c3bd8b871066 0x20d43d883d507a6 0x43c4b7417d8d5a)) (q (w 0xac412d8215116e 0xd943bd817d0762 0x20d43d883d307aa 0x1c345f5417d8d5a) (w 0x1d86356882b100a 0x1d84158827104b5 0x52c0a3807501d2 0x1dec5c3875102fa))))) (q (q (q (q (w 0xdec1e9834f06ca 0x1ab441a87b107aa 0x5f44bf88ae82fb 0x148c28e85270d7a) (w 0xf5441588050a36 0x5f635688350f62 0x86412d8a650eed 0x1e843d1871b0eda)) (q (w 0xeda3b0c77b170e 0xf541a787610d3e 0x1ab441a87b107a6 0x9043b887bc8ec3) (w 0x1ac130476d97be 0x1c440be4771843a 0x2e6a0bec51b0a4e 0x1e64387838901d6))) (q (q (w 0x1db2075c70d0f0a 0x98439d86a100ea 0x3ac10c829304b6 0x20143a887611792) (w 0xf4c1a78b871056 0x1dec3b887b107aa 0x13a2075c6ad106a 0xa4e31385a907d2)) (q (w 0x1cee28284450b11 0x110423085650b11 0x1f543ee873b0a56 0x1e643ce879f0f66) (w 0x28fc4cf473b8712 0x1a840bc8b0713b6 0x97c03a806f0e76 0x9b41d883af0562)))) (q (q (q (w 0x28cc3bd87510616 0xf541e9834f1066 0x1cee35688350f62 0x16a41bc87d70c81) (w 0x3ac1ef84430e22 0xc2c0be82930e76 0x2e1c41588050a36 0xf541e9834f0ef6)) (q (w 0x28c35688350f62 0x12c40a40eb8002 0x2e1c12f814b029a 0x1a7c5d488b682fb) (w 0x13f2149c51b0a4e 0x286c27584e9174a 0x51a320c8e512a6 0x2de427547118e4e))) (q (q (w 0x1906320813b0266 0x8543568b9104c1 0x227c1d1810f12de 0x2cfc130473b92ca) (w 0x1f244194761829a 0xfa4356842f0edb 0x3a43c684ef0956 0x146c0a5814d0096)) (q (w 0x253c3b8825f0e4e 0x2e4c03a895d11c6 0xcb4149851b0c82 0x45d7851f0a4a) (w 0x1f8a075c0eb0a36 0x3a4138429381d2 0x16b2138c14d04c2 0x5b2320c773100a))))))) (q (q (q (q (q (q (w 0x1edc217477783d2 0x78c0eb8bee8f37 0x34c0818ba28f3f 0xbe450d84eb09d2) (w 0x229444c885309ba 0x2f5c3d0cba91162 0x6a3dbc06500ea 0x21403d84eb0206)) (q (w 0x1e845d488a510a6 0x43c27747a197ae 0x1f243cd87a08faf 0x1edc5e186ad1066) (w 0x73c0f085810f3e 0x28c28d81c303ae 0x2d9c4b740eb81d6 0x122610684888b03))) (q (q (w 0x1e6e1ea8a670d59 0x51a3cfc1390655 0x153c27580e917f2 0x20cc3a88a330b0a) (w 0x2e3a3dbc6ad106a 0x2e1c5ff85850352 0x1f2451983d30296 0x20cc3d887510ef6)) (q (w 0x226603a86ad106a 0x9c63a8877b04e1 0x1ca428480950305 0x12e43858713089a) (w 0x36410c84b10956 0x97c2c585850096 0x52c0a6877104c2 0x1d443bd875b1466)))) (q (q (q (w 0x1d435688351066 0x1ca64af8a908307 0x14023dbc0eb0f6d 0x1e845f7497f880a) (w 0x1ab41b287c48f43 0x2cf439d810f0b02 0x7843d0807504a2 0x70c0eb81e3039e)) (q (w 0x407587b7065a 0x3a44b745818146 0x85427d8115028e 0xdec38d82b104b6) (w 0x1e6c1e98c0b06ca 0x1dec5c387510f62 0x28cc2c2854f106a 0x20ac5028c031066))) (q (q (w 0xd945b9473b8d5a 0x227c36181e7021e 0x23944a988591182 0x1f6c25480010e76) (w 0x20ac502873f097e 0x28cc2c58585090a 0x28c07586ad1066 0x1e861be879a8e77)) (q (w 0x1dfc1c28509070d 0xdc43d0894f0d86 0x2e1c3ad830b0e76 0x300c00088350ef6) (w 0x1cfc03784bf0fb6 0x1614242882b140a 0x1ab44198a330b16 0xf4a1b8c0a301d6))))) (q (q (q (q (w 0x18f44a78273075e 0xdc42aa8bdd0efa 0xc2c03784bf0fb2 0x1dec5c387b10146) (w 0x16142428001106a 0x28cc2c5873f1806 0x20ac4028a051066 0x482139c0eb0d5a)) (q (w 0x302c15887810e82 0x300c5c387b107a6 0x3643bd825f0096 0x4863a8814b029a) (w 0x20d4361836504e1 0xdc6356882b140a 0x41b8807504e5 0x117c16f427381d6))) (q (q (w 0xac45bf42df8e6e 0x201412d838f0b5e 0x20d43bd8b871056 0xec45d0425b869e) (w 0x111425f8565088e 0x1e643ce87b30faa 0x2e1c12d82190712 0xd3c24288350ef6)) (q (w 0x12fc39587e084b7 0x12fa1b8c465012a 0x1d4c3ea80070886 0x5fc06d850902b6) (w 0x25bc074814706e2 0x96c1bc85ad042a 0x9c4033806f05be 0x1e6c1e98365069e)))) (q (q (q (w 0x1d6c3a887b10616 0x1dc45c3882b100a 0x161424288350ef6 0x1ab44198a330b16) (w 0x4c409b8454800f 0x1ca450d840d09fe 0x23044b285450a66 0x153c00388e512a6)) (q (w 0x1ab44198a330b0a 0x25bc10a85ac800f 0x51c03780e905be 0xf4c1b281a904e2) (w 0x20ac40287b10f36 0x1d44242877b0ee2 0x15844b386ad106a 0x160400080a3000e))) (q (q (w 0x20cc51985850b16 0x1e13980eb0d5a 0xd9444c895d0305 0x1d45ff827102fa) (w 0x1d44075830b000e 0x1dc45c388330f92 0x435688350ef6 0x11d42a64001865a)) (q (w 0x78c4b3400789da 0x619680010d3e 0x132c0dc819101a1 0x4dc05680150ae6) (w 0x19b420c84a681d7 0x56e2b980b30996 0x5fe5db81150fd1 0x18fa0c1c01907c9)))))) (q (q (q (q (q (w 0x19a20c8c7cd1026 0x2be43f2425b903a 0x94a139c4dd177a 0x12a421e40018002) (w 0x1fec2a780510b12 0x13ac27c80dd07c6 0x1fa42748b471436 0x104c2ed88fb02fe)) (q (w 0x17cc47585e91386 0x27ec0a5417f8002 0x45416fc58504a7 0xd3e27c84fd0a9e) (w 0x1bc21e84dd10c1 0x5fc28d834f00ca 0x270c2098af30bb6 0x447585f30bd2))) (q (q (w 0x3fc17c827282ff 0x22ac4ac88cd10c2 0x75c0f181cf03c2 0x23ac2f9817f0386) (w 0x1132000c00115e6 0x36440a8713172e 0x9ce35089a482ff 0x1e121a7c36b0895)) (q (w 0x174a1b8c2c5059a 0xf721c2c66f0496 0x5440b40018002 0xe1e4d48019001e) (w 0x16241c4cab1085d 0x1b8c35286688887 0x111e3d38a13088b 0x1242225c0011709)))) (q (q (q (w 0xba4589446583ce 0x79c24881bb05e6 0x4e4037886709ba 0x243446a812101fe) (w 0x1fe450289ad13c6 0x22cc1e983a906f6 0x200c3d883d506fa 0xede3d183b6897f)) (q (w 0x12440dd82f31625 0x14264f1890d03ce 0x27d22aac07515f5 0x288c1a745658002) (w 0x2a6412f45819816 0x4e45b145e987a6 0x1cae4d6856111aa 0x1d443bd8b8f02f9))) (q (q (w 0x162c58a880307da 0x9bc4cd417d80ea 0x1a44243848d09ba 0x2074352865d0cd2) (w 0xf2c43387870dc6 0x242c16182d5058a 0xf2e1bd89ed13c2 0x6d44c1810b0331)) (q (w 0x2ed404f80cd015a 0x219c25f84dd03ce 0x19403a806f1336 0xecc46a812101fe) (w 0x1afc31983cb07a6 0x28145098aa91166 0xd941be837b0f62 0x200c3fc87f70ff6))))) (q (q (q (q (w 0x1604395858515ce 0x15e422585650dfa 0x1aec05189ed135a 0x2352090c00112c6) (w 0x27d42b081999802 0x219a0dac4130a9e 0xb0c16a869509ba 0x2ed423a81a28797)) (q (w 0x25c28481e70872 0x1bc085886709ba 0x93412c898300ca 0x3fc195823b0496) (w 0xea41d988d50272 0x169445983cb07a6 0x1afc1b2837d0c66 0x28144fa86c30dfa))) (q (q (w 0x200c3fc87b10ef6 0x15e417f81b50b0a 0x104c2ed89630d76 0x266c5c285e113ae) (w 0x26b409089cb0bea 0x42e00080a313da 0x13f2090ca2909f5 0x96620a81b58276)) (q (w 0xeb41b487b107a1 0x149421687450f96 0x2ec428088b3080a 0xb344c089e11216) (w 0x272c2fa8963058a 0x9c21e5c99b00ea 0x10b2138c7b1157e 0xf2c13887cb12fe)))) (q (q (q (w 0x1d44e585f50af6 0x15744b1854f1336 0x2acc2c543cb8aa6 0x247420c82028873) (w 0xfa427785450a66 0x2aa40a6842b01d2 0xda41e887ab168e 0x1d141d68bb11166)) (q (w 0x140420284390962 0x17d44c089e11216 0xb3416280751396 0xec41bc87848897) (w 0x121e1e983d5075a 0x53412f804b02fd 0x1eac5a38abd0296 0x2ec41f688b3090e))) (q (q (w 0x1f2c40187cd0856 0x5f413884050962 0x4e41e5844b0a02 0x15742a9856111aa) (w 0x242c185854f13ea 0x27cc4b1898113c2 0x1d44e585f50216 0x5f600089ad1336)) (q (w 0x14ac1b4844707a1 0x1d1440c87e7075a 0x22ca0bfc77f0efa 0x5fc1b4c51f1762) (w 0x13ba0bfc4610956 0x200c1f487510552 0x5fc154c5890886 0x27cc4c089e11216)))))))) (q (q (q (q (q (q (q (w 0xb3428d89cb0bea 0x266c03a89f5058a 0x12c3c6417f92c6 0x52c0a6877104be) (w 0x121c3d58b47157a 0x1df43e687e70a56 0x242c1b480750bea 0x272c4f9898113c2)) (q (w 0x200c2c484610956 0x272c2fa817f04e2 0x258c4fa899b00ea 0x1cb424780aa82ff) (w 0xfb402687070fa6 0x1ec42fa8b150872 0x52c0a680d90ebe 0x1d42c288030ea2))) (q (q (w 0x20641d6844486d3 0x142a1e5c77f0e8a 0xc7c01a81a102a6 0x80a01ac3a30a92) (w 0x2e341a883910496 0x24341d483b30656 0x17d44c089e31216 0x53406c811505fe)) (q (w 0xd4603a87510296 0xd441e881710a15 0x1d440a687b101e2 0xd4459417180ea) (w 0x12ac25883cb02e2 0xb1416680e906d2 0x9c4509814d05aa 0x161440187f70ea2)))) (q (q (q (w 0xbfc0be89f502fe 0x26044f0890b04a2 0x42c4f989630146 0x266c03a89cb0bea) (w 0x1eac1e840358002 0x2d240a6410b968e 0x5f650986e282e3 0x5fe1e988490dc5)) (q (w 0x9c62a585371239 0x26b21a8c6b50db9 0xd601a8001177e 0xda65e98bb509fd) (w 0xe8e3a687c7085d 0xe540fa854717d1 0x111620c85d88797 0x247201ac32d0069))) (q (q (w 0x7bc1ed44478a8a 0x103427c444b85f2 0x2fa41e58638890f 0x25c068448d872a) (w 0x2cc2658455091f 0x12341e5853501d6 0xe544f1890d17d2 0x1242075c2f901fe)) (q (w 0x3fc17c80eb09ba 0x22cc4b188d510ce 0x75c0f181cf03c2 0x26b44f680350386) (w 0x100a000c0a30002 0xd627584ed08ea 0x1b62051c00b0206 0xccc00040eb8d6a))))) (q (q (q (q (w 0x3fe32686d88003 0x2b9a1cac3e90855 0x5424443cb8ac2 0x12460078402891b) (w 0x12fe27584ed08ea 0x1f32284caef07a1 0x2c72285c55d0aa6 0x175a2b2c55d0aa6)) (q (w 0x30122c0c66d14de 0xe5a2d2c2090c82 0x1fda1cbc9eb0032 0x1014542417d82fa) (w 0x190630386b08c73 0x52a334c5fb1631 0xfa4221472b967e 0xbc417382868e5b))) (q (q (w 0x1cfe08a897e8e77 0x5343a0c9fb0b11 0x1dc620e84fc8ea7 0xe242c1477d826e) (w 0x43c088801a8713 0x103420a81828eff 0x6400a880e8307 0x2c842c3478d93be)) (q (w 0xe7e1cf83d48f33 0x13e23cdca2307a9 0x10f23cec40d0ae6 0x40c3bf47a180f6) (w 0x84456e845a8eff 0x10f23d1c3e707ca 0x16823d9c07b09ba 0xc421a45a18c5e)))) (q (q (q (w 0x40c27647b7887a 0x1f4e287829e8f8b 0x233a3eac6a512b5 0x68a3ecc8d90d4a) (w 0x2c406847db813e 0x2b406547e185d2 0x1fa61d9817e8fcf 0x1a944d248138ac2)) (q (w 0x126624c8678902b 0x100a12ac07104a9 0x157c2c4481988ee 0x21261bb86c0903b) (w 0x171e2e3849f0841 0x14b406e800f07c9 0x17c27484ed0a72 0x23ae1ae829e9133))) (q (q (w 0x8d24b7ca331065 0x12e42c4423587ee 0xaec05d497f83c2 0x29205dc1bb0372) (w 0xa64019847d032e 0x1b5a019c0cd01a6 0x191436b41978dd6 0x11f641186828577)) (q (w 0x13ea4d4c05314f5 0xe0c5734a65825a 0x25bc2c44a678a4e 0x29ee05881b694df) (w 0x13f427d849d0841 0x2a4632f86e2950b 0x1b2211ac3f90469 0x8bc2dd4ab395be)))))) (q (q (q (q (q (w 0x17dc4964abf8c92 0x2be625480d295bf 0x2bee2e8802b0ba5 0x16e2583c59f0b75) (w 0x13c2589c6010b3e 0x93442b4235846a 0x18042cf8afa9633 0x2d8e2098434967f)) (q (w 0x1b225b3c3f709d1 0x148c31b8ae5140e 0xdec00183d48c6f 0x281e2cf869c8007) (w 0x13aa5b9c37712a1 0x51a5bcc4e90076 0x2e160eb8b7f81e6 0x2e3e08683f909e1))) (q (q (w 0x10aa5c8c40f0ba1 0x17f42154b938eda 0x8ca1f0c3df07c2 0xe7436f4b978542) (w 0x2e761ce86da9737 0x17f41f0876d0d59 0xfdc27643e180ea 0x2e8e209843a9743)) (q (w 0x2b4a5d2c5490db9 0x13242cd43df87be 0x2eb6390880a8b37 0x2ebe27d849d09f9) (w 0x1d5e18887570301 0x1ac25d8c54509d5 0x11d42764bb78c1a 0x1c2754bbf89d6)))) (q (q (q (w 0x29f61bb8a7c800f 0x13aa5e1c6010d61 0x17c27d4bc58a7a 0x106c27f4bc989f2) (w 0x17602e84fc8837 0x1ac25ebc1370a01 0x19142dd4bdd8de2 0x1914325840297bf)) (q (w 0x2fa6038814a97cf 0x294a5f5c3750621 0x73c2c24bed820a 0x2fc620b843a97df) (w 0xf42574cae90dbd 0xbd434a4bf3839a 0x2fe61fb84f097ef 0x16f2075c64501d5))) (q (q (w 0x2f241f24bfb8b3e 0x301623784e897fb 0x1962603c53d0b39 0x11c46024c098546) (w 0x303e55487aa981b 0x1b8a608c2d70d05 0x18743584a2b9456 0x13aa60ac6e51827)) (q (w 0xfdc21a4c17820a 0x306620684c30c2a 0x10f2311c2510c45 0x7741e84c1b881e) (w 0x1f424b8436983b 0x161260fc12b09fe 0x108427c4c218ab6 0x42608484ea9847))))) (q (q (q (q (w 0x30964c0869f1311 0x2e5e2de8b970b71 0x3092613c0fd1741 0x20ac3564c25867e) (w 0x30ae28685769853 0x15da616c53b09d1 0x1dac1204c2f88a6 0x5960b280e69863)) (q (w 0xf8661283e110f5 0x10da619c37707a1 0xadc33c4c35810a 0x30e601e8232986f) (w 0x16ec61dc5b9053a 0x191452586d70d2e 0x78c5464c3d8dca 0xe7437686de951b))) (q (q (w 0xa1c1c98350987f 0x31062fb86ac86a3 0x3c00a80191049 0x40c38a4c439116) (w 0x1c7606e871c988b 0x311e26084cd0029 0x1e364ef800f0f19 0x1b3a5bfc1c516fd)) (q (w 0x14e452146cf8706 0x2b361048acc9893 0x244a625caf5085d 0xdf45734c4d8d4e) (w 0x42c0a34c4f8a4e 0x10e625b84388217 0x18d45e58a010d7d 0x4b427e4a0191f2)))) (q (q (q (w 0x82410587389797 0xccc34f890a8417 0x1a7c48947399226 0x7241e8490b9216) (w 0x2a3e1258a8e98a3 0x81a629c06f0299 0x15cc00780150032 0x162a480c9010ae2)) (q (w 0x4542804c558972 0x174c24f841e98af 0x1ce456688de98b3 0x195a62eca5918b7) (w 0x1dca152c47f054a 0x125c2ce447f947a 0xd8e1828362947b 0x23b447e85eb0415))) (q (q (w 0x81c0da8259083a 0x2de4082810110e2 0x225c361851b09d6 0x1c843b98aa3108e) (w 0x23d41bb8acd18ba 0x82437286f1121e 0x1ce446f8c4d11e2 0x317619f8870840f)) (q (w 0x317e3c987050416 0xdd40748a53112d 0x2b341878313121e 0x176c30e88ed18be) (w 0x237c10482070d62 0xcf446d42078e72 0x1ac2103c207159b 0x81c47186f30c3e))))))) (q (q (q (q (q (w 0xc4c1f48a9698c3 0x23b403a8c5f0b4a 0x184c30e887111f2 0x236c35883490bb6) (w 0x81c47186f318c2 0x81e39c88df0412 0x12dc03a8c4b0415 0x23b430c8a008417)) (q (w 0x14f448788f50416 0x225c1f4851b0a92 0x3a407984ed09d6 0x81c483873911be) (w 0x82435883130bb6 0xf4a104c73911be 0x23d40f184b71702 0x81c48386e71226))) (q (q (w 0x4e448084fa8417 0x2ecc1e983b31172 0x244c47a88ed03c6 0x1eb410486e70416) (w 0x23c45c387050ef6 0x81c48382d7189a 0xce44718c5b121e 0x2d9c3698b128413)) (q (w 0x23e447688fd07ee 0x17bc2fd85e50d62 0x316c48782090bb6 0x81c483833911c6) (w 0xb5c19c88e28413 0x1c141038907170e 0x215a104c2090f26 0x23f451f84130652)))) (q (q (q (w 0x17ec2f288f911da 0x313447882090bde 0x81e5668207120e 0x8263828793061d) (w 0x81e485820718b9 0x296a105c53f15d1 0x309443d45a5873a 0x169637685a48e73)) (q (w 0x20e2438cbff0e71 0x17b425d48398a66 0x21ee37386b08977 0x204a321c6270c85) (w 0x184c61e481383a2 0x24bc03f8982912f 0x22e606e84fc80ff 0x21fa246c0190919))) (q (q (w 0x68a46dca55156e 0xc4a46fc6df054a 0x19c12e42218442 0x11dc36f423f847e) (w 0x44418d840311c7 0x2bfc476cc2d0a76 0x21e4000895711e3 0x1b9430986a9068a)) (q (w 0x246430e860712b6 0x23d637286b10c3e 0x16b247cc4db0b39 0x2aca47ec313175a) (w 0x275a480c4b70c6a 0xc02483c6a30d52 0x24dc3fc4301938e 0x2002485c63515ca))))) (q (q (q (q (w 0x13aa487c12b024a 0x1a7c4f549138eb2 0x156c4d849e393c6 0x156446c4a018ac2) (w 0x26b2500ca011192 0x236252ac9f50d4e 0x1a7c4e04a978d3e 0x2b3635189a0956f)) (q (w 0x2684574c6a71381 0x28f651e8598970f 0x2ffe028805509fd 0x15b4612c13109f5) (w 0x28462098a10987b 0xf3a61ac3f91869 0x1612625c8470f62 0x1ac2626c58908c2))) (q (q (w 0x81c0534c5b8dca 0x8f6103823c814f 0x1c1a381c2070e05 0x81c3894707840e) (w 0x1c2e103870a8e27 0x1e12387c2070e1d 0x81c3c34785840e 0x1e0610387808f0f)) (q (w 0x1c6a386c2070e19 0x81c13a471b840e 0x2e361038b8c84eb 0xdc23a2c2070e89) (w 0x81c5ec4371840e 0x3ee10380fa97b3 0x2fca103c4ab0e89 0x1e0c3f54bf38766)))) (q (q (q (w 0x6ac02481ac8f07 0x6ae38787848093 0x1612055c0ab0359 0x1ebc51987eb96a6) (w 0xecc0e880e907a2 0xecc0e88ae30ac2 0x317619485d696a7 0x248262fca3f0826)) (q (w 0x317a630c9a30436 0x12e44344c5f8c1a 0xa543474c63933a 0x12dc3414c658542) (w 0x3c00a882898cf 0x1132634c9b90032 0x4cc27d4c6b8e26 0x238e23a88e298db))) (q (q (w 0x2de40168471086d 0x1b5a637c3f3177e 0x1a844ed4c718d32 0x9fc1d34c738d3e) (w 0x10742ea4c7584ee 0x154458e4c77848e 0x86c1304c798aae 0x2f5e20e8bd698f7)) (q (w 0x31f631586310db1 0x308a63fc6a513d5 0x7fc2ce4c239792 0x82610482609903) (w 0x320e31586310dad 0x30e62dd8c390b71 0x3216317862b04f6 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,114859759342597481028755488),(3,1135030266030686356),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(20,128450877253388956818538501),(21,1121523314164293729),(25,66800826099900788803485832),(26,125357748551812),(36,86441664369572614550798343),(44,6494006103054195196039),(46,118210788909191),(63,74960817064825511073480744),(68,7416311777694326096017),(81,125357748822163),(83,389300641935207681905832873525591345864708),(84,1711436585461653564),(85,389327891109150983242244042177918917541894),(93,549707643026093256057979797638),(96,6567757048903082606739),(100,801728155383677075),(117,9445872508951535780027),(125,19949194611137382822494212),(127,9445872513900143411373),(132,14765432985),(133,19647332235236435579551764),(144,1117014767808053368),(162,10330856742414945779720),(170,3481957),(173,8892371093253319286929),(178,8080475631340185878675),(179,837758051981418645),(184,1445673074249859080),(190,1589840494832894014),(191,38387453479834795660148768),(193,579421832775745762476176982148),(196,16779067539),(200,2271899778577775274351287710793772),(203,9335178533710866424028),(204,9150584977888002375710),(213,262463237744553761983627837444),(215,3023177),(218,14430027911),(227,8781442908838572581009),(257,136354877923448),(259,17614238560735380151456110419145769004),(260,31434285157986374970015752),(261,9445872500153832145056),(272,1387164214124249093),(273,10773348923201055662084),(274,10773348927599370608644),(281,810742502202318980),(282,8117472710526579810452),(283,1026919682362613892),(284,1026919682631049348),(286,2150190453584585897409895756611588),(287,89464348038143194538647559),(288,1324114368627269638),(295,1035923583082487942),(297,1589788262325731336),(298,99135754568056224505602065),(299,12080308276),(300,14430052487),(301,15053047628335000698926),(305,16711360564),(306,66499000599473590939918484),(311,99135754491495030974652441),(312,9335169515514481582200),(313,126458199482454),(314,1806001728584532012),(320,138555311251631),(326,1711436584655921197),(329,14764515349),(335,138555311210682),(338,131957302001805),(340,4462387633651458326234293694832648),(349,9445872513900143747292),(367,29319919527889374464360456),(381,89464237222577360865640473),(384,1026940575633997924),(423,11806488233050628382752),(424,626468995135826796303411855517),(428,13422485576),(431,15168135323),(433,9224227824150619873437),(436,74961333834901890245099640),(440,14905446628855839596585),(450,1085495069049110703),(451,981902380337037398),(452,257520848090887012944982867976),(455,1603340298196131876),(456,9335106447525834768546),(457,9335106447525364908189),(458,12101951378659562012680),(459,119860593524862),(463,37782916774043986845630496),(464,117657945759768),(465,10367538587771379154952),(475,14757962747159198941214),(485,38388006895682649101434911),(494,14362288214),(495,13134550210372281212969),(496,66525352976425),(497,887298196832829572),(498,896305396087570564),(499,124804368744580),(503,11806479192865621934111),(504,1459221259950268420),(513,1026932878649892996),(517,12027736550504854511622),(525,999917328668999815),(527,963883583378350214),(528,1035941177416278150),(529,1035945575865442438),(540,279805884528888644087987830792),(545,257520848090832965900827885576),(546,8781690634858913194150),(547,9335169515515287289976),(549,77380144655278989489987729),(550,15053020595190753755202),(552,923326993851793540),(554,932334193106534532),(556,986377388634980484),(557,119860593524899),(562,5030552625516973389041000359534712),(574,15680241429891131244592),(575,163281033789460),(579,122060220784841),(580,108312969494662),(582,8634058124478226407589),(583,62870636594536924620898437),(584,70730573144651400432124101),(588,131957436063918),(605,111225787599526599590420497),(607,8634103167071704121492),(611,9445818456959444811983),(635,29319919505397767626555414),(644,4612172442925433061408),(645,122408425186410819356295234),(664,9445746396066401747101),(672,9445746390018416705693),(682,10330856764956007989273),(690,119688342092277903713206338),(698,14362771508),(704,72846340961476933524832328),(717,9445746397715132317841),(720,15436906723),(722,1139543210634780829),(730,77380587633865579531305157),(739,1076488417469587590),(740,1040435979474034838),(742,16912449623),(756,257511175503540295367743766536),(785,9150634525732254580777),(795,37783101264009320020279328),(796,14428987415),(799,13429734148748914294828),(800,140754200436967),(801,307042076661112988414421516332),(811,1080994217999302828),(812,1135039063399170220),(813,1135037413527748780),(820,1080989261941514281),(821,13503584176538181550126),(826,131957436235982),(827,131957436235950),(828,131957436039342),(829,131407076245678),(860,131957435981998),(870,1044961022799282309),(871,1711436584387518493),(897,1751936540138848260),(898,3481897),(899,1769950938648330244),(900,1589788262325714952),(901,1787965337157812228),(902,1751958533056086060),(903,1823994134176776196),(904,4464580457792821968916),(905,1842008532686258180),(906,815236205016940691),(907,37783101241484723941089312),(908,810701265616691252),(909,1769972931565568044),(910,8191075032088595030158),(911,3514653),(912,3547445),(913,1711436585461653596),(915,18858582120),(916,981897982156210240),(917,1337586683192983560),(918,487779811128841541318787465224),(919,3318031),(920,3481873),(921,3547409),(923,1459210814321369092),(924,548888),(925,8892384591956164354210),(926,3350805),(927,122060219670551),(928,1265564827913945120),(929,1135025313731870844),(930,262470492037476332793191841836),(933,235299515310100),(935,3514649),(936,3547417),(937,29319919473846178935898120),(938,3416349),(939,27807507699133690547486740),(940,896315842521899142),(941,3547421),(942,3383583),(943,3547423),(944,257506036793989633953746812936),(945,3252517),(946,3350821),(947,3186983),(949,3252519),(950,3088713),(952,127008022642823),(954,1711436585461260333),(955,65893578449967793822720146),(957,3547433),(958,127008022716551),(959,99515802632220),(960,1783483730447679532),(961,12876304794493026664514),(962,1819512527466643500),(963,1842030525603495980),(966,1080983771162443888),(967,11806208974137992675345),(968,7084252354570109820981),(971,238047824478228),(972,13614134027244725207072),(973,1715907196182986784),(974,118211393167519),(975,968378385436033183),(976,8560226109437932347527),(977,76472159068027398824968324),(978,80273342496875),(984,3547457),(985,8892375589155761168519),(987,1044949476249747589),(988,3252549),(989,3318085),(991,3318087),(994,13154820243),(995,3481929),(996,3514697),(998,14942340130748496445506),(999,3187055),(1000,1044961022799618212),(1001,138555311235258),(1002,126456723136576),(1003,120959433875613),(1004,15436333086),(1005,66498484090639526938181777),(1006,3318109),(1007,756685010740740136),(1008,72845455265533977341075596),(1009,14765162565),(1010,1026900988382969956),(1011,53198639737299335484866695),(1012,38387453479834794720493599),(1013,1585348439205199904),(1014,900800198816596040),(1016,864771401797632064),(1017,11806479192864883712025),(1018,1134987379439861884),(1023,209460522156052),(1024,80273342496894),(1026,3416421),(1027,3449189),(1028,1153060608667295932),(1031,1080944183911415920),(1033,4685968444011913281567),(1034,126458199531606),(1035,963850593599782998),(1036,1067478469435760772),(1037,1035908187637710950),(1038,12986944721041146249247),(1041,3481969),(1042,684627416702812184),(1044,1008886589873487968),(1046,9445872513900143747260),(1047,9445746393866908729503),(1051,810728206269186100),(1052,1153060609002791112),(1053,279796513545776008663348224020),(1054,89464347903039054343880729),(1055,89464679944432381115809817),(1060,1711436585125814325),(1061,1387164214124421140),(1066,105565935476894),(1067,1121523316177813670),(1074,1080943079768596521),(1080,1477236208014221353),(1085,139104932921569),(1086,107598382910851808959569961),(1099,76473745654667421699965096),(1100,70730462410139913818488983),(1105,1387164214594281513),(1116,118210788761747),(1122,711649014467035166),(1133,900803498021822473),(1135,5192923328738667914020240177209492),(1137,1153060606586691772),(1139,1134992872366907445),(1141,138555311210687),(1142,77380587534781987736166549),(1144,9445872501804441862325),(1146,9335174030108285902912),(1148,9445746396615218036881),(1150,3837377668280903565332),(1152,309519165702428384634585186336),(1154,1878056573977665577),(1155,16644882519),(1157,2535581006341135288118527773671456),(1159,968358042658701438),(1161,990901331576504454),(1166,1117012568181407864),(1179,1878060425221546020),(1192,4612194980714644938793),(1205,77380587633869427754893516),(1207,3088737),(1208,1697892797807820832),(1210,99135754568059523376398344),(1212,1026930674659958889),(1213,810733703222796349),(1215,12986944728737324933137),(1217,1116972980930379896),(1219,1878069771674361916),(1221,279807093712985176152765308945),(1236,1044962122310688903),(1265,2031851),(1276,626473226892776309469433274421),(1277,2892057),(1278,29319919527889374464344072),(1279,28412966809682178847457288),(1280,117658348167263),(1281,123709488226502),(1282,3416445),(1283,137454457495730),(1284,4612172460519766851616),(1285,1071984270166614182),(1286,2398346974700163596320),(1287,544759509646406076895413289100),(1288,1040455223679312073),(1289,3383679),(1290,689133764974657566),(1291,1013428127551529110),(1292,13490094213),(1293,13490364549),(1294,1387141674135953433),(1295,1157562001754161216),(1296,8633945526239057166495),(1297,3121473),(1298,1157562001888608320),(1299,14430027923),(1300,1117010915222388856),(1301,38387453493361538668937248),(1302,3121461),(1303,9335137996365948010692),(1304,1044962122311188649),(1305,3514721),(1306,1445708813008764960),(1307,2629941),(1308,15827743316089871400992),(1309,15348127970173423058976),(1310,1153045214430617760),(1311,127008023060630),(1312,123709487833238),(1313,14765629641),(1314,999917328266420359),(1315,106389641527147772022104089),(1316,112713432014996),(1317,9445872508951536042172),(1318,7933005284632488460420),(1319,16643981399),(1320,633901773306272447823716139170),(1321,16979828884),(1322,16644751480),(1323,1044947826982305928),(1324,3416373),(1325,9445872508949925167261),(1326,154485410668564),(1327,118210990170247),(1328,120959433678995),(1329,112713432014995),(1330,14899929241),(1331,4612122919271846379549),(1332,9445872500154973159629),(1333,8633945525139679756445),(1334,77379886544987041975279776),(1335,1697910392141512736),(1336,13134550210374026240068),(1337,209460992057364),(1338,563000534983155732),(1339,563000534513197076),(1340,563003283292266521),(1341,57430433512784046031290513),(1342,563000535318700068),(1343,4612100382582011887636),(1344,124259646791858),(1345,279804976653788186213557207060),(1346,1035946125218201734),(1347,13154689157),(1348,176475643224084),(1349,16710533144),(1350,711652310518341665),(1351,1071984270167023791),(1352,14093884491596093440062),(1353,4612100385331395133472),(1354,2531625),(1355,10604191774),(1356,2629929),(1357,554661822473859659052858130574),(1358,1481701871268839432),(1359,1044961022799585444),(1360,124259512311986),(1361,563003283292323869),(1362,10201260056),(1363,11806488217657465503775),(1364,3449161),(1365,13154820249),(1366,671105070129446965),(1367,9445818456958974943392),(1368,2892105),(1369,37782916796576829731733536),(1370,257520848090832965900962103304),(1371,15033376864),(1372,8633945523490613641361),(1373,623994323983129723818510745796),(1374,3449129),(1375,8892375604550803300525),(1376,14430027935),(1377,12101951378660031799304),(1378,229256563753020),(1379,194072191664188),(1380,4612122918174146920480),(1381,623994323983129723818510745733),(1382,123159664599136),(1383,1139531116677685405),(1384,9335097462319832735940),(1385,13134550210372348321833),(1386,1121465031054565400),(1387,15168397499),(1388,89464348029142593159110694),(1389,89464680070535919931039782),(1390,139103389311154),(1391,8855193826645483528232),(1392,13134536684180303421481),(1393,2398355985748044546068),(1394,12987016787981905764384),(1395,4612122919274463854624),(1396,15033172055),(1397,72845455256526777146785932),(1398,1085494519158849702),(1399,176480005750844),(1400,16107044951),(1401,1080989263015518249),(1402,2695465),(1403,67102393539577835217404049),(1404,6493974569610265034833),(1405,9187550532977523703905),(1406,12987016787982039646225),(1407,16980385940),(1408,16912449657),(1409,67102393593621030745907350),(1410,10330361346455935041553),(1411,1062977070912282788),(1412,1711436584052170821),(1413,8892375604550803497161),(1414,279803768797938284000541147144),(1415,99136086609449551411879961),(1416,66497856896837421320347788),(1417,1121526065091354820),(1418,257520848017045989605989679112),(1419,99136086640987943144570948),(1420,1121523316177813639),(1421,1153045214430232671),(1422,14610298737421724516418),(1423,9335106449725394895010),(1424,3023201),(1425,4464580457792821968904),(1426,117660630114368),(1427,1157562001888608368),(1428,9224371956933029257373),(1429,2531609),(1430,89464680070542517336350758),(1431,1071984270167023814),(1432,12885614656),(1433,229252201357332),(1434,11275001896),(1435,279803768023161506162335227924),(1436,29319845686869884097691656),(1437,9335097462319832473764),(1438,864776896871931929),(1439,1121527164602982497),(1440,2031703),(1441,1080973869852729385),(1442,1585389670891225120),(1443,3449113),(1444,2629913),(1445,1126004373065261210),(1446,136903559659584),(1447,8744621485983115149468),(1448,154484940767252),(1449,4685909879624235917343),(1450,761877),(1451,194067829268500),(1452,77380587570812985120686244),(1453,1445673074249875464),(1454,10330505466592283009046),(1455,10330415389651463372805),(1456,89464237222577360865640456),(1457,8560329699926614810820),(1458,1030050745425346264196945485844),(1459,15369732297),(1460,66497856775239681491239059),(1461,7046949003121733664788),(1462,138555176222784),(1463,125908846542981),(1464,99136086640987943144554504),(1465,4612194980714980483113),(1466,123314603042287727034376258),(1467,1139540462862303411),(1468,1802373),(1469,10330320812410021150725),(1470,12986944727639021322271),(1471,10330415389101976133654),(1472,8762315419703491873508791253598240),(1473,11806425149670160670752),(1474,10330613559580208341014),(1475,15034138720),(1476,3023129),(1477,9150454357554480742416),(1478,25994340227052891329839108),(1479,120959769223301),(1480,8781695141208057831625),(1481,13909313446075121041416),(1482,1117018059497611305),(1483,70126147164355531113824388),(1484,106115690905630),(1485,9445872506202152771741),(1486,9445872513898734166173),(1487,62871780364728738858016908),(1488,15369576596),(1489,8560329699926145007752),(1490,1139548160517439645),(1491,7674777890300112208007),(1492,14765432989),(1493,9150580475938179620984),(1494,2924853),(1495,14430101654),(1496,16980222100),(1497,16980222153),(1498,9150589481488032718968),(1499,140754200355017),(1500,9335169512215611170936),(1501,12885893184),(1502,62871559003799854209179781),(1503,1679508),(1504,53199119357155448965939336),(1505,140754200355045),(1506,15100780692),(1507,12987016787981905797152),(1508,14899929223),(1509,14430027929),(1510,111225344855152483168288847),(1511,5679758047641222033877368202919940),(1512,968379483134885918),(1513,9150553421901131186296),(1514,968356942811529342),(1515,1040453574142976135),(1516,277330607695589446404865884176),(1517,2271892346101135253292025345753104),(1518,136905372795105),(1519,9335137996365948010660),(1520,138553901154425),(1521,127008492937417),(1522,1802261),(1523,9335137999112780685444),(1524,10330505461644010897425),(1525,1387144422915022868),(1526,16979828889),(1527,12986944728738600050713),(1528,8560329692229227577479),(1529,11806488200064943775769),(1530,14899929247),(1531,77380144848956864553558185),(1532,125908846977172),(1533,1044962122512498852),(1534,8191322752059205369988),(1535,122060220211335),(1536,122060220711071),(1537,208915598762076),(1538,14765662413),(1539,1153045213624926365),(1540,1135039063399170237),(1541,1711436584052072507),(1542,1712333),(1543,2695489),(1544,111225344864159681416273961),(1545,140754200436937),(1546,139104932995273),(1547,14765236377),(1548,1085493418707771593),(1549,8560329696078257004680),(1550,11806353092076257116189),(1551,64987400661665223802036359),(1552,12986944727638752886815),(1553,1035949974515990728),(1554,122060220391571),(1555,125907571515539),(1556,27918278760),(1557,1008928926910234782),(1558,16980385988),(1559,1008928925903593630),(1560,1787985130246430726),(1561,11806479192865823432736),(1562,936859236700397701),(1563,131957436039345),(1564,71335183677961894102401192),(1565,584377824689863841435209760933),(1566,123709487833235),(1567,9335137998564367016093),(1568,206716307120201),(1569,981897982155882520),(1570,99516138307731),(1571,8634089656273023344775),(1572,15101173961),(1573,1715907196317302832),(1574,1585320401457225760),(1575,4612122919272651685917),(1576,11806208975238779363357),(1577,10330361346455935025169),(1578,12986944727637813362705),(1579,122060220710935),(1580,574474002033391393989526339718),(1581,139104932995304),(1582,1071984270166769815),(1583,1121527164602867913),(1584,8412679160296561352741),(1585,9298059812248247607377),(1586,8892402627796626940069),(1587,111225344864159682557190192),(1588,1008926177124515936),(1589,262470492037476332790507159556),(1590,14899929235),(1591,112713432350853),(1592,1153060608667254963),(1593,1884281),(1594,864795044384989340),(1595,8560329705974398263431),(1596,119687567288493311217205314),(1597,89464348029142593159110664),(1598,140754468823228),(1599,1925223),(1600,9445746396615688069265),(1601,140754468823260),(1602,1058473471150293160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733395,get4 s2733395 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733395 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf92643c4010b7d 0x2de201dc03b01be 0x7341e94c898a76 0x15241d34c8b8766) (w 0xd9c1b98786991b 0x28de51b83ce991f 0x2832648c6a513a5 0x1d42f44a0d8436)) (q (w 0x78c1e945e983c6 0x274e63f89d29927 0x31fe373853b1905 0x982641c12909fd) (w 0x18402e4c9580ea 0x325e18683d480bb 0x1b9c4dc8afb13a5 0x3266317862d0d62))) (q (q (w 0x1dba64dcafb1921 0x18bc64d476f8e1e 0x24aa316c62d13d6 0x25141bb8951067a) (w 0x279c19c895f0666 0x26e437889df1932 0x3212316c6b10c5a 0x18b44e38333067a)) (q (w 0x18be10a83148c5b 0x274a642c60f13a5 0x274e31689df0c0e 0x32420b8c17107a9) (w 0x18d449b49df8c1a 0x32143164c998436 0xf5454c8260990b 0x1c263848ae49533)))) (q (q (q (w 0xa1413d83431919 0x18c431586d70672 0x9ee31686af18fa 0x28cc57289df132d) (w 0x27ac0f183d50f5e 0x146c63e83651116 0x1abc318862b0dae 0x9ec49582d70c5a)) (q (w 0x9ee4e9833912be 0x9ee13d8c7f1371 0x2512142cc4b0151 0x18044e38b730666) (w 0x24ac13d89e70c5a 0x274c19c895f190a 0x108213dc9eb1922 0xcfc13d434380b6))) (q (q (w 0xa340d5427b93c6 0x18ae386880c8357 0x982316c70f06e1 0x32210cc219059a) (w 0x162a064c307025e 0x18c6258842f08ce 0x12c41f58a710b15 0x1a4383878a901b)) (q (w 0x10ba3c5c2dd00da 0x14745ba488b80ea 0x1c4a495c5850b12 0x1b024a2c119023e) (w 0x265e3a2895f86de 0x30ca4dcc1391481 0x102438549c783c6 0x277e38d876893a7))))) (q (q (q (q (w 0x278e1d883ad0f09 0x3e24f3c10d16dd 0x1ab207cc7030e6a 0x12dc2c1470392e2) (w 0x30618380c08e6b 0x25c6033811f0291 0x9024f5c63d0d81 0x290612e82610556)) (q (w 0x2772538c06f04c1 0x57c0db4c338cfe 0xdcc10f83149897 0x27ae1bd89ea843f) (w 0x31f630484d90869 0x1e0263fc6090869 0x9342ea4c319862 0x7c0118260990b))) (q (q (w 0x32463b48a40991b 0x18a163c2c70f01 0xb243c04c9b815a 0xb3c16342d185a2) (w 0x263c2a188a4858f 0x32761b7830e859f 0x327e1d583af0f01 0x292c1b2862f16b1)) (q (w 0xdfc18a462f8c8a 0x17fc2dc4b59842e 0x328e32982329943 0xa1a650c59f1941) (w 0x9ec536428784f6 0x288613d8a2094db 0xe4a565c27b1595 0x9ec55d439384f6)))) (q (q (q (w 0x29ae13d8a6a9577 0xe4258fc27b163d 0x9ec007439184f6 0x294613d8a50801f) (w 0x5255cc27b1571 0x9ec00c401584f6 0x12fe13d84be8033 0x1cea248c27b0921)) (q (w 0x9ec44c473b84f6 0x60e13d81829133 0xd42623c27b188d 0x9ec246435184f6) (w 0x1236007883684f7 0x30c2652c2d70d09 0x19bc0e34c318562 0x1fd20e3c24b05d2))) (q (q (w 0x311c0078ca78032 0xe5a654c4cd0982 0x206a655c4cd0982 0x32b60078019002a) (w 0x123600c80150919 0x32be00780190fbd 0x2fea658c3770d91 0x546534bfb8c0a)) (q (w 0xdcc3c24ca7801e 0xdac3814cb386ce 0x16be31a85ae996b 0x67404e815f050d) (w 0xa1a0cec3930346 0x6a1e1c3c50786 0x6e0078019002a 0x32ba65bc29d0dbd)))))) (q (q (q (q (q (w 0xee41434caf802a 0x32ee06e88369973 0x123265cc3bd1971 0xa1a65ec5690ade) (w 0x109a581c3c31606 0x1cec1ed446188c2 0x316662c85d4997f 0x1ae42e94cc18c1e)) (q (w 0x48c09389829987 0x49e33785d28247 0x331626484d51239 0x247262ac1e518a9) (w 0x19c43484cc78ade 0x191430b85ba9993 0x332e32982868c2f 0x209a666c70b18f1))) (q (q (w 0x52a413c3d30f62 0xfd42e043a38746 0x12542114ccf8c8e 0x1702668c43b087e) (w 0x334e30d822d07f6 0x51a635c40918d5 0x4d43fa4cd59656 0x18ac31f4cd7825e)) (q (w 0x78425e858a8c57 0x336e3858c9e99b3 0x77c03882db02e1 0x337e1e2832a99bb) (w 0x1a52670c4d30b39 0x7340a34ce3899e 0x339e0b0819a99cb 0x33a6297853f1239)))) (q (q (q (w 0x1a6c1828127050d 0x3392675c3c30656 0x2c842c44ce5823a 0x2a6c42b4ced8cfe) (w 0xae442b4cef857e 0x319a678c679083e 0x7845824cf39046 0x33d60f08c52960b)) (q (w 0x2bf60f08afd13f6 0x33de202823b10ad 0x2904130876b05a1 0x33e639083108ed7) (w 0x175a67dc6190d61 0x128c5814cfd8cda 0x33be1258cee99ff 0xf0c6778cff0cf1))) (q (q (w 0x23d647a893499df 0x2a6a67fc66d0d25 0x328c2de4a9b857e 0x17b44f64ca38b72) (w 0x8c42de4d019396 0x130c34a4d0387f6 0x1acc39d83f504f6 0x247a682c5bb0b72)) (q (w 0x1a5c6824d079686 0x20b6322882d01d6 0x332682ccc30ba9 0x2a6c2ea4d098166) (w 0xc141908a0b050e 0x20b630a882c9537 0x1fb2685ca21197d 0x343600c800f002a))))) (q (q (q (q (w 0x1cea595cb2b0629 0x103c67e40eb81d6 0x2b461fa8ad099fb 0x1b6a67fc4c319fd) (w 0x19b41cb4d0f8a6e 0x344e32682869a23 0xa1a5c8c66d1721 0x17842d5436386c6)) (q (w 0x22a268ac1550b57 0xa542dd4d1783aa 0x14dc36e42959872 0xe1414345378d66) (w 0x6fa68cc6970d6a 0x17fc5834d1b8786 0x17261e185c8960f 0x32c0b080b3072d))) (q (q (w 0x195c04e829b033e 0xad417e465783ce 0x27c32a80d5019a 0xad60f3865709a2) (w 0xa1c33c809d1a11 0xe5a17ec1e70932 0xadc33980d309a2 0x1ad457d82fd057e)) (q (w 0xad429b86dd0d2e 0xad6306891503ce 0xade1e1869b1535 0xafe03781df0ec1) (w 0xd8a17ec6b51995 0xd8e36e86530786 0x52a29bc7cd13c5 0x1d43a9465580ce)))) (q (q (q (w 0x78c59b465783c6 0x2cde239896a9537 0xe4c36d82fd0dbd 0xd561aa83a685fb) (w 0x33c259bcb370dad 0x2a3c1958673026a 0xf16300824b078a 0x5c603a81d502e1)) (q (w 0x174c2e8824d083d 0x32dc59d4ccb8cf2 0xb2c6594b3b8ca6 0x2bd657a8b70996f) (w 0x120200fc01f191a 0xfd42a584d1013e 0x28d41ea44d18ca2 0x1722646c1e50a97))) (q (q (w 0x167c59d82fd056e 0x17260ea8a82856f 0xf3a59dc51502d9 0x18546674d099512) (w 0x33f63048cfc999f 0x2e42569c5e115a5 0x17b44854b918c12 0xd8e1c983629217)) (q (w 0x275268ec6e7176d 0x344a68fc5fb0bd6 0x344e36d86df0d6a 0x8ac30b4d218726) (w 0x77c038814c8c2f 0x345668a87929a47 0x34964cf8619139d 0x331a693c6990655))))))) (q (q (q (q (q (q (w 0x18545174cc78ad2 0xf0c57b8b02945f 0x2c0e0ea814695ef 0x21b2694c21b08fd) (w 0x982695c1dd03c6 0x19940bf4af595ea 0x34be37286409a5b 0x341a698c2cb0f0d)) (q (w 0xe5a56fcb4315be 0x16625a1c6b31722 0x2c1a683c52f0ad2 0x200261dc59f1876) (w 0x3c1f34d33826a 0x1b6a69ac0150032 0x2c9c3584d378d2e 0x1aec30486a713ea))) (q (q (w 0x29644254d398cfa 0x53469dc7491097 0x253469fc0751a7b 0x78c4cf8933139e) (w 0x245c2fa893e9a83 0x35063538d409a87 0x27044fa86eb0d61 0x351e358899a9a8b)) (q (w 0x34826a2c6a71a89 0x35120e3c549038e 0x181c1a64d419a82 0x2a9469c83c91a82) (w 0x23645a88ce49a73 0x21ac45b8549056a 0xafc1b2837500ca 0xb5c541821b0ec2)))) (q (q (q (w 0xf244f889cf0bde 0x335418942b583c6 0x34b43c24b518232 0xd9c1b98cd593c6) (w 0xad635382b49a5b 0x2cd2696ccb71a59 0xac456d42b5856a 0x212c3d4877307a6)) (q (w 0x19c035870f1966 0x2a0c56dcb510ec2 0x27b410d8b9505ae 0x27844c0892f1396) (w 0x34e412b81e3056a 0x1d410d8760856b 0x267c4e785ef05ae 0x35163538d4193e2))) (q (q (w 0x11f26a4cb3503c6 0x8ec2eb874d0cba 0x12dc41d8405029a 0x350c16b8a9b00ea) (w 0x35244a389171272 0xad669c81e3056a 0x2ba223ec84b0f51 0x26ea527ca4f1a3a)) (q (w 0x351a6a1c9ed10f6 0x9826a3c98f0dce 0x86c6a3807508fe 0x11fe5a082d70bde) (w 0x351e4e5887b1365 0x351c6a18a4f08fd 0x24bc43d892288ff 0x252443d893c949f))))) (q (q (q (q (w 0x34e415a8a4f08fe 0x78c3068d44856b 0x86c16b8ada88ff 0x26044e589ed1506) (w 0x78c2ed847f13c2 0x1c6432b447f966a 0x245c3068939096e 0x11fe23f8949128e)) (q (w 0x167451e8c0d0f19 0x53446981c31a0e 0x14ec425874919ca 0x26644dd80750dce) (w 0x2c6c69647199392 0x265438781f70dce 0x22941678969131e 0x1d4033806b11b6))) (q (q (w 0x2d443b08d4106ea 0x86c38c82d71506 0x1acc03a8d0c859f 0x30343b9896b04c2) (w 0x14ec2ce8a3d1096 0xb3c0e18ae90dce 0xb3e10d871905ae 0x341c51e820b0601)) (q (w 0xdd446688ab03d6 0xf4c1ea83b306ca 0x82e0a6874f0f5e 0x23346068d070601) (w 0x70c0e6859d147a 0x82c6a04a4f8a76 0x1b9c29d8075149e 0xb5c16789b31322)))) (q (q (q (w 0xd342ed860d0e32 0x82e59a847f0792 0x2de409a812f106d 0xd9445f86db1a4e) (w 0xf4c1ea83a90766 0x53411d874f0f5e 0xb3e03a82d71076 0x166445f8c0d1979)) (q (w 0x14ec0e181cd0b3a 0x1c64167894c8e33 0x1834373853b1272 0x25244a38917127a) (w 0x34e415a847f0416 0xad602282408417 0xdcc158871b0ed2 0x1acc4b542b186ce))) (q (q (w 0x82e1058aa4859f 0xa8436980390469 0x2a7c35885b91946 0x18042cf823587ee) (w 0x14de255853688ff 0x78c54d8cf71075 0x34bc578835905ae 0x10141ca435988fe)) (q (w 0xadc19183c4872b 0x2ba215bc60105fa 0x82c300835910f6 0xc8e26485968417) (w 0x32ba105c20b1681 0x2cd21acc5330a8a 0x2892105caa50416 0x183435886bb0d4e)))))) (q (q (q (q (q (w 0x11fe0808a52878b 0x105c09a807b1935 0x82c1e244c9849a 0x254c69f8958878b) (w 0x1b940e345978672 0x239459e88c110b2 0xce40f081cf12c2 0x146c57241c78b2e)) (q (w 0x4641f6876e8b2f 0x25c40a48b711482 0x1d43a487730f86 0x2564334821b1096) (w 0x19f42e1894f12a6 0x24d20e3c1c70672 0xf140e387198672 0x287c35841c78416))) (q (q (w 0xfb444543c58d76 0x1da42ce87070952 0x52452081c30232 0x1dcc3e18971029a) (w 0x1d410d884b0e92 0x255c4a989590a76 0xce435d8a1f129e 0x2edc1e285db0e32)) (q (w 0x170c35d81c7143e 0x27ec0a341c78416 0x156c08e85890e33 0x253e19c89188edf) (w 0x25ae3a9855912cd 0x2cf44608549056d 0x13cc4b581c3039e 0x254c25b88e510f6)))) (q (q (q (w 0xade30083c512c2 0x332c24c8295173d 0x167c13b8653013a 0xd8c3398cf0852b) (w 0x30e467786cb026a 0x2cf44608549052a 0x1d4c42c81c3039e 0xadc512855915fa)) (q (w 0x25844728075096e 0x253c35d84f312a6 0x2cfc2cf823510f6 0x34bc19c8601078a) (w 0x71e105894f038e 0x21e214ac5491735 0x82c0e382b78672 0x1d425b8752838f))) (q (q (w 0x71e0e38b408417 0x1b341b1c03909e1 0x1c9c0a643c58802 0x230603a85fd0e4f) (w 0xf6a4b5c0b1163d 0x25c61ce8d2105ce 0x287e1e88cb707a5 0x4340d14a2593c6)) (q (w 0x2cc0df4a4f812e 0x167c3018a9e95b7 0x2bc624b80d295d3 0xeda0e3c6a3038d) (w 0xcf45a0427584ea 0x14cc22341c7838e 0x111e30786b0876f 0x2b8a57ec75116bd))))) (q (q (q (q (w 0x151400d4b1b8766 0x278a00dc5490a66 0xf945184b3585a6 0x2cd41ea4a3187ce) (w 0xdfc3c24b3587a2 0x11bc201436d86da 0x2cd41368cb286ff 0x40441b426d944a)) (q (w 0x28960808b688f0b 0xf525b4c1011305 0xa2e1b983150516 0x9825cdc6730bb1) (w 0x641f14b9f85aa 0x10041fe845b002a 0x32de24884ee995f 0x32f6107824b1a41))) (q (q (w 0x31aa665c1e30e05 0xfae217842d07d6 0x1026034840913fd 0x200a383c7071921) (w 0x20f2399c0c50e66 0x12dc537483d8476 0x47c32a49ff9882 0x102608f84088cab)) (q (w 0x1ebc537cc9704c1 0x52c3a6874f0e0a 0x17bc4c84c6b85ae 0x2fa2334c6691332) (w 0xeb41b84c9183be 0x31aa64bc3d507a2 0x29ba635c0750bf6 0x1622537c7b10ef6)))) (q (q (q (w 0x1f2c4018b0f09ea 0x78c16b8c6b14de 0x31ae2fd8075096e 0x22da672c33912cd) (w 0x71c07480f314a6 0x1d040a541c78d4e 0x31044b78a468e83 0x1a9c0e3894c99df)) (q (w 0x3e639c80f899e3 0x2a920cec1e70339 0x9400f4aa599e2 0xb5c2a5401f8bf6) (w 0xc145a74025896e 0x349c19586db0dae 0x2d3e05680cc8a97 0x342a12dc78704b5))) (q (q (w 0x1b6c36f86b50c9a 0x33de2018c2c99e3 0x53c300859d181a 0x14ec3738d1d020e) (w 0xc52683caff10f6 0x342e1308a95952a 0x228a69cc3070655 0xd944514a37946e)) (q (w 0x350e29984e89a83 0x351603a8a5d0299 0x30ee32285ff1875 0x33c62a481e919e1) (w 0x351e43380711335 0x20626a4c6a91035 0xaac5ec4d4b8016 0x353630986b097b3)))))))) (q (q (q (q (q (q (q (w 0x3cc595cb2b0299 0x2e726a8c3751a9f 0x2a742164b9d8a92 0x2eb65d68314953b) (w 0xe3458f873b1991 0x8741f685ac871b 0x2c7c689421d8bea 0x14ec5bc8cf68b5b)) (q (w 0x33de06e81129993 0x35423bbc7770341 0x22a2689c1d50436 0xf5c2ce4d538a92) (w 0x33242748c0d11c6 0x206461643d78a76 0x1ea41e64d559012 0x355e33d8690879b))) (q (q (w 0x219643288db04c1 0x350a46dcc0d1991 0x30b22dac6b30b6a 0x17944c94d59995e) (w 0x6fa68fcd1f1332 0xe746784d5b80b6 0x16142588c7899e3 0x357e292858a9abb)) (q (w 0xb141e94d618962 0x1ce0398b9e9ac7 0x33fa5cfc1d11841 0xec46b14c218c12) (w 0x358e35289b499ff 0x357a6b2c4110875 0x1e0c2954d5f896a 0x359e03589448f07)))) (q (q (q (w 0x2d7a5bdc06b16f5 0xb341ea406b80d6 0x1a7c4cf437986f2 0x161428f8b749ad3) (w 0x1bb45fb4d6b8b12 0x189c3148c3297ef 0x109c01083f09867 0x25bc3564021885a)) (q (w 0x306e2628c1a92df 0x35b633f846b0f05 0x35be07a80ed0e25 0x20cc5198d6d0b15) (w 0x221a6b6c8311046 0x186c54f4d718d4a 0x34ce0978d329ae7 0x276a6bac5f7133d))) (q (q (w 0x35d44f84d778d4e 0x2fae0798bea9aeb 0x179e4ed85e7133d 0x35e610682131ae5) (w 0x35ee21f80550869 0x31426bec1350655 0x1a944494c5186ea 0x130c267800e9aff)) (q (w 0x360e07a870e9b03 0x29c26c2c269087d 0xee45a54a7185b2 0x35f61268d7c9697) (w 0x258a643c231190d 0x24ca6c3c6e50dda 0x1a944b34d898d4a 0x36366358a9a9b17))))) (q (q (q (q (w 0x27026c7c6a91aed 0x364e4da8d918d4a 0x267a6cac6a513e9 0xdcc4ef4d978d4a) (w 0x2b641ea83ad056a 0x1dec10d83d304c2 0x2d0215ac7b119fe 0x9824efcd8f1a5e)) (q (w 0xb5c5b88ca50b4e 0x208c3e38705096e 0x2d041998aa48b4f 0xdd45064ca59b1e) (w 0x2fb445b4d9983ba 0x24cc4f882d71b32 0xd144e0894d139e 0x1a9c4ef8b41194a))) (q (q (w 0x277e3538800868b 0xd1455283411661 0x2d0419f8d8f1682 0x23b46838aa4868b) (w 0xd146c786e715fe 0x28fa476cb41068b 0x12dc6194ca5825a 0x210c4244c3393ba)) (q (w 0x189c10d838f02aa 0x3c00c87a4871f 0x29bc0a64d07802a 0x1a944e84d9b8ea2) (w 0x367e34f89e09b3b 0x294c4574da1867e 0x112a6d1c0e901e6 0x25ae1df81bf12d6)))) (q (q (q (w 0x13e2597c66d165d 0x27a435289d10832 0x14b42484da5934e 0x2de41fc83ff0802) (w 0x13e45e488990f4a 0x269c636890309f6 0x14fc68344919b4a 0x225c4e24da58a5e)) (q (w 0xb5c42689dd1096 0xecc0bf8da30dc6 0x25744948943039a 0x18a419c833d0666) (w 0x21366d2869f13c2 0x24a44ae838f1389 0xce465785db1286 0x13a43588333067a))) (q (q (w 0x24a21c7c84d13ca 0xecc0bf82d7067a 0x1bd44ee895d039a 0xe3a426c6290de2) (w 0x2224683884d0a72 0x15ac2b388d11b3e 0x3684248854f0ada 0x1e921c7c9a713d2)) (q (w 0x367a248c1330276 0x1a7c4f4484d8666 0x146c0e782de9a0f 0x4e42a78b7911a2) (w 0x13f427c87a5022a 0x24a403a8a27036a 0x234216fc9e1067a 0x1e962a7856117ea)))))) (q (q (q (q (q (w 0x225c03a8b0d13b9 0x34bc4ee48d19252 0x1fec4e88aa9161e 0x234428d85850d4a) (w 0x2346202833d1252 0x4041f1841d1b39 0x22bc2758b7909d2 0x22be50485270a36)) (q (w 0x240c31388d113ca 0x240c31388ae91a3 0x16245908c32915f 0x34bc4ee84b70bda) (w 0x22bc4f286a513a2 0x26543d288d1138a 0x78c19c895c8f4b 0x27844ca82df0f4a))) (q (q (w 0x128c6158b7885bf 0x28fc62f81390922 0xb7c35289d117c6 0x26dc4268d0713c2) (w 0x27a46d08889071e 0x18342e8438f934e 0x116463684228923 0x15401684570a1a)) (q (w 0x13a421a843f0a9a 0x1704109868b1742 0xfdc5748a9f199e 0x133c33d8c648f4b) (w 0x2ea426c277089e 0x19ec63284dd040a 0x21342a684570a1a 0x2c4c127832b10aa)))) (q (q (q (w 0x37c27482770c92 0x8cc008830701ba 0xfdc3d280390226 0x281c21140bb9742) (w 0x115c286850f09f6 0x37407084e90a9a 0x10fc043805507ca 0xfdc3458647086a)) (q (w 0x8166bc86f11742 0x64211850d09f5 0x10ec21f8495099e 0x44c134801101ba) (w 0x1704115834b09d2 0xfdc1028cd31626 0xcfc05d42059742 0xfdc37985c1063a))) (q (q (w 0x2ee10286f11742 0x1c2c58e852101f1 0x1bc44f742058e72 0x15bc1914521937e) (w 0x1ce62fd8c668647 0x2523d2c2d71b31 0x4b4195409588da 0x11a6234863e88db)) (q (w 0x13ec27e85730841 0x22be29389009113 0x234631a85ef0d01 0x114c22b883909c5) (w 0x13645b38b3689c7 0x165429786b309c6 0x138e297859903e2 0x59a2cac6a312a9))))) (q (q (q (q (w 0x1acc57f851906ae 0x166435986db0a5e 0x10b20b3c4e30a5e 0x1d443e4814b0e7e) (w 0x1c4a1abc8351066 0x10b622681170236 0x1a72271c1150291 0x1b7a297c2110426)) (q (w 0x59a1cdc64d0736 0x1b6e37781678ace 0x23ca39fca5d0285 0x26b24dbc90d0d46) (w 0x1b6c4d883390d3e 0x27466ca89d68db7 0x1b6e36d83391681 0x27961968aa51b1d))) (q (q (w 0x2976644811315fd 0x7e44718a3d08b5 0x30b452e853b073a 0xf8a586c6ef002e) (w 0x2ecc12c8183144e 0x1bbc6168c8907ae 0xf744d64b218db6 0x2c8619c8b21166f)) (q (w 0x1d45b082ab04c1 0x2c3459042ab8436 0x2c8636d89e5065a 0x3224090856b1ab1) (w 0x31b45fe4bf5935a 0x32246ac856b09f2 0xce41ee8bf497fb 0x2c3459086db17fa)))) (q (q (q (w 0x1b6e4f286db065a 0x5b24f2c49f0d21 0x121a06fc19f01be 0x60c63e416d8ad6) (w 0x3c3c68cad07c6 0x1b6a243c0150032 0x15ac2cd46db866e 0x2c3603a82528b37)) (q (w 0x2c861fb861b0b81 0x2fd609d813307c5 0x2a6250ec3831439 0x2a660f182cd06f6) (w 0x2ff62cf86010ba1 0x32bc632c53909d1 0x341e0ed8a6699a7 0x3566183813301cd))) (q (q (w 0x2d4a6bcc3e509f1 0xdd45414d9d86ea 0x368630085bc9b3f 0x2ad26d1c37716a5) (w 0x77c3c74da58972 0x36a61bb83109b4f 0x36ae10782130ba9 0x19026d6c8f30826)) (q (w 0x184c5cb4daf8de2 0x2c8e03a8b22972f 0x17626d8c65f1035 0x24326d9c213041e) (w 0xddc1e74db5867e 0x36de16b87de879f 0x215a6dcc60d1a09 0x21ca661c6011986))))))) (q (q (q (q (q (q (w 0x19145834dbb9b6a 0x36fe34f89149b7b 0x31626e0c69f1001 0x3166109820f0026) (w 0x36ea230c46708c1 0x12c43a24dbb9b7e 0x83430a8a9e9b87 0x28b43674dc58426)) (q (w 0x160c2a784f88d9f 0x12542104a2d880a 0x115c2898c229b8f 0x1a9448a4dc9853e) (w 0x209e4138c669b97 0xb5c5878c0f07a5 0x1b8448a4c0f83c6 0x373628589e28dc3))) (q (q (w 0x11ac48a890311d2 0x1b84633867f05a6 0x33bc0f189ff096e 0x36ec35688311046) (w 0x5c00689830bee 0x2f343a2446b8026 0x23a465a85230d7a 0x14140f187031206)) (q (w 0xb2c16988311046 0x1ab441a87b11926 0xcbc47042d39b76 0x240c47487cd1966) (w 0x1f362ae89148dc3 0x19746d98db11229 0x14942308d6d080a 0x237416987cd0dc2)))) (q (q (q (w 0x1f2464982d70596 0x20d441985050f62 0x1c0c35689ff19de 0x4c00680170bee) (w 0x78c25b890311d2 0x10643d142cb9b76 0x4c00680170bb2 0x209a169c213041e)) (q (w 0x178c19e84619b6e 0x78c009800d002e 0x206c48a865f1b76 0x5c00682cb121a) (w 0x303c3ef46e18026 0x174c2ec860f080a 0x83c009800d002e 0x11823d1cdbb0426))) (q (q (w 0x3400b85db0c1e 0x11866dd81e30026 0x11843e6c6b91b55 0x19f437087a30cba) (w 0xb2e165890d04fa 0x9f410987cd15f5 0x245415a8b8088c3 0x1f9416b8001106e)) (q (w 0x176c30786010fbe 0x3400b867d08c2 0x36ec0f189030026 0x22ea15ac4f311fe) (w 0x83c10883b30f3e 0x12dc15a44618752 0x3ea15ac2cb08d6 0x31ac00f80d9023e))))) (q (q (q (q (w 0x5340a58ae502f2 0x1eb43a687fd07aa 0x1f9403a82d70b4e 0x33042ed86010fbe) (w 0x23fc15a88f318b2 0x83c009800d002e 0x78c21288e90426 0x1aa4165846b1b76)) (q (w 0x205c2308914803f 0x4c00b800d003e 0x73c591401f8596 0x23144c187df15be) (w 0x4e44128339066a 0x19f4195846d022a 0x4c0068211002e 0x7c4728425041e))) (q (q (w 0xad419c89b6856b 0x1f7a15ac01f11ca 0x36cc3078405161e 0x2a4432e88ff0ba6) (w 0x1fec5098aa90dc6 0x20940e785890fee 0x12dc109820f067e 0x231448a85610752)) (q (w 0x7c47282b5077e 0x4c0068dbf121a 0xe0c4a8401f802e 0x50456184ee856b) (w 0x372c40d414181d2 0x11ae352881a8597 0x2384236c77f063d 0x14bc22b829e8dc3)))) (q (q (q (w 0x23fa3bfc2831846 0x84c1078dcb1b72 0x197c40947a384fa 0x1fde6df89828f9b) (w 0x209e0098017001a 0x30a241bc21b126d 0x296411048bb9096 0x78c16b87608443)) (q (w 0xddc1be86e091d3 0x1e8c41346e186ca 0x7e33e801f11de 0xa0c3bf8567053d) (w 0x19f4682477f8a5e 0x1e8e13e8213041e 0x11b2413c4710b31 0x834108836506fa))) (q (q (w 0x4c00680170fe2 0x238448a8461050a 0xce43f882d716e6 0xa16009800d002e) (w 0x11b647181930b39 0x30b447888db0226 0x1b9c169853f1762 0x4f42e382851222)) (q (w 0x183c3ef860d1b76 0x23dc66187e50f46 0x83c109827d003e 0x4c00680170cfa) (w 0x9f45018678850b 0xa1410782130bb2 0xa1600f88f70cfa 0x19f435c86af1b55)))))) (q (q (q (q (q (w 0xccc47042d384fa 0x1f943ef853f96e6 0x83c109827d1986 0x5c19c87f10cfa) (w 0xb4c2238013001a 0x3474660834485a7 0x19f466182d31222 0x9f4109820f0026)) (q (w 0xa14479801f11ee 0x1f7c29f8910803f 0x183430787e5068a 0x23cc00f85d30c02) (w 0x1fc4109820f050a 0xce4009800d002e 0x4c10886e0803f 0x3cc0b8420f841a))) (q (q (w 0x5c00f82ca82e3 0x355200fc013001a 0x236c089859d0326 0x1662108c53b15fe) (w 0xa162b382138a5a 0xf52165c6a31305 0x314a169c2db03be 0x14f45d4434583be)) (q (w 0x4e41df832a888f 0x4c00f87f68a7f 0x2bda00fc017001a 0x7c6bc45c78272) (w 0x7345e58c428dc3 0x1164370856d118a 0x7c228845507ca 0x7c1f284fc8dc3)))) (q (q (q (w 0x78c0e88c43142a 0x115422c86e118d2 0x1b86279801f08a2 0x17643f686691079) (w 0x197455e849117fa 0x1a940bf87ab1036 0xf9c33e82d707a6 0x28c2248c01f07ca)) (q (w 0x12443ef846b0c1e 0x23141d984f90a9e 0x2004370801f07ca 0x11ae00f83e51582) (w 0x11ac248cdc11305 0x1b861f28bca88d7 0x1154228846b1886 0x19e2235c01f08b2))) (q (q (w 0x1e8e2ea85d10572 0x115423583390e51 0x11ae00f845108b2 0x11ac3fbc69f1305) (w 0x277c1c3446b9002 0x1164228845508d6 0x14f4274483d803e 0x86c3ff872291b7)) (q (w 0x23ce352880091e3 0x62481c5671791 0x167c20c869d0a2e 0x26de1af8c44926f) (w 0x285637b84df1901 0x27c2518c10709d9 0x109430e8d2516e6 0x276c35489b09523))))) (q (q (q (q (w 0x14e41cb840f081a 0x288c5c146a98a5a 0x2b0e1be81d50d8a 0x1e3a56fc49f0d1d) (w 0x1cac13041e583ca 0x1e3e291858a8e57 0x1d43a04af78962 0x2c8e20c8b2e8e83)) (q (w 0x2cbe4fa83331299 0xb5c2fd83770411 0x1b9c4b389f113ee 0x342a104c6f50de2) (w 0x27dc4f8837705ae 0x20242ed861312ce 0x342a5d4c6b10672 0x27dc16b85fb06ee))) (q (q (w 0x1bc4373896713e2 0xa8414e8ba90dea 0x3a401c82370466 0xa76499830b042a) (w 0x8da104c0750411 0x35422dbc03d0b6e 0x14f445b8ba983aa 0xce44b385b709e2)) (q (w 0x1d414e82090d62 0x826499830b042a 0x13c45fc803d046d 0xe45b38236853b) (w 0xfdc11b429d853a 0x2a4435484350f6e 0x27dc2968cab1266 0x8244cf829d0a76)))) (q (q (q (w 0x826672830b1126 0x16de079838314fd 0x27c2354cb83164d 0x1ac46098d251506) (w 0x7404a4a91884a 0x1c3405d8725046e 0x18cc16289f106a6 0xde45c183d10d76)) (q (w 0x1aa46588da707aa 0xc2c4f48a910d5e 0x211c52c87a91266 0x1c7c0c281810e42) (w 0xdd410a83150f2a 0x3cc10489c103c6 0x34ca04ac893116e 0x79c05981bf177a))) (q (q (w 0x2e7c2c288d90a9e 0x30d411b40bb83c6 0x2ec4d8840d1832 0x27c443582c309ba) (w 0x2e0c6d383d50752 0x2b143d487f9138e 0x151c4fb839706ee 0x78c04a85490a6a)) (q (w 0x224c499830b19ca 0x25628d82091382 0x13f427d849d072d 0x22dc08a85350a8e) (w 0x33940f18ba90296 0x27d205dc0750e92 0xddc562437999ca 0x2ea445b854913ee))))))))) (q (q (q (q (q (q (q (q (w 0x85405d83790d53 0x267c49980750a36 0x8244e08893012a 0x146c35440bb93ea) (w 0x24cc03a821506f2 0x27d44498095133e 0x1c2c6ae858a86f3 0x52c5af80ed023e)) (q (w 0xce44b381e3029a 0x26c41bc87490ff2 0x146c4c489e90176 0x2544cf893300ea) (w 0x27d410489c11126 0x2dc43cb87ca812b 0x13ac27480e907d2 0x2542fd8075042a))) (q (q (w 0x24cc4fa82091382 0xf41b140bb9126 0xde61bb8b2a86c7 0x1bcc35846a983c6) (w 0x13ac07486a912ce 0x27c444b861313ee 0xa744cf80750176 0x85404a8363046e)) (q (w 0x270444989330616 0x32a04ac9f50412 0x2b9205dc0d50936 0x15c427d40cb958e) (w 0xa7616b83ce8413 0x2564fa833f0129 0xf3e2ab84ab09ed 0x25224dc03d150d)))) (q (q (q (w 0x2564fa8b2f067a 0x109a27bc54909e1 0x1d4455481470c72 0x12dc2c488030ff6) (w 0x225e35189b08e4b 0x2002543cb550629 0x31cc12c8a3f01ba 0x24ca548cba10072)) (q (w 0x179c2fe859f18ee 0x31ca563c99f0bb6 0x8b44004b2f8ee2 0x267c2fe8ac71266) (w 0xa1c1ae832a958f 0xe141838189048a 0x167c49982290266 0x179c6ba8ac70bfa))) (q (q (w 0x2a442ed8915133e 0x20d22f3c0950d5a 0xc744a685e70f2e 0x32ba2f3c0e9042a) (w 0x13ec27e850d093a 0x174425184f88f2f 0x2b1e4ff89f09523 0x13b401e891517e9)) (q (w 0x128c27f4b9f8bce 0x2e7c3cb4bb1893e 0x179e2f384ed09d6 0x2e7e034804b0295) (w 0x8da5dec13317a9 0x24cc27980010936 0x224c24d890e9797 0x14d4007490f9796))))) (q (q (q (q (w 0x10645014bcb8a8e 0x14e4296800e9407 0x280c5de836386c6 0x243e639890f1382) (w 0x8dc00083311125 0x126c2f3893309e6 0xd8c2b584fa979b 0x20042b5841a86c7)) (q (w 0x14e42968103072e 0xd8c11b84e909da 0x2f56597880086c7 0xd8c01e82370206) (w 0x2544878bcd1382 0x285c13d42378bce 0x13ac5df80350a5a 0x27041b1803d046e))) (q (q (w 0x179c04a890f179a 0x9ee2b384fa846f 0xf401a8a3f18e5 0xd8e01e891517ea) (w 0x6ce06781b301a9 0x9141958335078d 0x38411c827704f2 0x13f420e88010eb2)) (q (w 0x31cc1b1803d122a 0x8e604a85e7046e 0xd8c44980fd17a9 0x243e04a803d0bce) (w 0x299c3058bf713ed 0x270423781d7158e 0x30f44cf84030a9e 0x285e6398a3f09f6)))) (q (q (q (w 0x259c1d483751995 0x22dc1228a170656 0x20044a6810101c2 0x15b420e87591382) (w 0x13ec27e89791032 0x8e44878c73147e 0x8dc1b1803d122a 0xf45fa80950bce)) (q (w 0x2a8c4fb4239922a 0x14e42a288b71382 0x143440083970202 0x13ec597894d0832) (w 0xe45de832f09fa 0x31cc10a84ed09d2 0x179e29c8ce086c7 0x25411b823906c5))) (q (q (w 0x3cc1c18314846f 0x25411b88968473 0x8de22f83f0812b 0x7661be81d907a9) (w 0xf5a1b1c21b11f9 0x99c04743d78dde 0x4405e80cf0656 0x31d4100829710aa)) (q (w 0x1ad40c983a714ba 0x1b5c36f8c7114da 0x322440c8aff0a76 0x332423c846f089e) (w 0x13ec2b684fd185a 0x167c6d040bd87ae 0xa5e3908da884cf 0x28c21d3c571195d)))))) (q (q (q (q (q (w 0x41445b43d787f2 0xe407083e488bf 0x2de467b827a8daf 0x338a377c52d09d6) (w 0x115c2a648fd8c9e 0x2a9449d490f889e 0x1a944a64a178826 0x60c206800e9463)) (q (w 0x125c238848c8307 0x28c44a04a6d8a1a 0x1232563cbc31547 0xecc5494bcd8a5a) (w 0x2fde352894097ab 0xdf45ea4bf98c1e 0x204c32e8c5c97fb 0x15c40c184fc981f))) (q (q (w 0x30a609c8bb309f6 0x253447086a71276 0x28fa61ec94b1272 0x285c49d893d181e) (w 0x252c5528d1d0c1a 0x22fc5fb8939129a 0x30544a382d7187a 0x245c49c894d1296)) (q (w 0xcf419c8263126a 0xe8e08a83a2942f 0x13ec09b81311af1 0x4542028a9c981f) (w 0x2ad261ec4fb09f2 0x30f42a787410c72 0x251c2fd84b718a7 0xcf448b8a1700ea)))) (q (q (q (w 0x44a12bc2571276 0x34bc5514c678012 0x252c44e81d704ae 0x320667b803498d7) (w 0x21da635cc6b1515 0x252c12b8cab97da 0x78c655425798d6 0x34bc635894b04ae)) (q (w 0x206414a42579296 0x1ba42a484e916f2 0x95c49a8c6b084a 0x1ba45e18a171296) (w 0x2a8c4a58257126a 0x8440808cf684af 0x1b9c64480bd15fe 0x2a9449d8bc3017b))) (q (q (w 0x98c3738a311282 0x285c2128257127a 0x2bbc3f942119296 0x20f212bc89d12f6) (w 0x2fd408084fd083a 0x14f446d84eb16f2 0x94416b862104ae 0x1094131887711c2)) (q (w 0x24fc31a89350cfa 0xcf448b46e98422 0x2b1c35886e9142f 0x28c63208bf68dd3) (w 0x1ba63748947129a 0x2844624816d0919 0xb9c33d4aa39272 0x10740da4ac78d1a))))) (q (q (q (q (w 0x18d42ee85a895df 0x1d042a78c3c8b53 0x252261ec5fb00ea 0x1bcc6a64c498672) (w 0x2b1e563869498d7 0xa7a61ec4b71879 0x32ae1af869d0a2e 0x3ae1738b1f01d5)) (q (w 0x1232073c30901cd 0x144c34e430999a6 0x32d606e80e109f6 0x143c3cb80e50d39) (w 0x167c65a84eb09da 0x1e5e3238ca081cb 0x29b421a4cc1995e 0x162a536cbe30826))) (q (q (w 0x1a7c4a647198e32 0x13ac5bc8cba9997 0xc24296827b1206 0x75c46043099406) (w 0x1b4034870a9207 0x25be4b7858a9977 0x338609c81e90375 0x3282671c0ad0371)) (q (w 0x4e445f4d058c92 0x115c2b38c229a17 0x15841d986e29847 0x3ae37680ea9a4b) (w 0x2ecc1fb81830869 0x15840e785889a67 0x180c15c85d49aa3 0x19d433c84130b3e)))) (q (q (q (w 0x19d634f89488573 0x2c8a617c44f185d 0x11c2054b238bfe 0x171a023c427085e) (w 0x12ac2c1442783ce 0x1bb42d645c78aba 0x35561fb8a608b5b 0x13f26aec2591271)) (q (w 0x98c4a44d6d80aa 0x2edc5fb42639996 0x312437489391293 0x2fe448b46e98d56) (w 0x251c4a48939187a 0x98c43b81e30d62 0x4543558c49126a 0x1ba449e8a3109f6))) (q (q (w 0x16242d387fc9293 0x245c49f84b700ea 0x18343078bc31272 0x28c44a386a51282) (w 0x24f40f189490a9e 0x21dc35885db0dd2 0x1aac624893504c6 0x12ec02080aa8c1f)) (q (w 0x208c23581530e5e 0x19940cf8cd50eba 0x1e9c3d681010cc6 0x5fc1b2837b06d6) (w 0xb5c2848c8b04ae 0x18d45518943122e 0xecc1088309127e 0x24d41318877039a))))))) (q (q (q (q (q (q (w 0x11e419e86ab1892 0x12fc45f8b7909d2 0x15b42c68593091a 0x1094501854f0ace) (w 0x312437f83091546 0x251c35d860f0d56 0x37422840ab8422 0x54e5bc84eb0806)) (q (w 0x22640a984751799 0x2ac27c8bc909f6 0x2a8c1848a03084a 0x1aac62486ff11c2) (w 0x2fdc10886bb0c1e 0x54e08687848157 0x2f2427d80dd07c9 0x1d450b417f89f2))) (q (q (w 0x16144018751029a 0x1aac624893503c6 0x215c617840284af 0x107402e8425026e) (w 0x13a45bc8d5d0ee2 0x28fc12b893880bb 0x54c44e8cf70a4e 0x98c43b8b7900ba)) (q (w 0x183c378893d0422 0x153c07480ab17ee 0x95c536893880bb 0x153c02e851b09ce) (w 0x1bc449e826310ee 0x2ac5fb86070c1e 0xecc685405d81d2 0x54c08a897b0216)))) (q (q (q (w 0x3a402e8bc909f6 0x1bc449e81e30422 0x24d413188770c1e 0x17605586ab1892) (w 0x25ec09c83cb117d 0x13ec20c848d0a6a 0x21dc0f1821109f2 0x1aac624893504c6)) (q (w 0x19b462e410b8a36 0x14342468baf093a 0x1745df84eb0216 0x1bc449e8bf70c0e) (w 0x2fba02ec60f0156 0x17433a40ab8ac2 0x42e29a8b2880bb 0x14620a9c01118cd))) (q (q (w 0x339a12bc4e90076 0x7845f442638a6a 0xdae05680d08613 0xb9455c8a6b1621) (w 0x17602e894c85cb 0x12365bc817f09d5 0x19e225dc4ab1039 0x2fd451f44e7857a)) (q (w 0xeec625451987f2 0x1ab21ddc1e71572 0x2d041ee45938bfa 0x220407988a687bb) (w 0x774627460f9276 0x1ba62b48ca68ceb 0x26e1ff809b0901 0x120608b811b19b5))))) (q (q (q (q (w 0x1cbe08b811b0e15 0xeae1d783ab0e19 0x1c360fb853d11f1 0x1c523c2c4171909) (w 0xaf419547158652 0x107a43bc24b151e 0x1ae409980191616 0x17542e9832b093e)) (q (w 0x1a741ae86b70022 0x226613f859f05fe 0xd7c44c81030e29 0x40c18f435f8b3e) (w 0x8bc2dd82a30e2b 0xbfc2cf824b050e 0x139a44cc35f002e 0xa1c18e85bb0c92))) (q (q (w 0xbfc06e88770656 0x175424f835f002e 0x22762cf88990ba6 0x8bc2dd82a3063d) (w 0x2b443598018917f 0x23843e9891291c3 0x21dc099841f0d3a 0x127c44e88bf050e)) (q (w 0xd7c44c85d50ba6 0xbfc2cf8011002e 0x7c6de890886bf 0x371462c4899841a) (w 0x1a7244ec01f1212 0x107c02f832b06ba 0x2afc14382ff0b9e 0x19b444e859f070a)))) (q (q (q (w 0x8c416588168b9f 0x1b341f148bf849a 0xccc45f48e18b7a 0x173c2ea824d11c2) (w 0x173e44e859f06be 0x9341f2823111c1 0xd7c2cf85d30ba2 0x20f440748bf913a)) (q (w 0x244e470823111f3 0x175402f88770d71 0xbfc2cf8913049a 0x227645f889d06be) (w 0x25448bc6a7102d 0x173c3c28d0315d2 0xd7c2cf88bf113a 0x4e463e85768b9f))) (q (q (w 0x2f8c489845908aa 0x104c1fb8dad147e 0xd7c2cf87851a06 0x1fda44ec5cf09e6) (w 0x11642e88d110666 0x244c11883e508a2 0x22fe2cf835f11c2 0x1d42fe8b930b25)) (q (w 0x238419787de91c3 0x4241998873121a 0x16f43e9840507d2 0xa0c6d5889911de) (w 0xd7c45f800d041a 0x22742cf82ff0d3a 0xd7e20e8c848213 0x4262cf85cf0212)))))) (q (q (q (q (q (w 0xa7a00fc01f1211 0xd76229835d0ca2 0x26322e7cb5b1705 0x248444089ad11c2) (w 0x17c09783e48fa7 0x8c411783c30656 0x1a8c4f6487385fe 0x26ac08485ff0c02)) (q (w 0x295244cc1090bfe 0x227608486010d46 0x1402581d5179d 0x19ac1488241166a) (w 0x1cf434082250566 0x18cc3b387cf0eca 0x16fc3da87bd0f76 0x85401384ad046e))) (q (q (w 0x208c41f8c9504de 0x1ec43a8877b0f92 0x1ab441a88331062 0x1f4c16b807507d2) (w 0x22044d389ad131a 0x170c2d1889d1242 0x180c2ed830b0b3e 0xcc420286050c02)) (q (w 0x258a002c8990212 0x180419680050b2a 0x11ec00740058212 0x9e5b78c870a1e) (w 0x16fc2a3887302d5 0x145c1fe835d09de 0x31144db832b126e 0x1a7401383e50266)))) (q (q (q (w 0x1420e84190eb2 0x7c17f859f0b96 0x289c002c1090bfe 0x896235880e804f) (w 0xc7c368847b1811 0x8de5b78231190e 0x176419584a309cd 0x90609d824d0a02)) (q (w 0x89211bc111046d 0x1a741208237004e 0x4242ff82ff0b3e 0x115c33c4005800a) (w 0x151436e4027853e 0x8de34f8892844b 0x180400283dd14a9 0x73444a40058212))) (q (q (w 0x9065dd89628213 0xa4664581cd16b5 0x26ba17fccaf0b71 0x151c0a9435d8d46) (w 0x13b2235cbbf09d2 0x137404684ad805a 0x139e30484350876 0x34120ecc2d503b1)) (q (w 0x182421d459587ee 0x16fe1f283e311f2 0x172e1f984cf087d 0x1b2415684630e89) (w 0xc60583d507a2 0x166e0ff859a88c7 0x16142c4851d040d 0x14e448e4207989a))))) (q (q (q (q (w 0x57c0de466b8a5a 0x1a066e2801e837b 0x36d21eec6ab07b9 0x83436b46c99b7e) (w 0x1b5e376882c8da3 0x33c22dac5330b69 0x106454846dd8dda 0x1d6659783dc8e7b)) (q (w 0x96a3b2c3bf19c1 0x1bb41c6425b8c52 0x18a634b8b42871b 0x121a3b3c59f1985) (w 0x101c1e7445b88b6 0x121e2f08362879f 0xafa172c1f505c9 0x73c3b742bf85aa))) (q (q (w 0x1ed60768b508edf 0x22ea3ddc6ed12e1 0x17d42d347bd8be6 0x118e60184628b4f) (w 0x5923cbc3f50f2d 0x3c47c4165860e 0x1f4e28286c28f9f 0x103c33984990869)) (q (w 0x16f224cc60d15f6 0x20221fdc60307f6 0x40427548098dd6 0x20b63098bdc901f) (w 0x209e2b68827105d 0x2692417ccbb0f01 0x3034236483f9aee 0x1234275856b195a)))) (q (q (q (w 0x59c2a188ff185a 0x275a236c83f0dce 0x11b64ed846d0d3e 0xcaa2a1c36514b5) (w 0xe4c5d2483f8276 0x78c5868a4690e7 0x84e2b482129133 0x27622b4c61d17b9)) (q (w 0x1a944fb489d8d4a 0x22fe5fa84fc9177 0x24c245dc8bb13b1 0x17d463d4909867a) (w 0x24d60828bc49227 0x24de6578c65194d 0x22d22e6c5cd135d 0xccc4a580f3178a))) (q (q (w 0x24e6074833f1122 0x28f446b84d50dd1 0x21a429e859d0b32 0xafc45a81c3039a) (w 0x252c10d8d130ec2 0xcfc44880750666 0x267448489cd0bea 0x244a26ac93916da)) (q (w 0xcfc44880751a52 0x842374c90905ae 0x27344ce86e90666 0x301a108c93916da) (w 0x21a445a81f709be 0x13544a582d51a26 0x8444f785210666 0x2244484899d00ea)))))))) (q (q (q (q (q (q (q (w 0x15e45b689cd067e 0x84400288ba8423 0x8cc3e8865889ab 0x18043b382771872) (w 0x1a6c19086a513b2 0x1354484867d04a2 0x239c0b844df8422 0x9343b34171916a)) (q (w 0x1fd444e860110ee 0x19f426f81710192 0x24241088b6d05ae 0x22444ce84d51296) (w 0x137e4fb8cd7067e 0x137c0b8853d13cd 0x24241088b6d05ae 0x22444ce84d51296))) (q (q (w 0xa444fb4171867e 0x1d40b888d7023a 0xb5c4ce833f1122 0x329a0b8c90916da) (w 0x12341fe856b0ace 0xa46488853d11b6 0x50c08a8baf126d 0xa4445a86ef01e6)) (q (w 0x73464587ab168e 0x26bc4dc89f711ae 0x1d426a894b02e2 0xb5c19f8891133a) (w 0x5c6484821116da 0x5c44f785211a99 0x10d20b8c5790422 0x284465487b7117e)))) (q (q (q (w 0x5c4488860d0826 0x2e3a0b8c5cd1176 0x14b45b342118a7a 0xc1435b8a068523) (w 0xe145c88287194e 0x1e5c2ca859f1222 0x1c4c63c8d6a89ab 0x1f5a07dc0fb0e16)) (q (w 0x1d44fe44df8a92 0x51c6b3814c8b2b 0xdec31e839e8b9b 0x2dd43c7439f859a) (w 0x155c2a8844d0c7b 0x1742ba45519256 0x155e20b87a080bb 0x25d22bac60d16c5))) (q (q (w 0xffc2784407880e 0x215c1ca82668d6f 0x97c64a823b042a 0x97e03a8aa9157a) (w 0x27aa1cac1eb0a81 0xdee1bd82cd0f36 0xdf60ee837d115d 0x1974608825f1041)) (q (w 0x17ec16b84b7167e 0x10242bd8a9c84bf 0x10264a287131976 0x2aea2a0c09d15d5) (w 0x9d2374c5b908f6 0xf541e882ad0352 0x32fa001cc0b0006 0x12841a141a98dda))))) (q (q (q (q (w 0xd0e2338b0884eb 0x29a2030c0610875 0x14d413246ef8dd6 0x1d9e35389a284cb) (w 0x79c0c78a7b14d5 0x1e3e1e08a6a831f 0x2ae41778a210379 0xbbe6608728837b)) (q (w 0x1e6e20985190875 0x23e23d0c77111f1 0x1f4657f8c8901fa 0x26aa3ebc12b0ee1) (w 0x1a944ea48578d4e 0x43408088f890ef 0x22be0868a18913b 0x22ee3198d150471))) (q (q (w 0x2f2a367c6cf0471 0x309447c8b8f0f3a 0xdbc18848bf948a 0x24de20884349257) (w 0x27c2197c32f00b9 0xce44f689398d3e 0xcb6196805c9277 0x24f609d813311f1)) (q (w 0x23f2139c6a304e5 0x103c63e42f185e2 0x289c13d8182881f 0x18246d641338266) (w 0x1cec3278d56927f 0x113c1dc8cb9077a 0x13bc6a587769283 0x6860d0851706c2)))) (q (q (q (w 0x133c47e86091281 0x33f451f838686c3 0x1a8c193832518e6 0x1acc1dc873b06c2) (w 0x1bb465c864d0db2 0x36fc58f893b1ad2 0x1a8c4d24325877a 0x30a40718168864f)) (q (w 0x38e2888a3f0a92 0x15240b4c60f0f79 0x16b407189211346 0x2a9419a86d71696) (w 0xa1a071c30b066e 0x38e37680e301fe 0x3464178869f0c51 0xcb4639860901c6))) (q (q (w 0x38e49d8d690dda 0x6c402b84dd0171 0x1a6c16086930656 0xe14337824b1842) (w 0x5a44d140578c12 0x31ca05cc30b1242 0x9fc17381a900ae 0x24ec3768d6901c6)) (q (w 0x2a9405c4057864a 0x92c2eb83370826 0x31cc18586090cde 0x15c58f839d1ad2) (w 0x31ca05cc32d1276 0xcb418580b91876 0x36fc19a893b00ae 0x2e637f8bc280af)))))) (q (q (q (q (q (w 0x325a071c05f037d 0x135207fccff1966 0xd7c4d741698c02 0x14d440784890d4e) (w 0x1d45d488b505fe 0x267410a89f70cda 0x1a1c2dc85bb02d2 0x18042cf8afb1786)) (q (w 0xcf4498800500ba 0xe820b4c33f1122 0x21b4064848906be 0x368c4378a7d0a4e) (w 0x854002805d1126 0x2caa0d4c59f0b76 0x229c29a84eb01d2 0xbfc4c680751752))) (q (q (w 0x16ec10a892107ee 0x144c14f41b183c6 0xc1c503827f89f6 0x6c41af8bf50912) (w 0x9e40d480950d4e 0x16ec61c820d007a 0xcfc5e186870b72 0x19b40b48377067a)) (q (w 0x167c57d800500ba 0x97c49041698c02 0x100423d8b128353 0x18042cf83c51596) (w 0x167c0c488f90363 0xf242bc80b8841b 0x196461c40b982d2 0xcf40d4898c82d3)))) (q (q (q (w 0x8d619e82348353 0x1b4c0c483c511f1 0x19e413b8c390d96 0xcf4358835f0e7a) (w 0x97e2cf8601000a 0x2a9444081a91355 0x8d412f80050172 0x167c57d8005067e)) (q (w 0x2e469780b90c02 0x12241838a068173 0x6a6300859f06be 0x2d341af80e50911) (w 0x1a1c2dc85bb0d4e 0x259c33682ef1786 0x2e4300859f15f6 0xca427e42358672))) (q (q (w 0xb0637f8bb684bf 0x17ec33f81af161d 0x18cc4a98405096e 0x19cc61c82b90f46) (w 0x258432e859f04ee 0xcf439e86791232 0x2cc44aa833f10f2 0x18042cf8afb000a)) (q (w 0x2e619c82350172 0x99c150849b0465 0x24f20d7c0051626 0x1bfa11ac1af0802) (w 0xc846578add04f6 0x8d40d783391786 0x18042e884190ba6 0x1ae427e42b98b3e))))) (q (q (q (q (w 0x18042cf8c3904ee 0x7343f442e7800a 0x8244e0854f1196 0x220c16b8c6909f6) (w 0xbbe49189bb12ae 0x5a43d182770d71 0xb9c23b82ef0dce 0xae432e8bc31762)) (q (w 0x167c19f81af046a 0x2e419c80050c02 0x9c58c820c835f 0x9e13b82790d72) (w 0x18042cf86e702d2 0x1bfa11acbc3000a 0x8d215cc9a1154a 0x9c61c423588ee))) (q (q (w 0x167c15c86e7046a 0xce4300833f1786 0x6c41194027800a 0x99c0028b130542) (w 0x2a9437389a08363 0x9e414f820c846b 0x107c227845702d2 0xfdc30080050b3e)) (q (w 0x174c2e8824d0362 0x2f0c11a81b1004e 0x14300859f067e 0x5a60b889be804f) (w 0x9e05c81af004d 0xf40d48bf504fd 0x9e432485b90b76 0x31a20d4c59f0c02)))) (q (q (q (w 0xa1c32383051542 0x1459181a91872 0x34bc2cf8601070a 0x26820d4cdaf11ee) (w 0x36bc4e081a90d4e 0x9e19e80b9004e 0x20f205cc5ed0871 0x24020d4ca4f144a)) (q (w 0x10220d7c37703c6 0x6c607a80ed13a6 0x3d411087c316e1 0x8362f6806d07da) (w 0x2c3a110c50b04d9 0x1f0c5b0876b009e 0x86c03a85ef0ee6 0x2e3c407883c809f))) (q (q (w 0x99e19f82b6846b 0x99c5b9833f10e9 0x9fe19e833300ba 0x9c13f833f1109) (w 0x212414b884684ff 0x136c2ab429f8c6a 0x14f45f2829e856f 0x273c0da8766853f)) (q (w 0xae629e8235082e 0x2d3c34d86af1351 0x33741d488611afa 0x20f40f583951a12) (w 0x268a0f5c53d101e 0x50c08a811d0ee2 0x7345c187ab168e 0x11bc23c81eb119a))))))) (q (q (q (q (q (w 0x13ac201883d01d2 0x203c16b88db16f2 0xae44c880750a7a 0x47614f892506ee) (w 0x7ae08e833912b1 0x1d44a9860d056d 0x293c41e80410ed6 0x20dc3b98a7110b2)) (q (w 0x170c4a8836506de 0x7ac10d85ef0c6a 0x47429e880f12ba 0xa7e013833d04fe) (w 0x2014425829310f9 0x7dc42c8a710ee6 0x18d408e853d053e 0x9fc0f5821b0bde))) (q (q (w 0x253c19c8027067a 0x9fc19e8027023a 0x7ae199805c823b 0x29cc054411d823a) (w 0xa7e1c180f3124a 0xade1c180f319f1 0x1fca14fc29f1135 0xce44ac82d71512)) (q (w 0x174079838312a2 0x2dcc19c889e8573 0xa7c02e82b91156 0x47413f833d004e) (w 0x2f208ec33300ba 0x9fe1998d1d067e 0x212c16b87731929 0x268c4408c61131a)))) (q (q (q (w 0x17413f8921169a 0x23b419985db01d2 0xcfc68e887b15fe 0xcf4013811d02e2) (w 0x2a9413f89aa823b 0x1634274427f867e 0xa7e5db8be30a32 0x22c442387210471)) (q (w 0xddc28d853d0d86 0x27c414f88568573 0x2b4047429f803e 0x11bc23c80d101aa) (w 0x2de4469840303e2 0xddc15c8bf309d2 0x325416188650f52 0x272410d888d0ee6))) (q (q (w 0x27c449686691332 0xa7c19f833912c2 0x241402e827f02e2 0x5c419c896106ee) (w 0x24b44e4805d04fe 0xcf4013811d0666 0x11340d885cc823b 0x313428e84ab163a)) (q (w 0x2d7c66685850b12 0x1b0a0b8c6550c62 0x24f43d041b186ee 0x152423f8b7903e3) (w 0x1434251878c84ff 0x104c5f18c5f18de 0x1d242aa429f96f2 0x27bc1bb8905175e))))) (q (q (q (q (w 0x344c45885491796 0x2de414f899900ea 0xa7e4b081e31392 0x1d40808d131161) (w 0x7c451f8999006a 0x25844e4829f127a 0x1f0c3fc8170853f 0x17d403a89050e92)) (q (w 0x24120b8c21b0f6a 0xb044cc42b986ee 0x24b44ee897d02e2 0x27bc1bb89bb03c6) (w 0xa7c4d581c712c2 0x17419f8339111a 0x27244dd892d0666 0xa7e08e833d004e))) (q (q (w 0x28cc2c484f50b9d 0x1ebc25b80751b1a 0xddc5c189911346 0x1622173c1e316e6) (w 0x169c39584f50ffa 0x86c25b80751b1a 0xb5c4e689af133a 0x13da173c2e703c6)) (q (w 0x2bd4074860f07d2 0x2634630807511d2 0x17416b82e7154a 0xdbc41b804e85cf) (w 0x13e4b289510c6a 0x25744a98b4d038e 0xcf42e182e712b2 0x17419c833f053e)))) (q (q (w 0xb9e01386690666 0x22045b98aa51121 0xb9c177c88504ce 0x17419f829f004e) (w 0x101c1f542e78666 0xddc4c387c285e3 0x464076873e860b 0x17b40f1830505e2)) (w 0x14741068377096e 0x119835e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412530502476195242009),(1,517282369395550988209216889593359155593239),(2,15504023733),(3,1135030266030686356),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,139103053660188),(15,1966243),(16,812186592599971416576866459718),(18,279803768797938281253037219872),(19,16711999717),(20,128450877253388956818538501),(21,1121523314164293729),(25,66800826099900788803485832),(26,125357748551812),(29,7342691439533838475398),(35,6653437518339196800118881595760708),(36,86441664369572614550798343),(39,23020791813326024130361128241740813889234054488089),(43,1139516816717905992),(44,6494006103054195196039),(46,1474612),(48,8560194581489681236103),(53,10330415394599735599109),(57,89464347903048400192700433),(63,74960817064825511073480744),(68,7416311777694326096017),(74,1351806),(77,8707854109071897665669),(81,125357748822163),(83,389300641935207681905832873525591345864708),(84,1711436585461653564),(85,12987079838376688607257),(92,279804977834523933116106801160),(93,7637744768020833730696),(94,626472923923402155503719448728),(96,716158662482231443),(100,10671595667),(101,37783101264017566357487648),(111,4462669911486872350414054800662668),(113,67102725648525156399825031),(114,1040457422702567571),(115,842257802781163667),(117,9335137994714264248482),(124,1033125766064871882756),(125,32154296157679423409373186054131757113508085415940),(127,1000352270494106844472881258528),(132,5829873724570430832665),(133,1126021967331451037),(140,1393950400152331918238236423513643564115632136),(142,136905305678049),(144,1117014767808053368),(145,9150301217023463555192),(147,8892375605650314879142),(153,8302003219252859125907),(160,812155160528571360374599917589),(162,10330856742414945779720),(169,810733705035423879),(170,3481957),(173,8892371093253319286929),(178,986374640124461203),(179,1153060607929049303),(180,138555176222816),(182,123709488226505),(184,1393940871415209480194240137420358345258434585),(190,1589840494832894014),(191,999917325649092740),(193,8043748802220925706402),(196,16779067539),(199,3914975527847423274356054047203469),(200,2271899778577775274351287710793772),(203,9335178533710866424028),(204,9150584977888002375710),(206,626464157218677831915835392145),(208,341682879392931489153241575835746788606092),(212,544750442702763470776028938353),(213,517249969057446105599272303691146228449284),(215,2535581005434293326926522182180889),(216,1711436584052072501),(217,67405289081771194986889352),(218,14430027911),(222,4503172830366779974592985813885070),(227,76473081297118850762317849),(236,11806479192864413949969),(242,11806353092076122742801),(245,2039860),(248,1080990918591529092),(257,136354877923448),(258,20771337599837721755763337266649415684),(259,479138343962291102634094280808997119688736),(260,120410952949910),(261,279803768797938268057018507284),(262,34155881083305463101202437),(263,89618586804285),(264,123708548292741),(265,1153045214363123871),(268,89464348029149190027550728),(270,1603336997580382213),(271,11363649248705133256724),(272,435582533445409076593525453312685498605600),(273,10773348923201055662084),(274,1139548160517578940),(281,810742502202318980),(282,990902429477290097),(283,10201538584),(284,11363757328497979400217),(286,2150190453584585897409895756611588),(287,89464348038143194538647559),(288,16644571200),(295,1035923583082487942),(297,1589788262325731336),(298,99135754568056224505602065),(299,619037123143232539531634974854),(300,14430052487),(301,33854018585804027250196524),(303,14430027943),(305,8080394567646874599564),(306,8080520668986331078804),(307,16710631448),(310,1000352270494138392211066626080),(311,99135754491495030974652441),(312,9335169515514481582200),(313,15436791929),(314,126457260597391),(317,123709756727446),(319,1139542662623977629),(320,138555311251631),(322,1153045214363574432),(323,102266259734690),(325,96725429056282854917668884),(326,1711436584655921197),(328,125909182669001),(329,14764515349),(330,1153060608667033757),(331,1950127362490671124),(334,96718677764131257546350633),(335,136905305677936),(338,131957302001805),(340,4462387633651458326234293694832648),(341,732891939054826197901163962393),(344,262474118335261281219997130761),(346,4612194980714175078429),(347,1950127361685168153),(348,15385147562956887072809),(349,9445872513900143747292),(351,31434469571377318393446417),(352,76171514195261264559153344),(355,14610298719827592028177),(357,1116972980930379863),(359,77380587588826833874542796),(360,14610330271413866733609),(361,11806425149670160539665),(367,532374669825094139331352469529),(370,544751954487240799467821211788),(371,75264487748615221799559209),(375,41376907169989292166994190385883193368),(381,89464237222577360865640473),(382,77380587539282836839481501),(383,8707908163813708087502),(384,1026940575633997924),(388,10330613570575056158737),(401,8302025738897511932049),(403,126458199482470),(406,1581108),(407,1384500),(417,208915598516293),(418,10330469437794794242065),(423,11806488233050628382752),(424,76473265944715673285705885),(426,7084410015749225414812),(427,7647018130937722546051923184918536),(428,1139532215585407016),(430,138552827412601),(431,1044962122311327879),(433,3837377668280903606292),(436,74961333834901890245099640),(437,62870636594538024132509831),(438,14905446626656480772125),(440,14905446628855839596585),(444,309504656821430825442531770376),(445,4612140917726900461600),(446,37783101282034713646080029),(447,1026935627428962436),(451,981902380337037398),(452,257520848090887012944982867976),(454,626470506366834265832541364386),(455,876630),(456,1139514621721690274),(457,1139514621251829917),(459,119860593524862),(461,9445872508950931841197),(463,37782658519626953905217568),(465,373889326887302675329947213832),(467,8449613206687204286623),(469,14352044306644888551455),(475,1139547059999326328),(477,477898356109135971996419629198),(481,105014904504479),(485,38388006895682649101434911),(486,15347983837391013412896),(487,3579060206902842753046),(491,13490135173),(494,1753209),(495,13134550210372281212969),(496,66525352976425),(497,887298196832829572),(498,896305396087570564),(499,124804368744580),(503,11806479192865621934111),(504,1459221259950268420),(509,8523427210626784854149),(513,1026932878649892996),(517,12027736550504854511622),(519,8892371098750877769924),(525,999917328668999815),(528,1035941177416278150),(529,1035945575865442438),(531,67103315863271821324558481),(534,2150158270771006118226982751887364),(540,279805884528888644087987830792),(545,257520848090832965900827885576),(546,8781690634858913194150),(547,15100977309),(549,77380144655278989489987729),(550,15053020595190753755202),(552,923326993851793540),(554,932334193106534532),(556,986377388634980484),(557,557138912068617926376648736870),(559,84122639777820),(560,968363538605678655),(561,517282369375186869726752533728843304239136),(562,5030552625516973389041000359534712),(564,13429734148748914237484),(565,923345687831314567),(566,1139537164662710374),(574,1445711009280237588),(575,16979828883),(576,2150098845719631791801134525636612),(579,3800484180133484503060),(580,108312969494662),(582,122060556394658),(583,62870636594536924620898437),(584,136349240836228),(588,616566683636709944032788775009),(598,13154459781),(605,12986944720490987782175),(607,1026940575633965204),(611,9445818456959444811983),(612,1040442025512673415),(616,9335083938325132976273),(623,139101375733917),(625,1261090910469521416),(627,596756921818118975457091321990),(644,4612172442925433061408),(645,122408425186410819356295234),(652,1040449724913066146),(656,9482761497890326970464),(663,2048163),(664,9445746396066401747101),(667,172881056634397474819545756685757867089964),(671,968380034703474847),(672,72845455256526777952116878),(673,9445872508949924913213),(677,5192923322692710515261400750981270),(680,8276094665860639745236720230613024),(683,8560329696077853892743),(690,119688342092277903713206338),(692,136905372737737),(698,9187518998432739565764),(704,72846340961476933524832328),(713,206716306792489),(714,240188780772654411993527296020),(715,12987503185538090344480),(717,9445746393866841890961),(720,15436906723),(722,1139543210634780829),(723,1052283189273656539128162230280),(724,13134644792563942072388),(725,13134568225872583925796),(726,9335137989766461898914),(727,107599010140684363212816420),(730,1153060608466002139),(731,4612100378732580282393),(735,69822882403525879189782660),(739,12987079838376689000521),(740,2292162368747832821461460438949908),(741,1085495067304075400),(742,1012719580152844817852717539348),(755,1153054010859167904),(756,2109610781212689651809977171755033),(775,7896017197252722999317),(779,9335137994716478873769),(785,9150634525732254580777),(789,277331515939669825596911108140),(790,2150098845719447346883892655210500),(791,6247616059698279057990599152410644),(792,871608923411475771952847912968),(795,37783101264009320020279328),(796,14428987415),(798,67797767502730360792979213779187810336),(799,13429734148748914294828),(800,140754200436967),(801,307042076661112988414421516332),(810,10330568516987066195975),(811,240188780329932567419241570324),(812,1135039063399170220),(813,1135037413527748780),(821,1117016417478754424),(826,563003286044024861),(827,131957436235950),(828,131957436039342),(829,131407076245678),(832,15369576611),(852,309514328670786163637647212552),(859,120960037585029),(868,1335449),(870,1044961022799282309),(871,4612122896730717134873),(872,896314743211597958),(877,16980385985),(878,9335137974920974426269),(880,7932829618957179732100),(884,76171182117838041391014084),(887,9335137992517187403981),(897,4464580475937247166496),(898,3481897),(899,49183545467200383874201322732220628996),(900,279803768724151286813908172808),(901,1787965337157812228),(902,1153045213155139729),(903,1823994134176776196),(904,4464580457792821968916),(905,1842008532686258180),(906,846776247694688403),(907,37783101241484723941089312),(908,29319845686869884097708052),(909,1769972931565568044),(910,8191075032088595030158),(911,3514653),(912,3547445),(913,1711436585461653596),(914,35725294556525674813849158736670826516),(915,4464580457792821952520),(916,981897982156210240),(917,257506036793989633953746829320),(918,487779811128841541318787465224),(919,14647012049144898576388),(920,3481873),(921,106690655276233193636855816),(922,12987016787982040137801),(923,1459210814321369092),(924,111225344864155832655675433),(925,1085473625552068770),(928,240188780329932554224498057238),(929,1135025313731870844),(930,262470492037476332793191841836),(933,235299515310100),(935,3514649),(936,3547417),(937,29319919473846178935898120),(938,3416349),(939,27807507699133690547486740),(940,10067435641),(941,3547421),(942,3383583),(943,3547423),(944,257506036793989633953746812936),(945,3252517),(946,8191322748760469250202),(950,3088713),(951,3579060207449779937300),(952,127008022642823),(954,1711436585461260333),(957,3547433),(958,127008022716551),(959,9298194964773397397667),(960,1783483730447679532),(961,307041169708493860410606764060),(962,1044962122311213191),(963,1842030525603495980),(965,152458630924802334858062705820768063848457),(967,7121303503895436451997),(968,7084252354570109820981),(971,1085494519158907081),(972,13614134027244725207072),(973,8560329699926144729224),(974,118211393167519),(975,968378385436033183),(978,34155881083301065054822429),(984,3547457),(985,8892375589155761168519),(987,1044949476249747589),(988,3252549),(989,626470505776470892131495706781),(991,3318087),(994,13154820243),(995,3481929),(996,3514697),(998,38387564200849226951163935),(999,8855419053362740609158),(1000,1139542662220816518),(1001,1711436584253612092),(1002,126456723136576),(1003,127008022667399),(1004,15436333086),(1005,66498484090639526938181777),(1006,3318109),(1007,756685010740740136),(1008,72845455265533977341075596),(1009,14765162565),(1010,1026900988382969956),(1011,53198639737299335484866695),(1012,38387453479834794720493599),(1013,1585348439205199904),(1014,900800198816596040),(1016,864771401797632064),(1018,1134987379439861884),(1019,1116972980930379903),(1023,209460522156052),(1024,80273342496894),(1026,3416421),(1027,3449189),(1028,1139543212715417788),(1030,881519697280694527320983674912),(1031,14765236371),(1033,4685968444011913281567),(1034,126458199531606),(1035,963850593599782998),(1036,1067478469435760772),(1037,1035908187637710950),(1038,12986944721041146249247),(1041,3481969),(1042,684627416702812184),(1043,9445746393866707402911),(1044,1008886589873487968),(1046,136905372770529),(1047,2150116177182228783602249391816713),(1051,15385071003414905135145),(1052,1153060609002791112),(1053,279796513545776008663348224020),(1054,80273342496881),(1055,968378385436033159),(1060,1711436585125814325),(1061,1878056573507805204),(1062,72846340956972236735357093),(1066,105565935476894),(1080,1477236208014221353),(1081,9335178530957926088861),(1083,131956831412336),(1085,139104932921569),(1092,8486470657788112715910),(1093,99135754491495030840434713),(1099,14362329209),(1100,279803768724151304956923813910),(1102,131951932645510),(1105,1387164214594281513),(1111,13490167941),(1116,118210788761747),(1117,4807240592208833571637136569114649),(1119,8855437072708851196061),(1120,4464440851152645595156),(1122,711649014467035166),(1128,111225787599531549271654441),(1133,15101100189),(1135,5192923328738667914020240177209492),(1136,4464440867097980248089),(1137,1153060606586691772),(1139,1134992872366907445),(1140,2292169806059659504054935750869000),(1141,138555311210687),(1142,1139536063473451095),(1144,37783101282031963524636692),(1145,80273342496871),(1146,9335174030108284944436),(1148,131951194325124),(1153,36573585040478146920652820),(1154,1878056573977665577),(1155,16644882519),(1156,138555176222760),(1157,309519165702428384634584989728),(1159,1135030266232430748),(1161,89464237222577361335427080),(1163,963850593599783039),(1166,1117012568181407864),(1173,1387177408666705940),(1178,15100780697),(1179,8560226112736668975239),(1180,16107118704),(1181,16107708528),(1182,131955824976004),(1183,1085494517279514710),(1186,15089828501747556081668),(1192,4612194980714644938793),(1199,1711436585125765173),(1205,42540427911501233245253872567243161745),(1207,4464580493531446640672),(1212,1026930674659958889),(1215,12986944728737324933137),(1217,1116972980930379896),(1219,1878069771674361916),(1221,279807093712985176152765308945),(1227,517249969098023311461261407400700556984364),(1244,15101255839),(1251,96718677692073663508422681),(1256,16644882552),(1263,80273342496855),(1265,14905541226988472623148),(1266,77380144848943670346965168),(1267,125908846616709),(1276,626473226892776309469433274421),(1277,2892057),(1279,4464621025928227135520),(1280,117658348167263),(1282,3416445),(1283,137454457495730),(1284,4612172460519766851616),(1285,1071984270166614182),(1286,30527775292244086824968224),(1287,544759509646406076895413289100),(1289,3383679),(1290,1085491220019945617),(1293,13490364549),(1294,1387177408263856153),(1295,1000352269977598010409617891360),(1297,3121473),(1298,8117414157133750182035),(1299,14430027923),(1300,1117010915222388856),(1301,38387453493361538668937248),(1302,12987476155143897612359),(1303,9335137994716479037636),(1305,3514721),(1306,1445708813008764960),(1307,30527775301255134706008105),(1308,15827743316089871400992),(1309,15348127970173423058976),(1310,1153045214430617760),(1311,127008023060630),(1312,732949363142068955020605325318),(1313,14765629641),(1315,106389641527147772022104089),(1316,112713432014996),(1317,9445872508951536042172),(1318,7933005284632488460420),(1319,8117414157133615865989),(1320,77380587498732848208527522),(1321,16979828884),(1322,16644751480),(1323,1044947826982305928),(1324,3416373),(1326,9335065910179708207250),(1327,118210990170247),(1328,120959433678995),(1329,112713432014995),(1330,14899929241),(1331,4612122919271846379549),(1333,869298643609600157),(1335,8782540869556344792471200375939080),(1337,209460992057364),(1338,563000534983155732),(1339,563000534513197076),(1340,563003283292266521),(1343,4612100382582011887636),(1344,124259646791858),(1345,279804976653788186213557207060),(1346,1035946125218201734),(1347,1387159816547770404),(1348,176475643224084),(1349,16710533144),(1350,711652310518341665),(1353,4612100385331395133472),(1354,1337602078234935316),(1355,10604191774),(1356,2535558721303479567159450793091080),(1357,279803768023161519357078741012),(1358,257515709381291294091886379016),(1359,1044961022799585444),(1362,1139537711398584407),(1363,11806488217657465503775),(1364,3449161),(1365,13154820249),(1366,671105070129446965),(1367,9445818456958974943392),(1368,2892105),(1369,37782916796576829731733536),(1370,257520848090832965900962103304),(1371,15033376864),(1374,3449129),(1376,14430027935),(1377,309519165960660268822827343897),(1378,229256563753020),(1379,633898146602654646518383493313),(1380,4612122918174146920480),(1382,123159664599136),(1383,1139531116677685405),(1385,13134545706772720951337),(1386,1121465031054565400),(1387,15168397499),(1388,89464348029142593159110694),(1389,67103020796430335752716433),(1391,72846488539933675336818864),(1392,13134536684180303421481),(1393,2398355985748044546068),(1394,12987016787981905764384),(1395,4612122919274463854624),(1396,127008962584740),(1398,1085494519158849702),(1399,15503908999),(1400,67405252188283597323616392),(1401,1080989263015518249),(1403,12987070831176427577376),(1404,6493974569610265034833),(1406,15975119076206586167301),(1407,16980385940),(1408,16912449657),(1409,10330469431197724491796),(1410,10330613552982870114321),(1411,1085497268072390820),(1415,99136086609449551411879961),(1418,257520848017045989605989679112),(1419,99136086640987943144570948),(1421,38385793119739175386734612),(1422,14610298737421724516418),(1424,1062975419631083684),(1425,1085494519158989007),(1426,117660630114368),(1427,1157562001888608368),(1429,18135842811238431282331656),(1430,89464680070542517336350758),(1433,229252201357332),(1435,16644751446),(1436,29319845686869884097691656),(1437,1004404982089474194),(1438,864776896871931929),(1442,1585389670891225120),(1443,3449113),(1444,2629913),(1446,136903559659584),(1449,4685909879624235917343),(1450,761877),(1451,194067829268500),(1452,11363433064927097757716),(1454,10330505466592283009046),(1456,89464237222577360865640456),(1458,1030050745425346264196945485844),(1459,15369732297),(1460,9150292207624044707960),(1461,7046949003121733664788),(1463,125908846542981),(1464,99136086640987943144554504),(1465,4612194980714980483113),(1467,1139540462862303411),(1468,1802373),(1469,10330361346456203501573),(1470,12986944727639021322271),(1471,10330415389101976133654),(1472,8762315419703491873508791253598240),(1473,11806425149670160670752),(1474,10330613559580208341014),(1475,15034138720),(1476,3023129),(1477,9150454357554480742416),(1478,25994340227052891329839108),(1479,120959769223301),(1482,1117018059497611305),(1483,616566985794377865346520776836),(1484,106115690905630),(1485,8523413689382341042342),(1486,1153060609606557853),(1487,10330505465492771381255),(1488,15369576596),(1489,8560329699926145007752),(1490,1139548160517439645),(1491,7674777890300112208007),(1493,9150580475938179620984),(1494,1607818055877165076),(1495,14430101654),(1497,16980222153),(1498,9150589481488032718968),(1499,140754200355017),(1500,9335169512215611170936),(1501,12885893184),(1502,118207634505854),(1503,1679508),(1504,53199119357155448965939336),(1506,15100780692),(1507,12987016787981905797152),(1508,14899929223),(1509,121509860581509),(1512,968379483134885918),(1513,9150553421901131186296),(1514,38388006873149807557607455),(1515,1040453574142976135),(1516,277330607695589446404731625488),(1517,2271892346101135253292025345753104),(1518,136905372795105),(1519,9335137996365948010660),(1520,138553901154425),(1521,127008492937417),(1522,1802261),(1523,9335137999112780685444),(1525,1387144422915022873),(1526,16979828889),(1528,8560329692229227577479),(1529,11806488200064943775769),(1530,968382232652865668),(1533,1040457421158686884),(1534,38388006873149805678551069),(1535,122060220211335),(1536,122060220711071),(1538,14765662413),(1540,1135039063399170237),(1543,999917325649174660),(1544,111225344864159681416273961),(1545,140754200436937),(1546,139104932995273),(1547,14765236377),(1548,1085493418707771593),(1549,8560329695528098078856),(1550,11806353092076257116189),(1551,64987400661665223802036359),(1553,1035951624051941576),(1555,125907571515539),(1556,1139528916714930335),(1557,1008928926910234782),(1558,16980385988),(1559,123160269267102),(1560,32040297639337375192899590),(1561,13577884560991651110985),(1562,936859236700397701),(1563,131957436039345),(1567,9335137998564367016093),(1568,206716307120201),(1569,981897982155882520),(1571,1013429776953188487),(1574,1585320401457225760),(1576,11806208975238309601309),(1577,4360975585632683433737703993319432),(1578,12986944727637813633041),(1579,122060220710935),(1581,139104932995304),(1583,1121527164602867913),(1584,8412679160296561352741),(1585,9298059812248247607377),(1588,1008926177124515936),(1589,136905372770497),(1590,14899929235),(1592,1153060608667254963),(1593,1884281),(1594,864795044384989340),(1595,8560329705974398263431),(1599,8892371089404626256068),(1600,68916151226397051814338692),(1601,999917328065093785),(1604,16980385925),(1605,11806488200064138469401),(1606,29319919473864323226796049),(1607,15089914069593136472110),(1608,10330505479785952755729),(1609,11806353092076257017881),(1610,89464347903039054343864345),(1612,126035128889807458126962729),(1613,59847953106111429574983815),(1614,1387177408666705956),(1615,14610298723676822274079),(1616,1085497268072390852),(1617,626467786025566774630070681732),(1618,127008023060633),(1619,1135026966690889852),(1621,138553633161371),(1622,1035947774888738918),(1623,125908712800453),(1624,14020088505352482988085),(1625,14905446628856040955950),(1626,1017933926738600083),(1627,68916889267324277317238932),(1628,106115691282594),(1629,14647043593583743614985),(1630,77380587593332082768928925),(1632,8892371100950639263949),(1634,9150598490336890331256),(1635,9150598493085333971064),(1636,1139536065151467720),(1639,1085493418036633764),(1640,70126184003803232857030790),(1641,1031448024357388493),(1644,12987016787981905371153),(1647,801736952080752790),(1649,67101286662872519467475079),(1650,16711139392),(1652,9335169517714511872120),(1653,596757225156261413453569450134),(1654,279807698323500492044639010848),(1655,36574175444402937182822425),(1657,128452537793668148296753200),(1658,10330613552982870097937),(1659,6641530511650326749316),(1661,140754200338633),(1662,1085494517682479270),(1663,11806488200064071442464),(1664,9150666049822886010953),(1667,4612122919271846354961),(1670,981897982156275784),(1671,9445872513898667016349),(1673,30527775260712291088408584),(1675,8264843959344669401113),(1676,76473819441645366543745186),(1677,67101729398244386517729422),(1679,1080990367828746281),(1680,77380587593326032367927453),(1681,10330505479785952739345),(1682,14093884489946423107615),(1683,138001461330070),(1685,702645111263600673),(1686,8194407950801318875095517702299680),(1688,123616834497173789994262572),(1689,626467786025530756280291500194),(1690,124809201172684),(1691,1153060608063275196),(1692,104464745939091),(1693,1265567024185417748),(1694,30527332484806378459922440),(1695,30528070408617470642561044),(1696,1387212595857367081),(1697,16980336836),(1698,22065110055969149971275796),(1699,9150485859658302169097),(1700,1035908187637710935),(1703,18135842811238431550808072),(1704,12987079838375883300889),(1705,1139533865858891804),(1706,1031445274437066899),(1708,118207835963539),(1709,67102725648525156399890567),(1711,12987016787980898795549),(1712,12986944719391476154397),(1713,126458870620256),(1714,8560221605838170685575),(1716,13422764104),(1718,118207567437959),(1719,15089733919008555704326),(1720,126454038781976),(1721,1031448572972048548),(1722,1080973870188404841),(1725,1044949476249731207),(1726,1040435979473903751),(1727,10201391128),(1728,1085487370991116421),(1729,122406174444903459155230726),(1730,8560226109437798326437),(1731,1157564208629350464),(1732,11275132968),(1733,12885745728),(1735,1884247),(1736,15033229408),(1737,15436873824),(1738,16643981415),(1739,13422616648),(1740,30528955906382802373124125),(1741,8782540869556344792471200375971848),(1742,4685909879623765975069),(1743,279804976653756654418491842580),(1745,4686035998006323879967),(1746,257520848090801439051752808456),(1747,11806208974137992618001),(1757,1335320),(1758,1139543212379906212),(1759,1335417),(1760,80273342496889),(1761,17614238560735380225243086713983975468),(1763,1035942826683719814),(1764,9298289543114351247546),(1766,2576128492272046993798201755557932)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733395 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257c3428d310aa1 0x1d4450288231006 0xbc60f187490e9a 0x4fc65d83cf1639) (w 0x2d5c2a8413f81da 0xddc0f18147128a 0x296410f4305841a 0x4fc182874905e2)) (q (w 0x6bc31b851d0232 0x71c49883770c6a 0x24840f185ed096e 0x249443a8919123e) (w 0x9c17389291236 0xce419f829f067a 0xb0208cc33300ba 0x21d4490813f838e))) (q (q (w 0xce419f811d067a 0x6be08c833300ba 0x183a10fc13f00b9 0x2dcc10f89af14a6) (w 0x1740748339067e 0x1c4c2a8421f8666 0x1ebc5a38a330caa 0x27341bb8b830f56)) (q (w 0x87c4e289a3038e 0x3b407a81e3067e 0x261210fc33300ba 0x25cc4b68b73038e) (w 0x1dbc46b42c180ba 0xb9e2ab84c90952 0x14d42a38c1b194d 0x21a403282e7046a)))) (q (q (q (w 0x2a0c15f88e911ce 0x18344e6821b0bde 0xcfc02e81c703c6 0x17342a842358666) (w 0x1eac3d78b471466 0x2dcc1bb89c51706 0xb040f1805d046a 0x2cb211ac33f0666)) (q (w 0xc4c3c987051862 0xe3c16b847d07a6 0x78c541837306ce 0x268c2f788e900ce) (w 0xb0410f823518c2 0x47419e80270b86 0xccc02e833f053e 0x2d3210fc1af0232))) (q (q (w 0xcfc08e821f027e 0x464199805d0672 0xa7c01381af05de 0x466199805d067e) (w 0xf4c59682b104c1 0x86c3d487731706 0x21b209fc2d70bde 0x3a407781af94a6)) (q (w 0x3a407b81ae843f 0x22441ba81ae846b 0x24140d7c88516e6 0x13cc1c785c3027e) (w 0x2214199805d0232 0x21d414f8267004e 0xac6074833d067e 0x224411a821f01f1))))) (q (q (q (q (w 0xa7c013888516e6 0xccc02e833d10ea 0xcfc13382b103ba 0x2cb4022826081f3) (w 0x86c0d789050ee6 0x3e416b88850bde 0x21d414f802701d2 0xcfc199805d067a)) (q (w 0x367c436404584ce 0x2244022827f1a56 0x21d4442826716e6 0xcfc14f833d004e) (w 0x11608c833300ba 0x21424b8c2f09c9 0x289c27c83e70272 0x96451f8ba30aea))) (q (q (w 0x324a07cc60d0826 0x29bc2d38b810f5a 0xb5c0f184b700ea 0x212c09f41af8bde) (w 0x26442028a9a827f 0x233409c8c2909fa 0xdd454189cf1b3a 0x22aa10fc1e300ba)) (q (w 0x9c2e1821f027e 0xccc02e829f003e 0x78c08c84f3071e 0x6bc452413f808a) (w 0x13b445588b70a32 0x9c09f80e901e6 0xccc02e829f003e 0x1f7a09fc0450232)))) (q (q (q (w 0x2b8c5bc83a91a72 0x2ebc3b8802b06b2 0x367445e813909fa 0x226c499837501e6) (w 0xccc02e833d027e 0x11408c827f167a 0x82c4a9413f8672 0x6be27d8a3f0a9e)) (q (w 0x254c28c80f90931 0x14cc2a2820b0e52 0x24f45e88b790ac2 0x259c44f80f3035e) (w 0xcf400f813f1232 0xccc02e829f023a 0xce408c827f167a 0xdf444d40f9808a))) (q (q (w 0x7c428c8101123e 0x7c2758b7909d2 0x26445b9899c803f 0x226431c8438827f) (w 0x6be0f1813f00ea 0x6bc4ac804f12a5 0x314a027c4f3071e 0x4fc25b81af80ea)) (q (w 0x40444f413f83c6 0x13ac5bc852703e2 0x13c09f851b12ca 0x170c3588bb70bb6) (w 0xccc02e829f004e 0x47437f80450232 0x247a027c33901f2 0x2edc00f8a330b2e)))))) (q (q (q (q (q (w 0xddc31a86c1108a 0x249448c893103c6 0x11407c86ff009e 0xccc19c805d0232) (w 0xa7c08e833d004e 0x158451a8aa6803f 0x13e000805c808b 0x172207ccd9d1149)) (q (w 0x17208cc37501e6 0x22a209fc2d7141a 0x220c0ea821f84fe 0x2a944d0833912ae) (w 0x87a11ac33f0666 0x268411a813f06ea 0x255c5b989bf154a 0xcfc199833900ba))) (q (q (w 0xa7c00f89b31246 0x7e013833d023a 0x135c0d9802d011d 0x31a425f80a18142) (w 0x56c67584fb0ee2 0xb0c11d81390412 0x325412e885f1196 0x1ea43b98da717e6)) (q (w 0x10942fa8075120a 0x220c128821b11ee 0x14841bb89c1067e 0x26cc62d867d0d62) (w 0x47600f8607004e 0x146462f86890ae9 0x181c358811d131e 0x4765c388f7003e)))) (q (q (q (w 0x47608e833912ad 0x7ac08e833d1245 0x4fe0e68b1a823b 0x7c3038bdd0239) (w 0x6ce2b08594823b 0x33fc10386310a15 0x1d40f18a9901fe 0x474015825e843f)) (q (w 0xddc4828748846b 0x9fe5cf870684bf 0xa7e03a85f516c2 0x2de2158c641003d) (w 0x10642eb42bf9796 0x40401a42c18cda 0x353a173c2bf0fe2 0xbbe44f8b3d0706))) (q (q (w 0xb9c57786a71699 0x256410d82ef084a 0x1d4199805d004e 0xac437986e512ca) (w 0xb02173c11d003e 0xb9c3538b4d046a 0x2462173c01f0c0e 0xac437982e7067a)) (q (w 0x8d42eb42e7803e 0x9643f887b70d12 0x1bcc3038413144e 0x254c592801f0562) (w 0x7c15886f305ce 0x1a2404d426784ce 0x282c42d851b0fda 0xcac6d386c3060e))))) (q (q (q (q (w 0x1c841d487a9108e 0x3a418a8ae314b2 0x82468684bf0c9e 0x86c463813919d6) (w 0x247c2c08da306ee 0xcf411a8aef00ba 0x263447781e30666 0x181c013887f1322)) (q (w 0x99c158811d003e 0x1f0c438829e8137 0xb9e10d87490ee6 0x1f2451987ad043d) (w 0x97c14f87790e0a 0x29644028c9d07be 0x2cac07680f505ce 0x1d40f185f50436))) (q (q (w 0x147429b421f86ee 0x3a4573865715c6 0x12fc2a7828908ba 0x2ebc27d8ceb0602) (w 0x233409c82350412 0xddc10f897311f6 0x170c000805d1b46 0xe3c00f8607004e)) (q (w 0xa7e08e826703c6 0x226c064810d07c9 0x13f425f854f0cea 0x22f409c820909f6) (w 0x2bbc02e82c11b46 0xa7c46e8333046a 0x47400f8607004e 0xbcc050429f84ce)))) (q (q (q (w 0x13ec62184bf10a2 0x4e41048ceb03ca 0x368c482886f0f52 0x2b5411a8a8b0582) (w 0x36ec442887515de 0x4743038027053e 0x28604d8267003e 0x2204490821f009d)) (q (w 0x9c2e180a11346 0x26c1c78267023a 0x1fd204dc33d067e 0xb0415f80350202) (w 0x344c45a823515de 0x181c000807500ba 0xcfc4488027139a 0xac4372899d135e))) (q (q (w 0x26c484811d003e 0x99c00f82b10dca 0xcfc44040018d4e 0x24fc28c84e68137) (w 0xcfc279841315de 0x28da050c01f067a 0x105c3d9885d05aa 0x1e1434d8d7d0752)) (q (w 0x229c06488af102e 0x368c1bb88c90d9e 0x268c04d892118c2 0x1b9408e8027135e) (w 0xccc02e82670562 0x28400f8607067a 0xde2000c6a70002 0x17407480750436))))))) (q (q (q (q (q (q (w 0xcf419980351266 0x19f459380a1133e 0x259c0f18027139e 0x7c15886f30002) (w 0xac69c409b823a 0x10f440083a9022a 0x13742ab89c7028e 0xae443587a90e92)) (q (w 0x86c595806500de 0x78c1bb8171133e 0xcf449986f312ce 0x1744f4867d164e) (w 0x26c4d886070666 0x9c4e7811d1312 0xae000801f0562 0xca450080c11001))) (q (q (w 0x1fe467e87eb049a 0x2efc29a8905072e 0x9c4e7811d09d6 0x1741bb833d1266) (w 0x259c33e8b270666 0x7c15886f30002 0xac07480f3116e 0x1741bb8171133e)) (q (w 0x2c9c19e89330666 0x262401389cf0cfa 0x1bcc4b381e313d2 0x404d89b1023a) (w 0x1612015c01f0562 0x1fe442381470006 0x241439087a90e92 0xddc29380f30472)))) (q (q (q (w 0xb9a001c21b03c6 0x52c595890501b2 0x22bc4cf807504be 0x24cc10d8003116e) (w 0x78c015833d003a 0x9c4e7811d0b86 0xccc02e837713d2 0x44b3867d164e)) (q (w 0xe00f82b10de6 0x4001833f1125 0xe151865a8003 0x1b1200fc3030e29) (w 0xd0402e402794e6 0x26e15f80348057 0x2860078bcb0d6d 0x20f2060c2db1919))) (q (q (w 0x366529847f021a 0x23e208ec775132d 0x13ea0b8c4fb0256 0x112092c171024a) (w 0x14143c1404583a2 0xa6405241718b12 0x1f3a052c0d3019a 0x172069c019002a)) (q (w 0x5f42c2410f821e 0x7463338a2a82fb 0x796299854501a5 0x336210fc4cd01a5) (w 0x1b0211accf513f6 0xb0c489425f94e6 0x3cc1c1825e84cf 0xa666cb899284bf))))) (q (q (q (q (w 0x15b44d1429f8002 0x35fc44342a3919a 0xae66c5895a8563 0x14f440742bf8002) (w 0xfd46c28cce8587 0x95c27542d5899e 0x249a12bc6b30a66 0xb3a16dc0011b12)) (q (w 0x13a2167c53308a6 0xbbe0f282e7995e 0x6a2178c10d0d6d 0xbce2a3809f00b2) (w 0xb6c497869f1265 0xc062068c1e85b7 0x2dbc1ff8263196d 0x79c5e5809709de))) (q (q (w 0xc0e3e9846284c7 0x1bba182c44700b9 0x61c0df432189a6 0x192c40441878382) (w 0xc96376839a8383 0xca60ea80f30515 0xcce1a184b3085d 0x1c421a0c31d04d5)) (q (w 0xc7c02e4343967a 0x44e1858112863f 0x172081c10300b9 0x44402e431b8636) (w 0xc7618e805c8223 0x172198c33100b9 0xc6402e4317862e 0x8ae115805c8633)))) (q (q (q (w 0x172117c22f00b9 0xc2c1a642318462 0x8ce1858232869b 0x1721accaab00b9) (w 0x28c02e43618722 0xde650d805c8147 0x328a1bec30b18e9 0x185c02e43858616)) (q (w 0x71e18581c68723 0xd521cac30b0a95 0xc2c5cb43558616 0xb7e18582de872f) (w 0x33da1cdc30b1549 0xc2c52e43a18616 0xef63e2805c8773 0x2f21e2c30b1901))) (q (q (w 0x1402e40bd8616 0xf3e185846a800b 0x1720a9c30b02a5 0x7c02e430b89be) (w 0x1761a0805c803f 0x180c1c2859f07f5 0xc521a0cbfb0b3e 0x4bc40b4217842e)) (q (w 0x714460412f826a 0xfae0008814826b 0xfd629a854701a5 0x26c21fdc0750e11) (w 0x30d44c143eb87d6 0x241c4d6440780f6 0x105e5448b828813 0x19aa10fc4c1043d)))))) (q (q (q (q (q (w 0x11c448e441f8ad6 0x2e3c5b4442f8a1a 0x235409f888e887b 0x290c099444793ea) (w 0x15a43fb4133802e 0x9645bc88f91002 0x19f406941338266 0x2de41d0445b88b6)) (q (w 0x11ae49d896088c7 0x14e4296816d01a5 0x1a8422d447d8266 0x11f42b4816d0cd6) (w 0x4ce099852d0a72 0x20246448be71859 0x26e44d7416d8266 0x255a22dc9bf11ae))) (q (q (w 0x4120447d8266 0x219c5c58bc08483 0x33a42ce427984f2 0x142c1034499955e) (w 0x26940008b36840f 0x8ac2e0449b8d4a 0x360421f44b38c36 0xfac4d644c18c2a)) (q (w 0x13360828ba08993 0x9a26ac27313a1 0x77420b40278a4e 0x136e238854c882f) (w 0x72c2ad8a390e95 0x149c1c1812311aa 0x105e1c184168247 0x1a0a26fc3831665)))) (q (q (q (w 0x27d432f85590f32 0x219c45981db05b2 0x24bc4de89ed13ae 0x2e9c06944e78992) (w 0xfdc1488539188e 0x309c47c807d16ce 0x16c01944f587ae 0x180c5f844f7886e)) (q (w 0x79428684da8a27 0x105418084ff086e 0x9cc095c07d0256 0x23e427a807d0a26) (w 0x13345b383d7184e 0xd2c4e8430187ee 0x309c47c807d0a26 0x145e18083f707ae))) (q (q (w 0x137c0e5855b1475 0x26f445989f311aa 0x53c0dc833f0397 0x143428884c901d2) (w 0x17c02d81e501a6 0x146c5d08359092a 0x309c47c84f50256 0xc041fb84cd07ae)) (q (w 0x17e5b384710952 0x258c0fd8ce30395 0x27cc28884170246 0x79427280d3085e) (w 0x26f423884a90a36 0x48e49788b313da 0x186409184c509cd 0x12a402f843b0bb6))))) (q (q (q (q (w 0x146c5d080e906b2 0xc04264807d0a26 0x309c47c84f50256 0xfdc2668b6707ae) (w 0x76c2c5405f8a2e 0x137c43387f9097a 0x146c07481ed09ee 0x7ec27b412380fa)) (q (w 0x48c0e584bd10ce 0x7944f9841712c6 0x26f44f688b3125e 0x10fc21b86190822) (w 0xc04264851700be 0x23e403e84f50256 0x13341fb8359184e 0x146c5d080e907ae))) (q (q (w 0x1f41f2405f96ce 0xe5a091c43f086a 0x260c1f3843b0116 0xd64613868107ca) (w 0x17c30a83d707ee 0x105419f84088257 0x4ac03e85130876 0x4ae02f83f70c2a)) (q (w 0x144c21d841504e5 0x4ac02f861500fa 0x22c1c2407d87ee 0x11641f3843b0a9a) (w 0x11c426c807d07ca 0xf5c02f86150246 0x309c1ac84cd16ce 0xbfa02fc3f70d02)))) (q (q (q (w 0x1f62a68d350c8a 0x229c4d78a791101 0x219c2ac8d068247 0x304c4fa89f31166) (w 0x2c82095c4dd0d16 0x26f2095c12b04d2 0x1364264812b067a 0x13fc34e859f04e6)) (q (w 0x44c04683a101c2 0x14cc2878ba1005a 0x1374261807d0a1a 0x10ec21a847109b2) (w 0x4ae30a805f07ee 0x143c5d086d1140d 0x108c57487970a9a 0x1a84456414f921e))) (q (q (w 0x29e435088868397 0x350c03e41db80be 0x306430a83f71766 0x72c0ed8be103db) (w 0x9ca0e5c5790826 0x72c09186451942 0x4ac02f83f70d46 0x72e29d8acc8247)) (q (w 0x48c0e5814f0255 0xe1c2078272829f 0x14e4351829107ee 0xb45d0414f829e) (w 0x104c35089b48397 0x4ac091814f0266 0x27cc12f88b28247 0x18cc34586b1111e)))))))) (q (q (q (q (q (q (q (w 0xb401c843f0b82 0x2e8430a805f07ee 0x53e5d0868102fe 0x185442682d50465) (w 0x333c21f802f199e 0x53c286854d09b6 0xfdc099841303da 0xbe091812b0c2a)) (q (w 0x48e017812314a9 0x243c32286e50d19 0x108c218849f0ad2 0xbc091800119a2) (w 0xbe30a83f70256 0x17c01781531741 0x24da017c3f709d2 0x232091c0150986))) (q (q (w 0x10d454f84dd04d2 0x4041f283e70876 0x48c02f86811742 0xbc5b385470a6a) (w 0x1302046c3f70c2a 0x2d9c29a808d0396 0x2e82017c3f7005e 0x1f2046c02f021e)) (q (w 0x115421a84e909b2 0x185434083e508a2 0x2341fb802f077a 0x48c2678d7a80fb) (w 0xbc1bc83f700fa 0x167c26a407d8c2a 0x1a041bc84591792 0xbc274850d077a)))) (q (q (q (w 0x1702046c07d07ee 0x234358868b063a 0x1a041bc84591af6 0xbc03e8ba1077a) (w 0x10ea046c3f70c2a 0x1a72091c41517fe 0x143c0468a9f0632 0xbc03e8ba109d2)) (q (w 0x229a017c61507ee 0x134437d407d8d46 0x14f4386832301a6 0x22cc43388d50522) (w 0x7540ef81cd137a 0x223c017896303c6 0x80a046c1c300be 0x260c6bd89f50c06))) (q (q (w 0xfdc10882c30257 0xbc4de8291043e 0x2140198ba0829f 0xbc148821f0386) (w 0x26f45b3866b0166 0x71446a81d310ce 0x17c447814f1166 0x23e438e8ba08067)) (q (w 0x2cc01980a500f6 0x2d9c29c866b198e 0x7140e988d510ce 0xa4410f814f1166) (w 0x17c447802f137a 0x4045d040338386 0x12742038436814b 0x13140598465037a))))) (q (q (q (q (w 0x53c1fa84e8829f 0xbc1fb8681014a 0x784433808d0386 0x75c45981cf11aa) (w 0xce02f888f0066 0x21403d80a511f1 0x8d403f408d805e 0x2945d080e9021a)) (q (w 0x27b428d853d137a 0x219c02f888f005e 0x53e25e876e80ff 0x35541fb810d0255) (w 0x1fc278808d00fe 0x26b203fc08d07ee 0x4344c18123029e 0x26f40528ba101d2))) (q (q (w 0x1fc10f84970866 0xbc4f683f711aa 0x234433805f111e 0x634274407f88ae) (w 0x2961fb84970372 0x129c0c382bd0ced 0x26f425e87528247 0x180c091854f0ade)) (q (w 0xbc4f683f7086a 0x3a4019805f111e 0x4344c18411016e 0x2dc02880a50202) (w 0x194080810d1306 0x2e8403f808d10ce 0x1fc1fa8b6680ff 0x6545b3407f805e)))) (q (q (q (w 0xdb203fc07f1742 0x71c483408d8592 0x1d2426f89f3014b 0x3cc0328033029a) (w 0x17c447807f1166 0x48e197892e816f 0xd14062817719b1 0x1ebc5a387311466)) (q (w 0x12f416b87ab0f5a 0x5d43998cd88257 0x3120a7c4bd02f2 0x8d43a6817b0e62) (w 0x4ac169814f029a 0x3ea062c2d7097a 0x47c51980fb9abe 0x98439580f10ef2))) (q (q (w 0x144eb85e511d2 0x27844c0801f042a 0x35c4b182d7111e 0x53432a80fa81e3) (w 0x1ebc5a38a3316f6 0x3c41b28b830f56 0x21403d898301ae 0x258c09180c510ce)) (q (w 0x19401989e11302 0x17c447807f1166 0x1ee05b802f13da 0x1ee03d80b70659) (w 0x2e8406e8a3f13a1 0x23e203fc07b135a 0x2e84016807f04b2 0x1ee017807b135a)))))) (q (q (q (q (q (w 0x1ec4de813314a9 0xde408188f880f7 0x1ba203fc02f1742 0x2164eb859f0c06) (w 0x1fa05bc603120d 0x1844c1407f84b2 0xc7c00f805d0222 0x11ec32c8c090536)) (q (w 0x1866b2898280bb 0xedc18f801f0222 0x1a6c02e801f8daa 0x186c11584b31ae6) (w 0x17603d802f07ee 0x22cc561832d12c5 0x27cc604831f021e 0xbc4f683f7003e))) (q (q (w 0x146c03d805f111e 0x11ec319805d125e 0xedc1de8060803f 0x7c118822f0cb2) (w 0x11ec03d802f07ee 0x1a6c18b8a9e803f 0x170418e8ba080bb 0x2dc1fb805d003e)) (q (w 0x7c03f89ac803f 0x1a94042401f96ce 0x2d9c01783f713ea 0x1a0c5c4814280bb) (w 0x197c03782d9022a 0x275c497886709fe 0x186c25484c5092e 0x10ec21b85db0c06)))) (q (q (q (w 0x3a41db840d13ea 0x27b41fb8ba116ce 0xcc02f888f005e 0x26b2019c05d00f6) (w 0x7c02e8033014a 0x96a00fc05f111e 0xa3c42440338566 0x1f6a02ec37707aa)) (q (w 0x4dc20d40618a8e 0x1ab43b6825480f7 0xe740fa8a4e80ff 0x12dc51540858a92) (w 0x1ac430988ec814b 0x29205bc6e5182a 0x461140c583c6 0x12141bb830281bb))) (q (q (w 0x24740008cac81e3 0x43e2b3891c81f7 0x14ec27488e31991 0x48e19d82da823f) (w 0x31dc16d412b85ae 0x67a0a7c5db0bea 0x15245d2815f054a 0x1c3c07f415f8d6a)) (q (w 0x434131417580d6 0x4ec1248cde82ef 0x5ee34f888e82f3 0x10da0c3c0011ae1) (w 0x63624b83f9095a 0x2e320bdc17b1125 0x33cc3a64195809a 0x2a6c41d814d0b8a))))) (q (q (q (q (w 0x78c16b85e500ea 0x6f66c084368373 0x1b0a0e3c01f1395 0x334c07d41cb950e) (w 0x86c54a891281f7 0x76e52684fc83a7 0x77e2b9857118d1 0x10545d982570305)) (q (w 0xeb4166878683db 0x33fc64783d107aa 0x27d405289ec83f7 0x178c2fb89d6814b) (w 0x7540e4886e8423 0x87c084886c843f 0x87e20c80d28213 0x2a3446581cd1105))) (q (q (w 0x8be09681390457 0x8c66958d171105 0x2a5c19881cd046d 0x23540e6888e846b) (w 0x9560c388928493 0x95e45981d5111d 0x8c40ea89b900f9 0x8dc19881eb04ae)) (q (w 0x1f60f5833104ae 0x5ee19881eb02f5 0x276a03ec30500f9 0x27dc4f889cf0b52) (w 0x1f455b89bc83ab 0x1f60bd81e303d6 0x7ac03e82350491 0x4cc4cf407d8662)))) (q (q (q (w 0xf844b4417b9382 0x8d6000877e8463 0x97e47c882d0921 0xf8c35d82350921) (w 0xee418d42358266 0x2bfc2f381930d92 0x8d448886eb023e 0x23e4099825f0806)) (q (w 0xf8c48a891707c6 0x8d66df83e2823f 0x210c472820f0395 0x202c0aa83390e42) (w 0xb6c0278ad30436 0x47c41483e9067a 0x2434000881b0fca 0x99a08fc3e3046a))) (q (q (w 0x241403a86910ee6 0xd9418d82db0cf6 0xd4471861f089e 0x1fb4201837f1032) (w 0x244460a86e518b6 0x1f9413e88f9023e 0xf8c11a890d0002 0x1a8c08fc3e31b76)) (q (w 0x72e0008d4882ab 0x47c1f18155121a 0xa0c6e4852e823f 0x72c40b41558002) (w 0x2f7c34081550397 0x47c30983e70912 0x260a08fc8f907c6 0x1fda08fc11f046a))))))) (q (q (q (q (q (q (w 0x23cc40088ff0002 0x83e02782da82ab 0x1fd408f854909d1 0x97e08f84ec846b) (w 0x8d412f81130055 0x115409e8dc1123a 0xae0aa845108b2 0x8d635186e1102d)) (q (w 0xac62183491306 0x554228845908aa 0x97e0aa86e08057 0x1a8c48e834b016d) (w 0x115447c825f102e 0x1fd40aa845108b2 0x13a42a48112816f 0x187c107825f89da))) (q (q (w 0x83e37286b10c26 0x13c4608a2f1a19 0x2d1427f426383c6 0xd0c41981151466) (w 0x12a43a942678d5a 0x2f8c21a80650a9e 0x17c46568d0d0b7e 0x1f9413385db0bbe)) (q (w 0x146c13182db0722 0xf9c27684e901d2 0x114422c845507ca 0x2094107898303c6) (w 0x20a447c8155016e 0xc2c01587f1185a 0x277c40b87f5023e 0x3cc00d84ee8057)))) (q (q (q (w 0x97c015415581d2 0xae3fa811f016e 0x10ba05bc139025d 0x15b40ef412f892e) (w 0x28608680a083bf 0xaaa107c44f1981 0x189c31542638bea 0x9a63408d3284cf)) (q (w 0x6a20c8c6270321 0x1e3c0c741a983ce 0x30625e80c0831f 0x2f2139c1e705e5) (w 0x6840d140bd8266 0x68e1a582da8343 0xb6a13ec61f05b5 0xbb416d428385d6))) (q (q (w 0x89e11382da851f 0xb6a148c2f505b5 0x182c16d429b8c0a 0xaf630882da8557) (w 0xb6a161c33d05b5 0xcd416d42d5868e 0xbae17b82da85b3 0xb6a171c2e305b5)) (q (w 0x22c16d42e185c2 0x20e04182da8117 0xb6a03cc07905b5 0x90c16d42ed865e) (w 0x91e12382da8487 0xb6a122c24505b5 0x8b416d42298452 0x21e04382da845b))))) (q (q (q (q (w 0x93a135c26b05b5 0x944119424f84a2 0xb6e12886248467 0x23a179c2510c41) (w 0x9441a6408f84a2 0xbd628e8b7c84a3 0x16e42de82a10465 0x4f46dd82348543)) (q (w 0x8d419f8982846b 0xbde30982a0846b 0x118446283e51581 0xddc0158a9317aa) (w 0x200437987f103c6 0x13a428d802b0d62 0x13b408988db1052 0x23e411a8825023e))) (q (q (w 0x1aa419c87f085ff 0xbfc30e87ed00ea 0xb0c17b87e50436 0x3a408988db1052) (w 0x47c47c802b09da 0xae11a882507ce 0x244c64e804b0355 0x1d410d82fb04c6)) (q (w 0x9741468bd88097 0xac248411f84c2 0x205c16581cb0357 0xadc41a41ab8356) (w 0x6ac0f589828397 0x9aa130cdc10357 0xbac135c2450556 0xb2e3248b06851b)))) (q (q (q (w 0x264141808301a9 0x259460a895285ef 0x343a17fc46b0672 0xa1a180c6b3073a) (w 0x292a171c28f05c6 0xddc22343039b0e 0x15ac087430b93e6 0x294c12c843c821f)) (q (w 0x368c4f983178a92 0x113c13882f08633 0x191c1fe85c084e3 0xc76172836a8637) (w 0x88a18fc0c904c2 0x9044ad40238046 0xc4e07683128447 0x39a191cbcb171d))) (q (q (w 0x8b436640e782c6 0x1e6a0b1c29b0b3e 0x54c210422d857a 0x13b2197c44f177e) (w 0x31c40bc43358802 0x11dc0a985771a42 0xd45d7840308ea 0x2409d8bc904be)) (q (w 0x20e462d86130022 0x4340d540118dca 0x12b212fca5308fe 0x1446b6433b8062) (w 0xcf60008d9280a3 0xb2446882b315b1 0xd0e3dc83f08567 0x60a1a2c0790fcd)))))) (q (q (q (q (q (w 0x13ac0d588b9196a 0x1aac47b82591766 0x27921a3c0010b42 0x93c195434b892a) (w 0xd3601b81a0849f 0x49a1acc4970a01 0x131a093c2ab0486 0x188c171436b8ad6)) (q (w 0x8ca171c68d0d22 0x3c130403d807a 0x2efa007c019002a 0x3a00ac3070226) (w 0x2abc00740198bce 0x7ce0f988270426 0x6655782850031 0x287a109c2290595))) (q (q (w 0x2652119c4810e1e 0x12bc40e42cb9866 0xa9c23984e086db 0x35604e80d50176) (w 0x91c03c81371935 0x2a40114137883a 0x327c3b1830f0622 0xddc0e6805d0e06)) (q (w 0x20d439087b10bee 0x8e620882b140a 0x1c2c389863d1639 0x52c388806701da) (w 0xdb441a875100d6 0x1ab44198a3305ea 0x148c5e340678bf2 0xbd42168066848f)))) (q (q (q (w 0x20d43a8806b06da 0x1ab44198a33048e 0x10b2033c1cf0bf2 0x1d445ae84bb15ee) (w 0x28cc0e782f5106a 0x20d403a8afd1066 0x1c43c54247839e 0x1e404188f8854f)) (q (w 0x1c4408b8232861f 0x20d439087b10516 0x53408d806d0d5a 0x1ab441a87510e22) (w 0x98404f83448467 0x79c1b6c177001e 0x34009826086f3 0x38c210400d802e))) (q (q (w 0xfa4530401384ea 0x101420e8b1704c2 0x25ba00bc93d0a02 0x1ab44198a3302e2) (w 0x1d453788c081c7 0xdfe189804a82e3 0x13ba11ac1070469 0x3d43974385995e)) (q (w 0x1e2416e8d231922 0xf5402e8c9f0756 0xebc3d88751140a 0x1ab438188351056) (w 0x299a02ec1cd06ee 0xddc3c842dd8a9e 0xe462098c7e870f 0x21ba1cbc7bf008d))))) (q (q (q (q (w 0x15cc21343ab8272 0x19443298acf01a6 0x15cc68d40d3801a 0x4e426580b30a82) (w 0x11321d7c00d03ce 0x154c258857f03f6 0x1994164873883f7 0x157433180c48593)) (q (w 0xeae09683aa818b 0xa2e3d887210515 0xbf21dec0d704c1 0x14021ebc00d0e02) (w 0x56c20c8d470746 0x266c5678bb5123a 0x4e41448cea8747 0x2d4c1e888d513c6))) (q (q (w 0x742144c00d13c2 0xa241b98c8f13c6 0x275c15581d1848a 0x162440187b10d4a) (w 0x157425587ef0fba 0x26044f087830a56 0xbac1d783788513 0x12e415443798192)) (q (w 0xaa64cd88671a8e 0x1ad433783c71a4d 0x9c44fc868f1452 0xb0448e864b09ae) (w 0x1a944eb82ab048a 0xbac1bc88d516a6 0x78c28185530552 0x2fb444783c913ea)))) (q (q (q (w 0x96e157825a85d7 0x114515837306ce 0x23542b083b316a6 0x36544eb83a3078f) (w 0x110422e84670962 0x1aec4cd82eb0512 0x2fb444781e302de 0xa2628d89f50cfa)) (q (w 0x1ec435281d113ad 0x1fbc3ee85891006 0x1e0c295855d0956 0xf1a0e8c98113c2) (w 0x914160891d159e 0x11742588d9513ae 0x266c4fa867d0882 0x78c18b82890bb6))) (q (q (w 0x349a175cbed111e 0x2d4c4fc8d1910aa 0x344fa83c9034a 0x53c34b8872878f) (w 0x324675826104ee 0x28a44e583c711aa 0x24743258271041e 0x36544eb82450582)) (q (w 0x176c17581d10a06 0x27d418b899b0512 0x223c0f1816f0d76 0x32ca0a7c00d17da) (w 0x19945a98aa9072e 0x313405288d50ff6 0x2784279854f176a 0x29622e89ed096e))))))))) (q (q (q (q (q (q (q (q (w 0x1fec3df8aa9008d 0x15845a98d511a5a 0x30020e8c4b703c6 0x2354567821f843e) (w 0x117423380a503a2 0x5bc27980c50f06 0x266c0f1898113c2 0x223c4f682030b86)) (q (w 0xaa2052c6bb17da 0x1e0c130855d026e 0x1aec28d845d04e2 0x223c4c089e102de) (w 0x2ed410f40c597da 0x235456780c9018a 0x78c10180a50766 0x27d40a78bed111e))) (q (q (w 0x18c2528576814b 0x107409b8079002e 0x13bc44e810d0276 0x1efc023824507d2) (w 0x275c3d88aa904da 0xaa435288030ff6 0x112428185530b12 0x13cc4cd84b7014a)) (q (w 0x78c4f085790a36 0x53c4f68bed111e 0x2274275404793ea 0x90c2ea841d00c7) (w 0x3404108859f07ae 0xc5c4cd80470bb6 0xf2428d814f13da 0x9f435840478af2)))) (q (q (q (w 0x3160008876814b 0xb0c023414f93e2 0x267c5b389ce808f 0x7464ed85e30bba) (w 0x87e1228b6b0f3d 0x7b65da81ed06d1 0x80a121c72117d5 0x87c444427d8fae)) (q (w 0x367446a81dd06ea 0x87c5d981ec843f 0x48c089815301c2 0x2de42758bd301d2) (w 0x22cc4fa8d9d11aa 0x71c4cd40e1801a 0x71e4eb82110bba 0x7b607e87d70355))) (q (q (w 0x386023851b01c1 0x84600785a11969 0x2a145d78bb316ce 0x87e1d081530226) (w 0x42758b790346 0x11e28d804701c2 0x13ba070cc17111d 0x135c6a3875301d2)) (q (w 0x193c34a84a908de 0x13ba0d1c54f176a 0x434113826b0062 0xa3c0d18bd70356) (w 0x914064813919d6 0x80c15580e103c6 0x68e0068da311aa 0x2e3c12c80c90355))))) (q (q (q (q (w 0x368c37e88d50346 0x15e41e4851b13ea 0x11c4f985271166 0xbae178891c8513) (w 0xddc1b4cb5313e9 0x219c09b81aa872f 0x153c5da80c105e2 0x106417582608183)) (q (w 0x3046008bd70216 0x91409c80c91a4e 0x8a414d85ba8183 0x18cc31a89cb0b3e) (w 0x3041d483c30a12 0x23544fa8203001a 0xddc07081e3072e 0x149c459828913da))) (q (q (w 0xb0c023851b13e6 0x2c8c107891c808f 0xbec5b789ca8183 0x2e340208b9f0356) (w 0x2d740a680e901da 0x13cc55e8b4700d6 0x81a085c0751302 0xf5407f8cff059a)) (q (w 0x42c3d587fb069e 0x27d46d188d50192 0x26044f0837703c6 0x76a07fc0e11336) (w 0xda446a8bd30192 0xddc45980ff171e 0x2eb456940ff801a 0x78c6a241378436)))) (q (q (q (w 0xddc27580e90532 0x149c29180ff0002 0x9820edc51b008e 0x368c45b810104b2) (w 0x1e742b8800e840f 0x2de41f982070fb2 0x424684e909d6 0x148c07f81db001a)) (q (w 0x76e28d80470a4e 0x81e4568105110d 0x83e44281051155 0xe9a114c45f1125) (w 0x41444a42898ae6 0x8a46d1828910de 0x3a41038137041e 0x123427484eb07d2))) (q (q (w 0x76c006800106ee 0x146c293852301fe 0x29bc40140ff808e 0x1f741b8804483b7) (w 0x83e3c1852b0956 0x28ac02285fb04b5 0x110423384b10886 0x34dc2e842998766)) (q (w 0x17a214dc70105b6 0xce1d988130066 0x1dec3af80491481 0x3494166c769109e) (w 0xcc162825b0e36 0x17d410d829b0cfa 0x78c4f085791396 0x266c03a83c913ae)))))) (q (q (q (q (q (w 0xd9c1b983650766 0xbf214dc9f516a6 0x167c38085d90496 0x15e41e4829b0182) (w 0x128c20c800d13ae 0x112428185070aee 0xdcc1b38299041e 0x27842bc81a516a6)) (q (w 0x275c45981e31302 0x3fc4f9854f13ea 0x11c4cd80750a36 0x3a43f0819c8537) (w 0x2cac0f3809f09ae 0x272c2fa821b0552 0x78c01289ed0182 0x34567899b00ea))) (q (q (w 0x272c06089ec804b 0x13f216dc5f50bf6 0x67c274877d0076 0xaa40f3809f00c2) (w 0x2f4c012836505b6 0x23545678bb504e2 0x22cc0f1899b0536 0x3fc4f9854f13ae)) (q (w 0xc5c006851b008e 0x9645980ff13e6 0xee16b84b70089 0x1c6c692821b0599) (w 0x304162825b1396 0xb6c01d89ed0066 0x83c22485030a0e 0xecc1b983670532)))) (q (q (q (w 0x3fc4fa856116a6 0x1d40f1898113c2 0x275c0128be31336 0x366c3e54033808e) (w 0x12dc27783e91116 0x78c4f6889d05ae 0x5dc607403b80ea 0xec0f182a902b6)) (q (w 0x266c5eb8acf05b6 0xe8a022c00d17c6 0x15743c1845d08ce 0xec02285530af6) (w 0x2b3c5eb82db13ea 0x2f8c4cd803311aa 0x11c28d89d7004a 0x27cc0f1898113c2))) (q (q (w 0x5d2012c8b301fe 0x92019c7b10ea2 0x2e0c4f640259b2a 0x272c3a78dbd0f5e) (w 0x2cac689814d042a 0xdd40f1899b00ea 0x118c51f403b81e6 0x5bc09e803b09d6)) (q (w 0x11c28d802513a2 0x190a012c0ff13e6 0x2d643428c110cc2 0x1ea43d68a591046) (w 0xdd416b84b71706 0x299201dc5eb03ba 0x27d46ce88d50512 0xdd41f481371396))))) (q (q (q (q (w 0x275c4f98bed1166 0x2de427480e903da 0x3fc023851b09d6 0x233a012c025111e) (w 0x276c4e18d9d0512 0x81c1ba81dd141a 0x13ac2a780e90cae 0xb5c000848d09d2)) (q (w 0x146c4c9800d096e 0x9400089d5008e 0x18612c80d8808b 0x270c0308d991159) (w 0x44ea82d716ce 0x11c28d804500c3 0x9400080ff13b2 0xcfc0088a84808b))) (q (q (w 0x184c2018c2f0272 0x12342748b790d62 0x340008c150dca 0x15e428d89d9008a) (w 0x116012800101fe 0x2d9c0adc487139d 0xfa411481b9133e 0x5bc27484eb13e2)) (q (w 0x26720bac51b0d4a 0x2a0c4e6803b07ee 0x13a4292851f03ba 0x26144f788b511ce) (w 0x87a01dc1750a36 0x42758b79067e 0x2d540ba803b0a36 0x11401280ff008e)))) (q (q (q (w 0x3a4309815a8077 0x13a427586b107d2 0x16e20adc67d164e 0xaec34b8bdf007a) (w 0x3054008825e807b 0x1a940ad4175801a 0x3fc01280450076 0x87a012c51b008e)) (q (w 0xee00084eb16f2 0x1b9430986450079 0x640c9816c807b 0x4da022c9b315fe) (w 0xfa420180e90a86 0x305427484eb16f2 0x1b946908277007a 0x9dc01e8045001a))) (q (q (w 0xf600686e51a42 0x292023c46d1369 0x402386e5007a 0xbbc24e81b4807b) (w 0x435882f30b6a 0x8ac3f488ca814b 0x26ec14482d70cbe 0x3fe2a786e71366)) (q (w 0x2de40998b67068d 0x1b9c07f89c082b7 0x13ac44e815b014a 0x4023848d09d2) (w 0x2f46c840a5801a 0x29400080470b46 0x146c01e82c3182e 0xa24465403d804a))))))) (q (q (q (q (q (q (w 0xddc44189b3027e 0xa8c09f8884808f 0xddc2798047105a 0x270441689ce808f) (w 0x1cc4314047808e 0x1c144c985db03ee 0x15a45ee86f10032 0x4dc18a89b50f26)) (q (w 0xfa407480470436 0x424684e909d6 0x305c161800d06ee 0x221c09f88ce808f) (w 0x202a039c3770d4a 0x32bc03981d5052e 0xcf42b585670ada 0x13a427583e901d2))) (q (q (w 0x340b48001091a 0x305c023c169008e 0xf6012851b007a 0xc3c130803901a9) (w 0x6740cf834502ba 0xa0c1d2827703ce 0x84201cc00d013a 0x2a145d78b6707e6)) (q (w 0x2de40a983a10226 0x1ce00084e909d6 0xf601e809d8a36 0xf2052cbe515c5) (w 0x64c00c403d867e 0x2f657f816d0dd6 0x26f4644847f03e2 0x27d41018025007a)))) (q (q (q (w 0xecc05240d5807a 0x146c4dc88d50492 0x9401e89bd06ee 0x27d401e80d513e6) (w 0x1e413040a5807a 0x1664269810e80f3 0x29206ac6eb0932 0xd52052c51b182e)) (q (w 0x4fc46a40ff90aa 0x3cc1ba856d13ea 0x26f209bc8b3111e 0x4fe01e80251372) (w 0xc840b3836b001d 0x4fc18541538dd6 0x56e63683b8827f 0x56a0c9c46309d5))) (q (q (w 0x26f40528137826e 0x3cc09f803d004a 0xf405288b3111e 0x1ad433d82e2827f) (w 0x3224173819703da 0x15ac375813315fe 0x192c06a85910ace 0xdf40068153021e)) (q (w 0xf240a9810f0382 0x35413e87d081ab 0x4fc052851b01ab 0x56e012803d137a) (w 0x12437184930409 0x1e9c3ae8a13035a 0x314407780f702e6 0x23540e483b315c6))))) (q (q (q (q (w 0x944de854f0ada 0x4fc09e837513c2 0x22cc0ad89f30a52 0x4fc532803d014a) (w 0x261c09583cc804b 0xecc35280fb1396 0x159c2b688d50392 0x1264f683750ad6)) (q (w 0x9601e802513e9 0x1dec3908a050095 0x200c3fc80f501da 0x12e44bf87530e82) (w 0xce400087d4807b 0x82a052c0250097 0x332077c561039e 0x237a066c2751b8e))) (q (q (w 0x37e36f82a501be 0x273a07bc381042d 0x1ac42ed80fb86c6 0x13a41f48c6b0de6) (w 0x4ae28d84eb01d2 0x27c44cf81cf0e49 0x2d9c1448d1f11b2 0xfa4246854f0002)) (q (w 0x3427580e909d2 0x27c40e880fa827f 0xfa4074812b027e 0x428d84e909d6) (w 0x94449896705aa 0x29605289c1014a 0x275c20c824b1735 0xbf4328891d0d4a)))) (q (q (q (w 0xe7469b82950602 0x3ee006851b12c6 0x125c24a8c5716b9 0x188c40586930ea2) (w 0x1112095c5c30b56 0x19c409589d7197a 0x1cec46a891d039e 0xc042d686dd0b4a)) (q (w 0xa54319839d1a6e 0xc5c4cd8b9d0d6a 0x37a095c00d1396 0x22740fa80590a7e) (w 0x262c0d088671716 0x17d409589ed054a 0x266c07d89cb0436 0xc5c31986990d6a))) (q (q (w 0xe741808295173a 0x944b189bd0a36 0xd2c1ac838c80b3 0x1acc2008caf17ea) (w 0x191407582bb0c5e 0x34012851b0606 0x10142a7819881bf 0x27b4587820b01de)) (q (w 0x1d3452c87c701be 0x266c03a814d0e92 0x37e0128963003e 0x87a075cd3f1335) (w 0x13ac2748b790a32 0x37c4e580eb01f7 0x16445981d701e6 0x29444789bd0a36)))))) (q (q (q (q (q (w 0x1f1c3184059801a 0x15743a687fb0f06 0x82c0a6810b0aa6 0x1d44c089e10a36) (w 0xd4206fc0ef0bf6 0x2b40bc805304f2 0x34c0d48b77107e 0x32406f81e110ce)) (q (w 0x3bc46a83bf03d2 0x5bc4f686bb0a36 0x266c0128963073a 0x6aa029c00d062e) (w 0x324144838500f6 0x1ff46a888d5159e 0x2dbc1f48b710f8e 0x146c02980e909de))) (q (q (w 0x266c25b85fb00ea 0x892029c9ed062e 0x9cc18e8d2708e6 0x2b40df8bb5013e) (w 0x7844338b8b0352 0x7a4064815f01be 0x3bc46a83bf0272 0x5bc4f686bb0a36)) (q (w 0x266c0128963073a 0x34e0068053062e 0x2dc43e1880515c1 0x34c07484ef07d2) (w 0x1d42fd80531396 0x27b428d83171336 0x1646c3888f137a 0x82029c0a5004a)))) (q (q (q (w 0x30043dc87c7080a 0x23542a785650e9a 0x12dc077820b029a 0x7c4cd80750bf6) (w 0x864c089e10b46 0x1d84595850b0119 0x3cc0eb80750416 0x34e00680fa811b)) (q (w 0x86c069808d1335 0x278401089cb172a 0x22cc07981d71302 0x14c4598525111e) (w 0x146c02c8d8713da 0x14e05289bd004a 0x1660f483c107b5 0x94046c2d912c5))) (q (q (w 0x22745b7826081bf 0x3be0f082a881d7 0x27d4052805301bd 0x2b6c48e4053814a) (w 0x2b3c1df8139176a 0x1e3c0dd40fb83ea 0x7a4098815d144a 0x18d44e5412b801a)) (q (w 0x16c16480eb023a 0x30044208821037e 0x4ac08583bf0272 0x23540f488bf1336) (w 0x153c2be855d0ac2 0x278401289630a36 0x22cc28e85231302 0x37c4f689f30a4e))))) (q (q (q (q (w 0x2944de888f00a6 0x2d40c581b6823b 0x13bc33c8c3700b2 0x10742b982890bb2) (w 0x275c5eb859f049a 0x7a428d80eb0d4a 0xefc29388b30192 0x16609c802512c6)) (q (w 0xf6c0d480ad0775 0x25444c5836510ce 0x272c5ca86350436 0x7a41df813900b2) (w 0x22cc01289630a36 0x16600689ed0a4e 0x17ec25b872d09dd 0x844cd80e900ea))) (q (q (w 0x198c58e4021803e 0x8343a08ced0e5e 0x24f451f899b096e 0xd9443381f5149e) (w 0x86c4a889d71316 0x272c5ca86a50c6a 0x16446a81cf0042 0x944b1851b023a)) (q (w 0x1474291898113c2 0x27b44f985271166 0x223c02986f901be 0x13fa010c0a5137a) (w 0x345c7812b149a 0x219c6a38da480b3 0x7d424740b59336 0x101413a8dc7016a)))) (q (q (q (w 0x1ec00940eb8012 0x98460083bf17ae 0x4ac0f4801f13ce 0x1c8400e837e8027) (w 0x16c3e581ab0ef6 0x10140df826f153a 0x30041df81391082 0x278403a85f50216)) (q (w 0x7610d88d51302 0x266c5c78bd300b1 0x4ac00989cb003a 0x15f42b088d503d2) (w 0x258c28d854f0af6 0x4e29388b3004a 0x76060857117ad 0xc7202ccd5b1801))) (q (q (w 0x340f484d7013e 0x1ec077886680f7 0x17ac1df8059176a 0x266c0f4801d13ae) (w 0x764f38bd3003e 0x404095828909dd 0x764f3801d0356 0x6fc0b084a105d5)) (q (w 0xefc09c8c010eca 0x2e3c4cd40ef83d2 0x9845eb8202823b 0x258c29388b301de) (w 0x282077c51b004a 0xf2050c5710ae6 0x266a01ec06f03c2 0x1ec433803d14be)))))))) (q (q (q (q (q (w 0x3bc5da80a104c2 0x744e5898113c2 0x22cc01080df0026 0x223c02989f30a4e) (w 0x146c4de802512c6 0x149c45980c9014a 0x2944de805313e6 0x7d417c8af8803b)) (q (w 0x275c2f580b5156a 0x1d402d841d00aa 0x2b7a02ac4051336 0xe142d885b31b8e) (w 0x13bc655873b0182 0xc1c6ac80e702ca 0x140402a81ab0202 0x3400f89e71452))) (q (q (w 0x12a41ec869080ab 0x10140758ab50cde 0x3453584250a02 0x28664e811e80b7) (w 0x1d3452c8a050e0a 0x16c08a8b5d0e92 0x25c50784530006 0x219c0fa82f9149e)) (q (w 0x146c03a85f5007a 0x26044f0802512c6 0x86c46a81cf0cfa 0x22cc086800b1396) (w 0x146c08e89f30a4e 0x4844f985271166 0x944b1851b00aa 0x37c00985271166)))) (q (q (q (w 0x7446a81cf0042 0x14c4f989bd111e 0x167c1af4003814a 0x15635289d70bfe) (w 0x16cc25184970d1d 0x32ac39d83850b62 0x3564073816509de 0x1540d58101060e)) (q (w 0x15600689e71452 0x25c1c58b3b0335 0x43400581f5149e 0x219c01e811c8017) (w 0x2e4c089e10016 0x11343bc8a330975 0x3d40768d6f0e0e 0x278402086a51a7a))) (q (q (w 0x1d410d81cf1302 0x1294578405b8bea 0x23c08081650aee 0x7d417c805b0356) (w 0x2784212803d10ce 0x223c46a8a291302 0x5940c1403d937a 0x96421e8a4d00b7)) (q (w 0x28a401e899b09fa 0x30bc02a89cb0016 0x258c28d801d0006 0x22cc28e8523004a) (w 0x8406f80130a4e 0x26f4447805313e6 0x2944fa800d014a 0x146c5bc81208007))))) (q (q (q (q (w 0x159c2b582e68017 0x2a415b88468027 0xe0c28d80131396 0x944b186db13e6) (w 0xc459888f0016 0x2f2444e400b93da 0x2bbc031401d89d6 0x1a944eb851b0043)) (q (w 0x13ea005c9f50016 0x14e28d803d8326 0x14c02ac1f90031 0x944b180030dee) (w 0x11dc27440538016 0x146c4e882ab0d2a 0x944b182910dee 0x2c029810f09a6))) (q (q (w 0x22ec56340538006 0x16444e586230436 0x223c4eb803d0026 0x6445986db13e6) (w 0xa2047c6f706d6 0x46c383809107da 0x1dcc3c98143022e 0x86c48282390e92)) (q (w 0x159c00982db1396 0x219c04785c3007a 0x6450a88d50386 0x22cc079838303e6) (w 0x1b6c4f989810a36 0x266c02980750dee 0x944b1800b0266 0x1bdc02a888f0006)))) (q (q (q (w 0xc01289630016 0x3a014c09d0017 0x28f42ce8531180a 0x2c37a802903f2) (w 0x1232001c0030a36 0xc15f4029801a 0xcdc001c00b004a 0x2472005c02512c6)) (q (w 0xf65d784fb0a2a 0xc0058349057d 0x32c4cd4003804a 0x272c31a80268017) (w 0x75c001800b003e 0x2e4f9838301e6 0x962a38535001d 0x219c6a384b91671))) (q (q (w 0xe043c040279336 0xc8c090405386de 0x6f2047c44f185e 0x21c1fc8457081a) (w 0x36c41740978646 0x1c640a682ad06a6 0x3074194818107aa 0x2760f1837501e6)) (w 0xdb4170839314a1 0x2b3c01c84270ae6 0xe600681e70a92 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,118205553811509),(2,15504023604),(3,1135030266030686356),(5,5111781303363897027275153486356505),(6,163),(7,14631420108),(8,42041886283444080460970933573322334261),(9,1031448024693047511),(10,7563971300326324076597),(11,3657648922017227914116841978512794638598545481),(12,1153054010859249824),(13,139103053660188),(14,1080985971125313693),(15,136354811420792),(16,1080990918927638685),(17,20771641885507840472476410611734143001),(18,14832746653),(19,5030532801247085578852962087936020),(20,14899970263),(21,9187446902900583858229),(23,16175112393),(25,589390163151597349977310011418315700977670),(26,125357748551812),(28,348491185430740651552119151093371305599016),(29,76473745560084128648593461),(30,9150553446640411394168),(34,633901773564562908494733017184),(35,5111783780758637952116617627836469),(36,2765619113079102261628190144705433554909569053),(37,16711147584),(39,8412152194057900466201),(40,14429528199),(41,14610384314609596538926),(42,9445818456958974828701),(43,1139516816717905992),(44,67103315944335515105542279),(45,4361223205077002545746731664048275),(46,1393961290185095814482701465898801829138128921),(47,15369576601),(48,344407132413681594012344557608438627475497),(49,131956160569478),(51,20771641885507841357924629749487099929),(53,10330415394599735599109),(57,9187469458833348427829),(60,657605269384101928),(61,596753597419666449476697071751),(62,4362502177),(63,36573843402999164714557457),(65,79723788017704),(66,1139516819134095493),(67,110510113595432),(68,7416311777694326096017),(69,110511187370024),(70,136347495432232),(71,614085967264470335713990385784),(74,1351806),(75,8892299027959344308264),(77,1026933978161193108),(78,239480565333900706056205646789254539095684950496878617),(80,284377895766299540824219170094193011852618574971666440),(81,125357748543540),(83,389300641935207681905832873525591345864708),(85,12987079838376688607257),(91,87421308928086),(92,279804977834523933116106801160),(93,7637744768020833730696),(94,1139543211977138333),(96,74962293187207959471120504),(98,136905304825968),(100,10671595667),(102,569512871704780454913102643334),(105,76472675626402158776352821),(106,344406965955945976841425411006790824894517),(108,139098758103153),(110,1121520016971981000),(112,1117013664404013080),(113,168800160716414663565062855432639248334876),(114,1040457422702567571),(120,63144820480370397701593152072028954656),(123,11363757328498583478292),(124,495223168507026963970325389343),(125,5132063712970648111025545972686968),(127,7084410015747748888629),(129,10000425012),(132,711654513232584737),(133,4694644460956812705913757917381722457577340953),(136,10000310324),(137,5756068780064155664437),(140,34155880939179279103795225),(145,1253416),(146,1080985970789261444),(147,1085494518957334568),(149,67103500524384384827236499),(151,1117015317967151224),(153,15101255881),(154,36572699452641923228180500),(155,5132063715993368321794703532498997),(160,812155160528571360374599917589),(162,10330856742414945779720),(167,16712073328),(169,9335137992517187502295),(170,9334980350575967936533),(177,127008962027560),(179,1153060607929049303),(180,138555176222816),(182,1139543211977138364),(184,71946919700934206938922365670058623001),(186,5132066196709482478122225743364149),(187,7600959365715521052805),(189,118205956489288),(190,38387453493361539474243616),(191,999917325649092740),(193,8043748802220925706402),(195,136899399245848),(196,16779067539),(198,1004416529847599237),(199,477901982886594815883943747725),(200,277331515718263861816842534956),(202,25994524856627063637032964),(209,191584598571154016922915307303502332831093277986299944),(212,66497856770734981546819697),(213,80273342496888),(215,532345652543052176969934569497),(216,1711436584052072501),(217,2576106207839370768051042945015828),(222,72845824317529935047622789),(227,1117019159479066729),(229,1697925782552420377),(233,250085953045702788528489005064),(236,11806479192864413949969),(237,7159948101264211158555420273057800),(239,1004420928095117408),(242,139104328851662),(245,2039860),(246,8523364120096337330296),(248,1080990918591529092),(249,9445818456958974828703),(253,3568292112821534112499934936021202642653323305),(257,136354877923448),(260,120410952949910),(265,1085494519158644776),(268,89464348029149190027550728),(270,1603336997580382213),(272,435582533445409076593525453312685498605600),(273,12885737536),(275,95118829854760),(277,1008893188150665249),(278,8523364146485488844840),(279,1008924524164948001),(280,109959283499049),(281,1349348909755331459756506900521918566605463572),(282,84122639941766),(283,10201538584),(284,11363757328497979400217),(286,2150190453584585897409895756611588),(287,89464348038143194538647559),(288,15503720512),(289,1950094376336334873),(290,15503515688),(291,62642404865037224442543075635033792537),(295,69520245192325588426211369),(296,1116998270905131049),(297,1589788262325731336),(298,16711352344),(299,9150287705672744706081),(300,14430052487),(303,139098758103160),(304,9798992004),(305,89464237222577361268318233),(306,8080520668986331078804),(307,33853944789819433645621292),(308,76473118411319672397496521),(309,8892371071809956675624),(310,1000352270494138392211066626080),(313,507612242114533902785096851569),(317,123709756727446),(319,221519073579203887520513756599410993112634187405393924),(320,138555311251631),(321,97318390079528),(322,1153045214363574432),(323,102266259734690),(324,1031446924644360351),(325,15975173130948329078804),(326,8892371065211611840552),(327,132503030833192),(329,14764515349),(334,96718677764131257546350633),(335,16711745608),(336,70126147164355527891656745),(339,18610672720312785016853357644136726537),(341,132506789404712),(344,15436283928),(345,7464659632430172956683038963916841),(346,4612194980714175078429),(348,15436611648),(350,128108608430120),(352,8892375605649576943782),(353,2039848),(355,14610298719827592028177),(357,13577884612119143186529),(359,1153060608935755995),(360,14610330271413866733609),(361,11806425149670160539665),(364,1581096),(366,8227810860157752311837),(367,532374667869707735173251375129),(370,544751954487240799467821211788),(374,426024),(376,120960037658757),(377,8855486620552901754921),(378,12987070831177366765599),(379,7674624745369370665000),(381,89464237222577360865640473),(383,1121464484452958272),(384,1153060607526183069),(385,76473450452714096868393024),(386,15100780596),(388,10330613570575056158737),(391,1080944184649654312),(393,1387137824704372755),(395,9335169512215611154552),(396,41210429085096527986315392240459358239),(397,1085495068914720932),(398,36557989103176568615828316027817656455),(399,36557989103176568615828316027817656452),(401,113263187828869),(402,1139543211641413805),(403,126458199482470),(404,96725429056282854917644313),(406,1581108),(407,69520798693740735813058613),(408,1253428),(409,940933566386292390880713711624),(410,15369142405),(413,1122437),(414,16711942240),(416,76473081517822177854128181),(417,1787984032748314628),(422,341682879392931489153389172321178008846469),(427,7647018130937722546051923184918536),(430,138552827412601),(432,1139514621251829812),(444,596752993325723048833692344360),(445,4612140917726900461600),(450,1031445275578318996),(451,864776898751209525),(452,257520848090887012944982867976),(455,876630),(456,8892371093253386739908),(458,5192923322692710515253703498448949),(459,74958013042610722180603935),(461,1139537709519003701),(463,37782658519626953905217568),(469,118207633670168),(471,8892299031258013606033),(475,1139547059999326328),(477,477898356109135971996419629198),(478,8993669139),(482,68916151118308461666926645),(485,38388006895682649101434911),(487,923345685952127029),(494,1753209),(495,13134550210372281212969),(501,16711860310),(503,11806479192865621934111),(506,131956228079773),(509,279803768724151291762180300820),(513,1026932878649892996),(517,12027736550504854511622),(527,9150598493086475280504),(531,67103315863271821324558481),(540,279805884528888644087987830792),(542,74961518288809287799062648),(546,8781690634858913194150),(549,77380144655278989489987729),(557,1134975282261442590),(564,13429734148748914237484),(574,968384433688936512),(575,16979828883),(589,14362337366),(607,1026940575633965204),(612,14362280022),(623,1878069767647240212),(625,1261090910469521416),(652,1040449724913066146),(671,968380034703474847),(713,206716306792489),(714,240188780772654411993527296020),(717,9445746393866841890961),(720,15436906723),(722,1139543210634780829),(726,9335137989766461898914),(727,107599010140684363212816420),(731,4612100378732580282393),(739,12987079838376689000521),(741,1085495067304075400),(790,2150098845719447346883892655210500),(792,871608923411475771952847912968),(796,14428987415),(799,13429734148748914294828),(821,1117016417478754424),(871,4612122896730717134873),(877,16980385985),(878,9335137974920974426269),(898,3481897),(903,1823994134176776196),(904,4464580457792821968916),(907,37783101241484723941089312),(908,29319845686869884097708052),(911,3514653),(912,3547445),(913,1711436585461653596),(915,4464580457792821952520),(919,14647012049144898576388),(920,3481873),(922,12987016787982040137801),(923,1459210814321369092),(929,1135025313731870844),(930,262470492037476332793191841836),(935,3514649),(936,3547417),(938,3416349),(939,27807507699133690547486740),(940,10067435641),(941,3547421),(942,3383583),(957,3547433),(960,1783483730447679532),(961,307041169708493860410606764060),(974,118211393167519),(978,34155881083301065054822429),(984,3547457),(988,3252549),(989,626470505776470892131495706781),(995,3481929),(996,3514697),(998,38387564200849226951163935),(1000,1139542662220816518),(1003,127008022667399),(1004,15436333086),(1009,14765162565),(1023,209460522156052),(1026,3416421),(1027,3449189),(1030,881519697280694527320983674912),(1031,14765236371),(1041,3481969),(1046,136905372770529),(1051,15385071003414905135145),(1085,139104932921569),(1099,14362329209),(1102,131951932645510),(1105,1387164214594281513),(1111,13490167941),(1116,118210788761747),(1120,4464440851152645595156),(1136,4464440867097980248089),(1139,1134992872366907445),(1141,138555311210687),(1144,37783101282031963524636692),(1146,9335174030108284944436),(1153,36573585040478146920652820),(1154,1878056573977665577),(1157,309519165702428384634584989728),(1173,1387177408666705940),(1178,15100780697),(1180,16107118704),(1182,131955824976004),(1192,4612194980714644938793),(1205,42540427911501233245253872567243161745),(1212,1026930674659958889),(1215,12986944728737324933137),(1244,15101255839),(1256,16644882552),(1265,14905541226988472623148),(1267,125908846616709),(1279,4464621025928227135520),(1282,3416445),(1284,4612172460519766851616),(1294,1387177408263856153),(1297,3121473),(1299,14430027923),(1300,1117010915222388856),(1302,12987476155143897612359),(1305,3514721),(1311,127008023060630),(1315,106389641527147772022104089),(1316,112713432014996),(1321,16979828884),(1322,16644751480),(1323,1044947826982305928),(1324,3416373),(1327,118210990170247),(1329,112713432014995),(1330,14899929241),(1333,869298643609600157),(1338,563000534983155732),(1339,563000534513197076),(1340,563003283292266521),(1343,4612100382582011887636),(1344,124259646791858),(1346,1035946125218201734),(1349,16710533144),(1353,4612100385331395133472),(1364,3449161),(1366,671105070129446965),(1368,2892105),(1369,37782916796576829731733536),(1371,15033376864),(1378,229256563753020),(1380,4612122918174146920480),(1383,1139531116677685405),(1387,15168397499),(1394,12987016787981905764384),(1395,4612122919274463854624),(1398,1085494519158849702),(1399,15503908999),(1401,1080989263015518249),(1403,12987070831176427577376),(1407,16980385940),(1408,16912449657),(1409,10330469431197724491796),(1410,10330613552982870114321),(1415,99136086609449551411879961),(1418,257520848017045989605989679112),(1422,14610298737421724516418),(1425,1085494519158989007),(1433,229252201357332),(1444,2629913),(1449,4685909879624235917343),(1450,761877),(1454,10330505466592283009046),(1456,89464237222577360865640456),(1458,1030050745425346264196945485844),(1459,15369732297),(1465,4612194980714980483113),(1467,1139540462862303411),(1468,1802373),(1471,10330415389101976133654),(1474,10330613559580208341014),(1478,25994340227052891329839108),(1482,1117018059497611305),(1484,106115690905630),(1486,1153060609606557853),(1493,9150580475938179620984),(1495,14430101654),(1497,16980222153),(1498,9150589481488032718968),(1500,9335169512215611170936),(1501,12885893184),(1502,118207634505854),(1503,1679508),(1506,15100780692),(1508,14899929223),(1512,968379483134885918),(1513,9150553421901131186296),(1514,38388006873149807557607455),(1515,1040453574142976135),(1517,2271892346101135253292025345753104),(1521,127008492937417),(1525,1387144422915022873),(1526,16979828889),(1529,11806488200064943775769),(1534,38388006873149805678551069),(1536,122060220711071),(1546,139104932995273),(1550,11806353092076257116189),(1556,1139528916714930335),(1557,1008928926910234782),(1558,16980385988),(1559,123160269267102),(1562,936859236700397701),(1567,9335137998564367016093),(1568,206716307120201),(1578,12986944727637813633041),(1581,139104932995304),(1585,9298059812248247607377),(1593,1884281),(1601,999917328065093785),(1604,16980385925),(1605,11806488200064138469401),(1610,89464347903039054343864345),(1612,126035128889807458126962729),(1614,1387177408666705956),(1616,1085497268072390852),(1618,127008023060633),(1623,125908712800453),(1624,14020088505352482988085),(1628,106115691282594),(1630,77380587593332082768928925),(1634,9150598490336890331256),(1636,1139536065151467720),(1650,16711139392),(1653,596757225156261413453569450134),(1655,36574175444402937182822425),(1661,140754200338633),(1673,30527775260712291088408584),(1679,1080990367828746281),(1691,1153060608063275196),(1693,1265567024185417748),(1695,30528070408617470642561044),(1696,1387212595857367081),(1697,16980336836),(1699,9150485859658302169097),(1705,1139533865858891804),(1708,118207835963539),(1712,12986944719391476154397),(1713,126458870620256),(1716,13422764104),(1719,15089733919008555704326),(1722,1080973870188404841),(1726,1040435979473903751),(1729,122406174444903459155230726),(1731,1157564208629350464),(1735,1884247),(1742,4685909879623765975069),(1745,4686035998006323879967),(1758,1139543212379906212),(1761,17614238560735380225243086713983975468),(1766,2576128492272046993798201755557932)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733395 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x235401c81b113e5 0x1c0438780d7022e 0x78c4c089e104da 0x1fe450288030f62) (w 0x26f44f6899b148e 0x1b44fa800312c6 0x9c38c814d0086 0x1d6c04e88b303c6)) (q (w 0x200c3d887510e42 0x266c4f684b7148e 0x27844c089bd12c6 0x58c0d540398006) (w 0x10e406489cb038e 0x46c02688d50172 0x10602080690296 0x104387826d13e9))) (q (q (w 0x78c01c80f501da 0x1c843ad809d1166 0x291c40187b10ea2 0x258c4cd89ed096e) (w 0xc4f08981137a 0x223c5dc800a8073 0x23546ce89f48017 0x27d2005c9ed0016)) (q (w 0x1ec451985850442 0x2acc4238845096a 0x272c1bb86351962 0xc18b801f13e6) (w 0x27b40f1898113c2 0x2c45989bd12c6 0x223c16c89630072 0x35846e6400b937a)))) (q (q (q (w 0x200c1948c1d0b0a 0x1d3c3a88a590f5e 0xe61ba81e30e92 0x1b45c680db0ead) (w 0xe4581814d0086 0x3cc1ba81e31b3a 0x278400184f313ea 0xb6445989631302)) (q (w 0x1064cd89bd111e 0x200c2c280f10b15 0x1d3c3a88a050f5e 0x2b3c1bc40438e92) (w 0xabc08b82a6809b 0x1d441e98147029a 0xdcc0be88030f62 0x2d4c1d985610156))) (q (q (w 0x15746e1409d83c6 0xec41d6828b0aa6 0x2a4c4238ae71592 0x1344f983770d86) (w 0xc013809d11aa 0x19f40f1898113c2 0x654214409d9336 0x1fec3a88aa90612)) (q (w 0x351c62a84b91006 0x13cc0d2804d10ce 0x52a052c99b1302 0xabc15387810e5e) (w 0x200c3d887511916 0x2ac1b9836702fa 0x78c5a983b30ac2 0x15243f180a48153))))) (q (q (q (q (w 0x219c29a8378814b 0xddc56484b90346 0x235405289f30dfa 0x3a407a80ed0152) (w 0x26044f08003013a 0x19f44de896303c6 0x2c02089f51336 0x27ca020c88f05b2)) (q (w 0x4e45dc84fb05ba 0x78c4fa8d9d11aa 0x298c02d409d92c6 0x28a413084fd0202) (w 0x274459809704b2 0x223c0058041001a 0x266a005c2d9137a 0x634514404187f6))) (q (q (w 0x7940c18baf09f2 0x27cc5d980d30a66 0x10400f89cb056a 0xc45981d701e6) (w 0x27b400589bd111e 0xa4c58a405b801a 0x17ec25b80750082 0x11cc5bb40979336)) (q (w 0x9cc04f853f063e 0x2f4c05683bb01f6 0x235443380850352 0x25c0e181cf03c2) (w 0x223c001839d0a92 0x216006800b137a 0x3254199834305a1 0x1dec5028aa91216)))) (q (q (q (w 0x1fe43fd836f061a 0x2c5456480f51006 0x1d44f0804115ca 0x25e4cd85fb096e) (w 0x31c05983f505c9 0xe1204ec00d0776 0x3a42b98571025e 0x2c421380d11396)) (q (w 0xe640c7895114ea 0x2741ed836514d6 0x23544338139077e 0x25c0e181cf03c2) (w 0xc04289f30df2 0x26f402d89ed0016 0x161a042c00d111e 0x2ed439b88d5039e))) (q (q (w 0x2f8c2d78a490a9e 0x275c40380e901ea 0x1c8c35288410ffe 0x7c4e584250006) (w 0xacc02987b913ea 0x25443b987f9103e 0x86c18b89f31932 0x21400f89cb172a)) (q (w 0x26f444789e100b6 0x2164b189ed0016 0xc5c4e58b7313e5 0x76a04bc9ed003e) (w 0x10403a8a470bf6 0x10616b81e31336 0x214020809700b5 0x223c4de800b13da)))))) (q (q (q (q (q (w 0x4e44b540418006 0x361c46a896303de 0x27d44f980ab0072 0x1d243a884df1006) (w 0x1d42ca814d0a9e 0x2784001899b004e 0x75c020800b1302 0x3444780f3137a)) (q (w 0x7c69d89ca804f 0x34c5d783b680b7 0x30d45144085822a 0x14cc1db8183175e) (w 0x1bc43384dd01a6 0x2c042805b0286 0x223c07989bd03ae 0x10445980271766))) (q (q (w 0x16dc4f9405b801a 0x7c4e5821b00b6 0x223c00188b3004e 0x73c0d940278016) (w 0x3436e88d513ea 0x1d14131819080b7 0x3dc49586bf15ee 0x296450287051006)) (q (w 0x15743a4874d0ea2 0x1d42ca814d0aa6 0x25e1df844a810b 0x1645da854700f5) (w 0x4e41df81770356 0x219c0f480c9075e 0x21403dc1e100b3 0x19f44c089e113ea)))) (q (q (q (w 0x9c4cd805b13e6 0x223c4de800b0082 0x2144fa40a58006 0x27cc05288d5039e) (w 0x2784001899b00b6 0x2c4de888f1302 0x16e01380410cfa 0x9643ce832304c1)) (q (w 0xc8c5e940858192 0x1a944eb8a3f0f3a 0x10f46ac81aa814b 0x2ebc01e8c2b0646) (w 0xf612c808f09f6 0x10dc0328d3b0285 0xc8c1fc840d0986 0x73c01e81151452))) (q (q (w 0x272c4fa80a511aa 0x223c4b1805b003e 0x9c020800b137a 0x12ac0fd89f4803f) (w 0x1d443d788030b16 0x1d42ca814d0e9e 0x26044f080031336 0xc6446a405b83c6)) (q (w 0x7c02d89f5010a 0x9c00589bd111e 0x6fc2508500803f 0x9942a38bb5001e) (w 0x2b243fd83650216 0x6944cd80030b16 0x16202dc1390192 0x3a41df805b0972))))) (q (q (q (q (w 0x1b744f981e91336 0x258c03d800d12c6 0x2e741a6840280b3 0xe741818c3f09de) (w 0x16e2d285491b0e 0x12c4352840b0851 0x98c234863f0882 0x35bc40880530f82)) (q (w 0x2aa45ae811b0e5e 0x1fec1c087510ef6 0x2ac1e58a091006 0x73c03a80f50ac2) (w 0x235402d89f313ea 0xc279899b00b2 0x3a433e898113c2 0x94c055405392c6))) (q (q (w 0xe441014059839e 0x28a419183f90986 0x14c4fa80a5007a 0x171c0fd403d937a) (w 0x1eac3fd85850b16 0x15244fa80c90216 0x78c4c089e10006 0x7ea029c1a51336)) (q (w 0x2b9c42384ab0f62 0x16e1bb86c31592 0xc02989f313ea 0x266c0f1898113c2) (w 0x200c08d803280a7 0xce0f180ab00b2 0x1d402988d513ea 0x26044f080031336)))) (q (q (q (w 0x2146d188d480a7 0x14c52989f513e6 0x7c07480ed007a 0x2c4de888f004e) (w 0x824007400b8082 0xb1c061401f875e 0x2440a1872f034e 0x1672013c15700de)) (q (w 0x166c142866b198a 0x4c00e403d83fe 0x1060018a76803b 0x14f400e88f11395) (w 0x27cc00180411166 0x764f6800b0db6 0x3a40798bc51165 0x234005888f003a))) (q (q (w 0x34143401d92c6 0x14e00683608083 0x32e2037c00d0305 0x34675407b801a) (w 0x29600685ac811f 0x109a054c00d0f75 0x340bf40ab801a 0x2c60068518815b)) (q (w 0x42059c00d1851 0x341164011801a 0x36006831c816b 0x6441da8563014d) (w 0x564048809304ce 0x61407b892b0d8e 0x2964502875d0302 0x50c3a487470eaa))))))) (q (q (q (q (q (q (w 0x4a048c38301e6 0x24408a84fb083e 0x26044f080030b46 0x1d433e86db13e6) (w 0x7cc46a888f011a 0x22cc01e88670386 0x7437b801903f2 0x9a048c00b12c6)) (q (w 0x1c7c0c08185017e 0x1e4c3ca87310e9e 0x1d410d81d30472 0x27d2013c38301e6) (w 0x22cc01389cb0122 0x23540e181f910ce 0xc0f98019007a 0x27cc447898113c2))) (q (q (w 0x258c00e86f70db6 0x4cc4cd808d0016 0x7c44e8401d8016 0x9e0058c8908fe) (w 0x2f5401ec9b911a9 0xdd412b800b0006 0x27cc4fa801d1166 0x1ec45f9803c811b)) (q (w 0xc4fa86c3108e 0x741bb888f0016 0x4dc00e409193e6 0x9c00ec08d0016) (w 0x24400e800b017a 0x7607281aa8017 0x7b2013c3370015 0x258a046c4bf16f2)))) (q (q (q (w 0x41c19a4027804e 0x17e02f89ca8123 0x272a049c1230015 0x153c09280910f4a) (w 0xf543d78a330b0e 0x266c25b809305ae 0x7744f6800b0006 0x26f401388b306ea)) (q (w 0x23545da8c82814f 0xaf452b89f51b3a 0x22e209800b0116 0x274404587a500bd) (w 0x2c4de8027014e 0x27ca02fc9ed1166 0x299457780490fa2 0x9c4e889f50016))) (q (q (w 0x232024c05f1166 0x24400e405f876e 0x27d200ec7d70182 0x22e005853b01aa) (w 0x13f4104849d00bd 0x2d4c46a8a65003a 0x9c1ba804913ea 0x4b44e889bd1166)) (q (w 0xc02d401d8016 0x7744cd89e11302 0x26f401380931166 0x764fa801d13e6) (w 0x27d44f981c917a9 0xc4dc808b11aa 0x9c00e88b306ea 0x7465289d0803b))))) (q (q (q (q (w 0xe5c4f9401d8016 0x2ebc5d5404997da 0x7409e820901c2 0x2a02fc00b0252) (w 0x23544de801d0092 0x72013c02700be 0x2e013800b126a 0xecc3618a230539)) (q (w 0x2d240fd401d86ee 0x126352886a804f 0x2d9202fc2c30015 0x28b4587408b9666) (w 0x1d343a887c71006 0x2ac42c1408d896e 0x13ec202854f161e 0x1f62048c4b709fa))) (q (q (w 0x153c5e4802b0262 0xcd427683e90712 0x24408a814901d2 0x404681af039e) (w 0x242015c4b700ea 0x23603a808d09c6 0xae0008d1f0055 0x13e4066804910c5)) (q (w 0xdc00483890a9e 0x13b401a83e90062 0x6bc07481c303c2 0x347c25b802b011a) (w 0x9540a780750002 0x13a42a3832e8013 0xc004805e8057 0x3e446340098016)))) (q (q (q (w 0x2414f800a806b 0x78c1bb87168013 0xcd41c38aac806f 0x2364dc88cc8093) (w 0x322429d80130159 0x24e19e809195fe 0x15ac0098539001d 0x276c00e88ce8027)) (q (w 0x12449e401d92b6 0xa427d853d0672 0x5a419e80dd0026 0x2c00480030126) (w 0x2dcc35289ce8053 0x2f5200ec01d0572 0x25844698377039a 0x5a44dc801d13e2))) (q (q (w 0x1ac419e887b0dea 0x24001802905e6 0xac4005800100be 0x2992004c00b0002) (w 0x764e780138026 0x26005833f0011 0xa64588d9d11a5 0x9a4037849709f1)) (q (w 0xfdc5b38d4303ca 0x79403940499766 0x24e52f879d01b2 0x1ba053c04b19c9) (w 0x26d2037c3071502 0x2b635280010266 0x2a05cc1331381 0x12437f40a7814e)))))) (q (q (q (q (q (w 0xf242bc8cfb0c32 0x22b42a480608093 0x270c01b811913b2 0x2732030c001110e) (w 0x225205fc8cd0126 0x22d2060c09301b2 0x96406088d7010a 0x1f3401b80bf0232)) (q (w 0x24c448403785ae 0xdc442886f16e6 0xb5c02480610f9a 0x2cc12f8028806f) (w 0x22c2014c00904b2 0x368c36788d3010a 0x86c004802913de 0xdc44680491392))) (q (q (w 0x2c004805f0006 0x96412f4029814e 0x2dcc08c89f7116e 0x224c4f88049139e) (w 0x2402f80a70052 0x2405680298016 0x4cc44140378016 0xa401b80b88093)) (q (w 0x26005833f0012 0x1e5427d874f0289 0x276c02d89d88053 0x9c0a6403792ee) (w 0x12ac03a81e30b2a 0x1d0c00f88d6804f 0xcd45df88b50066 0x9c07480f301da)))) (q (q (q (w 0xe3c4c289f718c6 0x15da013c07509e6 0x13ec00f8baf0a6a 0x3cc08a84eb116e) (w 0xc6c0458b5d01d2 0x262404a886b0086 0x12e401383770d4a 0x401b85eb035e)) (q (w 0xe3c3098c5b105a 0x3a00fc1e309e6 0x8245d78289079e 0x4e4013c4fb150a) (w 0x267c4ce8da3118e 0x184c62d8001003e 0xa24015401f8586 0x4e427d84fd03be))) (q (q (w 0x211c3d88bf31196 0x27040b483770d86 0x20b40008c5b003e 0xeac013401f8c26) (w 0x316c4488da310de 0x20b444186130002 0xe200fc01f1126 0x2d7402c88951186)) (q (w 0x4e401a81e300ea 0xb7c0ba8a85022a 0x2416180010022 0x29c00585790006) (w 0xb7c3528036804f 0x2c0f180010006 0x1dcc11f870e8057 0x2b1407a80ed13c6))))) (q (q (q (q (w 0xe7c1bb8a7f1526 0x26444ce821b0bc2 0xac4b489951326 0xb0c00f8001004e) (w 0x78c001800b0012 0x10c5ae4027814e 0x5d45d789f7022a 0x344c07488b70136)) (q (w 0x267c4e780751a7e 0xb0c00f80271312 0x15e4001800b0012 0xea013c0a703c6) (w 0x26cc022802b8a76 0x5d445440338dca 0xaa01ac0090016 0x344c01a802b817a))) (q (q (w 0xce00580090066 0xd64da89b9119d 0x8f201bc08d1365 0x3274189821d07be) (w 0xdc10d82fb0432 0x201c5f980350bd6 0xe3c3d8877b0e42 0xddc36188471082)) (q (w 0x13cc03a803302d2 0xce00580010006 0xac0b4837717a9 0x640e189b9118e) (w 0x7c019898f0de2 0xc00580090586 0x11a019c027014e 0x8e201bc00b0a7a)))) (q (q (q (w 0x22dc2c780f30052 0x70c0b4803700e6 0x1bc400c802b0436 0x267c4e089cf00ea) (w 0x24161801f0066 0x9c05380030016 0x36741d58a84804f 0x40ba886d0022)) (q (w 0x9c44980a70012 0x12fa008c5790016 0x3a41048029975e 0x368c53f886f0756) (w 0x224c008889106ee 0x9c44282c30436 0xc00480a7003e 0x2f5443740118016))) (q (q (w 0x70c44888e71372 0x1bc400c802b006e 0x9c44980111106 0xc0058009014e) (w 0x203c531806e8023 0x227c4578261144e 0x256410d82590d9e 0xce4000802f0b42)) (q (w 0x17c212867d05fe 0x11f4008800b0012 0x7e00580110672 0x6244758281049d) (w 0x172c0168113002a 0x13ec104800f000e 0x305409c879d010a 0x964000802f0b42)))))))) (q (q (q (q (q (q (q (w 0x2a042bb40078c3a 0x13ec5d7880f060e 0x22d4457874304c2 0x15e44fb88d71b3a) (w 0xc4c6c1401584b2 0x1dec3908a7f047e 0x211c10d85e113c6 0x233446188cf06f6)) (q (w 0x78c6d18a930d86 0x8fc316402786ee 0x1dcc07683d507de 0x1784482808b0f52) (w 0x2364021806b0436 0x9c4ed8989139e 0xe3c003801506ee 0x4279802f0b42))) (q (q (w 0x78c2bc82c3182a 0x232c1158bd4802b 0xddc09980071382 0xb0c00a8c1502d2) (w 0x240088003003e 0x1c16140038016 0x22446d1886f0af2 0x224c19c8879182a)) (q (w 0x2400880030092 0xe005833f0016 0x296450e400794aa 0x23a004c14d0e92) (w 0x3f411a400b848a 0xfc1ff84e08023 0xbdc04c82270176 0x46c740158506)))) (q (q (q (w 0xe003800307d6 0x75c07980750011 0x260418078800f 0xd5a00fc4d7001d) (w 0xa013c97f0a9e 0x120c071402b8d3e 0x273c167880d001e 0x26c400b89e705e2)) (q (w 0x26244f489f70736 0x1f244158805096e 0x35d435688331466 0x153c45b851b084a) (w 0x5e4f8800313fe 0xc3c130889d0029 0x2f5c06481e70156 0xb4c4d888d910d6))) (q (q (w 0x5c1bb86a30046 0x2fac4ff88b70a9e 0x1c044b381e319de 0x20d43d8872105b2) (w 0x27c44ed89e90d5a 0x1094355802b1aea 0x2adc00186a10006 0x5600182370006)) (q (w 0xf6c1b281410621 0x153c39a851b013a 0x1c842fe81391802 0x101425b8a33106a) (w 0x164c41987c9161e 0x5e1df81c30006 0x3cc282848b0f05 0x23044ff8ae50c62))))) (q (q (q (q (w 0x28cc21282310bfa 0x20cc3e48b0f00ea 0x32011c0030b26 0x35f404f8b7708e6) (w 0x15cc2a481a9001e 0x21ac600839d159e 0x26c445b8b9911b2 0x70c0eb81cf03c2)) (q (w 0x10144fb80230d46 0x164c41987c9161e 0x21aa006c9db0006 0x153c2c4897f002e) (w 0x101425b8a331802 0x164c41987c9161e 0x23641ee8003002a 0x1c12386f9116e))) (q (q (w 0xac4b3800d0d76 0x208c16582310d56 0x17f421285931062 0x27c2003c003002a) (w 0x1e003800d8056 0x78c0b882d71271 0x17f42c98835000e 0x240a003c003002a)) (q (w 0x1a00ac00301e6 0xc55b80030d42 0xa003c003046e 0x1b6c4fb40178d46) (w 0xef2011c0030d3e 0x1b401a8b8d083a 0x5340a3823300d2 0x15e457f8c8901d2)))) (q (q (q (w 0x310441a87510bee 0x22e4130402d8006 0x2bbc57f8c89005a 0x88c34f8c7313ee) (w 0x18a011c0030046 0x71457788b50a7a 0x15e436d89d908b6 0x2bfc44e8108805b)) (q (w 0xb44dc8aef0482 0x8c34f8c7313ee 0x2282011c003000e 0x9045f58aef113a) (w 0x25dc4c28aff0db6 0x20d439080070046 0xc1ee80031882 0x52431c88e08047))) (q (q (w 0x2bfc61680e907d2 0xe3c011402d80ea 0xc0e58c408047 0x22dc29e80208067) (w 0xf74019802b13b6 0x1e01180070006 0x1a8c00386a10005 0x224a003c00d0006)) (q (w 0x1e003800d8056 0x860f084b9004d 0x8e03881e10299 0x32241e280ff0729) (w 0x24405e816d0a76 0x26e400384250dd6 0x21ac032828c804f 0x1402011c023029a)))))) (q (q (q (q (q (w 0x2ef42018405185e 0xa3403280310856 0xfa403f886b009a 0x78c45b802302aa) (w 0x2544b38dbd0486 0xb6416089f71382 0x1f2441a8751084a 0xaac00186ad1066)) (q (w 0x8e4ed89b1048a 0x26c44fb82d9004d 0xac01189db048a 0x2546de4023800e) (w 0xc21289f712f2 0x1c011869f13b6 0x8e00186a30006 0x238411d840515d9))) (q (q (w 0x328410a83e904ba 0x1d42fe86451b7a 0x9e2c988350ef6 0x32f4007866f0889) (w 0x16941ce80a51a6e 0x25642a486ed0602 0x1ac13f40319156 0x1d421282310bfa)) (q (w 0xc4c3bd82fb0ea2 0x164c41a87210436 0x350404b40338006 0x1ea01ac89510a6) (w 0xd42a480a9064a 0x73c0f082510dda 0x1aac01880330386 0x9c2c988350e42)))) (q (q (q (w 0xc600a8003000e 0x164c41a87510059 0x78c018402d8006 0x9c4e089cf0066) (w 0xac4fb89db000e 0xac4d880030046 0x9c01689b0804f 0x5c011802b13ee)) (q (w 0x2f5c0958260802f 0x944f382a10512 0x8e591859f0bfe 0x2a012c6f703e5) (w 0xaac1098163016e 0x28cc0388020804f 0xb644b340219066 0x273c10d80a0805b))) (q (q (w 0x22dc46c80230042 0x27a44b38015048e 0x17f433e89b11312 0x20d4390877b00ea) (w 0xb42c9882b140a 0x9400340158006 0xc07981348047 0x9402a88b6804b)) (q (w 0x270437b802311b2 0x259c4d8802d002a 0xac4ed8017000e 0x9ac004886a802b) (w 0x324356828f0042 0x22dc04a89790016 0x26c415584250272 0xc4ed8a79004e))))) (q (q (q (q (w 0x26e44d840099382 0x2b5c65740098012 0x25410985bd0082 0x167c0938b230556) (w 0x26244f4805d12f2 0x109400488d91362 0x2600189db0cfa 0x241e486ab04a1)) (q (w 0xac00b8015000e 0x1e00186a30006 0x262b6853b02a5 0x8dc00186a1000d) (w 0x2ecc0ef40078006 0x1612005c8cb17c6 0x4cc005401596aa 0x153c00a81468017))) (q (q (w 0x5651f8be3022a 0xa00bc02b1361 0x35a4001402198e6 0x21c5de4023800e) (w 0xac012ca3f016a 0x5a010c0210046 0x8400bc3270736 0xc010835d0006)) (q (w 0x6c2b988948043 0x6e5f184eb14a6 0x15c44a867d1139 0x6c5e880b30276) (w 0xc00a8b85039e 0x13a200aca3f022a 0x2c0588b7f1aa6 0x28fc0998115002a)))) (q (q (q (w 0x20d441987511466 0x259c02b85f90d5a 0x2bca005c003133e 0xd040748711037a) (w 0x2ef4117833b1a86 0x2c404a84ed022a 0x104c0018a3f0266 0xac4ed899f0016)) (q (w 0xa005c021000e 0x5c005c00b1602 0xc005835d0006 0x26c2005c0030d42) (w 0x1c4ed899f004a 0x1a8400186a30056 0x5ec4d840158006 0x5e2bc80070056))) (q (q (w 0x29e445b80851361 0x2c1200dc99f11b2 0x157c58e8bdb0e5e 0x1af431d85850b16) (w 0x1ac17a8905106e 0x20ac41987511466 0x273c2f986ad106a 0x267c4c489e9005e)) (q (w 0x6c0e7800313e2 0x27a4033801a8043 0x270400180211312 0x540058007002e) (w 0x3400186a30056 0x13aa005c123000f 0x4b45328baf1856 0x1d64008400d800e))))))) (q (q (q (q (q (w 0x46003812d0006 0x2efc007400d801a 0x824003812d175e 0x44003812d001a) (w 0x1c0828bc5001b 0x2964451801c801f 0x9ec00581d90f52 0x1c45b8375025a)) (q (w 0x8ec3b98b60802b 0xd6c4e7832b120a 0xc1c6ac801302d6 0x19403b808104c2) (w 0x2c0448151133e 0x1c0fe812d04f6 0xdd400a886b0022 0x4457f400b916e))) (q (q (w 0x34015800b13ee 0x2eec00689b9001e 0xf7400383370006 0x1e0f580038006) (w 0xcb2005c00305d9 0x14101400d8006 0x460018330801f 0x16001800518e5)) (q (w 0x144fa8003001e 0x40a002c00303d6 0xc088400f8006 0x560018a8a8027) (w 0x28a00bc00300a5 0xc027401b8006 0x8600188f4803b 0x1f2011c0030609)))) (q (q (q (w 0x5a44f940038006 0x33c265801e804b 0x3c0098260803f 0x223c00e800a801f) (w 0x4e002869f0022 0x4e009869f1379 0x14005801d002a 0x1a9c00980011ac6)) (q (w 0x223a009c1330003 0x5634f8011030e 0x14405782e9003d 0x5c23c800f0402) (w 0x30b457f80191992 0x14375816702da 0x660108962802f 0x15e401280bd002d))) (q (q (w 0x409e83c90266 0x42bc80250012 0x2436d80188013 0x15e434f8025002a) (w 0x2634f84c90002 0x80a00bc0230001 0x146c275800f15de 0x344b1400f97fa)) (q (w 0x5c45981c5001e 0x2434f801511aa 0x26e40004009800e 0x27b2004c49b0012) (w 0x1a9c004869f018a 0x6c64481f08013 0x14004867d0002 0x9400986a513ae))))) (q (q (q (w 0x2600085790d3e 0x400780231165 0x2434f803d0006 0x624d80070002) (w 0x34000804b12c5 0x224a000c6a70d3e 0x72004c0010022 0x3e002800b0d46)) (q (w 0x3c003c00713e9 0x225a007c0010012 0x1c000899f0266 0x46000800f1382) (w 0x2702006c00d12cd 0xa2007c001001e 0x4541ee800504f6 0x3a441a87510296))) (q (w 0x1d421287270b26 0x2c00189cf0bea 0x4400380050002 0x340008009001e) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h28 h44 h59 h64 h91 h92 h105 h106 h108 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u27 := (R u91 Z1341 91)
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
  have good : Claims4 f s2733395 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,Z824,(R u106 Z1758 106),Z2675⟩,⟨⟨Z178,Z3930,Z178,Z178⟩,(R u85 Z1068 85),Z1957,(R Z2881 u64 64)⟩,⟨⟨(R u106 Z492 106),Z4006,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u121 Z1268 121),(R (R Z2222 u105 105) u123 123),(R Z3315 u127 127)⟩,⟨⟨Z694,Z4097,Z694,Z694⟩,Z1518,Z2450,Z3521⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,Z903,Z1814,Z2696⟩,⟨⟨Z289,Z3947,Z289,Z289⟩,(R u85 Z1109 85),(R u101 Z1997 101),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R Z538 u27 27),Z4024,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u92 (R u91 Z1369 91) 92),Z2339,Z3339⟩,⟨⟨Z722,Z4124,Z722,Z722⟩,Z1544,Z2537,Z3608⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,(R Z962 u27 27),(R u37 Z1873 37),Z2777⟩,⟨⟨Z372,Z3966,Z372,Z372⟩,Z1180,Z2042,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z576,Z4043,Z576,Z576⟩,(R u92 Z1433 92),Z2370,Z3425⟩,⟨⟨Z776,(R Z4140 u127 127),Z776,Z776⟩,Z1587,(R Z2593 u122 122),Z3651⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3910,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1015 u28 28),(R u37 Z1907 37),Z2812⟩,⟨⟨(R u65 Z440 65),Z3984,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1214,Z2058,Z3231⟩,⟨⟨Z648,Z4075,Z648,Z648⟩,(R u85 Z1493 85),Z2392,Z3488⟩,⟨⟨Z795,Z4156,Z795,Z795⟩,(R u37 (R u1 Z1672 1) 37),Z2651,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z836 1) 21),Z1774,Z2679⟩,⟨⟨Z185,Z3934,Z185,Z185⟩,Z1076,(R u37 Z1962 37),Z2893⟩,⟨⟨(R u106 Z501 106),Z4010,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u121 Z1280 121),(R u37 Z2291 37),Z3321⟩,⟨⟨Z701,(R Z4101 u127 127),Z701,Z701⟩,Z1525,(R (R Z2460 u44 44) u64 64),Z3545⟩⟩,⟨⟨⟨Z61,Z3854,Z61,Z61⟩,Z922,(R Z1840 u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z308,Z3952,Z308,Z308⟩,Z1129,Z2011,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z545,Z4028,Z545,Z545⟩,(R u92 (R u91 Z1375 91) 92),Z2349,Z3375⟩,⟨⟨Z743,Z4128,Z743,Z743⟩,Z1553,(R (R Z2562 u49 49) u58 58),Z3615⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z979 91),(R u37 Z1879 37),Z2792⟩,⟨⟨Z393,Z3971,Z393,Z393⟩,Z1189,Z2046,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4047,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u92 Z1439 92),(R u106 Z2374 106),Z3433⟩,⟨⟨Z780,Z4144,Z780,Z780⟩,Z1606,Z2627,Z3658⟩⟩,⟨⟨⟨Z150,Z3916,Z150,Z150⟩,(R u92 Z1029 92),(R u37 Z1911 37),Z2829⟩,⟨⟨Z459,Z3991,Z459,Z459⟩,Z1218,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3303⟩,⟨⟨(R Z666 u69 69),Z4079,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1503,Z2412,Z3500⟩,⟨⟨Z806,(R Z4160 u127 127),Z806,Z806⟩,Z1712,Z2656,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z873 65) 85),Z1798,Z2683⟩,⟨⟨Z258,Z3938,Z258,Z258⟩,(R u21 Z1081 21),(R u37 Z1972 37),Z2909⟩,⟨⟨(R u106 Z505 106),Z4014,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u101 Z2311 101),Z3326⟩,⟨⟨Z706,Z4106,Z706,Z706⟩,Z1533,Z2470,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,Z929,Z1851,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z334,Z3957,Z334,Z334⟩,(R u21 Z1140 21),Z2022,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z551,Z4032,Z551,Z551⟩,(R u92 (R u91 Z1423 91) 92),Z2359,Z3395⟩,⟨⟨Z755,(R Z4132 u127 127),Z755,Z755⟩,Z1562,Z2570,Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3895,(R u65 Z116 65),(R u65 Z116 65)⟩,Z989,(R u101 Z1890 101),Z2796⟩,⟨⟨Z403,Z3975,Z403,Z403⟩,Z1195,Z2050,Z3192⟩,⟨⟨(R Z613 u108 108),Z4066,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u21 Z1455 21),Z2383,Z3439⟩,⟨⟨Z787,Z4148,Z787,Z787⟩,(R (R Z1629 u28 28) u64 64),(R Z2641 u123 123),Z3665⟩⟩,⟨⟨⟨Z159,Z3920,Z159,Z159⟩,(R u21 Z1049 21),(R u101 Z1933 101),Z2842⟩,⟨⟨Z470,Z3997,Z470,Z470⟩,Z1223,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3307⟩,⟨⟨Z677,Z4086,Z677,Z677⟩,Z1510,Z2421,Z3506⟩,⟨⟨Z812,(R Z4164 u127 127),Z812,Z812⟩,(R Z1737 u42 42),Z2661,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3820,(R u65 Z32 65),(R u65 Z32 65)⟩,Z896,Z1808,Z2687⟩,⟨⟨Z285,Z3942,Z285,Z285⟩,(R u85 Z1105 85),(R u101 Z1987 101),(R u121 Z2941 121)⟩,⟨⟨Z516,Z4019,Z516,Z516⟩,Z1322,(R Z2325 u105 105),Z3333⟩,⟨⟨Z718,Z4110,Z718,Z718⟩,Z1540,(R Z2484 u108 108),Z3598⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,Z934,Z1867,Z2768⟩,⟨⟨(R Z348 u69 69),Z3961,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1168 85),Z2029,(R Z3155 u127 127)⟩,⟨⟨(R u91 Z557 91),Z4038,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u92 (R u91 Z1427 91) 92),(R u106 Z2366 106),Z3417⟩,⟨⟨Z772,Z4136,Z772,Z772⟩,(R u91 Z1580 91),(R Z2588 u122 122),Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3903,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1010 u28 28),(R u101 Z1898 101),Z2803⟩,⟨⟨(R u1 Z408 1),(R Z3980 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1201,Z2054,(R Z3206 u122 122)⟩,⟨⟨Z622,Z4071,Z622,Z622⟩,(R u85 Z1482 85),Z2388,Z3456⟩,⟨⟨Z791,Z4152,Z791,Z791⟩,(R u92 Z1645 92),(R Z2646 u123 123),Z3689⟩⟩,⟨⟨⟨Z173,Z3925,Z173,Z173⟩,(R u85 Z1062 85),(R u101 Z1938 101),(R Z2856 u127 127)⟩,⟨⟨(R Z481 u42 42),Z4001,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1228,(R (R (R Z2217 u105 105) u108 108) u123 123),(R Z3311 u127 127)⟩,⟨⟨Z690,Z4090,Z690,Z690⟩,Z1514,Z2435,Z3514⟩,⟨Z819,(R u106 Z1753 106),Z2665,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R u1 Z6 1),(R u1 Z6 1)⟩,Z826,Z1761,Z2676⟩,⟨⟨Z179,Z3931,Z179,Z179⟩,(R u85 Z1069 85),Z1958,(R Z2884 u64 64)⟩,⟨⟨(R u106 Z495 106),Z4007,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u121 Z1271 121),Z2276,Z3317⟩,⟨⟨Z695,Z4098,Z695,Z695⟩,Z1519,(R (R Z2456 u44 44) u64 64),Z3522⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,Z906,Z1817,Z2697⟩,⟨⟨(R Z296 u69 69),Z3948,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1998 101),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z539,Z4025,Z539,Z539⟩,(R u92 (R u91 Z1370 91) 92),Z2343,Z3341⟩,⟨⟨Z723,Z4125,Z723,Z723⟩,Z1545,Z2541,Z3610⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R u1 Z90 1),(R u1 Z90 1)⟩,Z969,(R u37 Z1874 37),Z2778⟩,⟨⟨Z378,Z3967,Z378,Z378⟩,Z1182,Z2043,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z586 u28 28),Z4044,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u92 Z1435 92),Z2371,Z3427⟩,⟨⟨Z777,Z4141,Z777,Z777⟩,(R u91 Z1591 91),Z2594,Z3653⟩⟩,⟨⟨⟨Z139,Z3911,Z139,Z139⟩,(R u92 Z1017 92),(R u37 Z1908 37),Z2814⟩,⟨⟨(R u65 Z443 65),Z3987,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1215,Z2060,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z650,Z4076,Z650,Z650⟩,Z1496,Z2402,Z3491⟩,⟨⟨Z796,Z4157,Z796,Z796⟩,(R u101 (R u65 Z1692 65) 101),Z2653,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z842 1) 21),Z1791,Z2680⟩,⟨⟨Z187,Z3935,Z187,Z187⟩,(R u21 Z1077 21),(R u37 Z1969 37),Z2899⟩,⟨⟨Z502,Z4011,Z502,Z502⟩,Z1288,(R (R Z2299 u41 41) u61 61),Z3322⟩,⟨⟨Z703,(R Z4102 u127 127),Z703,Z703⟩,Z1529,(R (R Z2461 u44 44) u64 64),Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,Z924,(R Z1842 u44 44),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z323 u5 5),Z3953,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1130 21),Z2016,Z3052⟩,⟨⟨Z547,Z4029,Z547,Z547⟩,(R (R u91 Z1393 91) u123 123),(R Z2354 u42 42),Z3380⟩,⟨⟨Z747,Z4129,Z747,Z747⟩,Z1556,(R (R Z2563 u49 49) u58 58),Z3616⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u91 Z980 91),(R u37 Z1880 37),Z2793⟩,⟨⟨Z400,Z3972,Z400,Z400⟩,Z1191,Z2047,Z3186⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4048,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u92 Z1440 92),Z2375,Z3434⟩,⟨⟨Z781,Z4145,Z781,Z781⟩,Z1608,Z2630,Z3660⟩⟩,⟨⟨⟨Z155,(R Z3917 u127 127),Z155,Z155⟩,Z1038,(R u37 Z1913 37),Z2832⟩,⟨⟨Z460,Z3992,Z460,Z460⟩,Z1220,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3304⟩,⟨⟨(R Z668 u69 69),Z4080,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1504,Z2413,Z3501⟩,⟨⟨Z807,(R Z4161 u127 127),Z807,Z807⟩,Z1724,Z2657,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z875 65) 85),Z1799,Z2684⟩,⟨⟨Z262,(R Z3939 u127 127),Z262,Z262⟩,(R u21 Z1085 21),(R u37 Z1974 37),Z2910⟩,⟨⟨Z506,(R Z4015 u127 127),Z506,Z506⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u101 Z2316 101),Z3327⟩,⟨⟨Z709,Z4107,Z709,Z709⟩,Z1536,Z2471,Z3568⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R u65 Z66 65),(R u65 Z66 65)⟩,Z930,Z1863,Z2753⟩,⟨⟨Z335,Z3958,Z335,Z335⟩,(R u21 Z1142 21),Z2023,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z554 91),(R Z4033 u127 127),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u92 (R u91 Z1424 91) 92),(R u106 Z2361 106),Z3399⟩,⟨⟨Z759,Z4133,Z759,Z759⟩,Z1563,Z2573,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3896,(R u65 Z117 65),(R u65 Z117 65)⟩,Z995,(R u101 Z1891 101),Z2797⟩,⟨⟨Z404,Z3977,Z404,Z404⟩,Z1197,Z2051,Z3198⟩,⟨⟨Z618,Z4067,Z618,Z618⟩,(R u21 Z1461 21),Z2385,Z3446⟩,⟨⟨Z788,Z4149,Z788,Z788⟩,(R (R Z1631 u28 28) u64 64),(R Z2642 u123 123),Z3666⟩⟩,⟨⟨⟨Z160,Z3921,Z160,Z160⟩,(R u21 Z1050 21),(R u101 Z1934 101),Z2851⟩,⟨⟨Z471,Z3998,Z471,Z471⟩,Z1224,Z2170,Z3308⟩,⟨⟨Z678,Z4087,Z678,Z678⟩,Z1511,Z2426,Z3509⟩,⟨⟨Z813,Z4165,Z813,Z813⟩,(R u106 Z1749 106),Z2662,Z3752⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z898,Z1809,Z2689⟩,⟨⟨Z286,Z3943,Z286,Z286⟩,(R u85 Z1106 85),(R u101 Z1988 101),(R u121 Z2943 121)⟩,⟨⟨Z517,Z4020,Z517,Z517⟩,(R u92 Z1326 92),Z2329,Z3334⟩,⟨⟨Z719,Z4111,Z719,Z719⟩,Z1541,(R Z2486 u108 108),Z3599⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,Z936,(R Z1868 u108 108),Z2770⟩,⟨⟨(R Z349 u69 69),Z3962,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),Z2030,Z3158⟩,⟨⟨(R u91 Z558 91),Z4040,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u92 (R u91 Z1428 91) 92),(R u106 Z2367 106),Z3418⟩,⟨⟨Z773,Z4137,Z773,Z773⟩,Z1582,(R Z2589 u122 122),Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3906,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1011 u28 28),(R u101 (R Z1904 u69 69) 101),Z2804⟩,⟨⟨(R u1 Z417 1),Z3981,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1202,Z2055,(R Z3207 u122 122)⟩,⟨⟨(R Z644 u5 5),Z4072,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1487 85),Z2389,Z3458⟩,⟨⟨Z792,(R Z4153 u127 127),Z792,Z792⟩,Z1656,Z2647,Z3690⟩⟩,⟨⟨⟨Z174,Z3926,Z174,Z174⟩,(R u85 Z1064 85),(R u101 Z1939 101),(R Z2858 u127 127)⟩,⟨⟨(R Z484 u42 42),Z4002,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1229,(R (R (R Z2219 u105 105) u108 108) u123 123),(R Z3312 u127 127)⟩,⟨⟨Z691,Z4093,Z691,Z691⟩,Z1515,Z2437,Z3515⟩,⟨Z820,Z1754,Z2666,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3776,(R u1 Z9 1),(R u1 Z9 1)⟩,Z829,Z1765,Z2677⟩,⟨⟨Z180,Z3932,Z180,Z180⟩,(R u85 Z1073 85),(R u37 Z1960 37),(R Z2885 u64 64)⟩,⟨⟨(R u106 Z498 106),Z4008,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u121 (R u91 Z1274 91) 121),(R u37 Z2278 37),Z3318⟩,⟨⟨Z697,Z4099,Z697,Z697⟩,Z1520,(R (R Z2458 u44 44) u64 64),Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,Z908,Z1818,Z2699⟩,⟨⟨(R Z298 u69 69),Z3949,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1999 101),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z542,Z4026,Z542,Z542⟩,(R u92 (R u91 Z1372 91) 92),Z2344,Z3372⟩,⟨⟨Z724,Z4126,Z724,Z724⟩,Z1546,Z2554,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z971 91),(R u37 Z1875 37),Z2790⟩,⟨⟨Z379,Z3968,Z379,Z379⟩,Z1187,Z2044,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z587 u44 44),Z4045,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u92 Z1436 92),(R u106 Z2372 106),Z3428⟩,⟨⟨Z778,Z4142,Z778,Z778⟩,(R u91 Z1596 91),Z2613,Z3654⟩⟩,⟨⟨⟨Z141,Z3914,Z141,Z141⟩,(R u92 Z1020 92),(R u37 Z1909 37),Z2815⟩,⟨⟨(R u65 Z446 65),Z3988,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1216,Z2061,Z3301⟩,⟨⟨Z651,Z4077,Z651,Z651⟩,Z1500,Z2408,Z3496⟩,⟨⟨Z797,Z4158,Z797,Z797⟩,(R u101 (R u65 Z1698 65) 101),Z2654,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R u65 Z862 65) 85),Z1796,Z2681⟩,⟨⟨Z188,Z3936,Z188,Z188⟩,(R u21 Z1078 21),(R u37 Z1970 37),Z2906⟩,⟨⟨(R u106 Z503 106),Z4012,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1305,(R u101 Z2304 101),Z3323⟩,⟨⟨Z704,Z4104,Z704,Z704⟩,Z1530,Z2464,Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,Z925,(R Z1843 u44 44),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z331,Z3954,Z331,Z331⟩,(R u21 Z1131 21),Z2017,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u91 Z548 91),Z4030,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u92 (R u91 Z1421 91) 92),(R u106 Z2356 106),Z3384⟩,⟨⟨Z748,Z4130,Z748,Z748⟩,Z1557,(R (R Z2565 u49 49) u58 58),Z3617⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z982 91),(R u37 (R Z1888 u5 5) 37),Z2794⟩,⟨⟨Z401,Z3973,Z401,Z401⟩,Z1193,Z2048,Z3187⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4049 u127 127),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u92 Z1446 92),Z2379,Z3436⟩,⟨⟨Z783,Z4146,Z783,Z783⟩,(R Z1627 u28 28),Z2636,Z3661⟩⟩,⟨⟨⟨Z156,Z3918,Z156,Z156⟩,(R u21 Z1044 21),(R u37 Z1915 37),Z2838⟩,⟨⟨Z462,Z3993,Z462,Z462⟩,Z1221,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3305⟩,⟨⟨(R Z670 u69 69),Z4083,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1506,Z2415,Z3503⟩,⟨⟨Z809,Z4162,Z809,Z809⟩,Z1728,Z2659,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,Z883,Z1800,Z2685⟩,⟨⟨(R Z270 u5 5),Z3940,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1103 85),(R u101 Z1985 101),Z2911⟩,⟨⟨Z512,(R Z4016 u127 127),Z512,Z512⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2317 101),Z3328⟩,⟨⟨Z710,Z4108,Z710,Z710⟩,Z1538,(R Z2482 u108 108),Z3569⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,Z932,(R Z1865 u108 108),Z2764⟩,⟨⟨Z343,Z3959,Z343,Z343⟩,(R u85 Z1158 85),Z2025,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z555 91),Z4035,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u92 (R u91 Z1425 91) 92),(R u106 Z2362 106),Z3412⟩,⟨⟨Z765,Z4134,Z765,Z765⟩,Z1573,Z2579,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3900,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1001,(R u101 Z1894 101),Z2799⟩,⟨⟨Z405,Z3978,Z405,Z405⟩,Z1199,Z2052,Z3204⟩,⟨⟨Z619,Z4069,Z619,Z619⟩,(R u85 Z1475 85),Z2386,Z3452⟩,⟨⟨Z789,Z4150,Z789,Z789⟩,(R (R Z1632 u28 28) u64 64),(R Z2644 u123 123),Z3668⟩⟩,⟨⟨⟨Z161,Z3922,Z161,Z161⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),(R Z2853 u127 127)⟩,⟨⟨Z473,Z3999,Z473,Z473⟩,Z1226,Z2188,Z3309⟩,⟨⟨Z688,Z4088,Z688,Z688⟩,Z1512,(R Z2429 u127 127),Z3510⟩,⟨⟨Z817,(R Z4166 u127 127),Z817,Z817⟩,Z1750,Z2663,Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3825,Z35,Z35⟩,Z899,Z1811,Z2690⟩,⟨⟨Z287,Z3944,Z287,Z287⟩,(R u85 Z1107 85),(R u101 Z1995 101),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩,⟨⟨Z519,Z4021,Z519,Z519⟩,(R u92 Z1328 92),Z2332,Z3335⟩,⟨⟨Z720,Z4112,Z720,Z720⟩,Z1542,(R Z2487 u108 108),Z3602⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,Z943,(R Z1869 u108 108),Z2771⟩,⟨⟨(R Z352 u69 69),Z3963,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1170 85),Z2031,Z3178⟩,⟨⟨Z565,Z4041,Z565,Z565⟩,(R u92 (R u91 Z1429 91) 92),(R u106 Z2368 106),Z3420⟩,⟨⟨Z774,Z4138,Z774,Z774⟩,(R u91 Z1584 91),(R Z2591 u122 122),Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3908,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1013 u28 28),Z1905,Z2806⟩,⟨⟨(R u65 Z434 65),Z3982,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1205,Z2056,(R Z3209 u122 122)⟩,⟨⟨Z645,Z4073,Z645,Z645⟩,(R u85 Z1488 85),Z2390,Z3460⟩,⟨⟨Z793,Z4154,Z793,Z793⟩,Z1659,Z2648,Z3692⟩⟩,⟨⟨⟨Z176,Z3927,Z176,Z176⟩,(R u85 Z1065 85),(R u101 Z1940 101),Z2859⟩,⟨⟨(R u106 Z489 106),Z4003,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1230,(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z3313 u127 127)⟩,⟨⟨Z692,Z4095,Z692,Z692⟩,Z1516,Z2439,Z3517⟩,⟨Z821,(R u106 Z1755 106),Z2667,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3778,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z830,Z1770,Z2678⟩,⟨⟨Z183,Z3933,Z183,Z183⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),Z2887⟩,⟨⟨(R u106 Z500 106),Z4009,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u121 (R u91 Z1277 91) 121),(R u37 Z2285 37),Z3319⟩,⟨⟨Z698,Z4100,Z698,Z698⟩,Z1521,(R Z2459 u64 64),Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3832,(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,(R Z1839 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z305,Z3951,Z305,Z305⟩,Z1128,Z2009,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z543,Z4027,Z543,Z543⟩,(R u92 (R u91 Z1373 91) 92),Z2345,Z3373⟩,⟨⟨Z735,Z4127,Z735,Z735⟩,Z1547,Z2560,Z3614⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,Z972,(R u37 Z1876 37),Z2791⟩,⟨⟨Z382,Z3969,Z382,Z382⟩,Z1188,Z2045,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4046,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u92 Z1438 92),(R u106 Z2373 106),Z3432⟩,⟨⟨Z779,Z4143,Z779,Z779⟩,(R Z1603 u127 127),Z2626,Z3656⟩⟩,⟨⟨⟨Z149,Z3915,Z149,Z149⟩,(R u92 Z1023 92),(R u37 Z1910 37),Z2826⟩,⟨⟨(R Z455 u105 105),Z3990,(R Z455 u105 105),(R Z455 u105 105)⟩,Z1217,(R u106 Z2161 106),Z3302⟩,⟨⟨(R Z665 u69 69),(R Z4078 u127 127),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1501,Z2409,Z3498⟩,⟨⟨Z805,Z4159,Z805,Z805⟩,(R u101 (R u65 Z1704 65) 101),Z2655,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R u65 Z868 65) 85),Z1797,Z2682⟩,⟨⟨Z191,Z3937,Z191,Z191⟩,(R u21 Z1080 21),(R u37 Z1971 37),Z2908⟩,⟨⟨(R u106 Z504 106),Z4013,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u101 Z2310 101),Z3325⟩,⟨⟨Z705,Z4105,Z705,Z705⟩,Z1532,Z2465,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,Z927,(R Z1844 u44 44),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z332,Z3955,Z332,Z332⟩,(R u21 Z1133 21),Z2019,(R u92 Z3096 92)⟩,⟨⟨(R u91 Z550 91),Z4031,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u92 (R u91 Z1422 91) 92),Z2358,Z3388⟩,⟨⟨Z749,Z4131,Z749,Z749⟩,Z1561,(R Z2567 u58 58),Z3618⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,Z985,(R u101 Z1889 101),Z2795⟩,⟨⟨Z402,Z3974,Z402,Z402⟩,Z1194,Z2049,Z3188⟩,⟨⟨(R u92 Z603 92),Z4065,(R u92 Z603 92),(R u92 Z603 92)⟩,(R u21 Z1449 21),Z2382,Z3437⟩,⟨⟨Z784,(R Z4147 u127 127),Z784,Z784⟩,(R (R Z1628 u28 28) u64 64),Z2639,Z3663⟩⟩,⟨⟨⟨Z158,Z3919,Z158,Z158⟩,(R u21 Z1046 21),(R u101 Z1932 101),Z2839⟩,⟨⟨Z465,Z3994,Z465,Z465⟩,Z1222,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3306⟩,⟨⟨Z671,Z4084,Z671,Z671⟩,Z1507,Z2417,Z3505⟩,⟨⟨Z811,Z4163,Z811,Z811⟩,(R Z1734 u42 42),Z2660,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,Z894,Z1801,Z2686⟩,⟨⟨Z284,Z3941,Z284,Z284⟩,(R u85 Z1104 85),(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨⟨Z513,Z4017,Z513,Z513⟩,(R u92 Z1316 92),(R u101 Z2322 101),Z3331⟩,⟨⟨Z715,Z4109,Z715,Z715⟩,Z1539,(R Z2483 u108 108),Z3570⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,Z933,(R Z1866 u108 108),Z2767⟩,⟨⟨Z344,(R Z3960 u127 127),Z344,Z344⟩,(R u85 Z1159 85),Z2028,(R u121 Z3150 121)⟩,⟨⟨Z556,Z4037,Z556,Z556⟩,(R u92 (R u91 Z1426 91) 92),Z2365,Z3413⟩,⟨⟨Z771,Z4135,Z771,Z771⟩,(R Z1579 u27 27),Z2583,Z3633⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3901,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1002,(R u101 Z1895 101),Z2802⟩,⟨⟨Z406,Z3979,Z406,Z406⟩,Z1200,Z2053,(R Z3205 u122 122)⟩,⟨⟨Z621,Z4070,Z621,Z621⟩,(R u85 Z1481 85),Z2387,Z3454⟩,⟨⟨Z790,Z4151,Z790,Z790⟩,(R u92 Z1644 92),(R Z2645 u123 123),Z3670⟩⟩,⟨⟨⟨Z172,Z3923,Z172,Z172⟩,(R u85 Z1060 85),(R u101 Z1937 101),(R Z2854 u127 127)⟩,⟨⟨Z476,Z4000,Z476,Z476⟩,Z1227,(R (R Z2192 u41 41) u44 44),Z3310⟩,⟨⟨Z689,Z4089,Z689,Z689⟩,Z1513,(R Z2432 u127 127),Z3512⟩,⟨⟨Z818,(R Z4167 u127 127),Z818,Z818⟩,(R u106 Z1752 106),Z2664,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3827,(R u1 Z37 1),(R u1 Z37 1)⟩,Z901,Z1813,Z2691⟩,⟨⟨Z288,Z3946,Z288,Z288⟩,(R u85 Z1108 85),(R u101 Z1996 101),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z521,Z4022,Z521,Z521⟩,(R Z1339 u122 122),Z2333,Z3337⟩,⟨⟨Z721,(R Z4113 u127 127),Z721,Z721⟩,Z1543,(R u121 Z2516 121),Z3603⟩⟩,⟨⟨⟨Z87,Z3875,Z87,Z87⟩,Z946,(R Z1870 u108 108),Z2776⟩,⟨⟨Z369,Z3964,Z369,Z369⟩,(R u85 Z1171 85),Z2034,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z567,Z4042,Z567,Z567⟩,(R u92 (R u91 Z1430 91) 92),Z2369,Z3422⟩,⟨⟨Z775,Z4139,Z775,Z775⟩,(R u91 Z1585 91),(R Z2592 u122 122),Z3649⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3909,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1014 u28 28),(R u37 Z1906 37),Z2811⟩,⟨⟨(R u65 Z437 65),Z3983,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1206,Z2057,(R Z3210 u122 122)⟩,⟨⟨Z647,Z4074,Z647,Z647⟩,(R u85 Z1490 85),Z2391,Z3467⟩,⟨⟨Z794,Z4155,Z794,Z794⟩,(R u37 (R u1 Z1666 1) 37),Z2649,Z3694⟩⟩,⟨⟨⟨Z177,Z3928,Z177,Z177⟩,(R u85 Z1066 85),(R u101 Z1941 101),(R Z2880 u64 64)⟩,⟨⟨Z491,Z4004,Z491,Z491⟩,(R u121 (R u91 Z1265 91) 121),(R (R Z2221 u108 108) u123 123),(R Z3314 u127 127)⟩,⟨⟨Z693,Z4096,Z693,Z693⟩,Z1517,Z2444,Z3519⟩,⟨Z823,(R u106 Z1756 106),Z2674,Z3762⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

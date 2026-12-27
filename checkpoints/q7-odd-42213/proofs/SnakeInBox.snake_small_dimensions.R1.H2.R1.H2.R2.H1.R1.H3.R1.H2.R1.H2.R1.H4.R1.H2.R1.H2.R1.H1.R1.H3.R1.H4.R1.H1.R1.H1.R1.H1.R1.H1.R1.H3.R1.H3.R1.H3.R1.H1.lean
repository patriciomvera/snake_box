import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2754677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 57349) (lf 57349)) (lf 7315234829) (lf 114912455614601) (lf 15638012073)) (node (node (lf 927837191354310790) (lf 1179664) (lf 927837191354310790) (lf 927837191354310790)) (lf 837769598330101906) (lf 14027432081) (lf 2056371)) (node (node (lf 981871590655615122) (lf 139650191573046) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026805) (lf 12765696389844703002650) (lf 1148555359906676926)) (node (lf 95119098552453) (lf 1581121) (lf 6913040483) (lf 3162411))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 1679437) (lf 130307497500845)) (node (node (lf 3422724115) (lf 2031736) (lf 3422724115) (lf 3422724115)) (lf 30239992635415) (lf 14430134419) (lf 16712130791)) (node (node (lf 52231030431767) (lf 125358553464916) (lf 52231030431767) (lf 52231030431767)) (lf 139101174472891) (lf 15101173917) (lf 3195139)) (node (lf 56628540153895) (lf 55531042054213) (lf 9003056068993060733092) (lf 3391797))) (node (node (node (lf 13355786375) (lf 3342697) (lf 13355786375) (lf 13355786375)) (lf 26941189333009) (lf 6376005711) (lf 131407143362735)) (node (node (lf 10182836931262867980292) (lf 109961766567966) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12953510057) (lf 1540282755446358086) (lf 8389615675)) (node (node (lf 35736342749201) (lf 138553766936676) (lf 35736342749201) (lf 35736342749201)) (lf 35738356244511) (lf 53332689936415) (lf 3211535)) (node (lf 26940786647049) (lf 954875284611965060) (lf 9076843046387410583718) (lf 3350935))) (node (node (node (lf 110512261111941) (lf 3473785) (lf 110512261111941) (lf 110512261111941)) (lf 12953460905) (lf 8781650092566125265038) (lf 1007667)) (node (node (lf 118208171532435) (lf 105565196386356) (lf 118208171532435) (lf 118208171532435)) (lf 4094124059) (lf 119311441764553) (lf 8389500989)) (node (lf 123705863938193) (lf 106115691372719) (lf 140202699612375) (lf 3211553)) (node (lf 483375) (lf 118210990497927) (lf 136904835916005) (lf 3375433)))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 8560226109437932765320) (lf 68726792429645)) (node (node (lf 82209907429028706310520840) (lf 1277980) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 29140480991253) (lf 15101206673) (lf 9224480056518695862450)) (node (node (lf 33537051025429) (lf 125357211287616) (lf 33537051025429) (lf 33537051025429)) (lf 68723570860061) (lf 1794203) (lf 8523849825)) (node (lf 125906229502117) (lf 4362477601) (lf 1876069) (lf 3309867))) (node (node (node (lf 11074183301) (lf 3342691) (lf 11074183301) (lf 11074183301)) (lf 91277957943850287122137102) (lf 5167947789) (lf 69826438291503)) (node (node (lf 10403111059) (lf 100066027552796) (lf 10403111059) (lf 10403111059)) (lf 1396146124410372118) (lf 186922681647172) (lf 17114783959)) (node (node (lf 86441664369572614550798350) (lf 139652204838996) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115557138605) (lf 16980287645) (lf 3293443)) (node (lf 10847144912193109417990) (lf 55531042021381) (lf 61029808365607) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3211631) (lf 13355901063) (lf 13355901063)) (lf 11215841098488869093392) (lf 5302181903) (lf 16040960177)) (node (node (lf 810733704834072708) (lf 126454441230366) (lf 810733704834072708) (lf 810733704834072708)) (lf 16711688373) (lf 12617996332616565440534) (lf 13946306041455445753914)) (node (node (lf 53328528777233) (lf 139653412798566) (lf 53328528777233) (lf 53328528777233)) (lf 35738356146207) (lf 69825364418639) (lf 3522835)) (node (lf 10920940892388331929608) (lf 47834058006599) (lf 66527500755045) (lf 3522881))) (node (node (node (lf 15944059559941) (lf 3219847) (lf 15944059559941) (lf 15944059559941)) (lf 1466419) (lf 53331750363153) (lf 1666398938913718322)) (node (node (lf 118209782145159) (lf 126455917625396) (lf 118209782145159) (lf 118209782145159)) (lf 3959840795) (lf 136903762043081) (lf 16980549869)) (node (lf 1008894837821505680) (lf 140200686117039) (lf 140202699514015) (lf 3227941)) (node (lf 1532079) (lf 127008023044231) (lf 15638257865) (lf 3162443)))) (node (node (node (node (lf 1409359877) (lf 3211615) (lf 1409359877) (lf 1409359877)) (lf 15906349229) (lf 647245) (lf 16980484325)) (node (node (lf 6493974569610265067656) (lf 1490998) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1387137825643986964) (lf 6107603027) (lf 16712114357)) (node (node (lf 10478020867438799962124) (lf 139650862661696) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 35738221912093) (lf 15101288605) (lf 8523620417)) (node (lf 1026915284316102788) (lf 12953575585) (lf 59930162274341) (lf 3440943))) (node (node (node (lf 1543577607) (lf 3506533) (lf 1543577607) (lf 1543577607)) (lf 12819226791) (lf 1679557) (lf 17114718439)) (node (node (lf 1220629) (lf 125354795368476) (lf 1220629) (lf 1220629)) (lf 12819292327) (lf 186922681532436) (lf 16577650871)) (node (node (lf 105014031999119) (lf 139652339056726) (lf 105014031999119) (lf 105014031999119)) (lf 139101174472861) (lf 1135030266031079580) (lf 3482023)) (node (lf 127005875298439) (lf 125907840344261) (lf 13208337187768711561254) (lf 3506487))) (node (node (node (lf 40134925950983) (lf 3482023) (lf 40134925950983) (lf 40134925950983)) (lf 106114751783057) (lf 14966989007) (lf 130857723298000)) (node (node (lf 30238650327059) (lf 98967321215016) (lf 30238650327059) (lf 30238650327059)) (lf 1116998272919437480) (lf 122609976533143) (lf 17114816731)) (node (lf 10625756967207516225552) (lf 34638307647519) (lf 123710025195735) (lf 3277079)) (node (lf 97318121808009) (lf 56629748359175) (lf 66527500754985) (lf 3293509))) (node (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (lf 3959873587) (lf 14027448521) (lf 2007251)) (node (node (lf 32437673631771) (lf 105565330604086) (lf 32437673631771) (lf 32437673631771)) (lf 16845873339) (lf 136904298930377) (lf 8523735103)) (node (lf 55528357437477) (lf 140200551833775) (lf 15101321433) (lf 3309863)) (node (lf 4094042157) (lf 1646665) (lf 16712016101) (lf 3342667)))) (node (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 1695949) (lf 16980484269)) (node (node (lf 7674638256168252850312) (lf 1753174) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148056213) (lf 14430150867) (lf 16443547861)) (node (node (lf 52229017165847) (lf 136352864600136) (lf 52229017165847) (lf 52229017165847)) (lf 68723570745373) (lf 15101239501) (lf 8120967233)) (node (lf 30239724216359) (lf 12953460897) (lf 13134568226422339960868) (lf 3211569))) (node (node (node (lf 4764917767) (lf 3424615) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 1679501) (lf 17114718383)) (node (node (lf 29139004465157) (lf 139648446742556) (lf 29139004465157) (lf 29139004465157)) (lf 9076653868811560468630) (lf 14295802005) (lf 1121531563521933528)) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (lf 139100905906333) (lf 53332690034719) (lf 3178761)) (node (lf 1384489) (lf 125907571875973) (lf 131407143297191) (lf 3326269))) (node (node (node (lf 9740061023700435124228) (lf 3252619) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686313) (lf 13893165199) (lf 130857454665904)) (node (node (lf 47832447049751) (lf 126455112319016) (lf 47832447049751) (lf 47832447049751)) (lf 136352328220840) (lf 9076770979996205891734) (lf 2072701)) (node (lf 106113677910161) (lf 96114251527134608856825886) (lf 123710025162911) (lf 3522845)) (node (lf 15637749897) (lf 118211393167559) (lf 57731139051561) (lf 3227975))) (node (node (node (lf 25840603750407) (lf 3383707) (lf 25840603750407) (lf 25840603750407)) (lf 12550840499) (lf 123709085556937) (lf 2023635)) (node (node (lf 10404369013426501148690) (lf 125356540198966) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12550824091) (lf 1117015867454554312) (lf 140203773386943)) (node (lf 55528894341157) (lf 9371810785588751548590) (lf 15101272273) (lf 3424553)) (node (lf 3020201997) (lf 12101532526851584983048) (lf 136904835899561) (lf 3391829))))) (node (node (node (node (node (lf 155655) (lf 3359063) (lf 155655) (lf 155655)) (lf 90673421238059478307602444) (lf 119311039013061) (lf 136904835670185)) (node (node (lf 26940249612297) (lf 105562780467216) (lf 26940249612297) (lf 26940249612297)) (lf 1482805) (lf 15101206729) (lf 1859795)) (node (node (lf 981886983818403986) (lf 109964048269376) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026781) (lf 1827035) (lf 1148553160883421374)) (node (lf 125905692598437) (lf 4362592305) (lf 194620404039779) (lf 3195179))) (node (node (node (lf 13221568645) (lf 3195235) (lf 13221568645) (lf 13221568645)) (lf 4228243471) (lf 5436448837) (lf 1135037413527748780)) (node (node (lf 82814444134824463330082835) (lf 2064508) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 34638307581975) (lf 14698569875) (lf 16712130775)) (node (node (lf 52231030431759) (lf 126458065109076) (lf 52231030431759) (lf 52231030431759)) (lf 103916399665309) (lf 16980385949) (lf 3227907)) (node (lf 56627600613383) (lf 46734143692805) (lf 9003074083391570215076) (lf 3424565))) (node (node (node (lf 10134610055) (lf 3178861) (lf 10134610055) (lf 10134610055)) (lf 35737416605737) (lf 7449747535) (lf 1144045712428351662)) (node (node (lf 117108525670547) (lf 117658348077086) (lf 117108525670547) (lf 117108525670547)) (lf 16711688375) (lf 1540282755446358038) (lf 8523833435)) (node (node (lf 53328528793617) (lf 139653278580836) (lf 53328528793617) (lf 53328528793617)) (lf 35738356211759) (lf 69825498701855) (lf 3244303)) (node (lf 10920688686960707141640) (lf 1026932878649892996) (lf 9076870068535266164902) (lf 3375425))) (node (node (node (lf 110512261177481) (lf 3506553) (lf 110512261177481) (lf 110512261177481)) (lf 11879653521) (lf 1712209) (lf 811091)) (node (node (lf 118209782145171) (lf 109963242962996) (lf 118209782145171) (lf 118209782145171)) (lf 8254890043) (lf 136903762043093) (lf 1711436586065690684)) (node (lf 123708011454621) (lf 106115691372703) (lf 140202699612319) (lf 3244321)) (node (lf 163831125229612) (lf 127007083520135) (lf 128108608659657) (lf 3408201)))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 8560262138234951729288) (lf 68726792429613)) (node (node (lf 82209907429036952849072140) (lf 1294366) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 33538661720085) (lf 8265082710607389065360) (lf 16980582645)) (node (node (lf 33537319477269) (lf 126456722931776) (lf 33537319477269) (lf 33537319477269)) (lf 35738221977645) (lf 14698569883) (lf 8523849793)) (node (lf 125905692565637) (lf 11806208975238779502624) (lf 59930430972003) (lf 3326251))) (node (node (node (lf 13221666949) (lf 3375461) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 14027432133) (lf 1648386740300070990)) (node (node (lf 12013756563) (lf 105563585773596) (lf 12013756563) (lf 12013756563)) (lf 1396149973036613654) (lf 186922681647124) (lf 17114783927)) (node (node (lf 86441664369572614550765582) (lf 123159664394326) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139101174472885) (lf 16980222109) (lf 3326211)) (node (lf 127005338443943) (lf 11953868503918762827780) (lf 56631493189671) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3244399) (lf 13356032135) (lf 13356032135)) (lf 11215908654132681342992) (lf 7449862223) (lf 16040927409)) (node (node (lf 954848892909928580) (lf 136350046027806) (lf 954848892909928580) (lf 954848892909928580)) (lf 16711590057) (lf 122610110881991) (lf 17114833147)) (node (node (lf 53330676293661) (lf 138555109113976) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956079) (lf 52232641437727) (lf 3178773)) (node (lf 10920940892388331913224) (lf 56630151028807) (lf 57731273498697) (lf 3547567))) (node (node (node (lf 24740957921293) (lf 3309947) (lf 24740957921293) (lf 24740957921293)) (lf 3691421747) (lf 12396644407632502292552) (lf 2023669)) (node (node (lf 819742003734659206) (lf 136351522422836) (lf 819742003734659206) (lf 819742003734659206)) (lf 8254873627) (lf 123709622493385) (lf 16980484285)) (node (lf 1008911880453079196) (lf 140200686117023) (lf 8265145767599913156766) (lf 3309861)) (node (lf 12483674284) (lf 963883583378350214) (lf 15638257833) (lf 3195211)))) (node (node (node (node (lf 2483101701) (lf 3277151) (lf 2483101701) (lf 2483101701)) (lf 8707709976289488437388) (lf 745549) (lf 15906676941)) (node (node (lf 7674566190327676371080) (lf 1572928) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11363464594523139899412) (lf 5704933395) (lf 16980549861)) (node (node (lf 10478020867438799912972) (lf 123158724870216) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 33538661785629) (lf 16980336853) (lf 8389599329)) (node (lf 1026919682362613892) (lf 12953559217) (lf 13134568226422340206660) (lf 3457327))) (node (node (node (lf 4764803079) (lf 3539301) (lf 4764803079) (lf 4764803079)) (lf 11745419407) (lf 15906480325) (lf 16040911055)) (node (node (lf 29139004465171) (lf 126454307012636) (lf 29139004465171) (lf 29139004465171)) (lf 12819292311) (lf 14564368595) (lf 2039929)) (node (node (lf 8191075032088930599054) (lf 125359358771296) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 103915996946589) (lf 1135026967093543068) (lf 3514795)) (node (lf 819750800968704134) (lf 112713432342661) (lf 13208364209916567142438) (lf 3522871))) (node (node (node (lf 22541129293829) (lf 3359091) (lf 22541129293829) (lf 22541129293829)) (lf 12953460911) (lf 16040730831) (lf 130857723297968)) (node (node (lf 47832446984211) (lf 109962437656616) (lf 47832446984211) (lf 47832446984211)) (lf 136352328237236) (lf 9076798002144061571270) (lf 17114816699)) (node (lf 10625756967207516209168) (lf 69823216672815) (lf 140202833862875) (lf 3244315)) (node (lf 11342749833) (lf 56630687948871) (lf 57731273269289) (lf 3342661))) (node (node (node (lf 918820095555379332) (lf 3441021) (lf 918820095555379332) (lf 918820095555379332)) (lf 3691405331) (lf 15101206735) (lf 2007219)) (node (node (lf 50029859676187) (lf 109963377180726) (lf 50029859676187) (lf 50029859676187)) (lf 12819325107) (lf 1008925627905638600) (lf 69827243532351)) (node (lf 29139809902597) (lf 140200551833759) (lf 15101321377) (lf 3326247)) (node (lf 3288702989) (lf 44535120453701) (lf 15638241481) (lf 3244369)))) (node (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 1794253) (lf 15906480301)) (node (node (lf 7674638256168252833928) (lf 1835104) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9002857884217955877012) (lf 14698586323) (lf 16443547829)) (node (node (lf 52231030448159) (lf 138551887888456) (lf 52231030448159) (lf 52231030448159)) (lf 95509714830349899919622172) (lf 16980386005) (lf 1729451534465105984)) (node (lf 25841275035655) (lf 869299194305052832) (lf 9003074085041039229124) (lf 3244337))) (node (node (node (lf 4765048839) (lf 3457383) (lf 4765048839) (lf 4765048839)) (lf 16040452239) (lf 15906480269) (lf 16040714415)) (node (node (lf 46731190509573) (lf 98966650126366) (lf 46731190509573) (lf 46731190509573)) (lf 12953510069) (lf 9002984002601856041108) (lf 2056315)) (node (node (lf 18144022470673) (lf 139653010145376) (lf 18144022470673) (lf 18144022470673)) (lf 7084401006900703232156) (lf 53332690001999) (lf 3211529)) (node (lf 26940786663461) (lf 125908377247941) (lf 9076870068535266394310) (lf 3244351))) (node (node (node (lf 9740205138888510980100) (lf 3375481) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 106114751766673) (lf 16040845519) (lf 129757943038128)) (node (node (lf 47832446984199) (lf 136350717116456) (lf 47832446984199) (lf 47832446984199)) (lf 1531963) (lf 9076798002144061472918) (lf 8389615725)) (node (lf 123705863954577) (lf 106115691405495) (lf 140202833862863) (lf 3490079)) (node (lf 8560081976655523119240) (lf 127007486189767) (lf 66527500509225) (lf 3260743))) (node (node (node (lf 9961593105863934074886) (lf 3506559) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12148170899) (lf 14027432137) (lf 2023603)) (node (node (lf 87421711769747) (lf 126456051843126) (lf 87421711769747) (lf 87421711769747)) (lf 16845856923) (lf 1794139) (lf 1148555360443678942)) (node (lf 55528894275589) (lf 9371810785588751548574) (lf 15101272225) (lf 3457321)) (node (lf 7315234853) (lf 12101532530700077023240) (lf 128108474212521) (lf 3424597))))) (node (node (node (node (node (lf 141838207991812) (lf 3408215) (lf 141838207991812) (lf 141838207991812)) (lf 11879686309) (lf 8560262142083443769540) (lf 9150634525732254580904)) (node (node (lf 44533509398537) (lf 125353990062096) (lf 44533509398537) (lf 44533509398537)) (lf 33538661834789) (lf 123709085524113) (lf 1859763)) (node (node (lf 981886983952621714) (lf 116561118134336) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064504349) (lf 1794259) (lf 9408965512754617893054)) (node (lf 125906229469349) (lf 4362575921) (lf 15504023779) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3228003) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 7315529805) (lf 1957999)) (node (node (lf 10134659219) (lf 2080894) (lf 10134659219) (lf 10134659219)) (lf 1396149973036711974) (lf 981902380739747986) (lf 16712130743)) (node (node (lf 86440483642843358226989070) (lf 136353669906516) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 139100906021045) (lf 16980287693) (lf 3252619)) (node (lf 56628540203047) (lf 55530236715013) (lf 9003074085041038983332) (lf 3473717))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (lf 26941055115281) (lf 6375989319) (lf 16040960233)) (node (node (lf 117110136283283) (lf 123155906297886) (lf 117110136283283) (lf 117110136283283)) (lf 16711606441) (lf 1540278906820018198) (lf 8523833403)) (node (node (lf 53330676293663) (lf 136354877866086) (lf 53330676293663) (lf 53330676293663)) (lf 35738356211743) (lf 69825364451415) (lf 3408145)) (node (lf 10920940892388331929636) (lf 1026937276964839556) (lf 9076870067985174806694) (lf 3408193))) (node (node (node (lf 756683911430455428) (lf 3539321) (lf 756683911430455428) (lf 756683911430455428)) (lf 12953460881) (lf 53331750395977) (lf 811059)) (node (node (lf 118208171532423) (lf 123157382692916) (lf 118208171532423) (lf 118208171532423)) (lf 4228341787) (lf 123709622509769) (lf 16980599021)) (node (lf 123708011454609) (lf 140200686117047) (lf 140202699579599) (lf 3178789)) (node (lf 1433773) (lf 127008023109831) (lf 128108608659625) (lf 3457353)))) (node (node (node (node (lf 9798992004) (lf 3359067) (lf 9798992004) (lf 9798992004)) (lf 15906218149) (lf 8560262142083443769480) (lf 1639370194458083372)) (node (node (lf 82209907429036952849072136) (lf 1376296) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1387141674136125476) (lf 1728595) (lf 16712114405)) (node (node (lf 33537050976269) (lf 136352327729216) (lf 33537050976269) (lf 33537050976269)) (lf 35738221977629) (lf 15101288661) (lf 8523817057)) (node (lf 125906229436549) (lf 12953575613) (lf 59930162520133) (lf 3391789))) (node (node (node (lf 13221798021) (lf 3391845) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 1712333) (lf 1648378493358686254)) (node (node (lf 14161240211) (lf 109961632350236) (lf 14161240211) (lf 14161240211)) (lf 11437260579116744491030) (lf 1531270608053633044) (lf 16577781975)) (node (node (lf 105014166282391) (lf 126458199326806) (lf 105014166282391) (lf 105014166282391)) (lf 106115557073053) (lf 1135030266031145164) (lf 3350935)) (node (lf 127005875314855) (lf 11953940561512800755716) (lf 13208364209916567371846) (lf 3408183))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (lf 106114751783081) (lf 6375989263) (lf 15906709681)) (node (node (lf 954862087049461892) (lf 138549069316126) (lf 954862087049461892) (lf 954862087049461892)) (lf 16711688361) (lf 122610110881943) (lf 16980599003)) (node (node (lf 10625612834976808796176) (lf 139654620758136) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 34638576148511) (lf 69825364418591) (lf 3227925)) (node (lf 97318121824421) (lf 56630687899719) (lf 57731273498665) (lf 3178821))) (node (node (node (lf 9887797121270329483268) (lf 3342715) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3959857203) (lf 12396576851988690042896) (lf 2056437)) (node (node (lf 963857191810515078) (lf 138550545711156) (lf 963857191810515078) (lf 963857191810515078)) (lf 94905178124558541550665754) (lf 136904298930389) (lf 1139548161054703804)) (node (lf 1351717) (lf 140200551866551) (lf 1843297) (lf 3326245)) (node (lf 1417261) (lf 1035941177416278150) (lf 136904835915977) (lf 3244363)))) (node (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (lf 1433647) (lf 745551) (lf 15906676909)) (node (node (lf 7674638247921714299016) (lf 1638472) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387141674136010772) (lf 6107619411) (lf 16980549845)) (node (node (lf 6936696433977169445004) (lf 125357748158536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570810925) (lf 14698586269) (lf 8389599297)) (node (lf 1026919682631049348) (lf 12953559201) (lf 13134568226422340206628) (lf 3522863))) (node (node (node (lf 4764852231) (lf 3359079) (lf 4764852231) (lf 4764852231)) (lf 16040452263) (lf 13758931085) (lf 16040911023)) (node (node (lf 46731190509587) (lf 136349911810076) (lf 46731190509587) (lf 46731190509587)) (lf 12282290327) (lf 14564368581) (lf 25233924200)) (node (node (lf 8191210140627843104918) (lf 126458870415456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971885) (lf 1826911) (lf 3547567)) (node (lf 1035923583082487942) (lf 125908377215173) (lf 131407277777095) (lf 3359035))) (node (node (node (lf 40134925950981) (lf 3391859) (lf 40134925950981) (lf 40134925950981)) (lf 11879702673) (lf 14966972615) (lf 1071986469257216176)) (node (node (lf 30238650327047) (lf 123156577386536) (lf 30238650327047) (lf 30238650327047)) (lf 136351657132200) (lf 8191327264458147414166) (lf 16846119099)) (node (lf 106113677910173) (lf 69823216672799) (lf 123710025162959) (lf 3277083)) (node (lf 15637749925) (lf 56630687883271) (lf 66527500738633) (lf 3162439))) (node (node (node (lf 918828892453707908) (lf 3539325) (lf 918828892453707908) (lf 918828892453707908)) (lf 11289668611578937106450) (lf 123709085573265) (lf 2056439)) (node (node (lf 10404368998033204142098) (lf 116560447045686) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819325083) (lf 1117015867454570708) (lf 69826438225983)) (node (lf 55528894308389) (lf 140200551768223) (lf 123710025179345) (lf 3375401)) (node (lf 7315267629) (lf 40136939708425) (lf 15638241449) (lf 3342673)))) (node (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 1794255) (lf 139104127590605)) (node (node (lf 1204243) (lf 1867876) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 14295916691) (lf 16443416757)) (node (node (lf 34636696870935) (lf 139651399532616) (lf 34636696870935) (lf 34636696870935)) (lf 106115557187765) (lf 15101239453) (lf 3162371)) (node (lf 56628003282983) (lf 1613893) (lf 9003074085041039229092) (lf 3309875))) (node (node (node (lf 10134560903) (lf 3506535) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 1695823) (lf 140203773452495)) (node (node (lf 46732801187861) (lf 100066161770526) (lf 46732801187861) (lf 46732801187861)) (lf 12282405033) (lf 1761367) (lf 8523849851)) (node (node (lf 35736342749213) (lf 126459138850916) (lf 35736342749213) (lf 35736342749213)) (lf 1564735) (lf 69825498701911) (lf 3178765)) (node (lf 22542605918217) (lf 125907840311429) (lf 9076870068535266394278) (lf 3277119))) (node (node (node (lf 110512261111943) (lf 3408249) (lf 110512261111943) (lf 110512261111943)) (lf 12953460909) (lf 14966972559) (lf 1007715)) (node (node (lf 10256632915856606773254) (lf 139649252048936) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 4228358203) (lf 9076798001593970114710) (lf 8389615677)) (node (lf 123708011454623) (lf 106115691405471) (lf 123710025097375) (lf 3522847)) (node (lf 385069) (lf 113812943986823) (lf 13282196222757368004680) (lf 3293511))) (node (node (node (lf 9961593105864873598982) (lf 3539327) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12550856883) (lf 114912724066449) (lf 2056419)) (node (node (lf 102815008792731) (lf 136351656640566) (lf 102815008792731) (lf 102815008792731)) (lf 9224227824150620029082) (lf 8255168603) (lf 1148555360443678910)) (node (lf 10773348923201055662084) (lf 9371810785588483047582) (lf 1013431976446263456) (lf 3506473)) (node (lf 4094009357) (lf 12101532530700077006856) (lf 16712016073) (lf 3473749))))) (node (node (node (node (node (lf 1106053) (lf 3473751) (lf 1106053) (lf 1106053)) (lf 12685025453) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 82209907356971112272592904) (lf 126453501706256) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 33538661834773) (lf 14027399313) (lf 1728691)) (node (node (lf 1286173) (lf 123158187999296) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 2056411) (lf 8523849849)) (node (lf 125905424130181) (lf 4362575905) (lf 15436906723) (lf 3260715))) (node (node (node (lf 13221601413) (lf 3309923) (lf 13221601413) (lf 13221601413)) (lf 7449468943) (lf 7315497029) (lf 69826438291535)) (node (node (lf 12013707411) (lf 86871887822876) (lf 12013707411) (lf 12013707411)) (lf 1396149973036711958) (lf 1744981) (lf 17114783975)) (node (node (lf 86441664369572614550798358) (lf 138552693194836) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021021) (lf 14295867549) (lf 3260675)) (node (lf 56628540137479) (lf 55531042086981) (lf 1892455) (lf 3506485))) (node (node (node (lf 11208417415) (lf 3342701) (lf 11208417415) (lf 11208417415)) (lf 35737416572945) (lf 7449731143) (lf 16040960209)) (node (node (lf 117110136283269) (lf 125354929586206) (lf 117110136283269) (lf 117110136283269)) (lf 12953493673) (lf 1540282755446259734) (lf 8255135803)) (node (node (lf 35736342732817) (lf 138553901154406) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956087) (lf 52232909938719) (lf 3522833)) (node (lf 10920940888539839889416) (lf 1630279) (lf 1908841) (lf 3440961))) (node (node (node (lf 900812293645844612) (lf 3187075) (lf 900812293645844612) (lf 900812293645844612)) (lf 7084346957107568115856) (lf 44535388905489) (lf 679987)) (node (node (lf 118209782210711) (lf 125356405981236) (lf 118209782210711) (lf 118209782210711)) (lf 8254906427) (lf 136904298930391) (lf 16980598973)) (node (lf 864779649745649808) (lf 106115691307167) (lf 140202699579551) (lf 3195173)) (node (lf 1532077) (lf 118211393151111) (lf 16712016103) (lf 3490121)))) (node (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (lf 12684992653) (lf 8560262142083443753096) (lf 1639378441399271468)) (node (node (lf 97317584773257) (lf 1474612) (lf 97317584773257) (lf 97317584773257)) (lf 1387141674136125460) (lf 5839167571) (lf 16712114389)) (node (node (lf 10478020867438799962132) (lf 138551351017536) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 68723839311925) (lf 16980386011) (lf 8523817025)) (node (lf 810742502202318980) (lf 12953575601) (lf 55531981545509) (lf 3522861))) (node (node (node (lf 1105927) (lf 3457381) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 15906513101) (lf 1648386740299874350)) (node (node (lf 7748434236364146507923) (lf 116558702215196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819292339) (lf 1531270608053633044) (lf 16577781943)) (node (node (lf 122606352326807) (lf 136353804124246) (lf 122606352326807) (lf 122606352326807)) (lf 139101174472877) (lf 1008926177527169180) (lf 3416479)) (node (lf 127005875364007) (lf 117111747322053) (lf 13208364209916567371814) (lf 3473719))) (node (node (node (lf 22541129293831) (lf 3342703) (lf 22541129293831) (lf 22541129293831)) (lf 11879702697) (lf 14027448519) (lf 15906513073)) (node (node (lf 1237015) (lf 139648580960286) (lf 1237015) (lf 1237015)) (lf 105565331554472) (lf 119311441649815) (lf 16980598971)) (node (node (lf 10625756967207516225564) (lf 139654889193596) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 69823216705591) (lf 105785658228184424664121374) (lf 3211543)) (node (lf 11879653543) (lf 47833655336967) (lf 66527500755017) (lf 3227973))) (node (node (node (lf 9887797121271134789636) (lf 3391869) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3557187603) (lf 123709085573321) (lf 2007267)) (node (node (lf 17044376608787) (lf 139650057355316) (lf 17044376608787) (lf 17044376608787)) (lf 12819341499) (lf 136903762026697) (lf 2089087)) (node (lf 29140078370853) (lf 140200551866527) (lf 1585320401457250336) (lf 3211559)) (node (lf 3288703013) (lf 1035945575865442438) (lf 136904835915945) (lf 3293515)))) (node (node (node (node (lf 2483200005) (lf 3342687) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 181425459019852) (lf 16980484301)) (node (node (lf 7674638256168252850316) (lf 1736788) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685058213) (lf 6107586579) (lf 16980549813)) (node (node (lf 34636831121431) (lf 126457259802696) (lf 34636831121431) (lf 34636831121431)) (lf 68723570810909) (lf 16980336797) (lf 8389402689)) (node (lf 1368103) (lf 106115557105825) (lf 13134550210374361710628) (lf 3178801))) (node (node (node (lf 2617434119) (lf 3408231) (lf 2617434119) (lf 2617434119)) (lf 12819226767) (lf 1941709) (lf 17114718415)) (node (node (lf 46732801122323) (lf 138548935098396) (lf 46732801122323) (lf 46732801122323)) (lf 16577388711) (lf 14564368533) (lf 16712114409)) (node (node (lf 8191210140627843072142) (lf 136354475212896) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139100905971869) (lf 53332690034775) (lf 3383707)) (node (lf 1035927981531652230) (lf 117111478853765) (lf 128108608413863) (lf 3178813))) (node (node (node (lf 40134926016521) (lf 3539315) (lf 40134926016521) (lf 40134926016521)) (lf 106114751766697) (lf 16040714439) (lf 130857723101360)) (node (node (lf 47830836371463) (lf 125355600674856) (lf 47830836371463) (lf 47830836371463)) (lf 136352328237224) (lf 9076798002144061571222) (lf 1144052860663316666)) (node (lf 123705863954589) (lf 96114251527134608856891438) (lf 140202833862871) (lf 3490077)) (node (lf 11879653513) (lf 12027736546106405347334) (lf 66527500738601) (lf 3211591))) (node (node (node (lf 25840603766799) (lf 3359103) (lf 25840603766799) (lf 25840603766799)) (lf 12282405043) (lf 14027448465) (lf 2023651)) (node (node (lf 10404369013426366930962) (lf 123157516910646) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16845889723) (lf 1117012018962530504) (lf 14093884496544365527102)) (node (lf 55528088969221) (lf 7084410014100092207262) (lf 123710025179297) (lf 3408169)) (node (lf 4094009381) (lf 12101532530700077023300) (lf 136904835899593) (lf 3375445)))) (node (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (lf 3154436111) (lf 14631420108) (lf 139104127590573)) (node (node (lf 1543675923) (lf 1884262) (lf 1543675923) (lf 1543675923)) (lf 34638307680279) (lf 14698602707) (lf 17114800375)) (node (node (lf 34636696838159) (lf 123159530176596) (lf 34636696838159) (lf 34636696838159)) (lf 106115557187741) (lf 16980385997) (lf 3187075)) (node (lf 30239321546759) (lf 46734412161093) (lf 8707908163813707907236) (lf 3375413))) (node (node (node (lf 11208302727) (lf 3539303) (lf 11208302727) (lf 11208302727)) (lf 35737416622121) (lf 5436465223) (lf 140203773452463)) (node (node (lf 46732801122309) (lf 105563719991326) (lf 46732801122309) (lf 46732801122309)) (lf 16711606453) (lf 52232641372183) (lf 8389615707)) (node (node (lf 53328528793629) (lf 136354743648356) (lf 53328528793629) (lf 53328528793629)) (lf 35738356244535) (lf 53332690001951) (lf 3244301)) (node (lf 26940786663433) (lf 125908377182341) (lf 8781695141208057757862) (lf 3326271))) (node (node (node (lf 110510650499205) (lf 3449251) (lf 110510650499205) (lf 110510650499205)) (lf 11879686289) (lf 16040714383) (lf 1007699)) (node (node (lf 10256777031044682629126) (lf 100067638165556) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4094124083) (lf 123709622509781) (lf 68727732019261)) (node (lf 106113677893777) (lf 140200686117051) (lf 140202833862815) (lf 3178785)) (node (lf 483373) (lf 127008023060679) (lf 15638257893) (lf 3342663))) (node (node (node (lf 113811198713999) (lf 3342721) (lf 113811198713999) (lf 113811198713999)) (lf 12282388627) (lf 15101206733) (lf 2056403)) (node (node (lf 120407194837147) (lf 138550679928886) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 8255135771) (lf 1148555360443547838)) (node (lf 10773348927599370608644) (lf 9371806279240076607646) (lf 1859683) (lf 3522857)) (node (lf 7315365933) (lf 119311039013063) (lf 16712016041) (lf 3490133))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13024a8c3cd0981 0x130a4a9c3d30a76 0xda40f54955891e 0x21c4416435f86be) (w 0x1aa42b284d292af 0x256e43c880292b3 0x1ec42d886650551 0x202439887331076)) (q (w 0x174c0d084c7100e 0x21e43d54731879a 0x21be438886e92bb 0x167e2cf866f0b49) (w 0x78c1a981990549 0x1c943b2878502fa 0x1438e87230e3e 0x19ec34285bc8b4b))) (q (q (w 0x19e433f86fa92bf 0x258e33384c292c3 0x3644b2c26b054d 0x25a624784aa92cf) (w 0x21da4b5c6a909ad 0x74c14d487790f2 0x123c06c84c492db 0x135433c84da92df)) (q (w 0x25c62aa83d909ab 0xede06383b70975 0x25ce11882b1036d 0x25d6476861111cd) (w 0xd761ae836703d5 0x225a4bbc5810b59 0x25e6450889509de 0x228444a84f11135)))) (q (q (q (w 0x200c43c87f692f7 0x1cdc429866892fb 0x25fe34586b890a7 0x7aa4c0c68f0d71) (w 0x217c3d1498386ea 0x20ec42888068f47 0x261e4ae879e930b 0x1fe24c4c6630b2d)) (q (w 0x17dc450498b90e2 0x224a4c6c895113a 0x263e448888d0582 0x3e240dc81d1035) (w 0x3e2175c4ff05d6 0xf7c26c44ff83c2 0x224c16688a09323 0x217c3fd4993911a))) (q (q (w 0x223416388928ff7 0x265e36586ec932b 0x1aa42b383e109b5 0x155c1f084d489b7) (w 0x266e2e489329333 0x7aa3a7c74f01b9 0xd7c494425784ae 0x88c10f82a4933b)) (q (w 0x26863d582a4933f 0x1bb24d1c26b0521 0x1d5a4d2c6730d02 0x1a5449247578e66) (w 0x20543f749258d16 0x269e0f184170f12 0xcbc4d4c63903d5 0xf8400649ab8642))))) (q (q (q (q (w 0x78c396878a935b 0x1e84438885c8f17 0x26c63328596935f 0x26ce205842b0819) (w 0x1e9a4dac8710f41 0xa444dbc7ff103a 0x26ee13589b9895a 0x26f641788510ff9)) (q (w 0x7aa4dfc597095a 0x1a7c4bf436d86da 0x1c5c45288a31383 0x270e45089930e22) (w 0xa4e1498667095d 0x21723ffc81d0ffd 0x21e441a49c59316 0x19424e4c82b138f))) (q (q (w 0x27242d849cb8c22 0x273628b841e9393 0x107a3c4c78903c5 0x115428189cf8862) (w 0x148c44449d18afa 0x186412c865a93a7 0xa9c39787ac93ab 0x275e4d1826b0f42)) (q (w 0x22423d1c7a310e5 0x276e44789d9857e 0x1dda4eec3470549 0x1f1a3d0c7a110e2) (w 0x16823bcc77910be 0x1b5434447c7876a 0x2786333828e93bf 0x1a844f1c4ef0d71)))) (q (q (q (w 0x222a4f2c68f0b6e 0x5b40e24145828a 0x27a635086b893cf 0x1bea4f5c68f0b6e) (w 0x229445189ed8d96 0x27be35087110e2e 0xb0c0d9822b0cb1 0x27bc4c988930372)) (q (w 0x15c44049ef8d66 0x27ce42c872293e3 0x7aa4fac0050f0a 0x1fb24fbc325066a) (w 0x27ce20b800513e6 0x1fb24fcc26b0519 0x11544f749fb90b2 0x27ac27183eb089e))) (q (q (w 0x16e42db804b13ca 0x27ae29e84c093cb 0x27be3fc88710fc5 0x7aa4fec26b0549) (w 0x27324ffc3270672 0x5d42cb49cd8a56 0x4cc17a83789403 0x1cb43954133826e)) (q (w 0x2be13d80ae85eb 0x20b425486630b25 0x1a221bcc72f0ff2 0x2074404472b84fa) (w 0x712416c7b10e5b 0xd1c4fe4a0382ea 0x281e3668688940b 0x228a504c0bd0955)))))) (q (q (q (q (q (w 0xf6c4e68a0b8e12 0x15b435086b909e6 0x282444484bd0b6e 0x130440187370fee) (w 0x225c24783c70a7a 0x1a2c505480393ca 0x224a401c803141b 0x28461648a0f8e22)) (q (w 0x200e4018a13911e 0x122a50aca0b1149 0x56432c8653085e 0x166250bc56d026e) (w 0x22741d081750bb2 0x20ac32986070c22 0xd5415287ab0e6e 0x8ac50a8a171116))) (q (q (w 0xb340d982330462 0x9ac38888931326 0x12c0cb86b3053a 0xf7c44a83e50b72) (w 0x226435c84cb099e 0x284c2db86a11006 0x8ce4f28897114a 0x8cc44882c3141d)) (q (w 0x17642cb4233914a 0x283411944cf82ea 0xffc32c4233914a 0x132c401c3eb0f57) (w 0x8c4115870308aa 0xffc1f54a138366 0xb0c5094a178996 0x1ae438b8893059a)))) (q (q (q (w 0x16e42db804b0d42 0x285c4e14a138466 0x6cc12e81b90cb2 0x1c5c449836506be) (w 0x285e11884550096 0x202439987b113f9 0x1bf2399c33d0982 0x284c33686fb142e)) (q (w 0x16e42db86a10d66 0xb2c4474a138466 0x6cc2478733142f 0x14d411888991122) (w 0x1bec37e84cb0562 0xf1c34586cb0d72 0x228a399c04b032e 0x225c11987331426))) (q (q (w 0x16e42db86a113ca 0x24241d089028467 0x2796309859a8e67 0x107a509c48f0981) (w 0x1964329844f0c36 0x196410486509433 0x286e33686b88413 0x287638186fd0996)) (q (w 0x287e34784e30d71 0x188a510c82d098d 0x6ca511c6510412 0x822512c22b039e) (w 0x1b4c0f54a2787fe 0x28ae41682a89453 0x12a23f3c81d0fcd 0x1fec4394a2d8742))))) (q (q (q (q (w 0x1c9439180048ff7 0x1c9639b89a08e47 0x12aa39bc68d0b35 0x268614888738cce) (w 0x28be118822b0735 0x194c32c842f0c45 0x28c607e81348c47 0x1dfa519c49f13bd)) (q (w 0x1cd43d9477f8e6a 0x28d60d581ea8f67 0x78a39ac7350f51 0x1e140f147a993ea) (w 0x27d633282a48f0b 0x7aa3f6c7ed082d 0xc8c0f5431d863a 0x10b432843238666))) (q (q (w 0x28de4ab87768667 0xa023f2c8510fc9 0x27bc25640ab8156 0x1cbc3fc84b08503) (w 0x28e630f859c93df 0x1251dc39d0959 0x12aa38ec71f0e3a 0x1e7a38fc72f0ff2)) (q (w 0x21443bd472f92b6 0x28f651584c48ef7 0x131a51fc3650df9 0x9f417e4a41819e) (w 0x29161a282aa9487 0xaa2523c6cb0df9 0xefc2d04a4984d6 0x292e33384c4877f)))) (q (q (q (w 0x29360ba85d9038d 0x1dd2527c36f0e09 0x126426b4a5190f2 0xbec17c868894a7) (w 0x293e3698a4e85f7 0x2956156882d0989 0x1ae218ec3290639 0x1c0c33684551006)) (q (w 0x6cc1188a1d0dfa 0x28a2401c04b144a 0xa3a52bc6d11432 0x79c3114987930e) (w 0x1ae41bb868b0d1a 0xfac37e84f10abe 0xb3452b86fb08aa 0x16dc51288030356))) (q (q (w 0x226c02585b90d42 0x286c37d41ab8466 0x6ac44d855709ce 0x8cc2dc85b70d42) (w 0x1ae451383ea8357 0x1c0c3368a2908aa 0x6bc1588a1d0dfa 0x16dc02586a10356)) (q (w 0x7120d5c8a50b72 0x19942ca45b78efe 0x10bc32948038522 0xf6c2794a1b8cb2) (w 0x197437b4a1d87ca 0x198c2d64a278b5a 0x19141094a57898a 0x16142e04a5984ba))))))) (q (q (q (q (q (q (w 0x134a52dc6a10bc2 0x15442694a5d8aaa 0x128426c4a5f893e 0x1bfa530c6b101c6) (w 0x298e35883650aae 0x2554532c97d0955 0xc7c19681ea94cf 0x29a62af86fe863f)) (q (w 0x16c2535c871106d 0x120c2074a6d8cc6 0x29c62c285bc94df 0x201c15686670991) (w 0x20f42d842ad8f5e 0x20264048665103a 0xa4e05e83170525 0x2026262880914a9))) (q (q (w 0xd5406c854d0559 0x1fee3fd86e2855b 0x20ea41ec9bd0b25 0x29ac3fc483b90a2) (w 0x26f6239857c8ff3 0x15f252ac5590af9 0x20d2535c4730aaa 0x25f4254483594a2)) (q (w 0x29ce1e385c494a3 0xa4e3fe87a50525 0x20ba53ac9b7095d 0xf1c2e0482f90a2) (w 0x29b42624a77832e 0x29ee07e82fc94f3 0x245a529c4df14a5 0x1bb253ec5db0ba2)))) (q (q (q (w 0x1c1c4934a7f8c22 0x2a0e02085c09503 0x1712542c67d0df9 0x2a1e35385850c62) (w 0x1962544c6310df5 0x12545c5f30906 0x15c1fe42f585ea 0x2a36383890087fb)) (q (w 0x28fe336866b147d 0xdb2547c3cd1011 0x2944261436d86e2 0x16ba1b8c48f0742) (w 0x155c4b54a518b02 0xa0614083f89523 0x1f22549c2f10d11 0x16042d847c98f96))) (q (q (w 0x1bf254bc3cd152b 0xdc444e4a999452 0x20e642f88389537 0x217e30983b10b35) (w 0x2a76197832103d5 0x299a54fc5850b75 0x1f2c3ae4a67891e 0x1bfc31c8a288ebb)) (q (w 0xcf437f4aa18e06 0x2a8e33086bb054e 0xeb420b89fb0f9d 0x293c4c18aa093f7) (w 0x23fa4c1c6a70c62 0x168a527c8cd01b2 0xdbc37f4aa58cfa 0x1c0a553ca2903d6))))) (q (q (q (q (w 0x23ea380c7010cea 0x2502381c8c901b2 0x25c2554c91b0742 0x1a8c50f497189ca) (w 0x2ae17c80aa943f 0x136a17cc4e51331 0x1a643e340e581ca 0x1f1e3498a3889b7)) (q (w 0x2a5a1dfc699077d 0x36452249998b96 0x1ca639480049473 0x12390c7210009) (w 0x1d2405140058e4e 0x1c9e3c081e28147 0x78a3a4c78303c5 0x1e3410141e38f0e))) (q (q (w 0x80e3c782028f03 0x8a23c1c7930451 0x1e5411447878f22 0x9d63ce82748453) (w 0x105a176c7b505d9 0x1fac20b478d8fd2 0x1e463f784168f1f 0x140220bc7f1082d)) (q (w 0x203c2804793901a 0x1e5641285828a03 0x160a3cec8290b05 0x209c2c147b59046) (w 0x160e41085828fd3 0x19a23f5c8550cd1 0x21b4364466990ae 0x1b2643586c88fdf)))) (q (q (q (w 0x1e4a176c87905d9 0x21c43c0479390f2 0x140643885008f03 0x1e0a3f5c8710fd5) (w 0x20743ad478390a2 0x1d663e587588eb7 0x28a3a3c7cb0e8d 0x1f2c10140a38f96)) (q (w 0x8a63e582288407 0x1c9a3e5c8670fa9 0x219c3c6472790ce 0x160e43385828f1b) (w 0x1c823b3c8690ecd 0x21a43a4472190d2 0x1e3e434878e8e93 0x1d323dac8690f69))) (q (q (w 0x21643b4474d90b2 0x1f3e42c87ce8ed3 0x1e523eac8590fb1 0x21343ed479590b2) (w 0x1642680048fb3 0x1f420f1c84d03c5 0x20543ee47d1902a 0x1ca640a87288fb7)) (q (w 0x1efa3c8c8150f21 0x1f043b647bf8f82 0x1dce3e087728edb 0x200a3dcc7c10f71) (w 0x26c414647c182ea 0xc3c45b47dd82ea 0x175c48a47f1861a 0x9b43d448038bb6)))))) (q (q (q (q (q (w 0xa54147817304de 0x17cc1da840e901b 0x255c3ee480f8906 0x255c2ca47dd936a) (w 0xd1406c82a6902b 0x208635785c0903b 0x1942411c7b3054d 0x107a412c61308fe)) (q (w 0x20a62a988278ab6 0x1032426c39d0975 0x269a428c4830c02 0x16542cb81f5084e) (w 0x238c1e688e890ab 0x17ac318865290af 0x1bfc11c837690b3 0x1e42433c6cb13da))) (q (q (w 0x253a434c54b0a8e 0x246a435c7150e1e 0x259a436c9410baa 0x21c61a2826b130e) (w 0x27ca43cc7cd0755 0x25324c3c4930922 0x68c3d449b18e12 0x1b2c37f419d833a)) (q (w 0x5b40cb81c4948b 0x96c12881ea952f 0x96e0d08a5084a3 0x2212555c27914f5) (w 0xa9a442c8c702b2 0x1aa45224aad84e6 0x24041b588bc955f 0xd8c1b288ce9563)))) (q (q (q (w 0x163442943639562 0x159c1b58aae9563 0x2ad621a80749567 0x256255bc1a10b61) (w 0x144c20f4ab987b2 0x2af60cf82a89577 0x1ef255fc36b0735 0x78e16e835903c6)) (q (w 0x265a1dbc69d076d 0x9dc16b47bd8c32 0x18641af4ac18536 0x2b160aa8abe9587) (w 0x1e363c688430c1d 0x2b1e12587270f2d 0x183a564c34f0549 0x9c45644acb83ea))) (q (q (w 0x2b361b98a449593 0xaaa567c6650b61 0xa92568c219042e 0xe9c1bc4ad38432) (w 0x56455f46098c12 0x2b5e318865695ab 0x294256cc0390b61 0xa6a56dc21b042e)) (q (w 0x20bc4304add8656 0x2b7e2c086b50b2a 0x12ac25883a7130d 0x2b6601b8ad895c3) (w 0x1bfa571c85d0d69 0x1b2c1b986a90ace 0x243c45f891111e2 0x2b9e33282a695cb))))) (q (q (q (q (w 0xa92574c4230755 0x2b0c4cb4aeb867a 0x2bbe173835895db 0x164a578c6310cb1) (w 0x27dc14d4af38b02 0xcac4cb4af58d2e 0x218435a4af78d2e 0x1e2c4234af98ef6)) (q (w 0x1c0257ecacb15f7 0xf7c2dd4aff8c62 0x1652580c6310bd2 0x5c0e34b038afe) (w 0x1c163188704960b 0x7aa583c70d1221 0x1b40884b0984a6 0x1c64389890e9617))) (q (q (w 0x2c3e31b89ec961b 0x1ef634b83350f79 0xe6a588c437132d 0x5545508b1384ba) (w 0x90c3c44b1586d6 0x6bc2de4b17847e 0x1c5c4864b198c6a 0xf8407484d89637)) (q (w 0xdb437f4b1d8d62 0x137258fc6cb0f7a 0x4243c94b218932 0x2c9624884a89647) (w 0x196a593c7111299 0xd7c5504b29885a 0x2cb641a81c89657 0x7c42ca865d0dc5)))) (q (q (q (w 0x21bc4ab81f503de 0x94c1af8a98965f 0x28dc0e34a9984ba 0x28de2c081a10b2e) (w 0x56613281590735 0x173412d84470b61 0x286a598c1a10b02 0x18c454c85e90c62)) (q (w 0x33c1e384d49667 0x2cde231856e966b 0x2ce62f483df0819 0x2cee238847b083d) (w 0xf0e25d84310785 0x2a9a59ec6cf0dd9 0x1ef455789ed0472 0x27dc30c86ec967f))) (q (q (w 0x273c25d4b4183d6 0x1bec33e85bc939f 0x16ea5a1c5e70c62 0x18c411986fb0cfa) (w 0x20fa5a1c5e71686 0x2d1e1528b458f66 0x1dd25a4c3751541 0x1de41c547258e4a)) (q (w 0x68459685b08ef3 0x2c22596c5cd0b02 0x1ef41af4b0984ba 0x2d361ec841e9697) (w 0x26ce4d983c50815 0x17042dd82350365 0x10340118404969f 0x2d4e1e2840496a3)))))))) (q (q (q (q (q (q (q (w 0xaaa5aac0c50975 0x11f42034b57819e 0x135202fc05f0766 0x1bf223ec3e101d2) (w 0x95451481eb06de 0x18dc511425f84be 0x2d6e31c86fc96b3 0x2d7631c83750df9)) (q (w 0x1ae212fc25f0cb1 0x158c2974b5f8d3e 0x2d8e31785ac96c3 0x2d9641887ff0951) (w 0xa925b3c1b703b5 0xaa25b4c343034a 0x10fc2d64b6b834e 0x158426944438886))) (q (q (w 0x2c063548b0096db 0x16ec0d5c1ab0b79 0xfb25b7c69f0dde 0x16d62da8b7188ae) (w 0x12422a84d107d5 0x26400e807496e7 0x11bc2be401d812e 0xdf204cc55d012f)) (q (w 0x2021bdc37b03d2 0xfba1bec45d0086 0x1a3c25d445d88aa 0x2dde3558a4696eb) (w 0x6425bcc20d132d 0x2dee376820d0c22 0x1b8a5bec4a50d11 0x1ffc2574b7f8cbe)))) (q (q (q (w 0x1a9c3188a989703 0x2a0e01f8a829707 0x6d25c2c6130cb5 0x2e1e02582350b72) (w 0x23625c4c0d912a9 0xeb25c5c8d30b9e 0x25425c6c71d0f9a 0x6242ce4a6d94da)) (q (w 0x3645334b8f8c2a 0x16ec11985bc9723 0x2e562c2859c9727 0x2e5e2f085850e6d) (w 0xdf4076803d0129 0x3b609784cd02d2 0x1a842f085851725 0xdf64c285b0825f))) (q (q (w 0x295a5ccc69f1489 0x6d252bc95b138e 0x1f841fd4b9b8456 0x2e76241865a8fc3) (w 0x25525cfc83d0959 0xe842584ba18a6a 0x2e96241857c9747 0x16143444ba789ca)) (q (w 0xa3a5d5c68d1753 0x17dc35c4bad84d6 0x2ec64c584a8975f 0x2f450489b7051d) (w 0x2ed631c87009767 0x4de380823b026d 0x256c5dbc85b0d69 0x1c1635387049773))))) (q (q (q (q (w 0x18f45ddc3db0b75 0x1a9c5444bbd8d4e 0x2efe2ad87009513 0x29d41474bc18c6e) (w 0x29fe3498a7e94eb 0x63a5e1c0bd051d 0x1ab44c84bc5841a 0x2f1e1da84ba9323)) (q (w 0x1c025e4c55f0e01 0x2d4a5e5c6370ad2 0xcbc3764b5396a2 0x2f3630f86930d96) (w 0x20ca411c8231015 0x1b2c5ae4bcf8b6e 0x1b2c1ba8a6897a3 0x11d42be4bd38d3e))) (q (q (w 0x2f5639a883288eb 0x2f5e26b845509b1 0x2f6635184e309ad 0xa3a5edc5fd16bd) (w 0x2f625eec8530f3e 0x18dc3804bdf8aca 0x2f8e5ae81ea97c3 0x1ae25f2c26b0fd5)) (q (w 0x2fa63508be78bce 0x1ae25f5c5e113d1 0x12426b4bed8be2 0x12642718bef89a6) (w 0x1d6c3d84bf18d46 0x1a2c35186b897e7 0x2fde29583c097eb 0x2fe635184e70d71)))) (q (q (q (w 0x4125fdc04709b1 0x1a845a141058a12 0x1a3454189b29687 0xf8c35c866f0d1e) (w 0x26ce35080070bda 0x1672541c63116dd 0x19dc5fec6ed052e 0x2ffe30886b90cea)) (q (w 0xa3a5e3c699178d 0x176c35a4c01862e 0x2cfe3548b3e9807 0x301633a867f17dd) (w 0x49e0938bf3054d 0x2e9a5f9c26b1801 0x175c35a4c018aae 0x2cf63088b3c980f))) (q (q (w 0x195a604c6310ca1 0x271435a4c0b845a 0x1cbe397828e938b 0x303622884530e01) (w 0x4d2607c49f17dd 0x1b2c53f4c11867a 0x1b2c19b8a7e9827 0x305e2388658982b)) (q (w 0x306632d84530ca5 0x11c42f983b50809 0x18ec3294c1b87b2 0x307e0dc8604983b) (w 0x195a610c3ed09a5 0x127c26b4c23981a 0x309e341859a984b 0x1a0c2d08bc50b35)))))) (q (q (q (q (q (w 0x18542cf4c298ce2 0x30b635882b89857 0x2c3a566c6ab1599 0x18542ce4b0f8ab6) (w 0x2d4421983c4985f 0x11cc5ac4c31880a 0x258c1544b598832 0x2aae1b78aaa9867)) (q (w 0xaa419f809f0f51 0x95a61ac2a516d2 0x1041f7424d849a 0x95e202840f08ae) (w 0x12e601584b90789 0xfe261bc6a70b75 0x26641e68c39837a 0x1cae357872a9877))) (q (q (w 0x30f631886a70b85 0xf024c0c4ed1301 0x31060168c3f8862 0x31162cd8c438b3a) (w 0x2afa623c02d031d 0x2fc17a4abf82ba 0x11e420f4c49816e 0xdb45bb447988de)) (q (w 0x312e4b182a696ef 0x2db6354849f16d9 0x19bc33e83310dd9 0x36c55e817c989b) (w 0x1e243c287290ed2 0xaa401d84c4989f 0x219442d87b312b6 0x10fc1eb4c5181b6)))) (q (q (q (w 0x1ec4396895498a7 0x315e4b380d918ab 0xf344cc8985098d 0x316e1d0859698b3) (w 0x1652538c1af14e1 0x27142554c5d8c0e 0x1aa42ab8a44938b 0x2ede4ae8bb698bf)) (q (w 0x29fa630c6a714d1 0x28ac2614c638cea 0x1f1e0c487c69457 0x319624c84e1178d) (w 0x319e31886a7148d 0xf02634c5e717f1 0x174435a4c6b8866 0x31be22b83ea98db))) (q (q (w 0x2d7a60bc637182d 0x1ae2638c68f09de 0x1ffc2554c7389e2 0x12d45cb4c758f4e) (w 0x31e639a883e98ef 0x29c2571c9b515c5 0x9f453d4a718d5e 0x19bc35b8a8298f7)) (q (w 0x2a0e2f38a828d6f 0xf02426c0b11099 0x11fc32d4c7d805a 0x12242be4c7f8c2e) (w 0x3fc36b86889903 0x12e207fc2fb0156 0x1a2c4cb44b98862 0x2f6624c8bd88daf))))) (q (q (q (q (w 0x2a52407c4eb101d 0x99456a4a958b92 0x2e4e3508b9295ab 0x1bfa5efc49917bd) (w 0x1a4c59e4c838d3e 0x2eae3508baa967b 0x2b7a60dc4e11835 0x1aac58f4adf8b92)) (q (w 0x2cce3538b32963f 0x28da5a0c6971681 0x15dc0764a378b9a 0x16fc33b85c281db) (w 0x96e2e6825a8aef 0x16fe2e885d71279 0x2e2a2e1c5811401 0x27c444a4a0194fa))) (q (q (w 0x2e2e4c58a2c93e3 0xb7404f8ad90f51 0x714148828d0432 0x1dfc39a89fd0552) (w 0x32160d0826b0f66 0x32140e281f10519 0x684135877f0e6a 0x89439281c4990b)) (q (w 0x96c0d085cd15b6 0x2b6404f87288e4b 0xa442cb82a90032 0x1dd44da895712ba) (w 0x5d42c0826b0eee 0xa42643c1a10b9a 0x9ac39a8c850022 0x1afc2498668990b)))) (q (q (q (w 0x109c56587290756 0x165442a801507ea 0xcc64288330b2e 0x210c64381c7038a) (w 0x2cc43c487270fa2 0x16040d085cd0b62 0x1c960ba826b0e4a 0x125e36384970cd1)) (q (w 0x1b041d589870cd1 0x109c3f6878d0f9e 0x1c7424888788757 0xeac36384970cd2) (w 0xfd421381f50e4a 0x321441985970b2a 0x71c01981c51662 0x16040d085cd0b62))) (q (q (w 0x125e3ce88528757 0xa52392c17b0521 0xbfc25587cf936e 0x2f4455348438dda) (w 0x21e6201865090ab 0x2662643c5870d11 0x30ec2cb47f98ff2 0x1ff44e387e5105e)) (q (w 0x16042478a2d0fee 0x25744ad8c329877 0xa445ea85969867 0xb7416f82a497ab) (w 0x27d64fa85ae85bf 0x16b2644c21b0432 0x96c46a4c8b879a 0x322a46ac8f7126a))))))) (q (q (q (q (q (q (w 0x1b2c3824c8d8b02 0x323e28f841e8e0b 0x324e5878c918a1e 0x153a46ec5d711b9) (w 0x325e3c78c959022 0x137264cc3cd0989 0x12a264dc6a9093e 0x9cc1544c9d971a)) (q (w 0x1d2c0604c9f81a6 0x11041fd474b8e3a 0x5fa650c3c91426 0x30cc42d4ca383de) (w 0x2ee65dc89549867 0x150e2a1853f1261 0x150c461853d119d 0x1c4c386894e8a87))) (q (q (w 0x233e4d8894a9187 0x1d2a498c7071275 0x1372652c0d301b6 0x1f02653c6a90aae) (w 0x10426a4ca992ae 0x364155403d807a 0x1f7c1eb4cab86aa 0x15142a489a6995b)) (q (w 0x32c61bc885c995f 0x32ce11e84630cb5 0x32d645084e31131 0x32de47c85c911f5) (w 0x105a03dc07b0251 0x109c3074cb99892 0x5d42c085c30b2a 0x83410286549977)))) (q (q (q (w 0x32fe38e8738997b 0x2522660c69f13d9 0x1942661c69f0d42 0x2652662c61708f6) (w 0x2ba42b74cc78702 0x14d42b987cd1136 0xf54380871d15c2 0x2cc42d889990c4a)) (q (w 0x271c40d8c9f04b6 0x216c43187b31316 0x2c435a886510ba 0x19ec354829b1132) (w 0x4e42c085cd0d2e 0x116c20f4ae98342 0x2cac52385031993 0xcac34b8997086e))) (q (q (w 0x1012665c7bd1696 0x19343278897096e 0xf5444a839b15c2 0x16c44cc8ae9078e) (w 0x2c425c85931662 0xa6c4c58957138e 0x5b40bb885d10b6 0x22640d08adf0d6a)) (q (w 0x1aac35488a11122 0x1604665867b0d3e 0x319c663889f0b9a 0x1a5c4cb86071696) (w 0x1b2c53f889d0656 0x57c1cd44b98656 0xaa433285ae8c9b 0x216c3d9864f938e))))) (q (q (q (q (w 0x259c4454ae990ca 0xcf41b2836b1122 0x1ac407184d6998f 0x184432d4ccb8942) (w 0x1bb4366852e999b 0x33460ba8290999f 0xb0c4c9889104d6 0x291a669c8a11126)) (q (w 0x62c2cf49ab9356 0xf3c624879c99ab 0x1c843a74cd7879a 0x7940f4833a8e9f) (w 0x336604f874a83d3 0x336e29d85370fd9 0x27ca5e1c30d1785 0x2ec05a8cdd873e))) (q (q (w 0xf2424789690952 0x65c5394cdf879e 0x338624789c494e7 0x217439a898b1341) (w 0x65c2de49a190ca 0x33962ef85bc99c7 0x339e3f687d507ad 0x16de60385b710c9)) (q (w 0x27f2674c0d91011 0x1a7c37e4ceb8342 0x33be0d081c899db 0x271c67586f104b5) (w 0x714678c77512ba 0x1652679c1a102ea 0x26144a84bcf979e 0x72c3d0828c99eb)))) (q (q (q (w 0x1bf23d0c17504d6 0xbd46564cf78d4e 0xae41e38a40995b 0x166a520c6af0b8a) (w 0x194267cc59d188e 0x7fc2ca4cfb8912 0x17346794cfd83ee 0x9b4137819c99e7)) (q (w 0x34061d085c299ff 0x16a536c3cd14d9 0x36c53c4cbf997e 0xdcc5344a7987aa) (w 0x2b3c1524a698d56 0x340e3d989c7159f 0x712157c2af0d11 0x12c5fd4d05833a))) (q (q (w 0x256c4e38a6c97f7 0x341e02583ec94db 0x2942684c5d31875 0x25a2685ca03106a) (w 0xa3c686c7a70ffe 0x344624784a89a1f 0xfb2689c1750519 0xe842564045808a)) (q (w 0x345e136828c9a2b 0x2c9268cc2710549 0x6742d84d1b8742 0x5c412181ca9a3b) (w 0x5dc1d485969a3f 0x68c1ea8a9482ef 0x1e140cf87229a43 0x349601d82f49a47)))))) (q (q (q (q (q (w 0x2172693c6af0b89 0x19c426b4d298e3e 0x34b632e85ae9a57 0x14fc06c89631039) (w 0x34c606d87229a5f 0x87610e82250b5d 0x5d42c08c85038d 0x26261d08988990b)) (q (w 0x262c5e186671411 0x6540ed4d338e6a 0x34d605f8722832b 0x72269bc1710f11) (w 0x34e61eb80330076 0x2ee4260803919b1 0x1ad442d895b091e 0x34f62af8acc9a77))) (q (q (w 0x1f4c20b83ad1649 0xba617487929a7f 0x324a6a0c3a70951 0x24cc4a089430d56) (w 0x111c3174d4391f2 0x2b7c0dd8a51152a 0x2b6c423884f1596 0x102424184f49597)) (q (w 0x1a9c4f644f58816 0x204c2a74d458c62 0x105c68d83d69a8f 0x350420b4d1b8fbe) (w 0x27ca6a5c2f51a93 0x9d26a6c1a1193e 0x244213ac66105d2 0x241c47888bf1a7a)))) (q (q (q (w 0x72c10b81a885d3 0x148420f4d4f838e 0x35426a9c5111aa3 0x24441b987010c6e) (w 0x23c448388ab117e 0xec0e34d5589f6 0x1c161b587048077 0x243a666c5f31999)) (q (w 0x148c49d4d578e0e 0x22a460a89009ab3 0x7740d44d5b91f2 0x353c651817f0392) (w 0x357e11e839a9abb 0x3572364c6c910a5 0x1c84394876f0ed6 0x105c1cf8cac9ac3))) (q (q (w 0x33bc65181c69ac7 0x1ca4656876b0342 0x253c6ac88b89acb 0x359e2f984f49ab3) (w 0x35a60e38ca30391 0x35ae00a83f51719 0x1c84408870f0a9d 0x34f44774d6d888a)) (q (w 0x237c45d88ed11ca 0x5d418682949adf 0x2c541968aa09ae3 0x35ce2f484f4962b) (w 0x228a6bac70f1125 0x226c4448d778a46 0x17a424184049af3 0x18a413887889af7))))) (q (q (q (q (w 0x2b7c12d885302e2 0x107a6bec9c70b02 0x1c1c4514d7f8aa6 0xe8c1e489f29b03) (w 0x361617188529b07 0x223c45184b91149 0x361e0d885c08973 0x72a582c0111609)) (q (w 0x30f26c4c011002e 0x36364898d8b8bd2 0x1054361862d0ded 0x105c3618d7c9b1f) (w 0x28b41d38591195a 0xbd42548d69038e 0x358a6bec7290ed6 0xa8c6b1c1a11b1e))) (q (q (w 0x1c3c6ab4d8f8332 0x364615d88909aaf 0x9c4120c2410f09 0x35f415283f500b6) (w 0x1c8439d87230952 0x1cec0cc8d628e77 0xe6c19e835d03da 0x213c2548877047a)) (q (w 0x40c608473b85ea 0x9a413c827b054a 0x363c0e2816d0536 0x107c21e855d0e76) (w 0x222c0ae851f0a1e 0x1dfc3d980cf1136 0x3364083887710ca 0x12a400c82f5109e)))) (q (q (q (w 0x130401c885d1316 0x1a5c5dc809f091e 0x35d46c88b890656 0x256c1418ce10162) (w 0x40e6c086b510b6 0x1cee0b7830b0529 0x214a5c4c1f50395 0xe7c6c18cd70d86)) (q (w 0x304605b848f0742 0x358600c83a11ac1 0x167c2c285f310ad 0x40c44748578b46) (w 0x358e05e89d28207 0xf346a74d7599c2 0x22c65f4d7d87ea 0x7f46c9c1cb1b1f))) (q (q (w 0x5bc14681fd83e2 0xd4c1a7878500fa 0x10442118cad19d6 0x31243e98c11075a) (w 0x2dc05f87230e86 0x5bc2d24c1184d6 0x35d40814d9584d6 0x35d630f85a28207)) (q (w 0x226a6cac1751b29 0x12a2081cd810206 0x7c40e24d9787ea 0x36661a382a30636) (w 0x30da081c70d0205 0x177c6cdc6310b0a 0x250c69e88c69b3b 0x1fa269ec8f91266))))))))) (q (q (q (q (q (q (q (q (w 0x367e1e483cd0f22 0xf246cf87910d91 0x32fc0a0838a8d93 0x2c5c3c281c90692) (w 0x36860ce87290e46 0xae2543ca87128d 0xcc44784da38d56 0xdb46d14da59152)) (q (w 0x90612282409b4f 0x1aac2c285df0b81 0x1c5447f8941128e 0x24cc29188b09b53) (w 0x16144ff88b29b57 0x1a4c3088a7f0b46 0x36be1ce8dab1b5b 0x65c6d78da9129d))) (q (q (w 0x2c5c3c281c9042a 0x1fb442986bb0d8e 0xf341fa8cd7073e 0x216c05e848f0792) (w 0xf1c35a88650efe 0xa240b7816d0e2a 0x244c29188ac9b53 0x18442f9859e9b5f)) (q (w 0x5b46d58daf1b63 0x1c8c05e8da91146 0xe405f80b70e52 0x21744c584a9073a) (w 0x36a638a848f0d6a 0xa1c58b87811b41 0x34123c0c72904da 0xa341c2830b0602)))) (q (q (q (w 0x109c2148cad0f02 0x36a46be8b8d0822 0x219439a877f0f92 0xe4390876f0e9e) (w 0x262c25480b7017e 0x1e0624786b510ba 0xe2c20b811d0a01 0x32fc0d4814107a6)) (q (w 0x183c0e581c503ba 0x9b41438595162e 0x1dfc3e486610cca 0x211c394874f10ca) (w 0x5d401c87210ede 0x22a0a0c85d12ae 0x1e1465f8c53043e 0x72c0e28cbb00de))) (q (q (w 0xe141c3830b0602 0xe841d38141051a 0x2f438a878102ea 0x21943a387350efe) (w 0x312442387df12ae 0x2dc01c87230e7e 0x256c26084a9017e 0x21744c58bb910b6)) (q (w 0x1c6a0a0c48f0d6a 0xe7c3f688530d7e 0xa2424783c919ae 0x129c3598d66870f) (w 0x256c26083c7097a 0x262c254839d10b6 0x2254026848f10ba 0x16bc10d81c9113a))))) (q (q (q (q (w 0x1b0432e8785033a 0x21943bf871b0dc6 0x109c39189c710de 0x12a45c68411195a) (w 0x2ee401c885d1316 0x1ad442d895b0982 0xa2c1c38501891e 0x2fc05b872302de)) (q (w 0x12a401c8c4910fe 0x2ee442d895b0982 0x123c35a885d1316 0xc1c0ce47818282) (w 0x2e342088cad0a02 0xe442e898b0952 0x216c4ad84c11772 0x341638d848f0d6a))) (q (q (w 0x71468283150405 0x35f45c68429084e 0x21943bf87210ede 0x216c4ad84c10072) (w 0x21744c584a91772 0x359e38d848f0d6a 0xc1c0e38241197d 0x35f439185011a0a)) (q (w 0x262c25487210ede 0x13045dc803910ba 0x1dfc247885b12b6 0x359c38d86b510ca) (w 0xd5c0a9807a8a03 0x77c0ee824501ee 0x1d3c3ae8d670a02 0x1d8c3a987430f76)))) (q (q (q (w 0x2e3420984110e46 0x1dfc390876f1afa 0x256c260803910ca 0x262c2548bb910b6) (w 0x1e0424786b510ba 0x2fc01c8c4910fe 0x216c4ad84c1016e 0x50424786b51772)) (q (w 0xd9416c407b817a 0x9a407bc6b31b46 0x2ee40678283051a 0x1dfc0e281970e6a) (w 0x2c4a0a9c6b510ca 0x9f40f5889306ca 0x87c045813901ee 0x1d1c0378785042a))) (q (q (w 0xc540cb873f10ca 0x1b841838adf18a6 0x32fc448815305fe 0x1dfc14181cb038a) (w 0x2fc05b872310ca 0xe9c0ba80bd0fbe 0x12a403d83a1114a 0x1c6c067885d1316)) (q (w 0xe4624887f0282 0x1ad442d895b0982 0x40c6708bb9091e 0x85c65f81c681ef) (w 0x54e39187850482 0x54c122c3071a2d 0x2fc38d80f7165e 0x219439a877f016e)))))) (q (q (q (q (q (w 0x50401c8c4910fe 0x12a403d83a102ea 0x2ee442d895b0982 0x21744c5810319c2) (w 0x353a03dc48f0d6a 0x47408840f7997e 0xc440fc81418716 0xd5e09e817f1946)) (q (w 0xe2c18883030339 0x71465f808b023e 0x44208fc13d0396 0x47c1c28b1701e2) (w 0x10442118429195a 0x1dac1ab8d7d171a 0x1c84394813d0ede 0x12a400c8cd90e9e))) (q (q (w 0x1f24670809f00f6 0x21943a387590efe 0x130401c885d1316 0x123c35a885b12b6) (w 0xd243c2411f9772 0x32fc0e443418682 0x1e140948077043e 0x4f41c583030212)) (q (w 0x2c2a03bc7230682 0xe1458b824701e2 0x12a451683a700ee 0x1c8c394813d0e7e) (w 0x5c0b88cd90e9e 0x1f24670809f00f6 0x21943ac875d0efe 0x130401c885d1316)))) (q (q (q (w 0x123c35a885b12b6 0x50200bc11f1772 0x1dc65f831100d6 0x1de09e809f0396) (w 0x1dc1238acb01ed 0x1d3c17a87210ede 0x28b400c83a719b2 0xe408f80170952)) (q (w 0x262c4ad89c70982 0x1f243bf875d0eb2 0x219442e885b013e 0x123c38a86b51772) (w 0x5e03d8ce10206 0x224403bc2bb111d 0xfd46b040f79126 0x21fc38d411f879a))) (q (q (w 0xc24371413d85ea 0x1ec07b41418d82 0x21c1254017802e 0x722043c46b00f7) (w 0x54c0e243099b1e 0x4ec0944341833a 0x294465f8225044e 0x3cc656819d0392)) (q (w 0x4a63918785082a 0xf3420b87730351 0x6643c2413b8792 0xc2c180819d838a) (w 0x6a6135828d070a 0xd0c0cc899f0451 0x360c3638c4f162e 0x335c2548853073e))))) (q (q (q (q (w 0xf241e6862b12d2 0x216c42e898b0f66 0xbd44278729091e 0x5d413586b510ca) (w 0x68461a434982de 0x14062088c9c86af 0x12ac1ab862b995a 0x6a40ba816f0692)) (q (w 0x219439a877f0f66 0x1ad4135885d1316 0x1fba0d4c723091e 0xb8c3c2434985c6) (w 0xa34429819903e2 0xe1c3f481c70396 0x25a42548a2d07ea 0x219439a877f079a))) (q (q (w 0x216c135885d1316 0x1ca4391848f0d6a 0xe1e0d482f510fe 0x1d0e34986eb0b45) (w 0x1b042d78225189d 0x33ac09e86e30cba 0x10442138cad0342 0x5bc14584a9171a)) (q (w 0x271c43787b302ea 0x12ac0d4885b04d6 0x219442e898b070e 0x123c06980db0d6a) (w 0x214c1a087e88ee7 0x4f436e8307062a 0x67209ec72904d6 0x7f438d830702a6)))) (q (q (q (w 0xeac6568c530892 0x53c3b9828d027a 0x6a41c384ab017a 0x1c8c3ef887f0ec6) (w 0x36c06c80d305ea 0x21943a387350efe 0x9ac4e3885d1316 0x4f624786b510b6)) (q (w 0x6a605f81731345 0xc2c1808b170339 0x27f20cec26b051a 0x1bc0434387837a) (w 0x1b76111807c810f 0x1dce0f882df02a5 0x1ee6c981bf00f5 0x4f23c0c2190f09))) (q (q (w 0x1ad443287350352 0x231c2af8982827b 0x2322585c943127a 0x19dc2c289f717a2) (w 0x29fc30888570e86 0xf1c54388578d26 0x29fc2c28742950f 0x2c2c543894f1292)) (q (w 0x24ec54389329627 0xa8442986bb1626 0xe741fa81c9032e 0x5fc65181ed0952) (w 0x36442d848f02da 0x21744c588650efe 0x1ca43f4876b0d6a 0x2c4e1e680db01a6))))))) (q (q (q (q (q (q (w 0x214a61acd970395 0x1b4150811105d6 0x12a41fa839f038e 0x3641c282470712) (w 0x1c8c3a9873f0eb2 0x30d41e687290fd2 0x4f46708d3b1626 0x262c4ad84c10206)) (q (w 0x36c432877f10ba 0x2ee435a885b01a6 0x21fc38d848f002e 0x34c06d810305ea) (w 0x1c6a1c2c0171772 0x2c4c61a83850486 0x21744c588650efe 0xbd443f8103027a))) (q (q (w 0x13045dc80d301b6 0x5c35a885b12b6 0x1afc66f4385891e 0xfd46b482a110a6) (w 0x1dfc3f483850952 0x34ec42e898b10ca 0x1dac081813d19c2 0x2ee406d80d30e52)) (q (w 0x216c4ad84c1079a 0x28b424780170d6a 0x123c35a885d1316 0x7140d0862a870b) (w 0x1ca43b5848f02fe 0x4421c4c0db01a6 0x359407c8cbf028e 0x12a45c684110826)))) (q (q (q (w 0x1d643bf80d9091e 0x1ad442e898b10ca 0x36c06987230ea6 0x21fc0fb81f90e36) (w 0x77c06980db05ea 0x256c2608d3b0712 0x1dfc42e898b091e 0x2ee435a885b10ca)) (q (w 0x10543f7885281f3 0x6841508cad0fd2 0xe240ef80f9038a 0x21744c588650efe) (w 0x1ad442d895b0982 0x34c39482f5091e 0x1c6a07ccbb901b6 0x14046b241f9848e))) (q (q (w 0x1dfc07c81f9197e 0x338442e898b10ca 0x216c4ad84c1027a 0x21fc081848f0d6a) (w 0x2ee406d80d305ea 0x34b207cc385002e 0x7dc0ee86e30c5e 0x32fc12081c502fe)) (q (w 0x32b46b281410342 0x12a45c68411084e 0x262c432877f01f2 0x34ec4e3885d10de) (w 0x256c260813d19c2 0x40c24786b510b6 0x1dac17a884f0e46 0x2ee406d80d30e52))))) (q (q (q (q (w 0xe2a07cc385002e 0x198414f87930212 0x105c38d8357028e 0x16dc6a08cbf02e2) (w 0x21fc65681a119de 0x8a43c241f985ea 0xa7e138829f0542 0xe26451843d1921)) (q (w 0xe2449d8d8d11a9 0xb9c1c4c2a5032e 0xbd41e3829d0fde 0x111c20a80d301b6) (w 0xe2a315c48f0982 0xa8c0a387850606 0x72c0e28cbf0332 0xa7c31588530b1e))) (q (q (w 0x11242238723138e 0x1ecc1c280f903f2 0x1dfc25480d301b6 0x338469d88650f92) (w 0x216c4ad84c1027a 0x21744c581031772 0x7e624780170d6a 0x32fc15181470715)) (q (w 0x5c41888d1f038a 0x1f2406d80d303f2 0x338469d88650efe 0x216c4ad84c1027a) (w 0x40c5dc848f0d6a 0x1c6c07c8385002e 0x36c17a887f0206 0x51e00b8bb901a6)))) (q (q (q (w 0x213c656862f04b5 0x9c41c441f985ea 0x8fc0fc8447162e 0x21943d9829d0706) (w 0x256c26083c7138e 0x1ca424786b510b6 0x36c0a380f9070a 0x40c00b8bb901a6)) (q (w 0x8fe1738852828f 0x6ec2c7829f854a 0x51c38d430384e2 0x36c17a887f0206) (w 0x51e00b8bb901a6 0x1afc2c88b230dc5 0x32b40d08d4d0b6e 0x1e12188c95b0982))) (q (q (w 0x5c42c881990282 0x227a1c1c1cb0392 0xe0c02688951ae6 0x129c359831107a6) (w 0x21943bf87b3097a 0x256c26083c710de 0x36c069872310b6 0x12a41ce86091772)) (q (w 0x1ad442e898b1a76 0x2b6c0fc4311891e 0x2afc4454383995a 0x111e44d8389914a) (w 0x1b412584ff0221 0x1b04558406d82a2 0x1b412082710282 0x1054449844705fe)))))) (q (q (q (q (q (w 0xc4411e8b2f0706 0x51c38a86090952 0x1d6406c838501f2 0x2174437898b10ca) (w 0x4f46708d3b138e 0x1ad442d895b0982 0x1d4c39f8103091e 0x34c391879b0ec6)) (q (w 0x5e00b8bb901b6 0x442036c1510221 0x9c416f82a505ca 0x68465f80830482) (w 0x10442148cad1aca 0x12a207cc723171a 0x262c67080170032 0x5e24786b510ba))) (q (q (w 0x4ec13781e10d91 0x4ee1cf848f1b06 0xe409d80d31b05 0x36b444e413b873e) (w 0x1e1409ec2151146 0x1c8c42986bb0d8e 0x12ac04f8cd70512 0x72c0b6816f0276)) (q (w 0xe741d183f50392 0x262c50488650efe 0x2ee4260803910ba 0x1ad442d895b12a2) (w 0x21744c584a9091e 0x4f209dc48f0d6a 0x50c429824b0d76 0x1d3c0b6816f0512)))) (q (q (q (w 0x1c843cc876f1a9e 0x1b1c120413d813e 0x9ac06c8853029a 0x1c8c2b78761027a) (w 0xfcc1cf8d830e42 0x2fc66b839d07ea 0x1c6425584a9013e 0x206c432877f0276)) (q (w 0x21744c58a0910c6 0x25445dc84c10072 0x123c35a885b12b6 0x36c4481413b8e26) (w 0x29fc19888ac827b 0x227409e81479b62 0x214c35d88a305cb 0x72c2d5816d0512))) (q (q (w 0x1d3c0a18cbf0392 0x2824432877f10b6 0x123c35a885d1316 0x1c6405f809f0072) (w 0xe0e2b4841e8623 0x2c2407e81350a2e 0x231c48483310736 0x51a1c2c9431162)) (q (w 0x36c448e44478d96 0x33c1c2813d088e 0x13fe2b1841e888f 0x102432384710e02) (w 0x246c4a085f30b3e 0x5b4223894f149e 0x33ac02681c5067a 0xa7406c8cef0342))))) (q (q (q (q (w 0x21943bf87b30622 0x10841ce83c71412 0x4e438c8411195a 0x2fc5c684230ade) (w 0x216c4ad84c10072 0x2ee4255809f0276 0x123c42e898b0952 0x5c35a88631036)) (q (w 0x369453f43118206 0x7c414682691b4e 0x65c10b824b03da 0x1b2c172816d038e) (w 0x32fc45188a5113a 0x1dfc067874f0286 0x262c50488650e6a 0x1e6c24786b510ba))) (q (q (w 0x2f8a10bc7190e46 0xcb42d0866b0cda 0x22dc4a0839b0be6 0x2c344a78a4f1236) (w 0x71c2bf816d088e 0xd6404185af05b6 0x32240a6833d0c5e 0xa7406c81a119d6)) (q (w 0x4e4188823d042e 0x108c656856f0e32 0x1eec3b184110842 0xe743918b8d109e) (w 0x12a404f80bf1892 0x21943bf87b30956 0x2824431881b138e 0x130401c885d1316)))) (q (q (q (w 0x123c35a885b12b6 0x40c00b813b1772 0x15ba041c0170e26 0x1d3c5c6813f0846) (w 0xe400c809f023e 0x12e454389088277 0x12e456b890a842f 0x85c0b68c35047a)) (q (w 0x10b445280d9091e 0x41c253852f086e 0x214c6c186bb09f6 0x1e746b481970542) (w 0x40c4a883f5073e 0xbd41ce87190ada 0xe404f87290ed6 0x130400c8d3b0276))) (q (q (w 0x262c254885b12b6 0x218c40d848f10ba 0x2ee435a88650efe 0x85e00b808319c2) (w 0x35942b78149197d 0xb965c684110846 0x4ec1728713042d 0x130400c80391a76)) (q (w 0x262c4ad881b0952 0x216c431809f0efe 0x1ad45dc886510ba 0x20c6708017091e) (w 0x72c5658d4e8107 0x22946d388908277 0x7fc0cb828d04d2 0x2b7c65d8a0303da)))))))) (q (q (q (q (q (q (q (w 0x50c2b78c53010a 0x33c3a7813b197e 0x1f7c0ba87350efe 0xe4390876f108e) (w 0x23041b58c66810b 0xb7c120413b922e 0x362c44f42178b6e 0x273445c413b8276)) (q (w 0x362c4a3413b8276 0x65c09d894f1552 0x15bc0a682d1042e 0xa346568c53087a) (w 0xa7413580d90756 0x162408186b3010a 0x206c4e387b30506 0x1f7c1e38a0910c6))) (q (q (w 0x1c6439187631892 0xe425580bf016e 0x216c4ad84c11772 0x255c432877f0e6a) (w 0x12a41d38a2d02ea 0x1ad442e898b002e 0x5c3898083091e 0x1ac67e8110810b)) (q (w 0x3cc42986c70252 0x11b42c08acb04ea 0x15bc21f8c53082e 0x1ca44e3874f027e) (w 0xe417a87f50fbe 0x238457a890e80d7 0x1e1410a80f38972 0x242a094c26904e2)))) (q (q (q (w 0x12e448887331b16 0xc0c0e4813b832e 0x163c09488530fde 0x1624247816d02e2) (w 0x21943bf87b310b6 0x4ec0e341298d6a 0x15bc0a48cbf0252 0x16241eb8c53082a)) (q (w 0xbd43ef83c70162 0x1ac38c80390e46 0x12a41d483a71a76 0x256c260898b145a) (w 0x21744ab88631036 0x21943bf875d0eb2 0x1ad442d8ce1013e 0x40c00b8083010a))) (q (q (w 0x3ca094cbb9091e 0x854152816d04d2 0x6840fc82250b6e 0x4a44a98acb04b6) (w 0x1ecc058810300d6 0x21943ac875d0efe 0x218c40d89c712ae 0xe9c00b8719145a)) (q (w 0x12a41d482f51a76 0xe4041885d1316 0x1ad442d895b0982 0x33845dc809f091e) (w 0x5e00b8713010a 0xe647c8acd118d 0xa346d7816d1b61 0x2c5c20b826d073e))))) (q (q (q (q (w 0x35c1c582f50e52 0x2dc05f81190242 0x151c2a580bd073a 0xe7c1e78d8280d7) (w 0x27b417789a88107 0x166c10586771542 0x184434985f31b62 0x1312042c6cb14fe)) (q (w 0x151c03580f38106 0x36b2035c0b7091e 0x15fc31286390b5a 0x5b423185a30cae) (w 0x7240e383fb047a 0x12fc3a780370062 0x40e30886930d96 0x214c3b782891af9))) (q (q (w 0x335c1e784fd0e42 0x1ac08184c50106 0x29fc17f80851b5e 0x271c4ad8535091e) (w 0xe7436580b7017e 0x1ae05e8dab017a 0x4a64608acd11e5 0x214094810301e5)) (q (w 0x3ce1ce8535091e 0x1ac29f85370072 0x256c29a848f0952 0x2dc05f80bd138e) (w 0x131406b8c4880d7 0x123c1cf8083082e 0x152c2a38103816e 0x1f2403588a28253)))) (q (q (q (w 0x262c43287350efe 0x218c3f3885b10ba 0x1ae00b8ce10d6a 0x148c09dc7191275) (w 0x2f4035894f1172 0xcc01d406b99c2 0x312406b84c50077 0x123c2a58547082e)) (q (w 0x2244566888a829b 0x5d429a83a7029a 0x1dfc42e848f1762 0x1ad442d895b10ca) (w 0x85e01881c683f3 0x25a40fcc1f91145 0x5c35a885d1316 0x131401b821684eb))) (q (q (w 0x14dc6a5803b8076 0x22e4291893b0a76 0x2fc05b8275129e 0x1ac0ba8969017a) (w 0x21943bf8017091e 0x216c4ad885d1316 0x274c44d406b8d6a 0x1ae387806a842f)) (q (w 0x29144cb86ab1b49 0xd8c45286930c22 0x229213ac2e91a7a 0x4a46d58daf010a) (w 0xe7405e853504ea 0x9d624784a91146 0x123c01c80f30951 0x14fc29b88a30a6a)))))) (q (q (q (q (q (w 0x2fc05b88a504ea 0x271c4ad8969017a 0x3ce05e82168073 0x14f413ac4ab1146) (w 0x229201cc48f0072 0x1ac01c84ab03f2 0x216c3bf88630fce 0x219442e898b002e)) (q (w 0x35220fcc48f0d6a 0x31240fc85450a92 0xe40ba803b0956 0x1dfc00b848f00d6) (w 0x256c42e898b10ca 0x1ad443187e710b6 0x1aac1b28a448073 0x5bc189829480d7))) (q (q (w 0xb7e136834083f3 0x140419f838707f5 0x153c3f784450882 0x214c38784fd102e) (w 0x6740b783570f3a 0x262c3bf87b3103a 0x216c43187e710ba 0x2dc39187291892)) (q (w 0x123c1358c5119c2 0x1ad443287350352 0xaa40d08cac85cb 0x152c09484c505d3) (w 0x2dc135848f01b2 0x16cc112862e8607 0x1fa4188c1a119d6 0x13f469f885319ae)))) (q (q (q (w 0x9ac4e384150826 0x1fba1abc84f091e 0x16cc3ce885305ce 0xe1e13589c713fa) (w 0x1e74146834910a5 0xfec1c381a1037a 0x1114220844b0a02 0xd5c40b826b0a9e)) (q (w 0xc0c05b87291892 0xbb21a4c95b091e 0xa2c2d2834f0d8a 0x16ca1c3c26b02de) (w 0x10fe0d08ceb0dea 0xc6c0ee807d03f9 0x10fc3ce885305c6 0xe7c2118387051a))) (q (q (w 0x15142a480f5082e 0xc0c0a783491822 0x123c13589c712b6 0x1edc3af8c49017a) (w 0x1d0400287550e3a 0x125a07ac0b70e42 0xaa415381a10de6 0xb9407a84a88693)) (q (w 0x262c3a3877f0f66 0x216c43187e710ba 0x1cd40d4801719c2 0x1ad41358c5110ca) (w 0xba207ac039091e 0x4f448442e5897e 0x22141b58384827b 0x4f40a388c71286))))) (q (q (q (q (w 0x18c467b4147819e 0x293c4a3836b05d3 0x2240a3894f121e 0x27f40b681bd0376) (w 0xb8c173807d051a 0x214c35d87ef03c2 0xc44135829d0f3a 0x10a438c82e5098a)) (q (w 0x12a41ce839f0846 0x14f429b8cdb0842 0x1d0407a853f0a76 0x31243908723109e) (w 0x5c67080bd016e 0x21744c587470f66 0x1cd40d489c712b6 0x9ac628885b10ca))) (q (q (w 0x3d601c848f0d6a 0x1bc6c981bf010d 0x1e5c39e846b03fa 0x148c49a40878e3a) (w 0x1b2c37f86a71166 0x66403e8086828f 0xe9c390874102ea 0x1c743af814f0742)) (q (w 0x5d43b98a02810f 0x6ec3fa80868377 0x1bc03d40878742 0x21c220844d03fa) (w 0xc0c0a781bb0332 0x5d44ad83a1074e 0x1d7c39e8c49017a 0x12a405b871d0f2e)))) (q (q (q (w 0x350466d406f891e 0x1ca4391819d00de 0x5d44d1828d016e 0x9ac0d48c5101ea) (w 0x216c00b848f0072 0x1d1c39a877f0f66 0x1ad442e898b10ca 0x1d3c6be84c48073)) (q (w 0x1b8c213814d171a 0x1c843b782870cc2 0x2fc24782890076 0x21943bf84a9016e) (w 0x262c42d895b10de 0x338424786b510ba 0x335c27e885280df 0x4a43a784c50106))) (q (q (w 0x123c05b80bf12b6 0x16143188ce480f7 0x3d644f80878d4e 0x53e35583650dfd) (w 0x1aec45288931122 0x14d4145819d8dc6 0x87c08c808a83c3 0xf5c0e2805b098a)) (q (w 0x1e241a081531a9e 0x7841468307062a 0x1c7439c87290a9e 0x10a438987210ede) (w 0x10442098423084e 0x1c1c38a807b075a 0x31243e987df102e 0x21943a387350efe))))))) (q (q (q (q (q (w 0x2fc42e895b10de 0x1ad442d806f016e 0x355202dcce1091e 0x19ac33686ff06c6) (w 0x15fc30388a50b46 0x151c27e88530dc6 0x325203dc535091e 0x2fc4fd878f0252)) (q (w 0x1bfc35388fa8117 0x1aec4498363029e 0x22943e6858310a6 0xdc1fd85b3075a) (w 0x112c2a584c50062 0x14d404584450882 0x123c4ad80bf138e 0x22c213819c8117))) (q (q (w 0x21bc29a889d00f6 0x262c50488630fce 0x1c1c0b6839d10ba 0x256c01d828b0e2a) (w 0x1bc02d88650efe 0x338424786b510b6 0xe438980170072 0x152c06e84c480b7)) (q (w 0x1420b8751088a 0x2dc05f848f1892 0xf3c02883f880df 0x262c02d84a880f7) (w 0x16e24786b510ba 0x2b7c429860b05bd 0x13f42628cad0b02 0x1bc3a78a2d082a)))) (q (q (q (w 0x25a405f80b7029a 0x16c0ba86090076 0x21943bf8017091e 0x216c4ad885d1316) (w 0x16ca02dc0390d6a 0x1ecc1ab406f8342 0x6a405b87291316 0x312438388650e6a)) (q (w 0x216c1358c5119c2 0x22e35a885d091e 0x37640b87130a9d 0x1c0c443831f15a9) (w 0x229437f86a71166 0x313c1148215067a 0xa340b781c1037a 0xa7439a87b30a6a))) (q (q (w 0x4a6225844d04d6 0x6644fe82190389 0x4a414583150f12 0xb4442986bb0d82) (w 0xfec03780570f3a 0x110422583ad098a 0x22c06e8411088a 0x1f4c38384a90606)) (q (w 0x338405b8c490e52 0x1ecc14180170d66 0x1f9c4e3895b0efe 0x262c01c8a0910c6) (w 0x1cd40d4829d10ba 0x9ac628885b10ca 0x22e02d848f0d6a 0x664501821913f9))))) (q (q (q (w 0xc1c18a87290f12 0x5d44d1828d016e 0x9ac0d48c510116 0x1dfc39a803900b6) (w 0x123c35a88650f66 0x32641fa8d5c8073 0x1f443b5405b898a 0xdc1fd8d69075a)) (q (w 0x111422084c50062 0xdc262408b8002 0x1dac1e780511ad2 0x4045879113f6) (w 0x239464988ee81bb 0x4a647788df0d56 0x151c2a580dd13e5 0x1dac3b8805a829b))) (q (q (w 0x21a406e89fb013e 0x151c2a58019029a 0x356458f8d5a80b7 0x23e404288f2833b) (w 0xe7c4528085963e 0x228c29a848f00b6 0x21943bf8129073a 0x218c3f3885b12b6)) (w 0x21744c588a30952 0x2dc48f0d6a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(11,50779349004306307181355049),(14,515044718053547161499015979150),(28,50779349004302458756177961),(29,846840451219166216171825692679),(30,999917878961578119),(34,1035941177416278159),(45,94295721614517182149811298817661829336236445944504341),(47,7969916788280344584325),(53,1148557008100139191),(54,47857968290288241068588714815515656204),(55,108202919607636518030991401),(59,12953509940),(61,99135754523020228232028167),(65,27204041057644087159070738),(66,631425892784871739260372844598),(67,140203236565158),(69,255944746787407571563409531485257823738390604419506183),(75,8302034751047723458720),(76,8302007724501753921695),(81,130869245464505973024653331),(85,100067639189659),(87,7748447747163028619411),(110,255944746787407571563409538914409327405654982539943943),(114,9408812373322373521543),(118,37056632180424777868648959363538632844),(121,1139463487987556373),(122,140203101831270),(123,4295409716),(124,15569026991002884463510909498067359182195051063450689177960452),(127,345768760463617649278324521429855204778139),(129,56826322452096741604319761990206873621),(130,102265185853586),(143,27038940047804415795905038687118715783924815118342),(147,232751467765222564116929134614),(151,1121527164602982497),(153,5152281742740121736583994464714894),(155,77077212210581484134981782),(157,1144037459111125057),(158,76471790079083484564488256),(160,1711436585125765149),(162,86867928686625),(163,77078356052837484647415836),(166,2096699365682442826247450881927231185112200136159129649156),(167,1148555358832697527),(169,402911603858813451965425447752158568038404),(172,869299194304913553),(187,107598235323386772274356229),(202,4706083583113257583045430704406660),(206,5131999329809857801670590567202844),(213,616568497283720817802066059390),(221,28319894875149874175463063056240228878268994994180),(241,38083524784862568542208030),(244,864795044384989340),(252,11363433064927097757716),(257,130870204740245898366582796),(260,130857454665901),(267,16979329052),(270,13208337187768711503919),(281,1121523314164293729),(287,15237452002731777024050),(288,1783457341564592145),(290,1387177408666705956),(294,106115355779241),(296,106115355779217),(299,591805464962424588981524570308),(301,13208364209366676987945),(303,77078097870501143609860241),(314,12544344469258552098869),(320,257517220870620737397615394824),(329,128150748948012475185659933),(335,1022632167816675406883517251622),(342,128150822743997068924469279),(343,75566940623001156505297079),(370,3456744827528613203949023482493259655436877828),(372,140204511649982),(373,1270082716897075218),(374,124826092160020613624643610),(378,224851335888900),(380,9408852905719019782279),(381,9076897086833086128283),(388,221518342828355277054247029325927264733150741308424196),(398,106115557138606),(399,106115557081245),(401,103915996954781),(409,130857723297997),(420,562214267069036816479660004715971211501590),(430,106115691282591),(431,140200686117036),(433,869299739899117598),(438,140200551833772),(440,3726665689088762912790),(444,15385071003414905397316),(445,1144019871287656606),(446,12654934865557425012774),(449,1148540515157377183),(452,8301904131263285936158),(469,59488956659663841706005026728650768388),(475,7969952822025367494789),(479,8560320698775009263749),(481,604183655912936430039030988932),(510,99135754491495030840434705),(523,224306412503116),(543,59489240672820323180530519413730222121),(545,13208337187768711651407),(558,1035950524204638342),(570,8302034751047723122833),(572,123709689569481),(574,8191327264457543311495),(604,106111328813108),(615,107598124629397786098835497),(618,999917878962077846),(621,8560320698775009566884),(634,614088385079247602024996962440),(639,1148540514352070815),(673,1144031963700273247),(699,1071984270166769830),(719,1062977070777794724),(722,421971238504781358268365899946335844483076),(730,1076488417469587590),(731,36573843420999817516859428),(735,1035953266741813289),(737,107598235332395619655786537),(772,15385147564608570695757),(785,9298230997419579277484),(806,7121298999746992775313),(807,1022632168259496368033604354070),(820,1945622115810689074),(859,140204444655847),(868,4605275406414564230194776794708845885015932978),(875,1148557009912430780),(878,9961593115210722435078),(896,140203706269886),(898,9408979015306088816799),(910,213856219611140),(911,229253879316500),(912,216055242866692),(913,218254266122244),(914,11363649242107861958661),(915,213858904293420),(916,222652312633348),(917,75566866777478066511241399),(918,3514711),(919,1544767661094092820),(920,31133308234815862091358230),(922,3547445),(923,9187541525778134745284),(925,11363487112520941248532),(929,9335083949869669785764),(931,3547409),(932,216057927548972),(933,1918587496001439842308),(934,3252501),(935,1992383480595044417540),(939,3514653),(940,3547421),(941,3514655),(942,3547423),(947,3219749),(948,3252517),(950,3350821),(956,10957658747848140128288),(957,3481897),(959,3547433),(960,1783460090947706924),(961,128452426897000134244352014),(962,217707194990636),(963,126941269622481847775969294),(964,222105241501740),(965,224854020571180),(966,4575283472122610548780),(968,222657145061452),(970,218259904036963),(974,224307217989731),(976,257522055762161382530610438152),(977,3121461),(980,2140029502323630850052),(981,8781695133509798650032),(985,3547447),(986,216060880781411),(988,3350845),(990,140204712566957),(991,3350847),(992,881506399244266231986032812052),(995,9335097462319832539309),(996,3547457),(997,3187015),(999,1535760461839237140),(1002,3252551),(1004,3285319),(1005,3318087),(1006,126034354072493372836585513),(1008,15200585535083281694728),(1010,3481929),(1011,3514697),(1012,222108194734179),(1013,1878068121400131634),(1014,217709342736460),(1015,15053110685878018850874),(1016,1134992872366907445),(1020,12581143384562709635110),(1021,1535796200598241340),(1023,3514709),(1025,1026930674324283433),(1028,2109625640725028670359478737354774),(1030,762589200042650530363560067078),(1031,1031448024021803144),(1034,15385071003414905503780),(1037,3514721),(1038,11437373174605322534943),(1040,8560329705973257527462),(1041,1544768760739938326),(1042,1071984270032773325),(1043,1148541615004664012),(1044,140202833862860),(1046,2810167),(1047,3481957),(1050,2941225),(1052,3449191),(1053,3481959),(1054,12581165904211053658180),(1057,5132068673496697549942326563209236),(1062,9002984002601855000597),(1064,8302007721203017785480),(1065,1860053722890649650),(1066,9408979023552425853087),(1067,347130056165893367391449145219403368267806),(1068,1148547662855143593),(1071,9003056068993060806857),(1075,631425893670432554441829171358),(1076,1824010081726464031),(1077,139654889152577),(1078,9298185943824139755625),(1079,3416445),(1080,26296534923593984560586772),(1081,186922681393172),(1083,3383679),(1084,8781713156155719098565),(1121,139654889152609),(1127,1144052860461187169),(1134,9371702663459204046949),(1170,139104663568468),(1176,1144037459044016224),(1192,12618036868861838114889),(1194,1540282755446382614),(1195,3416421),(1196,9408812373322977894598),(1197,3383639),(1198,3383607),(1199,1071984270166614182),(1200,140203706269907),(1201,1540282755446104086),(1202,1396149973036736534),(1203,11437373172956055117855),(1204,186922815889428),(1205,9408839395470833500310),(1206,73751411787513494880026761),(1207,12617964806318856790047),(1208,1013428127551529110),(1209,126456656355462),(1210,1067452076055625780),(1211,13208364209916567396422),(1212,119305065365576),(1213,119305065463880),(1214,2810197),(1215,1139547611433074904),(1216,1121531562716569813),(1217,1148544913472061599),(1218,2941271),(1219,3136320334185749331972),(1220,107598235323379625314820132),(1221,3416405),(1222,128101158518856),(1223,4295409704),(1224,8523368657784919367830),(1225,8053588008),(1226,12147228712),(1227,1148557009576886460),(1228,13208332683068834390054),(1229,8412724170455587283040),(1230,7822288786995836600404),(1231,1396146124410445839),(1232,1697903792319922196),(1233,1387138925356941332),(1234,139104060145843),(1235,3320765255823988736044),(1237,9408979023550479843517),(1238,968384434159108228),(1239,3088693),(1240,1144050653183541345),(1241,1121523315305422983),(1242,3416373),(1243,2793781),(1244,25692699239112873404039188),(1245,25692699239113973116993556),(1246,1013431976446255264),(1247,257522057164249056065618214932),(1248,1148557009912398040),(1249,1044953868859613224),(1250,544992735221399572),(1251,3383655),(1252,13171443699621292458022),(1253,1139541563179573456),(1254,16980230301),(1255,73752518749803148616515732),(1256,8302007725051375820960),(1257,16980385820),(1258,1139538263033618601),(1259,2287643992258964013076),(1260,16711589942),(1261,16710549556),(1262,11437553318590417354790),(1263,74357940935341590908985522),(1264,1387154318989631508),(1265,9187586568371679437001),(1266,9003056068993060806852),(1267,10921215642752396894246),(1268,1121530463204991192),(1269,12618144956902162448454),(1270,1148557009711120606),(1271,229253879201812),(1272,109960826789897),(1273,3320765255821304053764),(1274,886458763938104537795170590758),(1275,139100905971886),(1276,1387141674270367780),(1278,1396149973036736550),(1279,139100905914525),(1280,1035937876733272169),(1281,89464348029142593159110694),(1282,11437553318590417379366),(1283,76473634987712128990462130),(1284,1531270608053510173),(1285,16912474209),(1286,136905640370273),(1287,12885942369),(1288,136901345402977),(1289,1540282755446382662),(1290,17047715937),(1291,16711491636),(1292,8781695134059420057773),(1293,130857454641328),(1294,8523404687681584226503),(1295,136904768676053),(1296,1400671166997774358),(1297,9298230997419579539660),(1298,100067437764742),(1299,7748766872050519959116362566647870),(1300,140204578291884),(1301,28412966863738020437475350),(1302,1531279404348096585),(1303,869298093920936096),(1304,67102393593621030745907350),(1305,74357940935341591244529842),(1306,1040433780048076967),(1307,31133566403654604560826376),(1308,11437373174605322436639),(1309,1531332180906229780),(1310,26297162157928486757777430),(1311,1148552611127369911),(1312,56829324605287432133439569433671221335),(1313,9224227824150620070042),(1314,1148557009710989502),(1315,1148557009711120574),(1316,1396146124611698710),(1317,1540278906014556182),(1318,89464237222577360865640456),(1320,13208364209916567396390),(1321,9076811516241478590614),(1322,8302007728900270194847),(1323,124825649627337670324174870),(1324,72241914774010535626440844),(1325,1121523316177813670),(1326,74357239914028594649227462),(1327,9076811514592278274246),(1328,972895730301067411),(1329,9408965501208202059959),(1330,188571949088788),(1331,423386199433068564),(1332,1148555359033942175),(1333,1013428677844263072),(1334,124825428261900238379884582),(1335,8560302678878136598664),(1336,8781695141208258961583),(1337,9076870067985173766183),(1338,25692699239116721896177684),(1339,9076843046387409543207),(1340,886468435123296013547863326727),(1341,75564874335441879278280861),(1342,1035937873579024425),(1343,139105000005820),(1344,1135023662853726292),(1345,140204444541154),(1346,1148553160883462334),(1348,140204511650014),(1349,1071982620496699568),(1350,1144014369299832886),(1351,2109625640725028683870277619466262),(1352,9408852906269715611798),(1353,74357940935336641697374386),(1354,13208413748962578186278),(1355,10921224683490514436137),(1356,1148553160883183793),(1357,8412138683810989023254),(1358,139101174472878),(1359,9076870068535266418886),(1360,1148553159809417388),(1361,93701159967618915289718806),(1362,9261364533069014925476),(1363,9408947485157673500831),(1365,77078245219249011094184093),(1366,1396149973036482579),(1367,1148557008100319422),(1369,1148557007630377119),(1370,887303695062114436),(1371,108202698242201285109932073),(1372,9408812373322977894601),(1373,139102516789452),(1374,11437229051169969717255),(1376,614092011044941609281114112148),(1377,1148557009106772159),(1378,9408708775685859303581),(1379,2361444477154332344336),(1380,1396185707433091110),(1382,1148557008100057247),(1383,886458763716739087169086742566),(1384,1396146124343336982),(1385,11437229051170506792998),(1386,1148524020469325969),(1388,13208337187768711176199),(1389,13208337187768912715823),(1390,76473560971027511392895124),(1391,544994935452770340),(1392,102762421292395219801653252),(1393,20737630312),(1394,64986846921532349673291806),(1395,1396170314471628822),(1396,113945317250806005604073494),(1397,1396220891536703526),(1398,9408979022450968223932),(1399,96114251792847536963043358),(1400,1148545463832150192),(1401,13134568226422474448964),(1403,1148557009039663285),(1404,19932323944),(1405,200664764760108),(1406,37480722140567033904218156),(1407,140203236507838),(1408,1148544913740849353),(1409,13135104156977221902372),(1410,10920940888539839766533),(1411,1144019866589339712),(1412,12953534641),(1413,68917073527555444242677790),(1414,138551350992993),(1415,1148557009711014095),(1416,1148557009576632508),(1418,77078097798422107887231133),(1419,1819489987478298665),(1420,9076843046387410460847),(1421,1116998269093740641),(1422,7969961829224622252167),(1423,1148557008100057269),(1424,9076798001594171441302),(1426,186923084324932),(1427,1144050652847808577),(1428,129757943013552),(1429,1148553159809441964),(1430,31133566412661804285370376),(1432,13208332683068297371689),(1433,1148544912331448513),(1434,999917878961037335),(1435,1585381974309847072),(1436,8523368657784785150088),(1437,14631444681),(1438,139103590383803),(1439,9408979010357816631455),(1440,1139548157161939118),(1441,1148554809681100897),(1442,2941239),(1443,1616826354777866278),(1444,9408947485157740609695),(1445,1148557006153965749),(1446,981902929958609095),(1447,609136625549358428175966994566),(1448,8560262142083443769477),(1449,574473094970082798742581878982),(1450,73752444949314404689027219),(1451,1396198901773951014),(1452,9408974512256620175567),(1453,1148555360443285679),(1454,1148555360443162783),(1455,1148554810553598168),(1456,77077286146196910594318492),(1457,7424248318089640411994315257593902),(1458,196268530483268),(1459,4706088535477877643381044008779910),(1460,11437445232199360462895),(1461,11437445226701466550279),(1462,1148538315999994054),(1463,9408961004756541432034),(1464,1076486768202145926),(1465,122608969900183),(1466,9187451443338951557268),(1467,1148557009173799084),(1468,9408979022450632532133),(1469,76473782561643824523026564),(1470,5071211541165059919798140304507026),(1471,1711436585125961788),(1472,1932090974889607188),(1473,140203236270257),(1474,1044961021591658672),(1475,131404995559591),(1476,89464532510089730620424200),(1477,1878056575655624777),(1478,30225949719762040749342724),(1479,9003056068993060610221),(1480,3468379745757912358932),(1481,9187550532977523703905),(1482,9003074085041173471396),(1483,1121526065091354820),(1484,1148557009912316094),(1485,1035925232349929606),(1486,1062977070509400240),(1487,267426484283635822124312592404),(1488,1540353673946374166),(1489,1531279404348022804),(1490,1013431976446206112),(1491,1013431976379097248),(1492,75566940623003906559590578),(1493,9224493560170953719986),(1494,1387141674270367764),(1495,9187586568371478134985),(1496,229253879316548),(1497,3136315820688974168093),(1498,140202632265903),(1499,20871848040),(1500,4464580491881843695638),(1501,74357719601440902302261449),(1502,9408884439714182586569),(1503,1148548761964372158),(1504,140202833731774),(1505,11363577191111095369757),(1506,1067452079008948356),(1507,8449581680390569533588),(1508,1148548761964232863),(1509,140201625632927),(1510,1148557008569901229),(1511,267426484283635801780595769380),(1512,1148557009710604447),(1513,9408979025201894645919),(1514,257522057164172478927826354196),(1515,9076770979996205965462),(1516,1121518367436087446),(1517,1148554810553467081),(1518,36875853429412795251048468),(1519,9408960992110882447510),(1520,140202632405182),(1522,15385134050509878386741),(1523,1121531563521925336),(1524,136905574113496),(1525,1121530463137865944),(1526,1121531563521908952),(1527,9076798002144061571207),(1528,1121518367436087431),(1529,11363757329598631878676),(1530,1139547610493419735),(1531,9335007374382420172932),(1532,1121530463204942039),(1533,9076770979996205637767),(1534,626473226745202418463415222453),(1535,76473745668179870453792949),(1536,1148541614467653792),(1537,206716306792489),(1538,1130525566757953671),(1539,206716307021865),(1540,1148547662922703056),(1541,1071986467646464175),(1542,140201759989950),(1543,9076798003793396162695),(1545,140204712960188),(1546,1148557008569802909),(1547,1148545462221480112),(1548,129757943029936),(1549,1031442526463713481),(1550,1062977069301235887),(1551,9150634525732254580777),(1552,4990042282019735149658621567631494),(1553,9408911464059450671280),(1554,9076798003793396162710),(1555,9003074085041039106244),(1556,70126147096801536703266948),(1557,1044961020786090148),(1558,7932955736241568268438),(1559,9003056068993060544676),(1560,586853704731496090487578239174),(1561,13909268417774421852182),(1563,9408911461862038323398),(1564,812120100536059364814025449509),(1565,257522661737848336671320866857),(1566,1148545463832068262),(1567,116561655931012),(1568,116561655931045),(1569,604186074354943536047022735557),(1570,73753182904656193365115080),(1571,887308094182588581),(1572,1842018980395655174),(1573,103374594981762692249214998),(1574,1139540463332106397),(1575,421966752096624259329823143097241952206852),(1576,13909236889828251287559),(1578,1400671166997897238),(1579,28412966877252667945951263),(1580,31133566520765789206003734),(1581,107598235323386772274618404),(1582,13135149190774271000612),(1583,1148557008301646014),(1584,9408965504507408007327),(1585,139104798679228),(1586,1031442526463664276),(1587,140204712976574),(1588,1121530463137833175),(1589,1067469673342738564),(1590,206716307038249),(1591,1076477972109123718),(1592,1148554809748136137),(1593,9187586568371679535305),(1594,169880251416596),(1595,9187541525228378857685),(1596,2941237),(1597,75564874335441879613825181),(1598,954875284611965093),(1599,1139538264174731440),(1600,1013431976445870225),(1601,1148555360644874430),(1602,71951727107388618047669606339116867622),(1603,75566940623003356736667826),(1604,886458763716739078921877053478),(1605,108202919607636519910301769),(1606,108202919607636520111628361),(1607,139103322194126),(1608,16980385998),(1609,140204713099489),(1611,38084705520614419095715870),(1612,12618036865013211799574),(1613,9408839397120100843670),(1615,1396163716931960851),(1616,846850122625723134857041223688),(1617,10773348927599706152964),(1618,26296165952668867930267652),(1619,9408852905719624155286),(1620,1032535084037082625523725967380),(1621,11437553330685045162015),(1622,30830486416546749686530052),(1623,38386900045993434027507756),(1624,13909331477518141268036),(1625,129757941997617),(1626,119311306784854),(1627,8486529194685113376822),(1628,27203967239144242988359686),(1630,1071984268623061157),(1631,2656412220204165152772),(1632,1148557009912447198),(1633,136905774579814),(1634,1139541563179376841),(1635,11438129849720592064565),(1636,131406606581964),(1637,999917878961954963),(1638,1139536613766406320),(1639,626471413061271037147977580700),(1640,11363649242107862130708),(1641,11363734836890000859156),(1642,8707908163811694452869),(1645,1783478785128718412),(1646,222854899623056136557652131844),(1648,544992735355641876),(1649,9076870068535266394151),(1651,30830929165428868883472390),(1652,2109625640725028670359478737354783),(1653,11437445230550093045801),(1654,1148555360645005502),(1656,89767428043307229095829545),(1657,38387195256937462955900969),(1658,13245226167367962869833),(1660,604186074354943536044875022504),(1661,1071986469257355409),(1662,13134550210374361653293),(1663,31131795439656287464644612),(1664,881444743842984925567394422825),(1665,1072180899449401205105204060198),(1667,1035941177416278183),(1668,31133566489239492303028265),(1669,272378244514577812723161440294),(1670,169880385658900),(1671,3210116307782694486036),(1672,186922815889476),(1673,11363649245956354228265),(1674,12544240880419607224340),(1676,1396149973305188390),(1677,8276064948347930616882197594431494),(1678,59485062437019034444343754795411193860),(1680,108203325431501441642864647),(1681,143617668984422448746939432964),(1682,1842011282874712068),(1683,8781690634857772146854),(1684,207263646760980),(1685,9076901588234093125782),(1687,103374594995273491332653087),(1688,14647106637931078631428),(1689,15976758415610691887133),(1690,14647097629632178044934),(1691,14905424107008606674981),(1692,6612798422729536300421297610293289),(1694,76472970373431441928667166),(1695,1010261834441269211393826553860),(1696,1531279404348096589),(1697,8412282819341036814390),(1698,140204712976606),(1699,120897230973367289347948574),(1700,123322977841575344407724110),(1702,51509674147710170283055637128829517828),(1704,123709689544861),(1705,15101182109),(1707,138551351042169),(1711,869299194304921649),(1713,1139534406487547925),(1716,6004316231099598000573751083728900),(1717,30225949715258441121996806),(1718,20106520782804614052924771046545997828),(1719,54406311020664021645164574),(1720,93091014645392451370721300),(1722,76473561133181838197891236),(1723,15100780668),(1724,8322285596),(1725,8523409190730717511876),(1727,1148541615004565708),(1728,16912474233),(1730,15237452002731642806322),(1731,74357498236005667501957255),(1732,10920940892388331790341),(1733,1148544912062988454),(1736,12953493558),(1737,221518342828355277054247029325322801823343426721071108),(1738,51510160846302823079829717666335080452),(1740,28867958020458762706045726030857752341798705135639),(1741,1148545463832322246),(1742,140203236565190),(1743,30226798351064124178899015),(1745,9408695262138332397718),(1747,9408663734191759081622),(1752,1139536613296603300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754677,get4 s2754677 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754677 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123c3a7811f0989 0x19dc42a411f8032 0x47c01d816d0e86 0x2c7c45e87bd14fe) (w 0xe7424786cb010a 0x35bc0ce80b51a7a 0x12a402d88a51146 0x21943bf8535091e)) (q (w 0x216c4ad885d1316 0x224a02dc70f0d6a 0x16c07b40859b22 0x16e6708039002e) (w 0x23bc46f8acd1175 0x47e29e853f0a6a 0x228c08f87190109 0x16e01c801700b6))) (q (q (w 0x166a042c6f310a5 0x1614308811f8bbe 0x2ab2094c9431292 0x9cc042819d81a6) (w 0x6c00a81c6810b 0x32b200dcc9f05ea 0x12a40d4c0190106 0x28e40ce819f0342)) (q (w 0x262c43287b3068a 0x256c06c84c510ba 0x70624786b510b6 0x7040f0c4b91125) (w 0x33842a6854b0a8e 0x7f60198d688383 0x7f4262421f833e 0x1d9c39080db033e)))) (q (q (q (w 0xa741c082d083fb 0xf5a114c05b0d66 0x87c00d87cb0342 0x34fc1d6876d0f9a) (w 0x5b442b42878826 0x1e240e581ed1616 0x35a41388199162e 0x1ca43ce876510a6)) (q (w 0x641ce82f50e3a 0xcf463042898d96 0x2d40ce88a71166 0x1ecc36585230512) (w 0x32641e788650efe 0x123c35a885b12b6 0x1ef44c1428987ea 0x4a414488c5126a))) (q (q (w 0x123c25f82871932 0x21943bf87b30a6a 0x216c4ad885d1316 0x641ce86970d6a) (w 0x2bac380412989fa 0x1bc2d886250cca 0x2d7455342898342 0x168c33b886705bf)) (q (w 0x7b419286eb1616 0x7140b6817f0536 0x9a413882a1162e 0xa74144879d10a6) (w 0x1a5c1c080b1138e 0x1d9439482f5073a 0x1b2c00c809f0e3a 0x2c5c4f385a285cf))))) (q (q (q (q (w 0x161413882a10c3a 0x1e7449a88530a5e 0x129c17389330512 0x1dfc3d980170a6a) (w 0xe7434b89c710ca 0x3294083872905ea 0x131406d809f0072 0x123c35a885b12b6)) (q (w 0x13f409488a50032 0x41e01c801709f6 0x325c094c39f07ad 0x34c64f84c50342) (w 0x204c0fe87d90006 0x123c083854f1022 0x1dfc3d98039002e 0x1ad442d895b10ca))) (q (q (w 0x143c20f41078032 0x10f4648889a85cf 0x70467081070607 0x8a400b803900b6) (w 0x21744c5848f0952 0x65c04341078d6a 0x1c743b28d690453 0x153c14383cf07ea)) (q (w 0x1ecc24781fd1022 0x21744c588650efe 0x253c35a885b12b6 0x8a464f43079282) (w 0x1ad443287b3060e 0x35b2114c94f1282 0xf5464c8c9f050e 0x12fc11489470342)))) (q (q (q (w 0x21943bf87b3091e 0x216c4ad885d1316 0x177c2d042298d6a 0xa8458b81c502da) (w 0x1e742c2885304e2 0x23b44a0869b128e 0x153c27e8289060f 0x7f417a87291022)) (q (w 0x8a4262809f01b6 0x1dfc3d98535091e 0x216c4e3895b10ca 0x41c4a781c10d6a) (w 0x338400c839d0e1e 0x8a600b803900b6 0x18c418386bb0df5 0x251c17a87290d4e))) (q (q (w 0x22c262806f013e 0x8a420884450896 0x14d4247839d0032 0x271c4ad88650efe) (w 0x1ad443187e710b6 0x1c3c083894f19c2 0x12a400b803900b6 0x1ad442e898b091e)) (q (w 0x226c07a8b0a820f 0x6643c281ed114a 0x214c6b48271032e 0x1c8c38e879d0eca) (w 0xa1c1e783f505ea 0x7f4408854f09fa 0x51a07ac95b091e 0x3d405a819d067a)))))) (q (q (q (q (q (w 0x3d645280190a6a 0x327c00282871a8d 0x3d40d083d51932 0x644ad848f097e) (w 0x51e6a2889e81eb 0x271c29a80f50512 0x47a07ac303114a 0x25d4349811f8b0a)) (q (w 0x2b1a114c8e711d2 0x1da4568824103de 0xec10f8d3904e2 0x1f5c0d4808318a2) (w 0x1dfc3d9848f03fa 0x6442d895b10ca 0x1f6c094879083df 0x7bc00180850fd2))) (q (q (w 0x21943d9885b091e 0x3d425f85490a8a 0x21744c58ce10382 0x216c43287b30efe) (w 0x3d425440858d6a 0x21943bf87b3091e 0x1ad442d885d1316 0x1b6402d8ce10382)) (q (w 0x3d60dc80170072 0x3442094c27110a5 0x87e35a885d1316 0x32fc0df8ac90481) (w 0x7c403641bf8e46 0x1b1417581530482 0x6fc6b482a110a6 0x143aa87231946)))) (q (q (q (w 0x80a036c71d0eca 0x1f43c48d930216 0x1bcc1528199037a 0x1dfc3d988530d8a) (w 0x4f20f8c7290e8e 0xa840e2816d15ba 0x542101c69704d2 0x7dc03e81110112)) (q (w 0x72c0e485a50332 0x214c0f886c505d6 0x109c214806d0406 0x1ecc20b8423073e) (w 0x2c43a387590efe 0x143aa82f5073a 0x1e741148019013e 0x7f417a87410ec2))) (q (q (w 0x131404f80db194a 0x87c1ce8019010a 0x256c432877f091e 0x70467086b510b6) (w 0x1b64083803900b6 0x5c07a85490a8a 0x1bd4037406d8372 0xa6c13482e5054a)) (q (w 0x7140b6813d0656 0x1a5c20b839f037e 0x15242a280b1020e 0x35a400d839d01ea) (w 0x271c53c871d0eca 0x1ecc64f885b12b6 0x338400c806d0342 0x21943bf80170072))))) (q (q (q (q (w 0x6e436c805b0d6a 0x12a40dc8039111e 0x1ad442e898b091e 0x1f6138829e80db) (w 0x1fbc120820310a5 0x1b646b48cbf00fa 0x1c743b2872305ea 0x32fc12581ca810b)) (q (w 0xb8c0bf81110292 0x214c3f782eb03be 0x1b6404281990542 0x1d94002875505ea) (w 0x13141cf84290e3a 0xbd40d4879d082e 0x14fc3ac87b30e96 0x1b429b853d0a76))) (q (q (w 0x1e641ce80b1002e 0x216c4ad801903fa 0x16c35a88650efe 0x123c0dc80390db2) (w 0x36c0f784c4810b 0x256c01c848f010a 0x1b6402d86b510b6 0x5c03685370a76)) (q (w 0x1c1447440858372 0x22645d88e111de 0x1efc04fcaef10a5 0x3d63eb87df0f6a) (w 0xe7c6cf823f0d91 0x13140cc80f507ae 0x34c0508c9f033a 0x123c04480850006)))) (q (q (q (w 0x21943d985350072 0x16c35a885b12b6 0x14f429d853f0db2 0x6e400b806d0a6e) (w 0x199411282a4810b 0x68403785b10c5e 0xaac36e83088113 0x52404484bf01f2)) (q (w 0x108c1cf8429197e 0x14fc3a38759082e 0x1b429b853d0a76 0x6c427874b002e) (w 0x35a424781fd0e82 0x271c53c871d0eca 0x1ecc64f885b12b6 0x1dfc00c81a10072))) (q (q (w 0x1b6402d86b510ca 0x123c25480850372 0x12ac35a885d1316 0x1ad442e898b091e) (w 0x2161388d8480b7 0x16e036871900b5 0x664050809f0339 0x1efc00c801b05ea)) (q (w 0x1b638988a28037 0xc46b4409f80b6 0x328c69c84c5006e 0xf5c26240318076) (w 0x4240858124806f 0x6e401c80f681eb 0x13141e7828681ef 0x5c24780db01ba))))))) (q (q (q (q (q (q (w 0x1dfc3d981b90072 0x256c42e898b10ca 0x1ad443187e710b6 0x177c244825e81bb) (w 0x242c44186a70c62 0x4264848911117e 0x220427b815d1901 0x42644d81091116)) (q (w 0x15c35984a7097a 0x14d401c82a11ad2 0xfc435a88650efe 0x2e22088c1b9002e) (w 0x1e2418c86e303f6 0x13146b58d690332 0x13f442982710222 0x1c1c3ce84170eca))) (q (q (w 0xbd438e8729171a 0x2174437801701ba 0x21943bf885b12b6 0x123c0dc80390d6a) (w 0x328402b81088223 0x15240458b8d07e2 0x12f425380b50222 0x14d401c86b3091e)) (q (w 0x1dfc04f81b9002e 0x1f9c42d895b10ca 0x6407b86b510c6 0xb7430686e28117) (w 0x1efc422835903be 0x13f4429879d0f2a 0x6740cc8707192e 0x3743a580a1193e)))) (q (q (q (w 0x22c65284c5088a 0x6e401c8017091e 0x21bc43287b3013e 0x1ad442d895b10ba) (w 0x16c451801901ee 0x1f64018801a8117 0x204c40b87670f6a 0x644ad854f1022)) (q (w 0x1044209839f1b02 0xe400b848f0116 0x216c04f805b0372 0x1ad4432877f0f66) (w 0x1a9c44f403181ee 0x214c045c8a51546 0x21a40a687e90142 0x21943bf87b30a6a))) (q (q (w 0x153400c88630fce 0x3640dc80170072 0x1ad442d895b0062 0x214a06ec48f01ee) (w 0xf5c3eb808b0f6a 0x14d40f780030142 0x152c2a688650f66 0x5c06e839f0a8e)) (q (w 0x256c01880d9098a 0x123c07b86b510b6 0x4a2018c1b90072 0xc4254408b8d82) (w 0x123c35a885d1316 0x226c0ae888a8063 0x1bc22580888143 0xf34143854e81bb))))) (q (q (q (q (w 0x204404f80dd088a 0x5c38381fd1092 0xe43bf8b050952 0x216c4ad89c70372) (w 0x1ecc01881a1193e 0x21744c580f710ca 0xc2204fc48f0d6a 0x10a408d812301f2)) (q (w 0xaac64c84c50846 0x5c24780d9029a 0x218c3f387470eb2 0xe43bf8b050e96) (w 0x256c4e38a790372 0x1ecc0d08c9f10b6 0x12a404f86b510ca 0x262c018848f01ee))) (q (q (w 0x16c45186b510ba 0xc624786b51a52 0xc204fc3430f11 0x2c3408340dd8e2a) (w 0xc41c081b901ba 0x86469c403180b6 0x348406b80f5098a 0x269c3ea872300f2)) (q (w 0x3da02dc7ed192e 0xb7437140798e2a 0x1efc00d83590b1a 0x346c2a384fd0a8a) (w 0x6740cc81a119ce 0x1ecc42d8003193e 0x182443788650efe 0x262c2548a2d0956)))) (q (q (q (w 0xc403c8c0710ba 0x6e400b8445091e 0x5c43c081c88037 0xec01982710556) (w 0x1d2c3a68c51033e 0x3294262801b0182 0x123c25584a90752 0x1dfc3d981b90072)) (q (w 0x256c42e898b10ca 0xc403c8c0710b6 0x222c4c1889e8037 0x6642db40c1914a) (w 0x22c06ec1530f0a 0x1dfc42d858d0c16 0x3d63918c0710ca 0x301c432877f01b9))) (q (q (w 0xc6437140dd8e46 0x5042ca80dd0cba 0x21943bf803b01ea 0x256c42e886f12ae) (w 0xc2206ecc0710b6 0x66456882ab0446 0x227c5c1838881eb 0x3e644d8893114a)) (q (w 0x11ac07a84bf0112 0x1b8c17f810b021a 0x1ecc3f6854709fa 0x271c43287470efe) (w 0x1fcc43785910e0e 0x5c3048cdb1096 0x163c04587230f0a 0x2ec06e817110b6)))))) (q (q (q (q (q (w 0x28b425484ab016a 0x6c603885d1316 0x1e4018848f0372 0x224c18e80f88113) (w 0x2cc410a8707111e 0x336c3c280890a96 0x182400b80390e46 0x163c0458171138e)) (q (w 0x2d405d80dd10b6 0x12a40dc8a2d0956 0x217400d848f1316 0x2260188079180e) (w 0x2b4402d854703c5 0xcc37181c90e26 0x13141558661088a 0x22406d8c51033e))) (q (q (w 0x163c2c8808b0e0e 0x2d405d80dd02e2 0x6c2558a2d0952 0x1ecc0dc8017091e) (w 0x262c432875d0efe 0x256c42e860910de 0x1e4603885b138e 0xda00dc7150062)) (q (w 0xce00180d31a9a 0x5c469c82190f11 0x348426282710556 0x36c628819f0076) (w 0x1e443ea80330e46 0x1ecc29d853719b6 0x271c4ad88650efe 0x35e2019cc0710b6)))) (q (q (q (w 0x6c0f04037816a 0x32ba02dc1b90072 0x9c4155817106a6 0x36c628819f0076) (w 0x15142a487ed0e46 0xe9c019803700b6 0x12ac51684a90752 0x1ecc3bf898b12b6)) (q (w 0x301c432885d10b6 0x6e400b848f01ee 0x3532019c01b0062 0x2cc46908d4102ee) (w 0x21943d9848f0b02 0x271c42e89571316 0xde0188c0710b6 0x16e4528b1f1121))) (q (q (w 0x16a00dc01b1145 0x6c0dc80170a6a 0x1c3c0dc8039111e 0xdc0a3405b8066) (w 0x6c02d80170a6a 0x227a01bc1b9114a 0x1c04353862504b6 0x2de45604079948a)) (q (w 0xdd41b789f703d6 0xdc2a3888b00f2 0x1acc44788a50d2e 0xc400b85350072) (w 0x16c42d89c70702 0x123c25580b10036 0xcc35a885d1316 0x1ca469b40178372))))) (q (q (q (q (w 0xcc38780168037 0x263a018c88d002f 0x5c4ca4033802e 0xe61638030806f) (w 0x18dc02dc511083d 0x222403cc89b0a42 0x1c0442e898b1412 0x222c447836b0d6a)) (q (w 0x1b401b8535091e 0x182465c84aa8113 0x1ad4628885d1316 0x228c447898f04d6) (w 0x152c2a3848f002e 0xdc44988a50112 0x2b1431c831e806f 0x22241b582610e02))) (q (q (w 0x223c044c88b017a 0x37629a853f0062 0x1c04329861506bd 0x222403c82610bea) (w 0x14d444e888f017a 0xe445280dd0062 0xde24789c5006e 0xe62fa81831855)) (q (w 0x2a8201bc0371125 0x12e203cc6ab06da 0x262c6a440dd8db2 0x3cc06e40f59892) (w 0x1b6404484b881bb 0x271429f85350062 0x2712044c037091e 0xdc247808901ba)))) (q (q (q (w 0x2ed201bc893114a 0x16042ca408986ea 0x19ec13c886681bb 0x3e615e803081ef) (w 0x28e40ce8d250989 0x325c20b834501b2 0x42638a88a2820f 0xdbc0f5410b806e)) (q (w 0x323a088c375021b 0x46e35389ed0c7a 0x1964092c63913ed 0x302094c1d712da) (w 0x1114225854b12ee 0x1a5c094413d8a6a 0x13141508a948253 0x1fac09484f5078e))) (q (q (w 0x30416f85810cf6 0x41c2a384fd1116 0x1ef43008483027a 0xe9c44a87191136) (w 0x28b40588019073a 0x256c4e384ab0952 0x217442d87b31316 0x229436586b510ca)) (q (w 0x123c25e84a71122 0x42c01b85350d66 0x18442cf40198062 0x262c254839d0bea) (w 0x22740c286b510ba 0x64018810b091e 0xf3c262401981f2 0x4de1ba8136820f)))))))) (q (q (q (q (q (q (q (w 0x4f644480bd111d 0x1c6444d81418a46 0x1ad442e898b0956 0x42c24780370032) (w 0xde31287008033 0x226a085c0db020d 0x18045ce41478a46 0x54638a8892829b)) (q (w 0x54e127825903d5 0xe6a06bc0d7020d 0xca083c33104c2 0x1c4c0f041a98e32) (w 0x1c4c08388a28383 0x222444581550062 0x331c449848f1412 0x2ee43d9898b01b2))) (q (q (w 0x70435a886510ba 0x640d487191126 0x6a622b86fa820f 0x15aa0e0c3ef08aa) (w 0x77e5228a4708b6 0x1bb432d822f13ed 0x1a5c30b847b198a 0x7c62b1838283df)) (q (w 0x27dc0a986390cad 0x185c376842d064a 0x223a0fbc6970d96 0x5e00b81fd932a) (w 0x80e353863f148d 0x3e644780f91121 0x11cc30081290811 0xf3433d841f112a)))) (q (q (q (w 0x1ef406082df0a1e 0xf1c445855f03ee 0x12a4058839d0d96 0x130438a88a30956) (w 0x216c06c898b12b6 0x223c35a8bb910ba 0x123c01880f91136 0x30600b81070032)) (q (w 0x3e624186010cb1 0xa32094c1071135 0xe6a10fc30b02f2 0x3f618f80fd049a) (w 0x4dc07e813d0955 0x284663855f026a 0x3643d9898b1116 0x2ee4432885d019e))) (q (q (w 0x123c01986b51126 0x30414181070032 0x4f200cc0310252 0x1c5409482831aee) (w 0x262c25580c10032 0x6624786b510ba 0x17ac31882590ca5 0xce1ad81ea8063)) (q (w 0x3e200cc0191149 0x306130860104ae 0x3372019c3610065 0x1c3c00b40fd8746) (w 0x11c432140178032 0x262c2478274820f 0x1c1c00b86b510ba 0xe6a00bc0190e1a))))) (q (q (q (q (w 0xc5c3fd40199612 0x261464c41299412 0x8a631a85bc8447 0x8fe0f58a291555) (w 0x93c120c63b0cad 0x1672125c9f70dd6 0x165a126c6110bea 0xac635425f96ca)) (q (w 0x202213ac5a10b3a 0x12a2143c3d5034e 0xdac6414289907a 0x28b44be810a853f) (w 0x2b9c14442a1891e 0x5425642bd8f5a 0xb8e5a48aa685bb 0x289a172c6190dad))) (q (q (w 0x201c396883b10f6 0xf4c2a486270982 0x92e239824a85d7 0x167a181c7ff1459) (w 0x2282183c6130762 0xdbc0a94309802e 0xc66281852e8623 0xc7644782cb0611)) (q (w 0x26ea1a0c6eb0ca5 0x113c1f7435782f6 0x16821acc40b081e 0x24ea1c1c66b0cee) (w 0x26dc5e143858e16 0xe2613583879412 0x18321d3c34518ad 0x40c25443ad95f6)))) (q (q (q (w 0x152c2a3898b0e5a 0x259c62b87ad0f62 0x40e2478871068a 0xdbc51843d7861e) (w 0xfd623d865a86df 0x224c208c70b1149 0x105616283088827 0x16a211c70b1125)) (q (w 0x366a213c52116b2 0x3264262889f078e 0xd0c0fd8c4e8883 0x2a8c14686e3067e) (w 0x1ecc39a886f054e 0x123c220880b100a 0x2dc2c4830f04d6 0x8c5b341fb817e))) (q (q (w 0x18541e08031000e 0x2a9c0a980390306 0x1cba09bc13706de 0x4dc067844103f6) (w 0x17fc25383f1084e 0x1484187826b0d3e 0xb1444883891112 0x157c184848f063a)) (q (w 0x22544bd8ba4826f 0x15b400b8893026e 0x2e9209bc4130abe 0x1cb45d081fb89e2) (w 0x3641eb87b1112a 0x1054448826b103a 0xc2418e88931116 0x30c45ce4137826e)))))) (q (q (q (q (q (w 0x13141c583c7047a 0x2d7c39687c30d1a 0x25ec3d8895d0906 0x20741a280d9112a) (w 0x22240ab888b07ae 0xc3c448826b0712 0x123c2538893082a 0x17fc2b6831d002e)) (q (w 0x104c09b81390612 0xd0e38f87ac826f 0x228a1b7c26b1039 0x20b440e4137826e) (w 0x1c5c4bd43d792de 0x110638b889a882b 0x5c4c94137826e 0xb3445181370372))) (q (q (w 0xf4c4f941378612 0x157c0fd43d387aa 0x4c1fc444582ae 0xc043d987e50b4a) (w 0x29d440087fd0616 0x4e13589bb095a 0x36429f8c551039 0x111e1a182a68617)) (q (w 0xd5a225c26b091e 0x208c4aa43578752 0x123c1a38446889b 0x31d45e1444784d6) (w 0x69c1ea8a3c88c7 0x11ae291893687ab 0x291a04fc33f013d 0xcfe353863f06ea)))) (q (q (q (w 0x29d2225c3450895 0xe1c45a446d873a 0x187c4cb43878a46 0x12b61b681de892f) (w 0x54c60e44b98a2e 0x3062193c32713fe 0x18441938b3d02a6 0x14fc5c843278bea)) (q (w 0x13ee11481ea89eb 0x14d429e8acd1299 0x4da27ec53f1196 0x1c4418e80bd042e) (w 0xfdc2338058842f 0x1f8c39c841707f2 0xd5c38f871d05ea 0x12fc009c0fd0026))) (q (q (w 0x151422380db01a6 0xc740dc848f0a92 0x16a45024059842e 0x1ecc43d87eb0dee) (w 0x202c402872d0d86 0xf341758a130026 0xb1402c88908027 0xc344e940598612)) (q (w 0x226c07e8a7505d7 0xbd43ce435784d6 0x2f741d183a107f3 0x1b0c175844794ea) (w 0x119e5328a1285d7 0x123c17583570792 0x36c44d8217026e 0xd1c135844d01a6))))) (q (q (q (q (w 0x36c0698013063a 0x22441358347089a 0xc740dc848f058a 0x4e02c8309042e) (w 0x222c0ab84631111 0x123c29a854d03f6 0x93463f83c480b3 0x2d4420281d303ae)) (q (w 0x119a0abc48310a2 0x19dc02c8157078e 0x22442ff86b904d6 0xb1444d897b112a) (w 0xc7400b848f094e 0x4dc18482170d16 0x2242009c7110026 0xbae1848217858a))) (q (q (w 0x46e2b8850f0235 0x227c2f786b91136 0xd5e3458cc3114a 0x27b21e4c0bd1171) (w 0x284c64685350c4a 0xe845d88805106e 0x118e1e6869f091e 0x25ec35c86031129)) (q (w 0x167c186846c88cf 0x17e430f81831112 0x2f4c2af8aa70a46 0xf5c445889b113a) (w 0x119c1e6846301e6 0x123c1ab88a50d3e 0x3ce135868b002e 0x22921abc16d0b41)))) (q (q (q (w 0x15a455343d78026 0x1bb44e6861908c7 0x11b63658b5d13fe 0x2df2280c68b0d3e) (w 0x118a055c0ab01f6 0x27fc37689cd0c3e 0x15a44e640fb8d96 0x1a2c07d83751732)) (q (w 0x140444540fb8d3e 0xe2418583d71112 0xc2409b848f01e6 0xc74175826b0026) (w 0x6e435989928027 0x4de00383c081e7 0xea4175c9c70755 0x33c41488bd50f3e))) (q (q (w 0xc7613581750b02 0x6fa1ebc1731b29 0x33c40e383ab168a 0x684135817519e6) (w 0xf5606d83d488c7 0x256c4e3843f0981 0xe844dc443f92ba 0x20c4f5450182ea)) (q (w 0x111c3cf86c312b6 0x20e247828f14ea 0x1fdc3d9808507ad 0x1e7425580859002) (w 0x3434148817305ea 0x140406980db0106 0x14f4533848f04d6 0x5cc1fc80848107))))))) (q (q (q (q (q (q (w 0x200439a828f0522 0x334c042c4ab04d6 0x123c06980db1a1a 0x14f453386b31326) (w 0x22542f686b912f6 0x1acc44f86a10d16 0x32b421e89cc87f3 0x15fc62e8c4c888f)) (q (w 0x65c4e683db0b82 0x1cd44ab828d0376 0x202c40287b30efe 0x9ac0ba84470982) (w 0x6ee06d8895113e 0x116c055835d0269 0x1bb44e685170c3e 0x27aa09ac1550662))) (q (q (w 0x1aec3f58805088e 0x1e740978585026a 0x222c62481bb113a 0x129c06780d901b6) (w 0x9ac14e848f097a 0x17b435c897b0a7a 0x227c350868b112a 0x4f405b80bf0d66)) (q (w 0xf6c2e041358506 0x111e2ca857f139a 0x227452d8a1d1399 0x1e1414681ff088e) (w 0x1cd44ab872307ae 0x20140cb819f0f66 0x28ac1a783531016 0x4f409a844d12aa)))) (q (q (q (w 0x14f41fc80bf016e 0x17b435c897b09e2 0x1a2c24784a7112a 0x1acc4c9826b0506) (w 0x2f9a09ac89f0d42 0x129c2b683f989e6 0x51c1f886a1097a 0x227c141868b027a)) (q (w 0xf3c51e4447826a 0xd4c3c543cf833e 0xd2414781f905c2 0x1ecc39a80a3054e) (w 0x12ac53388010fee 0x2224042826b091e 0x9ac28083cf0a46 0x36c04240a3891e))) (q (q (w 0x20c44d80a301a6 0x123c09a84470a02 0x20e359899304d6 0x63c05580250229) (w 0x1cdc2d086e50c3e 0x29fa012c5170d16 0xcc41ce80250cfa 0x55444e86b3131a)) (q (w 0xf5c6cc828c804b 0x1dfc39a8ceb069e 0x92042c26b0f66 0x12f425384a918c6) (w 0x22741988283091e 0x36444580851002 0xa7436c853d1456 0x4f405e80b10342))))) (q (q (q (q (w 0x1c743db84630506 0x123c13583d5017e 0xa0c09e8147016e 0x6fc3ff82dc804b) (w 0xa440e281c70f4e 0x1ddc675834f07ae 0x684135871f0f5a 0x28c1a18c9e8147)) (q (w 0x123c13583d5004a 0x27ac0a340258342 0x1c743db80851016 0x1b6405e80bf027a) (w 0x28f406983d50506 0x123c1e681a104d6 0xf3421f87f70956 0x123c4c98083004a))) (q (q (w 0x4ca012c0f30d66 0x20e320845b08be 0x2242012c0251125 0x11a41fe40858586) (w 0x224c01280848147 0x14d40dd844c804b 0x1bf44f6889d067a 0x227c31e85ed025e)) (q (w 0x2dc05f869f091e 0x4f4291889b139a 0x9ac44a86cb0506 0xbaa055c2c31122) (w 0x1654419882b0efe 0x4ce135858102ea 0x3ec5e6835f03bd 0x145c291869f113a)))) (q (q (q (w 0x2ac099889081f7 0x265c30380bf0586 0x4f407d868b0662 0x222a055c4bd0506) (w 0xcf41b5853518ae 0x4d636586fd13da 0x4d20a3cbcd06bd 0x1ae416188910c8a)) (q (w 0x148c05583f109e6 0x129c09e8331132e 0x2234141868b097a 0xbfc53f40ab8d3e) (w 0x1cd4669828f113a 0x26aa09ac26b0d96 0x200425541bb871a 0x123c1618891026a))) (q (q (w 0x229405581358d66 0x1f2012c02501e6 0x116c522407d92ba 0x224a055c6cb0dfa) (w 0xb244474025804a 0x1ba012c02501e7 0x2914312853519ea 0x6fe1e686cb0dfa)) (q (w 0x2d3a012c0251125 0x97432d42dd98de 0x1cdc2ce8403188e 0x17b434586110b0a) (w 0xbae33289be85c3 0x147c63e43438a02 0x16143088b970b3a 0xff62f68c728693)))))) (q (q (q (q (q (w 0xd0e0ba83a10685 0x1cdc2ce832f188d 0x113221fc61114fe 0x1f02223c54d06aa) (w 0x20043fe8735105e 0x5d4686829488c7 0xce431c8b768983 0x17dc639450193fe)) (q (w 0x27dc24b8aa68a6f 0x2e7a24bca4506ea 0x18cc2bb453b8742 0x171c4e68a1d0a9f) (w 0x65c0d0889f0b07 0x129c35c848f1456 0xb34446853d0ada 0x1a2c09e82c31122))) (q (q (w 0x10222c6c5c70592 0x163e003803f078a 0x8cc51781b308e2 0x15b42c189cd0a56) (w 0x1a2c16682c30d72 0x1772119c3310b8e 0x1acc44f82330b12 0x15b435c84f307e2)) (q (w 0x21040aa85c70d16 0x2c24201865a8467 0x184459e8c4d0e6e 0x312411985cd113a) (w 0x163406c80db1116 0x13cc164813d0662 0x15b425e84a70d72 0x224413582cd111a)))) (q (q (q (w 0x8ce2e3868b0586 0x1acc2478c7519a5 0x22722c1c0250466 0xb2444f858305c2) (w 0x12f425386b909e6 0x171c34582cd0ada 0xf5c14842e1804a 0x33ac400834f0e6a)) (q (w 0x34c38f87ad0956 0xb840d083d51456 0x2234448826b0466 0x9416182cd091e) (w 0x8ce164888f0a7a 0x273444f8b83182d 0x4d409e80fb0b9a 0x12f444681e1114a))) (q (q (w 0x8cc01285c70db2 0xb2435c82cd09e6 0x171c34584bd094e 0x3ee449856d004a) (w 0xfc42ec83491139 0x25ec44d8993113e 0x129c2e3868b0d66 0x171c34580fb0d72)) (q (w 0x174c4c94135804a 0x1ae4359813512f6 0x942e3868b01f6 0x4d6350889e81f7) (w 0x1acc09a85cd1325 0x227209ac0fb004a 0x1a2c16482cd087e 0x9433b86750b8e))))) (q (q (q (q (w 0x96449813501f6 0x194207dcaed18cd 0x29ec58441358c66 0x1c92119c39b03c3) (w 0x107a170c0bf18ea 0x36422343498a06 0x18442ef8c4487af 0xc2221fc5850d26)) (q (w 0x9ac1eb4309804a 0xea417582e087af 0x9445042e1817e 0x319c5618652804b) (w 0x1682223cb830c62 0x107a1dcc3b9031a 0x194c36685838c66 0x311c197825d14fe))) (q (q (w 0x18442ce859b0762 0x175c44e86930b0a 0xe6a2c6c5c7111a 0x275431a835d153a) (w 0x226c050848301f2 0x263c1eb888b0e1a 0x16342e382610372 0x94141889f112a)) (q (w 0x111c452458d8612 0xc242e3889f0b1a 0x107c238865a888f 0x166c3668b090762) (w 0x1a4c53f8b3d0cfa 0x18fc2de458d8c22 0x16342eb889c8b23 0x16562e38895111a)))) (q (q (q (w 0x165e47385d711a1 0x165601285950611 0x184458486350ca5 0xc841958597153a) (w 0x9418485c70b2a 0x111c0fe4595888e 0x16fa0fec5950372 0x23622cac5c70b1a)) (q (w 0x23a41958595058e 0x9418481fd122e 0x10fc46b41fd888e 0x30fc2cd44479402) (w 0x16141268611030e 0x171c253889d0d26 0x176c2ea8447113e 0xc240fe84a707e2))) (q (q (w 0x5dc1d541fd804a 0x1ebc4ab877b1076 0x9ac0ba85810f5a 0x22542c6889c8613) (w 0x18445948cce888f 0x171c22345958d26 0x9400b85c9002e 0x2ecc444444783fa)) (q (w 0x123c17f898f04d6 0x5c2e884470662 0xcac44781fd004a 0x173c00b4447888e) (w 0x960fe8447004a 0x2a74197835f0405 0x80e2f9858c83fb 0xd0a223c4831999))))))))) (q (q (q (q (q (q (q (q (w 0x2cf4584458d8bb2 0x9601288928b2f 0xc22a7c3db0a9d 0x28d42c840318c32) (w 0x196a2c8c6a703d6 0x1c4401245a58c2e 0x2dda2d5c89b0b53 0x186408645b78c62)) (q (w 0xcfe36b8c67067e 0x17762f385e91231 0x82415883ff1b15 0x17de3188c6716ee) (w 0x17dc2fcc7111149 0xe044f482cf12f6 0x194a2eec5dd004a 0x22822fbc619040e))) (q (q (w 0x2eea2eec8950bba 0x1a2c45046098c66 0x18ae11586528c3b 0x7aa2eec61d0bb9) (w 0x1b2c1b98bd118f6 0x18643528517095a 0xabc5cc44ad8dae 0x2c4429785030a0a)) (q (w 0x1a9445286cb095a 0x1a2c2c384bd094e 0x941c082cf0ada 0xb8409988f2855f) (w 0x181c30c864516ee 0x245c48e81750dae 0xb862e385fd122a 0x1a2c352897b0d71)))) (q (q (q (w 0x1b061c082ce8c3b 0x123c17082af0c3a 0x2e62157c5dd004a 0x12b41b6852f0a06) (w 0x2c442788619059e 0x23bc2fe8b5f0dae 0x12f425382af11c6 0xabe34580250702)) (q (w 0x1a2c35c85a912f5 0x17f444a42e18d4a 0xabe15782e1095b 0xb3a170c30919d5) (w 0xabe0128381055e 0x229423683390971 0x12f43758843027a 0x1b2c4524339891e))) (q (q (w 0x22742b681750672 0x37219cc6a50d16 0x12b435c40dd8b9a 0x1a2c19c84ad92f6) (w 0x1942157c6a5055e 0x8d431543398c76 0xabc2d484ac846b 0x92157c68b0d4a)) (q (w 0xabe15784ad8d82 0xb3c25cc29d13b5 0x941c082af0bbb 0x18dc1a486fe855f) (w 0x186430b8b7706da 0xd2635586cb132e 0x196a157c2af1141 0x1674201861d840a))))) (q (q (q (q (w 0x16145cb862b99f2 0x2e5c4f48c430be2 0x1672360c5f10b0a 0x19dc53f8cf90416) (w 0x17c430886930cea 0x81c1b68b988d87 0x100c297865b0a06 0x210c0b6859f060e)) (q (w 0x229436589970a02 0x15b42798611091e 0x1a4c35c84bd094e 0x9438886c30be2) (w 0x17c431587368807 0x1ae4201897a8c57 0xabc2f886930d86 0x29fc31d89fe8807))) (q (q (w 0x18ac238867d0ca2 0x100c09e8895139a 0x1a4c36186b90c22 0xe0416782af0be2) (w 0x1672157c88f004a 0x1672201ccf90c3a 0x2c9a30eccf9040a 0xe0416c462b8a02)) (q (w 0x107a157c2af004a 0xabc44643398672 0x1a9427986b8855f 0x9bc1368d1c8d8f) (w 0x160c5c946c98cca 0x129c0a086c68dbb 0x50634583f1097a 0x1b3c379cb1903d5)))) (q (q (q (w 0x30ec44f46f58cfa 0xd0c1d081410bce 0x12b444e848f0bb2 0x1cda0a0c88f055e) (w 0x1a2c53f867d1886 0x24a1a1c5f10c22 0x9c011841f08be 0x99c0b6859f0782)) (q (w 0x194432d8843040e 0x15e42bd813d03d2 0x1b1c28f850f0a46 0x941c0848f097a) (w 0x1a2c2f886b90c22 0x129c1a186e70d86 0xfc40128381059e 0x941c081410bba))) (q (q (w 0xc0a049c88d055e 0xf1c6934141891e 0x65c0cc83f711fa 0x2c5c3078a0308ca) (w 0x1c8c39488470f0a 0x1f94319803b1892 0x1fdc3fe841f12b6 0x1b642958a2d0a2e)) (q (w 0x2f445a80b7017e 0x15fc3be848f0b1a 0x17642cc8d01128a 0x19941468301043e) (w 0x1e9c1d08831099e 0x11ac01281750282 0x123c2c680bd116a 0xb45fb85948077)))))) (q (q (q (q (q (w 0x166c2ce861d0416 0x1a4c2ef858519f2 0x265c593402d8c22 0x24fc3088693004a) (w 0x22d20a0c9370076 0x20144c58a090c56 0x9424784fd12a2 0xb40a08945126e)) (q (w 0x129c1f8803b127e 0xabc04988eb11b6 0x24c012838105a2 0x20343148c8a805b) (w 0x171c2ef807b128a 0x5b42d1859d073a 0x271c3f281f9052a 0x20043fb87fd0e6a))) (q (q (w 0x22d405e830d0956 0xe1c291894d0cca 0x123c53f89970cfa 0x24fc3088693004a) (w 0x148c016407b8076 0x7a62ef8b948283 0x25142e983cd1a39 0x5bc0b989c703d2)) (q (w 0x9b442187f702da 0x1b9c255866504de 0x1a4c012848f070e 0x1ec01d893f0c22) (w 0x50447588b5017a 0xabc04988db005a 0xee2e6831c805b 0x130a03dc6a107f9)))) (q (q (q (w 0x9ac5e14093905a 0x5be0b7828c8283 0x2b6056850b0949 0x87e13e872b05fa) (w 0xf3a133c0510391 0x9c55a426f81b6 0xb463458b10855f 0xc1a180c5611935)) (q (w 0x17a42a743038be6 0xc763468bea860f 0x14da1c3c5cd0b85 0x1a4c12643cf8d1a) (w 0xee634d83b8849b 0x18221fec6af1631 0x159c59f44658bd2 0x12b60fa8afc88d7))) (q (q (w 0x8fa27ec5d91a01 0x9dc07b423f8646 0x20e31e808281ef 0xa1a191c6b308cd) (w 0x694644428781b6 0x142e2e68d0a88cf 0x4ca29bc36b1629 0x5d41d541338b9a)) (q (w 0x153e2e58c8c8757 0xc222c6c3a11a11 0x18040ab43098b9a 0x165615f802c82af) (w 0x28922d1c68b00f5 0xf6c60b83070b1e 0x13cc19f856b08e2 0x1a2c2f38b5f1512))))) (q (q (q (q (w 0x2a2428182d10d96 0x1eac61e43078d96 0xc1c4fb8231045a 0x2d7c3188c6709e6) (w 0x129c183c68b0bce 0x1ec44a433f897a 0xcfe452868b067e 0xcfc2c28a831149)) (q (w 0x12f425383f8867f 0x46c5af43f98d42 0xfc434583f90bce 0xb42ca833f114a) (w 0x1a2c2788bda8237 0x107c4fb82d0867f 0xdd62b4856306ea 0x222c31289ed148e))) (q (q (w 0x256c4e38d2f04b6 0x1a7c40087f70f66 0xfe6012848f0956 0x15a42b181ef083d) (w 0x1b2c53380d91116 0x13d4445458f8a6a 0x22744c6858f092e 0x225434f868b07f2)) (q (w 0x13d44bd8bda89eb 0x1a2c4ec8895113e 0xb408d88a5111a 0x22741ba849689eb) (w 0x1a7c34583f91116 0x123c3fc8d1486eb 0x202406c837487f3 0x1a7c24781bf067a)))) (q (q (q (w 0x227c0d085d3079a 0xdd62af8496837f 0x222a24bc34519d1 0x227424b889b06ea) (w 0xf342e983f9037e 0x123c4ec889f0342 0x229434f80250d16 0xb408d84f5111a)) (q (w 0x6fe3088bfc8237 0x125e1e786750cee 0x168c27ac7111135 0x18a43d4458f804a) (w 0xe2c528817719fa 0x1f244e3807d105e 0x20043fb87fd048e 0x4e40ad84ab1102))) (q (q (w 0x222c287841f0132 0x16040d080d901a6 0xd1c24785cd050e 0x28ec202407d804a) (w 0x20243d683c71316 0x19d40f7807d0556 0x25ec44d86b90906 0x123c44e85cd0e22)) (q (w 0x68401283470d16 0x27642c785fd113e 0x2ffa03ec02d0236 0x17f403e871112f6) (w 0xb408d80250d16 0x7a203ec88d112a 0xa1e3088343052e 0x5dc4df81990035))))))) (q (q (q (q (q (q (w 0x198432e86c513ba 0x181c67d89f08037 0x15fc0cb853b0392 0xf1c31285bb0aee) (w 0x17641f88a130dee 0x21dc4ad88010efe 0x163e2478d150fee 0x166433281bd13b9)) (q (w 0xbd420b84250a76 0xe8414083f700aa 0x1f9440087b30bb2 0x6f668a87fd105e) (w 0x19f430389f70dd9 0x15dc2e0853b0c6a 0xaac15381970cca 0x15240de83c7097e))) (q (q (w 0x1ecc0ce85d90a8a 0x42c01283471002 0x123c68a87f712b6 0x19642448880837b) (w 0x163c312823d048e 0x42c00d81bd0dee 0x256c43b882f033a 0x20043fb87fd0f66)) (q (w 0x123c1d085d91a2a 0x1a8401283470d16 0xa1c44e401b8bce 0xfc434584a70036) (w 0x22740d083f88037 0x27642d5801b113e 0x16c44f788368217 0xf342e9857f073a)))) (q (q (q (w 0x227c2ce859f0342 0x17c43088343052e 0x1a2c253801b0216 0x22342d589d907e2) (w 0x6e016811b00fa 0x11b4445407d842e 0xe2434f830b1112 0x223c452889b04d6)) (q (w 0x1f4012868b091e 0x229434f83228217 0x6c345810b0ada 0x46e1e0859e8217) (w 0x299450983c702ad 0x1642478895094e 0x225444d83230cee 0x16a4012826b0d16))) (q (q (w 0x42c03e85a912f6 0x6c165888f0036 0x4e2e3801280b3 0x129c27989c31135) (w 0x4c1f881b9097a 0x4e00d8059004a 0x223c1358bc313a5 0x123c68a88010e6a)) (q (w 0x343a03ec217004a 0x2274135834305fe 0x1f41f884a7111e 0x6c02c82170026) (w 0x1942009c01b0596 0x3741ce860704ae 0x271c3bd83aa8037 0x18ec375865080b3))))) (q (q (q (q (w 0x1f6241850f083e 0xae2085c98d092d 0x22820abc6750d02 0xc4438040138026) (w 0x1f1a0cec637182e 0x2cf453f81eb0cfa 0x6f6328822f13ee 0x8be4008d030fed)) (q (w 0x2dda140cb450b61 0x1ef434b8349024a 0x6f60de8446824b 0x920a5c14b1111) (w 0x2292143c89b0bf2 0x18dc20f431189ea 0xb7a191c69f13da 0x36444581ef03e2))) (q (q (w 0x17f43de869f0d96 0x1a7c5e8823e8693 0x14d4191423f8f7a 0x64400484a48647) (w 0x1134134829b0d12 0x8fc0ef833d0646 0x12f419b85170a56 0x1a7c34b86cb094e)) (q (w 0x2d8416f423f8f7a 0x17f43de86cb03de 0x68444f42df8d3e 0x202c3d98a390647) (w 0x222c185853f12c6 0x161c1a4823f05be 0x2c425384bd060e 0x8fe01289d9053a)))) (q (q (q (w 0x225416fc58d113d 0x8fc2798be9113a 0x8fe34b84a7097a 0x167c279863910f1) (w 0xc9414b86b91682 0x129c3088a7f0be2 0x8fc34f86970d96 0xa1c0168013097a)) (q (w 0x49416b423f911a 0xa1c01680250702 0x8c40434125847e 0x8b42818700847f) (w 0x17cc0f786530a5e 0x27dc31c8c150c22 0xdc2143c6cb14fe 0x49444d430781b2))) (q (q (w 0x178431e8b6e824b 0x1654448430b8b0a 0x2e2c30382bc864b 0xa9215ec3a10dda) (w 0xa24332857f19c6 0x15ec303841f0106 0x1a2c376850f0a3e 0x107a144c6a1053a)) (q (w 0x147c2bd85bd0106 0x97c33282a5032e 0x2e2c3d683a1053a 0x1a04366829b02da) (w 0x2e2c3d682890cfa 0xe842f38be90d42 0x1a2c03d8895113a 0x34dc12f40838162)))))) (q (q (q (q (q (w 0x97a144c66504e2 0x15dc2bf83c71872 0xa2415281970452 0x20043fe87b30fca) (w 0x8541d085d9145a 0x20c4fb82158c6a 0x123c06780db0e52 0x1a8401283470702)) (q (w 0x2ec44e85d90bce 0x1ec44a8889016a 0x1312041c5230d16 0x201433e82ab14ee) (w 0x123c5c582bd0f5a 0xa8439482148453 0x20c11489f7091e 0x22242ec80bb016a))) (q (q (w 0x941a385e7113a 0x1a2c03d88950d42 0x36454d40838a46 0x2254041888b0a9a) (w 0x20e446868b00f6 0x1bb40b68607179d 0x85633d86750536 0x91c10a807d13ed)) (q (w 0x107c04c815b1102 0x1ae433a81ef0a1e 0x32aa03ec5fd0d16 0x24e2a680d90126) (w 0x25ec049807d1115 0x16040d0858d112a 0x20c44e889f0b9a 0x123c19288a5111a)))) (q (q (q (w 0x4942b680130162 0x2a3a03ec02d004a 0x2252041c1a10ba6 0x24e2c4868b0216) (w 0x143c28f85790671 0xa5c2ce86770d72 0x18441a185f113ee 0x129c04983f10d16)) (q (w 0x1f603e802d024a 0x1a2c544857117d1 0xb7c44e40938d96 0x223419f88950126) (w 0x27dc16882e68127 0x17841858b6f0c7e 0x364041889f0b0a 0x22541ba888b068a))) (q (q (w 0x1a2c247888d1122 0x1a7c04983cf004a 0x494016807d057e 0x1f605e88a8805b) (w 0x22ca041c3c911dd 0x2f44584093817a 0xb4450410b91ce 0x1ecc41d8ace805b)) (q (w 0x11b2092c80b100e 0x1a7c009813d0d16 0x7be44d85a9114a 0xb444783a7042d) (w 0x7bc445853f004a 0x4c09e85231136 0x4e450802d0596 0xb6009813b0049))))) (q (q (q (q (w 0x236209dc80311a5 0x7be2df88d70b92 0x7ba10ac5d1113d 0xdb46338a01050e) (w 0x1c3c01642178f7a 0xb6416b8017042e 0x4c35980250702 0x1ef42db4217894e)) (q (w 0x97e46e8d428453 0x200c09d85d511ad 0x8a4387825e8277 0xa7401286d903de) (w 0x7be00980170ada 0x16143e386f5037d 0x6f20dfc6970d5e 0x18440df8a010906))) (q (q (w 0xb6400b85c703de 0x1acc012838105ae 0x1bb20dec2170026 0x18642fb85bd0cde) (w 0x319c318836d0562 0x920dfc6af0d96 0xdb20f7c0130e32 0x1642018cc670062)) (q (w 0x231210bc1531432 0x23dc66283a703e2 0x2a2401889130a6a 0x24ec2ea86cb0c62) (w 0x5c2e388e51266 0x4c01281bd0e32 0x11fc30b86508063 0x2a243538b0f1afe)))) (q (q (q (w 0xc445286cb0c62 0xc600980170b8e 0x8a64a185c91291 0x97e47385c911d1) (w 0x5c38c899b1269 0xa1e0188013004a 0x172448b819d1921 0x4c00b85c70baa)) (q (w 0x8a444e855f037a 0xa1c00980170062 0x2a842a98c8e833b 0xa2624189d506da) (w 0x171c2ea85c9122e 0x2452150c6ab161e 0xa8449e85cf0512 0x6f42e386ab161e))) (q (q (w 0x4c00b80310452 0x2f0c4594229850e 0x259c3d68523136a 0x23ec464834504d6) (w 0x4c01280170b92 0x112c291810a8513 0xa2446388f901b2 0x97c143819d0452)) (q (w 0x4c01280170062 0xc600980250e1e 0x2162085c70f11dd 0x1a4c0f48087039a) (w 0x6f4018802d0c22 0xb600980250e1e 0xf0420f84830269 0x61c016850f0a3e)))))))) (q (q (q (q (q (w 0x129c2c281e90b36 0x6f400980170b8e 0xb601886110d26 0x324a09ac1ef1135) (w 0x210c0b6824d0cee 0x4f430886930d96 0x6f424788a50a46 0x9438781350062)) (q (w 0x18dc08541878026 0x238c24186511922 0x4d40c388e90b9e 0x171c0188611005a) (w 0xb60098025002e 0x2274018c5c9113d 0x17542e489168217 0x24542e7893c830f))) (q (q (w 0x7dc4144187830e 0x6f445286cb1512 0x943878135005a 0x4c00b810b0026) (w 0x29fc125841e8027 0x934287851f0cfa 0xb409a8013030a 0x25e435c4013837a)) (q (w 0x32a2012c9251142 0x31dc279402d936a 0x1b0209acbe90c22 0x1a8430881351302) (w 0x149420f41358bc2 0xb20dec513033b 0x178c26d402d8bae 0x8b40f541ef8b0a)))) (q (q (q (w 0xc14189878883ef 0x92e242840e8453 0x3ea126c3211611 0x17b44f140fb83fa) (w 0x91c0e541fd8d42 0xa1e1dd841e84bf 0x3302144c4ed17d1 0x6644fe42a18ad2)) (q (w 0x36c55e42bd86a6 0x2cc05c872881b7 0x1a4c0f442bf8452 0xb5e1358d1283d3) (w 0x2a7437583970481 0x17cc6138bc685b3 0xb7e34a8611076a 0x1c92190c1910535))) (q (q (w 0x15a40de43258172 0x334405c83aa866f 0x1ebc4da877b1076 0x6f219cc26b0f5a) (w 0xdac19bc33717c2 0xd262288656867f 0x131c2b783f31129 0x256c40d86010b26)) (q (w 0x216c431865912ae 0xd7c31b8c0d10ba 0x186420f86b50b02 0x144c085889d0c0e) (w 0x1b2c34a8a7f132e 0xdc6130889f0a4a 0x144c3758c23083d 0xcbc54e835f0c72))))) (q (q (q (w 0xdc6292826106e2 0x17440d08c330d69 0x4fc06c8371111a 0x227c444888b0a7e) (w 0x18dc55d43718a52 0xdd40f8870086eb 0x224c292837106d6 0xdc6355889083e3)) (q (w 0xcbe197835f1356 0x18641af837103bd 0x12f419789970a26 0xcfc0f8856d0d2a) (w 0x1bac1038348865f 0x77c31b836d13da 0x18644cb86ab083e 0x12f428981df06da))) (q (q (w 0x1aac292856d0d2a 0x77e0f8832f11e2 0x23c40ef8373066d 0xfaa0efc1f1065e) (w 0x3ec44941f188aa 0x228438c81df0d2a 0x77e14182d481f7 0x1c843a480b903f1)) (q (w 0x1bdc113862d1092 0x130c22480350cbe 0x1cb443e812b098e 0x3bc07889b50eb6) (w 0x49c3d687b10f66 0x9ac1aa80d912ce 0x6b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289377796),(9,16979255381),(11,66527433515093),(12,869299194305134752),(13,3969848465594639959279380343780892915039281188),(14,515044718053547161499015979150),(18,9335160514356768833608),(22,126034981293335217824931860),(24,126451958227045),(25,106115691372716),(26,21103563471624135504339850997604278301),(27,140202632265839),(28,125907236135081),(29,314467903544966805623409025044),(30,999917878961578119),(34,1035941177416278159),(44,8621046651157975999391358970568708),(45,123708884222109),(47,7969916788280344584325),(53,1148557008100139191),(54,16912425057),(55,108202919607636518030991401),(59,12953509940),(60,140202632208556),(61,1121530463137833161),(62,6715317451105015078933),(65,9371756723147742289941),(66,16711688246),(67,140203236565158),(68,140202632143007),(69,15237573608719084118071),(73,8486204891529061244949),(75,8302034751047723458720),(76,8302007724501753921695),(79,1819489987813892140),(80,106113677393950),(81,99135754568056224505733137),(85,1148557009710866622),(86,117661972979867),(87,7748447747163028619411),(96,4665511347147453021144332090482857),(107,12617964804669790478343),(109,11437373169107428777991),(110,13134568225872583925796),(114,9408812373322373521543),(118,37056632180424777868648959363538632844),(121,16711688244),(122,8458014895814649470761274418831366),(123,77078356052838589461323934),(124,1071980419862626473),(125,9408979024651332886615),(126,27203967239142594794635270),(127,345768760463617649278324521429855204778139),(129,215427259202840380428823994399),(130,102265185853586),(131,9372022476213258363054),(132,16912425025),(133,126459139006569),(134,1148522920018280607),(136,140200551743647),(141,584377824689800799288105926788),(143,1099008066954502340),(146,103669226418631032005124134),(148,37783433354946641343717405),(151,1121527164602982497),(153,32644797613767974375989252),(154,5132066197616435160331963644412072),(155,954875284611965063),(157,1026930677478531177),(158,98966516178965),(160,11363577191111229612061),(162,86867928686625),(163,1148557008569901247),(165,85768417058849),(166,1062973220607885481),(167,1148555358832697527),(168,12885926009),(169,12483698857),(171,1130507972356915350),(172,869299194304913553),(183,11363464594523139973161),(187,107598235323386772274356229),(195,1035953272043544681),(202,4706083583113257583045430704406660),(206,139102852391118),(212,9408965512753544028359),(213,616568497283720817802066059390),(221,1148557009710751933),(222,16980287694),(223,1148557008771539127),(224,77078245480481431196590214),(239,136351657033781),(240,619028357324096065915231395997),(241,38083524784862568542208030),(244,1139540463600836772),(247,1040457422299799716),(248,1004420378071195782),(251,105015844151468),(252,11363433064927097757716),(253,1121520017173192864),(254,1121530463137734857),(257,1139536613296578748),(260,130857454665901),(266,126451958226985),(267,5172603778516096750461322916217001),(270,13208337187768711503919),(271,41543324348218522390642658449754120375),(273,13245226163519336554518),(276,1819487788119474205),(279,103064763508823717417771046),(281,619028357324096065914090545309),(282,129757942767783),(287,1148544913941979311),(288,1062963875161702575),(290,1387177408666705956),(293,70125999545369695016329352),(294,139101174472881),(296,106115355779217),(299,591805464962424588981524570308),(301,13208364209366676987945),(303,89464347867006408698503176),(307,89464347903039054343880711),(311,26297162171439285639913479),(314,604184865318429938479321612437),(320,11474343244840013709350),(323,1031444175731146949),(324,1121530463137833173),(329,128150748948012475185659933),(335,9408965514402811355295),(336,9408979025202767323295),(342,128150822743997068924469279),(343,108313439338637),(350,11437553313092724973609),(351,2250741493063529701382),(360,1148557009912176828),(363,11363649245956488470569),(364,9334989363831933214881),(366,40878608940755437874414784485063458950),(367,9335083944373252595860),(368,257522661737839316826474324009),(369,1148553159809269919),(370,1148557009912037549),(371,139103322095820),(372,140204511649982),(373,257522056684620191652565516308),(374,124826092160020613624643610),(378,224851335888900),(380,9408852905719019782279),(381,9076897086833086128283),(384,1148538315932745878),(385,125907840344228),(387,30528845325015145781846047),(388,93997782959226897801060393),(389,1148554809681158351),(392,17047486529),(396,1008928926306238620),(398,136904701681880),(399,106115557081245),(400,4949472500775113761826040330748036),(401,126447528517671),(402,11363649242107862032389),(403,1139536613699035293),(409,130857723297997),(412,93997782959210404992327709),(416,1139541563179245744),(417,9335174023512558469308),(427,9003056068993060732965),(428,574473699433001609407595872390),(430,106115691282591),(431,140200686117036),(433,869299739899117598),(438,140200551833772),(439,11437373174605322559519),(442,1148557009241153740),(444,15385071003414905397316),(445,1144019871287656606),(446,12654934865557425012774),(449,1112516666678870180),(450,1144037459043811393),(451,13134545706772720951337),(452,3136315823437887479837),(467,28412966877254317213392927),(469,7261835529744121302002566739337220),(470,4021840609816753848364),(475,7969952822025367494789),(476,8560320698774204096645),(479,8560320698775009263749),(481,604183655912936430039030988932),(484,9371648620261259255829),(487,1121531562515243209),(489,31133160660864922755940356),(490,3800421137435417001991),(491,4685864854622742945823),(506,1062977069167222960),(510,1044962122311065775),(513,604186074354943536046754136232),(520,17046675521),(521,17047224445),(522,977349846669787201),(529,12885942397),(531,9408974512256620175517),(543,1139537714687410376),(544,15033409601),(545,13208337187768711651407),(546,9408960997607634886813),(547,1139536614907257008),(558,1035950524204638342),(561,103064911087296948547690516),(562,1108012517094449353),(563,108210298305266000844955695),(565,1148557007630278815),(570,8302034751047723122833),(572,123709689569481),(574,8191327264457543311495),(598,4575283464424686755886),(604,16711606324),(608,30528587061577169355743252),(615,107598124629397786098835497),(618,999917878962077846),(621,8560320698775009566884),(634,15033425985),(637,74357498236005666696560806),(638,107598198429891477224464425),(639,1148540514352070815),(640,1148557005885464733),(645,33249260523574189116170278),(667,9408947485158948462749),(673,1144031963700273247),(679,13208364209366677250121),(699,1071984270166769830),(705,131407143452876),(710,3800484190580992712745),(715,1139536612759666865),(719,1062977070777794724),(722,1139538263033880752),(730,1076488417469587590),(735,1035953266741813289),(764,17046446145),(785,9298230997419579277484),(806,7121298999746992775313),(807,1022632168259496368033604354070),(820,1945622115810689074),(859,140204444655847),(865,9335174033409303806120),(868,7261360160767892008836136314413060),(875,1148557009912430780),(878,75264192600716640725336161),(889,74357498236005666696650924),(896,140203706269886),(910,213856219611140),(913,218254266122244),(915,213858904293420),(916,222652312633348),(917,75566866777478066511241399),(918,3514711),(920,31133308234815862091358230),(922,3547445),(923,9187541525778134745284),(925,11363487112520941248532),(932,216057927548972),(939,3514653),(956,10957658747848140128288),(957,3481897),(959,3547433),(961,128452426897000134244352014),(962,217707194990636),(963,126941269622481847775969294),(964,222105241501740),(965,224854020571180),(966,4575283472122610548780),(968,222657145061452),(974,224307217989731),(976,257522055762161382530610438152),(977,3121461),(985,3547447),(988,3350845),(990,140204712566957),(995,9335097462319832539309),(999,1535760461839237140),(1006,126034354072493372836585513),(1008,15200585535083281694728),(1010,3481929),(1011,3514697),(1013,1878068121400131634),(1016,1134992872366907445),(1023,3514709),(1031,1031448024021803144),(1034,15385071003414905503780),(1037,3514721),(1038,11437373174605322534943),(1040,8560329705973257527462),(1042,1071984270032773325),(1043,1148541615004664012),(1044,140202833862860),(1047,3481957),(1050,2941225),(1052,3449191),(1053,3481959),(1062,9002984002601855000597),(1071,9003056068993060806857),(1075,631425893670432554441829171358),(1077,139654889152577),(1078,9298185943824139755625),(1079,3416445),(1080,26296534923593984560586772),(1081,186922681393172),(1121,139654889152609),(1127,1144052860461187169),(1176,1144037459044016224),(1192,12618036868861838114889),(1195,3416421),(1196,9408812373322977894598),(1197,3383639),(1198,3383607),(1199,1071984270166614182),(1200,140203706269907),(1202,1396149973036736534),(1204,186922815889428),(1205,9408839395470833500310),(1208,1013428127551529110),(1209,126456656355462),(1211,13208364209916567396422),(1212,119305065365576),(1213,119305065463880),(1215,1139547611433074904),(1216,1121531562716569813),(1218,2941271),(1219,3136320334185749331972),(1220,107598235323379625314820132),(1221,3416405),(1223,4295409704),(1224,8523368657784919367830),(1225,8053588008),(1226,12147228712),(1227,1148557009576886460),(1228,13208332683068834390054),(1230,7822288786995836600404),(1231,1396146124410445839),(1232,1697903792319922196),(1233,1387138925356941332),(1234,139104060145843),(1238,968384434159108228),(1239,3088693),(1240,1144050653183541345),(1241,1121523315305422983),(1242,3416373),(1243,2793781),(1244,25692699239112873404039188),(1246,1013431976446255264),(1247,257522057164249056065618214932),(1248,1148557009912398040),(1251,3383655),(1252,13171443699621292458022),(1253,1139541563179573456),(1254,16980230301),(1255,73752518749803148616515732),(1256,8302007725051375820960),(1259,2287643992258964013076),(1260,16711589942),(1261,16710549556),(1263,74357940935341590908985522),(1264,1387154318989631508),(1265,9187586568371679437001),(1266,9003056068993060806852),(1268,1121530463204991192),(1270,1148557009711120606),(1272,109960826789897),(1274,886458763938104537795170590758),(1275,139100905971886),(1276,1387141674270367780),(1278,1396149973036736550),(1280,1035937876733272169),(1281,89464348029142593159110694),(1283,76473634987712128990462130),(1284,1531270608053510173),(1285,16912474209),(1286,136905640370273),(1287,12885942369),(1288,136901345402977),(1290,17047715937),(1291,16711491636),(1293,130857454641328),(1295,136904768676053),(1296,1400671166997774358),(1297,9298230997419579539660),(1298,100067437764742),(1300,140204578291884),(1301,28412966863738020437475350),(1302,1531279404348096585),(1305,74357940935341591244529842),(1307,31133566403654604560826376),(1308,11437373174605322436639),(1310,26297162157928486757777430),(1311,1148552611127369911),(1312,56829324605287432133439569433671221335),(1313,9224227824150620070042),(1315,1148557009711120574),(1316,1396146124611698710),(1317,1540278906014556182),(1318,89464237222577360865640456),(1321,9076811516241478590614),(1322,8302007728900270194847),(1323,124825649627337670324174870),(1324,72241914774010535626440844),(1326,74357239914028594649227462),(1327,9076811514592278274246),(1328,972895730301067411),(1329,9408965501208202059959),(1332,1148555359033942175),(1333,1013428677844263072),(1334,124825428261900238379884582),(1335,8560302678878136598664),(1336,8781695141208258961583),(1337,9076870067985173766183),(1342,1035937873579024425),(1343,139105000005820),(1344,1135023662853726292),(1345,140204444541154),(1346,1148553160883462334),(1348,140204511650014),(1349,1071982620496699568),(1350,1144014369299832886),(1352,9408852906269715611798),(1353,74357940935336641697374386),(1355,10921224683490514436137),(1356,1148553160883183793),(1358,139101174472878),(1359,9076870068535266418886),(1360,1148553159809417388),(1362,9261364533069014925476),(1363,9408947485157673500831),(1367,1148557008100319422),(1369,1148557007630377119),(1371,108202698242201285109932073),(1372,9408812373322977894601),(1373,139102516789452),(1379,2361444477154332344336),(1385,11437229051170506792998),(1386,1148524020469325969),(1388,13208337187768711176199),(1389,13208337187768912715823),(1391,544994935452770340),(1392,102762421292395219801653252),(1393,20737630312),(1394,64986846921532349673291806),(1396,113945317250806005604073494),(1400,1148545463832150192),(1401,13134568226422474448964),(1403,1148557009039663285),(1404,19932323944),(1407,140203236507838),(1408,1148544913740849353),(1409,13135104156977221902372),(1410,10920940888539839766533),(1411,1144019866589339712),(1412,12953534641),(1414,138551350992993),(1415,1148557009711014095),(1416,1148557009576632508),(1419,1819489987478298665),(1421,1116998269093740641),(1422,7969961829224622252167),(1424,9076798001594171441302),(1426,186923084324932),(1429,1148553159809441964),(1430,31133566412661804285370376),(1433,1148544912331448513),(1434,999917878961037335),(1435,1585381974309847072),(1436,8523368657784785150088),(1437,14631444681),(1438,139103590383803),(1440,1139548157161939118),(1441,1148554809681100897),(1442,2941239),(1443,1616826354777866278),(1445,1148557006153965749),(1446,981902929958609095),(1447,609136625549358428175966994566),(1448,8560262142083443769477),(1449,574473094970082798742581878982),(1450,73752444949314404689027219),(1451,1396198901773951014),(1452,9408974512256620175567),(1453,1148555360443285679),(1454,1148555360443162783),(1455,1148554810553598168),(1457,7424248318089640411994315257593902),(1459,4706088535477877643381044008779910),(1460,11437445232199360462895),(1461,11437445226701466550279),(1462,1148538315999994054),(1464,1076486768202145926),(1465,122608969900183),(1466,9187451443338951557268),(1469,76473782561643824523026564),(1471,1711436585125961788),(1472,1932090974889607188),(1473,140203236270257),(1474,1044961021591658672),(1475,131404995559591),(1479,9003056068993060610221),(1481,9187550532977523703905),(1483,1121526065091354820),(1485,1035925232349929606),(1486,1062977070509400240),(1489,1531279404348022804),(1490,1013431976446206112),(1491,1013431976379097248),(1492,75566940623003906559590578),(1493,9224493560170953719986),(1494,1387141674270367764),(1495,9187586568371478134985),(1497,3136315820688974168093),(1499,20871848040),(1502,9408884439714182586569),(1503,1148548761964372158),(1504,140202833731774),(1506,1067452079008948356),(1507,8449581680390569533588),(1508,1148548761964232863),(1509,140201625632927),(1514,257522057164172478927826354196),(1515,9076770979996205965462),(1516,1121518367436087446),(1517,1148554810553467081),(1518,36875853429412795251048468),(1519,9408960992110882447510),(1520,140202632405182),(1522,15385134050509878386741),(1524,136905574113496),(1526,1121531563521908952),(1527,9076798002144061571207),(1528,1121518367436087431),(1529,11363757329598631878676),(1530,1139547610493419735),(1532,1121530463204942039),(1533,9076770979996205637767),(1536,1148541614467653792),(1537,206716306792489),(1538,1130525566757953671),(1539,206716307021865),(1540,1148547662922703056),(1541,1071986467646464175),(1543,9076798003793396162695),(1545,140204712960188),(1547,1148545462221480112),(1549,1031442526463713481),(1551,9150634525732254580777),(1552,4990042282019735149658621567631494),(1554,9076798003793396162710),(1556,70126147096801536703266948),(1557,1044961020786090148),(1558,7932955736241568268438),(1559,9003056068993060544676),(1560,586853704731496090487578239174),(1563,9408911461862038323398),(1566,1148545463832068262),(1568,116561655931045),(1573,103374594981762692249214998),(1580,31133566520765789206003734),(1581,107598235323386772274618404),(1583,1148557008301646014),(1586,1031442526463664276),(1587,140204712976574),(1588,1121530463137833175),(1590,206716307038249),(1592,1148554809748136137),(1594,169880251416596),(1595,9187541525228378857685),(1596,2941237),(1599,1139538264174731440),(1601,1148555360644874430),(1602,71951727107388618047669606339116867622),(1603,75566940623003356736667826),(1605,108202919607636519910301769),(1607,139103322194126),(1608,16980385998),(1612,12618036865013211799574),(1615,1396163716931960851),(1619,9408852905719624155286),(1621,11437553330685045162015),(1624,13909331477518141268036),(1625,129757941997617),(1626,119311306784854),(1627,8486529194685113376822),(1628,27203967239144242988359686),(1630,1071984268623061157),(1632,1148557009912447198),(1633,136905774579814),(1635,11438129849720592064565),(1636,131406606581964),(1637,999917878961954963),(1640,11363649242107862130708),(1641,11363734836890000859156),(1642,8707908163811694452869),(1645,1783478785128718412),(1653,11437445230550093045801),(1654,1148555360645005502),(1656,89767428043307229095829545),(1657,38387195256937462955900969),(1663,31131795439656287464644612),(1667,1035941177416278183),(1673,11363649245956354228265),(1674,12544240880419607224340),(1676,1396149973305188390),(1681,143617668984422448746939432964),(1685,9076901588234093125782),(1688,14647106637931078631428),(1689,15976758415610691887133),(1690,14647097629632178044934),(1704,123709689544861),(1705,15101182109),(1707,138551351042169),(1711,869299194304921649),(1713,1139534406487547925),(1720,93091014645392451370721300),(1722,76473561133181838197891236),(1725,8523409190730717511876),(1727,1148541615004565708),(1728,16912474233),(1731,74357498236005667501957255),(1732,10920940892388331790341),(1736,12953493558),(1742,140203236565190),(1745,9408695262138332397718),(1747,9408663734191759081622),(1752,1139536613296603300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754677 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228405cc70d1149 0x1c4448640fb81f6 0x1c645834127929a 0xe044c94127824e) (w 0x89e60b841e8257 0xd216ac1a114d9 0x207201ac53d027e 0xcbe13580d91442)) (q (w 0x312a19bcd9111bd 0x219442d87b312b6 0x1ad219fc5d70d6a 0x15ac550434995d2) (w 0x1b5c30c851306be 0xd7a1b8c69f0376 0xb9634f81bb05ca 0x15b425e83710156))) (q (q (w 0x195a1b8c0fb0d3e 0xb3a1cbc619040e 0xddc11686590bfe 0xbbc1cb833b0a02) (w 0x3304228869f0156 0xb3a116c1bd0c6e 0x1a7c055836d06e2 0x8b436b8619037a)) (q (w 0x321a1cbc0fb06e2 0x73c1bb8c3d05e6 0x2d7c32c84b3049e 0x29fc1cb85ff058a) (w 0x330422a8451045a 0x1a540de86370156 0xdc407d869f0d96 0x227c3988894845b)))) (q (q (q (w 0x2244446888b01b2 0xdc606c888a849f 0xdde0f281e706ed 0x107c150c6370541) (w 0x3ec29283978a26 0xce4655422d845a 0x1cd45828cd087e7 0x4cc06e88330efe)) (q (w 0x68413585cd02ea 0x222c1f988888267 0xfce44e81a1114a 0x229444580351111) (w 0x214294888d07e6 0xfce2fe89e2806b 0x278c1618135049d 0x150c01a85f10d86))) (q (q (w 0x1c8a01ac695097a 0xd3c3c28ac700a6 0x327c06d82bd03ea 0xce409989fd038e) (w 0x6846788cf30b9a 0x2c0a029c17504d6 0x194c5c9882f0c0e 0xe4c14686350f4a)) (q (w 0x36e2f382ff153a 0x15bc2bf88151031 0x18cc0a484691726 0x144c0ac841f1102) (w 0x181c30b861906ba 0x19f436e41358bce 0x4d437685130a4a 0x1a8401285d901b6))))) (q (q (q (q (w 0x5d4029889f0bce 0x2294444889d0a7a 0xe0435986950026 0x214294888d04d6) (w 0x194c229841e804b 0x19f453f83930cb6 0x149435c84b50b36 0x18442f886c30a26)) (q (w 0x9401a40538d2a 0x8b407d888f00a6 0x266441a8a4c804b 0x14e50788a4806b) (w 0x9601280db845a 0x3ec01282cd01b5 0x2fa43088c76804b 0x198c14040db8d2a))) (q (q (w 0x222a09aca3d0552 0xc820a4c525072e 0x27dc0d984b7000e 0x2aea0acc6950462) (w 0x1a140ac8c3d08aa 0x2a0c5f48c6701b6 0x1cc444f8b430bce 0x1ef4292829d01b2)) (q (w 0x1a541f98895111a 0x276434f81490a7e 0x284407d8025114a 0x9206dc02501f6) (w 0x226c07d80db0596 0x2edc4fe40258a36 0x3ee2a98a8881b7 0x2220a4c1a11331)))) (q (q (q (w 0xabc04a41598ad2 0x8b61b58bca83eb 0x18944a886631915 0x294064424f8a6a) (w 0xabe04288928503 0x195a156c83b0559 0x4c44b42bd8c86 0x11fc20f4025804a)) (q (w 0xe5e14182ce8643 0x68464243f9853a 0x93422344178efe 0x8241b642038406) (w 0x2f2c0ac810c849b 0x56602b825e821b 0x344a12fc6250a9d 0x34c69844258cce))) (q (q (w 0x17ec1da8408888f 0x112e2fd84da8893 0x10be217842b0b35 0x113648585c91211) (w 0x114648485d51205 0x114e47485cf11c5 0x10620780410809 0x271c52b82a30b65)) (q (w 0x88e11185b08547 0x290a236c1d3081d 0x1424296448586b6 0x26c08a842d0af2) (w 0x155c27284d28913 0x125e3588a630cfe 0x155c259c2b30dfd 0x179c5af44b58d62)))))) (q (q (q (q (q (w 0x199c4df44bf8d6e 0x5d42ec83a117aa 0x13162738b5e8987 0x134a263c68f07e5) (w 0x2a7a280c49909be 0x19c426945098c66 0x14ee24684dc8a5f 0x32f229ec9e10955)) (q (w 0x79420c847b0c86 0x15360cc8d228a87 0x16f42dd804b0365 0xa3c3d186e28ad3) (w 0x26e22b5c317017a 0xfb22c7c1730746 0x12c15c459197de 0x16562a9814e8b27))) (q (q (w 0x225a2ccc3d909a5 0xe8457945a38a36 0x16ae22b86568b53 0x168c2dbc0131131) (w 0x17264d086b48b87 0x16662aa84e50b31 0x11f46658b510019 0x1554272846f07b2)) (q (w 0x17de16188a08bbb 0x223444e81750b91 0xaec09d888f027a 0x148c2fb82c10b46) (w 0x187621f8a008c13 0x86c2d7843f113d 0x144114819b0392 0x12444c3828f0f22)))) (q (q (q (w 0x12ac1cf86670cc6 0x262c4e381730962 0x217442d89a10e6a 0x222421e86b510ca) (w 0x2be44468895083e 0x4f403b84a70c3a 0x182415d851f0a46 0x168c2fb82c10a1e)) (q (w 0x13942aa809680ef 0x171c2ee8c8e812f 0x66e2e180770a1e 0x33440268cff038d) (w 0xe7439a840703f2 0x3743bb84af1066 0x227c303802d08c6 0x5d416c85e90dda))) (q (q (w 0xb42f9889c805b 0x2224007813d111e 0x19c4246800d0576 0x11f466585230cfe) (w 0xf642cc80970bba 0x147c20f855508de 0x1dc272819b111a 0xb042e186b10bee)) (q (w 0x134a016c50f0b46 0x1aa44f640778d06 0x66e0ba8a3681bb 0x11d20fcc44f083d) (w 0x19ac297421b8aaa 0x15640ae8ba68453 0x10342f983c485b3 0x155428d803d080e))))) (q (q (q (q (w 0x2d340068479083e 0x10fe28f84e50a1e 0x10fc227c00701d5 0xed42fd859e887f) (w 0x36740f8870088c7 0x16142f085ba83e3 0x12c043446f8d42 0xc540b744759b3a)) (q (w 0x19ec34384d282df 0x15c3bc81ca862b 0x15144a84479848e 0x2f1439b447d892a) (w 0x12562f8868d0b42 0xfda0f4c61103d1 0x34d2297c4430796 0x124c2554545816e))) (q (q (w 0x17de1f684dc8bbb 0x1bfc380867f0c6e 0x1643d245fb8d52 0x294a02cc26b0f3e) (w 0x139c26946098aae 0x3aa30ec5570d46 0x2fba315cab300d6 0x15445f7462d8aaa)) (q (w 0x1b4c10b8c368c77 0x18c42f5867d0da2 0x20e43c342179512 0xc5c5d945af8b5e) (w 0x255c4c484a88cbb 0x1c5c4a7465f9316 0xf942844693804a 0x1a560d08a488a13)))) (q (q (q (w 0x2792360c3b51851 0x1b045e346c78be2 0x1b3659d840e8d83 0x1b760d083cd0269) (w 0x15f4286851903f1 0x1b9e57189a283f3 0x1bd622b845b09a9 0x1bde35683e514b9)) (q (w 0x1464381c50d083d 0x1c6e2c08bd48e0b 0x1c1238fc69d16a9 0x21ac488472194d6) (w 0x1c7e24e871e8e4b 0x9ac0d083390551 0x1c6e0ba871a8e5f 0x35ea2a8c5511849))) (q (q (w 0x6844e4473187be 0xe1e2e68581070e 0x344c1c383a500b1 0x199c094438784d6) (w 0x34cc40c41298cc2 0x17f45fa4661903e 0x6ac237473389d2 0x320d5c5851986)) (q (w 0x2a42053c029014e 0x13143368671096a 0x12d630d83f488df 0x1ce630985f50cb5) (w 0x1cf620c841d0a61 0x2d5a11dc23b0101 0xf1c3ba84d512ba 0x287a39fcb2d0392))))))) (q (q (q (q (q (q (w 0x2d3426c47418be2 0x169624085a489b3 0xf0a064c0070191 0x16d430e47438502) (w 0x2d7a30ec67f180a 0x2fb23a3c68d0be2 0x139c351874b8d1a 0x10142188b528e9b)) (q (w 0x194412986428e9f 0x1d4e1b48b5a8c87 0x1d5634f8a851725 0x2f6a138c2710a99) (w 0x1a3c0fe475989d2 0x190e321865a83fb 0xc7c19686350c45 0x16f40258a248eb7))) (q (q (w 0x1a140f0475d8b76 0x2b407f41e18cfa 0x3fe221856e815b 0x165a221c47b1709) (w 0x1422129c253153a 0x184c08f45098d5a 0x2db460783ec8b2f 0x8ee22f823a8d0b)) (q (w 0x117e6ce847507d5 0x2daa3afc96112b1 0x51c055476195b2 0x31fc5a640ab8d52) (w 0x1936132864c828f 0x37631b856501b9 0x2caa284c5df0a11 0xf7422447638d52)))) (q (q (q (w 0x91c596444980ba 0x2f64052800c8ecf 0x2c064476997e2 0x8de11b80808193) (w 0x9e01384350781 0x196437d86d302a5 0xbbc10381f682a7 0x15dc5b982b883ef)) (q (w 0x1abc2f581ad12be 0x1abc1f18d86835b 0x1a6c2c28b8e85df 0x128c4ef43e38bc6) (w 0x11941fe841f03d6 0xad4057476b8d5e 0x9dc309876a815f 0xbbc1dc800d0d36))) (q (q (w 0xad61f185e30b0a 0x6bc53882390571 0x217c1f543e38d5e 0x208422b85e3883e) (w 0x1284005869b0b0a 0x119420f476b8946 0x167421983c10edb 0x1abc10f82970b42)) (q (w 0x19fc004869b0b0a 0x87e25184a1093a 0x87c158876b0b79 0x178a10fc5850d5e) (w 0x16f415c845701c6 0xbdc36a800b1042 0x161413b821f0d12 0x1db214bc69b0d5e))))) (q (q (q (q (w 0x9d42d0859d0866 0xa5c05780c50532 0x87c34482fb0daa 0x1a6c13b85850d5e) (w 0x6bc5c781ea815f 0x87e057869b0b0a 0xf8c0f58299185d 0x2bc34d8277014a)) (q (w 0x84414d42978b0a 0x84634d81890b3a 0x2bc10f829709f6 0x2be13b85850d5e) (w 0xa6c0f584a51525 0xfac13a8615083a 0x1c0c683b90b3a 0x1c1c494421f8d36))) (q (q (w 0xac638488a4852f 0x29c40d8821f0019 0x161435785bd0b76 0x3210fc0af04ee) (w 0x1684015827505de 0x9dc2c281890422 0x1292015c0af0d36 0xae417b86890a0a)) (q (w 0x1abc0d888210092 0x2bc34d82770b0a 0xac0f580af001a 0x1a24282841e8423) (w 0xef414d82f10c66 0x6341dc85a104ea 0x161435781eb0422 0xac10f869b04ee)))) (q (q (q (w 0x341dc83ea8423 0x19041f188210092 0x9dc2c28211035e 0x2e3a108c21f015e) (w 0x279420f421f8d36 0xbdc344849b050e 0x16e41f580490572 0x87c0f5869b04ee)) (q (w 0x1abc108858507fa 0x63400642758c66 0x32178c1b105df 0x6c417882f7877e) (w 0x2bc13a85c10363 0x9d635782110b0a 0xbc6006818d05ed 0x2bc2c281b10b79))) (q (q (w 0x166a0d8c6af0422 0x6c413a83b5056a 0x6c634d85850422 0x8462c280af05e1) (w 0x9d635783e91b0d 0xad600683bd0b05 0x28cc15a82ef0b41 0x16ec0d7802b03d6)) (q (w 0x1a6c13b86af0b82 0x6c413a8211015e 0x28cc37942b58b0a 0x6342d083bd083e) (w 0x9dc357802b001a 0x9d410880af0d36 0x6c415a83e50b0a 0x2be24f8a068057)))))) (q (q (q (q (q (w 0xa6a015c5df0055 0x6c634d8189066a 0x35d2108c5b7112d 0x197213ac69b0312) (w 0x14540644277891e 0x2e5a15ac49b0976 0x86a177c43b086a 0x31040f4421b82ca)) (q (w 0x6aa08fc611023e 0x1a645d441ab8bc2 0xbc6354860883d3 0x2fa217bc519083d) (w 0x169c0d542fb8d16 0xcd638886928357 0x18ea1dfc6d10b29 0x1a3436343e3893e))) (q (q (w 0xfae2f9844287d3 0xfca1fec4e50e61 0x15943af43f38d16 0xeae13583aa8867) (w 0x1c6a21ac3a10cbd 0x11d40f8443b8b9a 0x110e2e986dc83e3 0x163a20bc5cd082d)) (q (w 0x173c47d4475817e 0x4c6c0449f91e6 0x85c5de8d7e8947 0x161418184a3114a) (w 0x2292252c0170b8e 0x160e45184fb8e0e 0x734043458f8026 0x171c252858f15e2)))) (q (q (q (w 0x228a043c0170906 0xec42cb41cd8026 0x107c5de88a4894b 0x128c2c280170b8e) (w 0x16f411585688b1f 0x9ac32e422b8caa 0x253c48088ef1172 0x1a6c290822b0c62)) (q (w 0x163c30984a50cd6 0x5c2e3848f0026 0x128c04385850906 0x12ac18b87ce810f) (w 0x253c47780831172 0xc0c0b685211812 0x1abc232841f0c26 0x123c00980870056))) (q (q (w 0x161424180170b8e 0x1b4407d402b8946 0x21e094865c8107 0x128c01580831149) (w 0x3ee163888e8057 0x98432d8607010e 0x227c44485d1111a 0x54424185c70a22)) (q (w 0x228c015848f002e 0x1c1c4a440878026 0x8ae13081508253 0xfac113c2271149) (w 0x21e04380170b8e 0x2234043822b0399 0x5c10a81cd0e0e 0x42c00b402b8056))))) (q (q (q (q (w 0x2e0c578402b8056 0x1c544528893010f 0x171c00988a30e0e 0xae0158483002e) (w 0x20c10484730641 0x1bfa104c5c70c62 0x76c0db8973056e 0x107c01186d10aa6)) (q (w 0x11cc23f83c1000e 0x185401c81830cb6 0x824500818704b2 0x242a0f2c5c703ca) (w 0x11fc39c82610e2a 0x61c104c947083e 0x7c409d42159402 0x240a0d6c631035a))) (q (q (w 0x11fc39c82610e2a 0x7c62e7891b083e 0x6b45008187042a 0x1e41b6855b0aa6) (w 0xac0f28013097a 0x5a0d6c4a7002e 0x824015801303e2 0x4c00b8a01030e)) (q (w 0x1c5422841f18056 0x117c43686231706 0x156c2a981f10c62 0x7942e38013097a) (w 0x7c625380170056 0x1c0409d823f1451 0x82631882171512 0x268a0a8c1511145)))) (q (q (q (w 0x4c0a8421598ea 0x7940f8870106be 0x54625380170056 0x8ae45685cf1165) (w 0x1fc438a88711199 0x243a11fc0bd0026 0x5c115823f0cba 0x8fe135848f0026)) (q (w 0x8fc22981091329 0x127c53e80130a22 0x82431b841f035a 0x544088835f03e2) (w 0x5c01584a703ca 0x85405e822a8223 0x5b40c284530a22 0x127c0c38a01091e))) (q (q (w 0x54431b841f035a 0x7c425381e50412 0x2d9a11fc0170056 0xf040118649000e) (w 0x19dc11f83830b3a 0x171c0888aa10cd6 0x8240c38a01035a 0x5c25381e503e2)) (q (w 0x4460a886390056 0x61422980bd0429 0x10c4115859f02da 0x127c08886130a42) (w 0x7c41048a01030e 0x123c25381e5035a 0x229401580170b8e 0x38c2fb40178946)))))))) (q (q (q (q (q (q (q (w 0x712088c6b10016 0x445ea415195a6 0x27e40e38059002a 0x160413581a119e2) (w 0x155c5f7401182ea 0x10b452a40158d52 0x6b62fe8bf8830b 0x15f20f8c4e708dd)) (q (w 0x16441144209885a 0x8ae2478d14842b 0x117a11fc1d30895 0x198c5c042b78616) (w 0xbae17589b8858f 0x162225c1a10a15 0x18c43aa44518752 0x1b442b186fe88a7))) (q (q (w 0x27e415f89a288bf 0x124424980fc857f 0x228a232c4b10956 0x292c153446f8e2e) (w 0x532248c95d12b6 0x10c421b8a6f03ae 0x856338821483af 0x1a0c614802109b5)) (q (w 0x7ac514872a893f 0x9e01382128947 0x112285c3c7194d 0x1dfc0a8404588b2) (w 0x26f20a8c1990f66 0x2f45d641998ab6 0x158e05e8bf288b3 0x21a2c7c0bd0b91)))) (q (q (q (w 0x3022c8c4830bd2 0xcac44740c18906 0xf8c316841e8657 0xd260d083488b2b) (w 0x282a138c27304e1 0x1c2444d45978026 0x19bc1618b4e8b3b 0x17b44d9807b07be)) (q (w 0x1ee35184f1059a 0x9ac66884510875 0x11463468bae8877 0x2f1c26d80290929) (w 0x13be27785fd076a 0x8ce339866d0465 0x194c32d8239020d 0x159c14f4107871e))) (q (q (w 0x16861c9875a871f 0xe6a0d5c6310355 0x181c11e82ff020e 0x17340998cf30022) (w 0x7f4638889f114a 0xb0c44882cd111a 0x1b0c50a41078bfa 0x1a34141874b17b6)) (q (w 0xfa41c981e08b73 0x8b420f83b107d6 0x78634f836b08be 0x222c06c853f1455) (w 0x6ac44f81a103c2 0x19744448709114a 0x2264108848f1146 0x223425385b909d2))))) (q (q (q (q (w 0x2274161889104d6 0x6ae44a82cd01e6 0x1d2c33b867909dd 0x22740d58979112e) (w 0xb3407982830d66 0x41c44b41ab912a 0x20dc1d541e1912a 0x33c435e8be5017e)) (q (w 0x123c45185810876 0x2264108889f114a 0x129c35186a10d3e 0x16e650686b88727) (w 0x189417f8d5f0895 0xcf402c8ced1a26 0x173421d82e1017e 0x16e445284bf113e))) (q (q (w 0x9ac1c986b90cda 0x22342fe82c31122 0xe4e0f08895059a 0x78c36f81510cd1) (w 0xaa402c80d91a26 0xc24170860b017e 0x16042e681330876 0x9ac24781750342)) (q (w 0x2d0c281822683c7 0x78c44f8b331706 0xb3444685fd0702 0x1c241618891114a) (w 0x13a444c82111146 0x6ac0f084a70726 0x1e820d5c0f3112a 0x15ac11e8bdd0b16)))) (q (q (q (w 0x222409e865b062e 0x29bc2908437009a 0x1d3c22a89d1083e 0x120c28182830b12) (w 0x70a0f0c89704d6 0x1dec25786e30516 0x1eb43d7898b10de 0x32ac11e804d073a)) (q (w 0x222c545840d080a 0x107c04c845b08aa 0x68420186070c26 0x1a341e7889f0cee) (w 0x1af40f0889d063a 0x225c108848f1146 0x140c44685fd0506 0x26644c81fb0906))) (q (q (w 0x19dc33c84ef1139 0x41e14184c7020e 0x1ec20f84370c85 0x22443778099012e) (w 0x120c28185fd0586 0x266166810703f6 0x227c45181e31139 0x21c4e083cf1132)) (q (w 0x264452869f0aae 0x22344488107112e 0x120c0fd85fd0586 0x226c44a897b059a) (w 0x3cc0d586b30702 0x26611881b6810f 0x28aa083c6070ad5 0x36429f889f0342)))))) (q (q (q (q (q (w 0x55444d888b08a6 0x9ac32e888902c6 0x225c166888d091e 0x89a0aac5fd18e2) (w 0x4cc2b0860707ea 0x19b444e889f0dfe 0x13a43ac874b097e 0x6ae2fe88a50d3e)) (q (w 0x226410881551145 0x17f44528c710356 0x22220aac2cd111a 0x16740b18b9d020e) (w 0x1af413585fd020f 0xe44161889102aa 0x6ae04388950732 0x4cc2e686e10021))) (q (q (w 0x19dc33c84ef113a 0x225c0fe84c7113e 0x55444682830356 0xe641c882c31122) (w 0x460438895059a 0x440d5c0251145 0x225c35e81068023 0x22643998a1f1146)) (q (w 0x224413581550022 0x17f416183990722 0x460798087112a 0x18a40d284670f05) (w 0x3092043c353133e 0x1012083c6a90ac2 0x28a417e415587ba 0x101a0e1c1eb06be)))) (q (q (q (w 0x1e2025c04b007e 0xf7c5a841e18aae 0x140429941e38bd2 0x155423041fb8aaa) (w 0x10dc32b422787b2 0x14445358d508463 0xb42c1428b82c6 0x10741ec81fa8727)) (q (w 0x31e44bb41fb8832 0x227418b813d052a 0x223c444889f112e 0x171c52c816d1146) (w 0x12d41f585190872 0xf1c312825d072a 0x1c040f08ba7083e 0xd942ab83bf092e))) (q (q (w 0xaec14581fb0726 0xb427286b103c6 0x97425a41e38906 0x225c015889883f7) (w 0x226400b82968057 0x14640f1802a852f 0xefc5e0841e83c7 0xaee016858306ca)) (q (w 0xaea1c9c5030af9 0xa5c45141e383c6 0xe5638388b8852f 0x120c61684310095) (w 0x139458e868701d2 0x2c2430d82bc8097 0xaf61ad803306c2 0x120c07482f90096))))) (q (q (q (q (w 0x106415e404b8832 0x2e6c5c38230857b 0x2a4415e8c2d14c2 0x38c24184a109ca) (w 0x169c025800d04fe 0x2a44094427f8582 0x12c4a3800d0942 0x12e272802d0bd2)) (q (w 0x7840168129128d 0x30b2094c04b03f6 0x2984343800d007e 0x4a41ef89911672) (w 0x120c02581fb0066 0x38c006403389ca 0xce13f803301d2 0xfe49680171245))) (q (q (w 0xaec01985190055 0x223a019c89503c6 0x94495404b9682 0x4a63ae865881c7) (w 0x2eaa0f1c385120d 0x224a13fc6d50a0a 0x198c17542bb8586 0x41408a42bd8986)) (q (w 0xbae38588a2820b 0x20bc3d382c7099d 0xc5c05e8293052a 0x2fe4108429382ea) (w 0x15d412642c78d16 0x18c433e86fb0dfa 0x179c35084bf1506 0xbe61c98d50849b)))) (q (q (q (w 0xb1c451824d0821 0x226c35089810576 0x286a126c8910bce 0x224a0e7c577039e) (w 0x224416182bb8e2e 0x6fc2fc435b849a 0x17640ba82bc837f 0x6fc12642bd8742)) (q (w 0x179c44882c31126 0x15da0dfc35b1146 0x1252126c63307ca 0x4c237435b8782) (w 0x456177811486c3 0x544045816f0f11 0x316c419882b0e6a 0x22e0ba85d904d6))) (q (q (w 0x2eb2177c68b13d1 0xb3415d4385861e 0xbec0128cb4879f 0x225c35983cf1146) (w 0xf64144889a87b3 0x222a1ecc8970d1e 0x85c29a855f074e 0xb2c44788930822)) (q (w 0xb3444c83d9037e 0x84445142179136 0x85e1ec84a7042e 0x129c10883cf1145) (w 0x131210bc21707b2 0x1c2c44d88a50d6e 0xf3e10b85ef0e2e 0x13d4177c4e705dd))))))) (q (q (q (q (q (q (w 0x17bc10b83cf1146 0x15840e7841e87b3 0x18c45a180dd0996 0x226c17d83d9114a) (w 0x17bc1e788a305de 0x6e43598993042e 0x85e19082f8839f 0xe84149828b1111)) (q (w 0xc744478895113a 0x223444d82c900f6 0x139c44d407b839e 0x18cc10b407b80f6) (w 0x144411983670ad2 0x58c2d083d71116 0x2fa444488a50cde 0x226414985e7097e))) (q (q (w 0xa7435086b31326 0x73c36c8381037e 0x3cc00883a10b12 0x4a210bc89b00f6) (w 0x14842bc841f0c66 0x1ca4045857f0a22 0x11d413780b7027a 0xb24447826b057a)) (q (w 0x223414e86a10bce 0x226424781bf039e 0x1ec359821712f6 0x15e4094408b9136) (w 0x16140df829d0d42 0xd6a094c31d0bc2 0x1c18f80cd022a 0x4a416e86350016)))) (q (q (q (w 0x58c1eb888b015a 0xa74247865d1112 0x1a340e784a70db2 0x229435085e10b0a) (w 0x223c13583f1056e 0x227444c82c9037e 0x1ec44d808b0022 0x226c4c0889680f7)) (q (w 0x1ee350807b0bce 0x1a2c2538c690421 0x228c44d808b8b46 0x1a3c144407b80f6) (w 0x16145418410815b 0x336451807b1126 0xa745f48691059d 0xc1c4454115837e))) (q (q (w 0x19f437d85350abe 0x22644528a830c62 0x454273897b0e16 0x73c0df86a10d66) (w 0x226c05688971126 0x33444e88a300f6 0xa9c13882aa80f7 0x226c045807a815b)) (q (w 0x22e31e8bbe80f7 0x9445182b70561 0x33603d84bd07e2 0x94451870900f5) (w 0x181c40a87ac822b 0x18c43298cc70afe 0x22945c184531506 0x1764449807b022a))))) (q (q (q (q (w 0x33444e888f02ea 0xb242f381cf111a 0x33c5eb40cd9126 0x286c2b0852c822b) (w 0x15b43188b831686 0x228c15885e7143e 0x224c066889900f6 0x99423b86588253)) (q (w 0x273405186331102 0xe8421a813d0fc6 0x22742ec8175057a 0x225c094868b023e) (w 0x179c164888f143e 0x1ec1f880cd1132 0x4444981cf111a 0x1c5c03d40cd9126))) (q (q (w 0x9fc20f411f819a 0x27dc0f582d104f2 0xc2c31f82cf0f8e 0x228c2c285e1025e) (w 0x73c0df829d113a 0x47c066838100f6 0x4a603d80cd0bf2 0x4be066871100f5)) (q (w 0x84406680dd0bf1 0x85e08f88a300f6 0x73c44685d906f1 0x225409488970742) (w 0x9e62b0841e8467 0x4bc45282d11686 0x228c108807b042e 0x9541a0412f823e)))) (q (q (q (w 0x220409789f70c6a 0x176411987e30146 0xe8403d81cf111a 0x223c44a8129112e) (w 0x4a608f88a30bce 0x93412a842d0915 0x18d411a86510ca6 0x17e2097c5e70ada)) (q (w 0x181c09789f70dae 0x844066888f0252 0xe5c08f88a300f6 0x6fc0668381053a) (w 0x32d417d407b839e 0x228c03d80250d66 0x3360fe807b823e 0x84208fc11f1145))) (q (q (w 0x33408f82fb09d2 0x98c0ca407b80f6 0x59c1bb800900c6 0x354c09680eb12e6) (w 0x2e9c1f08a910dfe 0x19c433685570452 0xf1400381c0819b 0x54c12b874f03ae)) (q (w 0xf4c264411f8906 0x1ec45f2872d0d7e 0x108405b80bf0f5a 0x107c06c887106de) (w 0x14d42af85531116 0x33444c811f091e 0x22745ac830f0b02 0x2d7c22888a30cda)))))) (q (q (q (q (q (w 0x22544c98897058e 0xb1444f889112f6 0x15b40dc807b0d66 0x1a7c165888f1302) (w 0x187438040cd8022 0x155c273869f0dfe 0x8a40d48214823f 0x332094c5570cda)) (q (w 0x146c45140cd8bfe 0x1a8c108412f8e16 0x4bc175868b0d72 0x180c27882cd1126) (w 0x33606688a5112a 0x38625080e109ad 0x11ec1d8846d0605 0x6a63518a5e832b))) (q (q (w 0x1ec27381290989 0x1acc09541298d3e 0x1a8c69586b88257 0x1a8c24c8598837f) (w 0x73e0bd8bd48383 0x32e423241d78752 0x24611d809083fb 0x85628780dd191d)) (q (w 0x85e31c8c0b0df9 0x1a12114c56705c5 0x223a119c41d0ac2 0x19b4552423584f6) (w 0x936194888e8477 0x223a13dc29b111d 0x31c44740c5818a 0x9fe14c888e818f)))) (q (q (q (w 0x223a144c691111d 0x1a74447428b8d2e 0xa6e34d888e8533 0x223a15bc2830675) (w 0x63444741898312 0xb1e14182d2831b 0x64a0c7c283031d 0x27dc44741938506)) (q (w 0xb2e3de888e8593 0x223a166c46b111d 0x2d2c44742cf876e 0xb761418c2885a7) (w 0x4f207bc0f7111d 0xee4447413d8506 0xa06141828085c7 0x1d0a177c71f111d))) (q (q (w 0x87c44742fb8506 0x6c60d8888e843f 0x32215ac2830569 0x9d444740c98506) (w 0xc1e141849e84eb 0x1b02185caf7111d 0x4c411b42838506 0xd341a887888263)) (q (w 0x14394875101be 0x196c215859e800b 0x2d1c12d40df8c26 0x1aa459042378342) (w 0x15341338728863b 0x12642708ab88643 0xcee54688fe8653 0x1654075855109b1))))) (q (q (q (q (w 0x160c450434189ca 0x536130814c869b 0x107c0e083290699 0x70628d85190a1a) (w 0xca6287851f1699 0x271c1528665156d 0x219442d87b3069b 0x25c4250843e86a3)) (q (w 0x6b21adc4e50dee 0xb6c25641ad8512 0xce467581330432 0xc2c490844b03d6) (w 0x248c45786250c72 0x14ac523861714fe 0x249c3658c670376 0x26bc16b41338842))) (q (q (w 0x107c38981328433 0x155c2b08565123e 0x24a43548763133a 0x1b442b086fa8267) (w 0x14fc62c430b8d52 0x8d41a040d981b2 0x22421a0c67b0d0e 0x228c44d8367805a)) (q (w 0xd2e1a583531126 0x1ba1a8c1a106a1 0xd444e3833d006e 0xcb4082403790b6) (w 0x262c29e410583ce 0x4744fe41e7936a 0x67c06a82a8823b 0x9ac08e82a881ab)))) (q (q (q (w 0x21d45bf84aa823b 0xaa63d387350ffe 0xec430985f30b35 0xc6c3dc8846865b) (w 0x8340c7431b8c1e 0xe0c39b8b750052 0x1b321a8c6770cf2 0xe8414943a98be6)) (q (w 0xec624e83c28527 0x7de52381f70ca5 0x896110822501b5 0x233a1dbc42d0a61) (w 0xee632386fb098e 0x74e1dc81d308c5 0x24e40088bdb03c5 0x1a641f881d3126e))) (q (q (w 0x2cac4a741d38906 0xe4389870d161a 0x19dc0e9889b076a 0x2f1c00f8065047e) (w 0x126c28185130a0e 0x120c2438471083e 0xed42058405085a 0x1a9c05c40398be6)) (q (w 0x141c5e380a703d2 0x7bc25285310936 0x12f4012873d07de 0x2e62b680390d32) (w 0x63a0e9cc1b0379 0xfac0fd802904c2 0x33520f1c5f30606 0x41c3b182810c2a))))))))) (q (q (q (q (q (q (q (q (w 0x253c0f185310a06 0x1c4c0e9870d161a 0x15b42f983b518ca 0x38a05cc0b91132) (w 0x1a9c49d40e38a36 0x2f1c053870703d2 0x1294298849b0a0e 0x24e439e83ef03de)) (q (w 0x2e407180390d32 0x74422b8658847f 0x84106818f083e 0x1a6433b83830b36) (w 0x143424185f3076a 0x1921dcc80f0a32 0xc1c0b28bc7003e 0xed422e80c10afa))) (q (q (w 0x30640784830be6 0x1c920b2c5850ed9 0xf1624181531aae 0x23e2be808f0cb1) (w 0x95c22e83c500ca 0x3041da85f30906 0x2e407183b902ca 0x8fc407850d0a32)) (q (w 0xc1c5e340e38072 0x5961da8061003e 0x17cc11f880f01c6 0x12644b5893081c7) (w 0x7440c7423f8382 0x14c418183eb040a 0x594140823f0a06 0x74c49c8c650be6)))) (q (q (q (w 0x81605c80e30382 0x8fe63280a5047d 0x167c323830b1261 0x140c11f800d0052) (w 0x24e4102840f076e 0x38c63281c103a6 0x2e62f983b50172 0x38e4a589b1126d)) (q (w 0x167c3238a1f0616 0x7c01483a9081e 0x70463285f3076a 0x1da44b580e2803f) (w 0x704632801f0502 0x78c58d401f8932 0x319438488a517b6 0x74c28185310d32))) (q (q (w 0x6540c740298382 0xc0c2f98bdb0a86 0x252c0148936832b 0xc0c2078021032a) (w 0x7c2818531076e 0x1a640e083df03a6 0x2e401c85f3076a 0x106425283ee803f)) (q (w 0x63c0e880f88043 0x59439e8457197a 0xed41ac83ef0802 0xa600f80390be6) (w 0x29c45286a703d1 0x126c2838bc70e12 0xf6c382841f126e 0xe4010894b0052))))) (q (q (q (q (w 0x9400f80b90d32 0x8600f80b9125e 0x19438581531299 0x115c060890d011e) (w 0x252c20081650e7a 0x36c41ac845d07de 0xed4010838303de 0x7c05c80390be6)) (q (w 0x3341a884c68043 0xa62f983b507e2 0x115c01489cb0e79 0x1ec1ac83ef0802) (w 0xed401c801f0042 0x203c298401f8be6 0xa0c341805d065a 0x32415a8bc705be))) (q (q (w 0xed434c801f000e 0x11c4224401f8be6 0x127420f82dd001a 0x552010c5f3076a) (w 0x32014c41f08e2 0xa40108bc70186 0x17cc00f85270a2a 0x5941d44021876a)) (q (w 0xed400f85150042 0xbbc006401f8be6 0x102010c3b5003e 0xb3a014c02908f6) (w 0x8201cc2e30d06 0x7c01c83b50052 0x9fc2cf40218be6 0xed400f85f3178e)))) (q (q (q (w 0x24e2014c0210936 0x1bec07188c31262 0x144c28680290c8e 0x3433b80410a0e) (w 0x140c17785f30072 0x1ae401083b5003e 0xa634c85f30cee 0x2f1c014827f09b5)) (q (w 0x17cc00f80210936 0x860128898803f 0x226c00f84e100da 0x164a014c01f09d6) (w 0x6242cf40398092 0xa44bc40418c2a 0x7e00f84a707e2 0x139c0d483e307d9))) (q (q (w 0x1c2c0e640298d46 0x1ec20e80288093 0x1762a284648053 0x1965a686370865) (w 0xb444888730549 0x1b62ed8266805b 0x23e2878097191d 0x29e45282150b85)) (q (w 0x53413081471861 0x139428781c10c02 0x134a05cc2030906 0x1bb433a867f0ae6) (w 0x2940c8827a8183 0x89c02180eb0012 0x107c1a0864512e2 0x30430c86171862)))))) (q (q (q (q (q (w 0xb84195828b0652 0x227408580b9111a 0x1ccc24182031142 0x70444b829d0b4e) (w 0xd540ae84e50a1e 0x15b4010808f0142 0x10c41fe40a7814e 0x29c44f835b083e)) (q (w 0x84287808f02ba 0x24227408f853a 0x1ab41f284dc814f 0xa7435981de8173) (w 0x30e6b18ba28183 0x32628d80dd0421 0x1d940be800108c9 0x1b9c18283130e4e))) (q (q (w 0x1cd4444813d08b2 0x1ad442e898b10ca 0x30c44e8327019b 0x1ecc21e826b010e) (w 0x271c42e898b10ca 0x3040dc886110b6 0x225c35a80c9114a 0x21e04788950a36)) (q (w 0x148c152834b0199 0x16142f285c1032e 0x9ac36c856d113a 0x1ad443287b3087a) (w 0x1ab41f280c30372 0x3244528087113e 0x1ad442e898b0182 0x84444b808f112a)))) (q (q (q (w 0x142444f40878a36 0x21c2ea85cf113a 0x146c04788950422 0x30659a85b2810f) (w 0x1d3444e83a10335 0x227c10d899313e2 0x225c450807b09ce 0x23c1c088950422)) (q (w 0x147c20f80870a36 0x4f444b40878a1e 0x32607d888c8187 0x147c2878555083d) (w 0x196453f8604819b 0x38e26b86f50cea 0x19d437285ab09a5 0x9ec07d839916f6))) (q (q (w 0x8d4250828b0656 0xcac1cc80e281f3 0x1bdc07c80a501f6 0x11cc04380f30942) (w 0x147c066841f14d6 0x2dea052c08f0a1e 0xf9c18a827b01f6 0x294065800d180a)) (q (w 0x129c043828b0656 0x33420f85230b46 0x1812052c50f0a3e 0x196432b861101f6) (w 0x135437a83e50732 0x11cc53580a5014e 0x23c14e80cd083e 0x147c287808701e6))))) (q (q (q (q (w 0x32e535841e814b 0x147c28780a502ba 0x3361d0889c814b 0x7aa071c08701f5) (w 0x7620c801d00fe 0x740c4802704e9 0x1bb433e86cf04a2 0x2282013c28b0656)) (q (w 0x227207cc08701e6 0x2e444f40fb945a 0xa9c15280cf0342 0x2e607d8667091a) (w 0x15c4446833d112a 0x262c43287b3014a 0x38c09d86b510ba 0x42e04785a301f2))) (q (q (w 0x1e22066c0cd0961 0x5c421a41478642 0xd4c1a78147113a 0x124c06688a51b12) (w 0x8f444a80fb0172 0x262c0858c5f0736 0x219442e87b30efe 0x21c195813b0d6a)) (q (w 0x3e4071888d011e 0x2942b8857b0b46 0xdfa066c2530173 0x184459e86570472) (w 0x33407dc39b06ba 0x2942bc857b053a 0x21c19580b90156 0x67c03640cd83da)))) (q (q (q (w 0x11940cf802c80db 0x21744c588650f66 0x22342ed85a30d6a 0x3ea016c0f901c6) (w 0x15e42bd829d047a 0xcac05c80ab014a 0x222207dc1ed010e 0xe0018465016a)) (q (w 0xb6c30f82510039 0x7144f8854d004e 0x1b438e401d8396 0x33400e817f0eca) (w 0x2942bc857b094e 0x21943bf80b90b12 0x1ad442e898b0006 0x10f4071888d0bb6))) (q (q (w 0x23c04380f90a46 0x26c4f8401d8b46 0x6340e38075009a 0x9a413d81b102da) (w 0x1faa013c28b054a 0xf94356879d0a76 0x9c444f82f50d8a 0x9c0d0819f0a9a)) (q (w 0x33c2c480b1114a 0xe6c19e802d015a 0x147c00e823d01f6 0x2942bc85710af6) (w 0x1ecc19580b90156 0x262c00188650efe 0x22342ed86b510ba 0x3e4291843d01c6))))))) (q (q (q (q (q (q (w 0xe2d1808f010e 0x423280bb1111 0x262c21e85230006 0x176c2d186b510ba) (w 0x225407c80e3111a 0x147c287841f011e 0x1ba000c5a30b6e 0x172c2d44003879a)) (q (w 0x9e39a8140803b 0xb60dc838107f1 0x2172036ca171119 0xcac588406f83ce) (w 0x98444640758516 0x23e5a28ab6810f 0xeaa04dc5ff1119 0x33c441580bf138e))) (q (q (w 0x266201dc4fd0076 0x185432b40a5855a 0x2b621686568157 0x1a9c58083df00ed) (w 0x2d612e821280ef 0x329a05cc35f0735 0x180444640bb92c2 0x10e0218130819b)) (q (w 0x442071c6a90465 0x1aa411440f98942 0x42e2e982d481f7 0xc6a05fc0bf03ad) (w 0xf34052411183fe 0x4c612c888c814b 0x223209dc1811119 0x17ac44641418bea)))) (q (q (q (w 0x536162888c828f 0x22320a9c2c11119 0x18c446415584c6 0x5960ec888c80c7) (w 0x22320b8c1d51119 0x184446417d8306 0x5fe0ed888c80c3 0x6d20c0c1b90365)) (q (w 0x6e40c941838372 0x19e0dc80668313 0xe5a0c6c1b903bd 0x5cc364418f8372) (w 0x4c40be817e8323 0x65614c827a8327 0x16ec2e28181028d 0x60654486310cfa))) (q (q (w 0x107a0cbc07b113d 0x8245358ba70052 0xeec2cf419b89ce 0x50432d419f8c26) (w 0x6a623f8613010e 0x67a0d8cbfb036d 0xdf406b419f8be2 0x35e1e685d30346)) (q (w 0x90c58b809f1a31 0x103c2658408813f 0x6ce06e81bc8347 0x280c0e3804f158d) (w 0xc1415f80b30a9a 0x5d466881510626 0x1cd4192877f05ae 0x1aa40dd404f84d6))))) (q (q (q (q (w 0x33ac06a80048167 0xb24216821682a3 0xa2c36586171622 0x107c31c830a836b) (w 0x1aa40da82c90373 0x1bc63641bb81ba 0x304c059889280df 0x74627c80e2838b)) (q (w 0x74e0ba85d70b1d 0x31b445481110431 0x60c4598da715be 0x70c63382db0152) (w 0x5d405a835f03d6 0x446458800d0312 0x2c940bc852f0f19 0x10d41bc89c70fce))) (q (q (w 0x217442d88631316 0x22b435a83a10b02 0x18c42e380cd1166 0x44404386570cb6) (w 0x108436587531162 0x10b44d280750a56 0x2e2088c6170872 0x59405a809502d2)) (q (w 0x596043865b02e2 0x5cc14281510691 0x21944d088f90f66 0x24f40378c6d0626) (w 0x44405e81d3118e 0x16fc5238625013a 0xd7c63381831b4e 0x62405a81c30152)))) (q (q (q (w 0x185c4d2843900ea 0x1be00686cb0ea6 0x369c037813311e9 0x70c63380a90306) (w 0x5940c480b506be 0x1d44d2842d0872 0x71429286170a56 0x1d4c04080b3001a)) (q (w 0x224c55986a90d96 0x1acc0c6406f81ba 0x41c1ff830080eb 0x4f44eb898e813b) (w 0x5b404e80cf112e 0x196c2438073016a 0x144c0e88075019a 0xb4c12e86190a2e))) (q (q (w 0x2a243b1814f067a 0x1bc20f8561155e 0x1b2c35988930166 0x18ac226406f81ba) (w 0x25944ae885b0d6a 0x33c0048aaf067a 0x1cc2b380ea80e7 0x9444c87190012)) (q (w 0x33403081a280e7 0x10b421c8164813b 0x2a630b80b30a56 0x20405483ab1139) (w 0x271c44f88930ea6 0x1ad4432885b0efe 0x71406e86a90d96 0x2cec1d9809c81d7)))))) (q (q (q (q (q (w 0x107c07585bf030e 0x71406e85610ace 0x4ec0bf400f801e 0x21c0308763013b) (w 0x171c2df8187089a 0x1d8c043809c81d7 0xb1c083c061019a 0x13e426a41118d66)) (q (w 0x36a099c3ed063a 0x3ac09981110646 0x3c557833d0132 0x3e0e280dd0d66) (w 0x1b2c3a980810151 0x3a040c0dd0d52 0x226403781c500e6 0x1c3438c8713004a))) (q (q (w 0x74c454400f9136 0x1494295808111ea 0x18ac18040739566 0x23d204cc56107da) (w 0x144c454810703a6 0x107c2b085170132 0x23e43a981b700e6 0x1aa4365800f11e2)) (q (w 0x1bc00481c501ba 0x1c6438980251132 0x224a007c89b0e1a 0x1ce3658561029e) (w 0x3b4268805f183d 0x6415c865b02d2 0x60c21684391612 0x20408089a5090a)))) (q (q (q (w 0x1d4c059806b06ca 0x185c29588931566 0x1acc0078073083e 0x71406e86a90d96) (w 0x9444c806f0012 0x226c38687190e26 0x2bc3b180f68013 0xb2c0da841f0ac2)) (q (w 0x161c00482cd0516 0x22640e280dd0d52 0x2644d8719004a 0x22ac0e981470665) (w 0x2424482852b0c2e 0x1aa40da85250c62 0x3c5c180ac801f 0x18c4185841f0c2e))) (q (q (w 0x71406e8009001f 0x226c38c80251132 0x3e06e800e8013 0x9740c481710cb5) (w 0x10b421c81c3016a 0x6d429589a50202 0x2acc0e2841b0c2e 0x2cc35486cb0ea6)) (q (w 0x245c0498ba28033 0xc041e389ad12ee 0x262c4e382a7019e 0x219442e885b0f66) (w 0xc6018826b0d6a 0x5ec570854101fd 0x26844c589c71036 0x1ad442e885b10c6))))) (q (q (q (q (w 0x22a402fc13f0b02 0x32dc47d836300fa 0xbc003800b0062 0x1894365814f001e) (w 0x2abc169833d0616 0x225c44e85610a2e 0x1c3400c841f0a26 0x24003800b01ba)) (q (w 0x1c640128899038a 0xbcc43340199136 0xc640578aaf00f2 0x185c37480fb083e) (w 0xc606e86a90c32 0x2b6c0d2821d0b5d 0x1c8c3c2899f044a 0x79c4e385dd060a))) (q (q (w 0x216c0bc87b31316 0x1b9c05f886510ba 0x2f42c0826b0d6a 0x1ac02f8ae480d7) (w 0xbc4e688ab017a 0x2424007890b089a 0xc202fc0dd038a 0xa2c0dd8997139a)) (q (w 0x640d9890500be 0x714004800f0b0e 0x1c34012889901ba 0x228c44d87130e32) (w 0x2262004c89b0e26 0xc2c20f400f8356 0x301c02788648033 0x2445240318bae)))) (q (q (q (w 0x27d2004c89b0e1a 0x271c43287b30342 0x854004404f90b6 0x2292012c0251132) (w 0x9644980250e1e 0x24012800106cd 0x1854098865a8003 0x5461040258282)) (q (w 0x42202fc6a90aae 0x1e7a035c8930002 0x9b412280f105da 0x213414a406f862e) (w 0x20fc41b87350fba 0x4451407382ea 0xdc067850a80fb 0xef411d40818692))) (q (q (w 0x17a049c6210316 0x137c280870108ae 0x261a04cc5570932 0x271c3f387610a5e) (w 0x216c4318be50f66 0x160405f886510ba 0x227413586b50742 0x2a644b889f1122)) (q (w 0x1b4420f84210352 0x155c35486ff0d76 0x2b60048bc100d6 0x2fe44c8017112d) (w 0x1d8a056c009015a 0x7940d4803f1052 0x2405681870b9e 0x72056c89500d6)))))))) (q (q (q (q (q (q (w 0x9432b889d0c0e 0x144420f84730c6e 0x1cd44ab85631112 0x224435a886510ba) (w 0x1f40438897113e 0x1ac056835f03ca 0xe8465840db8012 0x2a444e86b50db6)) (q (w 0x36c21081a9112e 0x2b41af81e500fa 0x2a644a800900d6 0x2f0437f86d1083d) (w 0x2a2056c6a90aae 0x19fc040407580ea 0x1c0431286a90dfe 0xcf4040c0090aae))) (q (q (w 0x1d4064806a8153 0x19640558c1e81b7 0xcda055c4730c6e 0x2ea03ac06b00ea) (w 0xaac1e38625019e 0x155c0d08037009e 0x227c01bc8650f66 0x1ad4040889e809f)) (q (w 0xcf4027408194fa 0x29f403a86b50102 0x2405f800901b6 0x2641c881f8809f) (w 0x155c35484df0a02 0x1d6027806b0012 0x14640048bc10e05 0x331a040c009009e)))) (q (q (q (w 0x226435a88650f66 0x1c0a03ac06b00ea 0x61c0d4802508e6 0x13c040835f00ea) (w 0x1ac064800900d6 0x227c0018894804b 0x97405587048007 0x24359808106be)) (q (w 0x96012804f00d6 0x2bc450d8473083d 0x18c40418147010e 0x17140238ca6809f) (w 0x18c44b086a70302 0x1d62ab8a890cfa 0x20623f861b0cad 0x11fc1184099883e))) (q (q (w 0x22c369841f1612 0x94318808305d2 0x1d2055c06b0012 0xe442be84f707ca) (w 0x2641b484730ab6 0x1acc055835f04ba 0x18c4004808300d6 0x22c17b4075804a)) (q (w 0x634027408b8106 0x1ac3598009004a 0xe4425b857c8133 0x2a241068681032a) (w 0x11cc2ad824d0cae 0x974040841f0132 0x18c403a808b06be 0x1ac00480250106))))) (q (q (q (q (w 0x1d60358153004b 0x340748039194d 0x186c32d8c1f0126 0x3e433f868103c2) (w 0x11fc355855714c6 0xefc1b28bc1083e 0x943598075017e 0x93a03ac00900d6)) (q (w 0x2a6403c895b138e 0x226401f8c0310b6 0x21c12e8a7d03c2 0x94355803300ea) (w 0x107c28c800900d6 0x941df83651782 0x290201fc00900d6 0x128c42d81af12b6))) (q (q (w 0x22645c180810d6a 0x155c33e867f0d02 0xba451f85db0a6a 0xfc318804f15fe) (w 0xd941df8bc1083e 0x1ac00480250066 0xfe27d807c804b 0x13e00082970011)) (q (w 0x1d60008a811251 0x23fc466835519d5 0x32a03ec94f128e 0x137c0ae81850a1a) (w 0x20e000833a8103 0x107a049c4df0e41 0xfa04cc50d0aba 0x300405f4025804a)))) (q (q (q (w 0x15f2055c009004a 0x1464241850d104e 0x2405580bb89d6 0x13ac5d240ab804a) (w 0xe4c21b841e817f 0x332206dc4e5012e 0x13ac28c80bf0726 0x19645ce80db009e)) (q (w 0x120c03580cd010e 0x2502074c0250012 0x3ae03e89470612 0xf244a1843b1291) (w 0x190c2f980eb0e0e 0x107c290843107fa 0xb6404b80db0726 0x120c027807509ca))) (q (q (w 0x2400080330106 0x3a4035802507e2 0xce44a0404f8156 0x1d645b807d128e) (w 0x1c1c1ca80311285 0x116c51185e900ea 0x7c1c98099083e 0x13ac28c80bf0a3a)) (q (w 0xcc04180e9009e 0x400480ab0906 0x941f8806b0702 0x7ec1c880ac8003) (w 0xac06685570ec6 0x240358001004a 0x95c1d787028003 0x3340438c170cb2)))))) (q (q (q (q (q (w 0x70427584830b22 0x9403580090002 0xfc4019818c8003 0x243598001004a) (w 0x1cbc44e400180d6 0xfa00fc889113e 0x603580c90002 0x2463680a9006d)) (q (w 0x1dc448889f0ba2 0xfc401984e50aae 0x1ac0008009004a 0xfc01280090056) (w 0xae31b87048003 0x2f04380855305ed 0x405d802b0722 0xfc004806b004a))) (q (q (w 0x30145b884d28003 0x1aa437f87010cfe 0x2f0422f841e8013 0xdac2b38008804b) (w 0xc60d283ac8057 0x2732019c6150235 0xfe451803781ba 0x14842888065083d)) (q (w 0x6d400c404f89ca 0x14e40fe401981ba 0x1ae19b88f080cb 0x2abc06e81b504f1) (w 0x1c405a40758d52 0x14407e40778c2a 0x1f6135816e80a3 0x304c00c86390591)))) (q (q (q (w 0x11c26e40838d52 0x29c17d40479a0e 0xfdc02883fa810f 0x25e0ba843480a3) (w 0x55a054c42f083d 0x1bfc2fd867f008e 0x1ec1b980e71796 0x12cc0df40478d46)) (q (w 0x17c45fa40ab8d46 0x11e2b38046816b 0x1ec042803b113d 0x186030809c8177) (w 0x23604681230add 0x261a04ec56517c1 0x198c3b085b10796 0x12c450483a3073e))) (q (q (w 0x1eb441b87a70ffe 0x2f413581e708b2 0x3c4018811c817f 0x43c25884290402) (w 0x1eb43ab87ff0226 0x158c0f387a70552 0xc618b813f017a 0x11a402b808d0715)) (q (w 0x1a4124408d848e 0x1d243c287990e46 0x3bc0d3838b03e6 0xc3408e834501e2) (w 0x192034c26b16d2 0x15bc1cf83d10796 0x1f9440d80a307f6 0x1eb43d787b11316))))) (q (q (q (w 0x50c23480570ba6 0x1f40b9800480cb 0x207c3bf8735038e 0x35409080d10ade) (w 0x50c0328ceb0d2a 0x6842e9805708d2 0x2fc444400584d6 0x1ec015406585fe)) (q (w 0x9e01388008057 0x73a051c0630495 0x45420f40bd874a 0x14a42898525003e) (w 0x1264351807b1146 0xac44c988a109c6 0x225a00fc8a10be2 0x65c44e88a50076))) (q (q (w 0x444c9801f0077 0x228200fc8a10be2 0x225a00fc01f010a 0xcc41a140bf8176) (w 0x227c008834300ca 0x684505889700f6 0x1ec44f88a50ba6 0x4401d8a1f0022)) (w 0x264c00f8085143e 0x1f9142 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121),(1,886434588742153200628593516585),(2,170158299238521645456887195934702111547409),(4,77077507502624395243356350),(7,1753212),(8,16711688264),(9,16979255381),(10,9408852906269715611783),(11,123703179010133),(12,9408979023553499947060),(13,3969848465594639959279380343780892915039281188),(14,13134568225872584286281),(15,628938527099344356156006465589),(16,2072790),(18,9408947486808954355871),(19,12581062299976060018717),(20,1121520016971981000),(21,77078208451877047679590559),(22,35737819324457),(24,2535556246331276132882273104289821),(25,574473397053927716613052989572),(26,255046176679795866753950859272),(27,140204712845469),(28,9076694405056833142919),(30,999917878961578119),(31,140202162233468),(32,1044961020786090036),(33,113262516691087),(34,126457260597391),(35,9408960992110009835679),(36,69824827531329),(37,1139548157161881652),(39,1148541614467653789),(40,54500457420635230259645813038768267282),(41,17047224417),(44,93393320049403090404974596),(45,123708884222109),(46,119998431765570922264043526),(47,631418941572179510276503748808),(48,70125113921494776686878760),(49,110510650499112),(51,900795251014271017),(52,3568541199015010604884862794736407910667214861),(53,100059853537332),(54,16710533160),(55,309521884346505321572083163165),(57,59654055753645870823421483567991398441),(58,1148557007630352436),(59,69218124462921820847448209),(60,140202632208556),(61,2040039),(62,11363757329598632009769),(64,1013428127954116767),(65,1148557008570081332),(66,16711688246),(67,332153477494243710764112806063856631865397),(68,140202632143007),(69,1148544913673724094),(70,479170747261568347817517873568408093843473),(71,93997819861729392307134505),(72,591788537418144567137638875270),(73,123709488275616),(75,126034354072502719557836841),(76,1013432526000717983),(77,16712015912),(78,140202162643134),(79,122112945055167462204842022),(80,106113677393950),(81,70125999545369695016329256),(82,314467903544975822718402609183),(83,100066162565253),(84,73753035317191155002253518),(85,631424987086793360403167109303),(86,1148541614467678398),(87,76473634987712128990503090),(89,1148557007630377149),(90,1139547610292093143),(92,9408708775685859410080),(93,616552474920843687776177528873),(94,257522057164194996925963075589),(95,616558219753574177380822851625),(96,7261652348774667575209982240800791),(97,116558701961237),(98,117107988783156),(99,117107988668468),(101,8302016736649750872224),(107,255045269985471699173832384519),(108,255046177048793809618980880415),(110,140204712845519),(111,1044961021390094500),(112,9076798002144061153427),(113,9408875425917187055816),(114,9408812373322373521543),(121,16711688244),(122,8458014895814649470761274418831366),(123,77078356052838589326934068),(125,140202162356383),(126,27203967239142594794635270),(129,215427259202840380428823994399),(130,477897147109524877472645136524),(133,124825391327875845084078121),(134,140201625485471),(143,77078208528443739909718206),(146,103669226418631032005124134),(147,139654621298785),(148,9408961001457536655560),(149,16711688232),(151,123709353353281),(152,11879686184),(154,257522661221262924919569956886),(155,954875284611965063),(158,85767611654165),(160,15638241320),(162,86867928686625),(164,108202661339699891323461673),(165,85768417058849),(166,16711606312),(170,11879456808),(172,89464347903048400192700433),(187,107598235323386772274356229),(190,125905692565544),(199,105565330513961),(200,7261360160767892008836136314413093),(201,8560320669634796781608),(203,2039910),(204,1148541614534811808),(205,1121520017173307552),(206,139102852391118),(207,1121522215592501412),(214,1121520016703430708),(216,609136020532996765651261833383),(218,1148557009710850100),(220,1148536116305559727),(222,16980287694),(230,8322211925),(243,1878047777884643348),(248,9408961001457536655543),(250,515042602433362833698198765704),(251,77078356160950272977076413),(264,16980295892),(266,140204712927447),(271,1044961022799355956),(273,2109625644049759195789689912344598),(277,12544240881519320178708),(278,140201625657503),(279,103064763508823717417771046),(283,33249260523579137388331049),(288,1062963875161702575),(301,13208364209366676987945),(303,13208945173718608044105),(311,26297162171439285639913479),(315,4612077878327770497053),(316,1148540514956067020),(323,1031444175731146949),(324,16712114228),(325,16980549684),(329,37782658488106155097006109),(332,16443416628),(333,16443547700),(335,9408965514402811355295),(336,1148557009912193183),(337,1022571721747150195295640870967),(343,16710631478),(344,17046675553),(347,7084401006900166230069),(349,12885925985),(350,3726625148993387438100),(356,139100905914420),(357,140204712501300),(358,1148557007630098484),(360,1148557009912176828),(370,1148557009912078527),(371,139103322095820),(373,16912474177),(376,1148541614467752086),(380,8302007725051845279901),(392,17047486529),(396,1008928926306238620),(399,106115557081245),(407,28412966809700322802835487),(410,139644487000129),(415,299612018352387029025778114582),(417,9335174023512558469308),(422,8377402720568368475406257415856166),(427,9003056068993060732965),(432,53332153114689),(438,140200551833772),(439,11437373174605322559519),(440,86867257516055),(442,1148557009241153740),(443,864796144030818462),(445,1144019871287656606),(450,11363757335096324431892),(451,255046176163273525740431646761),(452,3136315823437887479837),(455,9408965514402341593247),(467,28412966877254317213392927),(472,604183655912936424537983180932),(481,604183655912936430039030988932),(490,3800421137435417001991),(500,1121522216464916676),(505,1139547611432919241),(520,17046675521),(521,17047224445),(522,977349846669787201),(523,130879428305966674848686121),(529,12885942397),(530,11363649258601207734313),(531,9408974512256620175517),(544,15033409601),(545,31133049917338539434254358),(546,9408960997607634886813),(547,1787976884513071108),(559,1148553159608090783),(567,16912228417),(570,25692699261630871540932613),(572,2109551357672841624852033526038545),(574,12618144960200965808201),(580,343040685466027991641699281211697637982344),(584,15237402456538739040278),(604,16711606324),(608,30528587061577169355743252),(610,9408961008055076266199),(618,999917878962077846),(638,107598198429891477224464425),(639,1148540514352070815),(667,9408947485158948462749),(679,13208364209366677250121),(710,3800484190580992712745),(715,69825498636373),(719,1062977070777794724),(722,1139538262832316561),(730,1076488417469587590),(764,17046446145),(806,869299194304897169),(807,1022632168259496368033604354070),(816,1589817402068475933),(842,11437445226701668032534),(896,140203706269886),(898,15101239502),(916,222652312633348),(921,139104932782281),(922,3547445),(925,11363487112520941248532),(927,2475676756727030871907466699316289960468070408),(928,136904567349461),(931,140204444524760),(933,136905708314840),(934,136904567431383),(939,3514653),(940,1148554810553458889),(947,255046176052570540550318596104),(959,3547433),(964,222105241501740),(965,224854020571180),(985,3547447),(1006,126034354072493372836585513),(1008,15200585535083281694728),(1023,3514709),(1042,1071984270032773325),(1053,3481959),(1079,3416445),(1080,26296534923593984560586772),(1192,12618036868861838114889),(1195,3416421),(1198,3383607),(1200,140203706269907),(1204,186922815889428),(1212,119305065365576),(1213,119305065463880),(1215,1139547611433074904),(1218,2941271),(1221,3416405),(1225,8053588008),(1228,13208332683068834390054),(1242,3416373),(1243,2793781),(1246,1013431976446255264),(1251,3383655),(1254,16980230301),(1255,73752518749803148616515732),(1261,16710549556),(1272,109960826789897),(1276,1387141674270367780),(1287,12885942369),(1295,136904768676053),(1302,1531279404348096585),(1308,11437373174605322436639),(1332,1148555359033942175),(1333,1013428677844263072),(1337,9076870067985173766183),(1348,140204511650014),(1352,9408852906269715611798),(1355,10921224683490514436137),(1363,9408947485157673500831),(1372,9408812373322977894601),(1386,1148524020469325969),(1415,1148557009711014095),(1435,1585381974309847072),(1452,9408974512256620175567),(1454,1148555360443162783),(1455,1148554810553598168),(1457,7424248318089640411994315257593902),(1489,1531279404348022804),(1504,140202833731774),(1508,1148548761964232863),(1516,1121518367436087446),(1517,1148554810553467081),(1519,9408960992110882447510),(1532,1121530463204942039),(1536,1148541614467653792),(1557,1044961020786090148),(1601,1148555360644874430),(1608,16980385998),(1612,12618036865013211799574),(1625,129757941997617),(1626,119311306784854),(1632,1148557009912447198),(1641,11363734836890000859156),(1645,1783478785128718412),(1653,11437445230550093045801),(1720,93091014645392451370721300),(1745,9408695262138332397718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754677 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x58c2b9808717b1 0x138c24c80810126 0xee161889b0d1e 0xec45280bf1139) (w 0x227201dc0110be2 0x226c44b874d0176 0x7c01d8a1f114a 0x224c4c988a10022)) (q (w 0xee06e819c803f 0xf0c4e780a717bd 0x138c071868f0932 0x2f402c406580f6) (w 0x2244669858104d6 0x194058889f113a 0x1d2c01582c30b8e 0x1a8c03d84e3143e))) (q (q (w 0x2284008801f1326 0x1b44054865a8057 0xe3c12e86150cfa 0x1a342f880fb045a) (w 0x320c168827880b3 0x37436580b305ca 0xe7461580b880cb 0xa4425882ff02da)) (q (w 0x2064da898b03ce 0x18e432c8117166d 0xcf4090864d063e 0x1eb440c8ceb0d2a) (w 0x1dc05c408784ca 0x6e203bc15f04ca 0x1dc1c6831f013a 0x19a03bc26501be)))) (q (q (q (w 0x62c08284890016 0x27e417f80b900e2 0x204058807702da 0x9940af8087136a) (w 0xc400288891102 0x164448888b04d6 0x16243a385f10586 0x1ec44f8011097a)) (q (w 0x1644b80651146 0x20cc41b84170109 0x1444e84fd012e 0xac44f88970ba6) (w 0x4400f899300f6 0xe4400440059142 0x1ec27385570336 0x2284002889b0017))) (q (q (w 0xacc5ef4005803e 0x14449401f813a 0xae3a68310800b 0x226c273897f05d5) (w 0x1a8c04d88a50e22 0x1662fc80048063 0x229402c812f1135 0x35c44444059800a)) (q (w 0x58406540658186 0x139c01480650a42 0x56444087111136 0x13f4419877f0e6a) (w 0x174c0ba8059112e 0x227c44a88a5113a 0x228403d802b0062 0x17c220402b800a))))) (q (q (q (q (w 0x63c01d801f1146 0x138c50f80e30136 0x7e1c0807b0932 0x222c2cf817d01f5) (w 0x43c2588069073a 0x1e9c3ab87ff0226 0x79c14787c50f5a 0xbfc061814b1112)) (q (w 0x3741a18611139a 0x7c44b807b113e 0x534448826b0136 0x9c5d1403188de) (w 0x273444880c31112 0x11bc44b80dd029a 0x7c44a8031113a 0x8f454b859e804f))) (q (q (w 0x9f42d284311b46 0xdb415b84cd0632 0xc601b861100f2 0xf0400380230121) (w 0x82c10785a50b3e 0x2344408031040e 0x19843e287450eee 0x30c444816b03ce)) (q (w 0x184401b82ff03ee 0x15b444b86a30686 0x227c44a85d3003e 0x222c2f8874700f6) (w 0x9c0c78047028a 0x1092003c46f0702 0x1ffc01f8a2d061e 0x4f441988310e6a)))) (q (q (q (w 0x1c44e82bd09fa 0x225403d889f004e 0x2202003c01f112e 0xa4c23c888902c2) (w 0xcf409c8175061e 0x22742e3809b1146 0x4a410a811f0336 0x1c44d85570e9a)) (q (w 0xac44a801f112e 0x2292002c8a1000a 0x44399889305d6 0x1e450800507e2) (w 0x63c006813100c1 0x2d7405580e10362 0x1ec07d856701ca 0x17f41f880110d46))) (q (q (w 0x13a45ed86710cda 0x5540fa80a2803f 0x63c021837700c6 0x7c454886ff02ce) (w 0x13c24185571802 0x17f41f880110d46 0x2f6c3388ab90cda 0x224a00fc01f09d2)) (q (w 0x1c00f889b08de 0x141f887330022 0x148401240059142 0x4d2003c6ab06e6) (w 0x1f8200fc26b0342 0x15c1e685d30216 0x4dc2cf402588d2 0x64c0be8615036e)))))) (q (q (q (q (q (w 0x26dc11540278282 0xca015c1cd070a 0x11f407e403181be 0x123c11781250952) (w 0xdc42214033879a 0x14010403784d6 0x14941ba8cc08077 0x10e01d82ea807f)) (q (w 0x143404c89bd083d 0x63a023c4ed0a32 0xa1c1f4404f8022 0x120420f4057883e) (w 0x255c00d87dc80b3 0x2294384800e8037 0x534448400f800a 0x222c15084fe80bf))) (q (q (w 0x149401f8535065e 0x11bc45080051132 0x65c1e6899300be 0x1444c88a1001e) (w 0xd444e403f912e 0x111c33e805500ae 0x226429a8cdb053e 0x10840cb81a1000a)) (q (w 0x1a7c1b5845f083e 0x67a01ac22d1142 0xe1c4fc889d02da 0x22043cf8ad505fe) (w 0x107c01a80250216 0x110c116836b08be 0xf3434f826b006e 0x1444c88a1032e)))) (q (q (q (w 0x225c45082af1126 0x32007c03f001e 0xec23740258762 0x44449400f801e) (w 0x3c19a88a1006b 0x225a01fc0051132 0x26c01f8b5f0d1e 0xfe00789791142)) (q (w 0x228c1f986a5031d 0xfc4508011112a 0x225201fc2b1001e 0x1a3c01f805597b6) (w 0x225c00789791142 0x2d7c09788a4801f 0x1a3c04d812b1126 0xfe450889b09da))) (q (q (w 0x224a01dc03b1145 0x65c01b804702ba 0x15e45080051132 0xa7402b8381031d) (w 0x2284042841280af 0x226c01f803b00ae 0x15c44d403b801e 0x2c3c1734057807e)) (q (w 0x1cc12f40618a4a 0x29a41b9867f1792 0x2d7c2e380051132 0x18e45084ed0d1e) (w 0x2c431b89610975 0xa541ce87050ae6 0x2d7c2e389b50fba 0x1d1c44e81750d1e))))) (q (q (q (q (w 0x1e2a032c8a109da 0x1aec0f6884f00de 0x1bec03c862f067a 0x1c142b9843d1782) (w 0x189411081611112 0x5642a789991102 0x22640328777106e 0x171c34f86ef000a)) (q (w 0x222c0ba868f16be 0x13b43a3889d00c6 0xc3c450807b113e 0x18c0cc870480c7) (w 0x21444984ed1122 0x15c03088a31142 0x226c01f803b0d3e 0x229201dc8a1001e))) (q (q (w 0xfe00888930086 0x13c45040439142 0x15401d8042809f 0x3c44d84ed0d1e) (w 0x3e44b88a10076 0x22742c6812b0575 0x227c45284f30e8e 0xfc425388a100f6)) (q (w 0x22642cb81cd0ada 0x167a01dc00f000a 0x185401380310046 0x224553813102fa) (w 0x222c34f855f0a42 0xe2408188a51112 0x123c253829d0092 0xec44d809b07e2)))) (q (q (q (w 0x264c18788a100f6 0x1444c800f039a 0x4f2011c8a100be 0x12401588a5084e) (w 0x22744c9809b0026 0xec44d88990046 0x17c00788a1000a 0x261400140239142)) (q (w 0xfc42a4862712a2 0x1bc415140038ba6 0xd4c3c4807d0f3e 0x1ec0018033069e) (w 0x34c39481a1039a 0x65c2e983cd003e 0x9ac13784751142 0x1444c800f091e))) (q (q (w 0x157c29b40038046 0x222400188a50d3e 0x22840cb80371126 0x22640e6826b04ee) (w 0x1401d889b0046 0xe45082af001e 0x7e001802d0045 0x3c0e6870b0005)) (q (w 0x642013c0051132 0x1cd414782950e76 0x25a40f38801106e 0x3c0e68003061e) (w 0x174c0028899079a 0x8c450807b113e 0x20ec2bf8b628057 0x1834403859b03ba))))))) (q (q (q (q (q (q (w 0x151c37189510c0e 0x3f4422884b0d7e 0x734001830f00ba 0x1ec44f85d3079a) (w 0x227434685f10046 0x1c44580b71142 0x7c448802b027a 0xe74437803b1136)) (q (w 0x123c4c584a9073e 0x9c45280051132 0xd5c146402d801e 0x16a018c6650afe) (w 0x20ec2d68625104a 0x10f42a58951100e 0xe7401880d7005a 0x123c4da898b0952))) (q (q (w 0xf340e68003061e 0x1ec44f85d31132 0x227434685f10046 0x4f4003888b1142) (w 0x7c448800f0056 0xec44d8027114a 0x1854659402d800a 0x46403c80510716)) (q (w 0x14d42a585470242 0x1f8c40289511932 0x1c445802d0f8a 0x229401580b7027a) (w 0x123c44e85f1004e 0xc187803b1136 0x7c448800f039a 0x174c0028899079a)))) (q (q (q (w 0x8c450807b113e 0x228403d889f0b1a 0x8c0028899001e 0xc00884228007) (w 0x226400781cd1142 0x10545ed4007800a 0x3c0e68007114a 0x4444980051132)) (q (w 0x22743468003112a 0xc01f40079142 0xd84449401f9142 0x3c45080030022) (w 0x226c011c0051132 0x152c07a87ac804f 0xe9c1b788710a8e 0xf5444484451116))) (q (q (w 0x534448826b0712 0x227c247801f004e 0x224c187889500f6 0x73445080030022) (w 0x1c0028899001e 0x1ec002801a803f 0x17340ba88a10bfa 0x103401c83ee8037)) (q (w 0xe2c0e5833d009a 0x91c00d87c50eee 0xbe409c81611102 0x1ae4339841116b2) (w 0x25ec02784830d4a 0x130409e80231136 0x162400f81750b9a 0x224c2fe830f000e))))) (q (q (q (q (w 0x4c03d889f112a 0x1444c800f039a 0xe45080030022 0x1644580a1008d) (w 0xa003c36b1791 0x3e03680038002 0x4600087411295 0x24da009c083024d)) (q (w 0x4c008401b8a36 0x44000801b0006 0x4c27180b48027 0x445040118022) (w 0xc00880f30027 0x1c2c008c8a30042 0x124453982aa8037 0x864ae834c803f))) (q (q (w 0x2292011c4ed0881 0x88a013c0130e8e 0x68422186650cce 0x6c013402b879a) (w 0x6c01180108037 0x257432740118026 0x4c07988928037 0x4600880238006)) (q (w 0x225a013c0030971 0x3cc029402d8022 0x73444c88a30106 0xc60098003005a) (w 0xc400980f30575 0xc07940318006 0xde0e688988067 0x31a01cc0030189)))) (q (q (q (w 0xc144403b8006 0x10e001828a807f 0xa6a026c0030531 0xc4ed404f8006) (w 0x14e00182c880a3 0xb3202bc0030595 0xc025405b8006 0x17600180f68097)) (q (w 0x6b202fc003043d 0xc02040618006 0x18e00181b48083 0x62032c00300e9) (w 0xc03540198006 0x19e3a680128007 0xc4008889b0422 0x2fe400940119146))) (q (q (w 0x504018889b009e 0x5c00788a080d3 0xc444d80691132 0x6840104069805a) (w 0xc4033889a8043 0x1ae019841280cf 0x22842f8804f16be 0x8bc254404f802e)) (q (w 0xe7433e86ff067a 0x224553804100be 0x123c0d0869f0abe 0x1ac2e983cd0be2) (w 0x25ec2e9802b06e2 0x226400b88a1009e 0xc4034889b00ce 0x4a008c011005a)))))) (q (q (q (q (q (w 0x46008889f00f6 0x224200bc3c70041 0x30400d40118022 0x11dc02c401b938e) (w 0x9c0084021812a 0xec00640118026 0xcc507400d8072 0x23c155402b8026)) (q (w 0x135c26980cf078e 0xac44d402d8342 0xc6008889c8057 0x324437584730481) (w 0x5c230403980a6 0x12c00e807f1056 0x5e37682fd0c0e 0x7602982550071))) (q (q (w 0x743768645002d 0x19fc34384a10202 0x1554535802d02ce 0x1bbc1bd8c9108e6) (w 0x3c03080290d46 0x9c4488bf90b8e 0x1ec44f858109ce 0x148c01f851b112e)) (q (w 0x91c39f40178056 0x66c0ad888113e2 0x2fe42e380610ab2 0x1ec44f81a1007e) (w 0x139c00780271122 0x7400b82ea803b 0x9c44a8891068e 0x444c88a100c2)))) (q (q (q (w 0x8c018802b0702 0x3e0078012802f 0x225a00ec12f0055 0x7600e80170092) (w 0x224a01ac3f10069 0xd444a80a5000a 0xac00b80310ada 0x3c00981970342)) (q (w 0xd42c68894800b 0x65c0018005112e 0x4c00b8031003a 0x160098027001e) (w 0x1be420f805d015d 0x6403280dd00c6 0x6f200bc6a90086 0x5a00cc057021a))) (q (q (w 0x14452401780b6 0x1acc4bc8054803b 0x7444b804d0026 0x226400b846e8057) (w 0x161c44f81a101b2 0x224444588a100f6 0x3c1c0889d1136 0x110445140358022)) (q (w 0x401a80190073 0x228200cc01d0056 0x64013c001004e 0x29a00cc8970046) (w 0x3401280ad025a 0xbc404980150a32 0x444c8cb50932 0x1d9a006c011009a))))) (q (q (q (q (w 0x11c0ad888113e2 0x20fc3d98a391116 0x227c0d08149079a 0x227444888a100f6) (w 0x7444b800d0002 0x3c00c802b07e2 0x7a006c0270022 0x2a24380867d067a)) (q (w 0x228200ac6310d4e 0x7444c80010016 0x14d400a40019126 0x1c19e8371067e) (w 0x52444f86310116 0x219442d87b3138e 0x1e00785d90d6a 0x400380331141))) (q (q (w 0x22741f880031126 0x225c0138011003a 0x600c802b001a 0x1ec2c380170071) (w 0xe008801d0026 0x1c044b0833d0059 0xc4494007801e 0x27c4f881c88007)) (q (w 0xbc01e87290042 0x33c26a80450b6a 0x10e43d981770556 0x20fc3ba882b04e6) (w 0x96c00d8237083e 0x1c31286370c96 0xcf42e385810342 0x227c000800f0012)))) (q (q (w 0xc401486a300f6 0xfc26287590aae 0x74001805109ce 0xda001c8930026) (w 0x224c00080030882 0xe0018898800f 0xfc2788bdb1149 0x1600280070026)) (q (w 0x6007858d0001 0xc400080051129 0x4c03d889f0006 0x401980128003) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h44 h58 h59 h64 h76 h81 h92 h110 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2754677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1086 21),Z1851,(R u120 Z2692 120)⟩,⟨⟨(R Z352 u69 69),(R (R Z3895 u12 12) u76 76),(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1282 u81 81),(R u120 Z2053 120),(R u121 Z2941 121)⟩,⟨⟨(R Z666 u69 69),Z4064,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1501,(R Z2299 u46 46),(R Z3261 u128 128)⟩,⟨Z921,Z1606,(R u57 Z2490 57),Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),Z1905,Z2798⟩,⟨⟨(R u1 Z414 1),(R (R Z3937 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1355,(R u121 Z2106 121),(R u121 Z3027 121)⟩,⟨⟨Z743,Z4116,Z743,Z743⟩,Z1530,(R u110 Z2370 110),Z3319⟩,⟨Z945,Z1726,Z2591,Z3564⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1188,(R u37 Z1960 37),Z2851⟩,⟨⟨(R Z480 u12 12),Z3969,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u92 Z1425 92),(R (R Z2191 u44 44) u59 59),(R u57 Z3112 57)⟩,⟨⟨Z785,Z4146,Z785,Z785⟩,Z1556,Z2391,Z3384⟩,⟨Z1001,(R Z1760 u97 97),Z2644,Z3613⟩⟩,⟨⟨⟨Z183,Z3862,Z183,Z183⟩,(R u120 Z1226 120),Z2009,(R u57 Z2925 57)⟩,⟨⟨Z551,Z4035,Z551,Z551⟩,(R u21 Z1455 21),Z2251,(R u64 Z3173 64)⟩,⟨Z818,Z1584,Z2420,Z3470⟩,⟨(R u21 Z1050 21),Z1800,Z2675,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1106 85),Z1867,Z2770⟩,⟨⟨Z376,(R (R Z3918 u12 12) u76 76),Z376,Z376⟩,Z1296,(R u120 Z2057 120),(R u121 Z2945 121)⟩,⟨⟨Z677,Z4071,Z677,Z677⟩,Z1510,(R u110 (R u101 Z2311 101) 110),(R u64 Z3267 64)⟩,⟨Z927,(R u64 Z1626 64),Z2541,Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1154,(R u37 Z1912 37),Z2824⟩,⟨⟨(R u65 Z443 65),Z3945,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1365 u28 28) u59 59),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u121 Z3037 121)⟩,⟨⟨Z748,Z4123,Z748,Z748⟩,Z1537,(R u110 Z2374 110),Z3325⟩,⟨(R Z962 u17 17),Z1732,Z2607,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3820,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1205 u56 56),(R u37 Z1971 37),(R u120 Z2889 120)⟩,⟨⟨(R Z506 u76 76),Z3974,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u92 Z1433 92),(R Z2196 u59 59),(R Z3129 u53 53)⟩,⟨⟨Z792,Z4153,Z792,Z792⟩,Z1561,Z2399,Z3410⟩,⟨(R Z1014 u28 28),Z1770,Z2649,Z3619⟩⟩,⟨⟨⟨Z258,Z3868,Z258,Z258⟩,Z1235,Z2029,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z558,Z4043,Z558,Z558⟩,(R u21 Z1464 21),Z2257,(R u110 Z3201 110)⟩,⟨(R Z825 u76 76),Z1588,Z2428,Z3491⟩,⟨(R u85 Z1066 85),Z1811,(R u120 Z2679 120),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3752,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1111 85),(R u37 Z1873 37),(R u120 Z2790 120)⟩,⟨⟨Z400,(R (R Z3924 u12 12) u76 76),Z400,Z400⟩,(R (R Z1312 u28 28) u58 58),(R u57 Z2070 57),(R u121 Z2976 121)⟩,⟨⟨(R Z695 u46 46),Z4078,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1514,(R u110 Z2359 110),(R u64 Z3274 64)⟩,⟨(R Z932 u81 81),(R u92 Z1638 92),Z2560,Z3539⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3782,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1166 85),(R u110 (R u101 Z1936 101) 110),(R u120 Z2837 120)⟩,⟨⟨Z459,Z3953,Z459,Z459⟩,(R u92 Z1372 92),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u121 Z3041 121)⟩,⟨⟨Z767,Z4132,Z767,Z767⟩,Z1542,(R u110 Z2379 110),Z3335⟩,⟨Z982,Z1750,(R Z2618 u59 59),Z3578⟩⟩,⟨⟨⟨Z151,Z3830,Z151,Z151⟩,Z1216,(R u101 Z1986 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z524,Z4017,Z524,Z524⟩,(R u92 Z1442 92),Z2214,(R u121 Z3143 121)⟩,⟨(R Z802 u12 12),Z1570,Z2409,Z3427⟩,⟨Z1027,Z1775,Z2656,Z3639⟩⟩,⟨⟨⟨Z287,Z3875,Z287,Z287⟩,(R u57 Z1248 57),(R u120 Z2043 120),(R u121 Z2933 121)⟩,⟨⟨Z621,Z4050,Z621,Z621⟩,(R u85 Z1482 85),Z2266,(R u64 Z3220 64)⟩,⟨Z896,Z1597,(R u110 Z2462 110),Z3505⟩,⟨(R u21 Z1078 21),Z1818,(R u120 Z2684 120),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1131 21),(R u101 Z1889 101),(R u120 Z2794 120)⟩,⟨⟨Z404,(R (R Z3930 u12 12) u76 76),Z404,Z404⟩,(R u92 Z1328 92),(R u121 Z2093 121),(R u121 Z2980 121)⟩,⟨⟨Z731,Z4111,Z731,Z731⟩,Z1520,(R u110 Z2366 110),(R u64 Z3283 64)⟩,⟨Z941,(R u92 Z1649 92),(R Z2567 u58 58),Z3546⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3787,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),(R u110 (R u101 Z1940 101) 110),(R u120 Z2841 120)⟩,⟨⟨Z476,Z3960,Z476,Z476⟩,Z1393,(R u110 Z2161 110),(R Z3099 u128 128)⟩,⟨⟨Z777,Z4139,Z777,Z777⟩,Z1546,Z2386,Z3351⟩,⟨Z989,Z1754,Z2639,Z3604⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3854,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u120 Z1221 120),(R u101 Z1997 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z531,Z4027,Z531,Z531⟩,(R u92 (R Z1446 u76 76) 92),Z2220,Z3158⟩,⟨Z811,Z1577,Z2415,Z3458⟩,⟨(R u92 Z1035 92),Z1796,Z2663,Z3645⟩⟩,⟨⟨⟨Z317,Z3881,Z317,Z317⟩,(R u121 Z1268 121),Z2048,(R u121 Z2937 121)⟩,⟨⟨(R Z644 u5 5),Z4057,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1490 85),(R Z2275 u76 76),Z3257⟩,⟨Z901,Z1601,(R u110 Z2472 110),Z3510⟩,⟨(R u21 Z1082 21),(R Z1842 u44 44),Z2688,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1102,Z1855,Z2693⟩,⟨⟨Z370,Z3903,Z370,Z370⟩,Z1288,(R u120 Z2054 120),(R u121 Z2942 121)⟩,⟨⟨(R Z669 u69 69),Z4067,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1503,(R u110 (R u101 Z2304 101) 110),(R Z3262 u128 128)⟩,⟨Z922,(R u64 Z1615 64),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1143 21),(R u37 Z1906 37),(R Z2804 u117 117)⟩,⟨⟨Z429,(R (R Z3938 u12 12) u76 76),Z429,Z429⟩,Z1358,(R u121 Z2109 121),(R u121 Z3028 121)⟩,⟨⟨Z744,Z4117,Z744,Z744⟩,Z1532,(R u110 Z2371 110),Z3321⟩,⟨Z946,Z1727,Z2592,Z3566⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1193,(R u37 Z1961 37),(R Z2858 u117 117)⟩,⟨⟨Z492,Z3971,Z492,Z492⟩,(R u92 Z1427 92),(R (R Z2193 u44 44) u59 59),(R u57 Z3117 57)⟩,⟨⟨Z786,Z4147,Z786,Z786⟩,Z1558,Z2392,Z3385⟩,⟨(R Z1010 u28 28),(R Z1761 u97 97),Z2645,Z3614⟩⟩,⟨⟨⟨Z186,Z3863,Z186,Z186⟩,(R u120 Z1227 120),Z2011,(R u57 Z2926 57)⟩,⟨⟨Z554,Z4038,Z554,Z554⟩,(R u21 Z1456 21),Z2252,(R (R Z3183 u46 46) u58 58)⟩,⟨Z819,Z1585,Z2424,Z3471⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1801,Z2676,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1107 85),Z1868,Z2771⟩,⟨⟨Z377,(R (R Z3919 u12 12) u76 76),Z377,Z377⟩,Z1305,Z2059,(R u121 Z2973 121)⟩,⟨⟨Z683,Z4072,Z683,Z683⟩,Z1511,(R u101 Z2320 101),(R u64 Z3268 64)⟩,⟨Z928,(R Z1627 u28 28),Z2542,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),(R u101 Z1932 101),(R (R Z2827 u53 53) u56 56)⟩,⟨⟨(R u65 Z449 65),Z3946,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1366 u28 28) u59 59),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u121 Z3038 121)⟩,⟨⟨Z749,Z4124,Z749,Z749⟩,Z1539,(R u110 Z2375 110),Z3327⟩,⟨Z969,(R Z1734 u33 33),Z2610,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3821,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1206 u56 56),(R u37 Z1972 37),(R u120 Z2892 120)⟩,⟨⟨(R Z507 u76 76),Z3978,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u92 Z1435 92),Z2201,(R u121 Z3132 121)⟩,⟨⟨Z793,Z4165,Z793,Z793⟩,Z1562,Z2400,Z3412⟩,⟨(R Z1015 u28 28),Z1771,Z2650,Z3620⟩⟩,⟨⟨⟨Z261,Z3871,Z261,Z261⟩,(R u57 Z1239 57),(R Z2032 u56 56),(R u121 Z2930 121)⟩,⟨⟨(R Z559 u76 76),Z4047,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u21 Z1467 21),Z2260,(R u110 Z3204 110)⟩,⟨(R Z826 u76 76),Z1589,Z2430,Z3495⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z1813 u97 97),(R u120 Z2680 120),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3754,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1128,(R u37 Z1875 37),(R u120 Z2791 120)⟩,⟨⟨Z401,(R (R Z3925 u12 12) u76 76),Z401,Z401⟩,(R Z1313 u58 58),(R u57 Z2074 57),(R u121 Z2977 121)⟩,⟨⟨(R Z697 u46 46),Z4105,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1517,(R u110 Z2361 110),(R u64 Z3276 64)⟩,⟨(R Z933 u81 81),(R u92 Z1643 92),(R Z2562 u58 58),Z3540⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3783,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1167 85),(R u101 Z1937 101),(R u120 Z2838 120)⟩,⟨⟨Z465,Z3954,Z465,Z465⟩,(R u92 Z1373 92),(R u110 Z2144 110),Z3052⟩,⟨⟨Z772,Z4133,Z772,Z772⟩,Z1543,(R u110 Z2380 110),Z3337⟩,⟨(R Z983 u81 81),Z1751,(R Z2619 u59 59),Z3579⟩⟩,⟨⟨⟨Z153,Z3833,Z153,Z153⟩,(R u120 Z1217 120),(R u101 Z1987 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z528,Z4022,Z528,Z528⟩,(R u92 (R Z1443 u76 76) 92),Z2217,(R u121 Z3144 121)⟩,⟨(R Z803 u12 12),Z1571,Z2411,Z3445⟩,⟨(R u92 Z1029 92),Z1782,Z2657,Z3641⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3876,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 Z1251 57),(R u120 Z2045 120),(R u121 Z2934 121)⟩,⟨⟨Z622,Z4053,Z622,Z622⟩,(R u85 Z1484 85),(R Z2271 u76 76),Z3227⟩,⟨Z897,Z1598,(R u110 Z2465 110),Z3506⟩,⟨(R u21 Z1079 21),Z1819,(R u120 Z2685 120),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),(R u101 Z1891 101),(R u120 Z2795 120)⟩,⟨⟨Z405,(R (R Z3931 u12 12) u76 76),Z405,Z405⟩,Z1339,(R u121 Z2096 121),(R u121 Z2981 121)⟩,⟨⟨Z734,Z4112,Z734,Z734⟩,Z1524,(R u110 Z2367 110),(R u64 (R Z3288 u56 56) 64)⟩,⟨Z942,(R Z1656 u128 128),Z2588,Z3547⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3789,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1171 85),(R u101 Z1941 101),(R u120 Z2842 120)⟩,⟨⟨Z477,Z3964,Z477,Z477⟩,(R u92 Z1421 92),Z2167,Z3105⟩,⟨⟨Z779,Z4140,Z779,Z779⟩,Z1547,Z2387,Z3352⟩,⟨Z990,Z1755,Z2641,Z3609⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3858,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1222,(R u101 Z1998 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z532,Z4031,Z532,Z532⟩,Z1447,Z2221,(R u64 Z3160 64)⟩,⟨Z812,Z1580,Z2416,Z3465⟩,⟨Z1038,Z1797,Z2667,Z3647⟩⟩,⟨⟨⟨(R Z323 u5 5),Z3885,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u121 Z1271 121),(R u120 Z2049 120),(R u121 Z2938 121)⟩,⟨⟨Z645,Z4058,Z645,Z645⟩,(R u85 Z1493 85),Z2276,(R Z3258 u128 128)⟩,⟨Z903,Z1602,(R u110 Z2474 110),Z3512⟩,⟨(R u21 Z1083 21),(R Z1843 u44 44),Z2689,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3718,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1103 85),Z1865,Z2697⟩,⟨⟨Z372,Z3910,Z372,Z372⟩,Z1293,Z2055,(R u121 Z2943 121)⟩,⟨⟨(R Z670 u69 69),Z4068,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1506,(R u110 (R u101 Z2307 101) 110),Z3263⟩,⟨Z924,(R u64 Z1621 64),(R u121 Z2516 121),Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3769,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),(R u37 Z1908 37),Z2806⟩,⟨⟨(R u65 Z434 65),(R (R Z3939 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1363 u28 28) u59 59),(R Z2112 u97 97),(R u121 Z3029 121)⟩,⟨⟨Z745,Z4121,Z745,Z745⟩,Z1533,(R u110 Z2372 110),Z3322⟩,⟨Z954,Z1728,Z2593,Z3568⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1194,(R u37 Z1969 37),(R u120 Z2886 120)⟩,⟨⟨Z495,Z3972,Z495,Z495⟩,(R u92 Z1429 92),(R (R Z2194 u44 44) u59 59),(R u57 Z3118 57)⟩,⟨⟨Z787,Z4151,Z787,Z787⟩,Z1559,Z2394,Z3393⟩,⟨(R Z1011 u28 28),(R Z1763 u97 97),Z2646,Z3615⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3864,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u120 Z1228 120),Z2022,(R u57 Z2927 57)⟩,⟨⟨Z556,Z4041,Z556,Z556⟩,(R u21 Z1461 21),Z2254,(R u110 Z3192 110)⟩,⟨Z823,Z1586,Z2425,Z3488⟩,⟨(R u85 Z1060 85),Z1808,Z2677,Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3733,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1109 85),Z1869,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z378,(R (R Z3922 u12 12) u76 76),Z378,Z378⟩,(R (R Z1310 u28 28) u58 58),Z2064,(R u121 Z2974 121)⟩,⟨⟨Z688,Z4076,Z688,Z688⟩,Z1512,(R u110 Z2356 110),(R u64 Z3270 64)⟩,⟨Z929,(R u92 Z1633 92),Z2547,Z3528⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),(R u110 (R u101 Z1933 101) 110),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u65 Z450 65),Z3949,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1367 u59 59),(R (R Z2141 u44 44) u58 58),(R u121 Z3039 121)⟩,⟨⟨Z756,Z4126,Z756,Z756⟩,Z1540,(R u110 Z2376 110),Z3328⟩,⟨Z971,(R Z1735 u33 33),(R Z2615 u59 59),Z3574⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,Z1213,(R u37 Z1973 37),(R u120 Z2898 120)⟩,⟨⟨(R Z509 u76 76),Z3979,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u92 Z1438 92),Z2203,(R u121 Z3137 121)⟩,⟨⟨(R Z798 u12 12),Z4166,(R Z798 u12 12),(R Z798 u12 12)⟩,Z1565,Z2401,Z3415⟩,⟨Z1016,Z1773,Z2651,Z3632⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3872,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1242 57),(R Z2034 u56 56),(R u121 Z2931 121)⟩,⟨⟨(R Z560 u76 76),Z4048,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1470,Z2261,(R Z3206 u128 128)⟩,⟨Z883,Z1592,Z2435,Z3496⟩,⟨Z1076,(R Z1814 u97 97),Z2681,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1129,(R u37 Z1879 37),(R u120 Z2792 120)⟩,⟨⟨Z402,(R (R Z3928 u12 12) u76 76),Z402,Z402⟩,(R (R Z1314 u28 28) u58 58),(R u57 Z2076 57),(R u121 Z2978 121)⟩,⟨⟨Z718,Z4106,Z718,Z718⟩,Z1518,(R u110 Z2362 110),(R u64 Z3277 64)⟩,⟨(R Z934 u81 81),(R u92 Z1644 92),(R Z2563 u58 58),Z3543⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3784,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1168 85),(R u101 Z1938 101),(R u120 Z2839 120)⟩,⟨⟨Z466,Z3958,Z466,Z466⟩,(R u92 Z1375 92),(R u110 Z2154 110),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z773,Z4134,Z773,Z773⟩,Z1544,Z2382,Z3339⟩,⟨(R Z985 u81 81),Z1752,Z2626,Z3589⟩⟩,⟨⟨⟨Z157,Z3835,Z157,Z157⟩,(R u120 Z1218 120),(R u101 Z1995 101),(R u120 Z2908 120)⟩,⟨⟨Z529,Z4025,Z529,Z529⟩,(R u92 (R Z1444 u76 76) 92),Z2218,(R u121 Z3150 121)⟩,⟨Z806,Z1572,Z2413,Z3446⟩,⟨(R u92 Z1030 92),Z1785,Z2661,Z3642⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3879,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1256 u17 17),Z2046,(R u121 Z2935 121)⟩,⟨⟨(R Z640 u5 5),Z4054,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u85 Z1487 85),(R Z2272 u76 76),Z3231⟩,⟨Z898,Z1599,Z2466,Z3508⟩,⟨(R u21 Z1080 21),Z1822,(R u120 Z2686 120),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1140 21),(R u101 Z1895 101),Z2796⟩,⟨⟨Z406,(R (R Z3932 u12 12) u76 76),Z406,Z406⟩,Z1341,(R u121 Z2100 121),(R u121 Z2982 121)⟩,⟨⟨Z736,Z4113,Z736,Z736⟩,Z1527,(R u110 Z2368 110),Z3317⟩,⟨Z943,Z1712,Z2589,Z3560⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3791,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1182,Z1958,Z2849⟩,⟨⟨Z478,Z3965,Z478,Z478⟩,(R u92 Z1422 92),Z2170,(R u57 Z3106 57)⟩,⟨⟨Z780,Z4141,Z780,Z780⟩,Z1553,Z2388,Z3372⟩,⟨Z992,Z1757,Z2642,Z3610⟩⟩,⟨⟨⟨Z177,Z3859,Z177,Z177⟩,(R u120 Z1223 120),(R u101 Z1999 101),(R u57 Z2923 57)⟩,⟨⟨(R Z533 u12 12),Z4033,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u21 Z1449 21),Z2222,(R u64 Z3162 64)⟩,⟨Z813,Z1582,Z2417,Z3467⟩,⟨(R u21 Z1044 21),Z1798,(R Z2668 u56 56),Z3649⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3886,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u121 Z1274 121),Z2050,(R u121 Z2939 121)⟩,⟨⟨Z647,Z4062,Z647,Z647⟩,Z1496,(R u37 Z2290 37),(R Z3259 u128 128)⟩,⟨(R Z906 u17 17),Z1604,(R Z2486 u128 128),Z3514⟩,⟨(R u21 Z1084 21),(R Z1844 u44 44),(R u120 Z2690 120),Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1104 85),Z1866,Z2753⟩,⟨⟨Z375,Z3911,Z375,Z375⟩,Z1294,(R u120 Z2056 120),(R u121 Z2944 121)⟩,⟨⟨Z671,Z4070,Z671,Z671⟩,Z1507,(R u110 (R u101 Z2310 101) 110),(R u64 Z3265 64)⟩,⟨Z925,(R u64 Z1622 64),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1145 21),(R u37 Z1911 37),Z2823⟩,⟨⟨(R u65 Z440 65),Z3940,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1364 u28 28) u59 59),Z2117,(R u121 Z3036 121)⟩,⟨⟨Z747,Z4122,Z747,Z747⟩,Z1536,(R u110 Z2373 110),Z3323⟩,⟨Z956,Z1729,Z2594,Z3569⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1199,(R u37 Z1970 37),(R u120 Z2888 120)⟩,⟨⟨Z505,Z3973,Z505,Z505⟩,(R u92 Z1431 92),(R (R Z2195 u44 44) u59 59),(R u57 Z3124 57)⟩,⟨⟨Z791,Z4152,Z791,Z791⟩,Z1560,Z2395,Z3399⟩,⟨(R Z1013 u28 28),Z1765,Z2647,Z3616⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3866,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1229,Z2024,(R u57 Z2928 57)⟩,⟨⟨Z557,Z4042,Z557,Z557⟩,(R u21 Z1462 21),Z2255,(R u110 Z3194 110)⟩,⟨(R Z824 u76 76),Z1587,Z2427,Z3489⟩,⟨(R u85 Z1062 85),Z1809,(R u120 Z2678 120),Z3658⟩⟩⟩,⟨⟨⟨⟨Z35,Z3735,Z35,Z35⟩,(R u85 Z1110 85),Z1870,(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z396,(R (R Z3923 u12 12) u76 76),Z396,Z396⟩,(R (R Z1311 u28 28) u58 58),(R u57 Z2067 57),(R u121 Z2975 121)⟩,⟨⟨(R Z694 u46 46),Z4077,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1513,(R u110 Z2358 110),(R u64 Z3271 64)⟩,⟨(R Z930 u81 81),(R u92 Z1637 92),Z2551,Z3534⟩⟩,⟨⟨⟨Z88,Z3780,Z88,Z88⟩,(R u85 Z1159 85),(R u101 Z1934 101),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z455,Z3950,Z455,Z455⟩,(R u92 Z1368 92),(R (R Z2142 u46 46) u58 58),(R u121 Z3040 121)⟩,⟨⟨Z757,Z4130,Z757,Z757⟩,Z1541,(R u110 Z2377 110),Z3331⟩,⟨Z980,Z1749,(R Z2616 u59 59),Z3577⟩⟩,⟨⟨⟨Z147,Z3825,Z147,Z147⟩,(R u120 Z1215 120),(R u101 Z1985 101),(R u120 Z2901 120)⟩,⟨⟨Z512,Z3980,Z512,Z512⟩,(R u92 (R Z1441 u76 76) 92),Z2205,(R u121 Z3138 121)⟩,⟨⟨(R Z800 u12 12),Z4167,(R Z800 u12 12),(R Z800 u12 12)⟩,Z1566,Z2406,Z3424⟩,⟨(R u92 Z1020 92),Z1774,Z2655,Z3635⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3874,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u57 Z1245 57),Z2042,(R u121 Z2932 121)⟩,⟨⟨Z619,Z4049,Z619,Z619⟩,(R u85 Z1475 85),Z2263,Z3211⟩,⟨Z894,Z1595,(R (R Z2457 u44 44) u46 46),Z3500⟩,⟨(R u21 Z1077 21),(R Z1817 u97 97),Z2682,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3757,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2793 120)⟩,⟨⟨Z403,(R (R Z3929 u12 12) u76 76),Z403,Z403⟩,(R u92 Z1325 92),(R u57 Z2083 57),(R u121 Z2979 121)⟩,⟨⟨Z730,Z4107,Z730,Z730⟩,Z1519,(R u110 Z2365 110),(R u64 Z3280 64)⟩,⟨Z936,Z1646,(R Z2565 u58 58),Z3545⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3786,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1169 85),(R u110 (R u101 Z1939 101) 110),(R u120 Z2840 120)⟩,⟨⟨Z469,Z3959,Z469,Z469⟩,(R u92 Z1376 92),(R u110 Z2156 110),(R u92 Z3093 92)⟩,⟨⟨Z775,Z4138,Z775,Z775⟩,Z1545,Z2383,Z3341⟩,⟨(R Z988 u81 81),Z1753,Z2630,Z3598⟩⟩,⟨⟨⟨Z160,Z3841,Z160,Z160⟩,Z1219,(R u101 Z1996 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z530,Z4026,Z530,Z530⟩,(R u92 (R Z1445 u76 76) 92),Z2219,(R Z3155 u117 117)⟩,⟨Z807,Z1575,Z2414,Z3456⟩,⟨(R u92 Z1032 92),(R Z1788 u33 33),Z2662,Z3644⟩⟩,⟨⟨⟨Z308,Z3880,Z308,Z308⟩,(R u121 Z1265 121),(R u120 Z2047 120),(R u121 Z2936 121)⟩,⟨⟨(R Z643 u5 5),Z4056,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1488 85),(R Z2273 u76 76),(R Z3237 u59 59)⟩,⟨Z899,Z1600,Z2468,Z3509⟩,⟨(R u21 Z1081 21),(R Z1839 u44 44),Z2687,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1141 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2797⟩,⟨⟨(R u1 Z408 1),(R (R Z3933 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1353,(R u121 Z2102 121),(R u121 Z3026 121)⟩,⟨⟨Z741,Z4115,Z741,Z741⟩,Z1529,(R u110 Z2369 110),Z3318⟩,⟨Z944,Z1723,Z2590,Z3563⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3792,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1187,(R u37 Z1959 37),Z2850⟩,⟨⟨Z479,Z3966,Z479,Z479⟩,(R u92 Z1424 92),Z2188,(R u57 Z3111 57)⟩,⟨⟨Z781,Z4145,Z781,Z781⟩,Z1554,Z2389,Z3375⟩,⟨Z995,Z1758,Z2643,Z3612⟩⟩,⟨⟨⟨Z180,Z3861,Z180,Z180⟩,(R u120 Z1224 120),(R u101 Z2000 101),(R u57 Z2924 57)⟩,⟨⟨(R Z534 u12 12),Z4034,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u21 Z1452 21),Z2250,Z3167⟩,⟨Z817,Z1583,Z2418,Z3469⟩,⟨(R u21 Z1046 21),Z1799,(R u120 Z2674 120),Z3651⟩⟩,⟨⟨⟨Z336,Z3892,Z336,Z336⟩,(R u121 Z1277 121),(R u120 Z2051 120),(R u121 Z2940 121)⟩,⟨⟨Z648,Z4063,Z648,Z648⟩,Z1500,(R u37 Z2296 37),(R Z3260 u128 128)⟩,⟨(R Z908 u17 17),Z1605,Z2488,Z3515⟩,⟨(R u21 Z1085 21),Z1849,(R u120 Z2691 120),Z3713⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

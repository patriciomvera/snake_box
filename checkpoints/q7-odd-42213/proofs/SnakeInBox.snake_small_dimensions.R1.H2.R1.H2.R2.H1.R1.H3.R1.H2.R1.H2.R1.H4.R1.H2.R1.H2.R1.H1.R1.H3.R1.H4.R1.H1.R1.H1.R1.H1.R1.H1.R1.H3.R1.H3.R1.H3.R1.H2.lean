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
private def s2723172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (lf 7315234853) (lf 1925339) (lf 1076488969238724782)) (node (node (lf 783713206245908614) (lf 15435874339) (lf 783713206245908614) (lf 783713206245908614)) (lf 11363464594523139899412) (lf 1744981) (lf 2072701)) (node (node (lf 17044376608787) (lf 13423370312) (lf 17044376608787) (lf 17044376608787)) (lf 68723570745373) (lf 16980385949) (lf 3178789)) (node (node (lf 29140078370853) (lf 16643981419) (lf 29140078370853) (lf 29140078370853)) (lf 97926681079912863791333380) (lf 128108608413863) (lf 3162443))) (node (node (node (lf 4630683653) (lf 123154966773776) (lf 4630683653) (lf 4630683653)) (lf 3154436111) (lf 5436465223) (lf 679987)) (node (node (lf 29139004465171) (lf 11275165736) (lf 29139004465171) (lf 29139004465171)) (lf 9076653868811560468630) (lf 12617996332616565440534) (lf 8523849825)) (node (node (lf 10478020867438799962124) (lf 16912449603) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 35738356244535) (lf 69825364418639) (lf 3260715)) (node (lf 1368103) (lf 56630687899719) (lf 66527500738601) (lf 3359067))) (node (node (node (lf 10134560903) (lf 117658213859356) (lf 10134560903) (lf 10134560903)) (lf 35737416622097) (lf 16040714383) (lf 16980582645)) (node (node (lf 14295670933) (lf 15772057652) (lf 14295670933) (lf 14295670933)) (lf 16711688361) (lf 16711885015) (lf 3252619)) (node (node (lf 8191075032088930599054) (lf 125358553464916) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 860289795624386718) (lf 1585320401457250336) (lf 3359031)) (node (lf 1384489) (lf 8486430125394151096454) (lf 16712016041) (lf 3539301))) (node (node (node (lf 13490069641) (lf 123155906297886) (lf 13490069641) (lf 13490069641)) (lf 3557187603) (lf 15101206729) (lf 2039929)) (node (node (lf 14429642887) (lf 138550679928886) (lf 14429642887) (lf 14429642887)) (lf 12550824091) (lf 1827035) (lf 3408145)) (node (node (lf 10805829789) (lf 15033262176) (lf 10805829789) (lf 10805829789)) (lf 581699) (lf 13134568226422339960868) (lf 3547567)) (node (lf 483373) (lf 8560262142083443769480) (lf 15906676909) (lf 3359091)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408255) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 90673421238059478307602444) (lf 7315529805) (lf 15906709681)) (node (node (lf 82209907429028706310520840) (lf 1032227) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 9002857884217955877012) (lf 1531270608053633044) (lf 16980598973)) (node (node (lf 10404369013426501148690) (lf 14362894422) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139101174472891) (lf 1135030266031145164) (lf 3326245)) (node (node (lf 55528088969221) (lf 1032299) (lf 55528088969221) (lf 55528088969221)) (lf 125908377215173) (lf 8781695141208057757862) (lf 3342667))) (node (node (node (lf 10000343173) (lf 138548129792016) (lf 10000343173) (lf 10000343173)) (lf 7449468943) (lf 7449731143) (lf 2007267)) (node (node (lf 46731190509573) (lf 11275321384) (lf 46731190509573) (lf 46731190509573)) (lf 16711606453) (lf 9076770979996205891734) (lf 8523620417)) (node (node (lf 6936696433977169445004) (lf 116561655005256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823350956087) (lf 123710025195735) (lf 3522863)) (node (lf 56628540153895) (lf 56630687883271) (lf 136904835916005) (lf 3318163))) (node (node (node (lf 11208417415) (lf 10469859356) (lf 11208417415) (lf 11208417415)) (lf 35737416572945) (lf 53331750395977) (lf 16980549861)) (node (node (lf 47830836371475) (lf 105565330604086) (lf 47830836371475) (lf 47830836371475)) (lf 1531963) (lf 136903762026697) (lf 3350935)) (node (node (lf 8191210140077751713934) (lf 136353669906516) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4362592305) (lf 15101272273) (lf 3522871)) (node (lf 26940786663433) (lf 40136939708425) (lf 909419) (lf 3506535))) (node (node (node (lf 42333143965709) (lf 138549069316126) (lf 42333143965709) (lf 42333143965709)) (lf 12282405043) (lf 6107603027) (lf 2056315)) (node (node (lf 7896026205551422750854) (lf 109964048269376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35738222026805) (lf 14967070875) (lf 3211543)) (node (node (lf 123708011454623) (lf 15033417824) (lf 123708011454623) (lf 123708011454623)) (lf 1630403) (lf 9003056068993060733092) (lf 3293509)) (node (lf 10994736881380318609442) (lf 876621) (lf 139104127590573) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 3211649) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 14027432133) (lf 130857723101360)) (node (node (lf 7674638256168252833928) (lf 11274838056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638307581975) (lf 14295802005) (lf 8523833407)) (node (node (lf 102815008776339) (lf 15302418532) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472885) (lf 1826911) (lf 3408169)) (node (node (lf 88255274414894044026257412) (lf 16912466044) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 125907840311429) (lf 1908841) (lf 3473749))) (node (node (node (lf 13221666949) (lf 92369446043676) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 14027448519) (lf 2023651)) (node (node (lf 10182981046450943836164) (lf 13087703092) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1499305) (lf 119311441764553) (lf 8120967233)) (node (node (lf 17044242358287) (lf 126457259802696) (lf 17044242358287) (lf 17044242358287)) (lf 69823216705591) (lf 123710025097375) (lf 3277107)) (node (lf 88859811120685952352403462) (lf 127007486189767) (lf 15638257833) (lf 3514795))) (node (node (node (lf 22541129293831) (lf 10470015004) (lf 22541129293831) (lf 22541129293831)) (lf 11879686313) (lf 14027448521) (lf 16443547829)) (node (node (lf 47832447049751) (lf 116560447045686) (lf 47832447049751) (lf 47832447049751)) (lf 4228341787) (lf 15101272265) (lf 3522821)) (node (node (lf 53328528793629) (lf 125358687682646) (lf 53328528793629) (lf 53328528793629)) (lf 11806208975238779502624) (lf 106993846205060452603936802) (lf 3277117)) (node (lf 10920940892388331929608) (lf 12101532530700077006856) (lf 1958123) (lf 3309933))) (node (node (node (lf 1171471) (lf 12214255651) (lf 1171471) (lf 1171471)) (lf 837769598330101906) (lf 6107586579) (lf 8523833435)) (node (node (lf 1777815) (lf 125357211287616) (lf 1777815) (lf 1777815)) (lf 68723570860061) (lf 15101288605) (lf 3375389)) (node (node (lf 12953329809) (lf 136354743648356) (lf 12953329809) (lf 12953329809)) (lf 46734412161093) (lf 61029808365639) (lf 3227975)) (node (lf 1925295) (lf 12175328519692063703106) (lf 69826438291503) (lf 3506553)))) (node (node (node (node (lf 1409359877) (lf 98965710602256) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 15906480325) (lf 1007699)) (node (node (lf 12013756563) (lf 117659019165736) (lf 12013756563) (lf 12013756563)) (lf 1396149973036613654) (lf 1540282755446358086) (lf 69827243532351)) (node (node (lf 33537051025429) (lf 1597547) (lf 33537051025429) (lf 33537051025429)) (lf 139100905971885) (lf 53332690001951) (lf 3522857)) (node (lf 125906229436549) (lf 8412670172895966150788) (lf 66527500755017) (lf 3408215))) (node (node (node (lf 4764852231) (lf 10469531676) (lf 4764852231) (lf 4764852231)) (lf 16040452239) (lf 16040714439) (lf 2056403)) (node (node (lf 12147990677) (lf 123157382692916) (lf 12147990677) (lf 12147990677)) (lf 16711688373) (lf 136904298930391) (lf 3162371)) (node (node (lf 86441664369572614550798350) (lf 138551887888456) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 96114251527134608856825886) (lf 1008928926708908190) (lf 3424565)) (node (lf 127005875298439) (lf 127008023109831) (lf 15638241481) (lf 3375461))) (node (node (node (lf 40134926016521) (lf 105563719991326) (lf 40134926016521) (lf 40134926016521)) (lf 7084346957107568115856) (lf 123709085556937) (lf 16712130743)) (node (node (lf 10671546515) (lf 126456051843126) (lf 10671546515) (lf 10671546515)) (lf 94905178124558541550665754) (lf 1794139) (lf 3178765)) (node (node (lf 53328528777233) (lf 138552827412566) (lf 53328528777233) (lf 53328528777233)) (lf 12953559201) (lf 59930162274341) (lf 3408193)) (node (lf 128104984289447) (lf 8560262142083443769540) (lf 68726792429645) (lf 3285391))) (node (node (node (lf 96217938927759) (lf 14227767331) (lf 96217938927759) (lf 96217938927759)) (lf 33538661720085) (lf 14698602707) (lf 16980599003)) (node (node (lf 1777825) (lf 136352327729216) (lf 1777825) (lf 1777825)) (lf 35738221912093) (lf 16980386005) (lf 3522847)) (node (node (lf 319523) (lf 15772467302) (lf 319523) (lf 319523)) (lf 55530236715013) (lf 13208364209916567371814) (lf 3375433)) (node (lf 4094042157) (lf 1695939) (lf 16040911055) (lf 3309947))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (lf 4094009357) (lf 1053962173398220994) (lf 16040960209)) (node (node (lf 26940249612297) (lf 1925155) (lf 26940249612297) (lf 26940249612297)) (lf 1387141674136010772) (lf 186922681647172) (lf 8389615677)) (node (node (lf 32437673631771) (lf 14227767363) (lf 32437673631771) (lf 32437673631771)) (lf 95509714830349899919622172) (lf 16980287693) (lf 3195173)) (node (node (lf 55528357437477) (lf 16644923512) (lf 55528357437477) (lf 55528357437477)) (lf 117111747322053) (lf 131407143297191) (lf 3195211))) (node (node (node (lf 4630814725) (lf 126453501706256) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 6376005711) (lf 1666398938913718322)) (node (node (lf 46731190509587) (lf 15771959336) (lf 46731190509587) (lf 46731190509587)) (lf 12953510069) (lf 9076798002144061571270) (lf 8523849793)) (node (node (lf 10478020865789331144716) (lf 16913031292) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 35738356244511) (lf 52232641437727) (lf 3309867)) (node (lf 30239724216359) (lf 47833655336967) (lf 57731139051561) (lf 3391835))) (node (node (node (lf 11208302727) (lf 123155772080156) (lf 11208302727) (lf 11208302727)) (lf 35737416605737) (lf 8781650092566125265038) (lf 16712114405)) (node (node (lf 7822230220957683957892) (lf 136351522422836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 2040001) (lf 123709622493385) (lf 3260675)) (node (node (lf 8191210140627843104918) (lf 126458065109076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1581121) (lf 15101321433) (lf 3408183)) (node (lf 26940786663461) (lf 8486466157489704943750) (lf 15638012073) (lf 3359079))) (node (node (node (lf 13490266249) (lf 125354929586206) (lf 13490266249) (lf 13490266249)) (lf 3959873587) (lf 15101206673) (lf 25233924200)) (node (node (lf 14429905047) (lf 12214845494) (lf 14429905047) (lf 14429905047)) (lf 16845856923) (lf 1794259) (lf 3522833)) (node (node (lf 10805829777) (lf 15772418144) (lf 10805829777) (lf 10805829777)) (lf 680003) (lf 9003074085041039229124) (lf 3178821)) (node (lf 385059) (lf 8560262142083443753096) (lf 16980484301) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 7315497029) (lf 130857723298000)) (node (node (lf 82209907429036952849072140) (lf 98967321215016) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1499191) (lf 186922681532436) (lf 16980549869)) (node (node (lf 87421711769747) (lf 15033172035) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021045) (lf 1008926177527169180) (lf 3211559)) (node (node (lf 55528894341157) (lf 1925246) (lf 55528894341157) (lf 55528894341157)) (lf 117111478853765) (lf 9076843046387410583718) (lf 3342673))) (node (node (node (lf 11074084997) (lf 9664708624) (lf 11074084997) (lf 11074084997)) (lf 91277957943850287122137102) (lf 5302181903) (lf 2007251)) (node (node (lf 46732801187861) (lf 100067638165556) (lf 46732801187861) (lf 46732801187861)) (lf 12953510057) (lf 9076798002144061472918) (lf 8389599329)) (node (node (lf 1302559) (lf 117661166649416) (lf 1302559) (lf 1302559)) (lf 35738356146207) (lf 123710025195679) (lf 3178801)) (node (lf 56627600613383) (lf 98531217785703672605851654) (lf 128108608659657) (lf 3342687))) (node (node (node (lf 13355901063) (lf 15771861020) (lf 13355901063) (lf 13355901063)) (lf 11215908654132681342992) (lf 53331750363153) (lf 16980549845)) (node (node (lf 47832446984211) (lf 12214362166) (lf 47832446984211) (lf 47832446984211)) (lf 4228358203) (lf 14564368585) (lf 3416479)) (node (node (lf 1318945) (lf 138552693194836) (lf 1318945) (lf 1318945)) (lf 4362575921) (lf 1013431976446263456) (lf 3359035)) (node (lf 26940786647049) (lf 12101532530700077023300) (lf 876643) (lf 3539303))) (node (node (node (lf 9887797121270329483268) (lf 10604232734) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550840499) (lf 5704933395) (lf 8523849851)) (node (node (lf 1237141) (lf 116561118134336) (lf 1237141) (lf 1237141)) (lf 35738222026781) (lf 14698569883) (lf 3277079)) (node (node (lf 12953329821) (lf 126459138850916) (lf 12953329821) (lf 12953329821)) (lf 1728707) (lf 9003074083391570215076) (lf 3342661)) (node (lf 1433773) (lf 745551) (lf 9298226494919463764140) (lf 3408249)))) (node (node (node (node (lf 1597575) (lf 3342721) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 1712333) (lf 130857454665904)) (node (node (lf 1543675923) (lf 13087604776) (lf 1543675923) (lf 1543675923)) (lf 1396149973036711974) (lf 9002984002601856041108) (lf 8523735135)) (node (node (lf 120409073901723) (lf 15435874371) (lf 120409073901723) (lf 120409073901723)) (lf 106115557073053) (lf 53332690034775) (lf 3424553)) (node (lf 125906229469349) (lf 125908377182341) (lf 66527500755045) (lf 3490133))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (lf 11745419407) (lf 14966989007) (lf 2023635)) (node (node (lf 12147925139) (lf 109963242962996) (lf 12147925139) (lf 12147925139)) (lf 2039991) (lf 136903762043093) (lf 1729451534465302624)) (node (node (lf 34636696870935) (lf 13422649416) (lf 34636696870935) (lf 34636696870935)) (lf 34638307647519) (lf 122610245099679) (lf 3309875)) (node (lf 127004935774343) (lf 127008023060679) (lf 136904835915977) (lf 3195235))) (node (node (node (lf 40134925950983) (lf 10603487262) (lf 40134925950983) (lf 40134925950983)) (lf 12953460909) (lf 15101206735) (lf 16443416757)) (node (node (lf 47832446984199) (lf 117659958689846) (lf 47832446984199) (lf 47832446984199)) (lf 8254906427) (lf 16711950553) (lf 3547567)) (node (node (lf 35736342749201) (lf 126458199326806) (lf 35736342749201) (lf 35736342749201)) (lf 12953575613) (lf 15504023779) (lf 3326271)) (node (lf 10920940892388331913224) (lf 114912455614661) (lf 1925347) (lf 3342701))) (node (node (node (lf 17043571204103) (lf 12885426211) (lf 17043571204103) (lf 17043571204103)) (lf 1482805) (lf 14430150867) (lf 8523833403)) (node (node (lf 1319061) (lf 126456722931776) (lf 1319061) (lf 1319061)) (lf 35738221977645) (lf 16980336853) (lf 3490077)) (node (node (lf 15100813457) (lf 138553766936676) (lf 15100813457) (lf 15100813457)) (lf 55530505183301) (lf 56631493189671) (lf 3260743)) (node (lf 1925307) (lf 1695949) (lf 13503584176538450182222) (lf 3539321)))) (node (node (node (node (lf 4630585349) (lf 100065222246416) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 1941709) (lf 1007667)) (node (node (lf 14161240211) (lf 123156577386536) (lf 14161240211) (lf 14161240211)) (lf 11437260579116744491030) (lf 1540282755446358038) (lf 69826438225983)) (node (node (lf 33537319477269) (lf 1925315) (lf 33537319477269) (lf 33537319477269)) (lf 139100905906333) (lf 69825498701855) (lf 3162411)) (node (lf 810742502202318980) (lf 1630279) (lf 66527500754985) (lf 3473751))) (node (node (node (lf 2617434119) (lf 13087506460) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 13893165199) (lf 1859795)) (node (node (lf 14295474325) (lf 125356405981236) (lf 14295474325) (lf 14295474325)) (lf 1482921) (lf 15101272279) (lf 3187075)) (node (node (lf 86441664369572614550765582) (lf 13422805064) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691405471) (lf 1004422578034032798) (lf 3473717)) (node (lf 819750800968704134) (lf 118211393151111) (lf 15638241449) (lf 3391845))) (node (node (node (lf 9740205138888510980100) (lf 10603749406) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1466419) (lf 14027432137) (lf 16577781975)) (node (node (lf 14429642899) (lf 12214689846) (lf 14429642899) (lf 14429642899)) (lf 16845873339) (lf 8255168603) (lf 3244301)) (node (node (lf 10625612834976808796176) (lf 14362329174) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 869299194305052832) (lf 13134568226422340206660) (lf 3440961)) (node (lf 8560081976655523119240) (lf 7969930299079227113608) (lf 13429788191944845393964) (lf 3309935))) (node (node (node (lf 113810124972175) (lf 14362001443) (lf 113810124972175) (lf 113810124972175)) (lf 1387141674136125476) (lf 14430134419) (lf 16980598971)) (node (node (lf 1777801) (lf 138551351017536) (lf 1777801) (lf 1777801)) (lf 33538661785629) (lf 15101239453) (lf 3178785)) (node (node (lf 417827) (lf 136354877866086) (lf 417827) (lf 417827)) (lf 55531042086981) (lf 13208337187768711561254) (lf 3408201)) (node (lf 7315267629) (lf 1794255) (lf 16040911023) (lf 3342715))))) (node (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (lf 7315365933) (lf 1679437) (lf 16040960177)) (node (node (lf 82208726765350394861289480) (lf 16643981347) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12685058213) (lf 186922681647124) (lf 8389500989)) (node (node (lf 50029859676187) (lf 14228676692) (lf 50029859676187) (lf 50029859676187)) (lf 106115557187765) (lf 16980287645) (lf 3227941)) (node (node (lf 29139809902597) (lf 16912449643) (lf 29139809902597) (lf 29139809902597)) (lf 125907840344261) (lf 9076870068535266394310) (lf 3244363))) (node (node (node (lf 78582687194285503361908741) (lf 15771762704) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4228243471) (lf 7449747535) (lf 2023669)) (node (node (lf 46732801122323) (lf 136350717116456) (lf 46732801122323) (lf 46732801122323)) (lf 12282405033) (lf 8191327264458147414166) (lf 8523817057)) (node (node (lf 10478020867438799912972) (lf 1032259) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 35738356211759) (lf 69825364418591) (lf 3391789)) (node (lf 56628003282983) (lf 56629748359175) (lf 66527500509225) (lf 3211615))) (node (node (node (lf 13355786375) (lf 125354795368476) (lf 13355786375) (lf 13355786375)) (lf 26941055115281) (lf 1712209) (lf 16712114389)) (node (node (lf 1237015) (lf 138550545711156) (lf 1237015) (lf 1237015)) (lf 2039977) (lf 136904298930389) (lf 3293443)) (node (node (lf 8191210140627843104910) (lf 14227955796) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738356260913) (lf 15101321425) (lf 3473719)) (node (lf 22542605918217) (lf 1646665) (lf 9150634525732254580904) (lf 3408231))) (node (node (node (lf 7379454313395251101828) (lf 126454441230366) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3691405331) (lf 1728595) (lf 16712114409)) (node (node (lf 118209782145171) (lf 12885450816) (lf 118209782145171) (lf 118209782145171)) (lf 9224227824150620029082) (lf 1794203) (lf 3178773)) (node (node (lf 12953329823) (lf 136354475212896) (lf 12953329823) (lf 12953329823)) (lf 811075) (lf 9003074085041039229092) (lf 3227973)) (node (lf 483375) (lf 647245) (lf 16980484269) (lf 3539315)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 5167947789) (lf 130857723297968)) (node (node (lf 7674638256168252850316) (lf 100066832859176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34638307680279) (lf 119311307415701) (lf 16980484285)) (node (node (lf 102815008792731) (lf 15033983072) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021021) (lf 1135030266031079580) (lf 3326247)) (node (node (lf 55528894275589) (lf 138555109113976) (lf 55528894275589) (lf 55528894275589)) (lf 125907571875973) (lf 9076870068535266164902) (lf 3375445))) (node (node (node (lf 13221568645) (lf 86871887822876) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 7449862223) (lf 2007219)) (node (node (lf 46732801122309) (lf 105565196386356) (lf 46732801122309) (lf 46732801122309)) (lf 1581239) (lf 9076798001593970114710) (lf 8389599297)) (node (node (lf 18144022454295) (lf 123158724870216) (lf 18144022454295) (lf 18144022454295)) (lf 69823350956063) (lf 123710025162959) (lf 3211569)) (node (lf 56628540203047) (lf 98531217821735768159698950) (lf 16712016103) (lf 3440993))) (node (node (node (lf 13356032135) (lf 136349911810076) (lf 13356032135) (lf 13356032135)) (lf 11879702697) (lf 12396644407632502292552) (lf 16980549813)) (node (node (lf 30238650327047) (lf 13087719478) (lf 30238650327047) (lf 30238650327047)) (lf 4094124083) (lf 16711885013) (lf 3482023)) (node (node (lf 18144022470673) (lf 14228111444) (lf 18144022470673) (lf 18144022470673)) (lf 4362575905) (lf 1859683) (lf 3178813)) (node (lf 10920940892388331929636) (lf 12101532526851584983048) (lf 1007723) (lf 3178861))) (node (node (node (lf 9887797121271134789636) (lf 11274616867) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12148170899) (lf 6107619411) (lf 8389615707)) (node (node (lf 1319063) (lf 117660629778496) (lf 1319063) (lf 1319063)) (lf 33539064504349) (lf 15101288661) (lf 3244315)) (node (node (lf 15100813469) (lf 15301697636) (lf 15100813469) (lf 15100813469)) (lf 1859779) (lf 9003074085041038983332) (lf 3162439)) (node (lf 1925293) (lf 876623) (lf 1957999) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 9663963152) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 15906513101) (lf 129757943038128)) (node (node (lf 3422724115) (lf 109962437656616) (lf 3422724115) (lf 3422724115)) (lf 1396149973036711958) (lf 1761367) (lf 8523735103)) (node (node (lf 981886983818403986) (lf 15436636262) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472877) (lf 53332690001999) (lf 3457321)) (node (lf 125905424130181) (lf 7822338331541218279556) (lf 57731273498697) (lf 3539285))) (node (node (node (lf 1543577607) (lf 100066027552796) (lf 1543577607) (lf 1543577607)) (lf 16040452263) (lf 16040730831) (lf 2023603)) (node (node (lf 14295408787) (lf 116560312827956) (lf 14295408787) (lf 14295408787)) (lf 12953493673) (lf 14564384981) (lf 1729451534465105984)) (node (node (lf 34636696838159) (lf 15772221512) (lf 34636696838159) (lf 34636696838159)) (lf 69823216672815) (lf 122609976598687) (lf 3375413)) (node (lf 127005875364007) (lf 118210990497927) (lf 128108608430249) (lf 3309923))) (node (node (node (lf 22541129293829) (lf 92369580261406) (lf 22541129293829) (lf 22541129293829)) (lf 12953460905) (lf 123709085573265) (lf 16712130791)) (node (node (lf 10256632915856606773254) (lf 123157516910646) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 3959840795) (lf 16711885001) (lf 3383707)) (node (node (lf 53328528793617) (lf 15772336214) (lf 53328528793617) (lf 53328528793617)) (lf 12953575601) (lf 1876069) (lf 3350935)) (node (lf 92919941079177) (lf 119311039013061) (lf 2056427) (lf 3211631))) (node (node (node (lf 25840603766799) (lf 1597475) (lf 25840603766799) (lf 25840603766799)) (lf 33538661834773) (lf 14698586323) (lf 8255135803)) (node (node (lf 1220745) (lf 12885778496) (lf 1220745) (lf 1220745)) (lf 35738221977629) (lf 16980336797) (lf 3522845)) (node (node (lf 15101075617) (lf 15301853284) (lf 15101075617) (lf 15101075617)) (lf 55531042054213) (lf 61029808136231) (lf 3293511)) (node (lf 128655344124076) (lf 1679555) (lf 13503516619794991923246) (lf 3187075)))) (node (node (node (node (lf 4630618117) (lf 9664225296) (lf 4630618117) (lf 4630618117)) (lf 4228259887) (lf 1679501) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 125355600674856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819292327) (lf 1540278906820018198) (lf 14093884496544365527102)) (node (node (lf 33537050976269) (lf 16643981379) (lf 33537050976269) (lf 33537050976269)) (lf 7084401006900703232156) (lf 69825364451415) (lf 3195179)) (node (lf 1026919682631073957) (lf 47834058006599) (lf 57731273269289) (lf 3490135))) (node (node (node (lf 4764917767) (lf 109961632350236) (lf 4764917767) (lf 4764917767)) (lf 35737416622121) (lf 16040845519) (lf 1859763)) (node (node (lf 12147925125) (lf 126455917625396) (lf 12147925125) (lf 12147925125)) (lf 2039989) (lf 136903762043081) (lf 3195139)) (node (node (lf 122608365609119) (lf 117661971955796) (lf 122608365609119) (lf 122608365609119)) (lf 106115691307167) (lf 1843297) (lf 3506485)) (node (lf 1035927981531660455) (lf 127008023044231) (lf 136904835899593) (lf 3457381))) (node (node (node (lf 13490004103) (lf 13087522846) (lf 13490004103) (lf 13490004103)) (lf 3691421747) (lf 15101206733) (lf 16577781943)) (node (node (lf 10671546503) (lf 15772074038) (lf 10671546503) (lf 10671546503)) (lf 12819325083) (lf 8255135771) (lf 3211535)) (node (node (lf 10625756967207516225564) (lf 125359358771296) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1597507) (lf 13134568226422340206628) (lf 3473729)) (node (lf 385069) (lf 8560226109437932765320) (lf 16980484325) (lf 3342703))) (node (node (node (lf 113810124955783) (lf 15033172003) (lf 113810124955783) (lf 113810124955783)) (lf 1387141674136125460) (lf 14698569875) (lf 16846119099)) (node (node (lf 972865490509791368) (lf 12885934144) (lf 972865490509791368) (lf 972865490509791368)) (lf 68723570810925) (lf 16980385997) (lf 3211553)) (node (node (lf 811043) (lf 138553901154406) (lf 811043) (lf 811043)) (lf 55531042021381) (lf 13208364209916567142438) (lf 3457353)) (node (lf 4094009381) (lf 1925327) (lf 16040714415) (lf 3391869))))) (node (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (lf 7315234829) (lf 5436448837) (lf 16040730801)) (node (node (lf 82209907356971112272592904) (lf 16912449571) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12148056213) (lf 1531270608053633044) (lf 1711436586065690684)) (node (node (lf 10404368998033204142098) (lf 14362001475) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557187741) (lf 16980222109) (lf 3309861)) (node (node (lf 55528894308389) (lf 16913358972) (lf 55528894308389) (lf 55528894308389)) (lf 112713432342661) (lf 9076870068535266394278) (lf 3293515))) (node (node (node (lf 9463472261) (lf 136349106503696) (lf 9463472261) (lf 9463472261)) (lf 7449600047) (lf 6375989319) (lf 2056437)) (node (node (lf 29139004465157) (lf 138549740404776) (lf 29139004465157) (lf 29139004465157)) (lf 1499317) (lf 9076798002144061571222) (lf 8523817025)) (node (node (lf 12684861595) (lf 1597566) (lf 12684861595) (lf 12684861595)) (lf 35738356211743) (lf 105785658228184424664121374) (lf 3522861)) (node (lf 30239321546759) (lf 56630687948871) (lf 15638257893) (lf 3277151))) (node (node (node (lf 13355835527) (lf 126454307012636) (lf 13355835527) (lf 13355835527)) (lf 35737416605713) (lf 53331750412361) (lf 16712114357)) (node (node (lf 30238650327059) (lf 12080627764) (lf 30238650327059) (lf 30238650327059)) (lf 1116998272919437480) (lf 15101272277) (lf 3326211)) (node (node (lf 8191210140627843072142) (lf 15772319828) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4362592317) (lf 15101321377) (lf 3506487)) (node (lf 57727112241189) (lf 44535120453701) (lf 893035) (lf 3457383))) (node (node (node (lf 24740957921293) (lf 136350046027806) (lf 24740957921293) (lf 24740957921293)) (lf 92484965266054652776169490) (lf 5839167571) (lf 1121531563521933528)) (node (node (lf 118209782145159) (lf 13087801408) (lf 118209782145159) (lf 118209782145159)) (lf 1548349) (lf 14967070931) (lf 3277077)) (node (node (lf 15100813471) (lf 138553498501216) (lf 15100813471) (lf 15100813471)) (lf 1614019) (lf 8707908163813707907236) (lf 3260741)) (node (lf 876603) (lf 745549) (lf 15906480301) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3178881) (lf 1597573) (lf 1597573)) (lf 15906250925) (lf 7315496973) (lf 1071986469257216176)) (node (node (lf 7674638256168252850312) (lf 105564391079976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 30239992635415) (lf 16443416773) (lf 1139548161054703804)) (node (node (lf 120407194837147) (lf 15301640259) (lf 120407194837147) (lf 120407194837147)) (lf 106115557138605) (lf 1135026967093543068) (lf 3375401)) (node (node (lf 88255274378863047984037892) (lf 16644030584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125908377247941) (lf 9076870067985174806694) (lf 3391829))) (node (node (node (lf 11074183301) (lf 10469269532) (lf 11074183301) (lf 11074183301)) (lf 12819243183) (lf 6375989263) (lf 2056439)) (node (node (lf 10182836931262867980292) (lf 12080144436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16711688375) (lf 123709622509781) (lf 8389402689)) (node (node (lf 34636831121435) (lf 125357748158536) (lf 34636831121435) (lf 34636831121435)) (lf 34638576148511) (lf 123710025162911) (lf 3260721)) (node (lf 56628540137479) (lf 118211393167559) (lf 15638257865) (lf 3490145))) (node (node (node (lf 1122313) (lf 138548935098396) (lf 1122313) (lf 1122313)) (lf 12953460911) (lf 123709085573321) (lf 16443547861)) (node (node (lf 47830836371463) (lf 109963377180726) (lf 47830836371463) (lf 47830836371463)) (lf 8254890043) (lf 136904298930377) (lf 3514795)) (node (node (lf 35736342749213) (lf 123159664394326) (lf 35736342749213) (lf 35736342749213)) (lf 4362477601) (lf 6913040483) (lf 3244349)) (node (lf 10920940888539839889416) (lf 12101532530700077023240) (lf 1941739) (lf 3195245))) (node (node (node (lf 918828892453707908) (lf 12080021539) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550856883) (lf 5839151123) (lf 8389615675)) (node (node (lf 1237129) (lf 123158187999296) (lf 1237129) (lf 1237129)) (lf 68723570860085) (lf 16980386011) (lf 3277083)) (node (node (lf 123708011454621) (lf 15772450916) (lf 123708011454621) (lf 123708011454621)) (lf 1613893) (lf 1892455) (lf 3211591)) (node (lf 1532079) (lf 876635) (lf 69826438291535) (lf 3473785)))) (node (node (node (node (lf 106662426886276) (lf 92368640737296) (lf 106662426886276) (lf 106662426886276)) (lf 15906349229) (lf 1679557) (lf 1007715)) (node (node (lf 10134659219) (lf 116559507521576) (lf 10134659219) (lf 10134659219)) (lf 1396146124410372118) (lf 52232641372183) (lf 8523604031)) (node (node (lf 1286173) (lf 1925187) (lf 1286173) (lf 1286173)) (lf 139101174472861) (lf 69825498701911) (lf 3506473)) (node (lf 125906229502117) (lf 8412634141899923931268) (lf 57731273498665) (lf 3359063))) (node (node (node (lf 4764803079) (lf 105563585773596) (lf 4764803079) (lf 4764803079)) (lf 16040583343) (lf 14966972615) (lf 2056419)) (node (node (lf 117110136283283) (lf 117659824472116) (lf 117110136283283) (lf 117110136283283)) (lf 1581237) (lf 123709622509769) (lf 1729450434685042752)) (node (node (lf 86441664369572614550798358) (lf 136352864600136) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216672799) (lf 1008928926708973774) (lf 3391797)) (node (lf 127005338427527) (lf 127007083520135) (lf 16712016101) (lf 3342691))) (node (node (node (lf 40134925950981) (lf 98966650126366) (lf 40134925950981) (lf 40134925950981)) (lf 12953460881) (lf 14027448465) (lf 16712130775)) (node (node (lf 10256777031044682629126) (lf 125356540198966) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 8254873627) (lf 9150593986187843240136) (lf 3178761)) (node (node (lf 35736342732817) (lf 136353804124246) (lf 35736342732817) (lf 35736342732817)) (lf 12953559217) (lf 59930162520133) (lf 3375425)) (node (lf 11879653543) (lf 114912455598217) (lf 1941613) (lf 3244399))) (node (node (node (lf 9961593105864873598982) (lf 13422362659) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 29140480991253) (lf 14295916691) (lf 114248139091603012690067514)) (node (node (lf 1319049) (lf 15772155968) (lf 1319049) (lf 1319049)) (lf 68723839311925) (lf 15101239501) (lf 3490079)) (node (node (lf 303139) (lf 15435915366) (lf 303139) (lf 303139)) (lf 46734143692805) (lf 13208364209916567371846) (lf 3342663)) (node (lf 3288703013) (lf 1925325) (lf 13503584176538449985582) (lf 3219847)))) (node (node (node (node (lf 2483200005) (lf 13087408144) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 1695823) (lf 811059)) (node (node (lf 1220629) (lf 126455112319016) (lf 1220629) (lf 1220629)) (lf 12282290327) (lf 1540282755446259734) (lf 8523849849)) (node (node (lf 10478020867438799962132) (lf 16644595832) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1564735) (lf 52232909938719) (lf 3244331)) (node (lf 1026919682362613892) (lf 56630151028807) (lf 66527500738633) (lf 3539287))) (node (node (node (lf 4765048839) (lf 116558702215196) (lf 4765048839) (lf 4765048839)) (lf 26941189333009) (lf 14966972559) (lf 9224480056518695862450)) (node (node (lf 14295408773) (lf 12080472116) (lf 14295408773) (lf 14295408773)) (lf 1581225) (lf 14564384969) (lf 3227907)) (node (node (lf 7010483411371519295630) (lf 123159530176596) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 864796144299327662) (lf 6510338129) (lf 3522869)) (node (lf 1035923583082487942) (lf 7896134315035445444742) (lf 16712016073) (lf 3506533))) (node (node (node (lf 13490004101) (lf 117658348077086) (lf 13490004101) (lf 13490004101)) (lf 3959857203) (lf 123709085556881) (lf 16577650871)) (node (node (lf 14429708439) (lf 136351656640566) (lf 14429708439) (lf 14429708439)) (lf 16845889723) (lf 12765696389844703002650) (lf 3244303)) (node (node (lf 10625756967207516225552) (lf 126458870415456) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 565315) (lf 13134550210374361710628) (lf 3522881)) (node (lf 368675) (lf 8560262138234951729288) (lf 15906676941) (lf 3482023))) (node (node (node (lf 113811198828687) (lf 15301640227) (lf 113811198828687) (lf 113811198828687)) (lf 1387137825643986964) (lf 8043744303020015894674) (lf 1135045110511911098)) (node (node (lf 1269787) (lf 13422362691) (lf 1269787) (lf 1269787)) (lf 68723570810909) (lf 15101173917) (lf 3244321)) (node (node (lf 1351717) (lf 15436071014) (lf 1351717) (lf 1351717)) (lf 97926090784102505085681668) (lf 131407277777063) (lf 3490121)) (node (lf 3020201997) (lf 1794243) (lf 131407143362735) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126233bc5cd0ced 0x145424c49938742 0x14144264995874e 0x1eb63f687ac932f) (w 0x4a24ccc4670935 0x1eea094c2110426 0x201c3cb42138ffe 0xa5a3bcc7791337)) (q (w 0x1f1c3a3857b0c3e 0x1e6c3ce86cd0d9e 0xe842ce81a9093e 0x267640387408d9b) (w 0x15b23fec7ff0ff9 0xa4a2b3c5670c52 0x63c0f483350346 0x1aec36087010e3e))) (q (q (w 0x15b600486b90d7e 0xa524cfc6210935 0x268e06889a184ba 0x20124d2c4670909) (w 0x34424e4805900e 0x12aa4d4c467134f 0xebc252c4a50c66 0xe2c24944ab8a5a)) (q (w 0x23e4162888e9357 0x23142ee88ba935b 0xaec15b888e935f 0xcec19e81f49363) (w 0x133426a89288677 0x24dc26589489367 0x134c49649b39366 0x134449b49b589aa)))) (q (q (q (w 0x1e324dbc9b512ca 0x1d623cbc797100e 0xb0c4d649b98ffe 0x26ec15f88a49377) (w 0x59443049ad935a 0x1f8431149bd82ea 0x190433347e18daa 0x27063228666937f)) (q (w 0x270e15d82bd1149 0x271632a85b30ccd 0x253a39cc7ed0e71 0x24aa4e3c92d097e) (w 0x271e4e384bb09a2 0xa4c4e4c99d0e69 0x273630e855e9397 0x158a4e7c7ff0f1d))) (q (q (w 0xac446449d18bba 0xafc44649d3911e 0x1eba4e9c9d3055a 0x26e439b47af8f62) (w 0xb5c08449b986a2 0xecc25442d789ba 0x275629784a689bb 0x275e47484d111dd)) (q (w 0x276649d84d112d1 0x270c44582c51185 0x27761da84a493b7 0x20b24efc59312b9) (w 0x1ba406a49e182d6 0x1d6c39c828281ab 0xafc41846e986a2 0xafc42a49e3906e))))) (q (q (q (q (w 0x88414949e590b2 0x5840a049e7844a 0x27ae3a0829293d3 0x256a4f6c25d04fd) (w 0x190446249ef8cae 0x1b3c37949f18c8e 0x190432589488d9f 0x22b415f888a8de7)) (q (w 0x3044a649f39362 0x1e1a4fbc8c713eb 0x7a41f887230f52 0x193432088c293f3) (w 0x272e4e589ec93f7 0x27f639b87ff0fd5 0x157a4e5c25d1395 0x58407e49ff8c3e))) (q (q (w 0xf7c20883e09403 0x1cde3ff87369407 0x236a48fc91f002d 0x237a502c8a10562) (w 0x1cf2503c2b1058a 0x9fc504c7930f62 0x1e42506c4871417 0x121c507c7bd0fbe)) (q (w 0x18842444a118abe 0x1ec43c94a138502 0x22e40ba88ac942b 0x5b40b588ee942f) (w 0x5b40b088609433 0x28764e787ea9437 0x12924eec52913b9 0x201c3e14a1f8a5e)))) (q (q (q (w 0x182a511c7b91443 0x288c2bd4a258bba 0x1c8e39181e89447 0x100a513c4390c01) (w 0x152c21b84e1082e 0x217642e80169453 0x28ae06f80e101b6 0x22d239cc7391001)) (q (w 0xaf44554801857a 0xacc4684a2d8566 0x28c61948292945f 0x1d6e38987ed0eb5) (w 0x4fc21b84e90a6d 0x1b4c3cf413f828e 0x15a2274c7490942 0x19f431f45378712))) (q (q (w 0x28ce310827c8fdb 0x199a264c4c90ccd 0x1f9c35f4a358caa 0x28e6004871f146f) (w 0x28ee185831903e9 0xfc40048a370f09 0x28f601181ce946f 0x1e1251fc25d04f5)) (q (w 0x145c24c4a418fce 0x1e3c3ff877a9487 0x291e12e8292948b 0xc6e186831b03e9) (w 0xcfa524c1870abd 0xcfe0a3814105ba 0x272363c6c90d8d 0x18742ad46c984da)))))) (q (q (q (q (q (w 0x1b2c3c787bb0906 0x292e137863e8f77 0x2936241836f0ac5 0x1d1c527c7b10f39) (w 0x294e0c381cc94a3 0x121252ac329148d 0x11143094a578156 0x61c2d1855e94b3)) (q (w 0x23c41ba88e894b7 0x297e2ef856294bb 0x182a530c4670931 0x199a107c613041e) (w 0x17aa259c6450966 0x6ea107c60b041e 0xa5a531c22d03ae 0x10c43094a6594a2))) (q (q (w 0x1dfa534c3bf14cf 0xdd4241477f8f62 0x1b0435f800894d7 0x1b0636a89ea8d7f) (w 0x290a4f5c6430ac5 0x29b623384850f2e 0x29be13f86210909 0x17aa538c4450c15)) (q (w 0x17ae3068613082a 0x1fb2539c10d0285 0xdd445d4a7588f2 0xdd44674a779166) (w 0x1eb43894a7991ae 0x1c6636987188e27 0x1cfa3a4c6d30e91 0x28e40f446d38da6)))) (q (q (q (w 0x1c7e38f81e88e7f 0xfc23d6c61f0525 0xc140fa47858f0a 0x28e6108819a860b) (w 0x9c23bec7df0ef9 0x291424340998132 0x29ee2f4856484e3 0x2253ec6a9111d)) (q (w 0x25ca35cc6bb0d72 0x1aee32189f1030e 0x1b2e365878f0909 0x127238ac7df0e29) (w 0x1aa447d4a7f94ca 0x2a0e19382989503 0x22a2542c2b911f9 0x97414b4a878d52))) (q (q (w 0x2a2e1c985689513 0x1b5636a8741052d 0x299a085c10b0139 0x135415983bf14c6) (w 0xda432a86670982 0x1d062c18581009a 0x1582533c0ab14d9 0x1c3a536c7b10f7e)) (q (w 0x13543334a8d900e 0x2a4616281ba951f 0x298c0dd81eb0bd5 0x160c2c0804d058a) (w 0x190432189870566 0x31414b47418e82 0x2a563a4829a9527 0x18fa54bc327148d))))) (q (q (q (q (w 0x1272171c2e305c2 0xc1254cc29b14a2 0x1345484305861e 0x2a4626689c0861f) (w 0x2a6e33386430bd5 0xda426084d514d1 0x8b402686811536 0xacc18781eb03e2)) (q (w 0x1d0432a85810b06 0x16064e4827c861f 0x7323a0c4fb10a1 0x11cc2494a698e32) (w 0x9fc30f855c9537 0x15dc30b869c953b 0x40c08289f8953f 0x16a42a9858a9543))) (q (q (w 0x29141e84aa38caa 0x2a9e29684a2954b 0x2aa623c85290945 0x197c072847b0951) (w 0x18442bf86149557 0x26643cb84848aff 0xc444c38304955b 0x2ac63c68484955f)) (q (w 0xc1e183831303e9 0x1f12189c36f0ad5 0x18742bd4ab38ffe 0x2ade23083e2956b) (w 0x127255cc5530b0d 0x119c1d089a50f2e 0xa6c31084a09577 0x15ea14dc7450f36)))) (q (q (q (w 0x1e7430f87b10f92 0x2ac17f8a128f3b 0x12743ce8a988f93 0x344292829a8f3b) (w 0x41426f429b866e 0x283e507855a9427 0x1bc254cc5d70d1d 0x284c08f87a1100e)) (q (w 0x1f1a082c46d020a 0x2acc3c746f18fbe 0x1f1e229854a8f1f 0x152a509c52f0a95) (w 0x1f0a559c4530a5a 0x16fc49447c3951a 0x1cc03a873e951b 0x4dc09d81030202))) (q (q (w 0x1e5c2414073829a 0x264429288688f2f 0x29b43c94abd92b2 0x1e4439d87c88f27) (w 0x29b650484888f93 0x12723dec7df0f79 0x43417247df956a 0x16942cd8930957f)) (q (w 0x2b0e2ee868e9583 0x252a562c68f130d 0x1142c54ac78d3e 0x30606084929593) (w 0x22565c65308e6 0x19c55046c78d8e 0x2a860a6811f024a 0x169c566c65b0b15))))))) (q (q (q (q (q (q (w 0x1641e84acf8aa6 0x2b4e34f88e295a3 0x126a56ac3a10f39 0x1e5e23383750f2e) (w 0x3a256bc54f0af1 0xf32074c00d0016 0xb6c31f427184e2 0x1d7e3b0875e95b3)) (q (w 0xe8456dc54f0af5 0x11842d783e095bb 0x177c1c2856295bf 0xc5418481f495c3) (w 0x2b962a9858495c7 0x1be2556c4671559 0x1e4c24146f98ec2 0x2b7e1db8ade8f27))) (q (q (w 0xe041f88a410ec9 0x21a406888e09483 0x2ba631b856a95cf 0x180233fc5d50cfd) (w 0xda41e146018ba2 0xf061b483c08787 0x11fa1dfc369077d 0xd9c1cc447f86d6)) (q (w 0xe561b383948733 0x12aa1cbc367072d 0x174451344ab896e 0x12ce32b84b2944f) (w 0x26235dc6410d75 0x12d4565409985c2 0x176e2e385da85c3 0x99a0d8c1790361)))) (q (q (q (w 0xd7c1c0426782f6 0xeb61b083ac8703 0x17da1d5c3610755 0xd7c1bf45f78b92) (w 0x17ce2e485f286ff 0x15422fac5c90be9 0x5dc0c745518b96 0x6460bb8190831f)) (q (w 0x29ea29bc64f0a6d 0x193c5454a7b8c92 0x30632980c09517 0x26ea565c59515b9) (w 0x34454149bb8cc2 0x28a61b38a289507 0x15b2082c51f0209 0x1b14004456d82ee))) (q (q (w 0x1af635e80088d8b 0x92004c6c30011 0x1c6c0f440258da2 0x1b4638e81e88d87) (w 0x8220f4c72103d1 0x1c9c104471b8e4a 0x8ae394822a8413 0x99a38ec73104cd)) (q (w 0x1d2c16c42678e66 0x1c863c083f085b3 0xfc2392c78307e1 0x1e241f847278f0e) (w 0x1ca63d084de87e3 0x154226fc7a309bd 0x1ecc2a847318f6e 0x15463da85508e67))))) (q (q (q (q (w 0x188a3a5c7e30c45 0x1fec33b46238fca 0x19de3fc86768f03 0x1ca216cc80705b1) (w 0x1ffc38d4729900e 0x137e3ff84de8e37 0x1bda3a5c7ff0e95 0x1d8437a46f78f62)) (q (w 0x1b8e3b086e28deb 0x822012c7610049 0x1d8411542098ec2 0x1d863fa876c8457) (w 0x1c82361c7f50d85 0x1fdc38147218fea 0x1db63fb87ce8e07 0x1b4235ec7f70d79))) (q (q (w 0x1fdc39246d18fee 0x1cce3fb87328e4b 0x1d92382c7e70e09 0x1f9c3b847658fce) (w 0x1d9e3ec87668ee3 0x1dca397c7d90e5d 0x1f6400447738fb2 0x7a63ec81e88013)) (q (w 0x1dd23b4c7a90ed1 0x1ea436247758f52 0x1c9e3d487268d8b 0x1c223a9c7550ea5) (w 0x1d5438647098eaa 0x1d5648d80168e1b 0x5a1fcc3f9002d 0xd9c00b436b86d6)))) (q (q (q (w 0x1e0e43a801686cf 0x5a3c3c919002d 0xda400b435d86ba 0xdb61b6801686d3) (w 0x5a1fac3f5002d 0x224c00b43ff87fe 0x1e8648880168f13 0x5a3d1c901002d)) (q (w 0x239c00b47a9920a 0x1ece49180168f63 0x5a3dac927002d 0x233400b47b79212) (w 0x1f6648a80168f9f 0x5a3f1c90d002d 0x207c00b47e59162 0x5e41d80168fcf))) (q (q (w 0x100a00ac0150805 0x4c201400f801e 0x100e0be87308027 0x1cca2a8c17d0aa1) (w 0x61c54e473182fa 0x1fd60c385608e67 0x1fde0c389ff04f5 0x213a3fcc05d15bd)) (q (w 0x24ba3fdc2f505ee 0x1cfa3ffc5a50b42 0x9f40c2826104be 0xe241f148078506) (w 0x20ee230881f8b72 0x1fde39b82130fed 0x3c0098015123d 0xe341f148759306)))))) (q (q (q (q (q (w 0xa52449c5b908c2 0x162a458c32701a2 0x1d2414a48cd8cba 0x240619b89a291cf) (w 0xf82482c9fd04f9 0x27e2484c4610b86 0x157c2e381fb0816 0xdd449d490d8aba)) (q (w 0xc9c471491192ea 0x167c4ba4915865a 0x1a9c4c849199276 0x16044d1491b8d5a) (w 0x1d8c1bf458184ba 0x11ac2348a369247 0x27f6350898e924f 0x27fe0d281ab0e7d))) (q (q (w 0x2b5a51bc6390951 0x5dc0e64a9d8352 0x99414a4add82f2 0x2bae38a87ee95bf) (w 0x21d2576c1a90af5 0x1ec2577c5350a66 0x2bc60078013002a 0x1ed2579c1a7052d)) (q (w 0x2bd64c5800f0026 0x5dc0be855d10fd 0x2be629a84a495ef 0x2bee1b1835f0905) (w 0x171c39087cd0bb5 0x92c361872a8e43 0x2bfe198829295fb 0x2c0632d83b30945)))) (q (q (q (w 0x2bfa581c1fb0bb5 0x172c2ae4aff84c6 0x174411a8a3a960b 0x2c2630f857a960f) (w 0x2c2e10e821b0531 0x73a586c21d0525 0x1eea587c17902ee 0x15ea588c5d906f6)) (q (w 0x86c56b4b13807a 0xc44144421f843e 0x2c5e3de87ee962b 0x2c662a786630aba) (w 0x198a589c03b1625 0x1fcc3314b1b8fd6 0x16bc1d98acc963b 0xce2566c93b12fe))) (q (q (w 0x153c2ad433985a6 0x1c543f78662963f 0x2c8e15188729643 0xd9a582c5c71609) (w 0x1a944ba4b258066 0x2ca600f81ce964f 0x3c00a80130f41 0x11cc25884dc9657)) (q (w 0x2cbe35288fc965b 0x74a598c77f0fe1 0x93c0fa4b339642 0x2cde0358120966b) (w 0x1eea578c8f715e1 0x23ea3ddc4070812 0x20aa59cc6b10d56 0x1bc43f74b3b84ae))))) (q (q (q (q (w 0xee422147ef8cc6 0x14d403d84570bf2 0x2cfe00a8368967b 0x2d0611e82430e45) (w 0x2d0e2fd81b50b0d 0x5400780130f6d 0x1abc47c4b4592aa 0x2d2608c8728968f)) (q (w 0x21d25a5c4690905 0x2d3e2838b4d89ea 0x7425a8c6a9131d 0x10a42bd47c38f86) (w 0x6a42a78597153a 0x12c42398b0096a7 0x16bc1d983e096ab 0x114422d887496af))) (q (q (w 0x2d6e350898c96b3 0xe5a5aec6a91275 0x1a3a5afc493082e 0x1aa44714b618cf6) (w 0x2d9635088fc96c7 0xe5a5b3c0131649 0x2da62498417001e 0x1c3a5b5c7490f95)) (q (w 0x1d6c1a846c18d82 0x262c00a8af48eb7 0x2db627a8af095eb 0x15ea5b7c9270905) (w 0x165c2a781a90f86 0x2cd61298b348f87 0x2cfe1d783b5167d 0x2dc6501839907bd)))) (q (q (q (w 0x162c2c282350375 0xf8401683d8846b 0x2dd61cc83d896e7 0x12945bbc0c50531) (w 0x2a661738a9896f3 0xdaa5bdc5bf0ccd 0x17642ad4b7d88f6 0x2bec481437386e6)) (q (w 0x1efc50a84828ab7 0xc940d6829295f7 0x2dfe0d78296835b 0x109621284210aed) (w 0xc3e2c2830f0b0d 0x234047802700dd 0x1be227854a804f 0x1914249408d8a62))) (q (q (w 0x2e0e50a84889703 0x275625d80df13a9 0x1852564c0431591 0x38c2534b858bbe) (w 0x2e2602e836a970f 0x2e2e25384370781 0x227a5c6c0d11331 0xe025c7c8950b32)) (q (w 0x264a5c8c6b90ec6 0x65c2b24b93956a 0x3445564b958bc2 0x1e4a5ccc0ab172f) (w 0x154c2b2479386ea 0x16a42a989ea9737 0x2e7e23984a8973b 0xc3a5d0c4450c21)))))))) (q (q (q (q (q (q (q (w 0x2e8e32a85a90aa6 0x18525d2c2010e41 0x283c2434ba788c2 0x39e0738b9e9753) (w 0x152a5d5c3750915 0x2ebe25b8bad88c2 0x2ec60bc817b0525 0x9f25d9c99d0fd1)) (q (w 0x1aa44724bb584ba 0x295c504827c976f 0x22425ddc0ab1773 0x22425dec5a5057e) (w 0x1fa43314bbf856a 0x224a5e1c99b1783 0xd844d3489380be 0xec42c249a786c6))) (q (q (w 0x2f1e03f8146978b 0x24925e4c5a10abd 0x3c1ae4bcb8d4e 0x104c229835d802a) (w 0x2f2c4724bcd922e 0x29b6536827c979f 0x243c5e8c6491585 0x2ef65de866297a7)) (q (w 0x24925eac0ab04f9 0x157a5ebc90b0d4a 0x198a58bc663162e 0x16941e64bd99662) (w 0x12a25edc35f06c2 0x61c5e44bdd8cb6 0x8d25e4c36506be 0x2f7e32d83b30aa6)))) (q (q (q (w 0x13725f0c2150335 0xd8457644dd8cb6 0xe242494be386ca 0x2f1e2988bc697cb) (w 0x1a3a5bacb7316e9 0x239c3cf4be7862a 0x2fa6280883891cf 0x1f825f5c2bd115d)) (q (w 0x2fb61b283630cd2 0x1f025f7c4550a95 0x10dc2544bf18da6 0x1cd413e4bf3894e) (w 0x2ac5364bf58fc2 0x124a5fbc35f06c6 0x1a8c4904bf9882e 0x9743a54bfb924a))) (q (q (w 0x2ffe2d6866697fb 0x16a451a4c018caa 0x30162db86669807 0x301e251804b094d) (w 0x1d1a1ddc3bb0949 0x195c3334c098dee 0x11e40094c0b8c82 0x280c25484a50866)) (q (w 0x12432b84bd07c2 0x12e433340438086 0x54c09b40498cae 0x2b245b84c0d864e) (w 0x199c31486450c86 0x195400585b3076e 0x2ede1618bb696e3 0x156a607c4d31215))))) (q (q (q (q (w 0xa142b24c11939e 0x2edc4924c138d1e 0x2f963278be4976f 0x198a60ac2ff04f9) (w 0xedc1ef4c178b4a 0x4dc60482949833 0x198c5988bda9813 0x97460a4b318b4a)) (q (w 0x305634f892497b7 0x30e07e82b70185 0x306e22c838507b5 0x248260ec4fb0ab5) (w 0x30443f54c15982a 0x13445de88fe9823 0x2ef65e784c71822 0x2f32598c0591661))) (q (q (w 0x27740094bcd8026 0x1fbc5f149dd8956 0x269c0b3885a8fdf 0x2f8e2d08662934f) (w 0x30465e5817511c9 0x19ec60fc69f1241 0x30845618c1e9843 0x2cd412783050ca2)) (q (w 0xd72182c925122e 0x106c21e835d8026 0x138448b86150c26 0x244c3f788909587) (w 0x1fbe2c885a70b76 0x1fbc2a283051585 0x2cc45df43059196 0x118423188ff103a)))) (q (q (q (w 0x30445de83050a96 0x1fbe2ee8b60860b 0x207622989171799 0xc145e74ac38826) (w 0x241c559835c860b 0x2b0c2a585110932 0x266c2ad84ed09ee 0x2f8c3f587e9139e)) (q (w 0x2f2c47282b51122 0xd846088305121e 0xc165de8363122e 0x241c42d80d10941) (w 0xd8c1b08ab30a62 0x245c1ae455b8a22 0xd742ad854a86bb 0x3841dd455b9586))) (q (q (w 0xed460d89dc9587 0x3f24eec05d01c2 0x11dc5f24b31813e 0x287650e866296c3) (w 0x28a25dfc59f17a5 0x2d5c1f18907134e 0x224448980631212 0x11844878bc90b26)) (q (w 0x23fc2c8891717a2 0x13f41cc48ff977e 0x1e443de88fe921f 0x240c1af8363090e) (w 0x244e0558be891ff 0x1fac3318bed11fd 0x121c3c689cf1336 0x9741af83631226)))))) (q (q (q (q (q (w 0x2ef41828903115e 0xd8c53648ff9196 0xb9c489891786be 0x22bc465825d11fe) (w 0x156a47fc903060a 0x3074278878d1336 0x2ac41c817509fe 0x1e3434187e08ab7)) (q (w 0x23942ad8487122e 0xd8c47f89210d5a 0x9745de836506be 0x240c18288af1196) (w 0x14a4296835c860b 0xc1427c8c148ab7 0x23fe17f8bf6860b 0x2402489c06307c1))) (q (q (w 0xa52274c0d109d2 0xecc2c64917866e 0x5d42a549a78cb6 0x22bc12e88fe977b) (w 0x23fe4908839057a 0x13dc27e84ff1206 0x2efe182891d1196 0x216a5e4c3290529)) (q (w 0x14ac274c92509d2 0x216e288836306c2 0x216c1ae853109d1 0x241c288836306c2) (w 0x2fea1aecbeb0ab6 0x2fdc48144e989f2 0x239441c84e905ea 0xc1448e82c302da)))) (q (q (q (w 0xaf446588af04ba 0x24745df835d0a96 0x23fa1aec8cb060a 0x232c276890309e2) (w 0x20743408305123a 0x13bc40e44e986ba 0x1174274892106ba 0xc1448e8c0f06ba)) (q (w 0xbdc13d43058a7a 0x13a618f814286bb 0x162a2adc47b09b9 0xecc32b82350086) (w 0x2edc48540438b66 0x10d4306481d860a 0xe241ec48398c2a 0x216e1d784510b72))) (q (q (w 0x2f5a457c5fd0c19 0xc1640e891d060a 0x158a40ec479094d 0x18ac31d856917c2) (w 0x23fe05a8b609197 0x2f3a483c64913a1 0xc14159891d055a 0x2ede2f0856496c3)) (q (w 0xf645b984190731 0x2f2e4cf8296977f 0x4c00780150f51 0xef45be4bcd928e) (w 0x2df632d84a5094e 0xa5c19080930e7d 0xf325e7c293035a 0x2f4e56583a1038a))))) (q (q (q (q (w 0x292a596c65b1659 0xcd44fc4a4b8cba 0x13144e04bd78662 0x2fa620b83949383) (w 0x2fb62b28beb8066 0xcc0cd4bf78ac6 0x29405686c697f7 0xb7616e8114981f)) (q (w 0x304622784590025 0x28024cfc99f0529 0xb740a04a0181ba 0x38c25d84a485bb) (w 0x18dc18b868e982b 0x2bcc0c74c1b8c52 0x1c7c362870501a6 0xfc24e418f8e46))) (q (q (w 0x1fa43a4899b052e 0xeaa60ec0d30fe6 0x5ec1ae44218842 0x293c4cc435d82ee) (w 0x268c60fc0d10e8e 0x308e07184a89843 0x21ca612c69f1109 0xdd42af4c278d5a)) (q (w 0x2212614c17d02ee 0x1ac44394c2b8d5a 0x30be3528888985b 0x21f257bc5d715ed) (w 0x6d455c4c318d4a 0x118c0b9808e9573 0x287650e84849867 0x30d644286a71111)))) (q (q (q (w 0x8d2591cb230552 0x2f7c43f4c378cb6 0x166c2d088771102 0x2f7e2c8886d0b4a) (w 0x5e461cca311111 0x26745e04c3b82f6 0x198c5d982969783 0x1e0a5d9c17b02f2)) (q (w 0x30f60078013002a 0x152c21f841d09c2 0x5cc2318c330122 0x13c11d8249102a) (w 0x220c5908b0f15ba 0x17ec3f781f48123 0x15943058285032e 0x21fc23085530bba))) (q (q (w 0x166c2d088771102 0x21cc04885910b4a 0xaec15b888510da 0x2463268883057a) (w 0x198c3f987491871 0xadc43688730b4a 0x21dc0bd81790576 0x2214591887109a2)) (q (w 0x126a048c09109a6 0x65c53d441d94ca 0x11cc2588be4902b 0x21f415b8c2c94cb) (w 0x24615e88850122 0xe5253dc31f1761 0x119c3a54b218832 0x30aa591c17d02f6))))))) (q (q (q (q (q (q (w 0x2460488887057a 0x24604882b710e5 0x198a615c43d0025 0xbfc4174c2d8b36) (w 0x5ec04f80bb0502 0xa06048886f02ee 0x157c2ae85d906fd 0x17660be81770006)) (q (w 0x30e62d082c31109 0x30e461fc2bf10d9 0x2c437387670bb2 0xbdc17f887304fe) (w 0x5dc003800302f6 0x1cdc109809110de 0x132c5f2887f04f6 0x21bc0bb817b10ee))) (q (q (w 0x21e439b82810122 0x17662db887e8503 0x2c3c56e80590495 0x169433187f30e32) (w 0xb0c15f888510da 0x1cbc43981e303be 0x9ec17f80b10dce 0xc140835d04fe)) (q (w 0x119439b8177000e 0x5f4048886f0e96 0x1a0c13d400382f6 0x21bc0bb817b000f) (w 0xe39b80030122 0x21cc058ca551111 0x21c4048886f03bf 0x78e0bc80030e86)))) (q (q (q (w 0x66c05f802b01f9 0xe2429b85630bc2 0x21fc26585530c9e 0x166c2d088771102) (w 0x221433185910b4a 0xafc161816510da 0x344062885303c6 0x5ec0bc8871052e)) (q (w 0x1fac3a188790122 0x309c44240038006 0xe00182b3055a 0x22220f1c29710e1) (w 0xb0c0ef42818d3e 0x77e048886f02f2 0xa060ef82811109 0x1d0c39b80071645))) (q (q (w 0x21bc0bb817b0502 0x21ca001c0030122 0xc43886ad055a 0x1c1598884800f) (w 0x199a001c00310e2 0x28542424007899e 0x154c52642818e7a 0x21fc44086490bba)) (q (w 0x1b9e2c885a10b36 0xab41ad8a7b10e1 0x2ac439882f02d6 0x9fc11d82e70696) (w 0x1c643698add04f6 0x5dc37386630fe6 0x5ec4ce8003110e 0x1cbe233809110de))))) (q (q (q (q (w 0x21cc4388347148d 0x21bc0bc82bf0562 0x1404417474b8122 0x293624287678156) (w 0xafc43986b110fa 0xc443872f10da 0x1cbe233809110de 0x29360488a4d10dd)) (q (w 0x21b2397c72f1109 0x21f2373c2bf0dce 0x21ca526c6b1149a 0x1fa43318a4d0dce) (w 0x119c00188870e5e 0x2f4443f46e7910a 0x1d2c436472f8b42 0x9ec33182e70e5e))) (q (q (w 0x244437817702f6 0x1b4c3f087eb0cd2 0x1e543c689cf0e92 0x5f40bd88850dce) (w 0x1b9e2338003110e 0x1cbe43b8c2910fd 0x5dc0bd876704fd 0x2c23a5c09110de)) (q (w 0x1d2c058c735133a 0x21bc0bc82c310e6 0xc44386e70122 0x21cc35488888ecf) (w 0x1b9c3b3887d0586 0x1d9c15988708ecf 0x141441746e78dce 0x1cdc13d876785ea)))) (q (q (q (w 0x21c44448a310e86 0x5dc0bd81790cb2 0x1b9c43c809110de 0xb0c4398003110e) (w 0x293637388791522 0x21ca53dc6d30f95 0x27c42980fd02ca 0x314068804f068a)) (q (w 0x2c3c56e827f04f6 0x1c643698bb1052e 0x5dc0bd81790e92 0x21c42c8809110de) (w 0xb144368a4d0566 0x2c8e3738879099a 0xb9c43980b104f5 0x5e431c868f0586))) (q (q (w 0xacc438864b02f6 0x1b9c43c8003110e 0x2c8c3e0855d0bae 0x29342c8817702fa) (w 0x21ca058c09110de 0x26740ef4c278586 0x2e0404f827f0e6a 0x1f042af836f0162)) (q (w 0x5dc0bd84cd1646 0x21c4373887902fa 0x21bc52685910566 0x2c652685d90122) (w 0x9ec0efc7371635 0x2936617887c8bb3 0x221c373887909f2 0xe05888850006)))))) (q (q (q (q (q (w 0x2ae2058c06301f9 0x168c61446e78cba 0x221c35188889573 0x130443d4b1b8c82) (w 0x16fc3974b238006 0x2c8c33385910b6e 0x21ec32b873b0f7a 0x2b72397cb1b0006)) (q (w 0x1d2438c8a47068a 0x21fc43b8ab90f82 0x16442db85bf10e2 0x9ec26086670566) (w 0x5dc0bd81790e5e 0x2c6c001887b0cae 0x24443782c510da 0x157c1e4857a868b))) (q (q (w 0x288438a87bd039e 0x5dc0bc87350e76 0x1d9c443472f82fa 0x2204397835d04f6) (w 0x16fc2d6887f10ee 0x5ec25985910b6e 0x21e4048886f02ee 0xd76001887b068a)) (q (w 0xd7443685c10965 0xc43d834510f2 0x140443e4345984e 0x20bc1a288850d62) (w 0x5dc0bd827f0156 0x244437864b10f2 0x2c3c5758be286bb 0x13c022886d17be)))) (q (q (q (w 0x12a407e82bf055a 0xd14442800310f6 0x2ecc15f8bde8e5f 0x31407180e110e2) (w 0x2214001887b0e5e 0xd74439816b068a 0x9fc04f80ab105e 0x244437817702f6)) (q (w 0x192443f862b0c4a 0x30f21aec64b10f2 0x30bc442472f9106 0x38c0f14767868a) (w 0x17c1ef41e3818a 0x36c2ad4ab9871a 0x280c23c8c2a8ab7 0x38456484dd094a))) (q (q (w 0x161455c855b0f06 0x220c32d85530766 0x78a3c1c00310f6 0xc43d817b02f2) (w 0x13e43a5887883c7 0x185421a86008e97 0x1e0c43b48798c1a 0x22142d085a510fe)) (q (w 0x1d2c5264783868a 0x221443bc7430e6e 0x1d2c618487f868a 0x13c58787110e6e) (w 0xcdc429816501fa 0x221443f8bb11112 0x11944ea474b868a 0xcdc43e87e110a6))))) (q (q (q (q (w 0x1cd444486a50d22 0x1d2c04f827f1396 0x5dc0bd81790f06 0x21c4048886f02fa) (w 0x196c1a28885055a 0x1a4661f800310f6 0x28842bc86951111 0x5e413f89cb0e6a)) (q (w 0x21bc0be817702f6 0x1a542bc474b8122 0x13c587870f1442 0xcdc429816501fa) (w 0x22142cd817d02f2 0x1d2c04f8889068a 0x5f61a288850b36 0x21b40be8877148d))) (q (q (w 0x21c43488881057e 0xd144428179055a 0x30d20bcc09110de 0x5e60bc8873068a) (w 0x5e60bc887f03c5 0x12ec0bec76710f9 0x5e6001887b02f2 0x141c348c0330729)) (q (w 0xd6a3a5c5650ac6 0x12fc26e478382d6 0x2f4457b868e90a7 0xd7425382e70c72) (w 0x1b4c10981e304f6 0x5ec3f987eb0e92 0x21bc001887b02ee 0x198c0bc85910122)))) (q (q (q (w 0x5e42c88345110a 0x78e18b8bd082f3 0xc43d84bb02f1 0x118c2a5417982fa) (w 0x13bc397435d82e6 0x5f425d8ab309fa 0x5e2436c00310f6 0x267461d88710cbe)) (q (w 0x21cc001887b0e6a 0x9ec0be886d02ea 0x5b4439882f05ea 0x5ec0be886d02ea) (w 0x246048886f02ee 0x14b429484fd0e5d 0x221c048876710fa 0x3092001c00310f6))) (q (q (w 0xe4448003068a 0x264087867f0c7d 0xd942a8409185c6 0x43e1b284028133) (w 0x23fa0bbc3650e61 0x12fc2ad41798996 0x5f6261883a82f7 0x2b6a1a2c4d10ff1)) (q (w 0x195418743658b26 0x100e32487ee861f 0x224a073c65f01cd 0x12c442d455189a2) (w 0x19fe2c98b188ab7 0x1632397c4bf13b9 0x2a722c4c5890c62 0x16844b5458d8b2e))))))))) (q (q (q (q (q (q (q (q (w 0x14c5b747318b36 0xf2c1e68449088e 0x2922223c003015a 0x545b347678a9e) (w 0x1fe65608b8e8fdf 0x1fac417c9cf14d5 0x198a41dc59f0cc6 0x2c4c39f485b920a)) (q (w 0x9ec10e82cb0126 0x291c14b81cd04fe 0x9743a487190da6 0x9ea39fc0030352) (w 0x1b4c39f81cd03f2 0x1cfe0d4825d0e32 0x87c11386c10399 0x1b062c681a90b2e))) (q (q (w 0x8458980930d89 0x267413f855f052e 0x1c4438787370426 0x153c145830504ba) (w 0xc0d48597030e 0x1cfc00c827e90db 0xa2c182825d0da6 0x19b423586228e7f)) (q (w 0x102c58186c506fe 0x1574486801b0792 0xdc39f87c10abe 0x1f3443681cf039a) (w 0xc1439186c30ed2 0x165c2bd8b530516 0x974360854f0352 0xc2c685c9030e)))) (q (q (q (w 0x19d423886228d87 0xdfc493862288e3 0x1e1439087650cde 0x248a1bfc0030816) (w 0x11c431186b908d2 0x7ec361837f0cea 0x157c2ae83c90816 0xa2c182873f0f82)) (q (w 0x7342c685c916a6 0x165c2bd81cf006e 0xdfe001854f0352 0x120a238c18d04fd) (w 0x188e2338375154a 0xa0a361c0031721 0xb9c24287219412 0x140441b47658d1e))) (q (q (w 0x1e3e3c78aca8f9b 0x1df43de8bd30abd 0x29ac3c687911442 0x2f2a437c54f08ce) (w 0x157a438c99d1336 0xa4a439c27f17e2 0x15e2165c2cb059a 0xe842bb42cd8f5a)) (q (w 0x25723d6c54f0aef 0x25bc5954877964e 0x38406d87b490f7 0x21fe2d088a890fb) (w 0x1c9639287a50a4d 0x120a440c3a10939 0x99414b48838d86 0x1b9405748858196))))) (q (q (q (q (w 0xf3a057c0030d72 0x1b961ce8a610846 0x2662443c1f70321 0x1a7c57a48899786) (w 0x23fe34f898a9127 0x241628d851912b5 0x241442f851710d5 0x1aac352899090bf)) (q (w 0x243634f8968920b 0x1f9a491c69f12cd 0x2094009800f002a 0x32c06980ae8fcf) (w 0x10402284a4904b 0x196c1d98aa88083 0xcdc0688298808b 0x27763bb83aa9397))) (q (q (w 0xc28e852113f1 0x117c22a800e9493 0x1ce001807288bf 0x201a526c0031541) (w 0xc4ff48078006 0x1ae600186b893ff 0x1af2004c0030011 0xc49346bd8006)) (q (w 0x1b1e00186c6924f 0x1b1235fc0030d7d 0xc39146c58006 0x1c7e001871e8e47) (w 0x7a2368c0030da1 0xc4fc41e98006 0x2a760018b4093f3 0x2f3a550c00315f9)))) (q (q (q (w 0xc5eb4aa58006 0x2b6e0018c0e9573 0x255a001c003031d 0x14e20c7c4cd096a) (w 0x1b143914add89c2 0x25440c3889895d7 0x157420585da95ef 0x2bf60c3854f0ece)) (q (w 0x2c3e10a820b0c1d 0x1f8a36bc6b90dad 0x258c00a800f0026 0x2c6e36383f09633) (w 0x142a591c5dd0c29 0x9fa593c68f0cf2 0x2d0612e8b2b830e 0x2d9e5be83c10949))) (q (q (w 0xe841d18adb021d 0x35635e80d496df 0x7be0f581ef0639 0x196c0d983bd0b15) (w 0xc7604980ae8367 0x2e3e28a85130f09 0x2c6a5c8c2f517a9 0x2a40518bb186e2)) (q (w 0x119c4d28bb38906 0xb925e1c3a3073a 0x9544514bcb8c7a 0x28762338a1c979f) (w 0x1fac36989cf14dd 0x6ec2c74a6f8fe6 0x2f5634f898697a7 0x173c2e884610c15)))))) (q (q (q (q (q (w 0x1754324868e97af 0x1a442b24bdf8b9e 0x174c2e783f70ac6 0x303e2d28bce8d23) (w 0x74a612cbc11345 0x2f041494c27830e 0x1e143b883aa9853 0x2f8c53487f29857)) (q (w 0x1754326868e94d3 0x6a46144c2f8b9e 0x6a45234c2984ba 0x2f3e2cd8bce9863) (w 0x27ac2b282b917f5 0x173c0f686430b6e 0x5fc1894c358ba6 0x1c643bf81d307a2))) (q (q (w 0x173c60b87f30fe2 0x260c02c844b0ba6 0x1422189c389126a 0x10041fb869117ae) (w 0xab446e450997be 0x1fcc38c81d10352 0x16e449a80590cc6 0xff43f388a30a12)) (q (w 0x2cca284c3f70802 0x16e40bf893500b2 0x173c11d85630ad6 0xff412b87e70ba6) (w 0x1a464c183f70802 0x12bc0738aab0ea9 0xe6c1d088dd168a 0x1dfc0e883cd0352)))) (q (q (q (w 0x198c3f987f10e32 0x16420083fd07ee 0xe241c98963126a 0x1424348836f0626) (w 0x1f9c451823b06ae 0xfdc20083fd04ae 0xc4e61a8983179e 0xc4c32488ff130d)) (q (w 0xc4e4b78c351306 0x1632284c1a903a1 0x26745108c310d2a 0x61c0e686918e1e) (w 0x237446087558352 0x165c11d82ad056e 0xc4e4c588a30626 0x30ba47fc37510dd))) (q (q (w 0x261e0f88987155e 0x1622189c2550625 0x2772555c1a10736 0x2f5c4b149dd8d8e) (w 0x303c4c589350d4a 0xe5a557c6630b22 0xb0c4c1402d805a 0x1646134397955e)) (q (w 0x169c49a887b155f 0xff41fb85910b5e 0x2aac1e74b338802 0x24d4607805903a2) (w 0x2ccc3058bd7088a 0x1f9c45189871182 0x1a944b1825704aa 0x262c16189830d3e))))) (q (q (q (q (w 0xff41fb85d10476 0xc4c4bc85cf0802 0x1fc43bf87f30e32 0x2fec2b14313872e) (w 0x32c24d43978aca 0x1006231860a87ef 0x1f9e2e985d1061d 0x9642e785d10801)) (q (w 0x100618981f103da 0x260c20086b112c5 0x100618988f70fce 0x1f9e47b86a71315) (w 0x1f9c4c149358626 0x100618984010b5a 0x75c2c347e78b62 0x2cce35389829557))) (q (q (w 0x161c5e7c6551316 0x174402687e717af 0x2f7e18988f70ba6 0x174c2e887e71555) (w 0x2f7c1df865b0802 0x1f9c2c443fd87fa 0x2f3c2c247e78ba2 0x174c2e887e703b2)) (q (w 0x766200831311ee 0x16bc5eb81d70801 0x174c2e881d907fa 0x122a0ebc31311ee) (w 0x8142ae41d984f2 0xb144c143fd83fa 0x1aa44b14401926a 0x1d562cb87548ba7)))) (q (q (q (w 0x174430584630ba5 0x7c40f682590b9e 0x7b6200831311ee 0x2e4a200c3750ecd) (w 0x1b5c02d45d38742 0xea406987de80b7 0x7b60f6898a8daf 0x174a3efc2bd1181)) (q (w 0x34436647e78352 0x2aae5848292926b 0x2cc2584c7491442 0x119c4cc8485018a) (w 0x8ec3aa87de9663 0x23720ebc1d712f2 0x228c4c581d70566 0x17040f685b712de))) (q (q (w 0xbdc56241d783da 0x7b62e785d505ce 0x2cca3efc9ff0399 0x262c18988f703ae) (w 0x6f402680e683af 0x28842e940e7837e 0x1a9c47b41bd9336 0xc4e2ce886e837f)) (q (w 0x1832562c3291315 0x17460eb85cf0ba2 0x2cce39e8a151349 0x9ea5c9c4670905) (w 0x7b412e8c311392 0x61c13d41ed830e 0x2f5e02383c0979f 0x23744608ac503d9))))))) (q (q (q (q (q (q (w 0xb0c15982bd11ee 0x16dc451897912de 0x174433285c10b5a 0x17061ba848683db) (w 0x260a451cbd9079d 0x23de4c581ed0d4a 0x2d2a4b7c25f04f5 0x27fc2bd497986ea)) (q (w 0x60c12181d2958b 0x6241be855e97bf 0x6ac1d48364981f 0x1c7c0d386be8357) (w 0x260c4c381be985f 0x7b44c1869f03da 0x30d632e858e930f 0x6fe0f681bf1305))) (q (q (w 0x30e60f68a1d1305 0x9740f6885b1305 0x275242dc9871182 0x1a3c1a086250c56) (w 0x255442d82e706b6 0x140442580ab1872 0x13e44a382ad11ba 0x173c0f981f10baa)) (q (w 0x5d44c388c103ae 0x260c4b181bf17aa 0x18c48441bf83da 0x6fe0df898a83af) (w 0x6fe0df85910ba1 0xf3a0f6c6170af1 0x23dc0df41f180b2 0x7ce06986be837f)))) (q (q (q (w 0x1b5a1a0c6250d1d 0x1cfc0e745cf835e 0x27322e8c1870a9e 0x1cfe53585d586ea) (w 0x212e5c8862114ad 0x1afa42dc0470281 0x60c39148c1815a 0xdc01f81d091bb)) (q (w 0xf418e48f78756 0x266c23388890932 0x24265b086630fd2 0x1dac1f883811695) (w 0xb5616a8728928f 0x1f824aac37b0905 0x79e2e681e70e3a 0x2b5c1b284290bed))) (q (q (w 0x1f74581867f0386 0x2b5a38ec21f0fa6 0x258e2e48b05038a 0xfc20f3c5cb03cd) (w 0x172458d498392aa 0x261e0d4858d110a 0x1f8430d82d504cd 0x86c0d842678cda)) (q (w 0x2bc216ac1cf03a6 0x23524c5c4f109fe 0x73a41ac8350a02 0x16e459149cd807e) (w 0x2c8e34f88fa95af 0x6c25eac50112d1 0x221c0c881d103ba 0x140447d4c3985aa))))) (q (q (q (q (w 0x1f8261dc8ef106e 0x1c1c61c46778cee 0x30e635e86c50e16 0x30f61f8837113b9) (w 0x6a42848887039d 0x30fe36289dd0e0e 0x2612620cbd510a1 0x221c0e84c438a02)) (q (w 0xf243614c45839e 0x1a7c4534c478036 0x27744b183f09893 0x1fa451087eb0426) (w 0x7a43a8436186c2 0x543f241e98606 0x258e00780130ea3 0x22b2625c2a71191))) (q (q (w 0x3c3a84c4d8d4e 0xa9c47147519822 0x16bc23083d8989f 0x2364629c4d118a3) (w 0x31444bf4c5594f2 0x15541b789d91222 0x3ec1ec49d986ea 0x98c3914c5787ba)) (q (w 0x16343f081830be2 0x3166510854f0cfe 0x1b0a62dcc4b1159 0x311c1d081a9147a) (w 0xddc1ce8b1a947b 0x317615688aa988f 0x1f8262fc2b711e9 0x6e42c54c61859e)))) (q (q (q (w 0x2ca600c8b2898c7 0x172e2e685cb0fc1 0x2cc22e6c6a71895 0x120c02783c913ae) (w 0x266c24c87eb139e 0x1a72632c4670fd2 0x31a63388c678bea 0x19c462c4c6b87d6)) (q (w 0xdec2ac89dd07e2 0x120c62281cf14d6 0x316636287070d8e 0xa440d48c6b1879) (w 0x2bc420f8c590346 0x59c27e84ef18ca 0x1a9c47a88ef10b2 0x1f7438c85cd171a))) (q (q (w 0x120c01080930d8e 0xf45b087eb139e 0x2014233899b0932 0x222433187f30fd2) (w 0x2c8a2e6c273143a 0x17362e68b238d4e 0x13a211fc23f0e3d 0x9ac1368293022a)) (q (w 0x7340bf828904b6 0x13a615b85cc84d7 0x31aa2e6c69f1271 0x311462381a30522) (w 0x1c641ba83710742 0x1b1c3ee88050fe6 0x126401e86c50e0e 0x119c33187e91336)))))) (q (q (q (q (q (w 0x1a7c4c24c3d9112 0x31362748c4c98b3 0xc0a632c6a711dd 0x84c2b087f7040a) (w 0x1a9c05587cc98d7 0x19c43f04c6d943a 0xdd41b88c4716de 0xb1a637c0a508ce)) (q (w 0x31c627486610516 0x31366268c6d18c9 0x30e601083751871 0x1a740d484290be9) (w 0xcc413186730526 0x13bc4b14c6583ca 0x29dc26884fd011a 0x31745c688570aaa))) (q (q (w 0x266c45c8343142e 0x258e0df86630fd2 0x134423085b907b1 0x12641e48c3c98db) (w 0x119c33187e91336 0x2cc40278c3e987b 0x22cc1c084d107ca 0x1b1c3b58963187a)) (q (w 0x1fcc38c8b610042 0x126401e87eb139e 0x119c33187e91336 0x31744448093117e) (w 0x287445c8343142e 0x119c24184e9189a 0x258e33187eb139e 0x235a598c2ad11b5)))) (q (q (q (w 0x134453c4c3d855a 0x29e60ba80fd055a 0xb540e98b030cfd 0x1c641bd8a79009e) (w 0x15543e986630fe6 0x273c23381870906 0x19fe34086630fd6 0x30f42808c6d1079)) (q (w 0xe6c1b78c6f14f3 0x273c13b84830156 0x1c2c598867f0fd6 0x2b6c05280ad0d7a) (w 0x266c24c803d013e 0x31423386630fd2 0xe8416a4c3d9112 0xdbc53c8c5d8792))) (q (q (w 0x2ac1cd87f30e32 0x2b435e870b0cfe 0xf404f8adb014a 0x198c3f4899b0932) (w 0x120c44480c508ce 0x198c3f589cf187a 0x19fe5b08a1d08ce 0x74c53cc08b00b5)) (q (w 0x2d840fc8203187b 0xcc4339869c8407 0x10a421582030606 0x1afc3a7842113ba) (w 0x9ec41d842996c2 0x974340818706fe 0x604101827a98e7 0xcd4198871f00ee))))) (q (q (q (q (w 0xf9420389dd1862 0x2b6c3b58c6f0702 0x29405686bf0dbe 0x119c12e85cb16c2) (w 0x9740c0856c8dbf 0x31cc36f848298eb 0x1bfc33f8b8d02ba 0x29456d86bf0eee)) (q (w 0x2d8450e80ab015a 0x1b8c36987190e92 0x28843f589cf0fe6 0x266c24c803d100a) (w 0x222423386630fd2 0x19fe4b18c4d0686 0x31d2639c2ad11a9 0xf1426b4c75830e))) (q (q (w 0x13c0d480fd0852 0xc0c0fc81d3039a 0x31940ae8c7504f6 0x1d3c6398b8d04ba) (w 0x1ddc3ee8a190dfe 0x29456d88430d7e 0x287404f80ab015a 0xd0c4b1867f12c2)) (q (w 0x12043308681189a 0x1d240628b61092a 0x1fcc37186d30e32 0x266c24c803d100a) (w 0x222423386630fd2 0x258e34f88c48cff 0x2382274c67f09d2 0x2c8c34f8c4d855a)))) (q (q (q (w 0x31e6338878498ef 0x31c633f8c7118ed 0x10a463dc3c90905 0x7e40e981cd0352) (w 0x31c41a1815d0606 0x319463a827b0d3e 0x1ddc3ee86ff0e9e 0x2ac0568adb0d7e)) (q (w 0x2e3412e80cb143a 0x19fc2748c5918ee 0x266c4028499007a 0x1c6436986e3139e) (w 0x1fcc3f587e90e92 0x2d8423386631112 0xc0c0fc81cc8853 0x10a2148c3290522))) (q (q (w 0x31b449c44298d4a 0xe84393809889d3 0x1c9c33b467f873a 0xd4233bc39d0cfe) (w 0x744195805b02a6 0x1b1435f8a9d0e3e 0x1d3e5b089ff16c2 0x23f45c6c2ad11c5)) (q (w 0x235c15688f098b3 0x8fe122823e98cb 0x91646d82ad11e9 0x236e4ae85011089) (w 0x15ac2a9831b108d 0x6fc32485dd17a2 0x26441b788db18e3 0x19a433a871f0432)))))))) (q (q (q (q (q (q (q (w 0x2dbc1b887850fc2 0x2ac233839d0742 0x5fc35686630fd2 0x20f263bc2770302) (w 0x159a63ec92d0a02 0x31f463fc5dd0b72 0x25ca640c17f11b6 0x31dc640896709d2)) (q (w 0x29435f839b0156 0xdbc5b0803d015a 0x198c3f589cf0906 0x1d3a274c6ad08ce) (w 0x97c13a8a9d0e36 0x1f7a38dcb610d8a 0x9ec1a582f305d2 0x102c20689dd0e36))) (q (q (w 0x13a462e86c307ca 0x1fcc36987190ebe 0xf435e870b01aa 0x120c5b080a5015a) (w 0x119c33187eb139e 0x2584621884889d3 0x13a635680ab09d2 0xd441b0813309bd)) (q (w 0x16c0d88153074e 0x176c0e981cd03ba 0x97c13a855d153a 0x1c643af861b0c3e) (w 0x1f4c36280d50fe6 0x2d8401e86bd0e16 0x1fac1098187160a 0x1084110808a82a7)))) (q (q (q (w 0x2bf4036871f00b6 0xbcc17481d3039a 0x54c13d834b069a 0x61c1ba837b160a) (w 0x1c6405586ad09d2 0x84c3f986e30da6 0x1b6c56d87d30eee 0x2b4052803d0d7e)) (q (w 0x266c24c848316c2 0x1fac4e788890fd2 0x1ad20a9c4670cc6 0xdc43c287e10cda) (w 0x9dc233839d16de 0xd363e688ee84eb 0x10a450e815318b1 0x86c02d81ce82a7))) (q (q (w 0x2d8435f871f047e 0xd86177896e8437 0x482274c05b05a9 0x7fc38dc3510266) (w 0x53c0c8888705f2 0xbe417589fe8e9f 0x16c045813506a2 0x53c5b081d3039a)) (q (w 0x2a740818120826b 0x10344ee81350696 0x317436183e5080e 0x1c2c38381e70e9e) (w 0x1af43628009029e 0x120c010831d01aa 0x2874049815316c2 0x1b8c37a87190ebe))))) (q (q (q (q (w 0xf43f589cf0fe6 0x198c3f4899b0932 0x1c7a09ac88908ce 0x742191c3230656) (w 0x4e403a822100b6 0xd4417581190e3e 0x2d8435f8323029e 0x9240818b3680eb)) (q (w 0xdec03a834b153a 0x1b6c0f3848314d6 0x1afc3628009029e 0x7c0c1831d01aa) (w 0x2874049815316c2 0x1bd437c87190ebe 0xf43f589cf0fe6 0x198c3f4899b0932))) (q (q (w 0x4e609a888908ce 0x16c17c80670e35 0x24c5b081d300ea 0x1c742744067829e) (w 0x1af438580670492 0xdec18e80d50d8e 0x2c142418a6b0042 0x126401e81350272)) (q (w 0x273c109899b1442 0x1d7c38c86f90dea 0x1fcc3f587e90126 0x119c35686631112) (w 0x54c50e842916c2 0x23c463688e880cf 0x31b446b407591de 0x1d415688d5119e)))) (q (q (q (w 0x1ad4343866d1786 0x2d8436388130736 0x4d6233848306de 0x4e61d083c91871) (w 0x6440fe82010269 0x1b14004870703ce 0x24c5b0801f063a 0xf43f587fd139e)) (q (w 0x198c3f4899b0932 0x1ad2100c88908ce 0x84110c6c71026 0xf43f589cf0906) (w 0x1fa44cd849916c2 0x222404984670cc6 0xc04178871e85d7 0x53404581310242))) (q (q (w 0x74c0e6805b034a 0x1a1a045cb610d7e 0x4d2098c66f05e2 0x2d8435f871f0602) (w 0x77410d41358262 0xbac0458131026a 0x101c205840d13ba 0x2436181e707ca)) (q (w 0x8409c831d01aa 0x24c5b082010906 0x1fcc37186f50e32 0xf43f587fd139e) (w 0x198c3f4899b0932 0x3142045c88908ce 0x23bc47488f313ae 0x29dc62988bc826b)))))) (q (q (q (q (q (w 0x235209cc36f1172 0xdbc09c82a318aa 0xfc20d2c36f026a 0x6941d3854f04ce) (w 0x2440981e70d6a 0x841bd86c70d8a 0x22c2aa848314d6 0x266c24c839b007a)) (q (w 0x1fac3f48093139e 0x2d8423386631112 0x19c0a98a1d0852 0x21e043824a80cf) (w 0x29e40e8408b889a 0x27fc10d81cc82a7 0x2d840a941a596c2 0xfc438681b082a7))) (q (q (w 0x1c7a0d8c39d0742 0xba40f3c1cd0346 0x97413d834b05e6 0x68c4f3822a8403) (w 0x19d40018a9d064a 0x120c3f08371188e 0xe842f989a516de 0x1fac4e78749073a)) (q (w 0x1b1423387e90b96 0x198c3f986c70fba 0x99e0c0818704ba 0x220a151c1a91549) (w 0xbc64ee82eb87ca 0x60413384850546 0x1c643a48201030e 0x1fac4e787f30da6)))) (q (q (q (w 0x198c3f4825d0b96 0x1e02100c6bf08ce 0xb3c38f4267859e 0x9ec3f081a303f2) (w 0x9d404c81cf03a6 0x26942418a6b0792 0x1fcc36987190742 0x9742e587eb139e)) (q (w 0x1afc23386630fd2 0x80436388130d8a 0x1a342b5427596c2 0x2d8411043018c92) (w 0x15e41138002863b 0xc7434386170cde 0x102c4ee81a91862 0x9e424186c307ca))) (q (q (w 0x1ff43a481870302 0x1fa412e85cb1442 0x273c13a84850402 0x34c33187f30fd6) (w 0xc762338b610196 0xbf43f081a50131 0x172c110868305de 0x6965b086c504ba)) (q (w 0x1ad4177821b03cd 0x2774210842b0406 0xc7413d81a506fe 0x9d424280ab02ba) (w 0x1ddc40986ff0402 0x32c5b086c70d7e 0x1b4c38c80d301a2 0x1fac4e787f30dc6))))) (q (q (q (q (w 0x1fa412e85cb1442 0x27b20d2c4670cc6 0x79a100c0ad030a 0x9ec17982e9153a) (w 0x71452341e784ba 0x22e036808a8443 0x86a112c22500ed 0x30f213ac1f90596)) (q (w 0x724043431d96c2 0x8040d24087863a 0x69633187f30da6 0x25fc5e885530601) (w 0x1f8433489751322 0xdbc1e481d1051e 0x119c0bf88870906 0x273c3f987190fd2))) (q (q (w 0x26438386630fd6 0xe8406980cb0d8a 0xcae63d81d28647 0xa3c09082d70fc1) (w 0xf241b881cf00d6 0xd2c124834f0906 0x1bb436d86f501a2 0xe8436280990d7e)) (q (w 0x287448483230656 0x266c24c8429034a 0x1fcc38c87eb139e 0x198c3f480cb01a6) (w 0x119c5b080671112 0x10a436388130d6a 0x19c44480cb01a6 0x90c35a434b96c2)))) (q (q (q (w 0x1c64191832b0696 0x6943f589cf0fe6 0x34c36388130852 0x126444480cb16c2) (w 0x19c33187e91336 0x19b45e1432388ce 0x311414785cb0fc2 0x26419184830792)) (q (w 0x1fac4e787f30e32 0x10a40d28a1d1212 0x2d8406586c50e0e 0x12641d0888901a6) (w 0x19c33187e91336 0x1fac4e78a6b08ce 0xbc2191c4670cc6 0x119c0c881cd0352))) (q (q (w 0x34c06586c50e0e 0x16c0ab812085e3 0xf941f38c3f0212 0x34423384830d86) (w 0x273c3f986f50e32 0x1afc37686630fd6 0x1ad45b080d30196 0x1b1c40981fd03fe)) (q (w 0xbc40f080cb01a6 0x119c4cd84991212 0x1fcc38c87eb139e 0x2d8444486630fd2) (w 0xfac3c087e08213 0x6a414789dd0132 0xbc40f08109039a 0x1fac4e787f30e32))))))) (q (q (q (q (q (q (w 0x198c3f4899b0932 0x32c36286c708ce 0x42644480d316c2 0x30fa0ffc2490d69) (w 0x4240ff805b05d6 0x1fac4e787f30e32 0x266c24c81a5143a 0x10a423386630fd2)) (q (w 0x2d8406586c71026 0xc8c033888901a6 0x1a1c2fb81ec8213 0x7340c881fd03ba) (w 0x4c40d4805b047e 0xfa420589dd187e 0x42424186c307ca 0x1ff44e787f30e32))) (q (q (w 0x28744848a210fd6 0x1fa44cd8499034a 0x1afc21484670cc6 0x1b1438386c70fba) (w 0x22240698b610196 0xd42084c32300ce 0xa3439481318232 0x1ad415181570c36)) (q (w 0x255402d818307e2 0x16342848a690b92 0x204c51089dd0352 0x27620f6cb610d8e) (w 0x119c24c83a70736 0x4240f681ff92d2 0x32c06987490646 0x1fcc3af87190906)))) (q (q (q (w 0x12640d28a1d1212 0x10a444487e91336 0x19c33187eb139e 0x17dc2c641ed88ce) (w 0xa3636387dd13ba 0xa4c0e181ff0ac1 0xfb45818a9d04c6 0xd2411e828d07ca)) (q (w 0x1fac10987f30e92 0x1fa44cd84991442 0x1f4c36284670cc6 0x1b1c0f681090646) (w 0x22240658b6101a6 0x1f820e1c42900ce 0x7fe14981ed85a6 0x204c21481c30d69))) (q (q (w 0x32c5b080d30d8e 0x1a1a0e1c0671112 0x29a433685591692 0x28844ee81a9130e) (w 0x4e211ec99b0932 0x4d61d38135056e 0x1ff43f98749047a 0x1fa44cd84990736)) (q (w 0x2d8444480d30196 0x120c1b78b110aaa 0x198c3f589cf1212 0x87c146413988ce) (w 0xdbc09c813513ba 0x15540e186ad0906 0x1fac4e783230212 0x69450e839b1442))))) (q (q (q (q (w 0x198c3f4899b0932 0x34c065842908ce 0x19e5b080671112 0x482084c15f0241) (w 0x98c165829305a2 0x6a402d8083047e 0xf9420689dd187e 0x4d65b086bf0d86)) (q (w 0x287403380210905 0x119c33187eb139e 0x9840f2867680cf 0xdc42338c470362) (w 0x311a09ccb61048a 0x4e412e80cb0b96 0xdc401e8b6108ce 0x23ec63888f08273))) (q (q (w 0x235c63888e0834b 0x68c0d2c1a5055a 0x19a433a871f0432 0x2dbc13b86bf0fc2) (w 0x4e41f784850126 0x7440e9817f0302 0x2d841b783770792 0x273c52b87f30e32)) (q (w 0x222424c803d0fd6 0x198c3f4899b1326 0x273c24186b108ce 0x4e623386630fd6) (w 0x172c47a825d1661 0x19a410c81a48363 0x9dc0aa87e10496 0xb5406a817f0302)))) (q (q (q (w 0x24c35e872d0e16 0x19d411f41a596c2 0x97406887e102b6 0x1afc2a086fd034a) (w 0xf1c1b88c470d7a 0x2b45b7836f0792 0x6c424284830126 0x1c645b081390d62)) (q (w 0x295c3f887af0fe6 0x126401e87eb139e 0x1fa44cd89931112 0x4e635584670cc6) (w 0x20f20d2cc7f11d1 0x6c663f8bd1062e 0x2b9a0e1cc65034a 0x19a40e18b39055a))) (q (q (w 0x15cc0bf82770fc2 0x55402d81d103a6 0x1fa45b080d50256 0x273c52b87f30e32) (w 0xf423386630fd6 0x55635880ad0126 0x26444ba8c7f1275 0x6a40e681c382fe)) (q (w 0xdbc3f9871902aa 0x101c2a083e513ba 0x126401e80ad0d86 0x24c09c87e91336) (w 0x120c5b08889090a 0x1ebc23387eb139e 0x10a403386630fe2 0x87e3588c5882ab)))))) (q (q (q (w 0x56c04181c3039d 0x55410f80d10352 0x101c4ee85410d62 0x1afc36186ff07ca) (w 0x120c04980ad06de 0x1fcc38c8b61090a 0x273c52b87f10f5e 0x266c24c803d0fd6)) (q (w 0x222423386630fd2 0x1aac21480670272 0xadc47e408380ce 0x1ac42148139918e) (w 0x2bd2041c0670106 0x2644428850709ea 0x9741bf89dd083e 0x295c510842918b2))) (q (q (w 0x2b405286b116c2 0x1264444803d090a 0x1fcc38c87e91336 0x273c0338a6b030e) (w 0x20c23386630fd6 0x231a041c0670d56 0x1ac409c4155856e 0x19e21480670106)) (q (w 0x20e4b085011091 0x56e1b883a3188d 0xfc424e80cf15b5 0x294233837102b6) (w 0x19f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,28317776298909169624835092882556359134184931999748),(3,9187586568371679535305),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(18,130868728892618215167950853),(19,515044718053547161499015979150),(22,1026932878649893001),(32,999917878961578119),(33,616564870247980526487073112232),(34,8523409192380991725769),(36,1121530463204942039),(45,21763099804354644795244548),(51,50779349004306307181355049),(55,8302034751047723458720),(57,389300641935207681905832873525591345864708),(58,59849060059347148771754048),(65,139095402348572),(67,1024599754348577035660568129026248279632649577787727660237836303515652),(69,138237650393957466589269791549364583468348849769278822131506937860),(70,8302007724501753921695),(72,41875671944170399535920279178701938843),(76,222108194734179),(87,19949194611137382822494212),(88,7969898756287098962068),(96,972894631594852533),(97,4381525419301992269962623283429508),(103,3813571723627890767800320986483685151341797397),(106,19949268407121976427069444),(115,69521204589672049623236775),(116,963870386419851397),(130,302084875858032722286481743892),(132,47857968290288241068588714815515656204),(133,63475173286816934754680979),(135,224307217989731),(148,6383316631413488566420),(152,792301272474824569175759085589),(154,127541469110297126468445618579723263912576349190877269193780150276),(156,8456241204),(159,554661822473859659052858130574),(169,221518342828355277054247029325927264733150741308424196),(170,12953042996),(173,2150158273491421285300415744196626),(187,216060880781411),(188,125908377215123),(189,127008023060627),(190,1031448024021803144),(199,119311306784854),(200,10773348927599370608644),(210,76473007582222145362133056),(213,108203325431501441642864647),(214,11437445232199360462895),(216,626473226191619930822193774620),(217,8560329705974398263431),(222,124825428261900238379884582),(223,235),(235,1013428676904665257),(236,12544168813478311010341),(239,20737630312),(241,1139548160047718557),(243,549962107977742960760864975076935606804516),(244,307041168638452088749129302044),(246,15237452002731777024050),(247,864795044384989340),(248,99135754491495030974652433),(249,119989097627488584571437060),(255,1022632167816675406883517251622),(256,11363577185613537157125),(257,221518342828355277054510710555201892733420410266238980),(260,130870204740245898366582796),(263,76171108339870595209101516),(265,3416421),(269,3300654586387531125167019565098061517612433412),(272,93694038664126020339408905),(274,9961593115210722435078),(277,130870278536229392593764366),(282,609136625549358428175966994566),(287,14610298719827592028177),(307,15053110685878018850877),(309,127541468865184651849328305377825797086828668039183748405037178918),(312,257517220870620737397615394824),(314,231996578839532597832327086958608307919112416952107012),(320,169880251416596),(328,28867958020458762706045726030857752341798705135639),(333,128150822743997068924469279),(337,3456759802610970310560007358970268706838462468),(358,886458763938104537795170590758),(363,1270082716897075218),(364,124826092160020613624643610),(366,4503234731599910820776388678795406),(368,118211795779765),(369,9076897086833086128283),(373,56494218272293882338180800522347397124),(384,9335083949869669785764),(386,1491011),(387,1053948428361777309),(391,1121527164670107874),(393,31133566489239492303028265),(397,1139539361270186141),(398,221518342828355277054247029325322801823343426721071108),(412,96114251792847536963043358),(413,1053948428495978655),(415,549703412597448901392638066830),(416,1139548161256030396),(418,127008694149255),(422,1139516265283977244),(430,123709958062225),(432,1387177408666705956),(434,13208413748962578186278),(435,108311694327940),(436,109411205955716),(437,116008275722372),(438,124804368744580),(441,107599010100150317097787465),(447,59488956659663841706005026728650768388),(448,11953940561512800755716),(458,954875284611965060),(459,604186074354943536044875022504),(460,1026937276964839556),(469,12027736546106405347334),(470,12027736550504854511622),(477,8191327264457945694343),(479,963883583378350214),(480,1035941177416278150),(481,1035945575865442438),(504,15053020595190753755202),(506,112709740839044),(507,12617996332616565317651),(508,113809252466820),(510,13134550210374361653293),(511,120406322233476),(512,881444743842984925567394422825),(513,139103590383803),(526,28412966863738020437475350),(530,13208337187768711651407),(547,31060567259791251540050830394205915729809016954901),(559,8634089656273022886021),(568,11363649242107861958661),(575,981902380739747986),(594,999917878962077846),(597,1013428127551529110),(601,136904768676053),(612,9187586568371679437001),(622,8523368657784919367830),(623,15385134048311459332122),(644,89464348038150891925479432),(667,8560320698775009566884),(680,125909182521477),(685,1031442526463713481),(691,1062977070777794724),(694,28318010464902690997973752619012672195767316824068),(699,108202919607636519910301769),(703,1062976519612530855),(704,26296424243129542303277076),(708,1071984270166769830),(710,13208364209366676987945),(736,12544240880419607224340),(741,227056332455986),(742,1135017065783959624),(743,108211478896886720403791879),(744,589428548463732511108972005697780283940902),(745,886468435123296017398301794342),(746,107598235323379625314820132),(748,4464580473187864035364),(749,1639378441399271468),(757,76171108339870595208839340),(762,1648378493358686254),(763,1648386740299874350),(768,131407076245678),(785,31435797944143150066507784),(827,309054800931627886981807926290764667498806395760230450),(831,2150183035919168982243682177048642),(840,89767428043307229095829545),(860,1751936540138848260),(861,1121531005711491109),(862,1769950938648330244),(863,1787965337157812228),(864,886396201694677381888801579044),(865,247610980104290664207699984388),(866,1823994134176776196),(867,1842008532686258180),(868,7748447747163028619411),(869,229253879316500),(870,31133308234815862091358230),(871,3514653),(872,1769972931565568044),(873,3547445),(874,1860016886029533206),(875,886468435123296013547863326727),(879,11402729789550080222226711582726339132826497685977203781028743831500267526),(881,3547409),(882,846850122625723134857041223688),(883,8781695141208258961583),(884,160950945671151468505186172948),(888,3481959),(889,139104663568468),(890,3547421),(891,3514655),(897,3219749),(898,3252517),(900,3350821),(905,2892073),(906,3481897),(908,3547433),(911,1783483730447679532),(912,1535760461839237140),(913,1819512527466643500),(914,2555846082366163931527589801771038),(915,14942340130748496445506),(919,8634107674520226177159),(920,1035953266741813289),(921,881506399244266231986032812052),(923,3416373),(924,3121461),(927,107606942200102011332534308),(928,123709353345052),(932,3547447),(933,5132053815798227560794701598097565),(936,4746640986166338136201148935602228),(937,3350847),(938,38387195256937462955900969),(941,10957658747848140128288),(943,3547457),(944,3187015),(946,5132068673496697549942326563209236),(947,107598235332395619655786537),(948,3318085),(950,3219821),(952,3252551),(953,3285319),(954,3318087),(956,2810185),(958,3481929),(959,3514697),(960,15053110685878018850874),(961,869299194305052829),(962,14610298737421724516418),(963,80273342496875),(964,756685010740740136),(967,12581143384562709635110),(969,32644834507272616415928356),(971,3726665689088762912790),(974,2109625640725028670359478737354774),(976,1026900988382969956),(977,900800198816596040),(980,954843394345042004),(982,108202919607636520111628361),(983,3514721),(984,864771401797632064),(985,1134987379439861884),(986,80273342496894),(987,963850593599782998),(989,15385052987366054699085),(990,3481957),(993,31133566412661804285370376),(995,1013431976446255264),(996,128150748948012475185659933),(999,819735405523927094),(1004,1035908187637710950),(1008,1860053722890649650),(1009,1008886589873487968),(1010,810728206269186100),(1011,7261949420530040974526888299388969),(1014,74357940935341590908985522),(1015,8634058124478226407589),(1018,107598382910851808959569961),(1019,126034354072493372836585513),(1020,1035937876733272169),(1021,1134992872366907445),(1022,3416445),(1023,1026930674324283433),(1024,136903425425460),(1026,3383679),(1027,51177427936563469212387987541813526534),(1034,9335097462319832539309),(1038,9076798003793396162710),(1039,8449581680390435315848),(1042,215421516141055859897210675204),(1047,1878056575655624777),(1050,1139510767725756444),(1052,129757943029936),(1053,544991085953957961),(1061,12545173125541331902493),(1065,1040449725517078678),(1069,67102725513416617487417479),(1070,711649014467035166),(1071,117658348167263),(1078,1002839641639843438053548269609),(1079,257522661737848336671320866857),(1080,15237433991081509568534),(1081,257522057164172478927826354196),(1082,1117012568181407864),(1083,125359358943332),(1084,1062977070844739758),(1085,1026940575633997924),(1086,118207634505854),(1087,756674014751826021),(1088,12618036865013211799574),(1090,1396163716931960851),(1091,10773348927599706152964),(1092,4464580491881843695638),(1097,981897982155661433),(1105,4464580484184322654216),(1111,1062977069301235887),(1112,11437373174605322534943),(1120,119989023840511190087385094),(1125,70126147096801536703266948),(1126,8560329705973257527462),(1133,1139536056761974812),(1134,122105418945716624359235621),(1139,1544768760739938326),(1147,6612798422729536300421297610293289),(1151,31435871794170939535073321),(1152,11437553330685045284895),(1154,16912425057),(1155,1139538264443338948),(1158,123153691910240),(1159,9335079445721360408708),(1160,1026930674659663941),(1161,8560262142083443769513),(1162,100059920719903),(1163,11437553313092523515926),(1164,1026930674659958889),(1165,16912425025),(1167,1116972980930379896),(1169,1135030259923492960),(1171,262468981064678267941168398340),(1178,31133308234815862091358239),(1187,67797524066769465696327101235549716484),(1194,1531279404348096589),(1201,1135006070667681844),(1212,1531279404750774345),(1217,8276064949556856459018673599397954),(1219,32704555890997843541900107150508521062232009785348),(1221,1013423178742210624),(1225,12618036868861838114889),(1226,12618036870511105556559),(1227,1139547059461750812),(1228,1540282755446382614),(1229,3383639),(1230,3383607),(1231,103374594981762692249214998),(1232,1396149973036736534),(1233,11437373172956055117855),(1234,186922815889428),(1235,8781695141207319584934),(1236,12617964806318856790047),(1237,73752444949314405024301189),(1238,8053588008),(1239,1067452076055625780),(1240,12147228712),(1241,119305065365576),(1242,136903761068104),(1243,119305065463880),(1244,11400380605617169367072),(1245,16710631464),(1246,106113677393950),(1247,1139547611433074904),(1248,1121531562716569813),(1249,12147687464),(1250,1121530463137759433),(1251,119303454769224),(1252,2548021),(1253,11437553330685045162015),(1254,89464347894028006462652423),(1255,3416405),(1256,9335151507164830122180),(1257,4295409704),(1258,1108009217821393055),(1259,977386678698704960),(1261,8053489704),(1262,252563344724350999821138575364),(1263,8412724170455587283040),(1264,869283249371987996),(1265,85766202261532),(1266,86865713889310),(1268,8191070527389791600782),(1269,9187541525778134745284),(1270,1387138925356941332),(1271,136905774579798),(1272,136905640345652),(1273,4295393320),(1274,99515802566740),(1275,81922072674356),(1276,262470492037476332793191841836),(1277,139104663568436),(1278,136347831435361),(1280,7969709598504874213511),(1281,8560262140434176327816),(1282,7181090856),(1283,11342381110),(1284,2793781),(1285,1535756613347213332),(1286,25692699239112873404039188),(1287,12581165904211053658180),(1288,257522057164249056065618214932),(1289,8302007728900270194847),(1290,3514709),(1291,810736450055700532),(1292,88521222914112),(1293,88521222914078),(1294,544992735355641876),(1295,8302007728899599098006),(1296,3383655),(1297,13171443699621292458022),(1298,1139541563179573456),(1299,131407076188334),(1300,70730462455180858096132256),(1301,118207634505758),(1302,16710549556),(1303,136903425425462),(1304,11437553318590417354790),(1305,1387154318989631508),(1306,1121530463204991192),(1307,9261373529272213880982),(1308,851279296895164548),(1309,1139539361270243502),(1310,27038940069584979865303311522569000223425096204294),(1311,1387141674270367780),(1312,2150183033198643116711202311913476),(1313,12618144956902162448454),(1314,2793801),(1315,1396149973036736550),(1316,2576128491667288936085707345477676),(1317,75566866777478066511241399),(1318,386578382675346380550001040468561434411025),(1319,3514711),(1320,2810167),(1321,89464348029142593159110694),(1322,11437553318590417379366),(1323,1531270608053510173),(1324,130857454403665),(1325,107598124629397786098835497),(1326,8412616123095850721344),(1327,9003056068993060806852),(1328,1540282755446382662),(1329,100067437764742),(1330,1031442526463664276),(1331,38386973832974677473402909),(1333,1531279404348096585),(1334,25692699239116721896177684),(1335,1697903792319922196),(1336,130857723297873),(1337,67102393593621030745907350),(1338,74357940935341591244529842),(1339,8412616116498780954676),(1341,2941237),(1342,864783495955488808),(1343,26297162157928486757777430),(1344,1135012667737473121),(1345,11437373174605322436639),(1346,136901345394752),(1347,92365486825512),(1348,1396146124611698710),(1349,8560320698775009263749),(1350,1121524414547656776),(1351,1121531563521933513),(1352,136905708339413),(1353,1396198901304148006),(1354,15975159621249294188566),(1355,11437274089915827929119),(1356,1139548161053663293),(1357,9002984003701568995476),(1358,14905446628855839596585),(1359,7748766872050519959116362566647870),(1360,32038895664264827462058000),(1361,1121523316177813670),(1362,3456759802610970310560007358970267057571020804),(1363,74357239914028594649227462),(1364,9076811514592278274246),(1365,886458763716739087169086742566),(1366,423386199433068564),(1367,732891939054826197901231071249),(1368,226505100247060),(1369,1013428677844263072),(1370,13208337187767704928294),(1371,8560302678878136598664),(1372,2576128490155799620174094440783916),(1373,3800421139085892173844),(1374,1135024764445753439),(1375,75564874335441879278280861),(1376,1035937873579024425),(1377,999917878962151559),(1378,3991977687542609296293890848450006720660520964),(1379,1135023662853726292),(1380,9076843046387410083975),(1381,13208332683068834390054),(1382,8338896686504523645000),(1383,1040457422433992870),(1384,99135754491495030840434705),(1385,100063947726902),(1386,2109625640725028683870277619466262),(1387,1139536613766406320),(1388,74357940935336641697374386),(1389,15089819494550180372486),(1390,123160269275294),(1391,1396149973036482579),(1392,9003056068993060806857),(1393,1139539361538744494),(1394,9076870068535266418886),(1395,9297978755151536250903),(1396,9261364533069014925476),(1397,262463237744553761983627837444),(1398,108202698242201285109932073),(1399,9150589481488032718968),(1400,981897982156210240),(1401,11437229051169969717255),(1402,119860593524862),(1403,8412679160296561352741),(1404,7969961827575153287318),(1405,196268530483268),(1407,1396185707433091110),(1408,8523395679932775022793),(1409,1639378441399271473),(1410,1603340298196131876),(1411,1139542110049312935),(1412,1072180899449401205105204060198),(1413,1396146124343336982),(1414,11437229051170506792998),(1415,1071984268623061157),(1417,13208337187768711176199),(1418,76473560971027511392895124),(1419,4464580495730872451108),(1420,1008926177124515936),(1421,262470492037476332790507159556),(1422,28992020584),(1423,13134568226422474448964),(1424,1067469673342738564),(1425,138551351042169),(1426,108312969494662),(1427,626471413061271037147977580700),(1428,10920940888539839766533),(1429,11363649242107862130708),(1430,1040449725718405270),(1431,105561237233728),(1433,169880385658900),(1434,128655813984433),(1436,138551350992993),(1437,106114751381520),(1438,1040449725315408017),(1439,70730204196258027646017668),(1440,11363649243207575085076),(1441,9076843046387410460847),(1442,981902380337037398),(1443,1116998269093740641),(1445,186923084324932),(1446,9335169507268010156152),(1447,1139547058992291960),(1448,136347495702593),(1449,13208332683068297371689),(1450,1040453574143418569),(1451,8523368657784785150088),(1452,1117012568382709880),(1453,1135043454063018081),(1454,109957672927297),(1455,604183655912936430039030988932),(1456,67),(1457,100062068219958),(1458,105561505669184),(1459,549710667369995835210221011076),(1460,40546200519853740955700543665076764820),(1461,2941239),(1462,9334980354983343661120),(1463,2028486098790218399601680219283477),(1464,1121523315305422983),(1465,8560262142083443769477),(1466,574473094970082798742581878982),(1467,1396198901773951014),(1468,767589927709886204974876516390),(1469,1121531563521802441),(1470,8523395679932774531204),(1471,11437445226701466550279),(1472,9187451443338951557268),(1473,1932090974889607188),(1474,1044961021591658672),(1475,9076798002144061571255),(1476,950370032092782724),(1477,4990042280206309504225034221305990),(1478,12953042998),(1479,119687567288493311217205314),(1480,11363577191111095369757),(1481,186922815889476),(1482,9003056068993060610221),(1483,3468379745757912358932),(1484,28412966877248819520856093),(1485,9003074085041173471396),(1486,1121526065091354820),(1487,9076770979996407218326),(1488,130857722839121),(1489,136905171460325),(1490,37480722203628425615786021),(1491,1062977070509400240),(1492,267426484283635822124312592404),(1493,1531279404348022804),(1494,1013431976446206112),(1495,1013431976379097248),(1496,17614096571487847391846150224063021060),(1497,462801633109047799366691617327194348625926),(1498,1387141674270367764),(1499,9003056068993060544676),(1500,25692699203084076385017876),(1501,3136315820688974168093),(1502,1013431976446263489),(1503,586853704731496090487578239174),(1504,20871848040),(1506,74357719601440902302261449),(1507,68009715161149554038136982),(1508,11437553318590417354774),(1509,9224394458436411547802),(1510,981901280825409620),(1511,11363649245956354228265),(1512,139105000005820),(1513,4990062091780815668180820811907206),(1514,139098758037600),(1515,1035941177416278159),(1516,22079807592),(1517,11363757329598631878676),(1518,8523368657784919343254),(1519,89464348029149190027550728),(1520,1067452079008948356),(1521,206716307021865),(1522,8449581680390569533588),(1523,9335178535360133603501),(1524,116561655931012),(1525,116561655931045),(1526,604186074354943536047022735557),(1527,8302034751047723122833),(1528,2924853),(1529,9076770979996205965462),(1530,36875853429412795251048468),(1531,73753182904656193365115080),(1532,9002984002601856114836),(1533,887308094182588581),(1534,15385134050509878386741),(1535,1121531563521925336),(1536,136905574113496),(1537,1121530463137865944),(1538,1121531563521908952),(1539,9076798002144061571207),(1540,232751467765222564116929134614),(1541,1139547610493419735),(1542,708130114626322905633826979857),(1543,107598235323386772274356229),(1544,8634089656273023344775),(1545,626473226745202418463415222453),(1546,1013431976379072695),(1547,206716306792489),(1548,70126220906298579530875015),(1549,1139540463332106397),(1550,13909236889828251287559),(1551,11474298200046774444063),(1552,28412966877252667945951263),(1553,9076770979996205891767),(1554,36573843357957120254713887),(1555,89464348029142593159110664),(1556,36573843430014714292641833),(1557,2150187984958800258232302042628102),(1558,206716307038249),(1559,17613609726801645310645872814238875652),(1560,11437445230550093045801),(1561,1013406682913554568),(1562,8781690634857772146854),(1563,574474002033395896488501248134),(1565,864759304619032604),(1568,139096677416988),(1570,6004316231099598000573751083728900),(1572,1134999473597915176),(1573,105565263495222),(1574,138551418126390),(1575,12147736630),(1576,8523409190730717511876),(1579,1044949476249747652),(1580,8456241206),(1581,105557411676212),(1583,12147580992),(1584,15237452002731642806322),(1585,74357498236005667501957255),(1587,7748786679091591238046381851000878),(1588,7748786679090853332252987182530606),(1589,4650135511410566546577432805108820656108371996),(1590,1031448023216472260),(1591,37726427255218218923819748748294928732881879736326),(1593,123158255108150),(1594,3456788386828252150479121295447848218536230916),(1596,119688342168844044039979074),(1598,1139520663330553884),(1599,1139536613296603300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2723172,get4 s2723172 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2723172 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33a0e1c4d11759 0x25a2067c5230a3e 0x2144280821f8d62 0x8f650e80ab1322) (w 0x2732122c1671059 0xd40e74277806e 0x9de13b849d0076 0x912146c1c318f9)) (q (w 0x315a146c28d02da 0xe6c27a8b1908a2 0x5fc13b80d5093a 0x210c49685b918fe) (w 0xdc45b0828d12ba 0xa361b78467080a 0x23ea11ec6a70479 0x2c4c42342cb989a))) (q (q (w 0x15ac2a685531836 0x2b6c24e827702fe 0x17741f88a4102b6 0x236c1a680830c92) (w 0x2b40558b6108ce 0x120c146836f014a 0x29405680ab08ce 0x147429084850596)) (q (w 0x119c62c85170a4a 0x20e510899b0a22 0x260a146c23d18b1 0x2b6c146851d0a42) (w 0x61c5828277090a 0x2d84233823d0106 0x273c3f9871900ce 0x1fa44cd87eb0426)))) (q (q (q (w 0xbec14140838cc6 0x8841e7423d8302 0x109c21182eb0642 0x136c3d585270f02) (w 0xa8c08787e10d4e 0x1d2445881e70302 0x1dfc3f589cf0e32 0x2b6c3f485cb0fe2)) (q (w 0x287405286bf0d8a 0x2d84233825d183a 0x198c3f986d30402 0xa5c0d489dc8443) (w 0x148c067849d051b 0x29412e846701a2 0x15f411385f6819f 0x264165c1a91862))) (q (q (w 0x136c4a387e116de 0x172c51083eb07ce 0xb463ee846704ba 0x43c3f082d30f01) (w 0x9745108a470afa 0x9ec13387e085a7 0xb4c0d481c5021e 0x108c21682eb079e)) (q (w 0x1eac12e8527084e 0x2943628adb05a2 0x119c12e85cb019e 0x19cc16c42679336) (w 0x60413c856d0662 0x1a6c2be42d384ba 0x80a16ac1a91862 0xb3c18181dd00ee))))) (q (q (q (q (w 0x9ec16a810f0fc2 0xfc41b8840705a6 0x1b7c28e8521020e 0x266c067815d04ce) (w 0x119c12e85cb1442 0x1d3437d8adb0156 0x1b7400486ef0d72 0x120c5b080a50d7a)) (q (w 0x1b8c38c87490442 0x1fc43bf87eb139e 0x8040338a1d0fd2 0x97460e87f30da6) (w 0x41e04184670cc6 0x23c20eec4970519 0x6c44ba41a5834a 0x9ec0bf8991034a))) (q (q (w 0x1f843348781059e 0x774165825d021e 0x120c1b783710d62 0x145428b8513171e) (w 0x2b6c35f87dd020e 0x2d8450e80ab014a 0x1fac4e7874900ce 0x1fcc36982011442)) (q (w 0x97460e87e90b96 0x41e04184670cc6 0x1b418e81c90115 0x1cac36c844d0406) (w 0x257a045cb610d72 0x88642381b18a02 0x61c0d180770115 0xdd41bd86bd0dba)))) (q (q (q (w 0x2d8435c86fb02ba 0x61c13a8a528117 0x99c3c5808a84cf 0x119c12e85cb06ea) (w 0x80c03680868117 0x68c0458423085e 0xdec067815d04ce 0x9742e5899b06ea)) (q (w 0x2b6c055818708ce 0x1ae439586fb0db2 0x119c2418b61014a 0x1b44aa8b8e80db) (w 0x29436286bf03ce 0x41c0c389ed04f6 0x97410085cb183a 0x19c5b084670106))) (q (q (w 0x1b4c38c87490fd2 0x1fac4e787f30dc6 0x28640e1406d8cc6 0x20e41b88ef11d2) (w 0x1b434f86ad18b1 0xe8c02983cc810f 0x41e0d4857c8117 0x1b144e7874905a1)) (q (w 0x1fcc3698201014a 0x307450e8adb0d3e 0x1fac23387e904ba 0x1aac293415d8cc6) (w 0xc1c1ad41e78f56 0x6fc4288b3b137a 0xc1158219063e 0x9ec0c081cb038a)))))) (q (q (q (q (q (w 0x974369874916c2 0x72e216842f0a2a 0x68c523821d0399 0x72c13c82fd0e46) (w 0x43c16387e10cde 0xe041e7810700b2 0xf942138423085a 0x120c067815d03ce)) (q (w 0x2b6c362876b0d3e 0x2d843308a1d014a 0x1c643a4827300ce 0x1fc43bf8a211336) (w 0x1fac4e7806d14ae 0x1fcc36982010516 0x97460e87e90b96 0x33e04384670cc6))) (q (q (w 0x68c529821d148d 0xbbc17e86c50e46 0x61c4f6827b014a 0x8042e58c1d019e) (w 0x1b4c036808704ba 0x1fcc3f487490e32 0x1b65b084670cc6 0x31141c087690e0d)) (q (w 0x127401a803b079e 0xd600084270846 0x14c622803b0939 0x1c9c52087070746) (w 0x22b2000c001006a 0x2c6a043c8ab055a 0x628f85230002 0x70a067cc4f118d)))) (q (q (q (w 0x1a9c067415d82ce 0x21c15b8c4a8397 0x72e03681cb010f 0x158a0f3c6990fc1) (w 0x154c2ee82018b4e 0x2b7a101c97512fe 0x9940f3822b8196 0x8c00d81ce83cf)) (q (w 0x2772011c8850d8e 0x120c132c02102b6 0x8ac0d381a91312 0x1d245b083271506) (w 0x12743f589cf0fe6 0x198c3f4899b01a2 0x113c3a8426788ce 0x56c45984d10a96))) (q (q (w 0x140427788330146 0x120c0df88bf09fa 0x2d8423388b9142e 0x8ac197867684eb) (w 0x14940008a41012a 0x34424e851f0a46 0x1d2000c0211336 0xadc4774075856e)) (q (w 0x41b8807484f3 0x9d41cd874916c2 0x1dfc23380d1093a 0x273c3f4899b0fe2) (w 0x198c3f987190fd6 0x1494291851f04ce 0x120c1b78511143a 0x1444133827518be))))) (q (q (q (q (w 0x149450e87eb139e 0x34424e851f0a46 0x119c33187e91336 0x1d615b88fa8003) (w 0x125409580011579 0x99e01b8c448003 0x99c24e4275834e 0x1c0c35e80d3034e)) (q (w 0xa362f4819a84cf 0x19841458343058d 0x6a41d542cb8396 0x1d8c13a80230ec2) (w 0xfbc4a383810e12 0x220410142d187ce 0x2d84233849705a2 0x273c3f987190e92))) (q (q (w 0x198c3f4899b0fd6 0x80e010836f0c9a 0x51c13580791475 0xa8c415831f0486) (w 0x311430f80590526 0x193404f81a90af6 0x5fc1804079837e 0xa3c54e81cd04d6)) (q (w 0x43c2a987e104c6 0x21ac0b3807912fe 0x45c380897512d2 0x1b1c35c86c50d86) (w 0x31404980d3104a 0x136426d8203093a 0x2d8423383ef07ce 0x1d2403680670a22)))) (q (q (q (w 0x28844cd87f30e32 0x193404f86630fd2 0xeaa03cc02106de 0x6a4392820386e2) (w 0x254442849d0b96 0x99c3b980050196 0x1e429387a50f4e 0x1b40338b6108ce)) (q (w 0x266c3f987190e92 0x1e601086630fd2 0x135c410816301f9 0x13bc57a416390c2) (w 0x1640b184fd04d7 0x1b0c1e286e5009e 0xd424e80c50126 0x1e420f83e5084e))) (q (q (w 0x125424086610042 0x1fcc38c8b6108ce 0x1fc43bf87e91336 0x450e809f0cc6) (w 0xb2c033806d0396 0x1fac4e784670906 0xd635389910cc6 0x192403cc5530401)) (q (w 0x58e45d88bd135e 0x28a20fac1bf03e9 0x6fc19d4201837e 0xb2e0df85ea8547) (w 0xc1a168c1bf0635 0x6fc10742d3837e 0xbae0df8ae2841f 0x3a177c1bf1475))))))) (q (q (q (q (q (q (w 0x6fc009400f837e 0x560df80148027 0x2cd2178c1bf16d1 0x6fc59f4307837e) (w 0xc8e0df872e8637 0x3042021c1bf0085 0x6fc22f432b837e 0x6fe0df87ee8677)) (q (w 0x2c2c11f81f71541 0x9d447b82630e0a 0x9940ad8c1d04ee 0x1d2423382670ede) (w 0x1fa44cd87f30e32 0x80c39341f78042 0x140f380990eea 0x119c0b18c5f03ee))) (q (q (w 0x1fcc3a487e916c2 0x125c290851d06de 0x2663318a1d0272 0x1b434080350271) (w 0x273c5c941e78382 0x8fa101c6630fd6 0x1afc02d81c915fe 0x7e408441c996c2)) (q (w 0x19cc16b821b047e 0x724622828f0fc2 0x2437786bf110e 0x4265b086b90e02) (w 0x1c8c18e811b0411 0xa4c0d181c500ee 0x1d243f086730d32 0x2d8436286e30e32)))) (q (q (q (w 0x5fc58a81a48237 0x193412d828f039a 0x484044815e8413 0x15b40d181fd00ee) (w 0x19cc16b81d303a2 0x42410487e10236 0x101c1b8840b081a 0x1c643a48c5f07e2)) (q (w 0xdbc04f86e30dea 0x24c00486ef0d8e 0x43c0b18b610042 0x99c36386dd0dfa) (w 0x127404980d3104a 0x80c1b780210132 0x1fcc38c8b6108ce 0x287433187e91336))) (q (q (w 0xd403681cb0002 0x79c290851d0d02 0x41a000c1c100ce 0x96c0ee82930d36) (w 0x5fc0d283110512 0xfc41b881c9039a 0x27c01a864d18be 0xdbc0f385210a3a)) (q (w 0x1ae43808c450046 0x1fa44cd8a210dae 0x6a43a4888516c2 0x1b450e80210002) (w 0x198c3f9871900ce 0x1de0e086810396 0xfc41b881c31165 0x1dc45c88bf142e))))) (q (q (q (q (w 0x1c642888b610046 0x148428e803500da 0x1fcc3a4806703ce 0x288400081a90dae) (w 0x72c33187e91336 0x119c24181c10d02 0x633187eb139e 0x1f8203bc26303fd)) (q (w 0x1dc3c0823f0412 0x1b1c3408c4500b6 0x2d8435c87010d7e 0x16c12581d280ef) (w 0xb3c0c8812102b2 0x1f843c082d703c2 0x1a0403b81a3051e 0x1c0400486ef0d8e))) (q (q (w 0xdc42068b610d72 0x99408783f1093a 0x1bd43a480af0d8e 0x144c28b85150a32) (w 0xdbc04f80670002 0x266c01082670e5a 0x198c3f987190fd2 0x7045b0806d0396)) (q (w 0x7dc24e407788ce 0x1b4233807701a6 0x198c3f4899b16c2 0x428985150396) (w 0x1de62f81c100ce 0x5dc3a983390fc1 0x19da044c76f0eee 0xeac1b8867f03da)))) (q (q (q (w 0x12742e581a30112 0x32c04a88850456 0x119c4638077000a 0x1fcc3a48b6100da) (w 0x72c33187e91336 0x145c28a85190d02 0x70403380010a26 0x187c113829280ef)) (q (w 0x6a4083857b0bee 0xa6411281528113 0x5640448497026a 0x101c1b8840d00b6) (w 0x146437186f507e2 0x428985170a2a 0x8c3ee80af00ce 0x311423382670dba))) (q (q (w 0x288436b86b90e02 0x1d2444287e91336 0x840d4806d16c2 0x72c33187f30e32) (w 0x28f4083405b8382 0x1b5c02d83e90b92 0x2d8403b81a9110a 0x266c3f987190e92)) (q (w 0x72c33187e91442 0x273c23384830382 0x119c24286630fd6 0x16e33187eb139e) (w 0x16a03bc26318c1 0x2312000c0010d62 0xeac24e405b80ea 0x704036813880eb)))))) (q (q (q (q (q (w 0x1b402d80938d3e 0x21a02dc0010382 0x1f92043c1c100da 0xc943914095801e) (w 0x2be356805a8133 0x7040578b390069 0x6000805b0686 0x2ae44fc832f0e49)) (q (w 0x16e3568092806b 0x14065898700e9 0x23dc10e872280eb 0x127413182990306) (w 0x30740d382770356 0x1dc403a86bf01a6 0x14542898b8f0e4e 0x266c3f987190e92))) (q (q (w 0x1d65f187e91442 0x30ac28e81551875 0x28c24e81a9084e 0x119c00280cb110a) (w 0x234578400596c2 0x275c27784fd02ce 0x23ec52e88ef10b2 0x1e12049c55502aa)) (q (w 0x2d8404985230a3e 0x147c04940af86f6 0x109c47b821d006a 0x6ac24e82990306) (w 0x1afc06981a704ee 0x288438c80af0ee2 0x2d841be8075000a 0x1214535848306f6)))) (q (q (q (w 0x266c23387eb139e 0x2f8c3f987490fd2 0x1b402d80870002 0x292201ac1c100ce) (w 0x98c14c8183066a 0x34c60e81a704ee 0x147429087850d7e 0xdec03a8005006a)) (q (w 0x1214535848306fa 0x1d2438c89cf1336 0x2f8c3f987eb0fd2 0x1b40338467010e) (w 0x16c00081c116c2 0x25546078986800b 0x119c2a78b530356 0x273c3f9874916c2))) (q (q (w 0x1fa451087eb0426 0x1201ac00117c6 0xe6c628405b8d62 0x3c00a87ce80eb) (w 0x70403680ce810f 0x2a0a049c0050d4e 0xd43928c2b034e 0x16c3f9874916c2)) (q (w 0x120c1bd8a6b0126 0x1433187eb139e 0x19c213800108ce 0x543d940358382) (w 0x113c195800f015f 0x1b1446e410988b2 0x16e02d89688237 0x48622c844f15e9))))) (q (q (q (q (w 0x3c00a80130fb1 0x21ac0ae893a826b 0x453580670a22 0x1fac4e7846700b6) (w 0x1272000c1c10cc6 0x4068851f006a 0x1fa44cd806708ce 0x1a9c04981c10cc6)) (q (w 0x164c48001800a 0x22fc00286a718bd 0x60e0806d0002 0x3072002c6ab1321) (w 0x108c1e5403584ba 0x170c55b405b884e 0x4c04a406780c6 0x4454406d802a))) (q (q (w 0x25647e82bf0127 0x54e00780150f11 0x15720aec16513c1 0xb740a3415f8a9e) (w 0x25203ec0dd00fa 0x4c05741638d62 0x134405840af801e 0xba417987228163)) (q (w 0x25648d809482ef 0x159a0c8c4d103ad 0x12720d2c5bb0bba 0x47404241ab8746) (w 0x24e15d8092810b 0x157a033c4d100cd 0x140444d411d8a9e 0x6ae06981aa8397)))) (q (q (q (w 0x75e50d82451085 0x77644d85011061 0x2ac428816317a9 0x1fac4e78485118e) (w 0x24c04a84670cc6 0x4c00787888127 0x93412881f4812b 0x76e2e181db02c7)) (q (w 0x5760ae816110b1 0x20da0f0c2bf11dd 0x23a20f3c17502da 0xafc47e41ed857e) (w 0x54009801683ef 0x44f94017801e 0x11842e1861283ff 0xbcc0c5827a8407))) (q (q (w 0x54e00981528317 0x2ec2043c013010d 0x14c4036420986ee 0x1a9c0ff421b8a56) (w 0x1a9c4e941ff8126 0x2940568aea844b 0x24c0008224847f 0x9162288600844b)) (q (w 0x75c0f080b103d9 0x72c45340b1813e 0x2ac05881cb9062 0x31424184850412) (w 0x148434b822b052a 0xd412e80010a3a 0x273c145830508ce 0x1fcc3a489010fd6)))))))) (q (q (q (q (q (q (q (w 0x1a9c11281ff0cc6 0x78604986a50d3e 0x2c20f6c30706b5 0x2ac63781cb0156) (w 0x22240628483090a 0x1a7c35281e114c2 0x273c4cd89010d4e 0x1fcc3f587e90e92)) (q (w 0x9743318035060a 0x24c0ff82250516 0x1fa201ac00108ce 0x281412e86630b96) (w 0x119c000803503fe 0x11641c383da8003 0x24e2fd8586806b 0x21d2058c4f110e9))) (q (q (w 0x17f430841cb8a62 0x2f403e891e83c3 0x16ec2b240bd8166 0x8bc0a341ff8bba) (w 0x8be4878066844b 0x29c2125cafb0abd 0xe843d683cb0bda 0x15940188b2084cb)) (q (w 0x6bc3ce42678ad2 0x13fc00a42758752 0x283c241428f89e2 0xb5e025885a859f) (w 0x23e216ec01b090d 0x202c54f42f38d46 0x12643cd8a4f0de2 0xc761d385210bde)))) (q (q (q (w 0x153c13285d7059d 0x1df43c68a2106ea 0x9962338a6b0f22 0x2c2192ca1514d5) (w 0xe142b340b189fe 0x7044ed432b8bbe 0x138428543398002 0x13bc27e806c8693)) (q (w 0x189431885688697 0x37406c87b4869f 0x295c5048b9081bb 0x30821d5c25d0703) (w 0x1a8c4c643c9864e 0x23e44c78001079f 0x80403343e58002 0x263a100c4610322))) (q (q (w 0x7044d643e78d46 0xf961f280010686 0x18521f4c5310161 0x59c10043eb88b6) (w 0xf9616283e487db 0x238a1f7c4cf1759 0x1b2c3a144078d46 0x108639b8b90881b)) (q (w 0x22c2211c25d1161 0x2642213c9a914a2 0xe9c58d44298d52 0x10843a143a78752) (w 0x10be47389988843 0x113605585011099 0x44b283e50672 0x13bc27e887488bf))))) (q (q (q (q (w 0x234277887489b3 0x136e49b89b709fa 0xea60d783a914fd 0x24da274c25d1791) (w 0x144e1b7837500ce 0x29b228fc50112c9 0x147c42682f50a26 0x119c15888df04ba)) (q (w 0x44b283e50672 0x40e089ad08be 0x26b40008b5088bf 0x117e22f80010382) (w 0x281a04cc3210131 0x59c26d43218002 0xe0442644db92ca 0x58c45743818a02))) (q (q (w 0x20e2186c30d05a2 0x1774186840302c6 0x141c27a88750b76 0x119c19083ab109a) (w 0x117c4b883e50672 0x40e089ad0002 0xc3604981f482c7 0xc863cf874909d1)) (q (w 0x43a19cc4d30a95 0xddc1ba83e58d8e 0x214222fca6d17ea 0x141c5b645138156) (w 0x149e0e089ba8a47 0xdf42acca2106fd 0x1a4413f88730e6a 0x15ce12e81870a9e)))) (q (q (q (w 0x7222bcc18518e9 0x1a440e7837f16d6 0x6a412e81870eaa 0xea606983a88afb) (w 0x266c51082d50931 0xdd450642d5933a 0x56c52145c9830e 0x117c39a86711336)) (q (w 0x56e233827d14da 0x1e343a480770af1 0x43c24280778f2a 0x2ccc13f81850d8e) (w 0x172406580d302b6 0x145c556846704ba 0x56e5058484821f 0x9fc0c283e500ed))) (q (q (w 0x9743ca86d304fa 0x69c1d18a7e80ef 0x6841cd8a7e87cb 0x9ea22fc5870b0a) (w 0x30c419885790522 0x9743a487190da6 0x72450a82dc8523 0x9fc0e681cf0e7a)) (q (w 0x1c4461883310af2 0x9745b086cb0e86 0x103444241c98352 0x19542d98a8e84ff) (w 0x1e643a68c6a85bb 0x10bc4cc86b90662 0x2ac12e846707ca 0xdd40c380a5015a)))))) (q (q (q (q (q (w 0x7941988c66881b 0x9ec3fa82050606 0x107c36988050f7a 0x1e543c687910c2e) (w 0x13d4535824b15e2 0x20dc12e86810a0e 0x1f743a68375030e 0x10340698adb0d72)) (q (w 0x149c447868108ce 0x190447982dd11d2 0x145c05580a5015a 0x4fc02383be83cb) (w 0xcdc55188590872 0x107421781a1063e 0xcfa023c467092a 0x148c2ff843d0882))) (q (q (w 0x3e402380d110b2 0x16a45d1866701e2 0x14f428b81e511e2 0xb7432a825d0516) (w 0x2ac41b864111e6 0x23bc2698bfe808f 0x19044798655008e 0x4fe2698666808f)) (q (w 0x43c47888ef0b52 0x195412e84670b92 0x11c47982dd11d2 0x11e293888f0c82) (w 0x1ec446586350215 0x16f402e805f0cce 0x1354478836f01fa 0x264c474857d0906)))) (q (q (q (w 0x21640ae87950f3e 0x107406280d10522 0x27c0d482730a2e 0x1ae43a680ab106e) (w 0x223c1d48b61015a 0xd34052846704ba 0x11c32086810156 0x57629382c316c2)) (q (w 0x2ac20f2c46704fd 0x7940e483a105aa 0x11c1d481a902ba 0x119c12e82c3111e) (w 0x2b42023cb610a4e 0x16dc4b5415d8896 0xacc46441c98b5a 0x11c102c2c303cb))) (q (q (w 0x1ee438c8558808f 0x153c0c3855d0f82 0xb0c47e427f84ba 0x21ba023c0470523) (w 0xc0e1e288bb14ee 0x110616182bd1159 0x282c52b4047808e 0x187c50845278156)) (q (w 0x1a2e4c5c90ab3 0xdd42e445cb8b66 0x13bc0a945c9830e 0x8222f4c08d09fa) (w 0x2341a5420986be 0x149419b842e86bf 0x1b4c3de87328bd7 0xa0a2f7c7950f22))))) (q (q (q (q (w 0x16f400345f38da6 0x19b61ba8ba8800f 0x11c337c2c311e9 0x19d62fc8588808f) (w 0x20da1ccc39907b9 0x2e8c05585f90a46 0x167447888f3021e 0x135446488e90b46)) (q (w 0x198433389ad0566 0x239402385910c82 0xaf445688fd0586 0x134c47743dd8586) (w 0x19041ee86670586 0x26b21eec0470b22 0x28e2291c6610b2e 0x2f444f58565071a))) (q (q (w 0xaf42ce88e90bba 0x190433089ad058a 0x23c4318862f0b22 0x11c32a88f30a46) (w 0x11e33783dd0586 0x1534347860508bd 0xc1c39183fd0cf6 0x84c1ad86c504f6)) (q (w 0x69c05680a50da6 0x1e6418f8331066a 0x10bc20e8aad0f3e 0x97423385171332) (w 0x17e430943dd830e 0x21d45ac830707fb 0x2f2a217c6790cf6 0x17e41838585021a)))) (q (q (q (w 0xa8c43a835b0762 0x10bc34785e509ea 0x263c1ee80d110ce 0x213418b816b0a0e) (w 0x237c12e84670a4e 0xadc4618187055a 0x4360008163114a 0x219c42685111731)) (q (w 0x14040ba84610a96 0x4344b289b709b6 0xab446f8b61126e 0x43600082b71186) (w 0x148e1e6877914c1 0x21d42a685f90b09 0x148c1cd84f50496 0x135c06280fd009e))) (q (q (w 0x120429e851707ba 0x61c24a82ad11be 0x5ac04f8375078a 0x213418b898f0a0e) (w 0x58c45285c90156 0x415b88c308ce 0x1724055884d0a3e 0x22945b08467021a)) (q (w 0x415b88c302c6 0x117c2fc8b4c821b 0x182a1eec50708ce 0x21d45ac845f8bf2) (w 0xc1a291c4f50d16 0x141c2914605957e 0x9742338527109a 0xab446f82b71186))))))) (q (q (q (q (q (q (w 0xf345228a6a8a47 0x13c56482350736 0xf7426b80c501fa 0x97424a84810a7a) (w 0x27c1ba82ad11be 0x1724055884d02d6 0x119c0b188a5126e 0x147c00082b71186)) (q (w 0x24dc2e480ab109a 0x119c08686290a46 0x229415b88c3030e 0x1fd2086c00102c6) (w 0x1c643de81d31606 0x188c3ca87910892 0x2b6c02787d314d6 0x103406280d301fa))) (q (q (w 0x120429e851709ae 0x27c1ba8187092a 0x58c45289370b92 0x263c1eec4670002) (w 0x21340b5850112ca 0x16bc49b85c90156 0x2d843408467021a 0xadc4618163114a)) (q (w 0x11c00082ad11be 0x2c02e8398821b 0xec42c28235086a 0xe6627a850710ea) (w 0xa06056828108e1 0x11c000810d12f5 0x2fec2178be6821b 0x17742b18565070a)))) (q (q (q (w 0x10362d585530c92 0xadc0868971126e 0x11c000816312f6 0xf40658076886b) (w 0x2ac52b8a67155a 0x17742d3874a807b 0x2ac42685530c92 0x263c21a83c5021e)) (q (w 0x22944bd8b610902 0x237c15b88c302c6 0x40868971055a 0x119c01e410f808e) (w 0x10d606885ea807b 0x19242ee85a717ed 0x136c1e284d78aa6 0x263c21a88670bd7))) (q (q (w 0x12040868971021e 0xadc461825d12f6 0x11c00082ad11be 0xa8c3028612821b) (w 0x16bc2f28b590bf2 0x10d4433897b126e 0x141c27a8875062e 0x61c12e8527109a)) (q (w 0xf72087c04708ce 0xc5c347810f078a 0x1a042338527109a 0x18d4317862516c2) (w 0x263c21a886702ca 0xab446f825d021a 0x229415b88c3030e 0xf76023800102c6))))) (q (q (q (q (w 0x259426d844d0b91 0x58c452846707ba 0x9744c7843510ce 0xab446f82b71186) (w 0x21321eec0470002 0x2d8428b803d03c6 0x263c3178163114a 0x237c15b88c3021a)) (q (w 0x41ee8971055a 0xf744b885eb008e 0x263c21a88670902 0xadc461825d12f6) (w 0x11c00082ad11be 0x43612e8434807b 0x2b41be85590501 0xa06116858883c7))) (q (q (w 0x43c31a863d0731 0x10bc18b84810d1e 0x61c293884d0a0e 0x9cc15f840d12e2) (w 0xab446f825d135a 0x11c4bd893708ce 0x10344b881870a46 0xafc49b827312f6)) (q (w 0xf42c889ad008e 0x158c1468568821f 0x43446f428d8c92 0x43c4c74399855a) (w 0x135c4b8410f808e 0x12041e289ad0b46 0x25ec01e810f008e 0x6642b4410f808e)))) (q (q (q (w 0xadc46143dd871a 0x43e023810f081b 0x158c217c19917d1 0x236c2d081dc8a47) (w 0x291c19a800283bb 0x16840e38185110a 0x2344f2452784ba 0x226c26884ef02a6)) (q (w 0x27b413e81fd0a4e 0x12143ca87490da6 0x1a3c2f181dd0156 0x119c18382c90cf6) (w 0x2e9a0eec10d04ba 0x25740fec2a30bca 0x7f444d452790c6 0xd6c29385a113ca))) (q (q (w 0x23443d41fd8b22 0x257408984d109fa 0x23404a452790c6 0x44408984d109fa) (w 0x149c2d089e51136 0x77433d862d05ca 0x4340fe8355060e 0x6fc2288614812b)) (q (w 0x158c33c8307070a 0x2f4420181118aca 0x25432485530bba 0x2d8408689bd0b22) (w 0x21c2ee845e812b 0x118427e84ef11ae 0x2544e988d50b42 0x1ffa04ac2ad0b22)))))) (q (q (q (q (q (w 0x252089c89509ae 0xf408781130d4a 0x16844ae40958902 0x11842ee81dd9136) (w 0x7f62c886130c1a 0x7f4293c5fb05d5 0x44c04a83570d4a 0xafc240803d021e)) (q (w 0x100c31b8110812b 0x4462ee864917a2 0xc1c5d386a512bd 0x1cc42ee81110612) (w 0x24c415f8591113e 0x256087803d012a 0x4440fec87f12e9 0x44e2c881130bc7))) (q (q (w 0x168430685dd12e9 0xc1c17588a90bf6 0x44c2f5c3090b22 0x2544bf8481057e) (w 0x22ea04ac10f007a 0x44e15b89f30b42 0x181645d85a11115 0x15942b1842f1165)) (q (w 0x19242a985dd0222 0xf42c884810226 0x1832089c095021e 0x10be2ee83070bf6) (w 0xc24188860505d6 0x43c01e85910226 0x1cc2089c2bf012a 0x227a302c5910222)))) (q (q (q (w 0x22f41888605056a 0x43c01e81131262 0x178c49d4095812a 0x135c44e41138b22) (w 0x2fa42b145e38ff2 0x7fc2ee81950c0b 0x178a0ffc6490aa6 0xf142d2859f057e)) (q (w 0x43c01e80950902 0x273c2338a56807b 0x1684088896c812b 0xafc450410f8b22) (w 0x11c4c08001021e 0x25b2087c03d1266 0xafc45085a1085e 0x25dc087830905d6))) (q (q (w 0xf44c080010b22 0x7fc4b6410f808e 0xf142d2859f1142 0x25dc0008591021e) (w 0x11c240803d1302 0x2ca4052857c807b 0x9740d485730752 0xab446188df0d22)) (q (w 0x58c4528467056e 0x4444b8810f9302 0x303c1bf4163926e 0x1d1410987150de2) (w 0x9740c3854f0e86 0x58e0b1898e885f 0x16e44b8810f131d 0x25c2087c93702c6))))) (q (q (q (q (w 0x26b42c885970222 0x11c49b803d021e 0x2254088889c821f 0x164c0008591057e) (w 0xf408780010b36 0x237c12e8bb8821f 0xb9c0558467055a 0xc444618317109a)) (q (w 0x278a0b1c047021e 0xb9c4e9825d1776 0x166c087831708ce 0x43e01e81630002) (w 0x1a609280691499 0x42cd810f13e5 0x137a087c03d02c6 0x1d0c094851d01fe))) (q (q (w 0x291c426856b07e2 0x2b6c1b78371063a 0xc7c151809f0156 0x19a41ad89a50906) (w 0x100c5e883070c6e 0x10044b886490bba 0x5941d4878d0f72 0x219c0d4825d05aa)) (q (w 0x119c156839911be 0x263c2ce89810742 0x43c01e8b61135a 0x4a6023840d008e) (w 0x9f439a82d5131d 0x167415688df04ba 0x230c05583a108ce 0xc5c188884d135a)))) (q (q (q (w 0x43c01e812905ce 0x16640004129808e 0xf601e810f0252 0x442087c64912e1) (w 0x118456b41118b72 0x24b4088895c8253 0x3c00987a282c7 0x44449d4399802a)) (q (w 0x17ec10144df92ea 0x15f62f987f28407 0x18322f1c5a30b91 0x100c18345278a4e) (w 0x19e42fc8af08be7 0x82c20b8bd10c1a 0x15941cb85630422 0x23cc32485dd0aa6))) (q (q (w 0x7042d0859b11e2 0x275c1f646238b22 0x223c35288e911de 0x43442c80010c46) (w 0xf402388f9115a 0x23e4000862313a6 0x19d21f6c03d008e 0x13f4578463d8762)) (q (w 0x7fc479466989de 0xf142cf859911e2 0x223c2c8848107da 0x11c47c80010c46) (w 0x7fe01e88fd007a 0x26c21f6c45107f9 0x23e400081ff0b42 0x182a1fec03d008e))))))))) (q (q (q (q (q (q (q (q (w 0x7d457885fb08a2 0x17745e884030cf2 0x18341e982808c47 0x188c17785fb0c16) (w 0x154c40a8563070a 0x16942cd88e911e6 0xa062ee864d0b22 0x185458383d703b5)) (q (w 0x166412688e90c1a 0x2f4447982ef0616 0x6942b286370aa6 0x1774140888f0326) (w 0x42c883fd11e2 0x1934023803d11f2 0xe6c5df403d83fe 0x8ec3cc86150932))) (q (q (w 0x2ac17a86e90d96 0x2134292814f065a 0x61c280846110ce 0x28d4461896509b6) (w 0xf42338481136e 0x696354803c808f 0x11e01e86a9008d 0x11e02382dd131d)) (q (w 0x2bd20edc5fb03e9 0x2d744db41ff8bf2 0xf40238937146a 0x16b42d78936808f) (w 0x11c16e89708503 0x11c49742dd8502 0x2f12023c28105ba 0x6944c742818bf2)))) (q (q (q (w 0x12621ebc64105bb 0x121c292836f00ea 0x136c4cd8a1510ce 0xa0c39a873d136e) (w 0x140442680ab05ea 0xf423383d712ca 0x24dc4c789fb030e 0x11c32089710c82)) (q (w 0x175c0f1827e808f 0x1354333862f0d1e 0x25fc47181870b2e 0x1904233893b12ea) (w 0x16fc49d40758566 0x231c023807503c7 0xf5e2178c3080eb 0x23621fec3290b2e))) (q (q (w 0x56c2f7825d0b2e 0xf5a0adc187090a 0xff446745ef8652 0x20d21fec92f1262) (w 0x2b4110859704fe 0x1a3c2eb815b0156 0x26d4333415b8c82 0x19be4e48c308c47)) (q (w 0x236c12e83291722 0x18bc0ad896b11ae 0xff42df81a50c46 0x11c01e84670566) (w 0x2ada0adc0750c82 0x10dc1b783ef01ee 0x175c5df834b059e 0x133c230862f0d1e))))) (q (q (q (q (w 0x153c0d288b90c46 0x22ec45e85bf0b2e 0x120403a815b1166 0x1d6320804708ce) (w 0x3de50a8a57108d 0x1ef40adc59702bd 0xa0c3b2873b0bae 0x1c540e6415f830e)) (q (w 0x9ec552873b0486 0x6a421780ad0752 0x2624471815f04ba 0x190423386670c5e) (w 0x165c0c38305007a 0x90c26a893a8487 0x78c4bf897505ce 0x1cf428080f683c7))) (q (q (w 0x23644af825d04f6 0x20d207bc18708ce 0x165c0af80ab0bde 0x3de01e846701ee) (w 0x14043a180951089 0x235c4ae83291862 0x188c31780f712d6 0x78c1fe85bf034a)) (q (w 0x1904023803d0566 0x231a03ac07505ce 0xa2c51640958d52 0x57e0b3835e81ef) (w 0x215c2928c1f1395 0x69445c84cf02be 0x3dc45581a9118e 0x11c03a88b3117a)))) (q (q (q (w 0x41207bc98f00eb 0x126406483a70ce2 0x149417a814f155a 0x136c2808867109a) (w 0x28443cc837d06f6 0x24744c084670d96 0x153c2cb8187007a 0x6944b2844d12ca)) (q (w 0x25c4023897b01ee 0x1852023c0751186 0xe5c2b283d50416 0x2fb42db8553173a) (w 0x16dc2a98b9d146a 0xe5c108856480eb 0x1924317863117a2 0x2d72064c5b70bba))) (q (q (w 0x199c01e862309aa 0x11c2db86490192 0xe5c105856481ef 0x9644db835c820b) (w 0x2f44300820d087a 0x8c408286370aa6 0x259409484610c16 0x24dc2dc85dd0c92)) (q (w 0x3dc01e834305ba 0x2a1c01e4047808e 0x21540b385e881ef 0x1964454888d021a) (w 0x190444584cf0cce 0x3dc44d415f8b7e 0x11c452889502be 0x1dec50a8446808f)))))) (q (q (q (q (q (w 0x100441783a10f7e 0x25d44bf89891222 0x57e5b083c508ce 0x78e42388ff1089) (w 0x22f2121c1870f25 0x178c4ba42cf8606 0x168c121430388ce 0xc3a1bdc5d706bf)) (q (w 0x18dc33c850703fe 0x25d41bd868f10a2 0xc0c055864108ce 0x25d42d1815e861f) (w 0x9ea187c303061e 0x1e54369824b0c3e 0x168c0c3837514d6 0xdee173897508ce))) (q (q (w 0xc3c2c885ad02bd 0x57e0d2830306f6 0x11c0af80950079 0x6965a181f482bf) (w 0x182a181c6370cf6 0x15342fc85850862 0xd7c1258b190bae 0xdd40c385a309ea)) (q (w 0x2ac42185070caa 0x16b423385a30b92 0x235419483d712be 0x168c2e480ab1882) (w 0x882125c467007a 0x19042698a3504ca 0x119c2d185c90156 0x14040f142218496)))) (q (q (q (w 0xacc12582210b5a 0x119c2d185c90156 0x236a0f1c04702be 0xe8416a87351722) (w 0x119c2c881c90443 0x72601e897504ba 0x28d44b5859d0441 0x9744ba84d30392)) (q (w 0xacc0f188d712ba 0x1904023803d08ce 0x134c51a41c982be 0x168c16781e38b5a) (w 0x57c0e488bb1172 0x27aa0afc641008e 0x19045e8863717da 0x25fa0e4c5b70bba))) (q (q (w 0x92e01e82218d52 0x97428c808b01a9 0x9f44c9836f04c2 0x1b4c4cd877d0ace) (w 0x1e343c8817f030a 0x12143b28abb0f2a 0x9ea06ac59d08ce 0x15340bf857b14f6)) (q (w 0x222132c5630ace 0x1d244cd8a21132a 0xdbc24187950f1a 0xea456d87dd04ca) (w 0x119c471825d0352 0xb9c32085b70bba 0xe8406a86a9060a 0xacc182824b0b3a))))) (q (q (q (q (w 0x19042db85dd007a 0xf140e4868905ce 0xb543c640898902 0x9941b7848312d2) (w 0x16741d0825d0352 0xacc269895f11aa 0x177403a84670112 0x32432085b70cce)) (q (w 0x12041e281c905ce 0x134c04a88b88113 0x16dc06486670112 0x1904023803d02be) (w 0x111428883388113 0x21541e5849902ce 0x20bc213877b0f32 0x78c44f85950742))) (q (q (w 0x223412e80f71136 0xf423383750566 0x50206ac88b0c82 0x17f403f860b0866) (w 0x141c27a82d102a6 0xeac42a8831024e 0x3c412e83a1084e 0x199c446889f01f2)) (q (w 0x3240e482b300ea 0x35444e85dd0b6e 0x120432080891116 0x11c1e2803d08ce) (w 0x226233832480eb 0xf2c46f839b1869 0x294c22481a10346 0x1f4c38f8a9d0bb6)))) (q (q (q (w 0x9dc56d86bf0d8a 0x21d44cd877d0bf2 0x29ac27a878d0f22 0x29405686810a0e) (w 0x119c2f180ab109a 0x10044bd854d0e2e 0xba40c585a30ac2 0x1efc52d861f04f6)) (q (w 0x2474044873d06ea 0x147c01e81871302 0x119c2f180ab109a 0x35616e89648113) (w 0x17c42bb40f780ea 0x169c045897b100e 0x15ac2b2836f0b22 0x1df411e828302fe))) (q (q (w 0x1e343c886d31442 0x2ac17a84850f2a 0x14044c7861f109a 0x119c5e886370702) (w 0x192401e891d1302 0x22e04489710bba 0x2e6a093c50101ed 0xe84562415f8b4e)) (q (w 0x28840af897b0b3a 0x1e340bf8181030a 0x187c130825f0eca 0x119c1c08689090a) (w 0x192401e891d1302 0x22c04489710bba 0x49c461884d0156 0x11c03a88a501ee))))))) (q (q (q (q (q (q (w 0x1d62cb8572808f 0x1ed2044c6550b95 0x3f402f805d0216 0x294424d408b82c2) (w 0x42e12e8b9081ef 0x59c19c84fd0435 0x5860c0827a824f 0x26e04d84eb08fd)) (q (w 0x62e1378a4b05ca 0x11210dc0d307c9 0x16e41954045896e 0x97e2d7863c8497) (w 0x1d9a130c6431805 0x190c00342658b2e 0x9be32883dc800f 0xa0213bc65d1685))) (q (q (w 0xd8c49342818b5e 0xb462cd8508859f 0x80216ec5a30801 0x4403e420189a2) (w 0x9d6069827480fb 0xdfa13fc59704fd 0xfec05e42e5830e 0xba61ba8312817b)) (q (w 0x10ba03ec3fb00f9 0x2e405e430f8b2e 0x2f632080888173 0x1702189c2bd008d) (w 0x304a192c4670f1e 0x59c046432b8bba 0x28440d1811a86bf 0x185c3398a31181e)))) (q (q (q (w 0x714518411b8c36 0x102433685610c3e 0xf2c02b86c707e2 0x1d242d1837504e2) (w 0x1e443de877d0f2a 0x6a419242718b82 0xdee1628312864b 0xdfe22885fd0c25)) (q (w 0x30c21d3c3950acd 0x19645bd43a9863e 0x288438a82e487bb 0x72e29581ca87cb) (w 0x25921f8c2b1008d 0xf41bd83fd96a2 0x237c12e83810803 0xf4461846707e2))) (q (q (w 0x16e44e8438186f6 0xf41bd8b5087e3 0x109e02e83e08813 0xdec46f82a70701) (w 0x219c2928b96885f 0x263c217840909b6 0x3a204c37b078a 0x57a223c459089e)) (q (w 0x19342d385530a46 0x2c243c6444d8bba 0x2b44413444f8f2a 0x21d222cc44508c6) (w 0xa2427781cb0172 0x8642ed82ef080a 0x1b1435f871f0fa2 0x19b4607817f0306))))) (q (q (q (q (w 0x96c30f82630abe 0x193448e89810d02 0x17043c885a30f7a 0x176a05cc16706ea) (w 0x945ef8561081e 0x1db435e80570312 0xa4a012c5a30e32 0x17d443382230172)) (q (w 0x298434e80d1073a 0x201420083810936 0x1f544c085a30236 0x1e344cd81ab004a) (w 0x263c19487490456 0x1e543c887bd085e 0x24dc1ba84670b82 0xdec48e803d0812))) (q (q (w 0x2e414a40258d02 0x14744338271092e 0x260401285250a42 0x1d241158381123a) (w 0x263c01e83290f2a 0x10bc3c6899b0356 0x24dc20084670b82 0x10bc192837b0812)) (q (w 0x270c1bd8409126e 0x113c24240258702 0x25ec1d0859d0352 0x25c415d844d114a) (w 0xe042338481004a 0x263c01e842f0652 0x961bd8409126e 0x289202bcb6b0af5)))) (q (q (q (w 0x82424340b98b72 0xfb411681ba8237 0x13620c1c5af04be 0x5cc1ae808f087e) (w 0x8ec124882700c2 0xd140c1408f88c2 0x35618980d48313 0x149406880f71395)) (q (w 0x6a42ce8ad481ef 0x88e28988c68433 0x25ea115c50101a9 0x2141a8425b85d2) (w 0x209c02c81570492 0x17e4221807100f6 0x21341cd84d90a86 0x237c4c7803d0652))) (q (q (w 0x11643708759054e 0x119c023882f0ef6 0x25c41ba88a50b46 0x8ac06a853d136e) (w 0xcfa038c313004a 0x136403d8c33044a 0xf342888059104e 0x3ec078807114c2)) (q (w 0x119c417877b0f32 0x22942d1803d0686 0x25c429e89b706ea 0x11c06a8167054e) (w 0x26dc452825b0626 0xc4c4b880d50a7a 0x1ee15388de80e3 0x219c292879701a2)))))) (q (q (q (q (q (w 0x14f44db8071010b 0x263c023897101aa 0xbe41a840718626 0x1e7c35f875f0e3e) (w 0x98c24d81a70346 0x237c21a80d101ee 0x14940a7832d054e 0x24dc26d808f10ce)) (q (w 0x260406a853d08ce 0x2a402388a5123a 0x94115884d0146 0x1c4189898f007a) (w 0x13640e587c68147 0x28c042816709fa 0x11c4b880d500e2 0x4da038c313131e))) (q (q (w 0x267437b87570262 0x1362042c14f0e8e 0x272c0d4897b0312 0x24dc452808f010a) (w 0xcdc068828b0a4a 0x1d243788aaa810b 0x2eca047c79f0f36 0x113c04789930a3a)) (q (w 0xca40d4831d04ea 0xe844c782a711be 0x14044bd884d0b3a 0x119c2408047089a) (w 0x229448e8981004a 0x136c01e83c500e2 0x28e18980d50a7a 0x14f44db808500f5)))) (q (q (q (w 0x1ee4c78501109a 0xa9c46f81a901ed 0x1ec1e2844d12f6 0x942338481131e) (w 0x219c03888a501aa 0xf402383130146 0xf2012c3810576 0x257a023c025043e)) (q (w 0x25fa038c89b0b36 0x7f203dc8a90b36 0x9401e80010d4e 0x24ec094821e810b) (w 0x41401e88a90b4a 0x154c01280010b22 0xa9c35386490bba 0x28e0128085007a))) (q (q (w 0x2a61e984110729 0x16140db8a630c1e 0x19ec0fa85fb0126 0x20541428bd10c5e) (w 0x158c01980a3058e 0x1984240855302be 0x401e83430b22 0x2142ee8649004a)) (q (w 0xf4353807a810b 0x2160128001010a 0x154c0af8211072d 0xec41c3826a8127) (w 0x24640c88067045e 0x9404280010902 0x164c4bf40a3808e 0x277c4af40d592ea))))) (q (q (q (q (w 0x405180d481ef 0x9401e86a7004a 0x3ee35388c68147 0x9401e86a7008d) (w 0x6fc230845e808f 0x11c27784fd072a 0x154c0af8563032a 0x9400085910902)) (q (w 0x28c2ee8649010a 0x9345138190820b 0x24ec23081290c16 0x11c4bf85990bba) (w 0x164404280a3020a 0xf435380250002 0x140441f403d804a 0x28e2828842808f))) (q (q (w 0x2f64a480bd127d 0x195437985b30992 0x13bc27e8bcc820b 0x154c2d585368263) (w 0x13cc2818874826f 0x11e27c80468323 0x6de17682fb0e45 0x1322108c309060d)) (q (w 0x74a10fc6550b66 0x541b342258492 0x8ae1c9838f0026 0x9740c381810005) (w 0xfda001c28b060a 0x68c523422f88de 0x34c579425b866a 0x28405386c484c7)))) (q (q (q (w 0x251402381b7836e 0x9c6324815e84d7 0x78a023c2f5008d 0x9745e742758c82) (w 0xec4213818285d3 0xbe6279819116b2 0xc1c175837f0321 0xc4e2dc81110612)) (q (w 0x21c2192c0a708e1 0x29c172433f8352 0x1cdc38a86f11656 0xdee12e87430e8a) (w 0x21cc39d87150045 0x221435e80a708e2 0x165c2a7837b04c6 0xdfe0d4825d030e))) (q (q (w 0x15021c0c505106d 0x1ebc1c7c68d1742 0x24dc1898970872f 0xdec42643f786f6) (w 0x24dc189850512e2 0xcdc4528c310d9a 0x145c43382bf01a2 0xa5a200c97b131e)) (q (w 0x6a412e86cd07ee 0x10cc0a343f7914a 0x1a342fe807f0c22 0xfdc06284098322) (w 0xa8c1838165057e 0xc5418482eb109a 0xfde4c78517062e 0x8ec2f9875512e1)))))))) (q (q (q (q (q (w 0x24dc2ce85d2881f 0x1bc452789710626 0x30c43a2874706f6 0x2134207835b063e) (w 0x22940d481650a0a 0x145c20083f7057e 0x237a189c97b131e 0xc4e18983f7855a)) (q (w 0xcdc4d183970e8d 0x219c0a883f70a2e 0xc1c18b884d131e 0xe5e17585fb0612) (w 0x36421981150289 0x1a34204807f0c22 0x24a03fc4f30322 0x1fa049c5dd0b4e))) (q (q (w 0x17ec1cb82a302ca 0xc5418482eb060e 0x29c11e407f862e 0x17d43ea86bd0da2) (w 0xe430c869d0452 0x4ec24f849b0856 0x1cdc37b8a4f101a 0x1d1c3a481010206)) (q (w 0x3444d18c090e86 0xfdc01cc25d066e 0x21340a882bf114a 0x260448e88670a0a) (w 0x3662b7898f0a2e 0x10cc218807d17a5 0x1a3c308862f0c6e 0xd6c151833d0bca)))) (q (q (q (w 0x4062fc82ad02ca 0x4560e987130a81 0x24dc2d1844b00b2 0x1a3c0c3860905f2) (w 0x209c33d897102b2 0x8ec12b83070be6 0x229415681910202 0x364282884d057e)) (q (w 0x263c28b831300fe 0x34419f407f8c96 0xe3c2fe8af481b3 0x2e3209dc4f30a06) (w 0x1ec33187e901b2 0x217c4bf82bf1152 0x366352886b092a 0x198c3f887af0275))) (q (q (w 0xc1c0a882bf0bd6 0xc5c18482eb10a2 0x1a94435849510be 0x7fc52c414581b2) (w 0x8a627985030a82 0x1262089c5a50225 0x1fd42ae83c70c3a 0x175c49d8877030e)) (q (w 0x8a430885af0b4e 0x140c27981ff0a7a 0x8a62a084450d4a 0x24ec52981a104bd) (w 0x2cec2f9844b10ee 0x150457a82290476 0x1a9429e84f30a06 0x8a40a888508453))))) (q (q (q (w 0x266c3d7823d8a0a 0x1fa43f887190426 0x44c33187f30fd6 0x3640a282bf1152) (w 0x1a9424a885f10d6 0x5165e7887681b3 0x17f441584570c21 0x1a3409d8af502b2)) (q (w 0x214417584f30a06 0x1a941848307062e 0x7c209dc7f10f5e 0x1144415893b0742) (w 0x2bd42fe861108ae 0x14fc27985030d1a 0x198c3f8877f0276 0xafc454897f00f6))) (q (w 0x1a941758309060e 0x7c612e8b8c8277 0x1fcc0c386d304f6 0x17ac049866310ee) (w 0x14f432582e70276 0x1a9415f88a904e6 0x277 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,421967749017621098016838501415330152333316),(2,138546921807969),(3,1121531562515243209),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,981897982155915292),(17,556753465871342752221904209435695251767302),(18,139096274690133),(19,515044718053547161499015979150),(22,1026932878649893001),(26,68010047270111171421732997),(28,1416241616779832755577963358750483729814380573),(30,16979255381),(32,999917878961578119),(33,75264155684704446714396840),(34,1040455223679312073),(35,9335065857397042421813),(36,1121530463204942039),(43,11474343244840013709350),(45,12101532538946816909380),(51,123708548612265),(52,386578382675321619935310031556661039235089),(54,981897982156111924),(55,8302034751047723458720),(56,8486511172590022500448),(57,389300641935207681905832873525591345864708),(58,314467903544966805623409025044),(59,31149669887231648398653689182141701081080587763718),(60,1099008066954502340),(61,1035920281728655465),(62,8191286701821508419719),(63,5132063713273211607301085534543925),(65,8191219112636886548508),(66,139099495915605),(67,981897982156128310),(68,1121530463137833161),(69,4381520469960350863972083021545598),(70,8302007724501753921695),(71,103669226418631032005124134),(72,41875671944170399535920279178701938843),(73,76473561142190686250369192),(74,98962556592180),(76,14905446628856175190060),(77,117661972979867),(81,1139533865322020892),(84,954878033323925636),(87,1135026966690889852),(88,1117016416471720056),(92,1139541562978074825),(94,76473081441260979087999060),(96,972894631594852533),(97,4381525419301992269962623283429508),(100,9335174033409303806120),(103,8456159284),(106,1035953267077488745),(108,626462042299451745822485176373),(110,87421308928126),(115,69521204589672049623236775),(116,963870386419851397),(123,8486529217774857560160),(125,98964167204916),(128,42041784846632122670467071423997534364),(130,76473745609616025551896660),(131,108202919607636518030991401),(132,9298172442926567202940),(133,11363577191111229612061),(134,4685864854622742945823),(135,1139547061609234532),(136,1139536613296578748),(137,626455997485931270686179663913),(138,2109610787560103544054748216033288),(141,56494339979131811446129347815173931014),(142,13134550211474074664996),(144,1013429776953188478),(147,76473745582598280105418804),(148,1139536614907257008),(152,1139534415011627092),(154,1035947774888738918),(155,1040457422299799716),(156,8456241204),(157,626462042299591357410933661749),(159,1121531563521933537),(162,762639981236198596766515740713),(169,981897982156013608),(170,12953042996),(173,13134568225872583925796),(174,99135754568056224505733137),(175,1099008066954502308),(176,11363464594523139973161),(177,76472823101268406066479176),(187,14905446628856040955950),(188,125908377215123),(189,127008023060627),(190,1031448024021803144),(193,8523328117689812320390),(196,8523409185782915055784),(197,41543324348218522390642658449754120375),(199,119311306784854),(200,1139547059462455416),(210,74357498236005666696650924),(213,12617964804669790674951),(214,11437445232199360462895),(216,1139537160098857056),(217,8560329705974398263431),(219,262463237855265752723526688774),(222,124825428261900238379884582),(223,981897982156251301),(225,123709957939360),(228,9335174023512558469308),(229,9150598493085333971064),(235,88517128732700),(236,12544168813478311010341),(237,131407143190700),(238,8412724196295184293984),(239,20737630312),(240,1062963875161702575),(241,136905574113505),(242,136902083084342),(243,123705863176220),(244,307041168638452088749129302044),(246,869299194305134752),(247,864795044384989340),(248,106111328231475),(249,119989097627488584571437060),(250,12483674284),(251,11342430272),(254,1026913082473914473),(255,1076487319165960318),(256,123708548391072),(257,8523409182482702393513),(258,16710631478),(260,262470492295739760873408970758),(263,9298230997419579539660),(264,139101174472881),(265,3416421),(268,255041945254959779763485745174),(269,26297162171439285639913479),(271,1121530463137734857),(272,126450683093057),(273,810733703290069013),(274,89464347867006408698503176),(276,146467584016749603158070616381879022216596188276139690318599888928),(277,1031444175731146949),(279,1540282755446136851),(282,609136625549358428175966994566),(286,1199862448265212749070914489400352950099810114453461294472986324443167),(287,2150145887743171664255145149112326),(289,267426484283577273679285231657),(290,1076486768806142126),(293,125907840344228),(301,11437553313092724973609),(303,127007486189734),(304,136904701681880),(305,11437373169107428777991),(306,13134545706772720951337),(307,604184865318429938479321612437),(309,42041399433770752640886396629878480902),(311,8560320698774204096645),(312,1139540463600836772),(314,139104932913377),(315,1044962122311065775),(316,123157449801792),(319,32644797613767974375989252),(320,1108012517094449353),(326,626467786025566774630070681732),(327,123708883837075),(328,16711139392),(333,128150822743997068924469279),(337,106115691282591),(357,9298230997419579277484),(358,886458763938104537795170590758),(359,32039670540121858879045636),(360,89464975227449398050234376),(361,106115557081245),(362,68623971405938606922119857149657391145),(363,8191250673024489439367),(364,124826092160020613624643610),(366,107598198429891477224464425),(368,118211795779765),(369,9076897086833086128283),(370,7261835529744121302002566739337220),(372,11363649245956488470569),(373,139101174472878),(375,139100905971886),(376,4949472509843348838667799039115412),(377,1116998269227999352),(384,9335083949869669785764),(385,76473819464163364680687788),(386,1491011),(387,12953534641),(390,74357498236005666696560806),(391,93997782959226897801060393),(397,8043748802220925706372),(398,38387232159450403762200638),(400,12655038427455247786006),(401,1031448024156020871),(402,11363649242107862032389),(405,76473782561668017872978101),(412,1121520017173250208),(413,1013429776952729733),(416,1139548161256030396),(418,127008694149255),(420,1008928926306238620),(421,1139534414608760884),(422,1139516265283977244),(423,1112516666678870180),(430,123709958062225),(431,1013428677307343007),(432,1387177408666705956),(434,13208413748962578186278),(435,108311694327940),(436,109411205955716),(437,116008275722372),(438,124804368744580),(441,107599010100150317097787465),(445,93997782959210404992327709),(447,67964752526524235788448089883464245277),(448,1139527816598519836),(458,954875284611965060),(460,981897982156275784),(467,584377824689800799288105926788),(468,11437841569857290018857),(469,3136315823437887479837),(470,12027736550504854511622),(477,8191327264457945694343),(479,963883583378350214),(480,1035941177416278150),(481,1035945575865442438),(484,28412966877254317213392927),(487,1135043454063018049),(491,257522661737839316826474324009),(494,1121530462131003575),(498,8621046651157975999391358970568708),(499,136347831435329),(500,9150598493082314055800),(501,1062977069167222960),(502,1044962121036144816),(503,1121520017173192864),(504,9335151505515361149124),(506,112709740839044),(507,136352394838070),(508,113809252466820),(510,136354475212865),(511,120406322233476),(513,139103590383803),(515,100063947268150),(516,344406965712482777337968384468124970434680),(518,136352394838068),(519,344406965306829629876192346975646721155113),(526,28412966863738020437475350),(528,11474257655553352679453),(529,11437373174605322559519),(530,13208337187768711651407),(532,138546787393601),(544,16710631476),(547,1013429776953188485),(551,103064763508823717417771046),(575,981902380739747986),(594,999917878962077846),(597,1013428127551529110),(601,136904768676053),(612,9187586568371679437001),(619,1139537714687410376),(620,1139547060267761784),(622,8523368657784919367830),(623,9334921799387665170504),(628,11437553318590417379350),(649,702630816807034901),(659,76473265998790206305050800),(680,125909182521477),(684,257522056684620191652565516308),(685,1031442526463713481),(691,1062977070777794724),(694,28318010464902690997973752619012672195767316824068),(699,108202919607636519910301769),(700,421971238626495623837783361260723659489286),(702,1697890048424574996),(703,1062976519612530855),(704,26296424243129542303277076),(708,1071984270166769830),(710,13208364209366676987945),(742,1135017065783959624),(743,108211478896886720403791879),(744,589428548463732511108972005697780283940902),(745,886468435123296017398301794342),(746,107598235323379625314820132),(748,4464580473187864035364),(761,1139536612759666865),(762,1648378493358686254),(763,1648386740299874350),(768,131407076245678),(770,604186074354943536047022735492),(820,1139534414608859200),(823,11400551742402673942569),(840,89767428043307229095829545),(860,1751936540138848260),(861,1121531005711491109),(863,1787965337157812228),(864,886396201694677381888801579044),(866,1823994134176776196),(868,7748447747163028619411),(871,3514653),(873,3547445),(874,1860016886029533206),(883,8781695141208258961583),(884,160950945671151468505186172948),(888,3481959),(889,139104663568468),(891,3514655),(906,3481897),(908,3547433),(911,1783483730447679532),(912,1535760461839237140),(913,1819512527466643500),(923,3416373),(924,3121461),(927,107606942200102011332534308),(928,123709353345052),(932,3547447),(938,38387195256937462955900969),(941,10957658747848140128288),(950,3219821),(958,3481929),(959,3514697),(961,869299194305052829),(962,14610298737421724516418),(963,80273342496875),(976,1026900988382969956),(977,900800198816596040),(980,954843394345042004),(983,3514721),(984,864771401797632064),(985,1134987379439861884),(986,80273342496894),(987,963850593599782998),(989,15385052987366054699085),(990,3481957),(993,31133566412661804285370376),(995,1013431976446255264),(996,128150748948012475185659933),(999,819735405523927094),(1009,1008886589873487968),(1011,7261949420530040974526888299388969),(1014,74357940935341590908985522),(1019,126034354072493372836585513),(1021,1134992872366907445),(1022,3416445),(1024,136903425425460),(1026,3383679),(1038,9076798003793396162710),(1039,8449581680390435315848),(1053,544991085953957961),(1061,12545173125541331902493),(1065,1040449725517078678),(1070,711649014467035166),(1071,117658348167263),(1078,1002839641639843438053548269609),(1081,257522057164172478927826354196),(1082,1117012568181407864),(1083,125359358943332),(1084,1062977070844739758),(1085,1026940575633997924),(1086,118207634505854),(1090,1396163716931960851),(1097,981897982155661433),(1105,4464580484184322654216),(1111,1062977069301235887),(1112,11437373174605322534943),(1120,119989023840511190087385094),(1126,8560329705973257527462),(1152,11437553330685045284895),(1154,16912425057),(1155,1139538264443338948),(1158,123153691910240),(1160,1026930674659663941),(1161,8560262142083443769513),(1162,100059920719903),(1163,11437553313092523515926),(1164,1026930674659958889),(1165,16912425025),(1167,1116972980930379896),(1169,1135030259923492960),(1178,31133308234815862091358239),(1201,1135006070667681844),(1212,1531279404750774345),(1221,1013423178742210624),(1225,12618036868861838114889),(1227,1139547059461750812),(1228,1540282755446382614),(1229,3383639),(1230,3383607),(1231,103374594981762692249214998),(1232,1396149973036736534),(1233,11437373172956055117855),(1235,8781695141207319584934),(1237,73752444949314405024301189),(1238,8053588008),(1241,119305065365576),(1244,11400380605617169367072),(1246,106113677393950),(1247,1139547611433074904),(1248,1121531562716569813),(1250,1121530463137759433),(1251,119303454769224),(1252,2548021),(1255,3416405),(1258,1108009217821393055),(1268,8191070527389791600782),(1269,9187541525778134745284),(1270,1387138925356941332),(1271,136905774579798),(1272,136905640345652),(1273,4295393320),(1274,99515802566740),(1275,81922072674356),(1278,136347831435361),(1280,7969709598504874213511),(1281,8560262140434176327816),(1286,25692699239112873404039188),(1288,257522057164249056065618214932),(1289,8302007728900270194847),(1290,3514709),(1291,810736450055700532),(1292,88521222914112),(1295,8302007728899599098006),(1296,3383655),(1297,13171443699621292458022),(1298,1139541563179573456),(1299,131407076188334),(1301,118207634505758),(1302,16710549556),(1303,136903425425462),(1304,11437553318590417354790),(1305,1387154318989631508),(1307,9261373529272213880982),(1308,851279296895164548),(1311,1387141674270367780),(1315,1396149973036736550),(1319,3514711),(1321,89464348029142593159110694),(1322,11437553318590417379366),(1323,1531270608053510173),(1325,107598124629397786098835497),(1326,8412616123095850721344),(1327,9003056068993060806852),(1328,1540282755446382662),(1329,100067437764742),(1330,1031442526463664276),(1333,1531279404348096585),(1335,1697903792319922196),(1337,67102393593621030745907350),(1338,74357940935341591244529842),(1342,864783495955488808),(1343,26297162157928486757777430),(1344,1135012667737473121),(1346,136901345394752),(1348,1396146124611698710),(1349,8560320698775009263749),(1350,1121524414547656776),(1352,136905708339413),(1353,1396198901304148006),(1354,15975159621249294188566),(1355,11437274089915827929119),(1356,1139548161053663293),(1357,9002984003701568995476),(1360,32038895664264827462058000),(1362,3456759802610970310560007358970267057571020804),(1363,74357239914028594649227462),(1364,9076811514592278274246),(1367,732891939054826197901231071249),(1369,1013428677844263072),(1370,13208337187767704928294),(1371,8560302678878136598664),(1374,1135024764445753439),(1376,1035937873579024425),(1377,999917878962151559),(1379,1135023662853726292),(1380,9076843046387410083975),(1381,13208332683068834390054),(1382,8338896686504523645000),(1383,1040457422433992870),(1384,99135754491495030840434705),(1385,100063947726902),(1388,74357940935336641697374386),(1389,15089819494550180372486),(1390,123160269275294),(1392,9003056068993060806857),(1394,9076870068535266418886),(1395,9297978755151536250903),(1396,9261364533069014925476),(1398,108202698242201285109932073),(1399,9150589481488032718968),(1402,119860593524862),(1403,8412679160296561352741),(1404,7969961827575153287318),(1408,8523395679932775022793),(1409,1639378441399271473),(1414,11437229051170506792998),(1415,1071984268623061157),(1417,13208337187768711176199),(1419,4464580495730872451108),(1420,1008926177124515936),(1422,28992020584),(1423,13134568226422474448964),(1425,138551351042169),(1426,108312969494662),(1427,626471413061271037147977580700),(1428,10920940888539839766533),(1429,11363649242107862130708),(1430,1040449725718405270),(1431,105561237233728),(1433,169880385658900),(1437,106114751381520),(1438,1040449725315408017),(1440,11363649243207575085076),(1442,981902380337037398),(1443,1116998269093740641),(1445,186923084324932),(1447,1139547058992291960),(1448,136347495702593),(1449,13208332683068297371689),(1450,1040453574143418569),(1451,8523368657784785150088),(1452,1117012568382709880),(1453,1135043454063018081),(1455,604183655912936430039030988932),(1456,67),(1457,100062068219958),(1458,105561505669184),(1459,549710667369995835210221011076),(1461,2941239),(1464,1121523315305422983),(1465,8560262142083443769477),(1466,574473094970082798742581878982),(1467,1396198901773951014),(1468,767589927709886204974876516390),(1470,8523395679932774531204),(1471,11437445226701466550279),(1472,9187451443338951557268),(1473,1932090974889607188),(1474,1044961021591658672),(1475,9076798002144061571255),(1476,950370032092782724),(1477,4990042280206309504225034221305990),(1478,12953042998),(1480,11363577191111095369757),(1482,9003056068993060610221),(1487,9076770979996407218326),(1490,37480722203628425615786021),(1491,1062977070509400240),(1493,1531279404348022804),(1494,1013431976446206112),(1495,1013431976379097248),(1498,1387141674270367764),(1499,9003056068993060544676),(1501,3136315820688974168093),(1502,1013431976446263489),(1504,20871848040),(1507,68009715161149554038136982),(1510,981901280825409620),(1511,11363649245956354228265),(1512,139105000005820),(1515,1035941177416278159),(1516,22079807592),(1517,11363757329598631878676),(1518,8523368657784919343254),(1520,1067452079008948356),(1521,206716307021865),(1522,8449581680390569533588),(1525,116561655931045),(1527,8302034751047723122833),(1528,2924853),(1529,9076770979996205965462),(1530,36875853429412795251048468),(1532,9002984002601856114836),(1534,15385134050509878386741),(1536,136905574113496),(1538,1121531563521908952),(1539,9076798002144061571207),(1540,232751467765222564116929134614),(1541,1139547610493419735),(1542,708130114626322905633826979857),(1546,1013431976379072695),(1547,206716306792489),(1548,70126220906298579530875015),(1553,9076770979996205891767),(1554,36573843357957120254713887),(1555,89464348029142593159110664),(1556,36573843430014714292641833),(1558,206716307038249),(1559,17613609726801645310645872814238875652),(1560,11437445230550093045801),(1563,574474002033395896488501248134),(1572,1134999473597915176),(1574,138551418126390),(1576,8523409190730717511876),(1581,105557411676212),(1585,74357498236005667501957255),(1588,7748786679090853332252987182530606),(1590,1031448023216472260),(1593,123158255108150),(1596,119688342168844044039979074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2723172 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137c1ad823b14a5 0x6a461881bd063e 0x1c640b282ad11c6 0x198c3f987e90e92) (w 0xbe6454897f00f6 0x2bd40ac8b3b0201 0x1ebc27985030452 0x1fc438c82131336)) (q (w 0x198c3f987eb0fd2 0x22a432582f90226 0x4ec2828851057e 0x25d2114c6a501b2) (w 0x125c1ad83650be6 0x6a46188297063e 0x59415688e304ba 0x1fcc3f487491442))) (q (q (w 0x22a44bf807b0cc6 0x21dc557893a85f3 0x8ec59d85f30306 0x594156810100fa) (w 0x1c64279850315ea 0xbe408986630fe6 0x4ec28282290a22 0x1a9406c82bf1152)) (q (w 0x1fe29e864b00fe 0x3664c786a911f1 0x36606c86b1165d 0xd0c4d6407f80fe) (w 0x4ee49a88de8227 0xf2c2fb80230fb9 0x6f4113853f0a2a 0x6a40838c310b9e)))) (q (q (q (w 0xab449d88e30742 0x28844cd89250996 0x1fc43a487190efe 0x1ec33187f30fd2) (w 0x1fc4bf82bf1152 0x7c45e740238d4a 0x192c173809310ee 0x1a9445482730a7a)) (q (w 0x125442f823c8307 0x60c35288a910d6 0x1b4c109899b0f5e 0x1fac3f487f10e32) (w 0x24ec2d28c170fe6 0x1fc35288a90996 0x5120c1c2bf0046 0x51613982e70126))) (q (q (w 0x17cc02c8c2710ed 0x2bd4080823b1676 0x51428284f30a06 0x9743f987190da6) (w 0x24ec47185a5182e 0x22a432584cb055a 0x1a940118183057e 0x4ea011c07f0a7a)) (q (w 0x229401e89b3055a 0x4ee43382bf0a2e 0x265c28b81510071 0x4ec1fb8981123a) (w 0x263c1a189ad10ce 0xc1c07884088073 0xc5418482eb0546 0x174a09dc03902ca))))) (q (q (q (q (w 0x30c404787450de2 0x103c0d4835b063e 0x51628b83a10b3a 0x1640c385a30229) (w 0x209c4b881590896 0x40411d82570be6 0x21340c8814512f6 0x229446f813b0a0a)) (q (w 0x59415f89b3055a 0x263c28b864b007a 0x36403f80230072 0x1d244cd899e8047) (w 0xe633187f30fd2 0x364352802302a9 0x40615b80d880ff 0x8e011807f1186))) (q (q (w 0x1c643698b291655 0x61c13f815b0f82 0x1fe0d4825d0b2e 0x1afa08ac5bf0991) (w 0xcc438f8aa100aa 0x2214131825b03f6 0xdec03f8a47039e 0x6a434887550b2e)) (q (w 0x61c145830504ba 0x4ee161802280ab 0x2f3a0a2ca7d1151 0x55612e807f1532) (w 0x5664ba86a911e1 0x23220adc22111e5 0xd1c5e7418396c6 0x9743a486d31862)))) (q (q (q (w 0x21b45818a52837b 0x17dc3ea87db0eda 0x16345a986c10816 0x6f43e087cb04ca) (w 0x61c0d4825d11fa 0xe020f8c07f0b2e 0x171c0f886a900aa 0xacc0c1868100fe)) (q (w 0x32433341838046 0x60c0ac81f18b6e 0x192c2668c0102b6 0x56609d81450046) (w 0x56404ac0951159 0x4ee01182c50276 0x29fc14b861d00ad 0x8c15e813a80af))) (q (q (w 0x4ee27c89688047 0x97463941598046 0x98c0db415b84f6 0x56c12e825b13da) (w 0x258448587490da6 0xab446a8b1d02b7 0x1414421889b030e 0x22e44b2895d03ba)) (q (w 0x60e27c81590046 0xa0a08cc1191655 0x16445141dd97e2 0x115c49688210742) (w 0x17f4308844508a2 0x1c427985031632 0x24c1ab82eb12be 0x7ee44d85dd0c96)))))) (q (q (q (q (q (w 0x57c1ad83a912bd 0x56c480817f137a 0x1fcc3a482ad11aa 0x58c2f985a50cc6) (w 0x226c2aa864b03f6 0x25942ee85051086 0x10f4308415b9172 0xbac18381e082c7)) (q (w 0x13e40ad41e18612 0x56601181590306 0x291a0adc25d0bb1 0x1a9c4b441839782) (w 0x2594110c8ef03f7 0x56627c81590046 0xe2113c1a91595 0xe629280d1066e))) (q (q (w 0x5644b486a704f1 0xafc27c802312ca 0x56601189650442 0x8a627985031631) (w 0x8f612a88af05d5 0x244a0acc4f902b1 0x18742bb42798b6a 0x1f2c113427f9326)) (q (w 0x22e44af81bd837a 0x192c26682bd1802 0xa8e011889b02b2 0x226c45c837f12bd) (w 0x133416282bd1802 0x204c408890b0c96 0xabc46a42f992ba 0x1a0447786b705f2)))) (q (q (q (w 0xabe01181590cc2 0xa8e0ac82c50545 0xa8c17cc2b311a9 0x210c4ae8159055e) (w 0x8c49680230a0a 0x16dc0648a908547 0xb140ac82a3057a 0x272452a42a382b2)) (q (w 0x18bc477896902aa 0x22e40d481150586 0xacc15e889b11aa 0x257c4ae864b058a) (w 0x56433082a3020a 0x27aa011c023007a 0x16f426486310bba 0x192c15180230712))) (q (q (w 0x2532011c4f902b2 0x416011803d0d4a 0xf408282c31291 0xf4011893f0046) (w 0x23ac354894c820b 0xf4011893f020a 0x5661628948820b 0x27b413d826304d5)) (q (w 0x240c0c3825b04ba 0x14c42a5426b807a 0xadc45a427b88a6 0x1d2444b826b0547) (w 0x41433187f30da6 0x25044a4894d0b3e 0xabe011803d1252 0xabc189c2ad11a1))))) (q (q (q (q (w 0x225a157c023007a 0x1b4c3a4803d04d6 0x2532135c6630fe6 0xcf647583158d4e) (w 0x8c01e8949055e 0x1a9c15f88ea855f 0xabc01e8023129a 0xabe01e80231292)) (q (w 0x19040de81e31285 0x8c01e88eb112e 0x250449482c31002 0x414011803d055e) (w 0xabc01e8023145e 0xb520f1c2af058a 0x305c3f48a21156a 0xa8c0d483a10b4a))) (q (q (w 0xf44a688971252 0x135c4a183130046 0xf4011894903c6 0xf40118949067a) (w 0xbbc064813e855f 0x114c30a860b0462 0x17742db81c90262 0xabc08281e30c92)) (q (w 0x4c209fc023007a 0x16ec12a861508a6 0x4140f1803d0bba 0xf419e8023027e) (w 0xf409f81590046 0x6a42e8413f8046 0x11445e641c98e32 0x20fc30a850709ea)))) (q (q (q (w 0x1fc02a823b0bae 0x225c09f89450eaa 0x156011803d0686 0x16844a6826b0209) (w 0x8c01e88971282 0x78e011803d0546 0xae44a180551169 0x78c4a480bd0b7e)) (q (w 0x2504082853d027e 0xc4c011803d129a 0x4a202ac023007a 0x1540f1c1110422) (w 0xcf402ac105027e 0x552108c03d0046 0x199c31788010cde 0x250c4a68329151a))) (q (q (w 0x1bcc4a480bd099e 0x14f409f83c50422 0x1544758105112e 0x2f601e80231282) (w 0x1bcc4a484cf07b9 0x4fc05e88d10422 0x2f6011803d020a 0x18bc318832b0191)) (q (w 0xc544a485bd000e 0x15447580bd0c92 0x41409f8023007a 0x2f60ba820080ab) (w 0x1544a686a711d6 0xf4011813f020a 0x154011803d02b2 0x15602c82248047))))))) (q (q (q (q (q (q (w 0xc02082c5af07d9 0x3c115801506da 0x4fe28184f30026 0x7ca0aac4cb17c9) (w 0xad446341598196 0x1054208856283e7 0x25fc2cc893a8403 0x114422d800e8423)) (q (w 0x9ae0718852844b 0xdd443986211421 0x452151c1870b46 0x543c341158c8a) (w 0x2b92157c013001e 0x18ac25142b58bf2 0x13bc27e82ae8573 0xb565198484855f))) (q (q (w 0xfcc22d8601161d 0x68c617430183d6 0xc5607182a08627 0x252c4b9817d1271) (w 0x15f4331417d92ce 0x1340dd432b85ea 0x1a1a19ec5870b0a 0xbfc055827d0e72)) (q (w 0x23e4086840c867f 0x219c012898d0d46 0xddc506402591be 0x18942534347830a) (w 0x97421084e886af 0x8c476436591be 0x22d401e88b686ff 0xe3e1d784a28703)))) (q (q (q (w 0x18421cbc375163d 0x29bc33143c78872 0x14b425b838e87bb 0x12dc296806e871f) (w 0xd9c18d8c5080df 0x4c00a800f026a 0x13f40a943ed896e 0x255c2d089508803)) (q (w 0x197c61144099132 0x2d1401e8bcc8817 0x128c31d858e881b 0x4c1e0440f8cb6) (w 0xcdc54a44158862 0x97451581a90fe6 0x54c09a8087182e 0xd2c1cc800f15ea))) (q (q (w 0x31427784fd09b2 0x1d2448b8af4884f 0x30c3f980c51456 0x1942d2825d0cc6) (w 0x540078153010e 0x13641a583990026 0x13f425d8175055a 0x2acc16184ef0a02)) (q (w 0x109a032c4bb02ea 0xdac5b384a30cb6 0xcec009801506d2 0x13f425d84550a8a) (w 0xbb42b640c389de 0xa545da81a7018e 0x6140c38181148e 0x1fcc53787490da6))))) (q (q (q (q (w 0x97405583370cc6 0x5c57a885d0b4a 0x540078153010e 0x136415783990026) (w 0xc142a58a130a5a 0xb0c25d8175055a 0xabe277850109fa 0xb0c15680c300c9)) (q (w 0x14b41a540c38902 0x5d4061854b055e 0x2fbc03240c38976 0x5d427c81310a5a) (w 0x2fba032c0c30976 0xadc03240c38a5a 0x189415c4065857e 0xdec19b8a468263))) (q (q (w 0x21ec0d4885d00da 0x5c0a9852f056e 0x2f40e18c6d07da 0xc6c1b38af50a02) (w 0x3c00a8013010e 0x13bc03284fd00de 0x2eba00bc2ad02ea 0x28da032c52f02d2)) (q (w 0x8c5ad406d8c5e 0x12a42738538810f 0xbf40b04153894a 0xabe35387b482c3) (w 0x92402c875b03a5 0x11b428e89928573 0xcee01188b685fb 0x190c2b48be113d5)))) (q (q (q (w 0x2dac11344278b6e 0x177413842279862 0x10941cf83ca84e3 0x10ae05288c0884b) (w 0x51a217c46b0909 0x10c41e044358876 0x1cd41f2873a888b 0x12e425143e584ba)) (q (w 0x37c50f444d8cae 0x16cc11a44558976 0x16c53044578caa 0x14b4603405b873a) (w 0x117e2948c0688b3 0x124a236c0231319 0xec45ba446f817e 0xbfc5dd44718b66))) (q (q (w 0x84c2ea8482890f 0xaf44634497939e 0x132635789908937 0xee415a44cf8046) (w 0x82c10a8878856b 0x191460044d583d6 0x126e24d898e89b7 0x25fa26fc1a91511)) (q (w 0x16dc26a44eb9802 0x1426357896889ab 0x67c266826109a9 0x207226ac2730336) (w 0xe8402b45158a66 0x133c4ad40578352 0x2fc019849308e6 0x23f4266864509aa)))))) (q (q (q (q (q (w 0x4ee09d84d58586 0x2bd429884530671 0x21ac0b384f709da 0x1cd44ce88b10a2f) (w 0x4ec4c882f7147e 0xb0c47e817f04ba 0x238a28cc4d512d2 0x30c4275451f8566)) (q (w 0x21ac39a8915133a 0xbdc23989d5147e 0x14644c8895b13de 0x25a428f828b0276) (w 0x133416188fd09aa 0x263c322817f1152 0x4ec162898e8277 0x22a209dc94d0936))) (q (q (w 0x8442d285530366 0x2bd20d9c93b0b22 0x126e296852909ee 0x6cc45481950f69) (w 0x2bd20cac93b0b4a 0x264427985030ab6 0x21f425541b38d56 0x133627b84ed15ea)) (q (w 0xbc26681b312d1 0x6ce4a6813b14ca 0xcae19582ad11f9 0x238c266c1df13d9) (w 0x2ec0ca88510656 0x253404f80b513ee 0x6560d9813b02fe 0x4ec27c86ad1321)))) (q (q (q (w 0x2ef447e432b929a 0x12945be84150656 0x6cc5fc849b09da 0x12d4249803310fa) (w 0x2534327819508e6 0xe6c567897e8657 0x73c1e681a10352 0x1fcc3f887190efe)) (q (w 0x238c45485a5182e 0x3f415682bf009e 0x16945ec8ad08937 0x20ac22582bf1152) (w 0xdbc0bf849b02e2 0x12d4249803310fa 0x36449d864f08e6 0x19844a681b3032a))) (q (q (w 0x5c619589690276 0x65621c843d0949 0x120d9cc3112fd 0xcc01784930c96) (w 0xcae23984b510fa 0x112e32d83b9154d 0x126e27b84ed001d 0x135627b84ed15e9)) (q (w 0xcac4b484af0896 0x1714587432b88e6 0xe3c0ce84310872 0x14b431286530262) (w 0xcc017849b0926 0x11cc33084af10fa 0x12d4249432b8656 0x11cc35589910c96))))) (q (q (q (q (w 0xbc019832b12d2 0x4040cf432b90fa 0x40609d81710cc2 0xb1c18a857f01cd) (w 0x14e4209813d02ca 0x129c270843715ea 0x124c312862d0952 0xac23984b501fa)) (q (w 0x82c10a802f0066 0xcc170819d03d6 0xcac330853d0202 0x39e4a6813b02e2) (w 0x126c249852d06ad 0x4062578473005e 0x2bd43da852d0775 0x124c27b84ed016e))) (q (q (w 0x11cc080819f0ca6 0x27d40cf4101895e 0x39c4b481010066 0x25340b8813b0656) (w 0x13b425581be827b 0x194c09e8bf916be 0x12bc0808033033e 0x4ec19580e712d2)) (q (w 0x39e0b8894d08e6 0x2d7a080c54f162d 0x25a209ec033091e 0x13b42798005800a) (w 0x25fc06a8100833b 0x67e4ba817f0203 0x10f41f081d50b11 0x67c5aa85b50866)))) (q (q (q (w 0xe0c0ce831b037e 0xcc1b78473027a 0x2d43da413d896a 0x11cc32d84a9077a) (w 0x40409e848d0066 0x39c1b7897502fe 0x4064a6813b02e2 0x40209ec54f10e5)) (q (w 0x2bd2019c03310fa 0xf64228845b09c2 0x35425883b316aa 0x135206ac5911232) (w 0x23f44b481751566 0x253409d86ad0d56 0x238c4f681f28203 0x1b4c04f817f0556))) (q (q (w 0xcc06a86630fe6 0x253409d817101ce 0x13e4249896901b2 0x198408089910c96) (w 0x253409d803308e6 0x35648d88fc8067 0xce4a684b50065 0x1d02073c42d0bed)) (q (w 0x8c002410185fe 0xe2403c400592b6 0x193c03d85a51276 0x5c645481fd0382) (w 0x5fc04f828313ed 0x256c011891a833b 0x7dc0cfc13b0066 0x4ec0198004837f)))))))) (q (q (q (q (q (q (q (w 0x4e60cf8138800b 0x1fcc3698101147d 0x5c415688e30cc6 0x26440bf819b042a) (w 0x3a2080c2730046 0x126c07e82ad04f6 0x131c4ad81010056 0x77c0ce402b82ea)) (q (w 0x214410a82ff02e2 0xac01780bb0336 0x6fc002813904e6 0x8c4c8819f11fa) (w 0x253409d803312b6 0x71454980fc800b 0x61c09e402b809e 0x3a6294881c8067))) (q (q (w 0x11ba080c3b318a1 0x6a451141398716 0x4ee2cb854f04ca 0x2f3c09d837907c9) (w 0x16fc605413b84ba 0x1904087413d897a 0x1bc455a84a0821f 0x6a42ce829b011e)) (q (w 0xe840688525114e 0x6762f383ea82e3 0x67e2ef85bb0c29 0x6fe18d83af001d) (w 0x11040e2c6a3118d 0xd2c0efc8c503ab 0x1a8c22041f388a6 0x7cc09381de83ef)))) (q (q (q (w 0x7540f888c4824f 0x77e32184d3058a 0x7c603780ed0955 0xe020f9c1f71189) (w 0x12540ea88c509f2 0x14b41a581f283ab 0x75646381d5116e 0x231c35180231189)) (q (w 0x26745bb41f38882 0x7441cd870f094a 0x22cc0d480590f86 0x302c09e88bd0b22) (w 0x71446289f11802 0x92419381f3116e 0x215c40c8441145a 0xb14093835d1116))) (q (q (w 0x7540ef88bb09a6 0x7162db84b2824f 0xd2a04ac2c30129 0x49c45c41d59566) (w 0x11142a54095812a 0x195c2968459089a 0x190c60241278972 0x7ce25c865703bf)) (q (w 0x18020fbc3a50799 0xd6a105c60b049e 0x191410f427b85a6 0x82e1058614843f) (w 0x298a14dc39b020d 0x1362c28587009a 0x242155c5d70d0d 0x116c5c240918136))))) (q (q (q (q (w 0x93c17585f28137 0xad632d82b4858f 0x8ac169c5df00f1 0x11cc25a84a285c3) (w 0xc6e35288c6862b 0xa5a195c65f170d 0xd2e310846b0626 0x20721abc65b0629)) (q (w 0xde632b84c101be 0x2e221c0cb1316fd 0x169c15a438380be 0xf4401b83ac856b) (w 0xef45ee40378796 0xe3e16288a68717 0x318a1d2c52b015d 0x2e521d6c65d076e))) (q (q (w 0xede2d586510aa6 0x2bc0fa847d0fd9 0xeee32e828104ee 0xeea14fc29f0d91) (w 0x1ecc32882690bbe 0x16ac2a983ad04de 0x8dc15043b7876e 0xeee32e81b50dce)) (q (w 0xf4600a8ae1077d 0x19442a988cd0872 0xfae23e847b0022 0xe54216c2810029) (w 0xa142b485650832 0x19442a9865d0316 0x11ec23b8639001a 0xfac2c3400d88fa)))) (q (q (q (w 0x154c32e800d053a 0x10e407283d0801b 0x4446685870542 0x3431f82df0cfa) (w 0x194432e855304d2 0x159420c842c8023 0x2dc14382670ad2 0xb8c33e8011053e)) (q (w 0x154c32e800d0c7e 0x7d2006c65104d2 0x19442a981b5172a 0xa1c5db4011801a) (w 0x9a404b83bb03ea 0x25e2a9800d0ca2 0x65c2b282170511 0x25c18680b78ca2))) (q (q (w 0x154c32e800d0022 0x11fc56c400d84d2 0x17841fd828903ea 0x9bc2b283bf04ce) (w 0x46328800b0332 0x19441d685dd0c09 0x2143db40978aa6 0xa9400680970f52)) (q (w 0x22a42d2893a810b 0x39634f894c812f 0x1ed20c5c6a31275 0x1a8447742178d3e) (w 0xefc46642858d46 0xbbc0da86e70bfe 0x66413782670512 0x9a42a980850016)))))) (q (q (q (q (q (w 0x441b440858ca2 0x161c2c286e70372 0x3413485530cba 0x99c1d683668023) (w 0x65c05b85690062 0x3432882690aa6 0x18fc271847e8063 0x233402582a105be)) (q (w 0x9a42a9865d0372 0x247a05bc00d0ca2 0x1ecc15482878d3e 0x3405b87b5053b) (w 0x21601881f5010a 0x17e431f84e3001d 0x99c1c8828905b6 0x2140cc826f0ad2))) (q (q (w 0x9a42a9865d03ea 0x21601880110ca2 0x12c1b4826f077d 0x6d42ff83bb119a) (w 0x341348553010a 0x19445ca40118022 0x8ac52f8012810b 0xa8416f863f08ea)) (q (w 0x9a42c183bf0096 0x9dc04281f50ca2 0x17e432e80110aa6 0x1414387b28097) (w 0xd9a05bc1b90332 0x2da115c5691516 0x8ac24085dd0552 0x34025858b0372)))) (q (q (q (w 0x197400885530ca2 0x6e41158b250ac6 0x19442a9804b0b16 0x12e32e8011001a) (w 0x6e41b481990455 0x19442a985870b0a 0x2de32e8011001a 0xf6426186a10fc5)) (q (w 0x158c2ee8603076e 0xe2409b800506d2 0x2dc02583ad04de 0x19442a980110902) (w 0xa740ff4011801a 0xfd41ff83030b0a 0x8ac0cc819706d2 0x44239863f001a))) (q (q (w 0x194432e855304d2 0x19741de8c628097 0xe442fc800e816f 0x177414e413786ce) (w 0x158c0cc83f503fe 0x7d453a81370ad2 0x162c2c281b50062 0x3432882690cba)) (q (w 0x154c00880b70096 0x3c53a81a4826f 0xda40cc85690722 0x1944134865d0062) (w 0x154c05b804b001a 0x169c00881370772 0x65c18c8288801b 0x119c24340118ca2))))) (q (q (q (q (w 0x252401e89568063 0x2d405f83f88097 0x1e45f58270816b 0xf0425440b78bba) (w 0x12ec294854a826f 0x13b427b8874832f 0x6d63208c00834b 0x133a0dcc4f90451)) (q (w 0x14cc1bc42298d52 0x99e268835e8457 0x26a134c47908bd 0x12dc080409b8b72) (w 0x24e32480928203 0x11c2137c25d05c9 0xdd424b427787e6 0xce2cb8032850f))) (q (q (w 0x72202bc59d00ad 0x2b41a341c98b2e 0x1a60a680688513 0x25f214ec3630695) (w 0x2c8a14fc9390b32 0x352150c03d017a 0xf415082a5817a 0xf41568b228553)) (q (w 0xb7e0ba81c285b7 0x27b403b81c71109 0x1e543a482630da6 0xe9416f407784ba) (w 0x21a41c28b2304ce 0x71e01e88c5021a 0x213c046828f0f65 0x13442a8834503ae)))) (q (q (q (w 0x429e80770156 0xc142b7855508ce 0x21a44c282a9114e 0x231416d88e1021a) (w 0xa3a03bc69f007a 0x31b442787b30762 0x23140558551068a 0x23840e38077090a)) (q (w 0xb6c233803d0d3e 0xf415b8b2280ef 0x75e1c282d2838f 0x2bd203bc1c700ed) (w 0x62603b82a90312 0x183c2c3822d0679 0x214412e8486838f 0x13fc4c888e3118e))) (q (q (w 0xf40c481d70ca2 0x1c820c4c07708ce 0x88c428848505fe 0x5fc27f8991118e) (w 0x19741408af50496 0x119c01e8189001a 0xb7a006c0770aa6 0x1ab447e818989c2)) (q (w 0x1dc006803d1322 0x1ec01e82a4801b 0x166c4be40778002 0x4150869f114e) (w 0x3403b800d007a 0x25cc2d088a6801b 0x1ee15281fc80ef 0x1a7c59180bd00ed))))))) (q (q (q (q (q (q (w 0x34000803d00f6 0x1de2298442801b 0x1ee01e82bf1645 0x1ec01e82bf01a9) (w 0x24e42d288a680f7 0xf4006807b0d3e 0x403d80970002 0x1a7c14f4001801a)) (q (w 0xe141f6400d8422 0x15bc08082b5008a 0xdac20587ce80f7 0x2c340e6409786d2) (w 0x36c07087e2817b 0x17745748bd0839b 0x6443941d78c92 0x28fc0e783e50036))) (q (q (w 0x153c12e81a90d22 0x2a40e34019830e 0x196c2c281990326 0x169c03c815f0aa6) (w 0x104c50940798ca2 0x57e01189528153 0x12ec4a5800112b1 0x2e4447d4193898e)) (q (w 0xaf404a41998586 0x7f622980ae838f 0x122131c41309da 0x98c19c40498b7e) (w 0xd44124838e84c7 0xa3e5c887370eb2 0x20a214fc4130a95 0x5cc12e87fb051e)))) (q (q (q (w 0x213c4c88329038e 0x238425c854b0296 0xa3c0ba88fa851f 0x252a147c4b90a96) (w 0x134c26d42a189ee 0x252c1e481c6854b 0x21a40b8897d054a 0xca4288838f0382)) (q (w 0x30044be42a59322 0x2e4427f884e8553 0x31a43c242d38e6a 0x201412d8499073a) (w 0x2614169899d1336 0x2bc20289910652 0x1444152852b0a62 0xa2449081590fae))) (q (q (w 0xe3c23381c704ba 0xe84047899285a7 0xb6e23381a90b3a 0xb6c16983211331) (w 0xca4288838f038e 0x89c15442d39322 0xa82154c329071e 0x14ac29880af05a6)) (q (w 0x59c13142a1854a 0x9844be817110d2 0xe3c0e082a912e6 0x231432283290542) (w 0x28020b8c94b057a 0x121411a809f1592 0xe6c32a85530b52 0x70410c849d12fa))))) (q (q (q (q (w 0x86642784670516 0x27a411a843b077d 0x154c2d480911592 0xf32048c6430caa) (w 0x1d1428e877d0412 0xe8461882db063a 0x13c048897d0b3a 0x27c05580fd109e)) (q (w 0xa2c24a81c1130a 0x97410d8481078a 0x32c0628467118a 0x113c28e811a8123) (w 0x16741d082db063a 0x25f208dc4670352 0x32c048811b04c2 0x231412e821b130a))) (q (q (w 0x25cc0b3838f08ce 0x293c5c882188123 0x1d0c3a38737139e 0xe3c4b9809109d2) (w 0x21a412e83290542 0x24615e88c5021a 0x61c2d182870e85 0x162c1cd83cc8237)) (q (w 0x18a4332877b009e 0x68415487f701fa 0x13a452a8177018a 0x294362811b04b6) (w 0x25f45068655013e 0x168c0c3822706ea 0x21a414481670122 0x231412e810d0436)))) (q (q (q (w 0x24844c28467057a 0x134c0b88329071e 0x24627b80ae809f 0x20a412481570dd1) (w 0x16cc35d83e300c2 0x2674618897d138a 0x1fec05581990e6a 0x2bc27f8417109e)) (q (w 0x974269838f0212 0x238419482bd118a 0x264416188fb0566 0x29429583ee814b) (w 0x2960b384d3011a 0x2944a584ed0121 0x2460b384d3011a 0x2a45098431015d))) (q (q (w 0x59c26984550456 0x238402788fa814b 0x24e4027c2b30586 0x2944ac89910122) (w 0x29630e8b828123 0xc3c4be8b7108ad 0x704314864312e6 0x3fc606410991c2)) (q (w 0x1741fc8829013a 0x14ec07a80ef00c2 0x18cc31a84e107c2 0x16f40e1855108c2) (w 0x25f41878973000e 0x5b41cd81090112 0x664233884f0942 0x97416188fb09a6)))))) (q (q (q (q (q (w 0x13c49c8ae7157a 0x293c37b87430e6e 0x23144ac89a30e8e 0x264419b838f057a) (w 0xacc470809110d2 0x5f407a8be4800f 0x1864a5893912e6 0x2cac13785971651)) (q (w 0x6a408a863300c2 0x1c4a5821f12fa 0x1d1439b87150de2 0x13c4d189390e86) (w 0x134c1c7853d12b2 0x2444348991066e 0x231415988e104ba 0x3b45f94007857a))) (q (q (w 0x13dc057844b024e 0x11cc322804909da 0x13e003865709a6 0xacc0b68547051d) (w 0x186027894b000e 0x25f411d85ad0c29 0x26743ac8c3106a2 0x2e440a787350e6e)) (q (w 0x13fc20d884f0ff6 0xce40cb852d015e 0xb0c47d838f00c2 0x2444348991066e) (w 0x1c15988e104ba 0xaf4462804f1296 0x213c210829480c3 0x97440e84f1018a)))) (q (q (q (w 0x1842a2841303fa 0x1c32b804f1296 0x238447d88c5066e 0x21a415982c3057a) (w 0x1e26989910122 0x2632027c5591419 0x2632030c0070002 0x264403089670d4a)) (q (w 0x259c4c88a810586 0xb0c47d406180c2 0x2461be83e48113 0x27b204ec5af0785) (w 0x352077ca3f036e 0x263415b80d59646 0x11ac10440f5857a 0x3fe245848508d2))) (q (q (w 0x29aa084c50112b1 0x182086c3730c3a 0x14b460a41158d5e 0x19c0cd411b8772) (w 0x92c1c285510602 0xc6c46140678b72 0x752093c8b9012a 0x55e093833b0976)) (q (w 0x25446180fb1159 0x5c622e819e81f7 0x254461815712c5 0x3ec1a18a17118e) (w 0x19a204ac1270a7a 0x3ee00b80df086a 0x2f2093c43b17ad 0x2f60d187490e32))))) (q (q (q (q (w 0x2ed20abc1e10d1d 0xadc04a41778156 0x6660558bda832f 0x2d120cfc0ab07b9) (w 0x16ec0b8823d09de 0x5c618483070bba 0x210405584f91279 0x254c101892a8347)) (q (w 0x5c44a885930b3e 0x5c6184830705d6 0x226404981e31581 0x1fac33181710812) (w 0xc5c0d18bb50e6e 0x234c139866105ce 0x30a44a94093855a 0x24ac05b831f0b4a))) (q (q (w 0xb1c0f184f906b6 0x24c15688d30c92 0x2cac28081a28127 0x25445f187f30da6) (w 0x234c12e88990126 0x25640cb82bf055a 0x1a9434f88ed129e 0x24e0ba895b0d4e)) (q (w 0x24c4a786a512b5 0xbd44dc827c8127 0x256a05bc0ab04ba 0x5c604988ed0d4e) (w 0x2120d1c3110129 0xe2a042c5530b4e 0x1844a541b781c2 0x24401941d592b2)))) (q (q (q (w 0x2382019c25d1656 0x91430640918046 0x1a1400c41e38c2a 0x2dca0fec07f0b2e) (w 0x3a101c5af0766 0x94c0ce421989fe 0x2adc04e8034833b 0xfcc00584d100be)) (q (w 0x40724035870e 0x13842a5405f82e2 0x39602f81d4813b 0x24ea0eac69f10a1) (w 0xb1c30a421f8d3e 0x24a113c5a70bba 0xa41fc40938046 0x8d6011894e8053))) (q (q (w 0x259a11ec6a111f5 0x1ef439f4245800e 0x94e39e8a150e76 0x13e151861d009d) (w 0x862131c6a30489 0x29452d421989e2 0x1f2414187bd0e7a 0x2960c382ff0156)) (q (w 0x1a141c98b106d 0x6d446488e30d46 0xbe415984d30586 0xa3e26088d2800f) (w 0xb0c46486af000d 0x6d41478091000f 0x1e159800711c2 0xdd42d18187009d))))))))) (q (q (q (q (q (q (q (q (w 0x17e41dc8588809f 0xa3e3238c008123 0x134c01e850900c1 0xa3e542895b051e) (w 0x9f4150c2f70521 0x184599800704ba 0xa3c04a895b007a 0xa8e269826084fb)) (q (w 0x256c148803d0229 0xa9631489c4822b 0x22a45e7826112e9 0xaa6269800704ba) (w 0x48406e82770431 0x18b432184f10116 0x21ac60084d30c56 0xaa439a899d0846))) (q (q (w 0x256c16188fd05ee 0x22e2698007012a 0x97406ec2a1179d 0x16c3c24219800e) (w 0x1ef450a810d12f2 0x1cec39e899b0efa 0x10ac2d182190e6a 0xa8c10d89751222)) (q (w 0x4544b4808b1276 0x97413e809f0446 0xb14454828f012a 0x256c01e806108ce) (w 0x2624003828b060a 0x94c06e405b8902 0x97449d85a3030e 0x1304130408b800e)))) (q (q (q (w 0x22e045897500b6 0x6d206ec3430521 0x16c04589910982 0x22c16288a88117) (w 0x1904264408b838e 0x12f416089c511fa 0x9e2086c05b0116 0x4344b480450242)) (q (w 0x16c04583b3097a 0x4341528042821b 0x22c25e80070516 0x8a44b4404380b6) (w 0x16b425989c112b6 0x23f4021894d0caa 0xbdc5da404381ba 0x34c1d1849e80b7))) (q (q (w 0x34e35480428117 0x3ea06ec6a10085 0xdfc0b384550a5e 0x58411f40fb91de) (w 0x110412e8187141a 0x1e34369899b0356 0x23a452e8a6b0f2a 0x23d4003828b060a)) (q (w 0x119c269826111e2 0x1cf42ab8b82821b 0x2ac19f8bcf17ea 0x9744c5883705fe) (w 0x119c08682670882 0x984478866b000e 0x136c475410d89a6 0x23b4269888f021a))))) (q (q (q (q (w 0x18ac600410d8086 0x3ec122810d13aa 0xcdc477885909a6 0x10c1948331066a) (w 0xb0c18f80070caa 0x1a8c47740fb858a 0x8d2086c0430586 0x8fa08ac1b50982)) (q (w 0x4541224121834e 0x2e44422410d821a 0x1a8c02141159282 0x6ae0868275048a) (w 0x13419e81eb0595 0x5841b08120809b 0x1b4c12d8a471656 0x97414583050e92))) (q (q (w 0xc44764121830e 0x267414a80c5094e 0xa0c17f8bcf0e6a 0x484406869d0a22) (w 0x23ac02685ed0bf2 0x270402186290c56 0x19542aa85ad1802 0x23d426980fb0516)) (q (w 0x223c003825d0d02 0xb0c08682c50356 0x1c13088f0800f 0xb0c08681ab09a6) (w 0x1c3358042800f 0x23ea003c1ab0882 0x134c0d58007036a 0x23ea003c2c3021a)))) (q (q (q (w 0x10e26081b501ba 0x23b401e80dd00c1 0x23aa021c0070086 0x16b432a80431522) (w 0x574143877a8087 0x37606f8af8809b 0x1c06982c30085 0x10e2238b72800f)) (q (w 0x34e009800f06d5 0x2a207dc9cf01fd 0xb0c47440ff82d2 0x48627c8244821b) (w 0xfcc2a5816d0a1d 0x195c554415d87f6 0x6ae35189ac82d3 0xf0a089c6610225))) (q (q (w 0x63443941b585ae 0xebc06e418d86fa 0x88e2d789a68433 0x22a211fcab30801) (w 0x8c45382538d46 0x986089888f1132 0x94e0898253111d 0x1acc339810305b1)) (q (w 0x1ae435f880f0e3e 0x288414a8381018e 0x1cd41208247133a 0xbd45c880b7031a) (w 0x205c41883270156 0x5cc0b6854f10aa 0x8fc44e814b02ce 0x14f4450889103e6)))))) (q (q (q (q (q (w 0x13bc089888f0cc2 0x1c44f89bf0b22 0x229c159888d04ba 0x195c15e809504a6) (w 0x225a05bc2610972 0x94c45380b709f2 0x22a400b8c48816f 0x22a20a5c0b7114a)) (q (w 0x63605b88a50d4e 0x52e0c6814b111d 0x22620c6c69f1151 0x63445380230296) (w 0x22a205bc0b7114a 0x52e05b889b0d4a 0x2dc44d81130289 0x25205bc14b114a))) (q (q (w 0x189c574411384da 0x52e32782e0828b 0x2cb20c6c0d100ad 0x2cc04a423f81c2) (w 0x90615d80948167 0x252123c2a70129 0x9cc0cd42538616 0x30606080948337)) (q (w 0xa320f7c27303dd 0x9cc064426184e6 0x99e13984268193 0x252136c2731471) (w 0x9cc03340118022 0x1e603c809480cf 0x25207ac0f50129 0x944c74085810a)))) (q (q (q (w 0xccc391402592ae 0x1b1437580d7065e 0x5fc0eb40098012 0x18542088566812b) (w 0x104c43a40d78bbe 0xf3c4c7427389c2 0x9de322804884eb 0x12aa13ccad311c1)) (q (w 0x13dc276801501b6 0xa0e351897c84fb 0x12441ed80410051 0xa44d583f88053) (w 0x2b0c1d7813108e6 0x118413e84b70a5a 0x69444980ae8053 0x13b427b82770052))) (q (q (w 0x13f40df402989f2 0x16dc4df404189de 0x11c00c40af8192 0x5c475894d0b2e) (w 0x2bc4a08023127a 0x2524162889709a6 0x2bb2023c949038e 0x1d2451082930c3e)) (q (w 0x182064c7f30fd2 0x3b42524061807a 0xe6c2ba8b788263 0x3260d480c8837f) (w 0xb52043c087131d 0x291a13bc737139e 0x40c189829d0266 0x49408f8207003a))))) (q (q (q (q (w 0x5dc39e86cf0156 0x4bc14a401d88d6 0x33414b4103825a 0x1afc36d411f834e) (w 0x48c08f820700d6 0xddc1b8814d0206 0x11ac343848b003a 0x9dc3a184870c32)) (q (w 0x2854367825d0156 0x5dc36988030e7a 0xfcc1fd850e803b 0x40e55984d880d7) (w 0x17425f80e101f9 0xbc10a819a823f 0x18cc1a789eb1702 0x23b2017c6670c62))) (q (q (w 0xdd405241238586 0xbdc0848840814b 0x1a8c4ad410985ea 0x4b615988d2824b) (w 0x1ef40e7801b04c9 0xba439d83e50e2a 0x4b42cb81a90212 0x1c4a9889915ee)) (q (w 0x71c4ab82c512a2 0x6e4ab812312ae 0x2562084c2c312ad 0x134c0e380af024a) (w 0x255c00d810911da 0x9ba00dc957058a 0x97459582650042 0x253c354895a8043)))) (q (q (q (w 0x6e4ab81230036 0x5c408440af82e2 0x2ee05d81548213 0x48e1568bb511bd) (w 0x5e41c184cb103d 0x104c22880d2824b 0x34e0bc8475024a 0xda2092c5ab1831)) (q (w 0x4b61f183d900ba 0xdb41ef806304cd 0x3040bc8369123e 0x132c06981390712) (w 0xba097c5b90c9e 0x34c32780c1058a 0xbe1c485b90996 0x9740d480d10da9))) (q (q (w 0xab409188df0e6a 0x6d443386af11f2 0x25ec4b2809f01e6 0x21344c682ff0036) (w 0xafc5a34123914a 0xbc4b2898d0246 0x138427284f3076a 0x174009812507be)) (q (w 0x2f9405d80c1025e 0x4b422884610826 0x193c06981390b72 0xbe1c481790996) (w 0x13cc482890d02f9 0xf142aa805d0026 0x114423084130902 0x193c09c85b9025a))))))) (q (q (q (q (q (q (w 0x132c069802f02f2 0x18c130402f8712 0xffc1b683df0a1a 0x104c230802f06d2) (w 0x2ec09c85b9025a 0x5e426580d30182 0x259a017c3890c9e 0x248a02ec905121a)) (q (w 0x8c4ab40bb846a 0x34e25d832a8183 0x12e40b482690781 0x1a8c03041238cae) (w 0x1c1fd8122824b 0x291c01d89a08247 0x273c0ec82868077 0x4be3698176825b))) (q (q (w 0xec17680c70af1 0xcdc0bb89ed1342 0x1bc27e8af48077 0x13e4025413389de) (w 0x3ee0d780fa829b 0x4d20aac2bf016d 0x4220b4c875000e 0x14a443a41098046)) (q (w 0x42600b810882f3 0x58a0bec32f1345 0x6be25681638866 0x50a0dac595072d) (w 0x12ec061414381be 0x7661f28a3e8187 0x81e1f983fb0a15 0xf3210ac6610035)))) (q (q (q (w 0x9dc3f5403f807e 0x95612a80b684cb 0x2bb2134c4bf0261 0x38448f427d96d6) (w 0xdd402640db81b6 0x4012404d8b46 0xbc4964001892a 0xb1405b4025927e)) (q (w 0x7617f801c81c3 0x1ee40568a2104dd 0x9be16e80750d22 0x2572146ca210391) (w 0x1842147c8d50276 0x13cc00942978bc2 0x4bc012429d8a06 0x64083895d0f96))) (q (q (w 0x23544b482bf016e 0x177409f83a6804b 0x9b405b828f01ae 0xf141e0800b057e) (w 0xc1c0d182e7004a 0x17b418b88430612 0xbac2fd895f0bfa 0xafc03840258736)) (q (w 0xab417585fb004a 0x1fac09687f6804b 0x2dc2d0866306ea 0xa045018b1880e3) (w 0x16bc31d84e70706 0x14d42998b18825b 0x2e623080b8825f 0x30da09fc5bb120d))))) (q (q (q (q (w 0x1c43d141a38b5e 0x1e8401187b7097e 0x1b4173834084db 0x2b406281d90952) (w 0x1fc0198a890bae 0x68c09a81a9061e 0x25c14580710732 0x8c3db836d04da)) (q (w 0xffc1fc836b06d2 0x2dc3d0818707ea 0x124c04f84cc80e3 0x1ea432584b5012e) (w 0x8c3db818700e2 0x1e842d0836706d6 0xabc3d84071816e 0x2b632483f080ff))) (q (q (w 0x1c20d1c0230f6d 0xb0c48f87b3057e 0x16442664071832e 0x17742b5826102fe) (w 0x2a6c04f8071027e 0x8c3db84b5012e 0xdb40cb82c3123e 0x1c63d9864b06ce)) (q (w 0x3ae32b80eb0951 0x2a6c07586b1123d 0xd9c27c84b50fc6 0x1ecc325836b06d2) (w 0x1ecc0d180710f62 0x3ae2e180b680e3 0x1fa09fc6a50f69 0x1ecc09f87e30212)))) (q (q (q (w 0x9741878a9280ff 0x25c25481a90f42 0xb1426080b704ce 0xdac1b4836706da) (w 0x21d432b81690f52 0xffc038840d00fe 0x71c1fc83f50f66 0x25e011821480e3)) (q (w 0x9ca09fc4bf0431 0x14bc09741698866 0x52e1f9814a825f 0x6209cc4cb0271) (w 0x61400140198b2e 0x265b080088007 0x2da0d1c251016d 0x16c405b41d98b76))) (q (q (w 0x86612680b6842b 0x2da031c063016d 0x90405b424d8562 0x6ee0e081ba816f) (w 0x9620cdc1c10335 0x1fc48f41c18382 0x1fe10b807180e2 0x85e25f806307bd)) (q (w 0x23c4474802f11d5 0x94619b89a08483 0xb0c3d886a300e1 0x1c63da807f123e) (w 0x23ec476813d11d1 0xb0c479407f8586 0x8640fa4259800e 0x107c5a741a38346)))))) (q (q (q (q (q (w 0x14c01f81ce84c3 0x36201fc77b0e22 0x3ac1f040538686 0x14b40bc406380c6) (w 0x4c007807082f3 0x14b40af400f802a 0x1c12284fd026a 0x2352009c4e10a7a)) (q (w 0x5606280e304a2 0x89423c8add0945 0x12fc095820308a2 0x2df2095c3b30cb6) (w 0x4ac0e68853025a 0x12fc32d83b302f6 0x4b65c58b9e8257 0x6ea09ac3931535))) (q (q (w 0x54430415f845a 0x8b6561829c844b 0xb1c11681630a71 0x9f4618422d8bba) (w 0x61c0ee82dc84a3 0x4b6239812c83bb 0xbc49f828500c1 0x1c54378802112ba)) (q (w 0x1d0c3a287370426 0x97416188ef1462 0xacc46a81a9038e 0x25a4003895f01c2) (w 0x1534155856484cf 0x1d0c12887fd0c2e 0x28fc552809902fe 0x9740d4805b02c2)))) (q (q (q (w 0x41a02dc06105ee 0x28840d68a6101ce 0x97439a899d1336 0x264c34981068133) (w 0x23c3a2861d0de2 0x6a41948a5504a2 0x1c4af83a10b3a 0x23bc496896905f2)) (q (w 0x38413381c70586 0x259424a80ba81cf 0x253c05dc96901ce 0x41e2ee805c81cf) (w 0x9461e289c716e9 0x9445aa812f15b9 0x41c07b83b3020a 0x185420c80bb02e2))) (q (q (w 0x7ec47782550b22 0x2574113805c820f 0x23bc2cd85a112be 0xecc10b425183f6) (w 0x8d42ee80f704cf 0x95430a810700ba 0x16440fd88ef04a2 0x18340128216820f)) (q (w 0x164407b85dd0222 0x2b2012c23504aa 0xbac34740ad8aa6 0x9210bc6030bf6) (w 0x164402e823504ce 0x172012c1fb11de 0x16844af895d015a 0x2c02012c0250b36))))) (q (q (q (q (w 0x2c6411a847909c2 0x2b602e845108b6 0xe3427081cd0949 0x17411a80ad01ee) (w 0xf4c228845b1632 0x96083802507aa 0x183458c8679042d 0x177432482b50402)) (q (w 0x154c02e8235044e 0x167c12a895f12ba 0x9449685a50b32 0x960fd88ef0b22) (w 0xc1c056c431078d 0x19e433d84a31632 0x3de347862f0c72 0x252083c2650cc5))) (q (q (w 0x2c9c0558a6f082e 0x210c32485dd127e 0x2fcc0978224812b 0x12d428181b901ee) (w 0x19242ee8197046a 0x3de5e886390c5e 0x28640f683a902a9 0x3dc26b809512be)) (q (w 0x65c1a184030222 0x1fcc3a482ad11aa 0x3740958860812b 0xa1c1dc892d138e) (w 0x24fc01184f51632 0x61c4af82350a0a 0x1c6428381550042 0x1fac10987f30da6)))) (q (q (q (w 0x2544ae87e91442 0x9415688d50cc6 0x14455040f7832e 0x2841898a53039e) (w 0x2f417d82ed01de 0x1c6417481871656 0x14612e86d3064a 0x257407b884302aa)) (q (w 0x235433187f3012a 0x944b0890b055a 0x2564b481970686 0x2b40ab84330629) (w 0x192c34686890372 0x1fcc3698177127e 0xb9c0cb82350cc6 0xbac12783171086))) (q (q (w 0x5425240bd98e6 0x78406e843310c2 0x12d434681b9015a 0x1d243698177127e) (w 0x197c46a86630fe6 0x210c1278969017a 0x254173831705d6 0x560128235032e)) (q (w 0x240c28b290999 0x9740d48c3102c2 0x1fcc36987190e92 0x9606380cd0cc6) (w 0x56110801500b9 0x67a04ac2651859 0x2e9205ec1870b42 0x153c0da811d084a)))))))) (q (q (q (q (q (q (w 0x1fcc14687e8818f 0x3de08884d6819b 0x75a08ec5dd0a4e 0x122c173897506de) (w 0x1fac4e782771756 0x24ec266866302fe 0x1443f9412b8422 0x4b2028c5a117c6)) (q (w 0x5945e8822d0c5e 0x12d401784f306b2 0x241b781f6825f 0x7c0c0802b1536) (w 0x2ed40ad809f0142 0x314097835b05ce 0x1b4c3bf831f09be 0x1fcc3f881830e92))) (q (q (w 0x84449d8c2d0352 0xb1c138802f12fe 0x1414428805112ea 0x144a6864b096a) (w 0x238c12e8989124a 0x2142002c8fd032e 0x26173831702ee 0x4ac18f87830a25)) (q (w 0x3dc088897f1862 0x243a48481058e 0x20ea00fc1970da6 0x214a015c1870baa) (w 0x6840628acd0c76 0x1fcc3a481831342 0x28649d897f0cc6 0xd6c53186070445)))) (q (q (q (w 0x47c0508b75063e 0x24ec25f85af0766 0x27c283816b0056 0x334595885112fe) (w 0x2400f8877017a 0x1fcc3f586d30426 0x238c12e89890cc6 0x5540028481032e)) (q (w 0x17447e80930046 0x2600a86a50d62 0x25fc4ba82c70239 0x242c8859b0b42) (w 0x55401180050902 0x1ac447e805d0126 0x472002c0150d4a 0x12004c2c70b4e))) (q (q (w 0x1a9435888fd055a 0x6a41664005802a 0x1fa451087f30e92 0x13f4277800e802b) (w 0x135c1088662803f 0xb9c28982770fd6 0x18540d1840304a6 0x14280801f08a6)) (q (w 0x7642ee86a7129a 0x86451380628057 0x118403d8129144a 0x140ec802b096e) (w 0xb42015c02302e2 0x20ac06780590492 0x1435384bb06ba 0x7c428852d1096))))) (q (q (q (q (w 0x1c6436989cf0a02 0x25fc61687f30fd6 0x24ec002802302e2 0x1a9c4a684d70d4e) (w 0x10c43e402b8056 0x8c43008a270956 0x16e409484ef144a 0xac25b846100f6)) (q (w 0x1a9c0118171000a 0x1dfc5a580c68057 0x1fc44e782131442 0x4c202ec7eb0fd2) (w 0x1eec1e580638736 0x1fac3f8805d0efe 0x1a0425d8ab30cc6 0x14b4353897f124a))) (q (q (w 0x140118171003e 0x24ec48c891112ea 0x8cc040405d8d4e 0xd745618455081e) (w 0x14b41dc80770976 0x13bc00f81ff00f7 0x5c4002805d09fa 0x9a202ec6a70046)) (q (w 0x17409980410a8e 0x5c4353894d0056 0x23aa015c0050046 0x3ec0c1405d8212) (w 0x166433183370fd6 0xb9c04a81d88103 0xac02e8bd1144a 0x24e002801f08a6)))) (q (q (q (w 0x1ef447882dd0499 0x65424287910126 0x34c071863908ca 0x107c05580811192) (w 0xd3447a88fd0a5a 0x59c42c805d0a7a 0x5c400f84bb1566 0x17601580050046)) (q (w 0xcdc06481bf0029 0x316c00ac7f30e92 0x216402e89f3185a 0x14b425d8ab302ce) (w 0x23f40118171003e 0x23a44798599000a 0x8c0b880170056 0x17e403d402b800a))) (q (q (w 0x5c4015801f00bb 0x9a2015c0050046 0x104002806f0a5a 0x8c0b8802b003e) (w 0xae00284f9000a 0x1c2020c45302b9 0x352038c5510646 0x2060aa807b8056)) (q (w 0x9ea049c4ed001d 0x114c049409582de 0x24e27b8092813f 0x2ef2050c4f7001d) (w 0xac00640bd898e 0x12ec02f8192801b 0x21a202fc02b000a 0x26444be88e1002a)))))) (q (q (q (q (q (w 0x214400e886a802b 0x1a7c4c488e3129a 0x198c182802b002a 0xac00a821f003b) (w 0x5d40a1800d0cc6 0x5602f807b000a 0x31e01580e50009 0x3260158ac71299)) (q (w 0x33601585cd1275 0x3c27884e50029 0x55402f8ab3053e 0x31c03d800502ea) (w 0x21a419b8c30802b 0x33e4c8897d11c2 0x25fc435802509bd 0x33c34f898911c6))) (q (q (w 0x20460b87f30e92 0xac00280150a5e 0x3340638495001a 0x37c0938140802b) (w 0x13c4272801d08aa 0x17c559829f001e 0x31c006807b02ea 0x760028081019a)) (q (w 0x33c34f81b311c5 0x20460b87f30e92 0x5418f801d0a5e 0x3340158005018e) (w 0x14b429480a0802b 0x2f427b809e803b 0x27e559800e804b 0x12050c02b04f1)))) (q (q (q (w 0x2f600a807b004a 0x25f4618869504fd 0x1f9c4bf40d39322 0x266c51080d30d3e) (w 0x198c3f987e90e92 0x3600680cd0056 0x204006801d02e1 0x144400a80a1000a)) (q (w 0x3603d8197017a 0x3600682ad00f5 0x562578ab30125 0x13c42d380d7001d) (w 0xba4427817f12e6 0xd6c173817702b6 0x14559800d00f6 0x305c3f986d30b4a))) (q (q (w 0x10ba00ec02b019a 0x69c38f83130856 0x74c0e88181030a 0xc1c41482c900b2) (w 0x2d8400e823b04ae 0x273c38c85a5130a 0x1d24050825b0fd6 0x3340648c170fe6)) (q (w 0x64c06380811322 0x1403d81750056 0x213c055803a803b 0x3c07f886909fe) (w 0xc7c4d080c501d2 0x26145b080a1003a 0x1b4c3a4800d0cb6 0x2acc0408c170fe6))))) (w 0x1ec0ba8193018e 0x264406680c9000a 0x3603d82ad0056 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150598470542258004053),(1,51509734987502575441508606129801043986),(2,1835129),(3,2040039),(4,1139537714687410369),(6,954873080487813173),(7,14631420108),(8,9335083923479846879284),(9,1121520017239670886),(10,123709488275616),(11,139103322169537),(12,38387195256940211869229097),(13,14362280022),(15,16980385998),(16,7261984144513478249273217291558953),(17,2072663),(18,123709958037697),(19,515044718053547161499015979150),(20,123709488275657),(21,2072697),(22,1026932878649893001),(23,15369674953),(24,4612077878327770497053),(25,31133566480215799031472148),(26,1013427577661497477),(27,6653437518339196800118881595760708),(28,4686017987457581506591),(30,16979255381),(31,125732122491488924701327367),(32,9298172445126060310735),(33,70125999554385140944257157),(34,1040455223679312073),(35,76472860080287563211505719),(36,1121530462735098057),(37,1139547059529613432),(38,30528955996465789567008785),(39,3726625148993387438100),(40,2454434035857992825663628620668957),(41,16643792961),(42,89464347903048400192700433),(43,31133049917338539434254358),(45,1361604022796345957200482172289549466371320789119590209318943803359236),(46,127008694264015),(47,14564360313),(48,8322211925),(49,999917878961774663),(50,1013428127148810399),(51,8486533721929878675509),(52,47189743978921096183509524786616369169),(53,138552693874844),(54,1130522268155822230),(55,1013428127551529120),(56,1031448024156020882),(57,389300641935207681905832873525591345864708),(58,314467903544966805623409025044),(59,8781663611061588770958),(60,589330793846625478553500041268),(61,1572985),(62,8191286701821508419719),(63,1121464482708127808),(64,991272),(65,8191219112636886548508),(66,127008962355252),(67,136347495702615),(68,138555176222784),(69,12617996332615961337863),(70,8302007724501753921695),(71,103669226418631032005124134),(72,1044962121573064870),(74,8301904132362797957277),(75,16980582614),(76,4081456981274068874095027312495222590781431849),(77,125907840344240),(78,1013430327178821792),(79,8302016736649750872224),(80,12214804534),(81,1139533865322020892),(82,37782658488106155097006109),(84,8302007728900068868255),(86,129756265242800),(87,1753174),(88,1117016416471720056),(89,10000425012),(90,117111881113734),(91,426024),(92,1139541562978214089),(93,15033172055),(96,139104865665144),(97,1013428127551193233),(99,14363033721),(100,14228070484),(102,13422764104),(103,767598995169893507983779209257),(108,16644571233),(109,1117010915222388856),(110,972895730905170079),(112,2039848),(115,15034138720),(116,9076811514592278274198),(117,15638011944),(119,6247244621162348395399592877989894),(122,16912449588),(127,8302007728900069138591),(128,1040455223410761924),(129,76473708689114533081645176),(130,127007486189744),(131,4464580486932229169172),(132,16980385985),(133,11363577191111229612061),(134,136902620020800),(135,139104663568484),(136,1139536613296578748),(137,12013690932),(138,762639980793634386975482355762),(140,762601591827481013987880181787),(141,1040455223410811063),(144,1121520016568582240),(145,1121520016971981000),(146,69824827531329),(147,126457260597391),(148,1139536614907257008),(150,609136020532996767301737037958),(154,73752924578173869939130501),(155,4990042280206309504228332823298182),(156,1098995421161267333),(157,255046176163273525740431646761),(158,139104932782281),(159,118211393167519),(162,1130533264211607716),(165,1040457422635442381),(166,1139547060267827320),(169,609134207144267341509550129302),(170,1581096),(172,14647106643980540108804),(175,819752450168766505),(176,11363757328498919055401),(177,129757339050160),(180,136354408833144),(184,14362288214),(187,11363577188362450542621),(188,9150598493086072537208),(189,127008023060627),(190,11437373171306787676191),(196,123709756612801),(197,109959551975489),(198,31133049917338539434254367),(199,119311306784854),(200,1139547059462455416),(202,1076479072627450006),(203,1581108),(204,11363757346091440709661),(205,774709854475821097),(206,1044947826982265005),(210,1117016416941883512),(213,69827377954856),(214,11437445232199360462895),(215,609137833884810179801274253462),(216,1139537160098857056),(219,1040450275608510599),(221,819750800901324841),(222,255046176679795873351960272937),(224,7084346957107567919145),(225,123709957939360),(226,136904567349461),(227,2039860),(228,1072164276793168497290850508841),(229,9150598493085333971064),(234,85770296565788),(237,131407143190700),(238,255046176606008894308208680980),(239,136905708314840),(241,8707908164361785835694),(242,136902083084342),(243,123705863176220),(244,307041168638452088749129302044),(247,864795044049289269),(248,123709488226505),(249,136904567431383),(250,12483674284),(254,38388006922709194332610601),(257,8523368657784785150085),(258,16710631478),(259,123159531085980),(260,262470492295739760873408970758),(261,8707908164362255843521),(263,9298230997419579539660),(265,3416421),(266,15638257704),(269,26297162171439285639913479),(276,6510272577),(277,136903896260767),(279,1540282755446136851),(286,1135012667737251904),(287,1040449725718405255),(288,864746109674258496),(289,267426484283577273679285231657),(290,138555176222816),(291,1499188),(293,125907840344228),(294,1499176),(297,139100906020916),(298,12953460776),(300,16710942784),(301,11437553313092724973609),(303,127007486189734),(304,1139547055703654479),(305,1135044003818635329),(309,1040449725517078711),(311,314467903544966815519147991081),(314,138555109081153),(315,1878047777884643348),(320,1108012517094449353),(321,1135033558458220609),(322,123158188253309),(323,15385052987366054633508),(324,25692699261630871540932613),(328,16711139392),(331,1071982619355644077),(333,108206203155103788065808425),(334,139102516789383),(335,1013431976446238880),(346,127008962699471),(348,2109551357672841624852033526038545),(355,139103590424753),(359,32039670540121858879045636),(366,107598198429891477224464425),(367,123709957939393),(372,11363649245956488470569),(376,4949472509843348838667799039115412),(377,1116998269227999352),(382,12618144960200965808201),(386,1491011),(387,12953534641),(391,93997782959226897801060393),(415,37783433354946639397535773),(418,127008694149255),(420,1008928926306238620),(427,1040453574143418566),(430,123709958062225),(434,5030488230267736517742854200860694),(445,93997782959210404992327709),(448,886458763716739102561779728391),(449,116011966808201),(469,3136315823437887479837),(484,28412966877254317213392927),(487,1135043454063018049),(491,257522661737839316826474324009),(499,136347831435329),(500,9150598493082314055800),(503,1121520017173192864),(507,136352394838070),(510,136354475212865),(513,139103590383803),(515,100063947268150),(519,71939609662750368669941926),(522,8486484173537817460935),(526,28412966863738020437475350),(529,11437373174605322559519),(532,138546787393601),(533,14647097636781151133702),(551,103064763508823717417771046),(554,123709488152735),(566,136347764326487),(594,999917878962077846),(597,1013428127551529110),(612,138546921611329),(620,1139547060267761784),(622,8523368657784919367830),(623,11437445226701668032534),(649,702630816807034901),(650,9076784491345179041942),(651,1121520016568598558),(655,16711139382),(704,26296424243129542303277076),(762,1648378493358686254),(768,131407076245678),(866,1823994134176776196),(871,3514653),(873,3547445),(888,3481959),(889,139104663568468),(891,3514655),(906,3481897),(908,3547433),(923,3416373),(928,123709353345052),(932,3547447),(938,38387195256937462955900969),(993,31133566412661804285370376),(995,1013431976446255264),(1019,126034354072493372836585513),(1024,136903425425460),(1026,3383679),(1082,1117012568181407864),(1162,100059920719903),(1167,1116972980930379896),(1221,1013423178742210624),(1229,3383639),(1230,3383607),(1233,11437373172956055117855),(1238,8053588008),(1252,2548021),(1258,1108009217821393055),(1278,136347831435361),(1289,8302007728900270194847),(1290,3514709),(1296,3383655),(1303,136903425425462),(1304,11437553318590417354790),(1319,3514711),(1323,1531270608053510173),(1337,67102393593621030745907350),(1355,11437274089915827929119),(1357,9002984003701568995476),(1369,1013428677844263072),(1377,999917878962151559),(1389,15089819494550180372486),(1398,108202698242201285109932073),(1399,9150589481488032718968),(1427,626471413061271037147977580700),(1438,1040449725315408017),(1440,11363649243207575085076),(1447,1139547058992291960),(1448,136347495702593),(1451,8523368657784785150088),(1452,1117012568382709880),(1453,1135043454063018081),(1456,67),(1458,105561505669184),(1466,574473094970082798742581878982),(1478,12953042998),(1491,1062977070509400240),(1494,1013431976446206112),(1507,68009715161149554038136982),(1512,139105000005820),(1529,9076770979996205965462),(1530,36875853429412795251048468),(1534,15385134050509878386741),(1540,232751467765222564116929134614),(1541,1139547610493419735),(1547,206716306792489),(1554,36573843357957120254713887),(1560,11437445230550093045801),(1574,138551418126390),(1596,119688342168844044039979074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2723172 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x762768531001d 0x7443480391899 0x13dc0b880810b4a 0x26440068025002a) (w 0x1ec0ba80cd0056 0x13fc007400d800a 0xe60ba8ab309e2 0x214428982ff020d)) (q (w 0x17c04085a50072 0x1ec06680c70192 0xe6006869f000a 0xccc00180ef0e81) (w 0x30940be808b045e 0x1b4c3a485a51312 0x305c3f4899b0fe6 0x744358155171a))) (q (q (w 0x5427b851102e2 0x3434f8039004a 0x1ec0028b6102ea 0xe03d8197019a) (w 0x3a006c4c31759 0x12dc037809d0836 0x27421e800e8073 0x31c26184f7001a)) (q (w 0x9543098ba70072 0x14230807b01d6 0xc3c4b9403b8006 0x25fa02fc0cf12fa) (w 0x1a7c28989750066 0x40410585b900be 0x27400784ff082e 0x12dc032806f0072)))) (q (q (q (w 0x28423080c70192 0xc002802b055a 0x25ca01cc03b00f6 0x213c067897d06f6) (w 0x2624028897480bf 0x16bc02f869f03aa 0x74007843d041e 0x3427d802f013a)) (q (w 0xec01c84c309ee 0x118415683050142 0x1ec1a1802b000a 0x1ec00281750006) (w 0x582001c07b032e 0x193c09a400584ba 0xbd40518966801b 0xb744ba402b85ee))) (q (q (w 0xa1a01cc93b12fe 0x52c43a403b830e 0x168c4b88051856a 0x1960e2895c80bf) (w 0xd92037c24d11bd 0x12b203dc0c501c6 0x58c2514081815a 0x2d3c3178639015a)) (q (w 0xc5c2ee82c717a2 0x3605f800c8117 0x2f42049c29b08a9 0x4ec0a3897106a6) (w 0x129c1cd81270c5e 0x11cc4bd8937094a 0x59406f8495031e 0x3f45e8802c8143))))) (q (q (q (q (w 0x2d431782e71536 0x2bbc25380a100fa 0x63c23980df02ca 0x5a4308402d892a) (w 0x36c0568195094a 0x25c400682c70bba 0x219c19b8c3106f6 0x26b42818875005a)) (q (w 0x23e442686f309e6 0x25240c7897b11be 0x364b28b5b092a 0xe042bd839f059d) (w 0x295c1bb83710c3a 0x1f1439e8a150916 0x97413b81770e86 0x3b409b402d8156))) (q (q (w 0x66c1ad800b01f2 0x184430081eb046e 0x104c3178639028a 0x2f445938207082e) (w 0x2e08782c70bba 0xb9c00582ff1319 0x6a42ce8971005a 0x3424089ad04de)) (q (w 0x23e449b884d1302 0x2e4c7897b11be 0x1d0c39b81190fed 0x54419b8c09052a) (w 0x2a6c288886706de 0x2d41ab80dd018a 0x25c40c883b917e6 0x1440db898f00be)))) (q (q (q (w 0x1bcc239818f09e6 0x24dc42684951292 0x25c2006c65b04ba 0x12040558009009e) (w 0x23e449b884d001a 0xb64fe898c801b 0x237c00589ad001a 0x2e47c82ad12ca)) (q (w 0xcdc34a809310cd 0x1cd44ce8a211862 0x237c4d6859d02ee 0x252442682ff126e) (w 0x263c4bd8175002a 0x23e40058017131a 0x3fc28a850e801b 0x14600b84bb01be))) (q (q (w 0x3c34e8511053d 0x3142c380e90bda 0xcdc14982950342 0x263c335805110ce) (w 0x267440285530b4e 0x5dc052873512e2 0x3412e865b135a 0xbfc4a482ad11be)) (q (w 0x5d44c68ab3002a 0x23e400584bb002e 0x2d44005c937109a 0x5e27c8274801b) (w 0x59c413806910cd 0x107c2968ab306ba 0xbd448e898109b2 0x6b413a84bb109a)))))) (q (q (q (q (q (w 0x1cd439e899d0d9e 0x5c4a480ab0216 0x2594005825d109a 0x2a028c97b001a) (w 0x5e0068965002e 0x1ba006c00d12c9 0x13e41e7405f80a2 0x263404884d880d3)) (q (w 0x267451886a30342 0x5c4a4810b0e6a 0x85446f898f04ba 0x2134005805f049a) (w 0x7bc0e0405f801a 0x184431c868f041a 0x6542298bf306ba 0x177427e84d902f2))) (q (q (w 0x3425d8343021e 0x7744b8865f01c6 0x213400582f50156 0x237c00b894900be) (w 0x9d44bd893700a2 0x17426c40178016 0x2a006c017001a 0x263c006898d0d46)) (q (w 0xcdc09f88668017 0x25c41bd8c310322 0x237c005884d005e 0x3140a48866801b) (w 0xd2461884df066e 0x5dc39a899d09ca 0xb9c5ac8239046e 0x185430681e30136)))) (q (q (q (w 0x16e416385dd0222 0x2524055807512e2 0x23e4005884d001a 0x26b446f897b131e) (w 0xab44c7896516b6 0x364b2805311f2 0x13745ac838316ad 0x196c25f80df0a2a)) (q (w 0x4e448f401782f6 0x5ec11f84730c96 0x314048815280a3 0x267414982950342) (w 0x2ac4b88b410e6a 0x263402889490012 0x237c12e83370d42 0x196c2d784bf109a))) (q (q (w 0xecc4c7801710ce 0x3447c89ad12ca 0x18ec14040518016 0x12fc071826b02a6) (w 0x14202fc3b30cb6 0x25944c7805f0d52 0x36005800d002e 0x19c4b8803307ed)) (q (w 0x624559887502aa 0x252405584bf02ea 0x2134005800d0052 0x12ac26c401792f6) (w 0xa44a4884d00f6 0x23e41e7800b001a 0x247a00bc98f002e 0x5c0bd83450406))))) (q (q (q (q (w 0x2c25f800d08c2 0x18bc31c80808017 0x17745e88aef10ea 0xc5c28384f5058e) (w 0x18e405681ae801b 0x2f445a780f10c5e 0x263418b82c70bba 0xfdc13786a112e2)) (q (w 0x24dc4bd84b51292 0x5e4d6800b11f2 0x2632019c50516b5 0x9bc4b886a10116) (w 0xab446f80331292 0x24dc4bd800b002e 0x14c4c789ad11f2 0xcc40f4401792ca))) (q (q (w 0xf5c00c821d03f2 0x22c4b887550b2e 0x26044c685051292 0x23e415688df022e) (w 0x259435089ad0016 0x5c25f897b131e 0x6ac4c6401787fa 0x2c2019c00b0a02)) (q (w 0x5c0b684bb1566 0xcc4c740178016 0x259402989ac8067 0x61c026882680a3) (w 0x3443a8971167a 0x5c005850709ea 0x2c282894901be 0x259449b898f16b6)))) (q (q (q (w 0xff447c400d80a2 0x31e434e400d801a 0x1f5c01b85f50892 0x2b6c12d877704c2) (w 0x1d0c3bd88090856 0xdd401d804f007e 0xcdc28d81870b46 0x2446f898f12e2)) (q (w 0x125428282ad1292 0x5c2b78981123a 0x219c47c802d0016 0x24dc4b28051001a) (w 0xb6019800d87fa 0x1dc20782330375 0x17e41dc852d1586 0x12ec01680b10236))) (q (q (w 0x3600b800b001a 0x245ba84f516b1 0xecc25f85050a0e 0x1a844c680d90b5e) (w 0x3400b800b131e 0x10c48f400992ca 0x16bc0048045068a 0x3425f817b0766)) (q (w 0x2a420a4009802e 0x2e0b384551426 0x10a2006c28312fd 0x2fcc17840178d5e) (w 0x1abc09e8428805b 0x2fcc14e823c8067 0x130432b8473025a 0xde06f82c3000e))))))) (q (q (q (q (q (q (w 0x195c13781df11e1 0x1c47980e10982 0xb0c474803711d6 0x23c201bc2c303ca) (w 0x1c5437885b70042 0x1d1460587370426 0x1a8414988fb0e86 0x23cc12e81a9066e)) (q (w 0xdc42c81e5000e 0xb0c26088fd01c2 0x2fcc14e8016806f 0x195c0038473025a) (w 0xfe06f80370982 0xec3e087c50391 0x253447189750072 0x1aa44bf89891276))) (q (q (w 0xdc00385910b6e 0x5a01dc03f01c2 0xdc260803b1816 0xdec54b403b8566) (w 0x21ac4ba88510352 0x16dc354897f11c6 0x1c2828c0b0566 0x38401b80170982)) (q (w 0x24541eb40178076 0x2534471886b12ea 0x16442db86a912fe 0x13040038c0b0566) (w 0x5c01d80e1006e 0x13243548036802f 0x2a00bc037002e 0xde11584c1000e)))) (q (q (q (w 0x4b45f9829d04c5 0x130432b800708e6 0xdc477896901be 0x257201dc2c3002e) (w 0xacc2db88d504de 0x1c4af84c11816 0x38401d893f04c6 0xdc4b4892d11de)) (q (w 0xb201bc0170586 0x7cc00a80ed01e6 0x11cc26086570246 0xba403240158c8a) (w 0x235461887430e6e 0x23bc159832d0056 0x544b4895f10c2 0x79200ac2c3000e))) (q (q (w 0x23ac0f988f104de 0x23a447988fd11de 0x208a015c2c3000e 0x53c00982b906ba) (w 0x211c194818705ea 0x23640d8886512d6 0x1a04003893112be 0x302c2db85910566)) (q (w 0x140408a40138982 0x1c54378802112ba 0x1d0c3a287370426 0x16dc12e83291862) (w 0x7a010c4c11816 0x15440d81730186 0x61c16e87c10e32 0x235446788d111ae))))) (q (q (q (q (w 0x16442db80130042 0x98c2608c0b0566 0x5c01b80150056 0x72428f401381c2) (w 0x25d43e087b91442 0x25344b481f30072 0x54009897f1312 0x1c00b803701c2)) (q (w 0x1fc1618b648027 0x5600983c5092a 0x5600a80330025 0x232442c833707ad) (w 0x23c415989d50b2e 0x7cc07088eb0c56 0x23f447780290092 0xb0c32b800711e6))) (q (q (w 0x275454b886a802f 0x25343158975061e 0x6a4014804903e6 0x1c351897f12d2) (w 0x5c09e82450cae 0x101c0708013002a 0x5412280170566 0x260048013027a)) (q (w 0x4e004808712ad 0x30200ac43f0349 0x8c13a40178012 0x864d6800912ae) (w 0x9a014c3e711f1 0x95c2318297002a 0x1a744b888270bda 0x2034174800500e6)))) (q (q (q (w 0x1d2405387370dee 0x268c2c087430e8e 0x72c43380d1066e 0x9433582ff0a22) (w 0x5d408484f7131a 0x244ab8981123a 0x213400989650042 0x1403488f8800b)) (q (w 0x13ec009896511be 0x564c7801312ca 0x96183835514e5 0x16442d3824312e1) (w 0x17e430886130bae 0x244ab84670042 0x120c17e8208804f 0xe84233844f011e))) (q (q (w 0xc7c5e380948057 0x6a402b80cb0056 0x94013897b0b3a 0x2c42a18549083e) (w 0x5b4233821b1302 0x25940108031109a 0x255c030825d0026 0x255c09288f90012)) (q (w 0x72c02040258012 0x92013c4ff0162 0x263c000802701e2 0x24dc018884d0096) (w 0x237c12e801312ca 0x255c00a894900c2 0xfdc17940018012 0x1a8c15688f8802b)))))) (q (q (q (q (q (w 0x23e4351846c804b 0x8c012898c804f 0x263c000800912ae 0x92c0ce819a8003) (w 0x12242ab89710b72 0xcfc5fa873d142a 0xd423380ab0332 0xb7c00281cb1292)) (q (w 0x8412e86a311f2 0x213417f89570002 0x25940a6898d0cd6 0x544c780090026) (w 0x2594004814d131a 0x23e200ac98f0026 0x8e16f814d079e 0x1ac156800511bd))) (q (q (w 0x1a8c47c81890a76 0x540118017131a 0x263c00989650002 0x5b40e140058012) (w 0xfa4000801312ca 0x560098965000a 0xd1412f815f0209 0x128434e857112f6)) (q (w 0x1d245fe8a4f101a 0x268c23387430e8e 0x237c4a480d1066e 0x62415684fb0a76) (w 0x149401186a311f2 0x2634335801510ce 0x259401080050a02 0x255c4c780010026)))) (q (q (q (w 0xb0c47540018012 0x4e12e818c800b 0x4c00ac2c310b1 0x40048096802f) (w 0x743e3800e8043 0x7626284f709da 0x8e49d802f12e9 0xa4435080970111)) (q (w 0x6c11480090002 0x38400040258012 0x4003800c8057 0x40108244801b) (w 0x760b3801c8043 0x2400d8259002e 0x1a8c28b402d8002 0x6c016800d0026))) (q (q (w 0x4e34080010012 0x794016c2b3080d 0x401080130586 0x2401280e70056) (w 0x864e484228027 0x4004812101cd 0xa440fe8240805f 0xce00082c304b2)) (q (w 0x21aa011c6a30045 0x8c00c82e90042 0x74019800d05ee 0x4015802f0d02) (w 0x2401280e70036 0xb412240138026 0x39c009820509f2 0x4e0008009004a))))) (q (q (q (q (w 0x11c12286a31299 0x4c4a18005145e 0x4003802501ce 0x14c402040058012) (w 0xb0c26988371316 0x120412e80170062 0x6c0028061007a 0x2401280e70056)) (q (w 0x4102800104b2 0x262404c805a8027 0x16741d085b70c86 0x403080130d46) (w 0x1f5c10d80cb0d8a 0x974144805702b2 0x6c002802b08ce 0x1a8c4ba8b610012))) (q (q (w 0x6c030803d001a 0x5e00480050026 0xf400b81bd0019 0x6c00280130056) (w 0x1a8c009400d8012 0x2400d800500c2 0x36000800d0a3e 0x416182850521)) (q (w 0x14004801b00c2 0x6c03080bb0d5e 0x52009c0050012 0x262c20e808d01a2) (w 0x20dc04181e70a22 0x232412e81a90062 0x18408682590566 0x2400d800508ce)))) (q (q (q (w 0x134c29e800d0586 0x56009800101c2 0x18400a800d0315 0x36004801b000a) (w 0x1403086a30029 0x21aa00bc0090036 0x144400783c9011a 0x5b41f7809d09fe)) (q (w 0x119c47183ab10a2 0x134c004801b000a 0x341598461002a 0xc00b80010026) (w 0x364002c1c70003 0x2594004c001032e 0x3d4001800509f2 0x94c201400d8002))) (q (q (w 0x1a8c006400f8002 0x4e00188f8801b 0x360008197001a 0x263a00ac001016d) (w 0x71c00680178006 0x4400800d8002 0x6400189488033 0x40594019801a)) (q (w 0x860008112803b 0x42011c001048d 0x403c40118002 0xae00080f4804b) (w 0x65a016c0010109 0xc4b240018002 0x242808005005f 0x440fa40318056)))))))) (q (q (q (q (w 0x3c1188021003a 0xbc09480b900e2 0x5cc0814011800a 0x1b200ec4bb000a) (w 0xb9c5768bd10736 0xa4c1a880c50c3e 0x2674510875d0532 0x1640e8870f0e2a)) (q (w 0x53c00e88270492 0x213449b88670b3a 0x12ec277800b0006 0x15bc1948011005e) (w 0x2bc00280310352 0xac004801900c2 0x40028013002a 0x2c00280168017))) (q (q (w 0x400180288017 0xba005c00b000a 0x2c004895f000e 0xb40ed8024800f) (w 0xc4bd4009801a 0x2bc00781f30012 0x1a8c01580610bba 0x14005898f0032)) (q (w 0x1447c8003000e 0x237a003c0010006 0x8c0038003000a 0x406c802e800f) (w 0x14b400f4009800a 0xc00289708017 0x13bc04f4007800e 0x3e0f8801e801b)))) (q (q (w 0x1744bd80630f85 0x12ec27e801f001a 0x24dc02c800b000a 0x744138249001e) (w 0x8c46f8009000a 0x1c0158015000a 0x1e001801b0d46 0xc000800511f1)) (w 0x40134007800e 0x263c0028003000e 0x50006 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h44 h58 h59 h64 h76 h81 h92 h110 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2723172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1083 21),(R u101 Z1901 101),(R Z2858 u127 127)⟩,⟨⟨(R Z347 u69 69),Z4003,(R Z347 u69 69),(R Z347 u69 69)⟩,(R Z1313 u58 58),Z2117,Z3158⟩,⟨⟨Z619,Z4080,Z619,Z619⟩,Z1520,(R u110 Z2371 110),Z3488⟩,⟨⟨Z894,Z4156,Z894,Z894⟩,Z1735,Z2630,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3909,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1141 21),(R u37 Z1959 37),(R u57 Z2928 57)⟩,⟨⟨Z465,Z4028,Z465,Z465⟩,Z1393,(R Z2196 u59 59),(R u64 Z3267 64)⟩,⟨⟨(R Z695 u46 46),Z4099,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1554,Z2399,Z3522⟩,⟨Z936,Z1773,Z2662,Z3733⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3951,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1190,(R u101 Z2000 101),(R u121 Z2973 121)⟩,⟨⟨(R u76 Z501 76),Z4045,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u92 Z1438 92),(R u76 Z2259 76),Z3322⟩,⟨⟨Z772,Z4116,Z772,Z772⟩,(R Z1605 u127 127),(R (R Z2457 u44 44) u46 46),Z3572⟩,⟨Z989,Z1814,(R u120 Z2691 120),Z3783⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3972,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u57 Z1245 57),(R u120 Z2054 120),Z3052⟩,⟨⟨(R u76 Z547 76),Z4063,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u85 Z1490 85),(R u110 (R u101 Z2304 101) 110),Z3393⟩,⟨⟨(R u76 Z804 76),Z4135,(R u76 Z804 76),(R u76 Z804 76)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2567 u58 58),Z3620⟩,⟨(R u21 Z1046 21),Z1869,(R u120 Z2792 120),Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3882,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1102,(R u37 Z1908 37),(R u120 Z2898 120)⟩,⟨⟨Z376,(R Z4015 u127 127),Z376,Z376⟩,Z1339,(R (R Z2142 u46 46) u58 58),(R u110 Z3194 110)⟩,⟨⟨(R Z644 u5 5),Z4084,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1530,(R u110 Z2376 110),Z3496⟩,⟨⟨Z899,(R Z4160 u127 127),Z899,Z899⟩,Z1752,Z2643,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3916,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1145 21),(R u37 Z1970 37),(R u121 Z2932 121)⟩,⟨⟨Z477,(R Z4033 u127 127),Z477,Z477⟩,(R u92 Z1424 92),Z2220,(R u64 Z3274 64)⟩,⟨⟨Z718,Z4103,Z718,Z718⟩,Z1560,Z2409,Z3543⟩,⟨Z945,Z1785,Z2675,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3955,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1199,Z2022,(R u121 Z2977 121)⟩,⟨⟨Z525,Z4050,Z525,Z525⟩,Z1447,Z2263,Z3328⟩,⟨⟨Z776,Z4121,Z776,Z776⟩,(R u64 Z1615 64),(R u110 Z2472 110),Z3579⟩,⟨Z995,Z1822,(R u37 (R u21 Z2716 21) 37),Z3791⟩⟩,⟨⟨⟨Z262,Z3979,Z262,Z262⟩,(R u121 Z1265 121),(R u57 Z2070 57),Z3105⟩,⟨⟨Z564,Z4067,Z564,Z564⟩,Z1501,(R u101 Z2317 101),Z3424⟩,⟨⟨Z813,(R Z4140 u127 127),Z813,Z813⟩,(R u101 (R u65 Z1698 65) 101),Z2591,Z3639⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1876 37),Z2797,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3888,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1107 85),(R u101 Z1932 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z405,Z4020,Z405,Z405⟩,Z1358,(R u110 Z2161 110),(R u64 Z3215 64)⟩,⟨⟨Z656,Z4088,Z656,Z656⟩,Z1539,Z2382,Z3509⟩,⟨⟨Z908,(R Z4167 u127 127),Z908,Z908⟩,Z1757,Z2647,Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3943,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1159 85),(R u101 Z1985 101),(R u121 Z2936 121)⟩,⟨⟨(R Z481 u12 12),Z4037,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u92 (R u76 Z1428 76) 92),Z2251,(R u64 Z3283 64)⟩,⟨⟨Z735,Z4107,Z735,Z735⟩,Z1566,Z2417,Z3559⟩,⟨Z962,Z1797,(R u120 Z2680 120),Z3763⟩⟩,⟨⟨⟨Z147,(R Z3960 u127 127),Z147,Z147⟩,(R u120 Z1221 120),(R u120 Z2043 120),(R u121 Z2981 121)⟩,⟨⟨Z531,Z4054,Z531,Z531⟩,(R u21 Z1461 21),(R u76 Z2267 76),Z3338⟩,⟨⟨Z781,Z4125,Z781,Z781⟩,(R Z1627 u28 28),Z2511,Z3602⟩,⟨(R Z1014 u28 28),(R Z1844 u44 44),(R u101 (R u85 Z2742 85) 101),Z3816⟩⟩,⟨⟨⟨Z300,Z3985,Z300,Z300⟩,(R Z1282 u81 81),(R u57 Z2083 57),(R u57 Z3117 57)⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4071,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,Z1510,(R u110 Z2359 110),Z3451⟩,⟨⟨(R u76 Z820 76),Z4145,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1723,Z2606,Z3645⟩,⟨(R u85 Z1068 85),(R u37 (R Z1888 u5 5) 37),Z2824,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3901,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z449 65),Z4024,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2191 u44 44) u59 59),Z3227⟩,⟨⟨Z677,Z4093,Z677,Z677⟩,Z1544,Z2389,Z3515⟩,⟨Z929,Z1763,Z2655,Z3718⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3947,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1171 85),(R u101 Z1996 101),(R u121 Z2940 121)⟩,⟨⟨(R u76 Z497 76),Z4041,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u92 Z1433 92),Z2255,Z3317⟩,⟨⟨Z748,Z4112,Z748,Z748⟩,Z1577,(R Z2432 u127 127),Z3566⟩,⟨Z982,Z1808,(R u120 Z2685 120),Z3775⟩⟩,⟨⟨⟨Z160,Z3966,Z160,Z160⟩,Z1229,Z2048,(R u121 Z3029 121)⟩,⟨⟨(R u76 Z539 76),Z4058,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1470,Z2276,Z3372⟩,⟨⟨Z792,Z4131,Z792,Z792⟩,(R u92 Z1644 92),Z2560,Z3615⟩,⟨Z1022,Z1865,Z2770,Z3823⟩⟩,⟨⟨⟨Z334,Z3995,Z334,Z334⟩,Z1305,(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4076,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,Z1514,(R u110 Z2367 110),Z3467⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4149,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1728,(R Z2616 u59 59),Z3652⟩,⟨(R u21 Z1078 21),(R u101 Z1894 101),(R u120 Z2838 120),Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1084 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2888 120)⟩,⟨⟨Z370,Z4006,Z370,Z370⟩,(R (R Z1314 u28 28) u58 58),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u64 Z3162 64)⟩,⟨⟨Z621,Z4081,Z621,Z621⟩,Z1524,(R u110 Z2372 110),Z3489⟩,⟨⟨Z896,Z4157,Z896,Z896⟩,Z1749,Z2639,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3911,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),(R u37 Z1960 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z466,Z4029,Z466,Z466⟩,(R u92 Z1421 92),Z2217,(R u64 Z3268 64)⟩,⟨⟨(R Z696 u46 46),Z4100,(R Z696 u46 46),(R Z696 u46 46)⟩,Z1556,Z2400,Z3524⟩,⟨Z941,Z1774,Z2663,Z3735⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3952,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1193,Z2009,(R u121 Z2974 121)⟩,⟨⟨Z510,Z4047,Z510,Z510⟩,(R u92 (R u76 Z1439 76) 92),Z2260,Z3323⟩,⟨⟨Z773,Z4117,Z773,Z773⟩,Z1606,(R u110 Z2462 110),Z3574⟩,⟨Z990,Z1817,(R u120 Z2692 120),Z3784⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3973,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u57 Z1248 57),(R u120 Z2057 120),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u76 Z548 76),(R Z4064 u127 127),(R u76 Z548 76),(R u76 Z548 76)⟩,(R u85 Z1493 85),(R u110 (R u101 Z2307 101) 110),Z3399⟩,⟨⟨(R u76 Z808 76),Z4136,(R u76 Z808 76),(R u76 Z808 76)⟩,(R u37 (R u1 Z1677 1) 37),Z2588,Z3632⟩,⟨(R u21 Z1049 21),Z1870,(R u120 Z2793 120),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),(R u37 Z1911 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z377,Z4017,Z377,Z377⟩,Z1341,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u110 Z3201 110)⟩,⟨⟨Z645,Z4085,Z645,Z645⟩,Z1533,(R u110 Z2377 110),Z3500⟩,⟨⟨Z901,(R Z4161 u127 127),Z901,Z901⟩,Z1753,Z2644,Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3917 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1154,(R u37 Z1971 37),(R u121 Z2933 121)⟩,⟨⟨Z478,Z4034,Z478,Z478⟩,(R u92 Z1425 92),Z2221,(R u64 Z3276 64)⟩,⟨⟨Z724,Z4104,Z724,Z724⟩,Z1561,Z2412,Z3545⟩,⟨Z946,Z1788,Z2676,Z3757⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3956,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1206 u56 56),Z2029,(R u121 Z2978 121)⟩,⟨⟨Z528,Z4051,Z528,Z528⟩,(R u21 Z1449 21),(R u76 Z2264 76),Z3331⟩,⟨⟨Z777,Z4122,Z777,Z777⟩,(R u64 Z1621 64),(R Z2486 u128 128),Z3589⟩,⟨Z1001,(R Z1839 u44 44),(R u37 (R u21 Z2719 21) 37),Z3792⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3980 u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1268 121),(R u57 Z2074 57),(R u57 Z3106 57)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4068,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1503,(R u101 Z2320 101),Z3427⟩,⟨⟨(R u76 Z815 76),Z4141,(R u76 Z815 76),(R u76 Z815 76)⟩,(R u101 (R u65 Z1703 65) 101),Z2592,Z3641⟩,⟨(R u85 Z1060 85),(R u37 Z1879 37),Z2804,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3892,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),(R u110 (R u101 Z1933 101) 110),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4021,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1363 u28 28) u59 59),Z2167,(R u64 Z3219 64)⟩,⟨⟨Z660,Z4089,Z660,Z660⟩,Z1540,Z2383,Z3510⟩,⟨Z924,Z1758,Z2649,Z3713⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3944,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1167 85),(R u101 Z1986 101),(R u121 Z2937 121)⟩,⟨⟨(R u76 Z488 76),Z4038,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u92 (R u76 Z1430 76) 92),Z2252,(R u64 (R Z3285 u56 56) 64)⟩,⟨⟨Z736,Z4108,Z736,Z736⟩,Z1570,Z2421,Z3560⟩,⟨Z972,Z1799,Z2681,Z3767⟩⟩,⟨⟨⟨Z151,Z3961,Z151,Z151⟩,(R u120 Z1223 120),(R u120 Z2045 120),(R u121 Z2982 121)⟩,⟨⟨Z532,Z4055,Z532,Z532⟩,(R u21 Z1462 21),(R u76 Z2268 76),Z3339⟩,⟨⟨Z785,Z4126,Z785,Z785⟩,(R u92 Z1633 92),(R u121 Z2516 121),Z3612⟩,⟨(R Z1015 u28 28),Z1845,(R u101 (R u85 Z2745 85) 101),Z3817⟩⟩,⟨⟨⟨Z305,Z3987,Z305,Z305⟩,Z1288,(R u121 Z2093 121),(R u57 Z3118 57)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4072,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z1511,(R u110 Z2361 110),Z3456⟩,⟨⟨(R u76 Z821 76),Z4146,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1724,Z2610,Z3647⟩,⟨(R u85 Z1073 85),(R u101 Z1889 101),(R Z2827 u56 56),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3902,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),(R u110 (R u101 Z1939 101) 110),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z450 65),Z4025,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1367 u59 59),(R (R Z2193 u44 44) u59 59),Z3231⟩,⟨⟨Z683,Z4094,Z683,Z683⟩,Z1546,Z2392,Z3517⟩,⟨(R Z930 u81 81),Z1765,Z2656,Z3721⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3948,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,(R u101 Z1997 101),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z498 76),Z4042,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u92 (R u76 Z1434 76) 92),(R u76 Z2256 76),Z3318⟩,⟨⟨Z749,(R Z4113 u127 127),Z749,Z749⟩,Z1582,(R Z2434 u127 127),Z3568⟩,⟨(R Z983 u81 81),Z1809,(R u120 Z2686 120),Z3776⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3967,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1235,(R u120 Z2049 120),(R u121 Z3039 121)⟩,⟨⟨(R u76 Z542 76),Z4059,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u85 Z1482 85),(R u37 Z2290 37),Z3375⟩,⟨⟨(R Z798 u12 12),(R Z4132 u127 127),(R Z798 u12 12),(R Z798 u12 12)⟩,(R Z1656 u128 128),(R Z2562 u58 58),Z3616⟩,⟨Z1038,Z1866,(R Z2777 u56 56),Z3824⟩⟩,⟨⟨⟨Z335,Z3997,Z335,Z335⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4077,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,Z1517,(R u110 Z2368 110),Z3469⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4151,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1729,(R Z2618 u59 59),Z3653⟩,⟨(R u21 Z1080 21),(R u101 Z1895 101),(R u120 Z2839 120),Z3872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1085 21),Z1905,(R u120 Z2889 120)⟩,⟨⟨Z374,Z4011,Z374,Z374⟩,(R u92 Z1325 92),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u64 Z3173 64)⟩,⟨⟨Z622,Z4082,Z622,Z622⟩,Z1527,(R u110 Z2374 110),Z3491⟩,⟨⟨Z897,Z4158,Z897,Z897⟩,Z1750,Z2641,Z3665⟩⟩,⟨⟨⟨Z61,Z3913,Z61,Z61⟩,(R u21 Z1143 21),(R u37 Z1961 37),(R u121 Z2930 121)⟩,⟨⟨Z469,Z4031,Z469,Z469⟩,(R u92 Z1422 92),Z2218,(R u64 Z3270 64)⟩,⟨⟨(R Z697 u46 46),(R Z4101 u127 127),(R Z697 u46 46),(R Z697 u46 46)⟩,Z1558,Z2401,Z3528⟩,⟨Z943,Z1775,Z2667,Z3752⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3953,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1194,Z2011,(R u121 Z2975 121)⟩,⟨⟨Z512,Z4048,Z512,Z512⟩,(R u92 (R u76 Z1440 76) 92),Z2261,Z3325⟩,⟨⟨Z774,Z4118,Z774,Z774⟩,Z1608,(R u110 Z2463 110),Z3577⟩,⟨Z992,Z1818,Z2697,Z3786⟩⟩,⟨⟨⟨Z190,Z3974,Z190,Z190⟩,(R u57 Z1251 57),Z2064,(R u92 Z3093 92)⟩,⟨⟨Z554,Z4065,Z554,Z554⟩,Z1496,(R u110 (R u101 Z2311 101) 110),Z3412⟩,⟨⟨(R u76 Z809 76),Z4138,(R u76 Z809 76),(R u76 Z809 76)⟩,(R u37 (R u1 Z1678 1) 37),Z2589,Z3635⟩,⟨(R u21 Z1050 21),(R u37 Z1873 37),(R u120 Z2794 120),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1104 85),(R u37 Z1912 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z403,Z4018,Z403,Z403⟩,Z1353,Z2158,(R u110 Z3204 110)⟩,⟨⟨Z647,Z4086,Z647,Z647⟩,Z1536,(R u110 Z2379 110),Z3506⟩,⟨⟨Z903,Z4165,Z903,Z903⟩,Z1754,Z2645,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3940,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),(R u37 Z1972 37),(R u121 Z2934 121)⟩,⟨⟨Z479,Z4035,Z479,Z479⟩,(R u92 (R u76 Z1426 76) 92),Z2222,(R u64 Z3277 64)⟩,⟨⟨Z725,Z4105,Z725,Z725⟩,Z1563,Z2413,Z3546⟩,⟨Z954,Z1791,(R u120 Z2678 120),Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3958,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1215 120),(R Z2032 u56 56),(R u121 Z2979 121)⟩,⟨⟨Z529,Z4052,Z529,Z529⟩,(R u21 Z1452 21),(R u76 Z2265 76),Z3335⟩,⟨⟨Z779,(R Z4123 u127 127),Z779,Z779⟩,(R u64 Z1622 64),Z2488,Z3598⟩,⟨(R Z1011 u28 28),(R Z1842 u44 44),(R u37 (R u21 Z2720 21) 37),Z3810⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3981,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u121 Z1271 121),(R u57 Z2076 57),(R u57 Z3111 57)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4069,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1506,(R u110 Z2356 110),Z3445⟩,⟨⟨(R u76 Z816 76),Z4142,(R u76 Z816 76),(R u76 Z816 76)⟩,(R u101 (R u65 Z1704 65) 101),Z2593,Z3642⟩,⟨(R u85 Z1064 85),(R u37 Z1880 37),Z2806,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3898,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),(R u101 Z1934 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4022,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1364 u28 28) u59 59),Z2170,(R u64 Z3220 64)⟩,⟨⟨(R Z669 u69 69),Z4090,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1541,Z2387,Z3512⟩,⟨Z925,Z1760,Z2650,Z3715⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3945,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1168 85),(R u101 Z1987 101),(R u121 Z2938 121)⟩,⟨⟨(R u76 Z489 76),Z4039,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u92 Z1431 92),(R u76 Z2253 76),(R u64 (R Z3288 u56 56) 64)⟩,⟨⟨Z741,Z4109,Z741,Z741⟩,Z1571,Z2426,Z3563⟩,⟨Z980,Z1800,Z2683,Z3773⟩⟩,⟨⟨⟨Z153,Z3963,Z153,Z153⟩,(R u120 Z1226 120),Z2046,(R u121 Z3027 121)⟩,⟨⟨(R Z533 u12 12),Z4056,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u21 Z1464 21),(R u76 Z2269 76),Z3341⟩,⟨⟨Z786,Z4128,Z786,Z786⟩,(R u92 Z1637 92),Z2541,Z3613⟩,⟨Z1018,Z1855,(R u101 (R u85 Z2746 85) 101),Z3820⟩⟩,⟨⟨⟨Z308,Z3990,Z308,Z308⟩,Z1294,(R u121 Z2096 121),(R u57 Z3124 57)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4073,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1512,(R u110 Z2365 110),Z3458⟩,⟨⟨(R u76 Z822 76),(R Z4147 u127 127),(R u76 Z822 76),(R u76 Z822 76)⟩,Z1726,Z2613,Z3649⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1890 101),(R Z2829 u56 56),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3904,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1131 21),(R u110 (R u101 Z1940 101) 110),(R u57 Z2926 57)⟩,⟨⟨Z455,Z4026,Z455,Z455⟩,(R u92 Z1372 92),(R (R Z2194 u44 44) u59 59),(R Z3237 u59 59)⟩,⟨⟨Z688,Z4097,Z688,Z688⟩,Z1547,Z2394,Z3519⟩,⟨(R Z931 u81 81),Z1770,Z2657,Z3722⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3949,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1187,(R u101 Z1998 101),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z499 76),Z4043,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u92 (R u76 Z1436 76) 92),Z2257,Z3319⟩,⟨⟨Z760,Z4114,Z760,Z760⟩,Z1587,Z2435,Z3569⟩,⟨(R Z984 u81 81),Z1811,Z2687,Z3780⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3968,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u57 Z1239 57),(R u120 Z2051 120),(R u121 Z3040 121)⟩,⟨⟨(R u76 Z543 76),Z4060,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u85 Z1487 85),(R u37 Z2296 37),Z3384⟩,⟨⟨(R Z800 u12 12),Z4133,(R Z800 u12 12),(R Z800 u12 12)⟩,Z1659,(R Z2563 u58 58),Z3617⟩,⟨(R u21 Z1044 21),Z1867,(R u120 Z2790 120),Z3825⟩⟩,⟨⟨⟨Z344,Z3999,Z344,Z344⟩,(R (R Z1311 u28 28) u58 58),(R u121 Z2109 121),(R u121 Z3150 121)⟩,⟨⟨(R u76 Z613 76),(R Z4078 u127 127),(R u76 Z613 76),(R u76 Z613 76)⟩,Z1518,(R u110 Z2369 110),Z3470⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4152,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1732,(R Z2619 u59 59),Z3656⟩,⟨(R u21 Z1081 21),(R u101 Z1896 101),(R u120 Z2842 120),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1086 21),(R u37 Z1906 37),(R u120 Z2895 120)⟩,⟨⟨Z375,Z4013,Z375,Z375⟩,(R u92 Z1328 92),(R (R Z2141 u44 44) u58 58),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R Z640 u5 5),Z4083,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1529,(R u110 Z2375 110),Z3495⟩,⟨⟨Z898,Z4159,Z898,Z898⟩,Z1751,Z2642,Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3915,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1144 21),(R u37 Z1969 37),(R u121 Z2931 121)⟩,⟨⟨Z476,Z4032,Z476,Z476⟩,(R u92 (R u76 Z1423 76) 92),Z2219,(R u64 Z3271 64)⟩,⟨⟨(R u110 Z707 110),(R Z4102 u127 127),(R u110 Z707 110),(R u110 Z707 110)⟩,Z1559,Z2406,Z3534⟩,⟨Z944,Z1782,(R u120 Z2674 120),Z3754⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3954,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1196,Z2016,(R u121 Z2976 121)⟩,⟨⟨Z524,(R Z4049 u127 127),Z524,Z524⟩,(R u92 Z1442 92),(R u76 Z2262 76),Z3327⟩,⟨⟨Z775,Z4119,Z775,Z775⟩,(R u64 Z1610 64),(R u110 Z2465 110),Z3578⟩,⟨Z993,Z1819,(R u37 (R u21 Z2710 21) 37),Z3789⟩⟩,⟨⟨⟨Z261,Z3978,Z261,Z261⟩,Z1256,(R u57 Z2067 57),(R Z3099 u128 128)⟩,⟨⟨Z558,Z4066,Z558,Z558⟩,Z1500,(R u101 Z2313 101),Z3417⟩,⟨⟨(R u76 Z810 76),Z4139,(R u76 Z810 76),(R u76 Z810 76)⟩,(R u101 (R u65 Z1692 65) 101),Z2590,Z3637⟩,⟨(R u21 Z1057 21),(R u37 Z1875 37),(R u120 Z2795 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3887,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1106 85),(R u37 Z1915 37),(R u120 Z2908 120)⟩,⟨⟨Z404,Z4019,Z404,Z404⟩,Z1355,(R u110 Z2160 110),(R Z3206 u128 128)⟩,⟨⟨Z648,Z4087,Z648,Z648⟩,Z1537,(R u110 Z2380 110),Z3508⟩,⟨⟨Z906,(R Z4166 u127 127),Z906,Z906⟩,Z1755,Z2646,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3941,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1157 85),(R u37 Z1973 37),(R u121 Z2935 121)⟩,⟨⟨(R Z480 u12 12),Z4036,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u92 Z1427 92),Z2250,(R u64 Z3280 64)⟩,⟨⟨Z727,Z4106,Z727,Z727⟩,Z1565,Z2415,Z3548⟩,⟨Z956,Z1796,(R u120 Z2679 120),Z3762⟩⟩,⟨⟨⟨Z141,Z3959,Z141,Z141⟩,(R u120 Z1217 120),Z2042,(R u121 Z2980 121)⟩,⟨⟨Z530,Z4053,Z530,Z530⟩,(R u21 Z1456 21),Z2266,Z3337⟩,⟨⟨Z780,Z4124,Z780,Z780⟩,(R u64 Z1626 64),(R u57 Z2490 57),Z3601⟩,⟨(R Z1013 u28 28),(R Z1843 u44 44),(R u101 (R u85 Z2736 85) 101),Z3811⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3983,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1274 121),(R u57 Z2080 57),(R u57 Z3112 57)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4070,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1507,(R u110 Z2358 110),Z3446⟩,⟨⟨Z819,Z4143,Z819,Z819⟩,Z1712,Z2594,Z3644⟩,⟨(R u85 Z1066 85),(R u37 Z1885 37),Z2823,Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3900,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1111 85),(R u110 (R u101 Z1936 101) 110),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z434 65),Z4023,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1365 u28 28) u59 59),Z2188,(R u64 Z3221 64)⟩,⟨⟨Z671,Z4092,Z671,Z671⟩,Z1542,Z2388,Z3514⟩,⟨Z927,Z1761,Z2651,Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3946,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1170 85),(R u101 Z1995 101),(R u121 Z2939 121)⟩,⟨⟨Z495,Z4040,Z495,Z495⟩,(R u92 (R u76 Z1432 76) 92),Z2254,(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨Z747,Z4111,Z747,Z747⟩,Z1572,(R Z2429 u127 127),Z3564⟩,⟨Z981,Z1801,(R u120 Z2684 120),Z3774⟩⟩,⟨⟨⟨Z157,Z3964,Z157,Z157⟩,(R u120 Z1228 120),(R u120 Z2047 120),(R u121 Z3028 121)⟩,⟨⟨(R Z534 u12 12),Z4057,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u21 Z1467 21),Z2270,Z3351⟩,⟨⟨Z791,Z4130,Z791,Z791⟩,(R u92 Z1643 92),Z2547,Z3614⟩,⟨(R u92 Z1020 92),Z1857,Z2753,Z3821⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3993,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1296,(R u121 Z2100 121),Z3129⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4074,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,Z1513,(R u110 Z2366 110),Z3465⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4148,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1727,(R Z2615 u59 59),Z3651⟩,⟨(R u21 Z1077 21),(R u101 Z1892 101),(R Z2830 u56 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3905,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1133 21),Z1958,(R u57 Z2927 57)⟩,⟨⟨Z459,Z4027,Z459,Z459⟩,(R u92 Z1375 92),(R (R Z2195 u44 44) u59 59),(R u64 Z3265 64)⟩,⟨⟨(R Z694 u46 46),Z4098,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1553,Z2395,Z3521⟩,⟨(R Z933 u81 81),Z1771,Z2661,Z3724⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3950,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1188,(R u101 Z1999 101),(R u121 Z2945 121)⟩,⟨⟨(R u76 Z500 76),Z4044,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u92 (R u76 Z1437 76) 92),(R u76 Z2258 76),Z3321⟩,⟨⟨Z771,Z4115,Z771,Z771⟩,(R Z1601 u127 127),(R u64 Z2443 64),Z3570⟩,⟨(R Z985 u81 81),Z1813,(R u120 Z2690 120),Z3782⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3971,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u57 Z1242 57),Z2052,(R u121 Z3041 121)⟩,⟨⟨(R u76 Z545 76),Z4062,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u85 Z1488 85),(R Z2299 u46 46),Z3385⟩,⟨⟨(R Z802 u12 12),Z4134,(R Z802 u12 12),(R Z802 u12 12)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2565 u58 58),Z3619⟩,⟨(R u21 Z1045 21),Z1868,(R u120 Z2791 120),Z3830⟩⟩,⟨⟨⟨Z346,Z4001,Z346,Z346⟩,(R (R Z1312 u28 28) u58 58),Z2112,(R Z3155 u127 127)⟩,⟨⟨Z618,Z4079,Z618,Z618⟩,Z1519,(R u110 Z2370 110),Z3471⟩,⟨⟨Z883,(R Z4153 u127 127),Z883,Z883⟩,Z1734,Z2627,Z3658⟩,⟨(R u21 Z1082 21),(R u101 Z1898 101),Z2851,Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

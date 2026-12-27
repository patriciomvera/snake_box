import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2755209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408169) (lf 57349) (lf 57349)) (node (lf 55528088969221) (lf 16644735060) (lf 55528088969221) (lf 55528088969221)) (lf 127008023060679) (lf 1585320401323032608)) (node (node (lf 40134926016521) (lf 3391835) (lf 40134926016521) (lf 40134926016521)) (lf 15906218125) (lf 6376005711) (lf 893035)) (node (node (lf 15944596496389) (lf 98966247473176) (lf 15944596496389) (lf 15944596496389)) (lf 1564823) (lf 119311307415701) (lf 2056371)) (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (lf 12953575611) (lf 16846119067) (lf 2089213))) (node (node (node (lf 4630585349) (lf 3424565) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 16644866148) (lf 1368103) (lf 1368103)) (lf 12101532530700077023300) (lf 128108474425541)) (node (node (lf 110512261243017) (lf 3506533) (lf 110512261243017) (lf 110512261243017)) (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 16980484301)) (node (node (lf 86321931657349) (lf 92369446043676) (lf 86321931657349) (lf 86321931657349)) (lf 1531963) (lf 122610110881943) (lf 16712130791)) (node (node (lf 4228079639) (lf 138550545711156) (lf 4228079639) (lf 4228079639)) (lf 1597507) (lf 68725718491165) (lf 1144052860462039232))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929636) (lf 8560262142083443753096) (lf 13208364209916567142438)) (node (node (lf 113811198713999) (lf 3342703) (lf 113811198713999) (lf 113811198713999)) (lf 11879686289) (lf 114912724066449) (lf 16040714415)) (node (node (lf 5838659591) (lf 12885426211) (lf 5838659591) (lf 5838659591)) (lf 68723570860085) (lf 119311441666201) (lf 8389615675)) (node (node (lf 6510092321) (lf 13423370312) (lf 6510092321) (lf 6510092321)) (lf 55531042086981) (lf 1826911) (lf 3358983))) (node (node (node (lf 13355835527) (lf 3244369) (lf 13355835527) (lf 13355835527)) (lf 1532067) (lf 5436448781) (lf 1621353597059530792)) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (lf 33538661834773) (lf 14698602707) (lf 1007667)) (node (node (lf 1261025489527668744) (lf 15435874339) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103915996946589) (lf 1794139) (lf 16980599021)) (node (node (lf 1008911880453030032) (lf 17046683715) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 7822338331541218279556) (lf 123710025195735) (lf 3490073)))) (node (node (node (node (lf 1335429) (lf 3522857) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 125358687682646) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 118211393151111) (lf 8302034753247350751392)) (node (node (lf 84122371432583) (lf 3342685) (lf 84122371432583) (lf 84122371432583)) (lf 4228259887) (lf 7449731143) (lf 1941739)) (node (node (lf 46730922074117) (lf 109961363914776) (lf 46730922074117) (lf 46730922074117)) (lf 1581237) (lf 8117540287063797563540) (lf 9224480056518695862450)) (node (node (lf 51131384569877) (lf 105565196386356) (lf 51131384569877) (lf 51131384569877)) (lf 17114325167) (lf 68725987057755) (lf 17114800321))) (node (node (node (lf 4630683653) (lf 3178813) (lf 4630683653) (lf 4630683653)) (node (lf 11745435815) (lf 16644882534) (lf 11745435815) (lf 11745435815)) (lf 12101532530700077006856) (lf 128108474179749)) (node (node (lf 86321394720901) (lf 3424615) (lf 86321394720901) (lf 86321394720901)) (lf 35737416622097) (lf 53331750412305) (lf 139104127590573)) (node (node (lf 99516339626117) (lf 109961632350236) (lf 99516339626117) (lf 99516339626117)) (lf 4228341787) (lf 9076798002144061571222) (lf 17114783959)) (node (node (lf 10551960966120767406094) (lf 109964048269376) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 811075) (lf 123709890977949) (lf 3219847))) (node (node (node (lf 2617319431) (lf 3408201) (lf 2617319431) (lf 2617319431)) (lf 11342766245) (lf 12175328519692063703106) (lf 127008828350631)) (node (node (lf 82209907356971112272592904) (lf 3252619) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 7084346957107568115856) (lf 123709085524113) (lf 16040960177)) (node (node (lf 118207768879239) (lf 1335363) (lf 118207768879239) (lf 118207768879239)) (lf 68723839311925) (lf 123709622493337) (lf 16980598971)) (node (node (lf 53330676293661) (lf 14362894422) (lf 53330676293661) (lf 53330676293661)) (lf 97926681115941660810297348) (lf 53332690001999) (lf 3293453))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 7315496973) (lf 16712016103)) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (lf 1387141674136125460) (lf 1744981) (lf 1666398938913718322)) (node (node (lf 14563942553) (lf 1925283) (lf 14563942553) (lf 14563942553)) (lf 9298023808194401697964) (lf 6376087635) (lf 2089087)) (node (node (lf 417827) (lf 123158724870216) (lf 417827) (lf 417827)) (lf 47834058006599) (lf 140202699579599) (lf 3326235)))) (node (node (node (node (lf 1597575) (lf 3260715) (lf 1597575) (lf 1597575)) (node (lf 125905424130181) (lf 139652339056726) (lf 125905424130181) (lf 125905424130181)) (lf 8486430125394151096454) (lf 8634112179769926238370)) (node (node (lf 110512261111943) (lf 3440993) (lf 110512261111943) (lf 110512261111943)) (lf 7449468967) (lf 14027448519) (lf 1941613)) (node (node (lf 46732801122309) (lf 125354526933016) (lf 46732801122309) (lf 46732801122309)) (lf 1581225) (lf 9003002018649834291348) (lf 16712114357)) (node (node (lf 103914654638235) (lf 116560312827956) (lf 103914654638235) (lf 103914654638235)) (lf 35738356260897) (lf 53332555767885) (lf 16980582625))) (node (node (node (lf 11074084997) (lf 3408193) (lf 11074084997) (lf 11074084997)) (node (lf 11745419399) (lf 2031851) (lf 11745419399) (lf 11745419399)) (lf 114912455614601) (lf 9003056068993060733092)) (node (node (lf 112710479093893) (lf 3178861) (lf 112710479093893) (lf 112710479093893)) (lf 35737416572945) (lf 12396576851988690042896) (lf 69826438291503)) (node (node (lf 6641530511650192507012) (lf 10469859356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16845889723) (lf 123709622509781) (lf 2023639)) (node (node (lf 1318945) (lf 125357211287616) (lf 1318945) (lf 1318945)) (lf 1859779) (lf 123709890928845) (lf 3293443))) (node (node (node (lf 4764917767) (lf 3539273) (lf 4764917767) (lf 4764917767)) (lf 385069) (lf 1695939) (lf 9076843046387410583718)) (node (node (lf 6493974569610265067656) (lf 3375485) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11289668610479358230546) (lf 5839167571) (lf 1941737)) (node (node (lf 1253401) (lf 14227767331) (lf 1253401) (lf 1253401)) (lf 68723570810925) (lf 136904298930377) (lf 9372081034554964132026)) (node (node (lf 53330676293649) (lf 15302418532) (lf 53330676293649) (lf 53330676293649)) (lf 112713432342661) (lf 6510338127) (lf 3457297))) (node (node (node (lf 40133852209159) (lf 3539285) (lf 40133852209159) (lf 40133852209159)) (lf 7315234829) (lf 14832738501) (lf 128108608430249)) (node (node (lf 14161240211) (lf 123154966773776) (lf 14161240211) (lf 14161240211)) (lf 103915996995749) (lf 1531270608053633044) (lf 2007251)) (node (node (lf 3959660571) (lf 16912769148) (lf 3959660571) (lf 3959660571)) (lf 1564735) (lf 104576584825608357357961242) (lf 1720444884831944766)) (node (node (lf 1466531) (lf 16644636744) (lf 1466531) (lf 1466531)) (lf 56629748359175) (lf 1144036915530088654) (lf 3359007)))) (node (node (node (node (lf 1089541) (lf 3211569) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 15772418144) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 57729259987013) (lf 13134568226422340206628)) (node (node (lf 110511187370117) (lf 3375461) (lf 110511187370117) (lf 110511187370117)) (lf 11879702695) (lf 13893165199) (lf 13429788191944845393964)) (node (node (lf 117108257235091) (lf 138548666662936) (lf 117108257235091) (lf 117108257235091)) (lf 2039977) (lf 1540282755446358038) (lf 16443547861)) (node (node (lf 8117288054694580748428) (lf 126455917625396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1441187618913386528) (lf 53332555702301) (lf 16980385985))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 17047576702) (lf 1384489) (lf 1384489)) (lf 7969930299079227113608) (lf 61029942616103)) (node (node (lf 1140973575) (lf 3211631) (lf 1140973575) (lf 1140973575)) (lf 11879702673) (lf 15101206735) (lf 16040911055)) (node (node (lf 1677910023) (lf 139648446742556) (lf 1677910023) (lf 1677910023)) (lf 1548349) (lf 123709622509769) (lf 2040025)) (node (node (lf 2214797329) (lf 16644571200) (lf 2214797329) (lf 2214797329)) (lf 42336097181701) (lf 121510330736797) (lf 3449251))) (node (node (node (lf 10134560903) (lf 3260747) (lf 10134560903) (lf 10134560903)) (lf 10994736881380318609442) (lf 1679437) (lf 57731273498697)) (node (node (lf 7674638256168252850312) (lf 3473789) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1532083) (lf 5839151123) (lf 1712305)) (node (node (lf 10330320810210796666888) (lf 15033172003) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103916399665309) (lf 8265118743802991411352) (lf 1711436586065690684)) (node (node (lf 123705863938193) (lf 2031683) (lf 123705863938193) (lf 123705863938193)) (lf 125908377247941) (lf 8523604059) (lf 3375385))) (node (node (node (lf 40133852209157) (lf 3473751) (lf 40133852209157) (lf 40133852209157)) (lf 11611185293) (lf 15906480269) (lf 136904835899593)) (node (node (lf 29138736029715) (lf 85772107743256) (lf 29138736029715) (lf 29138736029715)) (lf 9002857884217955877012) (lf 119311307530437) (lf 2023635)) (node (node (lf 120407060603027) (lf 105564391079976) (lf 120407060603027) (lf 120407060603027)) (lf 69823350956079) (lf 14967070931) (lf 17114816735)) (node (node (lf 24741763391493) (lf 123159530176596) (lf 24741763391493) (lf 24741763391493)) (lf 98531217821735768159698950) (lf 1585320401457348688) (lf 3211559))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 138552693194836) (lf 55528894341157) (lf 55528894341157)) (lf 118210990497927) (lf 15101321437)) (node (node (lf 40134926082057) (lf 3178845) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488437388) (lf 7449747535) (lf 909419)) (node (node (lf 29139004497941) (lf 105563317338136) (lf 29139004497941) (lf 29139004497941)) (lf 1368215) (lf 134704738771093) (lf 1859795)) (node (node (lf 33537051025429) (lf 16644374568) (lf 33537051025429) (lf 33537051025429)) (lf 12953575599) (lf 9224371956933029675162) (lf 17114833121))) (node (node (node (lf 1409392645) (lf 3473717) (lf 1409392645) (lf 1409392645)) (node (lf 56628003282983) (lf 138553766936676) (lf 56628003282983) (lf 56628003282983)) (lf 12101424440460528091144) (lf 130307497681093)) (node (node (lf 6198790635083801870468) (lf 3539301) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1450033) (lf 1712209) (lf 16980484269)) (node (node (lf 117108525703317) (lf 98966515908636) (lf 117108525703317) (lf 117108525703317)) (lf 4228358203) (lf 122609976533143) (lf 16712130775)) (node (node (lf 6375858203) (lf 139650057355316) (lf 6375858203) (lf 6375858203)) (lf 565315) (lf 105180088500219139439820828) (lf 3162371))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (lf 10920940888539839889416) (lf 647245) (lf 13208364209366475784230)) (node (node (lf 95667176464518) (lf 3482023) (lf 95667176464518) (lf 95667176464518)) (lf 12953460905) (lf 15101206733) (lf 131407143362735)) (node (node (lf 10268893331) (lf 12886237248) (lf 10268893331) (lf 10268893331)) (lf 68723570860061) (lf 136903762043033) (lf 8523833435)) (node (node (lf 35736342732825) (lf 14227767363) (lf 35736342732825) (lf 35736342732825)) (lf 55531042021381) (lf 53332690034775) (lf 3383707))) (node (node (node (lf 11208417415) (lf 3293521) (lf 11208417415) (lf 11208417415)) (lf 1053944579064430754) (lf 6241755205) (lf 15638257893)) (node (node (lf 5570224147) (lf 3408255) (lf 5570224147) (lf 5570224147)) (lf 33538661720085) (lf 14430134419) (lf 811091)) (node (node (lf 10268876937) (lf 15436374118) (lf 10268876937) (lf 10268876937)) (lf 139100905971885) (lf 6376104027) (lf 16980549869)) (node (node (lf 1335331) (lf 17047249022) (lf 1335331) (lf 1335331)) (lf 8412634141899923931268) (lf 123710025162959) (lf 3522841)))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 1597573) (lf 1597573)) (node (lf 95119098552453) (lf 15772336214) (lf 95119098552453) (lf 95119098552453)) (lf 127007486173319) (lf 1859683)) (node (node (lf 92918464454791) (lf 3318163) (lf 92918464454791) (lf 92918464454791)) (lf 3288719375) (lf 5302181903) (lf 1958123)) (node (node (lf 46732801155093) (lf 116558433779736) (lf 46732801155093) (lf 46732801155093)) (lf 1482921) (lf 9003002018649834406036) (lf 16980582645)) (node (node (lf 85837127663781805736280084) (lf 12080144436) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1144019871287689390) (lf 53332555816989) (lf 2089185))) (node (node (node (lf 4630814725) (lf 3277117) (lf 4630814725) (lf 4630814725)) (node (lf 127005338443943) (lf 138553901154406) (lf 127005338443943) (lf 127005338443943)) (lf 114912455614661) (lf 9003074085041039229124)) (node (node (lf 95118293082253) (lf 3457383) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605737) (lf 53331750395977) (lf 9298226494919463764140)) (node (node (lf 117108525670533) (lf 117658213859356) (lf 117108525670533) (lf 117108525670533)) (lf 12685107355) (lf 9076770979996205891734) (lf 2089207)) (node (node (lf 10551960982613844508694) (lf 116561118134336) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 1614019) (lf 139103053766869) (lf 3227907))) (node (node (node (lf 4764803079) (lf 3424585) (lf 4764803079) (lf 4764803079)) (lf 97318121808009) (lf 1695949) (lf 131407143297191)) (node (node (lf 97316510998665) (lf 3449251) (lf 97316510998665) (lf 97316510998665)) (lf 1466419) (lf 14027399313) (lf 1958121)) (node (node (lf 14429659287) (lf 1597603) (lf 14429659287) (lf 14429659287)) (lf 35738221912093) (lf 136903762026697) (lf 17114816731)) (node (node (lf 35736342700049) (lf 15033172035) (lf 35736342700049) (lf 35736342700049)) (lf 97926681115943859833552900) (lf 69825498701911) (lf 3326221))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 14027432133) (lf 15638257865)) (node (node (lf 14161191059) (lf 9663963152) (lf 14161191059) (lf 14161191059)) (lf 1387137825643986964) (lf 51132995510293) (lf 2023669)) (node (node (lf 7969714099905612644488) (lf 2031651) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9298023808194401697948) (lf 8255168603) (lf 69826438225983)) (node (node (lf 811043) (lf 125357748158536) (lf 811043) (lf 811043)) (lf 56630151028807) (lf 1144037465621479638) (lf 3440925)))) (node (node (node (node (lf 1335443) (lf 3309867) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 125359358771296) (lf 125906229502117) (lf 125906229502117)) (lf 8486466157489704943750) (lf 1876069)) (node (node (lf 84122371432581) (lf 3490145) (lf 84122371432581) (lf 84122371432581)) (lf 4228243471) (lf 14966989007) (lf 68726792429645)) (node (node (lf 83418980732527781374738436) (lf 10201423896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1581209) (lf 1761367) (lf 16980549861)) (node (node (lf 103914386186381) (lf 117659824472116) (lf 103914386186381) (lf 103914386186381)) (lf 1441187619047702576) (lf 68725987057749) (lf 16980582593))) (node (node (node (lf 13221568645) (lf 3440961) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 16912449643) (lf 15503581351) (lf 15503581351)) (lf 128107668906181) (lf 9003074083391570215076)) (node (node (lf 112711552966797) (lf 3244397) (lf 112711552966797) (lf 112711552966797)) (lf 11215841098488869093392) (lf 12396644407632502292496) (lf 69826438094895)) (node (node (lf 1237015) (lf 15771861020) (lf 1237015) (lf 1237015)) (lf 12550824091) (lf 119311441764553) (lf 16712114393)) (node (node (lf 2214830105) (lf 126456722931776) (lf 2214830105) (lf 2214830105)) (lf 1613893) (lf 123709890928797) (lf 3326211))) (node (node (node (lf 4765048839) (lf 3162443) (lf 4765048839) (lf 4765048839)) (lf 368675) (lf 1794255) (lf 9076870068535266164902)) (node (node (lf 7674566190327676371080) (lf 3391869) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1482931) (lf 6107603027) (lf 1941713)) (node (node (lf 18143619768341) (lf 14228414548) (lf 18143619768341) (lf 18143619768341)) (lf 68723570810909) (lf 123709622395033) (lf 2072701)) (node (node (lf 88521223381137) (lf 15435874371) (lf 88521223381137) (lf 88521223381137)) (lf 125908377215173) (lf 8523620447) (lf 3178773))) (node (node (node (lf 40134925950983) (lf 3359063) (lf 40134925950983) (lf 40134925950983)) (lf 11879686309) (lf 15906480325) (lf 16712016101)) (node (node (lf 7748434236364146507923) (lf 16644177936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058213) (lf 12544200348022960848916) (lf 2007219)) (node (node (lf 6107144219) (lf 17046683683) (lf 6107144219) (lf 6107144219)) (lf 4362592315) (lf 14967087323) (lf 14093884496544365527102)) (node (node (lf 1859747) (lf 138551887888456) (lf 1859747) (lf 1859747)) (lf 56630687948871) (lf 1843297) (lf 3408159)))) (node (node (node (node (lf 872488965) (lf 3227955) (lf 872488965) (lf 872488965)) (node (lf 8412526040113757855906) (lf 16644833376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 57729796874311) (lf 13134550210374361710628)) (node (node (lf 110512261111941) (lf 3391845) (lf 110512261111941) (lf 110512261111941)) (lf 11745419407) (lf 16040845519) (lf 16980484325)) (node (node (lf 99516339626131) (lf 139648178307096) (lf 99516339626131) (lf 99516339626131)) (lf 2039961) (lf 1540278906820018198) (lf 16443547829)) (node (node (lf 8117414157133615939732) (lf 12080472116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1581247) (lf 68725987057693) (lf 2040033))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 16913465468) (lf 26940786647049) (lf 26940786647049)) (lf 8560226109437932765320) (lf 13208364209916567371846)) (node (node (lf 5301723143) (lf 3244399) (lf 5301723143) (lf 5301723143)) (lf 97318390276241) (lf 14027448465) (lf 16040911023)) (node (node (lf 5838675991) (lf 11274616867) (lf 5838675991) (lf 5838675991)) (lf 35738222026805) (lf 136904298930391) (lf 2056315)) (node (node (lf 4362346521) (lf 138551351017536) (lf 4362346521) (lf 4362346521)) (lf 55531042054213) (lf 139103053717661) (lf 3482023))) (node (node (node (lf 11208302727) (lf 3293515) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 5436448837) (lf 57731273498665)) (node (node (lf 7674638256168252833928) (lf 3506557) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466515) (lf 14430150867) (lf 1071986469257216176)) (node (node (lf 1261025489527685140) (lf 15033720928) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 139100906021045) (lf 9150593986187843240088) (lf 1711436586065559612)) (node (node (lf 123705863905425) (lf 2031811) (lf 123705863905425) (lf 123705863905425)) (lf 117111747289221) (lf 69825364418639) (lf 3408153))) (node (node (node (lf 40134925950981) (lf 3490135) (lf 40134925950981) (lf 40134925950981)) (lf 15906218149) (lf 8707854109071898083468) (lf 128108474212521)) (node (node (lf 46730922074131) (lf 10200834072) (lf 46730922074131) (lf 46730922074131)) (lf 1466535) (lf 117112149942421) (lf 2023603)) (node (node (lf 120409073885339) (lf 109962437656616) (lf 120409073885339) (lf 120409073885339)) (lf 8523358271) (lf 16846151899) (lf 17114718431)) (node (node (lf 55528357437477) (lf 125358553464916) (lf 55528357437477) (lf 55528357437477)) (lf 118211393167559) (lf 1585320401457348640) (lf 3227943))))) (node (node (node (node (node (lf 1106053) (lf 3457321) (lf 1106053) (lf 1106053)) (node (lf 55528894275589) (lf 139652204838996) (lf 55528894275589) (lf 55528894275589)) (lf 127007083520135) (lf 15101321377)) (node (node (lf 79791760533807327459983364) (lf 3277149) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433647) (lf 5436465167) (lf 876643)) (node (node (lf 46731190542357) (lf 10201096216) (lf 46731190542357) (lf 46731190542357)) (lf 12819161239) (lf 121510330671253) (lf 1859763)) (node (node (lf 51129237069845) (lf 138549740404776) (lf 51129237069845) (lf 51129237069845)) (lf 17114341567) (lf 1810525) (lf 2089209))) (node (node (node (lf 4630618117) (lf 3506485) (lf 4630618117) (lf 4630618117)) (node (lf 56627600613383) (lf 139653278580836) (lf 56627600613383) (lf 56627600613383)) (lf 12101532526851584983048) (lf 130307497681061)) (node (node (lf 7379454317793297612932) (lf 3359079) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 35737416622121) (lf 53331750412361) (lf 15906480301)) (node (node (lf 117108257235077) (lf 105563585773596) (lf 117108257235077) (lf 117108257235077)) (lf 4094124059) (lf 9076798002144061571270) (lf 2040055)) (node (node (lf 6375530511) (lf 12885450816) (lf 6375530511) (lf 6375530511)) (lf 581699) (lf 105181121517887267174711324) (lf 3187075))) (node (node (node (lf 1006706695) (lf 3342663) (lf 1006706695) (lf 1006706695)) (lf 10920940892388331929608) (lf 745549) (lf 128108608643239)) (node (node (lf 113261375774854) (lf 3359091) (lf 113261375774854) (lf 113261375774854)) (lf 11879653521) (lf 14027432081) (lf 9372022478413690945710)) (node (node (lf 118207768879251) (lf 548899) (lf 118207768879251) (lf 118207768879251)) (lf 35738221977645) (lf 123709622493385) (lf 8523833403)) (node (node (lf 53328528777241) (lf 14228676692) (lf 53328528777241) (lf 53328528777241)) (lf 97926090784102505085681668) (lf 69825498701915) (lf 3178761))) (node (node (node (lf 13355901063) (lf 3342673) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 7315497029) (lf 136904835916005)) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (lf 11363464594523139899412) (lf 14698569875) (lf 811059)) (node (node (lf 14563877013) (lf 876579) (lf 14563877013) (lf 14563877013)) (lf 139100905971869) (lf 6241869907) (lf 16980549853)) (node (node (lf 303139) (lf 116561655005256) (lf 303139) (lf 303139)) (lf 8412670172895966150788) (lf 140202833862871) (lf 3244315)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 16644751446) (lf 125905692598437) (lf 125905692598437)) (lf 127008023044231) (lf 6913040483)) (node (node (lf 110510650499207) (lf 3375457) (lf 110510650499207) (lf 110510650499207)) (lf 7449485359) (lf 7449862223) (lf 1925347)) (node (node (lf 29139004465157) (lf 117657945423896) (lf 29139004465157) (lf 29139004465157)) (lf 1482905) (lf 9002984002601856041108) (lf 16712114405)) (node (node (lf 85837127663781805736280076) (lf 13087703092) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1581121) (lf 68725718605909) (lf 2089153))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 11342766215) (lf 139653412798566) (lf 11342766215) (lf 11342766215)) (lf 119310502125765) (lf 9003074085041039229092)) (node (node (lf 112710479126669) (lf 3539303) (lf 112710479126669) (lf 112710479126669)) (lf 26941055115281) (lf 53331750395921) (lf 1957999)) (node (node (lf 117110136348821) (lf 123155772080156) (lf 117110136348821) (lf 117110136348821)) (lf 16845873339) (lf 9076798002144061472918) (lf 16577781975)) (node (node (lf 10551960982613844508686) (lf 117660629778496) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 1630403) (lf 121510733455517) (lf 3252619))) (node (node (node (lf 1543626759) (lf 3457353) (lf 1543626759) (lf 1543626759)) (lf 11342749833) (lf 1679555) (lf 9076870068535266394310)) (node (node (lf 97317584773261) (lf 3187075) (lf 97317584773261) (lf 97317584773261)) (lf 3959857203) (lf 15101206673) (lf 1958097)) (node (node (lf 14429642899) (lf 13422362659) (lf 14429642899) (lf 14429642899)) (lf 68723839311917) (lf 119311307448473) (lf 17114816699)) (node (node (lf 53328528744465) (lf 15033983072) (lf 53328528744465) (lf 53328528744465)) (lf 117111747322053) (lf 6510338135) (lf 3211535))) (node (node (node (lf 13745036271623) (lf 3473749) (lf 13745036271623) (lf 13745036271623)) (lf 7315234853) (lf 14832771277) (lf 15638257833)) (node (node (lf 10403111059) (lf 98965710602256) (lf 10403111059) (lf 10403111059)) (lf 11363464594523139899412) (lf 1531274456545771588) (lf 2056437)) (node (node (lf 1269787) (lf 2031779) (lf 1269787) (lf 1269787)) (lf 9298023808194401632412) (lf 6376087579) (lf 1720444884832075870)) (node (node (lf 1351843) (lf 126457259802696) (lf 1351843) (lf 1351843)) (lf 56630687899719) (lf 1144037465621479630) (lf 3490077)))) (node (node (node (node (lf 1597587) (lf 3326251) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 126458870415456) (lf 125905692565637) (lf 125905692565637)) (lf 1646665) (lf 59930162274341)) (node (node (lf 92918464454789) (lf 3514795) (lf 92918464454789) (lf 92918464454789)) (lf 7449600047) (lf 14966972615) (lf 68726792429613)) (node (node (lf 83418980840616371454885892) (lf 15771828248) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 2040001) (lf 52232641372183) (lf 16980549845)) (node (node (lf 121508719763613) (lf 123157382692916) (lf 121508719763613) (lf 121508719763613)) (lf 1441187619047702560) (lf 53332555767837) (lf 2072801))) (node (node (node (lf 10000375941) (lf 3473729) (lf 10000375941) (lf 10000375941)) (node (lf 15503515783) (lf 16913358972) (lf 15503515783) (lf 15503515783)) (lf 119310502109321) (lf 9003074085041038983332)) (node (node (lf 918820095555379332) (lf 3309933) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879702697) (lf 123709085573321) (lf 13503516619794991923246)) (node (node (lf 1677910035) (lf 16644276252) (lf 1677910035) (lf 1677910035)) (lf 16845856923) (lf 136903762043093) (lf 2040053)) (node (node (lf 4362346525) (lf 12885778496) (lf 4362346525) (lf 4362346525)) (lf 46734412161093) (lf 123709890863261) (lf 3350935))) (node (node (node (lf 79187223900077411688054791) (lf 3195211) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 483373) (lf 1794243) (lf 9076870067985174806694)) (node (node (lf 7674638247921714299016) (lf 3416479) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550840499) (lf 5704933395) (lf 1941681)) (node (node (lf 13745439023113) (lf 14362001443) (lf 13745439023113) (lf 13745439023113)) (lf 95509714816837451367415836) (lf 136904298930329) (lf 68726792364093)) (node (node (lf 123705863938201) (lf 15436636262) (lf 123705863938201) (lf 123705863938201)) (lf 117111478853765) (lf 69825364451415) (lf 3277077))) (node (node (node (lf 13745036271621) (lf 3408215) (lf 13745036271621) (lf 13745036271621)) (lf 12685025453) (lf 13758931085) (lf 15638241481)) (node (node (lf 1220629) (lf 138548129792016) (lf 1220629) (lf 1220629)) (lf 12148056213) (lf 1531274456545656852) (lf 2056439)) (node (node (lf 10404369013426366930962) (lf 17046986878) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 69823350956091) (lf 16846135515) (lf 1720444884026638398)) (node (node (lf 1351717) (lf 139651399532616) (lf 1351717) (lf 1351717)) (lf 56630687883271) (lf 53332690051153) (lf 3522847)))) (node (node (node (node (lf 1409359877) (lf 3375413) (lf 1409359877) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 138553498501216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 44535120453641) (lf 13134568224772871192612)) (node (node (lf 92919001391241) (lf 3424613) (lf 92919001391241) (lf 92919001391241)) (lf 12819226767) (lf 14966972559) (lf 15906676941)) (node (node (lf 117108525670547) (lf 10469269532) (lf 117108525670547) (lf 117108525670547)) (lf 16711491737) (lf 1540282755446259734) (lf 16443416757)) (node (node (lf 8117414155484147122316) (lf 15772057652) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1581245) (lf 68725718556749) (lf 2040001))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128457) (lf 17047683198) (lf 57727649128457) (lf 57727649128457)) (lf 8560262138234951729288) (lf 13208364209916567371814)) (node (node (lf 9961593105863934074886) (lf 3285391) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879686313) (lf 123709085556937) (lf 17114718415)) (node (node (lf 47830433718279) (lf 12080021539) (lf 47830433718279) (lf 47830433718279)) (lf 35738222026781) (lf 123709622509721) (lf 8523849851)) (node (node (lf 6509830169) (lf 139650862661696) (lf 6509830169) (lf 6509830169)) (lf 46734143692805) (lf 139103053652125) (lf 3514795))) (node (node (node (lf 13355786375) (lf 3342667) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 6241787981) (lf 57731273269289)) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 14698586323) (lf 1007715)) (node (node (lf 1261021641035644936) (lf 15301640227) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139100906021021) (lf 9150593986187843141784) (lf 14020088513050138345532)) (node (node (lf 864779649611399312) (lf 16912449603) (lf 864779649611399312) (lf 864779649611399312)) (lf 125907840311429) (lf 8523604055) (lf 3424537))) (node (node (node (lf 22541666230281) (lf 3539287) (lf 22541666230281) (lf 22541666230281)) (lf 12684992653) (lf 1695823) (lf 16712016073)) (node (node (lf 29139004465171) (lf 10939990040) (lf 29139004465171) (lf 29139004465171)) (lf 1466519) (lf 121510599237829) (lf 2056419)) (node (node (lf 102265051635858) (lf 116559507521576) (lf 102265051635858) (lf 102265051635858)) (lf 8523341883) (lf 14967070875) (lf 17114587327)) (node (node (lf 29139809902597) (lf 126458065109076) (lf 29139809902597) (lf 29139809902597)) (lf 127007486189767) (lf 12986944728738600452128) (lf 3326247))))) (node (node (node (node (node (lf 1204357) (lf 3506473) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 123159664394326) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 127008023109831) (lf 15101305041)) (node (node (lf 79791760605864921497911300) (lf 3293533) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719399) (lf 6375989319) (lf 1007723)) (node (node (lf 29138736029701) (lf 13087473688) (lf 29138736029701) (lf 29138736029701)) (lf 1107989973884518550) (lf 9003002018649834406084) (lf 1728691)) (node (node (lf 51131384569883) (lf 139649252048936) (lf 51131384569883) (lf 51131384569883)) (lf 17114325179) (lf 53332555817045) (lf 17114800353))) (node (node (node (lf 2483200005) (lf 3522869) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 15435915366) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12101532530700077023240) (lf 125909316706469)) (node (node (lf 9887797121270329483268) (lf 3408231) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26941189333009) (lf 44535523123217) (lf 139104127590605)) (node (node (lf 117110136316053) (lf 13087506460) (lf 117110136316053) (lf 117110136316053)) (lf 4228341811) (lf 8191327264458147414166) (lf 17114783975)) (node (node (lf 6375858199) (lf 13087801408) (lf 6375858199) (lf 6375858199)) (lf 680003) (lf 123709890978005) (lf 3195139))) (node (node (node (lf 1543577607) (lf 3375433) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331913224) (lf 745551) (lf 128108608413863)) (node (node (lf 1187857) (lf 3391859) (lf 1187857) (lf 1187857)) (lf 12953460881) (lf 15101206729) (lf 1958125)) (node (node (lf 10268893319) (lf 1597475) (lf 10268893319) (lf 10268893319)) (lf 35738221977629) (lf 136904298930389) (lf 16980599003)) (node (node (lf 35736342732817) (lf 14362001475) (lf 35736342732817) (lf 35736342732817)) (lf 97926681079912863791333380) (lf 6510338139) (lf 3178765))) (node (node (node (lf 13356032135) (lf 3375445) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 7315628109) (lf 128108608659657)) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (lf 1387141674136125476) (lf 8043744303020015894674) (lf 679987)) (node (node (lf 10805780617) (lf 1335403) (lf 10805780617) (lf 10805780617)) (lf 139100905906333) (lf 6241869851) (lf 9335178535360133824700)) (node (node (lf 319523) (lf 117661166649416) (lf 319523) (lf 319523)) (lf 1630279) (lf 140202699612375) (lf 3277083)))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 138552827412566) (lf 125906229469349) (lf 125906229469349)) (lf 7896134315035445444742) (lf 15504023779)) (node (node (lf 110511187370119) (lf 3408225) (lf 110511187370119) (lf 110511187370119)) (lf 4228243495) (lf 7449731087) (lf 2056427)) (node (node (lf 46732801187861) (lf 123155503644696) (lf 46732801187861) (lf 46732801187861)) (lf 2039989) (lf 9003002017000365523092) (lf 16712114389)) (node (node (lf 85837127663781805736230924) (lf 109963242962996) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738356260913) (lf 68725718605853) (lf 2072825))) (node (node (node (lf 10000343173) (lf 3375425) (lf 10000343173) (lf 10000343173)) (node (lf 15503532199) (lf 2031723) (lf 15503532199) (lf 15503532199)) (lf 110514274869385) (lf 8707908163813707907236)) (node (node (lf 95118293049477) (lf 3342697) (lf 95118293049477) (lf 95118293049477)) (lf 35737416605713) (lf 53331750363153) (lf 69826438291535)) (node (node (lf 117110136283269) (lf 125354795368476) (lf 117110136283269) (lf 117110136283269)) (lf 12819325083) (lf 9076798001593970114710) (lf 2023655)) (node (node (lf 10551960982613844475918) (lf 123158187999296) (lf 10551960982613844475918) (lf 10551960982613844475918)) (lf 1728707) (lf 139103053766813) (lf 3260675))) (node (node (node (lf 2617434119) (lf 3490121) (lf 2617434119) (lf 2617434119)) (lf 8560081976655523119240) (lf 1794253) (lf 9076870068535266394278)) (node (node (lf 97317584773257) (lf 3219847) (lf 97317584773257) (lf 97317584773257)) (lf 3557187603) (lf 1728595) (lf 1958065)) (node (node (lf 14429642887) (lf 13423108168) (lf 14429642887) (lf 14429642887)) (lf 68723839311901) (lf 136903762026649) (lf 16846119099)) (node (node (lf 53330676293657) (lf 15301640259) (lf 53330676293657) (lf 53330676293657)) (lf 125907840344261) (lf 69825498701903) (lf 3244303))) (node (node (node (lf 22541666164743) (lf 3490133) (lf 22541666164743) (lf 22541666164743)) (lf 7315365933) (lf 15906513101) (lf 136904835915977)) (node (node (lf 12013723795) (lf 105562780467216) (lf 12013723795) (lf 12013723795)) (lf 1387141674136010772) (lf 1531274456545771540) (lf 2007267)) (node (node (lf 1946378259) (lf 16912449571) (lf 1946378259) (lf 1946378259)) (lf 9298023808193998979228) (lf 6107586587) (lf 1720444884832075838)) (node (node (lf 1368227) (lf 15772221512) (lf 1368227) (lf 1368227)) (lf 47833655336967) (lf 1144037465621446862) (lf 3522845)))) (node (node (node (node (lf 873787397950718084) (lf 3178801) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436549) (lf 15033262176) (lf 125906229436549) (lf 125906229436549)) (lf 44535120453701) (lf 13134568226422340206660)) (node (node (lf 110510650499205) (lf 3539297) (lf 110510650499205) (lf 110510650499205)) (lf 7449468943) (lf 16040714439) (lf 13429720636300764741676)) (node (node (lf 86321931657363) (lf 16644243480) (lf 86321931657363) (lf 86321931657363)) (lf 1384601) (lf 1540282755446358086) (lf 16980549813)) (node (node (lf 6936696433977169445004) (lf 125356405981236) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1441187619047604256) (lf 68725987057741) (lf 2072769))) (node (node (node (lf 11074117765) (lf 3506497) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 17046683755) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 918828892453707908) (lf 3342701) (lf 918828892453707908) (lf 918828892453707908)) (lf 12953460911) (lf 14027448521) (lf 17114718439)) (node (node (lf 47830433718291) (lf 138548935098396) (lf 47830433718291) (lf 47830433718291)) (lf 9224227824150620029082) (lf 119311441764505) (lf 2040041)) (node (node (lf 6509830173) (lf 15772155968) (lf 6509830173) (lf 6509830173)) (lf 55530505183301) (lf 139103053717709) (lf 3416479))) (node (node (node (lf 9597689991) (lf 3244363) (lf 9597689991) (lf 9597689991)) (lf 876591) (lf 1053962173398220994) (lf 1908841)) (node (node (lf 7674638256168252850316) (lf 3441021) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170899) (lf 6107619411) (lf 1908913)) (node (node (lf 10330320810210796666888) (lf 14362632278) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115557187741) (lf 136903761928345) (lf 1711436586065690716)) (node (node (lf 106113677893777) (lf 1597547) (lf 106113677893777) (lf 106113677893777)) (lf 125907571875973) (lf 6376087639) (lf 3293461))) (node (node (node (lf 22541666164741) (lf 3424599) (lf 22541666164741) (lf 22541666164741)) (lf 12684992677) (lf 15906611405) (lf 15638241449)) (node (node (lf 15944596496403) (lf 139647641436176) (lf 15944596496403) (lf 15944596496403)) (lf 103915996881045) (lf 121510599237843) (lf 2023651)) (node (node (lf 102814874558611) (lf 98967321215016) (lf 102814874558611) (lf 102814874558611)) (lf 4362592303) (lf 14832853147) (lf 14093884496544365527102)) (node (node (lf 29140078370853) (lf 117661971955796) (lf 29140078370853) (lf 29140078370853)) (lf 98531217785703672605851654) (lf 53332689952801) (lf 3227941)))) (node (node (node (node (lf 2483101701) (lf 3391797) (lf 2483101701) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 139653010145376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 57729796874249) (lf 13134568226422339960868)) (node (node (lf 110511187435657) (lf 3457381) (lf 110511187435657) (lf 110511187435657)) (lf 16040583343) (lf 16040714383) (lf 15906676909)) (node (node (lf 117110136283283) (lf 10940022812) (lf 117110136283283) (lf 117110136283283)) (lf 1116998272785121432) (lf 12617996332616565440534) (lf 17114800375)) (node (node (lf 8117414157133615890572) (lf 16644472884) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1581233) (lf 68725718556701) (lf 1843393))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 10920688686960707141640) (lf 139654889193596) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8560262142083443769480) (lf 13208337187768711561254)) (node (node (lf 96216999387271) (lf 3309935) (lf 96216999387271) (lf 96216999387271)) (lf 12953460909) (lf 14027432137) (lf 17114718383)) (node (node (lf 5838659603) (lf 12080930868) (lf 5838659603) (lf 5838659603)) (lf 68723839311931) (lf 136903762043081) (lf 8389615707)) (node (node (lf 4362346513) (lf 13422362691) (lf 4362346513) (lf 4362346513)) (lf 55530236715013) (lf 9298167940976811278492) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3178833) (lf 11208351879) (lf 11208351879)) (lf 1532079) (lf 7315529805) (lf 57731139051561)) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 14295916691) (lf 1007699)) (node (node (lf 1261025489527685128) (lf 15302156388) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106115557073053) (lf 9150593986187708924056) (lf 1711436585126035516)) (node (node (lf 1008911880453062808) (lf 16913031292) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 125908377182341) (lf 8523604047) (lf 3473689))) (node (node (node (lf 40133852274697) (lf 3359067) (lf 40133852274697) (lf 40133852274697)) (lf 15906349229) (lf 5436465223) (lf 15638012073)) (node (node (lf 46732801122323) (lf 92369177608216) (lf 46732801122323) (lf 46732801122323)) (lf 1564839) (lf 134704738771141) (lf 2056403)) (node (node (lf 119859250946194) (lf 117659019165736) (lf 119859250946194) (lf 119859250946194)) (lf 8523341871) (lf 14698569883) (lf 9408965512754617893054)) (node (node (lf 55528894308389) (lf 14227955796) (lf 55528894308389) (lf 55528894308389)) (lf 113812943986823) (lf 1585320401457250336) (lf 3375401))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145a520c3ed0a2d 0x24d2521c3f30b92 0xce41a387670b76 0x291e4658890948b) (w 0x292e2fd8a498fba 0x1462526c73d0ee1 0x1b7c2764a4f89a2 0x1b7c3b84a518eae)) (q (w 0x295646a889a94a7 0x1f643e188730a39 0x173452cc15f14af 0x29762e6851c94b7) (w 0x149252fc10b05d1 0x21ca530c7290bd2 0x29964238a6391c2 0x223c533c8d511a5))) (q (q (w 0x29ae2fd875714d3 0xa536c6930b2e 0x18d2537c06f00ee 0x193a317c62f0dde) (w 0x5fa31ac6fb0e0a 0x1bee0cc819f0656 0x1464538ca630fb1 0x29d6373851894e7)) (q (w 0x142c01e811d002d 0x1bc42844a778a0e 0x1bfc28545098a22 0x29e626884ee8a23) (w 0x149c294872d0821 0x29f647088de94f7 0x17743ad877111a2 0x1be42964a7f8e7a)))) (q (q (q (w 0x178c1fd85278a4e 0x2a061ea850c8a5b 0x40c1744a83825e 0x2a1e3738347150b) (w 0x28ea52ec13b14b9 0x26ba544c7110e2e 0x2642545c7930f22 0x2a364cf898f0a96)) (q (w 0x26e44d4854b1355 0x153c2ab89e4951f 0x27c42a68a009523 0x152c4854a919522) (w 0x2a4e54889171212 0x21cc54ac8e110cd 0x208446587ea952f 0x20c2172c2e5031e))) (q (q (w 0x233c42a4a9991aa 0x2a76470888c9537 0x2a862ff8a9f91be 0x23163e188c50dd1) (w 0x21e2551c8cb1041 0x186a552c8ab1186 0x23544344aa78dc6 0x18aa555c88f1553)) (q (w 0x18aa556c3d30d36 0x2a744394aaf8cf6 0x224a558c517153b 0x2ad641b8ab3912a) (w 0x2a6440f4ab78bfe 0x2aee44785fc9573 0x21aa55ec4010a55 0x13cc3f58abf9196))))) (q (q (q (q (w 0x1b7c3b64ac1831e 0x2b161e685069587 0x2342563c8e1105d 0x155c4cf4ac991c2) (w 0xf342844acb931e 0x1c4438589a0959b 0x2b463de87ec959f 0x2b4e38587151401)) (q (w 0x1124409888b10b5 0x1afc1314ad584b2 0x1c2c4cf4ad78d16 0x47c00b4ad98e2e) (w 0x2b76201801695b7 0x205612c87b51029 0x186a56fc4db0a15 0x1c542854ae18dca))) (q (q (w 0x16e422b4ae38b76 0x11ac21f4ae58b5a 0x235440f4ae7887a 0x25b44ed801695d3) (w 0x21bc44a882493b7 0x13c4576c2eb15d7 0x15042ab8a0c95df 0x27c42a189e68aaf)) (q (w 0x230c43645578aae 0x2bc630d84f1113e 0xf342dc811d0a11 0x2bd6397865295e7) (w 0x237a1c3c38704c5 0x2be61cb8af7958e 0x2b7257dc89510dd 0x23844524add875a)))) (q (q (q (w 0x2bfe3a1877095fb 0x962580c6e709e1 0x11c422b48139026 0x5e42c14b038ae6) (w 0x294c28c4b0589ca 0x2c1e3e1887311be 0x2c2626d830314f5 0xba4585caa311ad)) (q (w 0x40c2cd83530eb6 0x2b965728a76961b 0x1d6a587c8cb11ad 0x2c4e1778b119616) (w 0x25ec38481ff0e76 0x25ee1a9831905f6 0x25ec4c7812f15b5 0x18ac28689eb01ea))) (q (q (w 0x16dc23b847113e6 0x24a42c2857308ae 0x27bc26d870f15ca 0x166c4bd4adb83de) (w 0x2c563c789f292f7 0x115c1ec89eb12f6 0x3a44c787090af6 0x3d401e8017023e)) (q (w 0x24a456d850b0a0e 0x136c3878b0915ca 0xeb44f7840f13ca 0x191c03381ef0e42) (w 0x166c3ad497b8c92 0x2844507873d13df 0x1ee446b87850f1e 0x25fc0ff82ef1042)))))) (q (q (q (q (q (w 0x1e4c4d64adb845e 0x2c261a98347141e 0x142426e847708ad 0x9ec10c803b0a1a) (w 0xf4c31586310492 0x40c5848adb1412 0x1c3c50581ef1326 0x2b6e2ba87089413)) (q (w 0x16e41e6812b0a11 0x137426f8457002e 0x16e45664b0995ca 0x2c663ce89ac962f) (w 0x142a58dc6910db5 0x27ea581c50d1606 0x1e1448d4b1d8c5a 0xc6c1878900963f))) (q (q (w 0x1b6c34e89109643 0xbbc15184a303fe 0x223c41083990bfa 0x235c3db87b91062) (w 0x1d6c07a845711a6 0x1704581857b0e76 0x29ec38481c90b36 0xd2418182fb11f2)) (q (w 0xc6c48a891915ca 0x2c8439a81ef09b6 0x2c9618d890a9647 0x234a593c22f11fd) (w 0x2ca61ca8a999532 0x20ca595c8d51001 0x18c2596c8031196 0x7fc4888b2f87a6)))) (q (q (q (w 0x1d3c3844b3183ea 0xbbc58889189667 0x141c07a85850b6e 0x12fc2204b358a1a) (w 0xb9a59cc3cd166f 0x2cee1a9859b1622 0x2cec59ec73d163d 0x1e3c48c870f1662)) (q (w 0x172c3bf891a967f 0x1f0c43985170b82 0x2cfc370875b11a2 0xd1c3c789190b36) (w 0xc6417f890311fe 0x2cd437f8901062a 0xf3459f86e10dce 0x2cc418a8903068e))) (q (q (w 0x24042a5831911fe 0xba247fc3e70e1e 0x208428b8b318dce 0x235c3e187b910e6) (w 0x3d42e5875b11a2 0x142c48d83530b36 0x1d1c2ba874b1232 0x1c2259ac4dd0e76)) (q (w 0x137459a8b3f85f6 0xc3c48088ff08ae 0x152c4868b0911f2 0xf9c1d6840107fa) (w 0x191c03381ef0e42 0x1c3c48a86490c96 0x2cd63878b3e91ff 0x246259ecb3d0eb5))))) (q (q (q (q (w 0x22342fd859b0f1e 0x172c28b88730f86 0x240c3bf81c91236 0x2cd4267831505fe) (w 0x1e4c48c4b3587ce 0x1e4e1a383531206 0x1b9c5a0c5cd0a2d 0x1ee4439882105d2)) (q (w 0x3d446888d70f86 0x16fc2cd850b0eb6 0x1bfc39d878f1232 0x103c2298495166a) (w 0x17cc1f383ad0a26 0x1c3c3c9818100ce 0xf407280168f27 0x15ec283850b0a52))) (q (q (w 0x2cfc59ac4db0aea 0x243420384db08ae 0x19c0f783ad0f26 0x23fc48a86490c96) (w 0x1e4e48087210e1e 0xc54481878f1645 0x112c2078b270896 0x192c03383ad0f26)) (q (w 0x191c39088ff0c92 0x2c8e0e085fa8f27 0x223c3c2891b0b96 0xd243ad88d30f6e) (w 0x243448c83151206 0x29dc20385850b76 0xeb437f873b15ca 0x1c3c48a806703de)))) (q (q (q (w 0x1e4e3c988f91202 0x1ad42248a9b1171 0x162454dc37911f3 0x1d6c526876d0b2e) (w 0x1f0c3dc88d111ca 0x1cf428b887310ee 0x12543bf891b0b96 0x136c486840f08fa)) (q (w 0xbfc17d8709099e 0x19c1f383ad0692 0x240448c89051226 0x103c26d8ae4964f) (w 0x2cfe03381ef075a 0xc54481878f164d 0x1c84324864b0c6e 0x1e4e38788ff0f26))) (q (q (w 0x239447fc8cb10ed 0x1e4e1878792964f 0x7045a1c37b072d 0x2d1e465884a968b) (w 0x2d2e2138b499122 0xc544814b4d8bfe 0x2d4646487aa969f 0x24425a9c003101e)) (q (w 0xd8c1314b558c56 0x2d66465880296af 0x215a1adc35b16ad 0x11240018b5196a2) (w 0x1db41bc86b496af 0x1d625adc73d149a 0x234c3ad4b5d8d22 0x29a43ad4b5f8f6e))))))) (q (q (q (q (q (q (w 0x215a5b1c60116c3 0x2d442244b659192 0x2d9e36e861896a3 0x145a3c9c7390f25) (w 0x1e2448d8b698b96 0x235c59e83491206 0x21ac3e187b910e6 0x164c1dd84ed10ce)) (q (w 0x1c3448c89011222 0x1e26268870b0e22 0xecc1dd869116a9 0x219c46884ed0eae) (w 0x1cf428b88730f86 0x2c7c2c984d10b96 0xf9c48587891232 0x1e4c32486470f1e))) (q (q (w 0x2c7e05680d28f13 0xd761ae836704c5 0x1dc25aac1ff0c35 0x174c2ff8b6b953e) (w 0x1ed43d94b6d86f6 0x1ed616b80f28f67 0x226c27686e30c2d 0x2d6a44dc7b710d2)) (q (w 0x21543d488b90ba6 0x18dc27684d30892 0x240c2c989051226 0x238c3c2891b0f3a) (w 0x21561a48b208f53 0x1d3c45cc2d90e11 0x1a7c22b826309c2 0xeec488862b0d3a)))) (q (q (q (w 0x1ea2488c9150766 0x234c3db84ab094a 0x1d6c46b87b910d6 0x1cf43ce890310aa) (w 0x1ea62c987851236 0x24443d481c10c01 0x1d6c46987b7111e 0x7bc39083ad10aa)) (q (w 0x243420386490c8e 0x1e243c9890b0b26 0x246c39e879d1206 0x8cc3c789190f0a) (w 0x1edc44785fa8f13 0x2cf446981c10ba6 0x1e14481891b0692 0x1e2438889010f3a))) (q (q (w 0x242c3c789190b26 0x225443d47898f26 0x21560ff82408f53 0x17ec3ad83911499) (w 0x1ee444688d111ca 0x145c43988770f86 0x24642e5873d0b26 0x1e143c789031236)) (q (w 0x100448684d10f3a 0x242c1f387891212 0x43c27743918f26 0x1cf43ad47898b2a) (w 0x21de53486008f27 0x21ee0ff865f0c35 0x24262fd8ab50729 0x18aa485cab10bf5))))) (q (q (q (q (w 0x2ca43ad49118d3a 0x245655c83949227 0x2d842fd4a6985d2 0x2ae654e85fa9563) (w 0x98a59ec1bd14ba 0x2a643ac474d8e9a 0x2d861a4839916b7 0x6f452dc13b14b5)) (q (w 0x296a5b8c08316df 0x2dce4bb8a5b8106 0x201c427c895109d 0x27d25bbc42716eb) (w 0x7fc58e4b7994b6 0x1edc40f82e703ea 0x2d841cc86911062 0x1efc3f14b1d8692))) (q (q (w 0x26aa5b0c1610fc7 0x8bc4be4b7b862a 0x2dfe099815e96fb 0x2dde32f8b770485) (w 0x235a5c0c3bb09d9 0x1d5c27a8b83957e 0x18b431886910766 0x1d6c36f84ee970b)) (q (w 0x1ee43de88d710de 0xa3dec821104a 0x2e12410c7ad0f56 0x21ac277486f8e1a) (w 0xba446b86e70f72 0x18aa5c2c7bd0eb6 0x1f6c0b04b878e1a 0x2e2e18a89bc9713)))) (q (q (q (w 0x13442778a9716d1 0x90c5958868971b 0x2cae1dd865f09ea 0x13ba5c7c3151351) (w 0x21a41758b918dce 0x292c0b04b93903e 0x20c0de85d31497 0x2e5e18a8978972b)) (q (w 0x268a5ccc65f0849 0x1f40af4b9b861e 0xfc23583e0973b 0x2cca5cfc62d0db6) (w 0x98c22b8ba189c2 0x2e8e344869f0d3a 0xbec5d18b9f0c55 0x2e9627481ef0466))) (q (q (w 0xc3c139803f0431 0x2e9436a862d0c56 0x2e9639a81ef0e42 0x265c5ccc0831731) (w 0x1d6c1a48977131e 0x1edc3dc884911ae 0x21ae276886910d6 0x2e9e4c783bb132d)) (q (w 0x2ea608583491709 0x1ee42e088910bf5 0x1094267884b14f6 0xc0c041865f10d6) (w 0x25dc4c78997174e 0x73c03383e7075a 0x2302425c5931752 0x128c58d486b902a)))))) (q (q (q (q (q (w 0x2e94187884a974f 0x19243258647075a 0xe4420384010e7a 0x1d5a425c22f0e72) (w 0x128c36d4ba588ca 0x248404189289757 0x1c345cf8b86975b 0x291e5238802973f)) (q (w 0x2622404c7bf1011 0x1e744d84baf8f3a 0x1efe3df88269763 0x2caa413cb5304b1) (w 0x25e44d4808303fe 0x2ebc085822f062a 0x2ec42c983910442 0x2e7a595c84b0802))) (q (q (w 0x20c5d1823f0546 0x26a44bc823305f6 0x2e4c3db88010f3a 0x42c43781f50492) (w 0x1cf411081ef0e42 0x2cac5d7873509d2 0x19243258647075a 0x164c20384010722)) (q (w 0x1802425c30f1096 0x1ef4174486f9692 0x42c595c6e10f7b 0x26f25a9cba90692) (w 0x164c5a98b938f0a 0x2ec63c289a29753 0x212c187879d1752 0x203c12c484b8722)))) (q (q (q (w 0x1d5c5c184ee9753 0x2ed636e86169767 0x11225dbc0830849 0xd64131485790ae) (w 0x1e1451c4bb986c2 0x2ef63c289389777 0x234c27686df0eb5 0x28fa5dfc7b710d2)) (q (w 0x5825e0c7850f1e 0x1a6c3164bc380d6 0x2f1e46a87da978b 0x2c041754bc9903e) (w 0x292434c81f10d2 0x23544344bcb8062 0x2f3e08582ea979b 0x1f7c5e8c8c31099))) (q (q (w 0x2f56055828297a7 0xe5a5ebc0a9033d 0x29243004bd99066 0x24925eec16117b7) (w 0x1dc25efc1cf038a 0x2aa43ed4be18dc2 0x2f962c884ec97c7 0x1e8e3d287a30005)) (q (w 0x7fc0b08bc710d1 0x2b3c511810b0776 0x18b23d2c0830e1a 0x21a451181f51746) (w 0x42c1f383ad1732 0x288c5d18b8690d3 0x213443483b30776 0x1f6c3ef87b70f76))))) (q (q (q (q (w 0xbec4d0810b02c2 0x20c0f783ad061e 0x8bc11989850f4a 0x19243238721039e) (w 0x1e9620089f3080e 0x1e94426c3151375 0x1e961c8884b0f1e 0x2012425c8310731)) (q (w 0x2b3e3ef88699186 0x2f1e1f38b691781 0x1f0c3ec813b02b5 0x26ec0e78bc710e6) (w 0x268408584d1062a 0xe443d28a0f061e 0x7fc3188a22978f 0x16542fd4be783ea))) (q (q (w 0x2fae099851c97d3 0x164c1f385cd1679 0x2fb63df8bce967b 0x1d325f7cb531631) (w 0x2f8c0ad474d8d1e 0x7a45e74bf189de 0x164c5f74bf383ca 0x2fbe1c887a5167a)) (q (w 0x2cf45f7830f1325 0x1e961c887a5178e 0x20cc59ec8cb0fb9 0x2fbe16c8336978f) (w 0x2fd62e58ab916d1 0x1e925fbc1f5047d 0x13445b447a58f1e 0x2fee52e8a1097f3)))) (q (q (q (w 0xa5435a837510d5 0xbaa435c76d0ee2 0x5825fec1611792 0x2b1c4394bff80f2) (w 0x2dde0ff8b76958f 0x300607a85850a15 0x57a601c3df0c61 0x30160418399178e)) (q (w 0x18b2603c08302bd 0x30260fa89fb0e1a 0x1f74605c10702c1 0x1eac3dc800314de) (w 0x203c2ff87ad1122 0xaac43582590906 0xdd41bc8735163a 0x254431b8a4d0eda))) (q (q (w 0x26ac0e789ff1386 0x1e14502873d0f3a 0x1d641518ba68f57 0x223446883990bfe) (w 0x4f43d547ad905e 0x145c28e86e709b2 0x1eb43e1887311be 0x73c1a4873d0b96)) (q (w 0x1e743c289ab140a 0x191c1f3822f12fa 0x26441c886490c96 0x1e3c3d28a03061e) (w 0x128c5bb89fa8f57 0xf9c1d686db173e 0x197c121480f93ca 0xbec5d1497d83fe)))))))) (q (q (q (q (q (q (q (w 0x200439a897d13f6 0x1a443ac88d30f6e 0x20c11081ef0e42 0x1cf43ce89ab0692) (w 0x2c761198785140a 0x200c4be8c09047d 0xa8c1cc88330f72 0x73c1a48b1d101e)) (q (w 0xeb4041879d1356 0x192432586470442 0x280c18789910722 0x10044f284070f1e) (w 0x2df43d287ab13ee 0x2b9449247ab8f4a 0x152c5844803936e 0x19c0f783ad081e))) (q (q (w 0x2ac06b480f8e1e 0x2c26370875a95cb 0x207c4698b1d85d2 0xdc45344b778f6e) (w 0x1d2c384877f0596 0x20c41ca4b7d89ba 0x100429a8b3e973f 0x17fa59fc70f101e)) (q (w 0x57a5d1c51d153a 0x1b9c5fa4ba797a6 0x2c3639e859b161a 0x2cfc1fe8a5b1351) (w 0xe441f38b0d124a 0x8bc4bc89b70f56 0x6f43ce89ad137a 0x2d7a5e9c7850722)))) (q (q (q (w 0x58438487db0e76 0xbec081859b06a6 0x2cfc401808317be 0x101c29a84db1352) (w 0x26dc4bc8bd30802 0x7bc39083ad0f3a 0x1c3c1c8864900ce 0x1e3c426822f0f56)) (q (w 0x21361ef85089007 0xf9c1fe8a5b13e5 0x26141c88803039e 0x2f4e3c78a0f045e) (w 0x21cc40f8a8716d1 0x1f643ed87c30f6e 0x1b8c11e861a9813 0x20c444f8b690732))) (q (q (w 0x1f0c3db87bb10e6 0xbbc40e881f1046 0xecc1e98a2303fe 0x1f447a84cb0882) (w 0x2f04604816100d6 0x40c1a3854b039e 0x2f4c59f840f126e 0x19c1f383ad141e)) (q (w 0xe4440187ab0c8e 0x1e3c1178985146a 0x2f9c1ec8a2297a7 0x207c40282ef12fa) (w 0x1f7c22b87b70f76 0x1c240b08b350fb6 0x24dc17d83470206 0x136c4f98b3f0106))))) (q (q (q (q (w 0x2f4c20084070a6a 0x1c841d68a35130a 0x191c033822103de 0x1eac387878f0c92) (w 0xe4440181cf045e 0x584567897c8f77 0x24841ec8083125e 0x2ac42c2859b0a0e)) (q (w 0x2cfc581845701ea 0x1704347873b166a 0xc0c17d85290e12 0x101c29a84db12f6) (w 0x7bc39083ad0802 0x1e9432480670442 0x73c11787ab0e1e 0x200c3dd83490722))) (q (q (w 0x1ac3db8b88900b 0x3d43ad844111a6 0x141c286858508da 0x2cd639d86ff079a) (w 0x120c3db888f0bfd 0xbbc435876d103e 0x24bc3e181ff11be 0x99407a83d30f5a)) (q (w 0x98c28585070b96 0x1d2c3a785751272 0x24842a58b3508ae 0x103c495891d1262) (w 0x19c0f783ad101e 0x1a3c1a481cf0e1e 0x24823d6c73b0dfe 0x29dc495892914b6)))) (q (q (q (w 0x19c0f783e7075a 0x207e0d38394901f 0x1edc3ed883102b6 0x16143ad8ab111a6) (w 0x1c3c4078349039e 0xa8c36d480f839e 0x1bfc39c880e9243 0x20143d683fd0e76)) (q (w 0x8bc11988030f76 0x191c32583910f56 0x24841cc480f8c6e 0x73c3ee87b91066) (w 0x674066819a8f73 0xcd419682c9175a 0x1e1436d875104ba 0x161434887b902be))) (q (q (w 0x73c1c6875b0eb2 0x336099873b0d1e 0x1ee61bd878517f5 0x1b6c3a8825d0d55) (w 0xe523eec68f0f0a 0x1edc43988310f72 0x33446888d30f86 0x3361a481cf07ce)) (q (w 0xf7c19a80f3002d 0x1a3c3c287dd0ea2 0xe6415187010dfe 0x1d6c46987b71062) (w 0x1ce4285850d0b0a 0xff440780f5019a 0x1eb422584530922 0x18dc1d686ff0e76)))))) (q (q (q (q (q (w 0x192c323806703de 0x8bc3d5870f0f1e 0xd241c881cf0466 0x33640288030f76) (w 0x2fec1bd85d31499 0x1eb61f3887311be 0x1cf44c38b791421 0xa8c36d86910eb2)) (q (w 0x1f0c41788d10732 0x192c32383e70f5a 0x12441a481cf045e 0x1eec1c8840707fa) (w 0x1ede041897c8f5b 0x261a3d6c7850f59 0x1c223dcc97f0b96 0x263a3e1c4df05b6))) (q (q (w 0x73c3d6899316e6 0x101c187839107ce 0x200c5d747ad87fa 0x1eb6117830f0f5a) (w 0x17ec07a8b61112d 0x20c2e08b030fbb 0xc64181897714f6 0x103c29a84db0e1e)) (q (w 0x166c4ce8067075a 0x267459f8923038a 0x14d44bd88051342 0x1e3c1c883ad081e) (w 0x1eac3d687a5061e 0x172c5d847a580ce 0x1a4439e875c900b 0x132c3c286db1346)))) (q (q (q (w 0xe6415182b111da 0x224c44a883711b6 0x166c1a788050bf6 0x262459f81cf1246) (w 0x192c4c9899d12ee 0x10043d6830f0722 0x191c3d283150632 0x209458e475d8f56)) (q (w 0x2d44537480f91b6 0x1ee451b897313c2 0x11041e6845716fa 0x118425185c10b92) (w 0x17ec03581370ada 0x56c0c5818f0c02 0x1f843f6889302c2 0x2824586880f112a))) (q (q (w 0xeb41f381030b36 0x1004187864b0c92 0xd241c881cf0632 0x1e942a587ad1006) (w 0x1eac38786470e42 0x2fd45de456d8eba 0x14240178b368f73 0xf5422b87b90b0a)) (q (w 0x1c2400b84cf09ba 0x15b4066892b0f86 0xeb41f381ef167e 0x73c17d84010c92) (w 0x19c3d688030722 0x191c39087a50a96 0x3363ae87ab0e1e 0x24ca2b6cbf51775))))) (q (q (q (q (w 0x16142cd85090256 0x5c26783d50ada 0x1a3c50587c30e12 0x1d7440181cf019a) (w 0x19241d683e703de 0xbec20080670722 0x1c3c39087a50a96 0x1eec4d040cd8f56)) (q (w 0x3363c7830f019a 0x280a1c8cab50c01 0xc6c066456d8f1e 0x191e47087fe819b) (w 0x1ef2324c5bb0a15 0xb9a3aec353021e 0x6dc55847a5922a 0x136c29447ab86a6))) (q (q (w 0xcd419987088f5b 0xcae19583688667 0x13b219ac2b10731 0x54459047b994a6) (w 0xdac12e836e8f77 0x18c4239862c86d7 0x1ef61d9850886df 0x3343f6c79b143d)) (q (w 0x21ce26d850c9007 0x224e1a781c30731 0x200a3aec59f0eb9 0xdec3b848038f0a) (w 0x2e1248ac5dd11a7 0x1862490c3530b3e 0x312494c2eb0dca 0x1b743bb492f8536)))) (q (q (q (w 0x177428e47778c76 0x167c277493187da 0x5c40b98ad49267 0x96c12e838a82e3) (w 0x1994307865082e7 0x2c3c44e497b8e42 0x1784292489d8eb2 0x138c2954a0989c2)) (q (w 0x276a505c731029a 0x2a5c2774a5b829a 0xd7c1314a6f949e 0x2b24452435f86ae) (w 0x1ac456a4a778c76 0x131c2204a7b8d5e 0x2b26307864e952f 0x29a581c8951141))) (q (q (w 0x2a5446f4025804a 0x22ae46188aa91bf 0x227a323c6471149 0x14c43d6489f9186) (w 0x2a561d9861a914b 0x1942586c6ad0c99 0x49c2864b0f80ba 0x1ece3d980029643)) (q (w 0x183c331872d0ca1 0x29fe1bd8a7e966b 0xdb21c3c389070d 0x183431e4b3f84be) (w 0xcb6196870896a3 0x18fa41cc83b1071 0x14625b9c3ed0c1a 0x1cf42ee8915164e))))))) (q (q (q (q (q (q (w 0x2df615888f296f3 0x2e26263866b087d 0x22a2581cb030fc1 0xf3c31548a99196) (w 0xf9c58648cb8d3a 0x2eb6307864c961b 0x1fd2537c4d114dd 0x1cf43b747f59076)) (q (w 0x2e262028b88975f 0x20fa5ddc73d1229 0x2d961e3844916ca 0x2ef65dd837b15f1) (w 0x8725e9c5dd1499 0x24ba01bc03704f2 0x7b401b405f80be 0x1a3e3478750806f))) (q (q (w 0x104a345c68b0d89 0xeb42084413875a 0x18461d886108823 0x139a207c3ad081d) (w 0xeac1f244e7875e 0xf861d583e087cb 0x14b21f1c3ab07c5 0x7bc11b452d8a72)) (q (w 0x1a2634486aa846f 0x86210ec1ed0439 0x7b410f421983da 0x86e0f6821a843f) (w 0x1a5a34cc6810d31 0x79c11346978d02 0xb460f482d0844f 0xf2a1e4c3a30791)))) (q (q (q (w 0xe8c1e343cb8746 0xfe61d283f8878f 0x81a1fbc3a507ed 0xe8c1e2420783ca) (w 0x1aae34186b4878b 0x2cba104c1e50411 0x1c6460146b58e32 0x1d4638e8b208d8b)) (q (w 0x24c2497c65916e5 0x43c49049318276 0x291638a8a449243 0x29ea3d5c59b0f55) (w 0x1ec40014a7b8d06 0x1e9e3d380028f63 0x152001c7af0005 0x202c12c40558f82))) (q (q (w 0x1f0640682588f5f 0xb4212cc81104b1 0x214c22442d19036 0x203642c84489017) (w 0x1122408c85b0891 0x21fc2b8444990ba 0x15c644085709037 0x1fc2374c8c70dd1)) (q (w 0x238402a47f191c2 0x206e470881a80ab 0x1ba22b8c8d50ae1 0x230c3e846e991aa) (w 0x1f8644a87e08fa3 0x1eba3f7c83b0fdd 0x233440547af919a 0x1e9e46787a69017))))) (q (q (q (q (w 0x1fda3e0c8cf0f81 0x23243fd47f79192 0x20ee464883e8ff7 0xa168c8c905a1) (w 0x22f412c4003917a 0x203645e880c84b3 0x1f5a3e4c88b0f91 0x222c42047d79116)) (q (w 0x21064458862907f 0x1ec2429c88b110d 0x222c40847b19116 0x1fa641687e89023) (w 0x1f2a3fec82d0ff9 0x114400b47cb905a 0xebe1d7801688a3 0x5a1d5c3ab002d))) (q (q (w 0x275c00b482d928e 0xe861d0801690b3 0x5a1d6c3ad002d 0x113400b43b18762) (w 0x115622a8016889b 0x5a42dc9d1002d 0x271400b485d9382 0x21fe4d3801690c7)) (q (w 0x5a440c9df002d 0x272400b488793c6 0x22564ea80169117 0x5a45ec907002d) (w 0x263400b48c3939a 0x5e4938016918f 0x115a00ac01508ad 0x2c22b48c99296)))) (q (q (q (w 0x4600884568017 0x184222bc9691191 0x78c416461183e6 0x20b64b3885883c7) (w 0xec21d0c9490741 0x257c42d43b183e6 0x216e4a7885c90b3 0x21fa42ec95310c5)) (q (w 0x25c444048639286 0x22064ba888690ff 0x2252443c9571115 0x23f445e488b92c6) (w 0x22f64ad88c2912b 0x5a461c93f118d 0x7045b64017923e 0x23260ff8928918f))) (q (q (w 0xb9a466c1ff0c3d 0x2e22467c1ff15c2 0xd2449b48d5811e 0xb3441348e1868e) (w 0xba40fe8907859e 0xf4c220491f85de 0x24a626389278cea 0x233e5748a55119d)) (q (w 0x2c008801513b5 0xf5c22049479462 0xeaa4a4c675098e 0x276a4a5c1470286) (w 0x19424a7c1470286 0x258e117895f8e5e 0x259e4c783ed1331 0x147426c83ef1041)))))) (q (q (q (q (q (w 0xd3c49149698a32 0xce41cc498d8692 0x20f641e83c4934f 0x299c30c86dd0ead) (w 0x134c5ab49c194aa 0x2f8c27a49c589aa 0x21bc21449c982c2 0xa3c1918ad490df)) (q (w 0xe641cb84d303f6 0x20cc2778247048a 0x1f7c59e8aa910d2 0x27124e6c1610fb6) (w 0x2c0417449d180de 0x2e124eacae91552 0x89441349d79656 0x171457f49df8446))) (q (q (w 0x2b86080816093c7 0x90257fc5c70bf5 0x2742590c1e703ca 0x17ea4e8c4ef00ee) (w 0x17144f18b2b953e 0x4e43d94b2f8b0e 0x5840af810901f6 0x161c2764b6d8fc6)) (q (w 0x2e162e285fa96e7 0x161c57f4b898b0e 0x3ec09a815a97c7 0x29f452984ee97cf) (w 0x17ec447888d1552 0x300e2f3894697f7 0x3d4604c1f505f1 0x2732607c2d3181b)))) (q (q (q (w 0x73c2ca810513a2 0xd5412c882a939b 0x584606824684b3 0x1f52415cb59167a) (w 0x162c5c247d58006 0x2e1601f83e293a3 0x142a608c471128d 0x1c5c2dd8c13825a)) (q (w 0x305e1fd8a60982b 0x1ec2562c5b71589 0x544314c1981ee 0x10a260dc00b0022) (w 0x220260ec0830776 0x307e51c800b0022 0x3086054809701b5 0x57a1bec37d0ee1))) (q (q (w 0x2202611c06f0272 0x29f43ec4c25829e 0x23a43fa81aa984f 0x30ae2c986009853) (w 0x1a0434387591465 0x30be3068226985b 0x143c23a803907c5 0x30c638e812d033e)) (q (w 0x142a619c6870ead 0x30de0968c358a66 0xd0c3a0c7410eb5 0x30e6394877e8687) (w 0x251a541c71d1505 0x142c60b85ad0b72 0x1c7409684db0a66 0x296e0a78a5a9877))))) (q (q (q (q (w 0x30f6144828d0edd 0x30fe1d383a309d9 0x582620c13916ad 0xb4c6044c4381ea) (w 0x311616982f89813 0x1bc0af804f0485 0x1a62623c8090fc6 0x2e02624c80b1162)) (q (w 0x1a046244c4b89a6 0x3136405885e9893 0x10042924c4f8962 0x9ac34c4c518e5a) (w 0xf143d9884298a7 0x14a262ac3a30052 0x58262bc4db0a66 0xe8c5cc4c598052))) (q (q (w 0x1a1430c4c5b874a 0xc9c1688ba88d0b 0x53c0a6887e85a3 0x30ce3408c32864f) (w 0x1d7a62ec60d0dd1 0xf0444d4c5f84d2 0xcfc3a0489b8d26 0x116c5da87568e83)) (q (w 0x1f5408a4bb58d26 0x90c617861a8fab 0x31860de85fa985f 0x2d4231fc0510c7d) (w 0x582631c28d050e 0x2712632c0770212 0x30fc27784f50782 0x15602a87d898cf)))) (q (q (q (w 0x1236243848d0c75 0x1eca62cc07718b1 0x8040b0815f01ba 0x13c31f423b8476) (w 0x31a630686168c7f 0x90a635c1750359 0x129442b4c6d8106 0x57c09a87a698df)) (q (w 0x308c11d4c719846 0x111c22284b08477 0x3ec07b85a4888b 0x215c4068821110a) (w 0x30d626d8c3498e7 0x1a046298815116d 0x1a1c341876c98a7 0xdd43a2877098eb))) (q (q (w 0x185e233861698ef 0x1b6a63cc71d1405 0x10043264c7b8996 0x31fe26d850e98fb) (w 0xdcc1ca83250359 0x320661188211752 0x17fc641c4830ed9 0x1a043424c858b9e)) (q (w 0x1a5413487588d0b 0x32261ba8394990f 0x30de38e84db186d 0x1f52645c4a5084d) (w 0xfc1d54c8d81ba 0x1fe41b987c0991f 0x18343aa8227072a 0x3164121861b0c3e))))))))) (q (q (q (q (q (q (q (q (w 0x582342c68500ee 0xdcc1ca4c918106 0xa2c6354c93867e 0x1a545b38c8698d7) (w 0x311c6068160992b 0x13ba606c7e300de 0x632071c0fb01c6 0x9ac62f41a38346)) (q (w 0x80403b8246988f 0x136c2998abc98bf 0x32661bb8396992f 0x57c0b0804f1919) (w 0x31e264dcb21048a 0x1f840ad47178e2e 0x584567824698f3 0x1ca435b8652993b))) (q (q (w 0x328636e8c84993f 0x303e0b08c0f048d 0x328e26d812d0a1d 0x326a647c1ed191d) (w 0x69c2fd4ca598be 0x1f8c4048c0e994f 0x306e4db8c1a981f 0x12c407d882110c1)) (q (w 0x30fc037807d18ce 0x15ac30a875690c3 0x20844e2885709da 0x91c12280e3009e) (w 0x3194619886102be 0x1aaa2b5c481187e 0x1fec11348619176 0x12c43e58864987f)))) (q (q (q (w 0x1dba3e5c461014e 0x8841834c678e8a 0x541d64ca98266 0x116c22f8a509957) (w 0x308c5f38b56995b 0x1a5a5abcc6517c6 0x1aaa657c811116a 0x2f9c4134cb19182)) (q (w 0x1f8c6498c651846 0x32ce15582a51072 0x1d04656848115a9 0x237430085fb17c6) (w 0xa946598871112e 0x209a659c5930556 0x308c5f38377069a 0xe5c1cc8c9318ca))) (q (q (w 0x225c41c87e3104f 0x57a65ac5930bf6 0x1adc3274cb79492 0xcfc6444cb98cd6) (w 0xa9415588129913 0x1aec119864e9977 0x1f540fa8684997b 0x303462282a50556)) (q (w 0x202441c82df181e 0x58406e884914aa 0x1a1642887e302be 0x57c3428339103d) (w 0x10a442888390fc6 0x166c2c982d30bea 0x31406a481f8106 0x23cc0bf800d014a))))) (q (q (q (q (w 0x974139844b089e 0xf8c25184af04b6 0xfc214819d043a 0x5446228685006e) (w 0x28844ec896b0472 0x328c1d982d31372 0x142c29989f10106 0x24d4096871d09b6)) (q (w 0x280450685850b36 0x2d2421446858b26 0x32a41214b498bfe 0x2cf45ac815f0476) (w 0xaac56a8c931066 0xe24142873112d6 0x8ee4ec8a2f0892 0x20cc59e8b591949))) (q (q (w 0x12945a443898732 0x25ac51e881f0476 0x165c16989b913b2 0x20c65183b30b12) (w 0x136c285853313e2 0x166c49a812d0e3a 0x164c5008a0d0b0a 0x207e41c8c888477)) (q (w 0x173c2148ad510a2 0x31162c485970bea 0x32964178a7d0ee1 0x129456a83751912) (w 0x8ec39e8c451692 0x2ee414283890556 0x27c404186850672 0x328c28583b30a66)))) (q (q (q (w 0x24d438e84db025a 0x166c2cb85891402 0x25b416f85850b26 0x27645188a2f12d6) (w 0x8ee4dc8a0d1442 0x25ac61d8cb31401 0x452342c9d9145e 0x57c0b08c5901ba)) (q (w 0x27c40418c1d10de 0x1f8c16f81810d0a 0x1f5c4488b47112e 0x223c53387411976) (w 0x2ee64b58a2f0c02 0x1a4c39f85d115a9 0x24d41a7875f0eb6 0x223c53387411772))) (q (q (w 0x2764517896b0c02 0x2ee615582a5147a 0x31163a08a991925 0x32fe2e38ca995aa) (w 0x25ac34289f10956 0x28f450689d9145e 0x330624082ab054a 0x20e43f781a30729)) (q (w 0x1a4c230875f11ba 0x330449a8cbf069e 0xa941558bb90902 0x28344ec8a2f12d6) (w 0x2b52230ca210347 0x226c2e385d106ee 0x28bc4b58c3b1402 0x1d041cb8a0d13b2)))))) (q (q (q (q (q (w 0x24d41a6888f14ce 0x225c41c8399069e 0x20c60e8c9a997f 0x317c1a78cbf13e2) (w 0x1f8c4048b470732 0x180444b88911072 0x32a2660c9d905be 0xe641cb834d06ee)) (q (w 0x2d5e5ab8b3d1066 0x1adc29787030c99 0x2d5a654c66b0802 0x2764517896b0b8e) (w 0x280465f8cc10902 0x28344f88a3d1876 0x20c43ed8826997f 0x30ec5008cbf1136))) (q (q (w 0x28344ec8a2f12d6 0x296a413c9f1147a 0x136c2998c571506 0x2d645da856b1402) (w 0x2aa452a8a67167a 0xd3c1cc88311066 0x25ac4f88827126a 0x33042e08a0d0e62)) (q (w 0x20cc64c456b947a 0xcfc1a6882b15aa 0xb7c50083890e3a 0xe264ec8a2f12d6) (w 0xe245ab8b6d112d 0x25ac0c085c70892 0x120416989d9145e 0x28021c4ca3d1982)))) (q (q (q (w 0x2aa441589cd0e3a 0xd3c1cc88311066 0x20c2558389126a 0x118466084810ad6) (w 0x28844ec8a2f12d6 0x33021c4ca3d05a6 0x118651e8a0d1772 0x317c39f80dd1881)) (q (w 0x2d643ad815f02c2 0x20c44198a67167a 0x15ac1cc80830956 0xce423084810346) (w 0x2764517896b0712 0x20c5bf41a39442 0x19ac32289f1060e 0x179c4a384c50db6))) (q (q (w 0x1c2430886b70efe 0x280423e871d09b6 0x1a443498cb315aa 0x1d7c39d873f06e2) (w 0x27645188ab1072a 0x20e451e82d30e62 0x23cc15188970fc6 0x299c3a082a50562)) (q (w 0x28bc51085fb111e 0x30ba1c4c2ab12d6 0x308c08a820118b2 0x57c0b080dd1966) (w 0x24d434289f10106 0x1f5c3fc8389069e 0xa941558cbb0f82 0x2764517896b05be))))) (q (q (q (q (w 0x20243f18a3d141a 0x299c3a08a55112e 0x28840d185fb111e 0x30ec65a8a00822b) (w 0x28344ec8a2f12d6 0x20e41cc834f126a 0x326a230c5fb112e 0x11844f88083196a)) (q (w 0x4541cc8c5f069e 0x225c41c87e31012 0xb7c51e81a30bf6 0x28844ec8a2f12d6) (w 0xe5c5968244822b 0x2d0c1c78a4c8347 0x225c446883914fa 0x1cf42e985fb1562))) (q (q (w 0x4564dc823b022a 0x166c5008c371269 0x1dfa11dc5850b26 0x1934182838f8dfa) (w 0x1cb435b8c9f1952 0x174c51e43058802 0xc162e0830508c3 0xe24342834f1269)) (q (w 0x24d21c4ca3d0476 0x32d41a78a011876 0x25ac51e83890732 0x225c41c89d9145e) (w 0x1e8211dc23b0bf6 0x17cc182823b0ed2 0x28a432b89b90ea6 0x288432f89f10cb6)))) (q (q (q (w 0x14a208aca0d022a 0x14aa11dc73114b6 0xc163988403029e 0x14342be83fb1821) (w 0x47c0798a0b0a16 0x8ec18289db029a 0x136c541871d05a6 0x12fc1e684388713)) (q (w 0x14ac2f38059128e 0x136c3948c170a4a 0x20e41ca456b8806 0x20e44d38c0e8c8b) (w 0x1f5e26d852e8d0b 0x204a413cb4b0c01 0xe641ba83790696 0x1e0423049a7872e))) (q (q (w 0x28ea230c1151476 0x32941ca49cd8f02 0x16945abc33d1697 0x2b5444183750e8a) (w 0x8841214b6d9016 0x21440b98809060e 0x7d401f8425043a 0x4b465182f90766)) (q (w 0x2db42c5893506ca 0xf9c5a6845d094a 0x28bc4b582390a5e 0x197c5448a3b13b2) (w 0x28f416987311442 0xaac1528585139a 0x2dfe26d84e91372 0xe540c3832504b1))))))) (q (q (q (q (q (q (w 0xdec3f888330356 0x4cc0af87d9167a 0x31fa0c3ca2f12d6 0x225c1d987e31886) (w 0x2e125dac5ff1692 0x328c2f682f90896 0x162c49a8365025a 0x11742528b6d0ac2)) (q (w 0x17cc2748b7f176a 0x28ec4ec8a2f12d6 0xb4c510865f1512 0xa9415581870b0a) (w 0x27c404189cd147a 0x31ca0c3c2df1372 0x1f8c606816118ca 0x2db4474877096db))) (q (q (w 0x129456a83750e8a 0xeec49a8b4906ca 0x28042c885950b0e 0x25ac15282ab030e) (w 0x2a2451d89d9145e 0x27c40418a210cbe 0x26e44e68a3d05a6 0x9140278c72830f)) (q (w 0x2d640af816118be 0x16944d38833167a 0x197c40588111106 0xdec5ec49a78106) (w 0x24d41b2882b16db 0x25ac27489a70b16 0x2a2451d89d9145e 0x269e0418a210cbe)))) (q (q (q (w 0xd540fd826f0c3d 0x20cc1cb839906ea 0x202c1b288291056 0x16542c383bb126a) (w 0x117425289a71402 0x1a1444b88a30bfe 0x276451782df030e 0x288432f8a891476)) (q (w 0x28f416989f10106 0x2f20c3c9b9139a 0x1e9c64087cd0916 0x21bc41383bf00a2) (w 0x3743fa88390cbe 0x225c3f1815f02c2 0x2b521aac0830bf6 0x5b440d448b98ee))) (q (q (w 0xdec01b8a53033a 0x29f41b285bb05f2 0x60c40d461f8e86 0x20e41bd8a53072a) (w 0x20c3f1816114fa 0x134c27641838e86 0x187c6258a009037 0x12ac2458183126a)) (q (w 0xaac07a8355094a 0x29f40b082b1054a 0x22343f186851552 0x61c2fd8897111e) (w 0xb4c23089cd147a 0x2764517896b0472 0x2a2451d89b9141a 0x20c510865f022a))))) (q (q (q (q (w 0x20cc1ca418393e2 0x13c5fb4187967a 0x319407a8c7305f2 0x2cf45ac815f02c2) (w 0x11865e3816086ab 0x1dca1c4c5330711 0xe5424782590e8a 0x20e41bd8be71902)) (q (w 0x29f444b87f50fc6 0xb7c15582a5111a 0x187e4ec8a2f12d6 0x280444b88391686) (w 0x3202342c0770712 0x1dcc47488390fea 0x2f9c4108ba90e8a 0xaac152806f00ee))) (q (q (w 0x29f43ba477386f6 0xdec3b987d91053 0x1dce4ec8a2f12d6 0x20ae1cb8af70ee9) (w 0x17fc24184850ee6 0x28042ca837b0d0a 0xaac24547738712 0x20e453e8397054a)) (q (w 0x313c2ff8897111a 0x161c2c8837b0ee6 0x10544ec8a2f12d6 0x1dce03e83891402) (w 0x251a437c37b17f5 0x32024d3c5bd0b5e 0x28bc15282ab017a 0x25ac4ec88210f9e)))) (q (q (q (w 0x3ec08286851686 0x20e43f187f510de 0x1f43b985fb112e 0x28f42e9807700de) (w 0x28044dc8115139a 0x1a1650681830712 0x187c3b9c7e318c9 0x2f9c640461f912e)) (q (w 0x20e43f187f518ca 0x12141bd877511d2 0xaac30f85ff0906 0x2764517896b054a) (w 0x8840fd823e8c3f 0xde4099830704b2 0xe640af837106ea 0x20e43f18809072e))) (q (q (w 0x2dfe3a487668f9f 0x120c5c2c37b1055 0x187c3e788970bfe 0x28bc4b582df0b2a) (w 0xe2450082d30e62 0x41430f87ce9773 0x17ec44b87e302c2 0x28bc4b582df1772)) (q (w 0xe2450082d30e62 0x313c550848a8c3f 0x2ee615882a50556 0xd945dc835516d9) (w 0x161c2c88595126a 0x28ec4ec8a2f12d6 0x2f21aac2d31512 0x308c6388c810f9a)))))) (q (q (q (q (q (w 0x1f3c15882a50556 0x58463280e3020a 0x1f8c3fa8aa902be 0x17ec44b888f1072) (w 0x2804342861f06aa 0x1cc416985d30712 0x2764517896b05be 0x4544e68a3d1442)) (q (w 0x60c20a89b9141a 0x2f4421440e38612 0xefc21241158fbe 0x14cc26d8c508307) (w 0xe26356876c86ab 0x187e3358401087d 0x1a1625b84bf128d 0xf8a071c1bd01c5))) (q (q (w 0x1f3e285850d08e2 0x2932544cb290f25 0xc3c0714b299656 0x2cae2e98a3e81c7) (w 0x194a581cb0302c1 0x11841cb4b6d8d76 0x2f9c63288209773 0x1cf45584bf79846)) (q (w 0x1f72607c5d3181b 0xd3c48947dd8b0a 0x2d6c1ca49138b36 0x173c2e2881096b7) (w 0x16540828bfa9823 0x2dce2698b729847 0x307e51c8015183d 0x142a617c8291119)))) (q (q (q (w 0x17ea61bc4db0a6a 0x2b3c0af4c3b956a 0x310659e8156959f 0x1802621c5930bf5) (w 0x166c2fd4c4b895a 0xafc15b826298a3 0x58452485fe856f 0x4b40978016857f)) (q (w 0xfec2018caa98b3 0x31c639d875698bf 0x10fa54cca990731 0xf9421e4c77811a) (w 0x47c62c4ae795ce 0x2f6659e8bd898b3 0x23604684cb087d 0x10da308c68d0c21))) (q (q (w 0x1432346c43f0066 0x2aac2774c81823e 0x149a64fc5fb1937 0xeba652c403029e) (w 0x2a7c3b64ca989c6 0x1cf43b64cab8bf6 0x32d6056819e9967 0xbe25c2c5d31709)) (q (w 0x293265fc0370e0e 0x121c2ff4a9f953e 0x3262243c4a50842 0x318c1cb4cc18552) (w 0x330e1f3852498c7 0x331625285d10bfd 0x22d2246c48d0bfd 0xf1e34b83c7107e))))) (q (q (q (q (w 0x1234241847f0c75 0x36401680d6891b 0x33261578398998f 0x56a665c5e70a49) (w 0x33364478395194e 0x333e35b866b0c99 0x1da432688030c9d 0xd243ac471f8e3e)) (q (w 0x1254291840e9007 0x12bc2ff452380ca 0xb405b4cd1839a 0x2fa2016c0d701b2) (w 0x12b42fe40b78392 0x334e24a841297d3 0x282a66ac70f0a19 0x1742084cd78802))) (q (q (w 0x2c3e02d8b0e99b3 0x146266dc6df0a31 0x14a266ec5fb153a 0x1cf43d54cdf8296) (w 0x2d7c47147ab8ba6 0x23c1d74b5f8e7a 0x338e24a841099c3 0x1b7c66e4ce58a52)) (q (w 0x1d7a674cab119cf 0x1374287487790ee 0x1a7c109862c99d7 0x33be25180d899db) (w 0x33c632680cd0c9d 0x33ce0e085cd0bfd 0x146267ac60f0c59 0x183c5c34cf794c6)))) (q (q (q (w 0x136c2954cf98cca 0x33f611a897a99f7 0x231c44686df19ed 0x2dac2fd4cf78bfe) (w 0x19943078cf096d7 0x4f43d94cff8e42 0x215c2248969026e 0x1474552863a9a03)) (q (w 0x81c3fb8856954b 0x14fc20084369a07 0x341e1d985069a0b 0x2b7a684c4db0a0d) (w 0xa6411b4adf8a62 0x342e0a78cfa8533 0x16242e184d719b9 0x311e62383989a1b))) (q (q (w 0x15a42774d0f869a 0x183c38445698ac6 0x2092689c70d1a23 0x34561748c7998f2) (w 0x345e283803d0a15 0x2aa42764d198e1e 0x3476081815a9a37 0x142205bc5cb016d)) (q (w 0x252268fc12b07aa 0xff432649498132 0x31f63968c7c9a43 0x14aa691c10f05d1) (w 0x9ec10c4d258e5a 0x2af63968abc9a4f 0x1a32694c3d30a19 0x1d9a695c401098e)))))))) (q (q (q (q (q (q (q (w 0x2d52696c7150b76 0x228a697c3a90746 0x12542954d318f7e 0x14d42944d338a52) (w 0x11c42864d358e46 0x101c5304d378a16 0x34e6158839694c3 0x14a269dc1bb02bd)) (q (w 0x149a69ec52500ca 0x14d469e44098812 0x18c269fc72309b6 0x18c2954d4187c2) (w 0xe9c08584f09a87 0x1adc38f4d458746 0x34a638c8d288e3f 0x136c29987151589))) (q (q (w 0x1c540918648958b 0x351e26d85370c93 0x142a6a4c4b70881 0xe522bbc57f0aee) (w 0xf4c2844d4b8376 0x137c2854127824e 0x10260a484089a9b 0x66a6a7c4df1a51)) (q (w 0x10043294d518672 0x138469e4d538e5a 0x248639e89209a7b 0x2af26aac34905cd) (w 0x2a843ba4d5789c6 0x1c3c0918c369ab3 0x357605680da9ab7 0xf4c21b4d5f898a)))) (q (q (q (w 0xfec25b86751ac3 0x35960fa862e9ac7 0x17ea6b3c1c90729 0x10442924d698b9a) (w 0x49e2a681269ad7 0xc1a684c3d31a11 0x13842944d6d86e2 0x35c6381862a9adf)) (q (w 0x1c0c3188d270c55 0x11dc2df4d738de2 0x4646a74d758c56 0x35de18d89d89a9f) (w 0x2d026bcc731060d 0x17b25a0c3a7074a 0x1cc43d64d7b889e 0x13940bc80f28f5b))) (q (q (w 0x35fe34f862c9afb 0x10e26c0c3490729 0x10346544097812e 0x32a639685270a52) (w 0x22e264bc72d192d 0x1c9c32948b98e5e 0xfc10c46538d6e 0x164c39e8caa9b07)) (q (w 0x98c1ae8b7e9b0b 0x3fc08887b296ff 0x2efe2c98bbe9b0f 0xba268ec1b31a39) (w 0x1c646844907920e 0x1ca42708cca9a13 0x1cf41a989ee9997 0x36261a8875a93df))))) (q (q (q (q (w 0x362e0a5853d0a4d 0xda612d825f06d1 0x35560f281e91aa9 0x36362cd834f1561) (w 0x2dba0c3c18702b5 0x36460418d8f87da 0x2ee603e82b11771 0x31b60f281e718d9)) (q (w 0xe526c9c30f12d5 0x8cc5644d95836a 0x365e2008b349593 0x2572561cac30a31) (w 0x11041d983d30c36 0x79426889510a8a 0x1ab463d4d9983d6 0x1f40b04c7b8546))) (q (q (w 0x136c2998d289b37 0x367e38186b49b3b 0x1db26d0c47307c1 0x29e26d1c73d0b96) (w 0x12bc3004a798b26 0x8ae1158b6c9b4b 0x2db63278497081d 0x369e6c98d551279)) (q (w 0x36a638c83d30a1d 0x25046d5c31512d5 0x35a26d6cae91b4e 0x36be5598d69837a) (w 0x25026d8cae91b4d 0x368c4ac4db3862a 0x132c33e8d9918f6 0xac44a6806b11d6)))) (q (q (q (w 0x79c5908c6d0486 0x227c471880103ca 0x7a4462896b1046 0x1d64348881d03d6) (w 0x35543df88dd0e7a 0x79e6c9893d0692 0x73c1cc823d02c1 0x142c07a879b12b2)) (q (w 0x108a475c70f0a96 0xecc1f485db1906 0x25844588cf91016 0x197c32e895d0d2e) (w 0x94c475894d0106 0x79c3488965128a 0x16142b28467099e 0x1cf43c988c50eb2))) (q (q (w 0x7ac0f4878512e6 0x238c42487db1062 0x1efc46e881d0692 0x24f46d6896b1aaa) (w 0xc6449d89511b26 0x79e6d5894112d6 0x23ec129c31b12d5 0x20745f941e783ce)) (q (w 0x2562211cd93127a 0x2bec27785930f0e 0x1cf44b98bf3104a 0x7ac0f48423118a) (w 0x364c49e810b09a2 0x79e0f3825311f6 0x25aa0f5c3191275 0x1efc17341e783ce)))))) (q (q (q (q (q (w 0x25bc3c7896a84a7 0x4ec0af41e783ce 0x1e1e37f850e8847 0x16923dec0f50f79) (w 0x1b7c5b448c588ba 0x2b22475cc8508fe 0x128c2ff493b8e5e 0x1c7e334871e9283)) (q (w 0x1d6c46e87bf1b4d 0x1cf43cd89590b26 0x25bc1a4878512e6 0x1c3c3858951128b) (w 0x25124aecd93127a 0x25166c9893d0f1e 0x25344b0865d18d9 0x78c6858305081a))) (q (q (w 0x345c091811d11f6 0x24743c98585186e 0x1efc4008b3b11ba 0xd246aa8db10e7a) (w 0x1e144b7895912e6 0x7940f4878f0f36 0x14d426d895d0e46 0x79c4aa894512a2)) (q (w 0x36cc0f58d93127a 0x7962c989d683c7 0xf820f3c1451aad 0x150455e41e9807e) (w 0x23ee0358b4c83d7 0x25aa48ec6ad1755 0x35dc48241e383c6 0x24f63878c36920b)))) (q (q (q (w 0x24124a2c4db1a69 0x14cc684494d9a8a 0x25562a68d4e92a3 0x24a20f3c54103cd) (w 0x154c46a49298a8a 0x256638e8ca291ab 0x33c24aecc5b1209 0x1c8468949618e42)) (q (w 0x25ae3988d0a92cb 0x358a4a4c5531291 0x19b4115496f8a66 0x25ce0df8cc08457) (w 0x244a564c65f1839 0x14cc2b549138392 0x2c860e08b848ad7 0x325259dc1cb1771))) (q (q (w 0x7146114b8584ce 0x2ee62e58cf69757 0x17ae2f584530bdd 0x32b22f7c59d1135) (w 0xf4573489b8b3a 0x16442244bf3887a 0x18345aa4c1d8b0e 0x78c0808c1896ab)) (q (w 0x306610282ea8203 0x308e112806f0485 0x240a575caeb05dd 0x11c40f44c378636) (w 0x13c46c38c1c83d3 0x186a238c1e31702 0x293a62dc2eb1a62 0x24ca538c15b14e2))))) (q (q (q (q (w 0x1b84373875b1706 0x18ee1f6863a9267 0x31525c1c72b0e11 0x78c0b0815f01ba) (w 0x31ee09b851898db 0x142a641c3ed0a35 0x13842974c95885a 0x2e942764ca38e52)) (q (w 0x2e965338aa90b3a 0x32b62e985cd1421 0x232254eca9d0a39 0xd343ad4cc194aa) (w 0x33260e58cc899e3 0x282639684011411 0x1db204bc3d5012d 0x146267bc7430baa))) (q (q (w 0xfda2ebc13b0bae 0xb3452f43f7908a 0x1bbc381850e94bf 0x342e09d8d3a9a13) (w 0x344e2ff845d0bf5 0x5c2435c1e310d5 0x78c53d417183c6 0x247e0f1891e94f7)) (q (w 0x1e8a4efc1e313bd 0x78c00147a383c6 0x1e9e0f187a68007 0x1eca4e2c1e31389) (w 0x78c41047b383c6 0x1ec60f187b09043 0x2052409c1e31025 0x78c5d4481583c6)))) (q (q (q (w 0x1ebe0f187ae9753 0x25a23e0c1e30f81 0x78c245496983c6 0x2b560f18ad48917) (w 0x32ea168c1e305a1 0x78c12c4cbb83c6 0x2fde0f18bf684b3 0x1f52639c1e318e5)) (q (w 0x78c64647d583c6 0x31560f18c54991b 0x3402629c1e318a5 0x78c4834d0183c6) (w 0x78e0f18d86920f 0x352a69ac4a515a9 0x14dc5064d3b86f6 0x153c4864d45922e))) (q (q (w 0x276a6a2cd450a6a 0x29a26a5c1170242 0xdec2e98be10382 0x355668984489a9f) (w 0x2314406c80d1109 0x6b402687b2910b 0x4340c280fd0356 0x6ac02681ac9aaf)) (q (w 0x3fc0f18175009b 0x1fa44418d57118a 0x344c24184491016 0x1fc434185fb0bfe) (w 0x231641b8ab3105e 0x1ad26abc5730bd9 0x27644624d638cea 0x29343ba81c1072a))))))) (q (q (q (q (q (q (w 0x174c3b8874513c6 0x204a6bbcd4f06f6 0x208445d4d878f62 0x2da424483ef0d56) (w 0xabc56a48bb9482 0x161449e42af989e 0x25342fd89c71386 0x298c5548ab31682)) (q (w 0x20bc4188837118a 0x353c07a8d77072a 0x29344f187710e8a 0x174c1bd87750382) (w 0x271e1818af4918b 0x2d063378c970802 0x9e436d849f01a9 0x19144744d4f8d46))) (q (q (w 0x7041bd88c50c8b 0x35de0bf819c918b 0x364e13d82730db5 0x21c3e2c7a30f89) (w 0x204c3f28c6a810f 0x2fea3f2c7b11042 0x161c64f4c6b8b96 0x4445e4d998b86)) (q (w 0x369e50c80150016 0x10826d5c7b30891 0x31426d6c4a507d2 0x5342944c518392) (w 0xbaa6d8c4e30e62 0x1a4c56a4db383fe 0x1eb60a587ac9b6b 0x168e40588830b45)))) (q (q (q (w 0x29c2441c2150c5d 0x36e60dd8db78276 0x215a6ddc1391041 0x1aaa6dec5c90b86) (w 0x43c58e4dbf851a 0x2c765338ae90b3e 0x348a3bfc3870efd 0xed46d54d23868e)) (q (w 0x4942a685089b83 0x4bc2874dc387aa 0x1c1419b4dc58e3a 0x4ec28c4dc78dfa) (w 0x1b9443d4dc98bba 0x37366568a4c9b97 0x29ea6e7c1ff048d 0x37463b78a4d0bb2))) (q (q (w 0x5720dcc1b902bd 0x136c6b54dd38fc6 0xfda6b5c7231a7e 0x205465843f78f66) (w 0xc1c1f38bea9963 0x18b46c1862a97d7 0x48408b83ac9bab 0x342a6ebc1d302d6)) (q (w 0x2a542874dd98106 0xe401e86fa952b 0xcec1a288149bb7 0x28663cd8a189bbb) (w 0x377e16682cf13bd 0x68a6f0c59316a5 0xb9a6f1c1cf0106 0xd3456a4de583fa))))) (q (q (q (q (w 0x37a63588ba89bcf 0x2126f5c3bb16a9 0x73c1cb40858f8a 0x6ec09d8a588f8b) (w 0x37be04182469bdb 0x33662958cd902d5 0x10426a1c0671a85 0x7d41734df180ce)) (q (w 0xb8e17183989be7 0x2d4642a864716a1 0x29ea6fac3491189 0x37d44ce4df78b12) (w 0x28e44db8a35061e 0x28643ce87850f1e 0x2904371863a933b 0x368c47288ff1152))) (q (q (w 0x30ec1cc463b8b96 0x28660ff82e6936f 0x28d61cc8b2d048d 0x13c251cc0610821) (w 0x29ec3b64c3b8776 0x37ee16682e69bf3 0x37f62e786af0ed9 0x27526ffc0291919)) (q (w 0x361a700c10b0776 0x1a546814b85970a 0xeec2c6881a9a07 0x135c2ea85169c07) (w 0x1ebc4584e0587da 0x38263d88cba9c0f 0x91a705ccbb0731 0x12ca0fdc1fb0556)))) (q (q (q (w 0xf0c30d44b3989a 0x118c3004c4d8402 0x30d2706c4ab0852 0x185c3004c358e2a) (w 0x206230bc4ab076e 0xacc03c80710f4e 0x26764ce8a309c1f 0x10a2518c37518cd)) (q (w 0x13243044c678106 0x384e26c88209c23 0x385609b813d0f65 0x20826c0c1cf1b01) (w 0x16443004e1787de 0x386e3e087f89c33 0x38761bc83751025 0x21325d2c4d11749))) (q (q (w 0x1b7431e484d8256 0x312e2cb8c4a9c3f 0x18f614782950c79 0x38864b984a915a9) (w 0x2e04553c3bb154d 0x38960e88d389c47 0x572713c1111041 0x32ca714c06f027a)) (q (w 0x38ae2ed85170912 0x1db2716c6950eb1 0xa1c1134e2f94fa 0x3072718c243048e) (w 0x14c1214e339c2a 0x1d9c39d876c9c6b 0x38e61558ba89c6f 0x1a0434388031369)))))) (q (q (q (q (q (w 0x38f61a382ee9c77 0x9bc34c4e3f83fe 0x33c434b4e4185de 0xd1410182ee9c87) (w 0x38b61a68e2c9c8b 0x36aa723c66b086d 0x2ea2724c3bd07d2 0x1ecc60e4c3f987e)) (q (w 0x393611a86509c97 0x38c2727c66b0ca5 0xa9c5d44e518ff2 0x7dc1a282ee854f) (w 0xdf63a2837c9ca7 0x232272ac7430891 0x1dc2720c1ff1c82 0x17fa191c7450646))) (q (q (w 0x1cac1834e5788fe 0x16742c688569cb3 0xa9e15682a69cb7 0xab634d86750c5d) (w 0xa9c14380850485 0x21648288211752 0x2ea2153c3411bf5 0x89a6fdc37306ee)) (q (w 0x90272ec39306ee 0x21648289df010a 0xfb422487fd044d 0xfbc724424187d2) (w 0x12c71a4e49876a 0x1eca71ac1410a36 0x119434b4e5f859e 0x1cc2124e618ebe)))) (q (q (q (w 0x198c3154e6387de 0x26741314e658c1e 0xd764ce835c84c7 0xe1a1afc99d06bd) (w 0x26741ad4387933a 0x2e4ce800a86b7 0x52008c99d0021 0x267415b4015933a)) (q (w 0x317e4ce8c5e856f 0x1dfa5bfc99d16fd 0x9b4104477f933a 0x267600588c28413) (w 0x2a5a733c01510fd 0x2672734c0a10cfe 0x18624cec0150022 0xd243af4e6b8c1a))) (q (q (w 0x39be37082e69cdb 0x399e00580111ccd 0x39c619d83451025 0x39ce487810b1329) (w 0x18ba737ce6f0eb5 0x154c7344e758d36 0x39de036815e9cd3 0x2b5268ec13b1a39)) (q (w 0x1cfc2b84e7986ee 0xd1410182e68ae3 0x39f61c082629cf7 0x344c70a847f0891) (w 0x54c08485ff1712 0x39f20a9c3a50b96 0xef46e043838706 0x3ec08487b2877b))))) (q (q (q (q (w 0x1aae14a86aa9b83 0x3fc08888211cb5 0x108273ec4f109da 0xc3c4b64e7f88ba) (w 0x2db65b686509d03 0x2acc52781530a2d 0x33720a9c4d10f52 0x4ec5bc4e838382)) (q (w 0x2dc2ca8c9a9d0b 0x99456a40b789a2 0x3a1e00c87b09937 0x3a2618c830b133d) (w 0x251a745c6bb0c9d 0x7446d245a98b52 0x3a0e2e68e829b4b 0x36f2746c1bd19b9))) (q (q (w 0x374c43e4e8f9042 0x18b401e8da09ba7 0x164c5f84da18c62 0x3a362e68e8c97e3) (w 0x57a5eccbd902bd 0x239c3bb4115822a 0x145c43c87a91156 0x1dde1f985db0d5e)) (q (w 0x16a2748cafb1701 0xf3c31745a98b6a 0x124420945b58d3a 0x2a92749c43d0882) (w 0x18ba2edc5db07e6 0x2a9633d821107ae 0x134474ace851479 0x1bac37b86309d2f)))) (q (q (q (w 0x3a6e18b89169d33 0x2da591c5cd1645 0x17346dc40b7821e 0x346e68d88e29d3b) (w 0x3a7e2ce858d15a9 0x1a5a750c499128d 0x392473e4e079c0e 0x2aa447f851707d2)) (q (w 0x50447188e50b1a 0x2eec2ee8a7f027e 0x20846fd4b7996f2 0x39f62688e849c93) (w 0x3a5e50d878b1d2d 0x28ea751c78b1435 0x37844dc8e9b1d2e 0x28ec74489b91d36))) (q (q (w 0x13bc55585f89d2f 0x3a5e1888e969557 0x3a5a752c4610729 0x6ec0ad4e978632) (w 0x3aa60de8a709d4f 0xfce1fa83f31b55 0x3a5c6d5c7951435 0x3ab63cb89b89d57)) (q (w 0x1dd424282970915 0x1ea43fa88e7035e 0x3a0c527845d10fa 0x2cbc2e584d11772) (w 0x741c37b0382 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(18,9887797135016103903245),(22,515044718053547161499015979150),(27,125355601207437),(38,10551960982613844508679),(42,84929621543246900267909127),(47,13825794191),(66,27038962371691806019827908198121344988148683292676),(67,178283314408939000453610389508),(70,8560262138234951311495),(75,65289853509024612403519621),(91,38386973832974677137858589),(102,1121523314164293729),(113,8412530502476195242009),(128,14942159953224739758086),(138,257515709381282286892631638024),(147,8449599694788474871961),(169,8701468188776658409987367395074069),(184,262466865186185465618499870747),(185,139650863194285),(193,99135754586070623149162501),(195,19647332235236435579551764),(209,257511175503540295367743766536),(220,1261021641035620360),(241,15089819494550180372486),(242,4612122914324513988628),(243,1040449724912705683),(244,995412079304810661),(245,8523364151435908554902),(253,89464348029149190027550728),(259,10773132750418941878276),(260,10773389486384832880644),(268,810742502202318980),(269,1026919682631073957),(270,1026915284316102788),(271,1026919682362613892),(275,1324114368627269638),(277,1108012515215138985),(283,1035923583082487942),(285,9150584978438899777668),(288,17614096576439003086086871210206224390),(297,1950091627557437476),(300,307041168527758110209454997532),(305,102266259734690),(332,1035925232349929606),(339,1387177408666705956),(342,1139536613296603300),(343,144294679032498808326202026140991415001134),(347,106115355779234),(351,29319919473846178935898120),(360,32038858743756181790359570),(369,96716463884617087231197205),(370,1866130252360779871084523250941964),(386,972895731106521223),(401,1720444882952626235),(403,1135025313731870844),(405,9298023808193998979227),(406,74357940935336641697374386),(409,9076897086833086128283),(410,11806208974137992675345),(417,1711436584052023325),(426,1040453574143418569),(429,1139514621721690274),(430,1139514621251829917),(431,869298643609600157),(436,1135012671898681519),(437,1135012671898681500),(439,9003056068993060806820),(446,210015244501051),(449,106115691282594),(451,140200551743650),(452,1720506457818873950),(455,9408947493957323702462),(456,1445708812874547232),(464,80273342496835),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,124804368744580),(478,2150158272886700121074969509773318),(482,11953868503918762827780),(483,32946918275626545650696196),(484,11953940565910847266820),(485,11953940565911115702276),(496,954875284611965060),(497,1026932878649892996),(498,1026937276964839556),(505,2150190460839210870385628521054212),(507,252563344724350999821138575364),(508,12027736550504854511622),(516,8191327264457945718919),(519,963883583378350214),(520,1035941177416278150),(521,1035945575865442438),(529,1261055726567235592),(546,1513259508011958288),(548,15053020595190753755202),(550,923326993851793540),(552,932334193106534532),(554,986377388634980484),(555,119860593524899),(560,1445673074249859080),(568,3791270980257251462960290220463081835398078470),(579,871608923411475773052359835680),(581,519972560299795235629690440237428496515116),(582,886471457437845056170932953120),(601,262472305868950137102397882384),(627,981902380739747986),(644,990910679573102740),(648,9261364524272049627284),(657,122608969900183),(659,999917878962077846),(662,1013428127551529110),(683,119307279974472),(692,1531276106215890964),(693,9408956488511255027847),(694,136903425753172),(696,126035128804232467466305562),(699,9002997515050206584980),(721,2150173130585465956269840052797468),(724,1117016417478754461),(730,1044961021390299300),(747,1540281106178916377),(749,314470019275912684101796749334),(757,139653010940118),(759,15385147564608570695757),(776,15436906723),(779,7221409360123449572328093277298720),(783,8523368657784785150088),(791,1062977070777794724),(794,1071984270166614182),(797,314474552969101674194794111049),(798,13208337187768711503919),(799,13208337187768711176199),(802,1724914395572043808),(803,2941225),(804,9335025395928627650713),(809,1148545463832068262),(834,136354073288905),(836,1135037413527748780),(837,1144045712428351662),(838,8560262142083443769477),(839,1144052860663316666),(843,1639370194458083372),(844,1639378441399271468),(853,1648378493358686271),(858,8560320698775009566884),(866,8560320698775009263749),(884,1878068121400131634),(893,66498963579883003948712076),(907,134702322122836),(911,140204444541154),(928,1711436584052072507),(934,1148555905367113890),(936,7969952822025031950489),(942,562996686222671901),(953,15975263196342934249477),(955,38387232159450403762200638),(959,77078245480485829779751074),(963,9261364524271848161428),(964,12544222866021097578525),(969,1711437685778513980),(977,1751936540138848260),(978,19647332235247982129479712),(979,1769950938648330244),(980,3514711),(981,572025878662783005),(982,999917878962200729),(983,1751958533056086060),(984,1823994134176776196),(985,1842008532686258180),(986,7748447747163028619411),(987,89464237222577360865640473),(988,945888953394594157173219557438),(989,16711360564),(990,990910679572062229),(991,3547445),(992,1769972931565568044),(993,9224480056518695886995),(994,11806353092076257017881),(996,3318029),(997,24483625863555102978187268),(999,604183655912936430039030988932),(1000,3481873),(1002,207993875794555023565875363844),(1003,9076798001594171441302),(1006,66798649100343070398029832),(1008,3514649),(1009,3547417),(1010,214020291254243630300654520572190951057104303491694596),(1012,3350811),(1014,139654687866976),(1015,3547421),(1016,3383583),(1018,3547423),(1019,3252517),(1021,3252519),(1022,3350823),(1025,14020088513050138124341),(1026,9187289249972973396020),(1028,3547433),(1029,14352044320389790793794),(1030,12876304794493026664514),(1031,15790975927630359339028),(1032,14942340130748496445506),(1033,1819512527466643500),(1034,1842030525603495980),(1037,1531274456948449348),(1039,15975452393708987047968),(1040,1787965337157812228),(1043,257520848017045989606123896840),(1044,1860056472475123774),(1045,38387453479834795660148768),(1046,80273342496875),(1052,3547457),(1053,3252549),(1054,14315051745353585434628),(1055,3318085),(1056,3318097),(1061,1873533183140954144),(1062,8449599696438547423365),(1063,3514697),(1065,3318109),(1066,89464348029142593159110694),(1067,14610298737421724516418),(1068,1026900988382969956),(1069,900800198816596040),(1070,954843394345042004),(1072,1783486482179801134),(1073,864771401797632064),(1076,3481897),(1077,7748194942241065255946334895611948),(1079,314466089898014508338584485908),(1081,9002984003701568995476),(1083,37782916796576829731733536),(1085,107598124629397786098835497),(1087,1134987379439861884),(1088,1143994578694602878),(1089,8707908163811694452869),(1090,20605184100368234344513846969725632540),(1091,963850593599782998),(1093,1035908187637710950),(1097,11806479192864883712025),(1098,684627416702812184),(1101,14021056788617746849869),(1102,1607853794636169276),(1103,3481957),(1106,9076811516241478590614),(1108,3449191),(1109,3481959),(1116,9224471042172615540923),(1117,3813600310836138461948333715317828014259191812),(1118,1008886589873487968),(1121,810728206269186100),(1122,572010483352567861),(1123,572024229395562561),(1124,881506399244266231986032812052),(1125,9003056068993060806857),(1126,107598382910851808959569961),(1127,126034354072493372836585513),(1129,1720444884831944769),(1130,1040455222470844551),(1135,3137877),(1136,1134992872366907445),(1141,7748752081750438496603893685411872),(1148,274854729019115366590001463342),(1149,339227006414595908330892869664),(1151,3449175),(1154,548888),(1155,51177427936563469212387987540404125700),(1156,29319919527907518889558048),(1157,29319919527919614859722784),(1160,9003056068993060806852),(1161,4612235510912603635741),(1162,1720444884831887425),(1166,1062977067220328529),(1167,51177427936563469212387987541813526534),(1168,572025877857476637),(1171,8449581680390435315848),(1172,1031448024021803144),(1175,13208332683068834390054),(1176,12618144960200697258009),(1177,37782326446705681365180436),(1181,1071984270167023791),(1182,1121517267924459668),(1184,1585381974309847072),(1186,1121518367436087446),(1187,136354073264332),(1188,1031448023216103557),(1189,887298197302730884),(1190,186922681524277),(1191,136349710737540),(1192,1031445275377049801),(1194,1031441426146336915),(1196,8117535783463230546077),(1198,1477236208014221353),(1199,1044962122311188646),(1200,9187550532977523703905),(1201,1044962122311188649),(1202,9224493560170953719986),(1203,8486403092793753395252),(1204,983027757818548728225922727940),(1205,972895731307823239),(1207,1031442526463713481),(1209,175926222905361),(1213,1121523316177813670),(1214,89464237222577360865640456),(1222,810733703222796349),(1230,981897982156111924),(1235,1139547059999326365),(1243,29319919527907518755242016),(1248,126035128867289459990429732),(1250,262468981064678267941168398340),(1251,1071984270166769815),(1252,27808430103891370167140360),(1254,17114792060),(1256,12987079838376621506589),(1258,15384967400829514850324),(1259,4612100396326377136148),(1261,136349240836228),(1263,2150190453584585897409895756611588),(1265,1720444883154198590),(1271,14020097521897922011165),(1284,8523409192380991725769),(1285,118761685827731),(1292,11363649245956354228265),(1304,1720444884026400827),(1306,257511175429753319072771342344),(1308,1035941177416278159),(1312,12618036868861838114889),(1313,12618036870511105556559),(1314,626473226892776360596723966005),(1315,2892073),(1316,2892057),(1317,29319919527889374464344072),(1318,1720444885033271358),(1319,1540282755446382614),(1320,114860497212369227316109380),(1321,1720444882952806462),(1322,3416421),(1323,1265563178176659478),(1324,28412966809682178847457288),(1325,136353871487108),(1326,1540284404713701401),(1327,11363577188362718978073),(1328,9408879927867479834831),(1329,3383639),(1330,2810185),(1331,3416445),(1332,19647332235247982129446932),(1333,37783433354953239219109920),(1334,37783433323428041827393568),(1335,3468402264857574031380),(1336,28412966877236173258014740),(1337,1265563178176757782),(1338,1540282755446104086),(1339,14056914437307206746182),(1340,12544348973408069525524),(1341,314470321470415540720478142508),(1342,3383679),(1343,4686035995259021303868),(1344,73752444949314405024301189),(1345,7969952822025367494789),(1346,11363464594523139842073),(1347,11363568183911840456729),(1348,38388006873149807692054560),(1349,139104931807296),(1350,977380080823631924),(1351,977386677893398592),(1352,119307279958088),(1353,119302649348120),(1354,59155595265130047685563758155202838564),(1355,8560302678878136598664),(1356,1715907196182986784),(1357,21103746043025664075431042373938323519),(1358,1589822351347335190),(1359,1589840495839526974),(1360,1724931989905735712),(1361,3449141),(1362,1062975419631083653),(1363,107598235323379625314820132),(1364,3416405),(1365,29319919527918515348176916),(1366,76473561146694288361038025),(1367,73753182891143743537709225),(1368,37783433305411993916112928),(1369,3514721),(1370,2892097),(1371,1445708813008764960),(1372,1544788004811014176),(1373,15348127970173423058976),(1374,8523368657784919367830),(1375,3449173),(1376,1866192158128120523177374324523020),(1377,115465033918161135642271766),(1378,1139528917520589001),(1379,2810177),(1380,99135643833552435346219033),(1381,977380085454143540),(1382,8117540287063462060180),(1383,1337586683192983560),(1384,3514653),(1385,16980549716),(1386,262470492037476332793191841836),(1387,1148549309102653602),(1388,16980549684),(1389,74357940935342691024781490),(1390,7933005284632488460420),(1391,9003024538847128756372),(1392,10330320812410021150725),(1393,9335025395928627650708),(1394,62870636653085369849487502),(1395,574473094970082794893887996036),(1396,3416373),(1397,1535760461839237140),(1398,1535756613347213332),(1399,25692699239112873404039188),(1400,257522057164249056065618214932),(1401,7969952819276588228755),(1402,1071984270166769830),(1403,3137857),(1404,1724914395571945504),(1405,3514709),(1406,3383655),(1407,1585320401323122720),(1408,1531270607113969684),(1409,1607802660835196936),(1410,9224371956933029240979),(1411,15237582613719651172374),(1412,1711436584052031539),(1413,3121461),(1414,9076843046387409870919),(1415,9076843046387410083975),(1416,1391681012522254396),(1417,37783433282875301464145940),(1418,136902620446792),(1419,7969952819276588228756),(1420,136903559659584),(1421,1071984268623085677),(1422,15385147554160458506269),(1423,62871706505693199774892168),(1424,572017632325673008),(1425,1585320401323089985),(1426,136903425425432),(1427,3137879),(1428,38388006895683750760792096),(1429,1144052852139499615),(1430,2629929),(1431,4685909893919564873760),(1432,1387154318989631508),(1433,74357940935341590908985522),(1434,1040457422433992870),(1435,8560262140434176311432),(1436,8560262144832491298952),(1437,2398355975300804935697),(1438,3449113),(1439,9298023808193663434908),(1440,9187550532426694041801),(1441,1441221704109391904),(1442,1441221706257014832),(1443,3449161),(1444,257520848090832965900827885576),(1445,38387896201692564689485856),(1446,257520848090832965900962103304),(1447,136899398729752),(1448,272378244514577812723161440294),(1449,4612100396326712680473),(1450,107598235332395619655786537),(1451,314473645684265489936201023517),(1452,3449129),(1453,37783433354935644885319712),(1454,1711498158918287420),(1455,1724948484660625468),(1456,1950076232515354632),(1457,37783433305410893599178784),(1458,2150183033198643116711202311913476),(1459,13134635782615975370788),(1460,12618144956902162448454),(1461,38387896215219308503482400),(1462,609136625549358436973267959942),(1463,436896997308571656),(1464,3579060203604106616857),(1465,1531277205727518788),(1466,2695465),(1467,15385147558008749203476),(1468,172884213733421723996520405304915589038133),(1469,136903425425472),(1470,1116971876787560489),(1471,626471413061253001856599474333),(1472,12544240884268099321929),(1473,9408965511654300860594),(1474,34714633589413080599290772618992969846256446783492),(1475,9187541525778134745284),(1476,12987079838376621940768),(1477,139654687866944),(1478,38386973855493776128655380),(1479,136902620020800),(1480,1531274456545517588),(1481,136902083592256),(1482,38386973855486076594102292),(1483,136900472471592),(1484,99135643779503741924089881),(1485,139654687866932),(1486,10330361346455935041553),(1487,1873533183275270176),(1488,74357940935341591244529842),(1489,29319919505397767626555414),(1490,15385147574503235821645),(1491,1481701871268839432),(1492,1783483730447679532),(1493,38386973864499874327928857),(1494,9076870068535266418886),(1495,1720444885033402430),(1496,136901278285876),(1497,37783433354950489835978772),(1498,2720990398430949246601245379840721467725783048),(1499,99135754459968184181399577),(1500,38386973832971928358617110),(1501,1720444885033214017),(1502,4686035992508765700128),(1503,15385147560759206117436),(1504,16711139452),(1505,1261083214357930004),(1506,9335151507164830122148),(1507,2629913),(1508,2531609),(1509,7379454324941129851014),(1510,15384967400829044949012),(1511,11363577184513824161817),(1512,3481929),(1513,1720444885033214014),(1514,71333560125763489279221905),(1515,66497856775238581375606917),(1516,19647332181193240051105800),(1517,1265564827779727392),(1518,29319845686869884097691656),(1519,864776896871931929),(1520,1720444882952634419),(1521,1585320401255964704),(1522,12544222866021097775172),(1523,1261054627055607827),(1524,106389051217826614702506001),(1525,846825343151766330858523050071),(1526,15975263202941212065817),(1527,1126004373065261210),(1528,309514329408786528776199782420),(1529,574473094970082794893888102536),(1530,38386973855493775927328800),(1531,119996218156275477900427289),(1532,12618144956902162473030),(1533,314466089898014508338383159316),(1534,16020111946448387969286152),(1535,10330505461644010881029),(1536,9002984002601855197205),(1537,9408956492909435797708),(1538,180758892994059742028757147670),(1539,10330505466592283009046),(1540,1098981675319328805),(1541,10330415389651463372805),(1542,38388006895683750760775712),(1543,4686035998008135876640),(1544,122408425186410819356295234),(1545,73752592536779443454517405),(1546,9335025395928627847325),(1547,9408812373322977894601),(1548,11363649242107861958661),(1549,981897982156210240),(1550,123314344747336099095494722),(1551,1144034165945630846),(1552,62871559003799854209179781),(1553,89464348038143194538647559),(1554,9371914346387263750270),(1555,3137817),(1556,14130629332913497522198),(1557,12987070831176964505632),(1558,208924121587772),(1559,1589840494832894014),(1560,4624934147632914851794182187778205),(1561,208915598762076),(1562,9335043411426850447508),(1563,136902083084312),(1564,9408965508355497582782),(1565,12544240880419607224340),(1566,1720444884831576111),(1567,32040297616812779986280454),(1568,15532302638996890222600),(1569,12987070831177568526368),(1570,563000535318749216),(1571,940931148534558564588571697184),(1572,37480722203628425615786028),(1573,12987070831176427241489),(1574,107598235323386772274356229),(1575,262470492148165809933201719312),(1576,12987070831177568362525),(1577,37480722140567033904218156),(1578,25390246441303524251942918),(1579,9076798001594171465878),(1580,959366236432547868),(1581,257522057164172478927826354196),(1582,15385134053259932745778),(1583,65894390187793823386845316),(1584,1585320401457348633),(1585,7261894951168312449307894763348000),(1586,10330559509787811454981),(1587,99135754491495030840434713),(1588,13134568226422474448964),(1589,314466089824205014045408100372),(1590,5679282685921314877181950060199942),(1591,980480551227314684194674253890),(1592,1711505855499567196),(1593,168797668150216573936684183442075429158916),(1594,210015244607582),(1595,70125667467947571359654023),(1596,1391629878721429524),(1597,12617996332616565071891),(1598,8781695141208057897161),(1599,9003002018100078477460),(1600,73752444949314404689027219),(1601,12618036865013211799574),(1602,115465402853049207104331808),(1603,14020088513049668231213),(1604,11806488233050628382752),(1605,99135754568059523376398344),(1606,207993875794555024665588318212),(1607,108312969494662),(1608,10330505466592283009044),(1609,1441220604597854240),(1610,604181237950603220591673122964),(1611,1040449725718405270),(1612,1441187618108071968),(1613,428359293447726618612752400430),(1614,257506036793989633953746812936),(1615,29319919527918515347783700),(1616,115465402853036562720612384),(1617,9408839397120100843670),(1618,999917878962102407),(1619,12986944727637142274071),(1620,69823657410009289765077124),(1621,38387896273767753061204000),(1622,139652338819167),(1623,269902968788186869195566759980),(1624,33551602663459632861003820),(1625,1720444885033402462),(1626,66498484090639526938181777),(1627,1589788262325731336),(1628,9408947490108965724326),(1629,14905446628855839596585),(1630,1108013067185963183),(1631,604183655728356383366185123981),(1632,1032535084037082625523725967380),(1633,9076798002144061571143),(1634,1585320400450560032),(1635,7674638256168252850309),(1636,11806208974138261053457),(1637,1148538315999994054),(1638,69126346845164535770965915481818734612),(1639,9408947490108965724358),(1640,12986944728737324933137),(1641,1035950524204638342),(1642,9187451443338951557268),(1643,1040450275608436883),(1644,334876068736615116461166612390952561721492),(1645,1540298698834763798),(1646,29319919527919614859411478),(1647,9076798002144061571225),(1648,63778253305456582278062212),(1649,1035950523265114246),(1650,4990042280206309504225034221305990),(1651,37178048044889095121666070),(1652,309514329740872988338164072470),(1653,9003002020299101733012),(1654,9003056068993060610221),(1655,6493974569610265034833),(1656,14020088513049064382509),(1657,1585320400987488321),(1658,9003074085041173471396),(1659,1720444884026613847),(1660,1121526065091354820),(1661,9076770979996407218326),(1662,1121523316177813639),(1663,1121527164602982497),(1664,465523892125557326400555437718122614956036),(1665,1393944955634461165888940487110925186152833028),(1666,75264192600710592740270276),(1667,9003002018649834405957),(1668,1022438075987951764),(1669,1261055728781828104),(1670,4612122917624860639254),(1671,114859759342597481028755488),(1672,75566940623003906559590578),(1673,1585320401457225760),(1674,18135842874288826065534996),(1675,9003002018649834406021),(1676,9187469459386929922181),(1677,1724929240522702916),(1678,1261055727976554521),(1679,8117540287063193264261),(1680,74357719601440902302261449),(1681,11363577191111095369757),(1682,8523368657784919343254),(1683,1067452079008948356),(1684,8449581680390569533588),(1685,70126220946839223790018693),(1686,9335178530960543547549),(1687,13134550210372281212969),(1688,2924853),(1689,9076770979996205965462),(1690,17614238560735380151456110419145769004),(1691,9002984002601856114836),(1692,11806208975237504303121),(1693,1441221704109490201),(1694,9076798003793396162695),(1695,1121518367436087431),(1696,4949482416688578056024804088381572),(1697,9076770979996205637767),(1698,119311306506264),(1699,1139528917520195737),(1700,8560262141533687939208),(1701,1116979029519540358),(1702,9003002018649833898131),(1703,5132024096773881398442093855252616),(1704,8117288054694580748349),(1705,8781695141207319584934),(1706,8276094660117651752209828521984032),(1707,1144037465621504206),(1708,38387453493361538668937248),(1709,9187469458837173674137),(1710,62871706577752443885592712),(1711,7563957791726800871560),(1712,70126147119328882568274118),(1713,1031448573777617060),(1714,1062977070777794597),(1715,11806353092076257116189),(1716,1585320401323089945),(1717,616563660990074482535658275016),(1718,1107983376009314367),(1719,9076798003793396162710),(1720,9003074085041039106244),(1721,70126147096801536703266948),(1722,41875631349641538574579999745504739484),(1723,544759510679549845812714553484),(1724,968378385436033174),(1725,1144037465621381325),(1726,8080475631340185878675),(1727,9003056068993060544676),(1728,96718677692073663508422681),(1729,887308094182588581),(1730,38388006954232195318456352),(1731,262463237744553761983627837444),(1732,14020088513049064284205),(1733,1013431976379072665),(1734,37783433305411992103944221),(1735,3800466176181677531144),(1736,3800466176181677662233),(1737,1071984268623061157),(1738,1441187619047702557),(1739,1040457422434017446),(1740,29319808824936074953621524),(1741,10330361346455935025169),(1742,1031442526463664276),(1743,8560320691628049768612),(1744,604184865318429938479321612437),(1745,14093884498193632993367),(1746,12986944727637813633041),(1747,1008926177124515936),(1748,8449599694789079015572),(1749,16980574304),(1750,99135754568063921825587268),(1751,1932097572630618137),(1752,122060287959187),(1753,11363649242107862130708),(1754,20771398479259925572409333558976823340),(1755,3468379745756368805908),(1756,3468379745758583398420),(1757,14647012045846229434372),(1758,119687567288493311217205314),(1759,1648378493358686257),(1760,15089819494548301324294),(1761,990909029500002437),(1762,8117526774614708363397),(1763,1022421581635739802),(1764,1540300897388216345),(1765,107598124516805045628854313),(1766,115461787683026678271713342),(1767,89464348029142593159110664),(1768,63473212974271282552515532387802103852),(1769,1544748417559986184),(1770,604186074354943536044875022504),(1771,4381493223491685054086858595696774),(1772,10330568534581466963993),(1773,66498963746517840032841861),(1774,15089914069593136472110),(1775,2150190453584401461496005454520324),(1776,4612122914324849532953),(1777,2109610781212689651809977171755033),(1778,11363464594523139940357),(1779,20771337592410081520240230993746149422),(1780,119688342114800850189107244),(1781,881444743842984925567394422825),(1782,3468379737512246190088),(1783,89464347903039054343864345),(1784,1035941177416278183),(1785,1387199398966370354),(1786,572025878662881333),(1787,21104030009139818081447655068085469228),(1788,63473212966837899587181743815665336364),(1789,1783483730917580844),(1790,14093884496543895789647),(1791,207994783005536658841307095046),(1792,126034243319974085320417305),(1793,12544348975607361216585),(1794,12618144960200965808201),(1795,32947139744644019507281964),(1796,2150098845719447346883892655210500),(1797,1000352269719158943043914375200),(1798,871608923411475771952847912968),(1799,12130544221903226470881691335905116169),(1800,68010268698602296885641361),(1801,14647106653327127003140),(1802,15089828501747556081668),(1803,119989097659022580941733892),(1804,12986944723789992796192),(1805,1328620168083259436),(1806,14905541226988472623148),(1807,13208422760010325221414),(1808,435579043897361968613270922097335309008913),(1809,881516070503235680685217357860),(1810,11806353092076256960529),(1811,119989023840511190087385094),(1812,10330568516986596392967),(1813,115465033918169381509677135),(1814,14020088513049668362285),(1815,1860056473280561246),(1816,732949363142068955020605325318),(1817,17614238568164834107961725334996574212),(1818,846840451219166216171825692679),(1819,7748506940007999354957400151801950),(1820,119687567144357779625852969),(1821,1711473419906539573),(1822,11363487112520337170452),(1823,93091014645392451370721300),(1824,60487095108641116949374121985440030740),(1825,7708216907519667877398570030694465),(1826,11363649248705133256724),(1827,8523368653936024666308),(1828,262463238002884740209226858500),(1829,2150175606465360032561454028734468),(1830,9076843046387410583687),(1831,1148544912062988454),(1832,970634455147771775115824529414),(1833,11363487112520941248532),(1834,123315119627687931564097602),(1835,12986944728737727963168),(1836,1148522370530853014),(1837,119688268305299409180672066),(1838,792370484953813609180878397446),(1839,15089733919010300411908),(1840,940944446718610369150523506732),(1841,99135754523020228232028167),(1842,1099008066954502340),(1843,1135026966690889852),(1844,1013420430231675033),(1845,13134568226422474448932),(1846,14020088505352482988085),(1847,114859316620739711664037924),(1848,14905446628856040955950),(1849,8264952076524132671509),(1850,1139538264443093156),(1851,10330320810210796642311),(1852,2150158270771006118245676999983148),(1853,11363649248705133297709),(1854,4686035992510108016665),(1855,99135754550044025355288644),(1856,1482915),(1857,2576128492271751886425419048910870),(1858,4686035992509906690073),(1859,1824030971037630470),(1860,1384500),(1861,9076843046387410395302),(1862,3579082729299630039062),(1863,2150175607069896720337864199553028),(1864,15827761329388399509577),(1865,574473699433001609407595872390),(1866,76775939693587300212023321),(1867,138549807210581),(1868,1112516666678870180),(1869,16644382744),(1870,3579060210200840708116),(1871,2535563671855448907461402672087084),(1872,1117012568047149199),(1873,17114792032),(1874,19647332235236435579535368),(1875,1261043631469543444),(1876,29319919505400513385644052),(1877,1116985622763593813),(1878,16980574272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755209,get4 s2755209 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755209 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c427783c31c65 0xaa44154e3389a2 0x42c74e8eaa9d5f 0x3a5c7568e891d36) (w 0x107421f89f09d2f 0x17fc03583e70946 0x298c447816117f2 0x21c44338aa90fc6)) (q (w 0x54428985f30ab6 0xd14741455b89d2 0x1fc40d64bf9918a 0x36e2741c175105e) (w 0x3a2c1314db98bba 0x3a7609d8ea69d37 0x2bba1c4c38912c1 0x13ba753c1ff0776))) (q (q (w 0x291c1234aed95da 0x30de18a8c36948f 0x2622755c6691331 0x7345ce4eb1861e) (w 0x3aa609d8ea8973b 0x39065748a551c81 0x2bc2759c1cd1b35 0x3a9e7538eb58dca)) (q (w 0x3a9a6e9cdd3149d 0xbba753c1ff0776 0x17746e94eb78672 0xe8c1de4dd38276) (w 0x374e0418dd2877b 0x30dc08585cd1d51 0x3ae635689609d53 0xc547588ea91515)))) (q (q (q (w 0x3aa618a89b49517 0x25e275dc6b915e9 0x9dc10c4ebd8632 0x2fcc20289da9d7f) (w 0x58c0908165022e 0xf5c10b8630822f 0x2f163898bc482cb 0x87a5f9c3111305)) (q (w 0x1c4c5104ec18076 0x3b165e482ee9d87 0x374a753c65f1d4d 0xff475d4dd38216) (w 0x1e5c54589b89d77 0x1adc35c8c1e9517 0x19a433589f09d8f 0x253472b8e329d93))) (q (q (w 0x2bec5598b6918ea 0x20744128a6314fa 0x7fc08582ef14e2 0x395e0e785cb09a2) (w 0x204c765c6b31055 0xf0c3d88cbb1c3a 0x4f409b8e3309e2 0x29c41a2833b0ab6)) (q (w 0x13440858e57039e 0x156e2e589d9145e 0x38ce36386bb16fd 0x128422880a90185) (w 0xc1c4a3823507fa 0xb64197817702f6 0x30e397896d04c6 0x101400c8b0513b5))))) (q (q (q (q (w 0x3aec57a87b1128e 0x30c14282331026 0x28bc3b086d30d42 0x32f2061c78f13b2) (w 0x1cbc3b38b7f0dfa 0x66c061819e865f 0x38945638b688187 0x74c21f88f307ce)) (q (w 0x1b4c061816702d2 0x4fc2c28e33065e 0xcec63581330282 0x23140e08bf9068a) (w 0x13a408b85eb06f6 0x276451784d10a26 0x245c05b893512da 0x286c3c08a3d0ab6))) (q (q (w 0x1e3c5458a210f2a 0x2d1414b8e828187 0x32ec40987e71642 0x2cbc0a087b10006) (w 0x7045fc83450676 0x2dc2e5837b118a 0x30c001c0ff0222 0x1e0451e89d9145e)) (q (w 0x1e3c54587951436 0x13c41e187e48187 0x20e43fa8aa9168a 0x1cec48a88e911c6) (w 0x50409f85850ece 0x2fe45978c6b0676 0x13441bd88c50382 0x2dc2e589d9145e)))) (q (q (q (w 0xc35182651516 0x30c54589d9145e 0x286c3c08a3d13e2 0x1e3c7648a210f2a) (w 0x2312061c78f133e 0x28f406181178672 0x1e543c0899f1436 0x160a061ca8b0f1e)) (q (w 0x59e37886ed02f6 0x35720b4c6b91a41 0xac4479809f03a6 0xa5e35686cf1642) (w 0xb2404f81d3163d 0xa5c32786db00be 0x98c0b38685128e 0x1bbc0b4896d071a))) (q (q (w 0x74c610405f8dd6 0xac458288f308aa 0x1b3c14b8b21128e 0xa5e4b686ad0d9a) (w 0x1efc4738be105d5 0xf9c28b887d0f52 0xc1c11a82970c9a 0x2fe4099805f02e6)) (q (w 0x32f42f5837b0006 0x1bb41c684d10a26 0x7fc4ec8a2f0de6 0x172c37586ef02d2) (w 0x156c48b80b7126a 0x1d8c5108a3d1436 0x27c43c087950eca 0x3b24061870b15b2)))))) (q (q (q (q (q (w 0x196c735405f9516 0xa5e57b8be08187 0x1e3c164c7811479 0x227c62480c2865f) (w 0xbac57688230b0e 0xd1419d8085059e 0x7fc57883c10786 0x2d42042c65b0c1a)) (q (w 0x29ec4ef87b11976 0xd1419d813d026e 0x73c72b8a711b32 0x2bc41e083c30b96) (w 0x196c30684d103fe 0x13bc2c38c488943 0x2ba45548a551192 0x290c02880851002))) (q (q (w 0x2bc41e0875316d2 0x196c30684d103fe 0x1e8a042ca8b068a 0xbac458863f059e) (w 0x21e43df8e411156 0x196c0ff887d10ea 0x214462455b8c1a 0xf041e187530ab6)) (q (w 0x183426881ff15e2 0x21654584a10cb6 0xcec53d85db1891 0x29541778e531192) (w 0x21f443a85870f7e 0xf040428a4f14de 0x2a2c3a984d115e2 0x172c306865b03fe)))) (q (q (q (w 0x2a2c3ca8a1b0006 0x267c19789d9145e 0x17c3c78a291442 0x3754139862c80bf) (w 0xcbe4628a3c810b 0xf063a385af0ecd 0x286c2c281c1193d 0x38bc43344a18f2a)) (q (w 0xecc6c984f10d5a 0x1cec6ea862b0c5a 0x1a1425087670dfa 0x19d434d87130782) (w 0x134408b8781147a 0x28f405b89350b96 0x1e5450d8a8b0f02 0x27645178003133e))) (q (q (w 0x286c5458781147a 0x1e3c4f8899f0f2a 0x1e3c4c1405f80be 0x29ea02fc05f0943) (w 0x156e3b8876d06ea 0x1ac2d7c22112f9 0x18fe76389608bd7 0x1d24367ccbd04c5)) (q (w 0x398c23847618dfa 0x13444278afb1b5a 0x36b2238c3bb0cbe 0x21ac35988bb14ca) (w 0x1e0451e85cb0eda 0x37ac37286dd1cf6 0x239c41288a110f6 0x197c4ec8a2f08e2))))) (q (q (q (q (w 0x3a9c07f81110776 0x11c66d584d11516 0x392a001c0031719 0x44407f83ef07d2) (w 0x23fc27884ed16d2 0x38dc47188e51552 0x11ac2de86db0d5a 0xd9c1d9803f07c2)) (q (w 0x3754315862d010a 0x134427486630c1e 0x172c34d8713082a 0x28bc2c2800286cf) (w 0x2452001ca8b13b2 0x1c4c00187670e76 0x1ea447383ed0d36 0x24d41b38a291482))) (q (q (w 0x11c45108a8b016e 0x28bc4ec899f1306 0x286c3c08a3d0b96 0x45c268805f0f1e) (w 0x2a2c50d8781147a 0xe3ca878f133e 0xe2202fc66319e9 0x387205bc6fd0e76)) (q (w 0x1bc0af41179022 0x73c04182be86cf 0x1304056847a8713 0x11c635383cf0b7a) (w 0x2f5a2dec1f705cd 0xa5c53446a78242 0x1d8e2be817e852f 0x3c6078857f09cd)))) (q (q (q (w 0x29f45748be105d1 0x15fe1c9882f1062 0xb6445c80f1066d 0x1d9629c8a0881e3) (w 0x1eb23f3c5e71945 0x19d42da47ad8a6e 0x219e32d8b548b6b 0x32f20b2c71b02c9)) (q (w 0x19ac0b448b18e5e 0x22e61d389c482d3 0x175a4e2c26b18a5 0x1cac3bf45d789ae) (w 0x282629a8d6a8eff 0xfda527c65f1bd5 0x7045dc43f7874a 0x24ce2cf893294cb))) (q (q (w 0xfca538c3a316c9 0xb046a743f3874a 0x9061f7824095db 0x2c72435cc7510d5) (w 0x12ec5764b1d86a6 0x2c7e09d8e8c95db 0xa120c3a50481 0x2d5618c8b51861e)) (q (w 0x245c5458db91479 0x3a5c0014b6596aa 0x1c041834b5596aa 0xc345aa47018dea) (w 0x6ec48b4b6596ca 0x2ee6047843e971b 0x2f5e25e84b50015 0x2d925fcc4d1193d))))))) (q (q (q (q (q (q (w 0x70c0ad4b658f02 0x31ae0fe82ea98a7 0x1dd214bc2970729 0x72c5ec4b0d961a) (w 0xc8c12c4bd980fa 0x1f141ca82a50556 0x32ec11f4c9f839e 0x239c1bd8c9e9947)) (q (w 0x42c0828153106e 0x28bc5b28753122e 0x41654585cb1306 0x28f4082830d0005) (w 0x10ea001cb511436 0x1e04001410580d6 0x24e049816a8007 0x2d5418587950005))) (q (q (w 0x10ac23583e08007 0xc2e1bd877482a7 0x183c02f82771ba9 0x177458685168857) (w 0xdc43ba4a8b86f6 0x2bd438286ad060e 0x14641f381330ca2 0x1cbc5318a7d16d2)) (q (w 0x2c1d84b0d8b96 0x28f25a8c011002a 0x1e3c50d4b559782 0x327e11e839896cb) (w 0x3acc6898c4f0bfd 0x29f43f08ab3190a 0x7fc175881d104a 0x28bc4cf89831442)))) (q (q (q (w 0x33d61a388c4997b 0x245a690c37b052d 0x4ec5394d4f8f1e 0x172c6a78d6b9d3a) (w 0x36b603e88f29b33 0x2d543ca8d9916c9 0x32f26ccc7530f02 0x366437386df09ae)) (q (w 0x27645b281cf0b96 0x353c5aa878f0f2a 0x2d563a984150f02 0x2324706833b1389) (w 0x29545e8889705de 0x1f7c3f182a515d2 0x197c0b08c9d0fb6 0x28944d1808303fe))) (q (q (w 0x23260e789f5130e 0x27164bb865f132d 0x294c3b68c851535 0x225c4748d1318ea) (w 0x21aa54dc3a70dbe 0x2ba453e82eb0dc2 0x32743ed87d90556 0x197c0ff8161094a)) (q (w 0x28844f880830712 0x172c3c7899f1306 0x18dc3a981cf1192 0x7fc5fe48c98f02) (w 0x23243c78daa96cb 0x56a464cd4f16aa 0x31e41754a7394e6 0x21aa175c2cf026e))))) (q (q (q (q (w 0x4dc5394b55990a 0x295c0ad4a7389b2 0xbbc102890694af 0x2ba46604bfd9c8a) (w 0x32f6024822698f3 0x1dd468984a5022d 0x29f42e58cf70712 0x5843f188970fb2)) (q (w 0x2b52660c1cf0106 0x199c5564d99854a 0xc500860f15a6 0x330448e8388955b) (w 0x1e040428a3d0b96 0xc56986630d36 0x394c4ec8a2f0c1e 0x20c0b087db15d2))) (q (q (w 0x36ac0e78aad13e2 0x232625088c90f1e 0x232448ec78f133d 0x137c57148c99a9e) (w 0xc544d74aad823a 0x17fc524815a9983 0x1422524c5cd0276 0xf7c3628db98076)) (q (w 0x1e3c4648eac9bd7 0x38be0fe8e309193 0x38ce054812b033d 0x199e30786670d69) (w 0x2a6a71bc49301b1 0x39062e5851909ae 0x298c3c089b9147a 0x4ec0ad87d90fc6)))) (q (q (q (w 0x18dc18c89b9039e 0x16dc4a34e4b9192 0xc6450d45b78b56 0xc443ca88c91c96) (w 0x18d45f54e4b9192 0x1db41b886ad15ea 0x172c58686df14a6 0x2c3653e8a630e5e)) (q (w 0x204a068c19301a1 0x186a0c9c33d0696 0x177466d4beb8042 0xb341744cdb922a) (w 0x392c18c89169caf 0x47446148c99192 0x398e08e89da9c97 0xd1417782670731))) (q (q (w 0x258c216850e84cf 0x19c633886fd0dfe 0x115c00880150755 0x145a4b1c3df07b2) (w 0x2182735c3a5074e 0x147456189690912 0x1c41f78a5890c3 0x3a0e36387669cf7)) (q (w 0x3a2c3278e8d86ba 0x2bd2745c6ff0e06 0x19c4216822b1d1a 0x3a2c2878ae30aba) (w 0x8bc4b689350b76 0x19b42f985130e5e 0x12c1fb422b8e2a 0x40c07a822a87ef)))))) (q (q (q (q (q (w 0x22ea115c0031402 0x135c67b89e306f2 0x10b62e584a51a02 0x23246d5822b063d) (w 0x19c63d38e508457 0xd9a115c7970455 0x4f473d4367827a 0x146414a8a529177)) (q (w 0x267a430c8611586 0xb8c123422b8456 0x8ae3c7822a85c7 0x2acc706842d0bfd) (w 0x10b62e58c75109e 0xe9e1d283a716d1 0x137c26e84570759 0xff420283d5079a))) (q (q (w 0x152c21f84410a16 0x7bc1d748c98cde 0x1c0c26f8651161e 0x142c2848033085e) (w 0x1c84337854b1192 0x298c53e8860885f 0xe541ba8cba90c3 0x17241fb48c98732)) (q (w 0x143a1fbc5190a36 0x2024171451b879a 0xc644c342e39072 0xe401980d299ef) (w 0x135c28c403387c6 0x44a728c5d501a7 0x44e48287a30fa6 0x1e8e410814112d1)))) (q (q (q (w 0x31ba3e9c22b122d 0x31be68985ff13a2 0x1f4a73dc6e705cd 0x4cc66d47d38f1e) (w 0x195424f806899b7 0x1ef417740698816 0x10c48f440b919e 0x1ef616d83068cab)) (q (w 0x34a202fc71300bd 0x1a6c1e986751ae2 0xb3c62a491f8e2a 0x13742834d7185de) (w 0x3a3638a85ab1d17 0x35ac3ed8ae9150d 0xba2543c1031a3a 0x1f645748a6314ea))) (q (q (w 0x10aa68ec15b0fb6 0x40c68e442b8cc6 0x133c3718a949ad7 0x23cc03f89f0952b) (w 0x3a9e3738b689d2f 0x3aee48d8d9113e9 0x191e497864712f9 0x40c762cec502c1)) (q (w 0x109a767c3471d9b 0xecc4664ba7974e 0x34c669882ee9da3 0x186a769cdd913e1) (w 0x347276ac201077e 0x3b6607a8ed78276 0x3b3a76dc0e50261 0x342a76ec1c303fe))))) (q (q (q (q (w 0x115c1d74edf8fb6 0x37b62ee8dec88af 0x3b8625584a50891 0x36f62fd84ab1b79) (w 0x2042771c8111975 0x20c2114ee5894a 0x12ac2cc86008847 0x3ba615283969dcf)) (q (w 0x37125dcc54d1771 0xde47744dc587aa 0x35c13e802c9dd3 0x3bb65598b229dd7) (w 0x110215cc2b904c5 0x141a777c54d013e 0x34a2778c3d30a9a 0x4fc3d14ef38a9a))) (q (q (w 0x32fc0cf47a392d2 0x20342d249699862 0x30c658780da901b 0x7fc50c8d71119d) (w 0x35c603b8e14997f 0x302a570c07715c1 0x23ac2ff4ef580ee 0x36ca475ca7d14c6)) (q (w 0x31d451b4ef798aa 0x239447f8b689df3 0xe6277dcc8508fe 0x141a77ec34b0556) (w 0x1aac3b64eff9ae6 0x133c68384248d57 0x240a683ca4107da 0x16646394f01837a)))) (q (q (q (w 0xdfc3ba4c738b16 0x41c07c87b29e07 0x19ec1e9843a9e0b 0x302c1028bea9e0f) (w 0x2fae33d86b4840b 0x18aa4a0cab31281 0xc1a784c46f08d6 0x92638286f70492)) (q (w 0x34243b380f51d6d 0x2faa75bc6fd0e2a 0x2eda785c1ed03e6 0x1b7c5204bb787da) (w 0x29f453189150bba 0x3c3e0928d729e1b 0x10da788c1010325 0x3652789c44100ba))) (q (q (w 0x12fc0054d95868e 0x1e40c14f15896e 0x3c5e08387b08307 0x3c6609e83f50a39) (w 0x384263dc4d918f5 0x9342204e1183b2 0xe061c08bee9e37 0x2fbe0808bff0f61)) (q (w 0x18ca5ffc0f51d39 0x3ab2319c21707be 0xc4c4dc4ead8f1e 0x245278fc31b1e3b) (w 0x3c3444c491591c6 0xb3c11281129e43 0x22ac50c82ef125e 0x21f443c8a450f7e)))))))) (q (q (q (q (q (q (q (w 0x2a542878b690dfe 0x33d449a85bb0246 0x3b5406183b30d22 0x1e0451e8f210c36) (w 0x18340ff865b07da 0x28844c18a29133e 0x1c540018a1b13e2 0x24be78f831b02a2)) (q (w 0x2a5651483151365 0x240a5cbcb971305 0x330450d4f1f9b22 0x3c8e6c889169e43) (w 0x24bc79183151e3d 0x2a5654a8f21172e 0x2a5654a8b8f13e1 0x205e15987af102d))) (q (q (w 0xfb45c7c0831bd9 0xe343c7831e972f 0x24be3ca892f152a 0x286c4c1830d1e45) (w 0x122a54ac92f0f1e 0xc3c5144ded894a 0x2b5254aca95125e 0xc3c4f84f1f86ea)) (q (w 0x24be3ca8a95125e 0x291e0408a470bfd 0x94e37382531535 0x1f643f18a631c81) (w 0x3b540894a9582be 0x1b743df8a551b66 0x223c0a0813f0dc2 0x33cc53288c7112e)))) (q (q (q (w 0x224034413f8cbe 0x13741d78947046a 0xf8c2878d0909be 0x38cc0cf894f015a) (w 0x4fc25788f303a6 0x27c44b688c50672 0x60439781511442 0x12bc5234a9b8246)) (q (w 0x386a523c1d10562 0xe641ba8cbd068a 0x7fc1cb824710aa 0x32f641c8ee91012) (w 0x4fe4628347027d 0x386e43587430915 0x32f453e8ee90556 0x390644b888d1072))) (q (q (w 0x17ec2c287151535 0x4fc25284ab1c82 0x2764517800302a2 0x197c2e581c10c6e) (w 0xb7c3e989f11442 0x387416687a49537 0x2da23d2c2ab1976 0x20c443e88cf082e)) (q (w 0x20443d28399197a 0x24d41a389d104a6 0x12942558e411536 0x18dc00181c1027e) (w 0x1f4c0a88a2f13b2 0x197c2e581ff05be 0x260c49789f11442 0x20c09d8a94827f))))) (q (q (q (q (w 0x94e0d881d3122e 0x94c4798c09148d 0x16ec096836512d2 0x197c49786370e2a) (w 0x172c4f889831442 0x29f47748e1a84a7 0xedc1f489699072 0x2d245a68897111a)) (q (w 0xede2e5865f0bfe 0x25a644b89691119 0x291e77481930729 0x17fc4e882a51bd9) (w 0x2acc12381fb1dce 0x20cc41b8a7d16b2 0x2a6e0e4865f105e 0x27444088e1d148d))) (q (q (w 0xedc25284ab12d2 0xede77e81c90b96 0x10b24b4c37b1479 0x2a6c5318a7d0402) (w 0x172c32f882f106e 0x4dc1db80830392 0xc3448b8083152a 0x18dc12989350392)) (q (w 0x27c451789d9125e 0x267c51e89831442 0x1e047568a3d027e 0x212a09fc78f1436) (w 0x8846b64201919e 0x4fe3ca813e84a7 0x2d6a0f5c14b03d5 0x1b9c57843b78692)))) (q (q (q (w 0x7fc32f83bb18b6 0x28bc3c28a36885b 0x24be1878a2e9097 0x1492523c6b91759) (w 0x1e6c5174a958de2 0x6ec1bd83b69537 0x2bc634683aa876f 0x3aa25d6cb3109dd)) (q (w 0x31d44718a671006 0x1a1c340878f1466 0x1a1e51785d31336 0x1a1a604c10b02b5) (w 0x212c54d8a17125e 0x166c1a98ab08d0f 0x36c4209484b838a 0xbc229857308aa))) (q (q (w 0x10dc22085bf00ba 0x1c0c3698d290a0e 0x1ad42da862f03e6 0x35d2497c3d30cce) (w 0x34a4284870309ba 0x1a2c6c94a9b87a6 0x1a2e12d844b097e 0x33e411b8173060d)) (q (w 0xb6c072825b0d3e 0xec0988219001a 0x2a6c1e98785125e 0x1a7c10c492f8e1a) (w 0x1bdc74c862b0076 0x1c3454d83d3125e 0x25144b28412925f 0x16fc22985730aea)))))) (q (q (q (q (q (w 0x137c07280e90a0e 0x110404d805d075a 0xf4c369869d086e 0x3c2c3cd870d1536) (w 0x104c2b98528997b 0x110424884bf002a 0x93400680e5087a 0x83c18e85070262)) (q (w 0x2e1c31786f70e06 0xf4c65e8aa519f2 0xc763cd870d1536 0x18bc17a831b125d) (w 0x1c3454d83d30f3a 0x44a18ec31d0f36 0x208442b8e5b0b1e 0x1e6c50e4113920a))) (q (q (w 0x14247878506925f 0x29e23480a69537 0x17fa234c14b060d 0xc6c5064aa583a2) (w 0x4d409c87b2997b 0x7cc3844d758892 0x19c1834ded83e2 0x264400189929c37)) (q (w 0x2fce18a8bf29c83 0x91a76ac3fb0a49 0x7fc041897d050e 0x18b413c8dd49e17) (w 0x178c29c8ed49e1f 0x36c434683ae9dab 0x12d41fd8ed5194a 0x12d62f187310a72)))) (q (q (q (w 0x14920dcc07d0371 0x1bac54a4f218e06 0x3c8e0418cb6952b 0x149c29585790bd9) (w 0xf4c33d862e8af3 0x53c0a683aa9e4b 0x57c00e815a9e4f 0xaac1a68a34803b)) (q (w 0xd442de4a35839e 0x1bcc3838d368b7b 0x3cae2c484489e53 0x13bc02380211171) (w 0x3cb60ad816109ea 0x2b7a154c2a9189d 0x3ca56fc71d025a 0x3cbe27182db029a))) (q (q (w 0x18c2798c8311a75 0x3ae46594f338cca 0x3cd66fa8a029d73 0x281279bc4af1699) (w 0x72c19a4f399bea 0x3cf63cd89f89e77 0x3cfe21686e31875 0x3d060f781f30ca1)) (q (w 0x255e4ab872d0802 0x3d0e2f485e71339 0x150421b8d4315e1 0x2bc6200872d03ce) (w 0x1c343188d27170d 0xc6c4b64d278ce6 0x1a6c02f48fd91fa 0x7bc0078b6c80bf))))) (q (q (q (q (w 0x118c73f4b6d83e6 0x255e33589569cff 0x52c3d68ce30a55 0x338e29b84db0e62) (w 0x358a713c0ff1c4d 0x27ba6b1c1f303da 0x170466149ef9616 0x3d16208852e9987)) (q (w 0x17e27a3c4910821 0x7b41b745f98ba2 0x316417c41f383e6 0x42c79f436f927e) (w 0x3d262d985089e7f 0x36a7a5c5e51149 0x3d361f0847508d6 0xce41a4834f06dd))) (q (q (w 0x7c60f6800f03e2 0x2b7a0e5c1cb1b35 0x4243d8436f8b66 0x14d466a4adf81f6) (w 0x3d3e38e85069b37 0x3d4638785b30a0d 0x16142cd8c590a1d 0xb4c5c14c598e3a)) (q (w 0x3d4e2a585069707 0x2ef27a4c5491e91 0x37fc0b04bbd837e 0x1c746754dff82be) (w 0x3d56092850c99d7 0x318a7abc0f90f4d 0x1d7a31ec60d0c7a 0x39ba631c83114ce)))) (q (q (q (w 0x125c36d4e6f94ce 0x299c5848a189eb3 0x74419a4b0995d2 0x39be5748e6e866b) (w 0x3d6e15881bf0731 0x3d76306865b0919 0x3d7e07c81ff05d5 0x2aa452a8aa709d9)) (q (w 0x3d8618c8a3c954f 0x18027b1cacf048d 0x291a7b2c4ab0b2e 0x1ac21f4f67880e) (w 0x2e6e5cd8a3c9ed3 0x3dae01f8629043d 0x87a767c1c31d9d 0x640534f6d87a6))) (q (q (w 0x1ebc18e87c7043e 0x1d4c34882a50652 0x3cec1cc8efd072a 0x28dc39b8bc11cda) (w 0x2ba4418898705be 0x63c0c587bf11ba 0x7d4177882515a2 0x1e6c50f81cf068e)) (q (w 0xca648d89390206 0xfec4b78097043d 0x23dc2658b231422 0x39bc418888f1e76) (w 0x16e451f8c1f0692 0x2e2c19485bb0b5a 0x246c4c382df03ea 0xca62c2879b143e))))))) (q (q (q (q (q (q (w 0x14ac4a28495183d 0x24e409985ad0b72 0x136c0e78ecf02be 0x1c9404187db1716) (w 0x1cde5c58a3c8e4b 0x16ec51f83491cdd 0x1cdc3e3cecf1272 0x20c2c281f50e4a)) (q (w 0x246c19489f5130e 0x1c9651e879b143e 0x2e2c39bc5850f8d 0x27d44c3808303ea) (w 0x1f1e51e891b0652 0x4f44108dbd0c01 0x5840af8c0b01f2 0x223c18a89bd039e))) (q (q (w 0x1c9450887c70fb6 0x20c2c289e1146e 0x246c19489f5130e 0xca651e879b143e) (w 0x1c962838d171ed9 0x3dac33c8ec10a11 0x307e01f8db88f8f 0x1f1c6dcc3d31ae5)) (q (w 0x307c10f870f0e4a 0x3b3c6bb89388e4b 0x137427d879d137a 0x3b1227dc91b09be) (w 0x35de0e787c78692 0x13ec28580f51716 0x1e3c3398a3f1dfe 0x9dc13c89f50106)))) (q (q (q (w 0x87c10c872504ba 0x1c3c0fa8329183e 0x287c48d898705be 0x28b2194ca3d0f36) (w 0x86413d8cf91b22 0xb7c01d8501043e 0x14d4508879b143e 0x261c48d854b13ea)) (q (w 0x2e2e75d8a2c89f7 0x152c29a8a1119f2 0xf9c67e4c1f84f6 0x3b1c0bc888116de) (w 0x287c75d8a2d12c2 0x24e448d89f50106 0x27d404189bd1d9e 0x189c1ec819d1236))) (q (q (w 0x9e460f84fd1ed6 0x287c16f821904ee 0x13ec29a8a110f36 0x7d44de8ecf1272) (w 0x246c2a589f50106 0x18fc5c54179930e 0x342426e8b870d3a 0x19cc1ef870f0a1e)) (q (w 0x18fe39b8ede8c4f 0x27d40418a1f0c4e 0x28443cd81791236 0x7d44de84fb0a6a) (w 0x5fa0bcc9870a96 0x18fc287819d09ba 0x97413b8007007e 0x5e401b821b043e))))) (q (q (q (q (w 0x7d44de8ecf1272 0x14d450882df0e1e 0x246c2a589f50106 0xde18a84fb130e) (w 0xca20bcc6731221 0x34a201bca3d006e 0xe4419a417f9b72 0x3c54220421b895e)) (q (w 0x28f418d803684ef 0x17242528ba2806f 0xe4626d8d9a8653 0x28145cd8f61006d) (w 0x13ee3988ed4806f 0x14ac2b9849512c5 0x189e39684db1952 0x18fe038804f02bd))) (q (q (w 0x25f239bc14d1849 0x2a567c083159e 0x316a5c5c5b90b5a 0x1c746404b9b8c1a) (w 0x40c1a982ee983f 0x307e26f8c1e984b 0x206409e8e770565 0xa2440987c10f62)) (q (w 0x12c262dc399072a 0x320630085fb0902 0x32ea6cdc7e31a15 0x32b42fd4db98202) (w 0x664195819e9b7b 0xf2e22d83ca8657 0x71e1a781c70731 0x35ba5cdc1ff1735)))) (q (q (q (w 0x183c7994e778bc2 0xf547aa4ebb8e1a 0x3b1e09189389d83 0x3d2276fc5ad0a15) (w 0x47c2854eff8246 0x3b0a799c71d09be 0x3a41d6470b8e16 0x6fc69c4ec38076)) (q (w 0x2b5465d8c989a73 0x2f8c25584a51022 0x225c3a08d0f0c02 0x1f843f18a67106e) (w 0x1d5a64cc5930fb6 0x215c701873f1c86 0x22cc2c984ab094a 0xe5a701ca671552))) (q (q (w 0x20e46878e439bf6 0x32ec7018601112e 0x380e2c98a670e82 0x223c3008be31dc1) (w 0x4e43d887b31c06 0x2fdc5f38c65180e 0x31962c981cf1932 0x32667748c111025)) (q (w 0x380e22584530b7d 0x303233cc6791ac1 0xfec0054c0d8b96 0x11b44ce4c5f98be) (w 0x17fa6b0c5730926 0xdec5444ee19e46 0x34e27a4c34f1e47 0xac45de4f559072)))))) (q (q (q (q (q (w 0x3a2e3878e8a977b 0x20c7b0c31912ed 0x3db63c789a09ed7 0x2d0a7b7c0050261) (w 0x10344b54b438376 0x2fe62c98bf89ee3 0x2c7a7b9c315133d 0x24044c98f7589a2)) (q (w 0x2a34565853f0b26 0x1c242c0868e951b 0xf9c3f34acb8666 0xb7616e80f28fcf) (w 0x3a4294857b0e11 0x3bc38440e981ca 0x142c28685750c4e 0x1cb438c84db01d2))) (q (q (w 0x1cb47b346278c1e 0x3dde34e8e649ecf 0x358421b4f7992c6 0x189a6b0c3550802) (w 0x8d459a4f7b800e 0x34f42084b35881a 0x1c44104d3d9996 0x1c641f14f7d80f2)) (q (w 0x8461088bea9eff 0x26525f5c73119bd 0x2a7c2fe46078c0e 0x58254fc5d306f6) (w 0x8e03a80c90046 0x1c8c29a84db0a49 0xd9c6ff8c668193 0x1a7c73245258106)))) (q (q (q (w 0x337e5218ad498cf 0x181c0e08a9f1761 0x267c7b98f6d1312 0x3a0a303c4a30b0a) (w 0x1bc43818c7d0dfe 0xc2e2e9830a953f 0x33826ffcc5f0a4d 0x112c6bd4ce18132)) (q (w 0x3a0e058847a9af7 0x3d9a5f2c3b517c9 0x1aac3b84f678cc6 0x10a402583f88d57) (w 0x22e4276404b8842 0x10346924f818212 0x2441ff8f069a4b 0x137c08e850e9e0f))) (q (q (w 0x3dd27c1c71907a6 0x384c42b4f758b26 0x384e2e586af1482 0x263c29984db0609) (w 0xf9c2e08b4c9f0b 0x2b527c3c52b0a52 0xc6c4cf4f898b8e 0x17ec2c4855a9f17)) (q (w 0x29f4434889703f6 0x29b43ec87df0fc6 0x35ec1f14f8d8e7a 0x161468c85071f1f) (w 0x73c38784db0bf6 0x26542e08f731312 0x234a7c8cf8b1202 0x3e44469c88d14fa))))) (q (q (q (q (w 0x1e6c7b6873d0ed2 0x3e462e08f731312 0x1b6a725c12b1c95 0x31a42f686910936) (w 0x142c1d986070ae6 0x2d0c1518e4b0a1a 0x23a4471883914aa 0xdec4898a4d1246)) (q (w 0x3e4420a867d1f0a 0x3e2c48084db0b82 0x262439e870f0ed2 0x26643cd89951ee6) (w 0x81a7c8cf6d132e 0x2d1c3fb861b1732 0x224419f8ba914aa 0x2ac413786b1111e))) (q (q (w 0x1cf45358cab0bf6 0x642e9860d039e 0x266c62f898f0f9e 0x1e6c4ca8f6d127e) (w 0x3dcc4c48f8b1202 0xecc69b83e7132e 0x1c3c28585850a1a 0x3bc461420789b6)) (q (w 0x15d4504870907aa 0x1434285820708a6 0x2664391870f09b6 0x251469f80c90c22) (w 0x19f422040ef9f22 0xbc3038e031412 0x392c76d8d17007a 0x3e4469f894501de)))) (q (q (q (w 0x1d4c3878f8b09b6 0x3d82077c79b1eda 0x26644cb80ef0cb6 0x3b6c2b98d6e81df) (w 0x110423b802f0b7e 0x3e147258607063a 0x10546ce895107a6 0x3db43a987231f16)) (q (w 0xeb2103c6730f36 0x32469f894501ca 0xc767b5816084df 0x73c2fd88970fc6) (w 0x380a23bcf731312 0x170469f8a091c96 0x3e2c48080f508ee 0x1e6c4ca8f6d0ea6))) (q (q (w 0x16140778207131e 0x24fc79389449413 0x170446985fa9ed7 0x282428683df1ed6) (w 0x3db439e84db0b0a 0x1c3c7b98989039e 0x24043cd899501de 0x1e43f248d39f16)) (q (w 0x56c0b08269026a 0x1fd46448b431a76 0x23a402188390fc6 0xdec49187711c96) (w 0x170423b859b0b12 0x346449e826f01ea 0x3bc103898f11a6 0x136c49f899b1316))))))))) (q (q (q (q (q (q (q (q (w 0x26540e78f6d0e7a 0x26247c589010f36 0x25ec7c740ef9ee6 0x3e142068d43082a) (w 0x136c2838d190e46 0x11dc4c742078e1e 0x248c76d859b192e 0x136c68c82071c96)) (q (w 0x3db43b48f8b1202 0x3d4077879b132a 0x35844c742078b82 0x81c2c2850508ee) (w 0x26547c589010b82 0x3d407786690f36 0x26341bd8186840f 0x34fc4a28e4b0266))) (q (q (w 0x73c7b680f5040e 0x3e2c480879b132a 0x303a103cf731312 0x101c4ce85ad131a) (w 0x24040e78f6d0192 0x16147b989891f16 0x125435c89c684d3 0x9a42b9899d1a66)) (q (w 0x19a41038d370a16 0x1c8c3cd899501de 0x3182077c4db0e1e 0x347b742078ba6) (w 0x3be077899e84d3 0x3be0778535133d 0x11de38c83df18fd 0x14cc1e68e4b0a11)))) (q (q (q (w 0x3d4a24ac98f1f0a 0x166c4d045058e1e 0x161424a891d1246 0x268c2f289951e86) (w 0x121c681449581de 0x31a430d8b990306 0x1f8c52a8bd1112e 0x183432c87db0fbe)) (q (w 0x234c07a831c91a7 0x265c69283e71332 0xecc1ec8f2712d6 0x346449e85071c96) (w 0x266c4c5870f0a6a 0x3d0c0e78459127e 0x136c7c589010b0a 0x3dcc4c48589092a))) (q (q (w 0x17944ca859b1246 0x379a18ec0ef1346 0x324c3e2839906ee 0xc744cf4495839e) (w 0xc743c089a0863b 0x24f2077c0ef1346 0x136c29a8d1904de 0x7660ec860884df)) (q (w 0x1614077826f133d 0x331442b40ef927e 0x234e56b877e863b 0x1efc0878b310f11) (w 0x1e264478aa9112e 0x24761ea8f27192d 0xe601c847507c1 0x23aa4bdc1071ead))))) (q (q (q (q (w 0x50c42e48eb8b96 0x1bac65c498d828e 0x7246c646eb8dde 0x282601083c4938f) (w 0x2b5e09a81391c91 0x1eba598c1351b75 0x39325ccc37706e6 0x2b6a630c72f080a)) (q (w 0x13945994adb89ca 0x1ed618187b49667 0x8cc49d829f060d 0x232c207429f8e5e) (w 0x257c24b88cb802a 0x138c006871b0c1e 0x5a400a4c6989ca 0x18b423983e11973))) (q (q (w 0x1cbc07882f30c62 0x1bfc003871b0c1e 0x3c627284e309be 0x3c417f8c690c9d) (w 0x232a078c60f0e5e 0x193c1838497029a 0xcc43a7800d12be 0x183c16980f10e12)) (q (w 0x32e2272c71b0e5e 0x3684318862d08e6 0x13943da811f05ea 0x3c438483330e9e) (w 0x1c6c169860f0e5e 0x8cc676826281e3 0x3c4009871b0c1e 0x98c17a8d7e88e7)))) (q (q (q (w 0x1c6c16980e5053e 0x39630780f10026 0x84c316827f05f1 0x2eec503427f8e36) (w 0x39413f8e9a89cb 0x1cbc00980f108e6 0xcb2072c2d30c1e 0x114c17c826309ce)) (q (w 0x18b42078da10d3e 0x1c6c002821702ca 0x25c40f6805e81e3 0x8d407883ac865b) (w 0x193c326893b03de 0x394169860f0e5e 0x368463083aa81e3 0x84c13f8631007a))) (q (q (w 0x39438d82d30c1e 0xf84363862a807b 0xcc438484e7089e 0x8d44af8065060e) (w 0xb4c307872f18c2 0x9fe07880e50e36 0x9fc239c30f13b5 0x9fe01e826301ca)) (q (w 0x9fc10b86c70c59 0x9fe078871b0c1e 0x1941d68165081d 0x8cc361829f12be) (w 0x394169860f04fe 0x2db2078ce8101e2 0x1c6c676427f9ac6 0x258c4888010853f)))))) (q (q (q (q (q (w 0xc1c198870909ba 0xb4c325840f00ca 0x22c414f82630e36 0x1cbc078827f0c1e) (w 0x85c4ed429f8d72 0x1b141d54331846a 0xc3c198440f8c62 0xa7c3288235081e)) (q (w 0x9fc307871b01ca 0x103a14fc72f01e2 0x193411a83ad042e 0x39438d860f0c9e) (w 0x3c639780f104fe 0xa7c630816508e5 0x3c6072860f01e2 0x103c14fc21708e5))) (q (q (w 0x3a0438d860f01ca 0x1cbc2068e4c8663 0xf7435c800a881f 0xa7c31844738756) (w 0xf41318ba108e6 0x19443268f410466 0x39438d82d30e5e 0x183c078840f0662)) (q (w 0x2c5d086ce853f 0xeb410b863107ba 0x1c6c169872f007a 0x183c207833101ca) (w 0xf6078829f080e 0x240f681f31a81 0xcc414f8401007a 0x1c6c30780f1081e)))) (q (q (q (w 0x3965968dee807b 0xbe201ec6630079 0x3c638d821306c6 0x27d20f9cbbb130d) (w 0xa7e4f989e71776 0xcc63ae810f1265 0xd8e38c89630c55 0x11ce50080031419)) (q (w 0x3ca428385b904d1 0x16b413444e78e0e 0x192e26e850d0a0e 0x15c6269858d0ae1) (w 0x194618382d3063d 0xbc4b0870319a9 0x10f426586cd0146 0x1b0e2a5866b086e))) (q (q (w 0x319a0e3c2b1038d 0x2b52362c71907a6 0xe543af828908be 0x1b3e68787410732) (w 0x2b843aec3671041 0x39940f4805e8f6b 0x1c7449f41e98d36 0x34420f8c1f10692)) (q (w 0x1ca47a548cb8e32 0x17fc2c48d349223 0x13d2499cd130bf6 0x9ac3ac493b9f02) (w 0x32ca135c34d0726 0x13c249fca4d052a 0x16c44a3495f95d6 0x9c405345a78b4e))))) (q (q (q (q (w 0x9c60f68ec2814f 0x1a9a575c12d1c95 0x1c6477846a783a6 0x18ce38d863296db) (w 0x291a234c73108d1 0x151c7a84a478cc6 0x5e6386817898cf 0x10ba33cc54b0cf1)) (q (w 0x152c392442f8e1e 0x2ede32e8bb68e4b 0x32c2198c3530661 0x1abc2ed4c698d06) (w 0x1bd637a87608bb7 0xca23b0c1ef15e1 0xeec553432987d2 0x2bc632d8b9a954f))) (q (q (w 0x29225cdc2b117b1 0x3e41754a49837a 0x1e8e73587a285d7 0x2a6a442c45d1109) (w 0x95c1544a9b8e32 0xaa66998cd884af 0x32fa10dc1d10435 0x95c1574bd995d2)) (q (w 0xabe61986ce84af 0x2682367c11d1599 0x35924d0c9190216 0x13ac7368e6f0d22) (w 0x13ae1a48a670766 0x1d3c1af817b0701 0xd7e1e78f7682f7 0x33221c0c2db1af9)))) (q (q (q (w 0xecc0824c33869a 0x11242ea86aa820b 0x2cfa2eace551182 0x158c3ad48c184b6) (w 0x2bdc69d45638e7e 0x12ac70c4b3f9776 0x2cc352847a9963 0x340a68f448167)) (q (w 0xd4c542400d8e62 0x2a1608e8d4c8d4b 0x204265cc37b1695 0x218445f84d70772) (w 0x298c1d186ab0a32 0xf2c21243b994fa 0xc6c48c43cb884e 0x32fe18c89848d57))) (q (q (w 0x3db2664c65f1b9d 0x1b945f64cd9861e 0x7fc79f842d10e2 0x17cc49746e58216) (w 0x33b675a8aee97db 0x23aa681c5b31a3d 0x34463ec87e3112e 0x21c25f6cbed1475)) (q (w 0x68a3b9ce150ee6 0xc5451d4d358562 0x336451d4d3f9376 0x26840e78db699b3) (w 0xb7c5f68a1d1232 0x28ec18d8d3f19b2 0x28765f68a1d0b9a 0x104a5f6c10b1b6d))))))) (q (q (q (q (q (q (w 0x13744654d3f8cd6 0x98c73382d90e9e 0x25c439788b102d2 0x1c641af86c50c1e) (w 0x353678a84389a83 0xef26b0c8391c49 0x13d427784d309aa 0x134e2dd8958877b)) (q (w 0x13562c6859d0965 0x267a4acc0831495 0xd9a525c9a30f0a 0x370470a806f00aa) (w 0x1dcc5f840558212 0xa3c149805509de 0x204456a8cbb0f8a 0x172426881cf0892))) (q (q (w 0x223c6b440558b86 0x1cf4525406f9552 0x116c615888f174a 0x13440e7806f09da) (w 0x26444c98e41143a 0x32ec1bb87c480df 0x343c1b38adf1026 0x262c4cd88390fc6)) (q (w 0x1d0426884ef039e 0x264c7208991143a 0x310c2e58a4a851f 0x28740e7828f112e) (w 0xa3e4c889931c82 0x2acc1b38e8f1885 0xa3c46e88db0fc6 0x266c27780fb0212)))) (q (q (q (w 0x287426881cf1316 0x1bc4c889931c82 0x11246e0815a851f 0x1542e485c30a2a) (w 0x343c1b38c430e82 0x20e43f1888f11b6 0xa3c4388aa915f6 0x26447208a1d00de)) (q (w 0x264c0e7898b1336 0x56c6b8816080ab 0x1a54631839880df 0x1a22147c2ab069a) (w 0x24fa140c28108f2 0x202c41e44798b96 0x1a262028c768a2b 0x152337c66f1a09))) (q (q (w 0x30aa02ac4e90b26 0x2fdc7214773839e 0x20f65fb8dfa9017 0x31b403788431411) (w 0x2642504c36718aa 0x322a077c59301de 0xf6c2844ba587d2 0xae616082b897e3)) (q (w 0x2daa615c16d01e5 0x3db2631c1c10ba6 0x3be3cd899501de 0x1cf4631c37b18c5) (w 0x1e6c631899498ef 0x1cf40778f731312 0x2ea2645cf6d1346 0x35967748d0597ee))))) (q (q (q (q (w 0x35a6201809f1bad 0x2ec2645c7851915 0x26244c981cf17ea 0x1e6c4ca8c8b1ee6) (w 0x3dc5f78cba9ae3 0x14940b087411126 0x20e43f18a67168e 0x180444b888f1122)) (q (w 0x266c1f78419082e 0x26540e78f6d1316 0x20c7b989890f36 0x3d4402895887df) (w 0x264c6b884cf0a1a 0x1544c8870f039e 0x3db46458f731312 0xecc1f7879b132a))) (q (q (w 0x3dcc4c480551326 0x1e6c4ca8f6d1916 0x17d46838eaa87df 0x1544c8870f084e) (w 0x1f6453185851eda 0x20c0b087df17a2 0x26540e78c8b1326 0x195c7b989890f36)) (q (w 0x105c3348966882f 0x161428480f5082a 0x1544c883b307de 0x265464589931eda) (w 0x105e7b989890f36 0x320c39e85cb0771 0x11243c28e151346 0x265c4e283bf174a)))) (q (q (q (w 0x298c5e884171ae6 0x4ac0b087d90fbe 0x142449184cf01ea 0x16242cb859b0a0e) (w 0x266c04183ef0b0a 0xecc4c981cf1316 0x1544c8870f0472 0x3db46458f731312)) (q (w 0x14521dcc79b132a 0x28246888f8d00ee 0x1e144d185cb14e6 0x35cc4cc89970cb6) (w 0x73c4c5899b18c2 0x165c2c489930472 0x2bac07a85050e06 0x248c68f83b30a12))) (q (q (w 0x262402a89910b36 0x26547b68c8b1ee6 0x16141dc898f0f36 0x1304745899c877f) (w 0x10f447686070922 0x2644035807d0882 0x322c7b9898900aa 0x19f43cd89951eda)) (q (w 0x14143928d9e87df 0x35cc01886b4882f 0x210c1e444198e06 0x31b40148e1514da) (w 0x1f8c1b3816102be 0x1cf42e585fb112e 0xefc1f787851346 0x1541dc898f0cfa)))))) (q (q (q (q (q (w 0x26240e78f6d1316 0x264c3cd89951ee6 0xee67b083b31916 0x122463482d118b9) (w 0xcfc1bc8137111e 0x2dac66e85fb1216 0x73c655828f181a 0x122a168c5cb0e7a)) (q (w 0x29f47748e2d1c56 0x223441c8a6714c6 0xefe39e8897111e 0x122c56a881f11d1) (w 0x172c77d85fe8793 0xaac54c8e2c884f 0x2bdc77444c1869a 0x38741e48a4d0a1b))) (q (q (w 0x16241df84271022 0x29b44c5899b05a2 0x73c39e84c10b96 0x3dcc4c4879b132a) (w 0x2bdc23c42d19eda 0x2acc47543bf9dd2 0x2672213c82f106e 0x3d42858d370b5a)) (q (w 0x2ea4410807702c2 0x34441b384271912 0x13641df83c908fa 0x130416884cf09ae) (w 0x172c53689c71246 0x73c4c5899b0e7a 0x1544c8870f1326 0x3dcc4c4831912ee)))) (q (q (q (w 0x3db43cd89951916 0x7e451a45259496 0x12ac56a8e1303f3 0x3c640e7865d169a) (w 0x1c965b484d70b96 0xf4c69487dd082d 0x2da42678725131e 0x73c1df898b1336)) (q (w 0x37f4526837514c6 0x32cc3568cff1332 0x29f439e89930b96 0x265c33987851346) (w 0x25dc02a89910a4a 0x322c7b989890632 0x1c963cd89951eda 0x19e41e98607082d))) (q (q (w 0x33fc39283e712ce 0x172c53e8cb30d5a 0x265c33987851346 0x25dc02a89910a4a) (w 0x3db47b989890632 0x322c4c9879b132a 0x266435c8cfe882f 0x13744c78011176e)) (q (w 0x142c1e983d91186 0x248c2848019150a 0x314407a8c8d0b0a 0xd9c0af81610bf6) (w 0x105c3ec8847111a 0x172c1dc81cf1316 0x14944cb87851346 0x25dc02a89910e1e))))) (q (q (q (q (w 0x3db47b989890632 0x322c4c9879b132a 0x263c1e983ee8773 0x14944cb83b90106) (w 0xc644bb80551322 0x26547b989891eda 0x240202acc8b0f36 0x2c8a02ac0550636)) (q (w 0x328a1dcc5cd153a 0xefc6448027044e 0x43fe81cf00de 0x215c6808f7d1ec2) (w 0x17fc25284491022 0x202447f8ab318f6 0x16242cb88390fc6 0x32ac47488e511ce))) (q (q (w 0x19a44b086ad1b46 0x1c7c4d1873d0b96 0x3db44c5899b1326 0x265448081cf131e) (w 0x18dc7b989890f36 0x19a453e8eb8804f 0x26540e78c43111a 0x26447b989890f36)) (q (w 0x15429a85d31eda 0x268c3cd89951202 0x2d32013c71f004e 0xf24113c4a507d2) (w 0x130453684d707df 0x1cf42e582d1077e 0x73c7b6898b1336 0x3dcc4c4879b132a)))) (q (q (q (w 0x25dc4e28bb10106 0x264c4cb89010632 0x26540e78b6a85a3 0x3bc7b989890f36) (w 0x26542e98f6d0e7a 0xdec3c289a30f36 0x1e144d18f731312 0x263c013860f05a2)) (q (w 0x318a013c7bb1202 0x31944bb40ef8b26 0x135c48542d18632 0x17d45d344178b86) (w 0x38543d98f7d1176 0x26546c88f6089af 0x1eec4c789010f36 0xb42013c0271332))) (q (q (w 0x24044c7898b1336 0x26243cd89950f76 0x264c29a89911ee6 0x9e7b68055004e) (w 0x15401384151519 0x267c7b6879b132a 0x101c2f18d8a804f 0xb4639e80ee80ab)) (q (w 0x862292c2a51751 0xf3c4a4868b1cd2 0x37022fac6750b6a 0x3df40b0815f0272) (w 0x181e5f3844910ae 0x181a33cc4a50bfd 0x181e5f18cb1198a 0xee2049c1210125)))))))) (q (q (q (q (q (q (q (w 0xa34320412187ce 0x741f94641850e 0x1eee44d8c4e8e4b 0x297409d8c7b0e49) (w 0x181a392c5cd037a 0x162447c4607837a 0x1ff67908c7c8fbb 0x28e20ecc5b303b1)) (q (w 0x171443548058932 0xa428a481f8e86 0x6f42e68ee08053 0x100429c87fc8a2b) (w 0xa4463447fd8e5a 0x21ae05480d49087 0x306a461c5e91805 0x3492476c7191ef2))) (q (q (w 0x287450149018292 0xc3c0134923941e 0x259e0958a809293 0x349a0f2c10b03c9) (w 0xf4c69486b50076 0x2124bbc54b0cfa 0x42c53740858d92 0x26262e98bfa8d93)) (q (w 0x361a4c5c5cb17f1 0xd441a0829500a2 0x337407f811116d6 0x2fd439e8c0d1b0a) (w 0x164c26885cb1316 0x337436f8b6a80a3 0x27bc612498b8b96 0x179c5828adc931f)))) (q (q (q (w 0x11941e349918e96 0x1d547688508878f 0x179c6b749938b0a 0x167c58849958e52) (w 0x16c4566499786a6 0x266e01884389333 0x9a4cec3ff086d 0x100434643098612)) (q (w 0xeb421b499f8cd6 0x268e0a7814d1e4e 0x5345058e7718bd 0x26624e2c7310a72) (w 0x1c6463f49998a8a 0x8c405f82a093df 0xa86689880c8463 0xb9a504c5971bed))) (q (q (w 0x23943df88ff1d4e 0xe2251ccda311d2 0x3ba464c8ad5094a 0xcec52f4a4b839e) (w 0x32c45c48a4b14bf 0x2ba441b88971ca6 0x5843ed87e10fc6 0x292e04181cf0216)) (q (w 0x394c5188ee91029 0x2ba453e88370baa 0x1f643f08d110956 0x73c0b083890fb6) (w 0x23221c4c5cb0106 0x1752464cee91ce2 0x109c53e8ab31a26 0x1ecc464882f106e))))) (q (q (q (q (w 0xe2408380f90f62 0x14d450785cb1176 0x28cc4ee8a4b1406 0x14fc66b4a31839e) (w 0x350463089230756 0xcb619686650c1e 0x323c1c4840f141d 0x16b42858a8501ea)) (q (w 0x24dc501836309ba 0x20c5188ecf1496 0x277435c86ad0c6e 0x7d438f8a3f1466) (w 0x18b401f832d13e6 0x25843638b870e1a 0xf401386650c1e 0xc6c48c8319130a))) (q (q (w 0x18b46fa8036865b 0xf4013871f1463 0x292e38686650c1e 0x1562537cb330029) (w 0xf7c1eb800b1742 0x1a741318a6f0756 0x1c343908a4b0d3e 0x258435c88b10be6)) (q (w 0x37840a886650c1e 0x24aa1ebc03d004e 0x7d401b819d1472 0x1a44316842b1e1e) (w 0x1cec2c08b5b1226 0x13f427c89631196 0x15641f383710a02 0x103c67e8065060e)))) (q (q (q (w 0x1c841eb823518c2 0x1c7c35685f30e1a 0x258418c83490d72 0x37840a886650c1e) (w 0x67601e8027039e 0x137453e8da313ed 0x1d3c401870911a2 0x2c131873d1742)) (q (w 0x5e4348869f006e 0x67467c8ebb1a4e 0x1c7c356870d0e42 0x258418c86b91162) (w 0x9c6f086650c1e 0x1a7c5184179807a 0x1c7c0bc82d904c6 0x1c34332860f1162))) (q (q (w 0x5e601e80271bc2 0x5e44a9853504fd 0x9c33287211bc2 0x37d448d4179807a) (w 0x2c94013854f033b 0x246c5af8da284ff 0x19944b086ad0636 0x9c1a4860f0e3e)) (q (w 0x9a1ebc593007a 0xf438f84f9833a 0x13f6196860f02f2 0x13f42a18df51421) (w 0x1c7c0bc827f07ae 0xf4013832d0c1e 0x9fe01e84f882f3 0x1d642ff847f195d)))))) (q (q (q (q (q (w 0x165c5338ab3185a 0x238c47383a50b12 0x368c2e58a39181a 0x3d476243d78e7a) (w 0x3b3c49585ad0a16 0xd8c4f384dd0106 0x7d44fb897f07a6 0x1a3a27cc1cf0c5a)) (q (w 0x259429484fd8af6 0x3c9c64782db09c6 0xdc1eb84f9081e 0x99413f8de1039e) (w 0x7b40fa803f04ba 0x1b1c5c3862d1baa 0xd240bc83190636 0x1c8438f86b9065a))) (q (q (w 0xf4013870d0c26 0x199430789610d5a 0x17ec737888e82f3 0x5e63c7817883db) (w 0x323c16d84e312c9 0x9fe332860f081e 0x26b42688d1b1b45 0x974227868f04fe)) (q (w 0x37541d9803f07c2 0x1c343638b870c5a 0x26f433289610d5a 0x164c01e860f0e3e) (w 0xc544d5878f1376 0xf5e0d88422865b 0x66c055833304c5 0x38cc6938501033e)))) (q (q (q (w 0x2d7421543338e1a 0x23bc1eb83330672 0x2acc4928cd10b5a 0x239c42587e314ce) (w 0x368c2e588e911c6 0x1c343908535135a 0x13744bc89430d5a 0x19944b086b911da)) (q (w 0x1e3c4dd873d004e 0xcce307871f137a 0x23bc1eb8c310755 0x249466885ad150a) (w 0x239c42587e31566 0x250c6d185cb11d2 0x189c64743d78e7a 0xf7c1eb8b19081e))) (q (q (w 0x1b345c3862d1e1e 0x240c4dd83330d8e 0xcb418d878f11da 0x1ab401387211352) (w 0x1c7c4de86b91162 0x1c3401e80851286 0x183c4b0831912f2 0x21618a81790cca)) (q (w 0x1384196c3030a55 0x1c8429f8d970802 0xf5e0858a788667 0xf5c4d584dd12ed) (w 0x26b46d188e31552 0x240c4dd8c1b0666 0x21418d878f06be 0xc5435c89bd0632))))) (q (q (q (q (w 0xf4013870d0e3e 0x199430789610d5a 0xf74005408582f2 0xcce370880282f3) (w 0x236c31682e90d22 0x21c457d81f50f7e 0x42c26884f112be 0xc50343d78692)) (q (w 0x108e1a48b3e87bb 0x243c503842b943e 0xc6c2a38535135e 0x1c7c18a803d004e) (w 0x13e63c7892f0c1e 0xbbc739854309c9 0x237446887bf14fa 0x27e41a4873d1006))) (q (q (w 0x139601389af143e 0x2a2c48d810b1409 0x200c4688a6314fa 0xb9c17786e10dce) (w 0x376448d45478692 0x29f43f0829f1776 0x7ca14fc81d104a 0x151c40e829f14fa)) (q (w 0xa7e39e83b683e7 0x7ce0f9890d1422 0x9a2a3cb0b1005 0x374c4d641f383e6) (w 0x240c4d589a9137a 0x14ec01381f312f2 0x7d427285510aaa 0x1c8467c8ebb0d22)))) (q (q (q (w 0x199438f8315007a 0x13e43c7892f0c1e 0x13b42688a0683e7 0x235c4878abf0a86) (w 0x13961a4879316a6 0xf5c29dc31b121d 0x27e4332870d140e 0x13e43cd89af0c1e)) (q (w 0x24bc0f983b3062a 0xf5e01e80270f1e 0x18b46d0869f0655 0x9cc5e58f4c8a87) (w 0x6c42a18d83007e 0x1f6c79d816111e2 0xe44ea80831062 0x14fc4878e7313d2))) (q (q (w 0x16141eb831b081e 0xd24198892d09ca 0x26044d78a1f13f2 0x13e40f983b30f36) (w 0xf401386650e1a 0x24bc307871f062a 0x13f465440398f1e 0x18b401f827f1e4e)) (q (w 0x1c3412e869f170e 0x7ce307871f0cca 0x1a7416c8ba11b4d 0x3d9c0f98dd504c6) (w 0x1994458803d0e42 0x1e6c4ad878f0c1e 0x281a01cc70d0072 0x287c1a48039167e))))))) (w 0xc6c3cd890f135e 0xc5438f878f125e 0x21401e80270c1e 0x398632))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(5,119860593524869),(6,69521425950599287018160275),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,1261025489527685125),(17,693328631907169929454030012421),(18,9887797135016103903245),(19,1474612),(20,2150158272584468679683760567369749),(22,515044718053547161499015979150),(25,564563529583925776382690467982),(27,139649050722388),(28,16711999717),(30,15504023733),(37,6653437518339196800118881595760708),(38,10551960982613844508679),(40,2576175536713696768907899732140064),(42,1040455223410811033),(47,139103724937380),(52,609136323133350497794323972231),(55,1012719580152844817852717539348),(67,178283314408939000453610389508),(70,8560262138234951311495),(73,65287897924442826694860933),(75,65289853509024612403519621),(83,1207024624592855044),(89,8117504253867792375965),(91,945862059296734858826667008094),(97,13134568225872583925796),(100,1121518367436087494),(102,1121523314164293729),(104,467994533489602041545992814728),(105,1540282755714834454),(113,8412530502476195242009),(114,97020134275630486685777945),(116,4990076945549871644891738849583251),(119,4686036011752366972993),(120,9335083925129450070164),(128,14942159953224739758086),(130,8560226109437931724809),(137,20771337599837721755763337266649415684),(138,257515709381282286892631638024),(139,2576128490155799620174094575067180),(144,7342241041083630362646),(147,8449599694788474871961),(159,9335079439123485098071),(169,954878033323925636),(178,8560320698774204096645),(179,9039904516195933970589),(180,1108012517094449353),(184,262466865186185465618499870747),(185,139650863194285),(188,1031444175261311109),(189,8080543201828881580189),(191,4706086069875033720009534223843460),(193,99135754586070623149301765),(195,19647332235236435579551764),(201,14905446628856040898589),(206,76772397918730644395302936),(209,257511175503540295367743766536),(220,1261030437330010129),(227,11806479192864413949969),(229,10330469437794794242065),(236,68010268680586249578455185),(241,15089819494550180372486),(242,4612122914324513988633),(243,1040449724912705683),(244,76473561142190688398115016),(245,1040449725517078681),(246,309514329740872973494287368224),(248,959356339216719933),(252,2535558721303479567159450054754309),(253,89464348029149190027550728),(256,2109620683221846651329439890481184),(258,7221231096757792477544315527307269),(259,1585336894333091865),(260,10773389486384832880644),(264,8449626716386238996613),(268,810742502202318980),(269,29319845655362830996938769),(270,1026915284316102788),(271,1026919682362613892),(275,257520848090864494397089906696),(277,9335092931777203462169),(280,8781505959783715446919),(283,1035923583082487942),(285,9150584978438899777668),(288,262470492369517729969126883367),(292,1022421580360491158),(297,1107983374934859815),(299,17614096561584327188257083269163991089),(300,307041168527758110209454997532),(305,102266259734690),(307,96725429056282854917668884),(308,810733705035423879),(309,114859759342613973703311405),(311,9187478468785342161058),(312,896314743211597958),(315,70125741290952663082532997),(320,138554371768461),(327,37782658519626953905217568),(331,314465182133603519358027694100),(332,1035925232349929606),(335,4686036004053637832729),(336,3925099952609621029030692009547774545323360284),(339,1387177408666705956),(340,40878426359450087458611458900663386260),(342,1139536613296603300),(343,517282369375186869726752533728843304239136),(347,106115355779234),(348,102266460979345),(351,29319919473846178935898120),(356,16980574334),(360,572025878663045185),(366,7748474768760792842387),(369,8782540869556344792471200375939080),(370,1866130252360779871084523250941964),(373,3209972179399069605907),(386,972895731106521223),(388,1581108),(389,1720444884026662977),(398,8032705744873831689100366080131104),(401,1720444882952626235),(403,1135025313731870844),(404,3579060206902842753046),(405,5111711971772587458231506138464396),(406,9076770979996205891751),(407,9372062935482716618805),(408,68725181423645),(409,14020088505350670950451),(410,11806353092076122742801),(417,1711436584052023325),(426,1040453574143418569),(429,1139514621721690274),(430,1139514621251829917),(431,1099005318041018569),(433,71335183677961896652873934),(435,10330568516987066195975),(436,1135012671898681519),(437,1135012671898681500),(439,1013428127954018461),(446,210015244501051),(448,986374640124461203),(449,106115691282594),(451,140200551743650),(452,11601895931596634296547854196420007458033599979540),(455,9408947493957323702462),(456,1121514519011033236),(464,80273342496835),(467,1540300898059345987),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,124804368744580),(475,38388007008281436214435865),(476,3579082729298825060374),(478,841831266642862133021270769670),(479,314474552489409746190603722784),(480,9335151509363181977757),(482,11953868503918762827780),(483,4021840607618468773892),(484,1416267478904332752224912299665488697293635616),(485,6653432566578965862610439078215684),(494,1139533865389129813),(496,954875284611965060),(497,1026932878649892996),(498,1026937276964839556),(503,6378301690251418304065858527488477057459703802829566569086984),(505,262474421489161483201370275844),(507,56826565865771390820551685318968942596),(508,12027736550504854511622),(516,8191327264457945718919),(517,567642167764628043597491691458048284762148),(519,1044962122311327879),(520,1035941177416278150),(521,1035945575865442438),(523,3579082731498989207584),(524,4706086068968265568331064403099785),(529,4686035992508765741081),(531,11843381705806361255968),(533,628941244414990010707272441881),(534,30528992889953937791459348),(535,75264155657681749908463764),(546,1513259508011958288),(548,15053020595190753755202),(550,923326993851793540),(552,932334193106534532),(554,986377388634980484),(555,65894242622850078675615876),(560,1445673074249859080),(564,968378385436033177),(568,9335083938325132976273),(569,139104865665236),(571,8449599695888791535749),(572,14093884498192760496175),(579,871608923411475773052359835680),(581,519972560299795235629690440237428496515116),(582,886471457437845056170932953120),(586,435582200996410978102041023924234304749593),(592,16979918888),(601,262472305868950137102397882384),(602,8560302678328783478946),(608,37783433323410446352719904),(617,9335020892328060952733),(618,2535563672762438451610998977085456),(619,37364062443766697590314098054029955729333051080708),(627,4949442797770842810075605229568135),(629,8458339278116590225033410459901973),(637,1013428127752904905),(642,9187469457737461080260),(644,990910679573102740),(646,14130777953351474946080),(648,9261364524272049627284),(650,29319661219451688064327702),(653,73752592523266994969583764),(657,122608969900183),(658,119687567144357779625836585),(659,999917878962077846),(662,1013428127551529110),(669,136904230830104),(675,11400650854583381794869),(683,119307279974472),(685,63473212966837899587181743815665393708),(689,1711436584253612092),(692,1531276106215890964),(693,9408956488511255027847),(694,136903425753172),(696,15385147559110341468186),(699,9002997515050206584980),(700,628947897159993720095716720790),(703,314465182133603519358027825172),(721,2150173130585465956269840052797468),(723,1117016417478811854),(724,1117016417478754461),(727,89466672318906876014436360),(730,125907840344228),(731,1139547059999383758),(734,11363757328498919055401),(746,8276168942867201505423600160178242),(747,188022595969049),(749,38387232159456451411697686),(757,89466672481051857104838697),(759,15385147564608570695757),(762,628943061641223229214865916057),(764,1585320401323032655),(771,871594416375427377095636434969),(776,15436906723),(779,7221409360123449572328093277298720),(783,8523368657784785150088),(791,1062977070777794724),(793,8707894651364685815941),(794,1071984270166614182),(797,314474552969101674194794111049),(798,886461786031288140784654999584),(799,10330505465492771381255),(800,13208337187766832341039),(802,1724914395572043808),(803,255046176679795866753950859272),(804,9335025395928627650713),(805,604180935829842289425464361095),(808,614092615507860416647996309654),(809,1148545463832068262),(810,51178016225478991900676069276831260692),(819,1040457422299799716),(823,9187518998432739565764),(824,49183545467200383874201322732220628996),(828,12986944728737727979552),(834,136354073288905),(835,107),(836,70126220906302428157190279),(837,76775349870719781553152165),(838,8560262142083443769477),(843,1639370194458083372),(844,1639378441399271468),(850,11363757328498918924313),(851,8117414155484079988869),(853,138555176222744),(858,8560320698775009566884),(865,41376907132847162643800009874454134881),(866,1040457422299799725),(868,28413151353713248545480726),(871,66498890031623881197068435),(882,3726625148993387438105),(884,1878068121400131634),(885,1148552610657673382),(890,9335183032362355490978),(893,66498963579883003948712076),(896,138001461330070),(901,16980549732),(907,134702322122836),(914,6937277362911205783909408464011289),(923,1144032512986611838),(928,1711436584052072507),(934,1148555905367113890),(936,7969952822025031950489),(942,8052809885368284702762095066890244),(944,574474001627545014367587459225),(945,122608030015634),(946,1040455223679312073),(953,106390084249001693230407705),(955,38387232159450403762200638),(959,9408965508355497230498),(963,9261364524271848161428),(964,13023838211936069525533),(969,1711437685778513980),(977,14648255077280830267396),(978,67128589915620850930703460413957505056),(979,1769950938648330244),(980,3514711),(981,572025878662783005),(982,122060220833945),(983,1751958533056086060),(984,1823994134176776196),(985,1842008532686258180),(986,8052809885368284702762095335383058),(987,89464237222577360865640473),(988,945888953394594157173219557438),(989,517285692445210994337682371364177278681104),(990,1107989973079081107),(991,3547445),(992,1769972931565568044),(993,9224480056518695886995),(994,11806353092076257017881),(995,309504656821430825442531770376),(996,3318029),(997,24483625863555102978187268),(999,604183655912936430039030988932),(1000,3481873),(1001,1139537711398584407),(1002,207993875794555023565875363844),(1003,9076798001594171441302),(1006,20771439044079435365527062735395242030),(1008,3514649),(1009,3547417),(1010,214020291254243630300654520572190951057104303491694596),(1011,1148538315932352583),(1012,3350811),(1014,139654687866976),(1015,3547421),(1016,3383583),(1018,3547423),(1019,3252517),(1021,3252519),(1022,71939646596775861007605961),(1025,14020088513050138124341),(1026,126457260597391),(1028,3547433),(1029,435607954788799593032101026912852355842073),(1030,2515281262251981731506388558430236),(1031,15790975927630359339028),(1032,14942340130748496445506),(1033,1819512527466643500),(1034,1842030525603495980),(1035,32038674262801896899411984),(1037,1531274456948449348),(1039,945824577172375984732845383724),(1040,1787965337157812228),(1043,257520848017045989606123896840),(1044,1860056472475123774),(1045,38387453479834795660148768),(1046,80273342496875),(1052,3547457),(1053,3252549),(1054,46525129998359798981596954183455735833),(1055,3318085),(1056,3318097),(1057,4095636594410358407207),(1061,37783433305411991298613273),(1062,8449599696438547423365),(1063,3514697),(1065,3318109),(1066,89464348029142593159110694),(1067,14610298737421724516418),(1068,1026900988382969956),(1069,900800198816596040),(1070,954843394345042004),(1072,8376949633909195151592244694401028),(1073,864771401797632064),(1075,13134545706772720951337),(1076,3481897),(1077,62870636581019528467644549),(1079,314466089898014508338584485908),(1081,9002984003701568995476),(1083,37782916796576829731733536),(1085,107598124629397786098835497),(1087,1134987379439861884),(1088,1143994578694602878),(1089,8707908163811694452869),(1090,2515281262251981731508037960089628),(1091,963850593599782998),(1093,1035908187637710950),(1097,11806479192864883712025),(1098,684627416702812184),(1101,14021056788617746849869),(1102,1607853794636169276),(1103,3481957),(1106,9076811516241478590614),(1108,3449191),(1109,3481959),(1112,127558852821167),(1116,32039670540121858879045636),(1117,3468379739159299039239),(1118,1008886589873487968),(1120,1135012671898640540),(1121,1148554259388358860),(1122,572010483352567861),(1123,572024229395562561),(1124,1000352270494106844472881258528),(1125,75566940564456010818404530),(1126,107598382910851808959569961),(1127,126034354072493372836585513),(1129,9408965499556988289186),(1130,1040455222470844551),(1135,3137877),(1136,1134992872366907445),(1141,124834577955048838641868832),(1148,274854729019115366590001463342),(1149,339227006414595908330892869664),(1150,1335320),(1151,3449175),(1152,8523368657784918974599),(1154,548888),(1155,51177427936563469212387987540404125700),(1156,29319919527907518889558048),(1157,29319919527919614859722784),(1160,1148541614467752086),(1161,4612235510912603635741),(1162,1873567272162484289),(1166,8523364153085176357026),(1167,9335083944373252595860),(1168,572025877857476637),(1169,138552828133500),(1171,8449581680390435315848),(1172,1031448024021803144),(1175,138555176222816),(1176,12618144960200697258009),(1177,479138343962291102634094280808997119688736),(1181,6896281736338326593711902633959430),(1182,1121517267924459668),(1183,1720444885033271343),(1184,1932159145617375264),(1186,1121518367436087446),(1187,136354073264332),(1188,2039860),(1189,887298197302730884),(1190,186922681524277),(1191,136349710737540),(1192,1031445275377049801),(1194,1031441426146336915),(1195,127007083225174),(1196,240188780772654411993527296020),(1198,1477236208014221353),(1200,9187550532977523703905),(1201,1031444175731146949),(1203,73752444949314405024374917),(1204,139654620258367),(1205,972895731307823239),(1207,1031442526463713481),(1209,175926222905361),(1213,14499438108649850052614),(1214,89464237222577360865640456),(1220,38386973855492675073212436),(1221,38386973855493774584840214),(1222,954847243776589908),(1223,38388006895661207014055961),(1224,5172559208745083154613084496306308),(1225,484597983971822278312617357274787212599337),(1226,1148538315999994006),(1227,11400650854581838192669),(1228,1013427027905683604),(1229,65289669010057028514914437),(1230,70125667467950870096281735),(1231,8523368657784785150085),(1232,9297969744653746610197),(1233,574469468155712448458019496068),(1235,1139547059999326365),(1243,29319919527907518755242016),(1248,126035128867289459990429732),(1250,8302003219252859125907),(1251,4612235510914549817373),(1252,27808430103891370167140360),(1254,17114792060),(1256,12987079838376621506589),(1258,15384967400829514850324),(1259,4612100396326377136148),(1261,136349240836228),(1263,2150190453584585897409895756611588),(1265,1720444883154198590),(1271,8449599695888791928980),(1284,2576175538225075449395465035399212),(1285,118761685827731),(1292,11363649245956354228265),(1294,138546787311701),(1306,2535558721303479567159450793091080),(1312,12618036868861838114889),(1313,12618036870511105556559),(1314,626473226892776360596723966005),(1315,1108012517295775942),(1316,436896997979660308),(1318,1720444885033271358),(1319,107598198429891477224464425),(1320,114860497212369227316109380),(1321,1720444882952806462),(1322,3416421),(1323,28412966809682178847457300),(1324,28412966809682178847457288),(1325,136353871487108),(1326,1540284404713701401),(1327,11363577191111498047513),(1328,9408879927867479834831),(1329,3383639),(1330,4685909891720206098454),(1331,3416445),(1332,19647332235247982129446932),(1333,37783433354953239219109920),(1334,37783433323428041827393568),(1336,262473514794756239832910438404),(1337,3468379716618840866835),(1338,1540282755446104086),(1339,14056914437307206746182),(1340,12544348973408069525524),(1341,314470321470415540720478142508),(1342,3383679),(1343,4686035995259021303868),(1345,7969952822025367494789),(1346,9003002018649833971859),(1347,3468379734762661847065),(1348,38388006873149807692054560),(1351,977386677893398592),(1352,119307279958088),(1353,119302649348120),(1354,1103503968993730758),(1355,8560302678878136598664),(1357,4706086071084070274140598082797721),(1359,626467786099326739774585774268),(1360,1724931989905735712),(1361,3449141),(1362,12986944728737795022865),(1363,126034354072506568654004260),(1364,3416405),(1365,29319919527918515348176916),(1366,1139529467276009619),(1367,73753182891143743537709225),(1368,37783433305411993916112928),(1369,3514721),(1370,2892097),(1371,1445708813008764960),(1372,1544788004811014176),(1373,15348127970173423058976),(1374,8523368657784919367830),(1376,1866192158128120523177374324523020),(1377,115465033918161135642271766),(1378,1139528917520589001),(1379,2810177),(1380,99135643833552435346219033),(1381,628949711360505988119847649435),(1383,250085952787394322802864758806),(1384,3514653),(1385,16980549716),(1386,262470492037476332793191841836),(1387,262463238002884740209696759812),(1388,16980549684),(1389,74357940935342691024519315),(1390,7933005284632488460420),(1391,14942245541958624911366),(1392,10330361346456203501573),(1393,9335025395928627650708),(1394,62870636653085369849487502),(1395,574473094970082794893887996036),(1396,3416373),(1398,76473118312215738227761288),(1399,25692699239112873404039188),(1400,31133566403653505653219348),(1401,7969952819276588228755),(1402,1071984270166769830),(1403,3137857),(1404,1724914395571945504),(1405,3514709),(1406,3383655),(1407,1585320401323122720),(1408,1531270607113969684),(1409,1607802660835196936),(1411,15237582613719651172374),(1412,126035128835757662777286697),(1414,124830151204883445431672919),(1415,9076843046387410083975),(1417,37783433282875301464145940),(1418,136902620446792),(1419,7969952819276588228756),(1420,136903559659584),(1421,1071984268623085677),(1422,1878069769794920477),(1423,436899747228958745),(1424,572017632325673008),(1425,1585320401323089985),(1426,136903425425432),(1427,3137879),(1428,38388006895683750760792096),(1429,1144052852139499615),(1430,2629929),(1431,4685909893919564873760),(1432,1787965337627713540),(1434,127008962699399),(1435,8560262140434176311432),(1436,8560262144832491298952),(1437,2398355975300804935697),(1438,3449113),(1439,4686035992508765798425),(1440,9187550532426694041801),(1441,1441221704109391897),(1442,1441221706257014832),(1443,3449161),(1444,257520848090832965900827885576),(1445,38387896201692564689485856),(1446,257520848090832965900962103304),(1447,136899398729752),(1448,124809201172684),(1449,4612100396326712680473),(1450,63477776521383864298703544457057632288),(1451,314473645684265489936201023517),(1452,3449129),(1453,37783433354935644885319712),(1456,1950076232515354632),(1457,37783433305410893599178784),(1458,250079908047615781915729231880),(1459,13134635782615975370788),(1460,12618144956902162448454),(1461,38387896215219308503482400),(1462,8449599694789079015577),(1463,436896997308571656),(1464,3579060203604106616857),(1465,1531277205727518788),(1466,2695465),(1467,15385147558008749203476),(1468,172884213733421723996520405304915589038133),(1469,136903425425472),(1470,1116971876787560489),(1471,626471413061253001856599474333),(1472,12544240884268099321929),(1473,9408965511654300860597),(1474,34714633589413080599290772618992969846256446783492),(1475,9187541525778134745284),(1476,12987079838376621940768),(1477,995412629462950021),(1478,136349642924065),(1479,38386604835034561826332697),(1480,1531274456545517588),(1481,136902083592256),(1482,38386973855486076594102292),(1483,38387195193896964582613017),(1484,1751958533525987372),(1485,2398355975300804952081),(1486,10330613552982870114321),(1487,1873533183275270176),(1489,29319919505397767626555414),(1491,257515709381291294091886379016),(1492,1783483730447679532),(1493,38386973864499874327928857),(1494,102770058275970783923052564),(1495,1720444885033402430),(1497,37783433354950489835978772),(1498,2720990398430949246601245379840721467725783048),(1500,70125556787483129102409863),(1501,1720444885033214017),(1502,4686035992508765642769),(1503,15385147560759206117436),(1504,16711139452),(1505,1261083214357930004),(1506,1139538264443338916),(1507,2629913),(1508,2531609),(1510,15384967400829044949012),(1511,11363577184513824161817),(1513,1720444885033214014),(1514,71333560125763489279221905),(1515,1013429776953188485),(1516,69288118900976797830923147639467089926),(1517,1265564827779727392),(1518,29319845686869884097691656),(1519,864776896871931929),(1520,1720444882952634419),(1521,1585320401255964704),(1522,12544222866021097775177),(1523,1261054627055607827),(1524,106389051217826614702506001),(1525,999917878962176153),(1526,3468379745757778149401),(1527,8215069157966257656968425051930630),(1528,8117540287063461625989),(1529,1581096),(1531,119996218156275477900427289),(1534,51177428023221085793878941840464576518),(1535,1261089815119011865),(1536,9002984002601855197205),(1538,180758892994059742028757147670),(1539,10330505466592283009046),(1540,10330559516384881221654),(1541,10330415389651463372805),(1542,38388006895682650913603616),(1543,4686035998008135876640),(1544,122408425186410819356295234),(1545,73752592536779443454517405),(1546,9335025395928627847325),(1547,9408812373322977894601),(1548,11363649242107861958661),(1549,981897982156210240),(1550,123314344747336099095494722),(1551,972894630655205523),(1552,62871559003799854209179781),(1553,89464348038143194538647559),(1554,11363757328497979400217),(1555,3137817),(1556,14130629332913497522198),(1557,7748434234164989026331),(1559,1589840494832894014),(1561,11806479192864682352657),(1562,9335043411426850447508),(1563,16710631448),(1564,9408965508355497582782),(1565,12544240880419607224340),(1566,1720444884831576111),(1567,32040297616812779986280454),(1568,15532302638996890222600),(1569,12987070831177568526368),(1570,563000535318749216),(1571,940931148534558564588571697184),(1572,37480722203628425615786028),(1573,12987070831176427241489),(1574,107598235323386772274356229),(1575,262470492148165809933201719312),(1576,12987070831177568362525),(1577,10330469431197724491796),(1578,25390246441303524251942918),(1579,9076798001594171465878),(1580,527425932573040667241065750621),(1581,239478005721006349672821270983615739864671376789094404),(1583,8043748802220925706402),(1584,1044962122311213191),(1585,572024229395660865),(1586,2535563673064374704558034179661849),(1587,9187491975735597891741),(1588,4095636594410358423596),(1589,11363433067675876753413),(1590,5679282685921314877181950060199942),(1591,65803925514002631188525785215066701853),(1592,1711505855499567196),(1593,168797668231353639991157475904853425307652),(1594,210015244607582),(1595,572025878663102529),(1596,126034501659974902867107860),(1597,1540282755445891091),(1599,9003002018100078477460),(1600,871611341004838065631303827472),(1602,115465402853049207104331808),(1603,14020088513049668231213),(1604,11806488233050628382752),(1607,108312969494662),(1608,10330505466592283009044),(1609,1441220604597854240),(1610,604181237950603220591673122964),(1611,1040449725718405270),(1613,428359293447726618612752400430),(1614,257506036793989633953746812936),(1615,96717939678192776861974537),(1616,115465402853036562720612384),(1618,999917878962102407),(1619,12986944727637142274071),(1621,38387896273767753061204000),(1622,139652338819167),(1623,269902968788186869195566759980),(1624,12986944723789791436832),(1625,1720444885033402462),(1626,66498484090639526938181777),(1627,1589788262325731336),(1628,4686022485558174384160),(1629,14905446628855839596585),(1630,14362550358),(1631,138555176222760),(1632,136904230830144),(1633,9076770979996205047879),(1634,1585320400450560032),(1635,7674638256168252850309),(1636,89464237222577361335427080),(1637,1148538315999994054),(1638,69126346845164535770965915481818734612),(1639,9408947490108965724358),(1640,12986944728737324933137),(1641,1035950524204638342),(1642,9187451443338951557268),(1644,16912449588),(1645,14094852786408309579841),(1647,3813571725788089097428966604677465285943738412),(1648,7785431311701242953865),(1649,8486470664937689784454),(1650,4990042280206309504225034221305990),(1651,37178048044889095121666070),(1652,309514329740872988338164072470),(1653,8117553797861740028052),(1654,257522056684620191652699734036),(1655,6493974569610265034833),(1656,14020088513049064382509),(1657,1585320400987488321),(1658,572010483352510493),(1659,139654687866920),(1661,9076770979996407218326),(1665,8302007727800288780421),(1666,46525129998359798723265975957856714777),(1668,1022438075987951764),(1669,1261055728781828104),(1670,4612122917624860639254),(1671,114859759342597481028755488),(1672,10367642179909597126688),(1673,1585320401457225760),(1674,18135842874288826065534996),(1675,9003002018649834406021),(1676,9187469459386929922181),(1678,232759023736076107084845989908),(1679,8117540287063193264261),(1680,38386863053417298377572372),(1681,11363577191111095369757),(1683,75264081897717705106325636),(1684,8449581680390569533588),(1685,70126220946839223790018693),(1686,9335178530960543547549),(1687,13134550210372281212969),(1688,1607818055877165076),(1689,9076770979996205965462),(1690,257511175503508768520681955336),(1691,9002984002601856114836),(1692,1441187619047546897),(1693,1441221704109490201),(1694,5172623584951930333818784113606856),(1695,8597146621932096512134),(1697,9076770979996205637767),(1698,119311306506264),(1699,1139528917520195737),(1700,8560262141533687939208),(1701,1116979029519540358),(1702,65894427067769522454855813),(1703,16979787800),(1704,8117288054694580748349),(1705,8781695141207319584934),(1706,8276094660117651752209828521984032),(1707,1144037465621504206),(1708,38387453493361538668937248),(1709,9187469458837173674137),(1710,62871706577752443885592712),(1711,7563957791726800871560),(1712,15975317252734615625745),(1713,125908377215139),(1714,3568500369119495732698076815473187578810990617),(1715,11806353092076257116189),(1716,4381532849361518494536726897410193),(1717,232759023736076107085114449942),(1718,1107983376009314367),(1721,70126147096801536703266948),(1722,262470492037476332790977060868),(1723,309514328670786163637647212552),(1724,968378385436033174),(1725,139653010940109),(1728,96718677692073663508422681),(1732,14020088513049064284205),(1735,3800466176181677531144),(1736,3800466176181677662233),(1737,1071984268623061157),(1738,1441187619047645213),(1740,17614096554156082120668583234478899241),(1741,1950106471769513992),(1742,1031442526463664276),(1745,14093884498193632993367),(1746,12986944727637813633041),(1748,8449599694789079015572),(1749,16980574304),(1750,1116971875176751113),(1751,1932097572630618137),(1752,122060287959187),(1753,11363649242107862130708),(1754,20771398479259925572409333558976823340),(1756,17613609744133712665672854680073576454),(1758,12987651859851130929184),(1759,1648378493358686257),(1760,15089819494548301324294),(1761,990909029500002437),(1762,8117526774615043907717),(1763,1022421581635739802),(1764,1540300897388216345),(1765,107598124516805045628854313),(1766,115461787683026678271713342),(1768,63473212974271282552515532387802103852),(1772,10330568534581466963993),(1773,66498963746517840032841861),(1774,15089914069593136472110),(1775,2150190453584401461496005454520324),(1776,4612122914324849532953),(1777,2109610781212689651809977171755033),(1778,11363464594523139940357),(1780,119688342114800850189107244),(1781,70126147164368727669645445),(1782,1126035163149123747),(1783,89464347903039054343864345),(1784,1035941177416278183),(1785,1387199398966370354),(1786,572025878662881333),(1788,63473212966837899587181743815665336364),(1789,1783483730917580844),(1790,14093884496543895789647),(1791,549711271869839665271319838870),(1792,126034243319974085320417305),(1793,1135030266232430748),(1794,12618144960200965808201),(1795,32947139744644019507281964),(1796,2150098845719447346883892655210500),(1797,1000352269719158943043914375200),(1798,871608923411475771952847912968),(1799,12130544221903226470881691335905116169),(1800,68010268698602296885616785),(1802,15089828501747556081668),(1803,119989097659022580941733892),(1805,9076694405056497369223),(1806,14905541226988472623148),(1807,13208422760010325221414),(1808,435579043897361968613270922097335309008913),(1809,881516070503235680685217357860),(1811,14647097636781151133702),(1812,10330568516986596392967),(1814,14020088513049668362285),(1815,6004321182859828933574743132520453),(1816,732949363142068955020605325318),(1817,66498779238544706290983045),(1818,846840451219166216171825692679),(1819,67405252188283597323616392),(1820,119687567144357779625852969),(1821,1711473419906539573),(1822,11363487112520337170452),(1823,93091014645392451370721300),(1826,11363649248705133256724),(1827,8523368653936024666308),(1831,1148544912062988454),(1832,1540300897656692758),(1833,11363487112520941248532),(1835,1387141674538803220),(1836,1148522370530853014),(1837,119688268305299409180672066),(1838,792370484953813609180878397446),(1839,15089733919010300411908),(1840,940944446718610369150523506732),(1841,9150544413602230616196),(1842,1099008066954502340),(1846,14020088505352482988085),(1847,15385147558008749203492),(1848,14905446628856040955950),(1849,8264952076524132671509),(1850,1139538264443093156),(1851,9076811514592278274198),(1852,2150158270771006118245676999983148),(1853,1387154318989631524),(1854,4686035992510108016665),(1855,12101532537847171063878),(1857,71334740861516989099909253),(1858,4686035992509906690073),(1859,1824030971037630470),(1860,1384500),(1862,1139531116745236676),(1863,2150175607069896720337864199553028),(1864,15827761329388399509577),(1865,574473699433001609407595872390),(1866,76775939693587300212023321),(1867,1117002668414541833),(1868,1112516666678870180),(1870,1261055728781828116),(1871,2535563671855448907461402672087084),(1872,1117012568047149199),(1873,17114792032),(1874,19647332235236435579535368),(1876,16710983744),(1878,2072640),(1879,314470018906806646047871598609),(1880,136902083084340),(1881,10330613552982870097937),(1883,6247608626919592062976466960687140),(1886,136902083084328),(1887,851279296895164548),(1888,73752444949314405024342149),(1890,18135842811238431282331656),(1891,9371905340287721914396),(1892,15638257736),(1893,314465182650125865319953457184),(1894,18135842811238431550808072),(1897,84633957858852360759353369),(1898,9076811512392852299977),(1899,28412966764657727915630612),(1900,45035955160376950640607257),(1901,6641530511650326749316),(1902,30527775260712291088408584),(1903,73752555643291296035217556),(1904,240188780329932554224498057238),(1905,2150158270771006118245676664365097),(1906,1002763471934451529142858489922),(1907,12986944719391476154397),(1908,11806488200064071442464),(1909,515044718533180521813973803150),(1910,1932097572630618177),(1911,70125556787483128968192145),(1913,8449568167941815607444),(1914,10330415394599735599109),(1915,419244659253953566905695262797196106547206),(1916,210023767433310),(1918,11806208965891655467037),(1919,1013427027301343385),(1920,864774697848930337),(1921,1720444884026638383),(1922,15089733919008555704326),(1923,69218862422775455957721223),(1924,9003056068993060839629),(1925,732891939054826197901163962393),(1926,15237582618667453587521),(1928,2150098845719558013830939430526982),(1929,8560262142083443753095),(1931,122406174444903459155230726),(1932,12618036868861837647879),(1933,70125667467947571225632933),(1934,16644251712),(1935,21103644591356310488466182758950354988),(1937,4686035995257544867872),(1938,8707894644217054830756),(1939,968382232652865668),(1940,972894631259168916),(1941,1010196854899879905402200621122),(1942,56497869158019043824780075127055523860),(1943,118207835963539),(1944,1873567268337057817),(1945,990910679572979859),(1946,76170148627219375484051509),(1947,257520848090801439051752808456),(1948,76774611528019490816663605),(1949,11806208974137992618001),(1950,136903425523796),(1955,1035942826683719814),(1956,4686035995257544638493),(1959,8117540287063797563573),(1962,1950094376940412945),(1964,8707908152267560771760),(1965,1441187618913329169),(1966,886471457400942560273295024160),(1967,30528586917451534510006291),(1969,257506036793989633953746829320),(1970,12987070831176427577376),(1971,127008962699471),(1972,8560262142083443769353),(1976,1040450275608535175),(1978,563003285574426649),(1980,73752998423698609201070285),(1981,571997517233665424539738456211),(1982,14647043593583743614985),(1983,9039863975001919627396),(1985,8449599694788474675347),(1987,334873742567327685716693612576679005519880),(1988,2150175607069564678944540112306220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755209 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135a042cab90a39 0x7ce08380f91c2e 0x270463c80f51325 0x1ed212ec1ff14aa) (w 0xd3440a427f98f6 0x1b7c2a382e887af 0xba226bc3490dce 0xdec2bf43338666)) (q (w 0x26ac37289a889cb 0x2ba420544f99362 0x1614584440b83fe 0x339c4e3440b8816) (w 0x29b42c483ee89fb 0x172c39e8c0d077e 0x29b41438240877f 0xaac15289328483))) (q (q (w 0x17340e08c930732 0x11240f9806e87df 0x344c2c484a510ae 0x302c74785fb0bfe) (w 0x20920f9c3671c1a 0x164c71145439d22 0x209457d8823113e 0x212444781f28a8f)) (q (w 0x197c041840b0fb6 0xfda0f9c1ff05d6 0x1b9c0aa8399158e 0x102c50c82ef047a) (w 0x73c0ff82eb15d2 0x10ba0aac0770692 0x17ec2ff85850946 0x3b846618ba6847b)))) (q (q (q (w 0xfde0418f870266 0x10be2e98ab71689 0x14522a7c0e3004d 0x1b8c67645158276) (w 0x1a3445e442d885a 0x3cec478808d0996 0xd241778ae91062 0x100429f892f1416)) (q (w 0x1b9408589e90f1e 0x14ee29d81ff0cd2 0x243c32f840b1e61 0xd243c28a1f0636) (w 0x27e429a878f125e 0x154601c8a130a76 0x24745a086cd0cdd 0x14ec4fc855113d2))) (q (q (w 0x14ee01c8a1312b6 0x1e14487842b125d 0x14ec503831b0f1e 0x38a409b86708857) (w 0x10ac660415d82ba 0x10ac18c89808857 0x13e4481442b9292 0x10ae3cd842a89f3)) (q (w 0x30fa29dc1bb1a41 0x25f41538e35190e 0x299c47f8f0b1bde 0x238c47288090f7e) (w 0x20c0ff865f11d2 0x17ec53687dc8aa3 0x172c6d1847911d6 0x2acc4688a7d0e7a))))) (q (q (q (q (w 0x237c6d1455591b6 0x42c4de89ad14f2 0x383460845599bc2 0x334196457b9266) (w 0x10b2196c42b0e42 0x10b61dd865f03fe 0x2acc3d986170ba9 0x201c0838a5514fa)) (q (w 0x37bc64e88010ffe 0x89c45d81ff05d6 0x15fe041865f0b96 0x3ba464288151839) (w 0x20dc44b8e5309de 0x1f8c5748aa914fa 0xb343ed87d90fc2 0x2d940b086e10dce))) (q (q (w 0x24ca2c0c1cf0216 0x16247858ad50ba2 0x21a444b82a70b2e 0x1f7c3f18ae91612) (w 0x28d40e783490fb6 0x19c22eac65f0106 0x20c32f897d0c7e 0x223c4718b548c2f)) (q (w 0x20242d78b0c8c4f 0x2b3a2d7c851108e 0x6f47b18d0d0482 0x7fc32f80830276) (w 0x90639e89b50b96 0x345c35c8b8b1249 0x17044318af51096 0x324505896b065a)))) (q (q (q (w 0xf9c1208b1909b6 0x26ec39e89b10cd2 0x1cd439c842b0f1e 0x1e74187802709f2) (w 0x32601c8151082a 0x2bd2120cb8b1a2d 0x1f3a203c6b9080e 0x18fe1208863023a)) (q (w 0x24945ef83531d99 0x1f643ff815c8ccb 0x2c642d78b0d0306 0x1f3c11a8f7101ea) (w 0x19a431b82410c7e 0x1cd439c865f134a 0x3240a8841509f2 0xe44d881ff0cca))) (q (q (w 0x26ec041830f004e 0x576215879d0f1e 0x2c6435685511b45 0x133c38184db12c2) (w 0x26d44d886690c6e 0x10ac3c789bb0e7a 0x1e74187802709f2 0x60e01c8151082a)) (q (w 0x2dc458c832d080d 0x1ce4064818302ba 0x1e7475e842b0cd2 0x218c1e8866e8193) (w 0x103c0b48c1b0d9a 0x1c8438184e112c2 0x282c3ce842b0cd2 0x2bd20aec53f0802)))))) (q (q (q (q (q (w 0x218c34686cd065a 0x1004505815d060a 0x5763ce86690a7e 0x1e3c4dd8f751355) (w 0x26a40ae89ad0856 0x2e2a0c1c79d0192 0x259c68f870302d2 0x23bc3ec8b9c87a3)) (q (w 0x8d4202808d161a 0xa542448c68811b 0x262c0428d890682 0x2a142c2875b1956) (w 0x6f42aa808d10c6 0x212c49283d10276 0xc641878979004e 0x172c0c1870f0a96))) (q (q (w 0x3244d4815d135a 0x10ac33487210c6e 0xe44d889b5134a 0x1e743c789bb0e7a) (w 0x37842a74085986e 0xc3c6fa8026811b 0x185a064c0850856 0x1f6c400884912ba)) (q (w 0x47443f415d83fe 0x3dc420382410f9e 0x1c3c29a84db065a 0x3b7437289371406) (w 0x19a40718083004e 0xc6c48c80391446 0x10ac3c789f3141e 0x2143c780c9197e)))) (q (q (q (w 0x2d941668c6881c7 0x73c32f82270712 0xa9415585cb0106 0xecc73888ce8307) (w 0x41c66a815d0f62 0x15fc152818301ea 0x22ec32f87030c16 0x73c0ff82eb0b96)) (q (w 0x19c459688c88307 0x1ab41c481070f62 0x7fc175818312c2 0x22ec1878739004e) (w 0xc644c280830cbe 0x27cc49186ab039e 0x18dc51189dd1466 0x2143c786690072))) (q (q (w 0x10ac07185cb0a26 0x60e6fa842a81c7 0x38e4a4808501c6 0xcb66c08af71499) (w 0xd9c62d43898b96 0x122608380f90f62 0x58468e804717f9 0xf242138d110912)) (q (w 0xe241bc83751c3a 0x38b42c4862715d2 0x73c53685551562 0x27fc4e189fb0b96) (w 0xd2439e89f7164a 0xf266fa89228713 0x23d20c1c1830109 0x1ac03e861f0996))))) (q (q (q (q (w 0x277435589850b02 0x10ac01c81831446 0xc64343853f0f1e 0x214187802701c6) (w 0x1e3c21583c91e6a 0x60e1878027010a 0x3dc44ab891d0d85 0xc6c21585130802)) (q (w 0x283a244c3190a96 0x2143c7842b1bea 0x60c244830f004e 0x3d45e144f981c6) (w 0x2234366823d087e 0x10145868af50fb2 0x19a40c1854b046a 0x2140e785cb01c6))) (q (q (w 0x8f22a8c42b09f2 0x2c343ec888d17fe 0x172c07186690306 0x10ac27c8085039e) (w 0x128c7b481608aab 0x223411e85ff01ea 0x19a42a5842b0fb2 0xcdc14182628aff)) (q (w 0x474073836b016a 0x2d42bb80f2816b 0x132c36c86d3002a 0x225a05ac4df096e) (w 0x10fc035823d1b36 0x15fc53e80b7016a 0x13e42e58085039e 0xf3401c821f0756)))) (q (q (q (w 0x154418c86c307aa 0xbfc18182fb0636 0x1e7418781ef0466 0x10ac2aa80cd0f1e) (w 0x38c0c1854b0cd2 0x207c1ba825681e7 0x9941ca83991a26 0x34441318837112e)) (q (w 0x238419b87e10fc6 0x39c0b082bf06d6 0x1ac07980f5023a 0x3be405b80b5087e) (w 0x15fc5318a7d074e 0xf541e6821f0756 0xbfc18182fb0d86 0x15540f78233019a))) (q (q (w 0xe431b81cf0aa2 0x2143c2879d0f1e 0xc6c1878027082a 0x19a40c183190a96) (w 0x13e421585cb01c6 0x2de6fa8918816b 0xc3c013831b016a 0x2d6042878f0856)) (q (w 0x248a073c9a31579 0x38c3c780e70192 0x1b34399870f0de2 0x10ac05a86ef12c2) (w 0xf22064c8fd0cd2 0x2143c780c9133e 0x9c399870f01c6 0x1bbc4b086cd0e22))))))) (q (q (q (q (q (q (w 0x326334842b016a 0x3ce49185590711 0x2af44cf89571345 0x1b3406480f30a26) (w 0x1ccc4b080270d5a 0x1bbc37887110e1e 0x18dc04280e3016a 0x1e3c21586690072)) (q (w 0x2202042c7850f3a 0x282c5738703161e 0x1c842008489157a 0x21439b86690072) (w 0x23467b40b58f0a 0x26f45e0842b0072 0x144c3ce8785010a 0x20c0ff87c6811b))) (q (q (w 0x1f3c4c3802701ea 0x1c3c26d8319061e 0x2d44fa808d140a 0x73c01c8a251782) (w 0x1e743c28085137a 0x3343de408d8856 0x10fc44083710266 0x132c3448d8102b6)) (q (w 0x55447b88310fb6 0x18dc762806b00fa 0xd240f989f503fe 0x261c3ce89bd039e) (w 0x9c51b8bc10632 0x28443348721061e 0x289421589e1011a 0x2d604287850072)))) (q (q (q (w 0x2c244478cad0479 0x2894215850b0b0a 0xd2418c89870072 0x2f04387830f004e) (w 0x1e743c28085137a 0x137c63088808193 0x2d407a80c90e06 0x9c1a481f313ea)) (q (w 0x19a418c8987061e 0x278401c8a251782 0x1e744de81cf146e 0x2140468a110856) (w 0x1f6c666408d8f0a 0x166c0818b091062 0x57205ac1cf0692 0x57c762840b01ba))) (q (q (w 0x27d4041865f0baa 0x7fc05a893907a2 0x23418c8019130e 0x73c6f08a050e1e) (w 0xe4512842b0c6e 0x9c1a48a3713c2 0x26f45e08721061e 0xe63ce8785010a)) (q (w 0xe4046c31b1235 0xe639c8785010a 0x21616b811f05f1 0x5ac0498089075d) (w 0x2d62e180d28113 0x1c3c26d85350a0d 0x33612087ce8193 0x34e0058b8b17e1))))) (q (q (q (q (w 0x1f845338837188d 0x27e2071c34d0fb6 0x137476f40f387ba 0x5765b3880282ab) (w 0x137446582f10ecd 0x10ba0c1c7470b56 0x2f5c34641ef8382 0x44005845683e7)) (q (w 0x8f641c87c4843f 0xef2120cc2f0bf5 0x2f2460c42d79552 0x3562178c0791816) (w 0xbfe25282fb8d66 0x29a2178c10705e1 0x17044a243038676 0x227c46e815c861f))) (q (q (w 0xd2417388230f7e 0x57c07c8f7c82bb 0xdae7be815e866f 0x34ea1c4c5b31509) (w 0x3c6c2da43bd9072 0x347a1e4c4bf079e 0xae466343d18b76 0x10ae4b1850687bb)) (q (w 0x3572217c123162d 0x1b3a22bc1d7058e 0x9a244c5b90a66 0x146c2ae44f998b2) (w 0x1bb43c3451b9a6e 0x15563358d528aa3 0xaba2bbc6ad1635 0xf4c54d457f8ac6)))) (q (q (q (w 0xdbc01345818a9a 0x4b6096802686df 0x1c6434d89631cc9 0xc546fa89788b5f) (w 0x105a2e1c785130e 0x3df460545d58b12 0x185e2e486788c17 0x1b9c166828919bd)) (q (w 0x99c2c48d810732 0x2ddc531883705d2 0x1f6c3ec87e115d2 0x275a30fc1cf0692) (w 0x165c5bb46278692 0x34f230fc7db0c3e 0x2ac231fc4530bce 0x2522332c73f0b12))) (q (q (w 0x2f922e1c9850b86 0x12b443b46699552 0x1b8453444ad8d26 0x19be1a389130392) (w 0x9a344c7191ef1 0xbe4013436186c2 0x4c616f813085f3 0x9a094c129004d)) (q (w 0x47c013411b8236 0x4be0978026823f 0x9a17ac2f5004d 0x1c6c013468d8e3a) (w 0xc3618680268d1f 0x9a169c2d3004d 0xd6401342d585aa 0x83e107802686b3)))))) (q (q (q (q (q (w 0x9a109c213004d 0xb7c18f4217842e 0x86616f8218863f 0x9a179c2f3004d) (w 0xd9401342f785ee 0x1aae3a8802686cb 0x9a1adc35b004d 0x1c5c01346b9982a)) (q (w 0x1b3e54180268d87 0xda2093c127004d 0xb7c6b9436985be 0x1bc616f8e728db3) (w 0x8aa0b2c165004d 0x18cc013422b85be 0x1c4616f8d268c67 0x3b6a38bc2df0fa5))) (q (q (w 0x3ccc013471b85be 0xcae16f832a8e3b 0x9a38fcf4f004d 0xb7c75f47219706) (w 0x1cd660f80268e67 0x9a39bcceb004d 0xb7c4d0403d807a 0x139e16f84e68e73)) (q (w 0x192a078c0f1004d 0xb7c134464b85be 0x17d616f85f484d3 0x1062269c4d3004d) (w 0x214013441985be 0x1cfe6e28026810b 0x9a0bfc2df02fd 0x304c01341838306)))) (q (q (q (w 0xb7e16f8580804f 0xf0e1e18b011831 0x13c627886e7179d 0x27f22c0c021003e) (w 0x11ea3a7ca010072 0xbba3a8c0ad079e 0x41c635478783ee 0xb541ac82f88f7b)) (q (w 0x136c38c842a85ab 0x1ca43eb43598a62 0x1f1e64889f08857 0x251a1ebc33f07ad) (w 0x398a3e7c57308da 0x14cc60b47d39a3e 0x344408b47d789b6 0xd2c0c481cb1676))) (q (q (w 0x45e2cc858b0386 0x20cc5318b3d04fd 0x3bf470e4189905e 0x204442b81891ace) (w 0x16642c585cb0392 0x20840808a7284ff 0xdd470e8ba906ce 0x359c77e8ee915c2)) (q (w 0x72413f84271a22 0x344c24541018b96 0x344453e889713a2 0x3ba477e87d90fc6) (w 0x3de07b8a7284ff 0x225c51e8c511399 0x6243da87e304fe 0x62607b89d9145e))))) (q (q (q (q (w 0x4ec3c084fd1475 0x298c66d427f8386 0x299c19944fd94fa 0x1e2c51e433395d2) (w 0x166c50d873d0fbb 0x1a943df88dd0ebe 0x26e2352c6e1068e 0x207e26d83cd0a0a)) (q (w 0x21de51e853b122d 0x141407a811911c2 0xf344cc881f0912 0x27142e085e5158a) (w 0x14e4009871d1b62 0xeda08cc79f09b6 0xd448b847b0d22 0x28ec4ed873d1b86))) (q (q (w 0x141438f878b147a 0x2b141e68999103e 0x14e426d8305097a 0x3521dbc1190f3e) (w 0x182422081dd0dae 0x5f412f80c5098e 0x17842c1802f006a 0xf5400586ed0a12)) (q (w 0xc146818dc31a2e 0x136c3988ed50a72 0xd61db81190f3e 0xd40bec79b13b5) (w 0x46429c84db060a 0x46639e8dd0806b 0x1e6c2d384db09f5 0x16246574035806a)))) (q (q (q (w 0x1d6c3ac8dfd0b2e 0x344c42b41dd8e7a 0xede0018a1c84bf 0x2eb223dc65f154d) (w 0x366225ecae91552 0x223c1cb848717c6 0x121e0e088311092 0xf3c34e86750c55)) (q (w 0x308c5ba83ca89f7 0x197441f87b107e2 0x1e9407243cb8106 0x41c07c83cb1192) (w 0x396041865d1d8a 0x20c453e8a6703b9 0x119c34b41dd905e 0xf2e1a4875b1006))) (q (q (w 0x236c5a38ab30af5 0x205445b83cb11ae 0x77477488c91912 0x73c04180e503ee) (w 0x39632e83490e7a 0x77633d820f0c5d 0x2efa13bc67504ed 0x164c313834909d6)) (q (w 0x3ba477e8f1e8797 0x3bca275c1c91ace 0x153449345058246 0x15ee4aa8d6319c2) (w 0xb7a2c1c46d0b7d 0x12dc10f42df8cea 0x13742bd869788da 0x166c5bb46d792aa)))))))) (q (q (q (q (q (q (q (w 0x1b5c16f471d86a6 0x11bc248821e85bf 0x1c6433d8aaf087a 0x1374381854d07a6) (w 0x15ec4aa8d6319c2 0x1a5c09342df85be 0x255426e857b05be 0x6dc2e68aba824f)) (q (w 0x286c49a8a3b0e3a 0x10dc04783ac836f 0x28438842df8882 0xeb44ed83b1087a) (w 0xf4c35589551ac6 0x1c642a681271d82 0x3d40db446f8cea 0x16ac201831b197a))) (q (q (w 0x11bc0478011087a 0x161469485050d56 0x131c5b6846d0946 0x3b0433a82df096e) (w 0x25542a68719024e 0xd8a093cd6307a6 0x6de2df8b510d36 0x28c369824d1e49)) (q (w 0x6dc26e8d29005e 0x11b426384cb096e 0x49c1e9843d086e 0x3a340db42df8cea) (w 0x25bc33a83d3158a 0xbc20c8d2886c7 0x862201c3d30136 0x1b4c31744198496)))) (q (q (q (w 0xf4c017803b0882 0xeb2017cd9d0cea 0xbe6b1802f1b62 0x11b62da81f5131d) (w 0x19bc237c1a102ad 0x1fac4dc87e10316 0x3094551878d104a 0x71423680370f0a)) (q (w 0x367407a858509d2 0x1ac2df85b503ea 0xd8c2b985830882 0xd4c1e98675006a) (w 0x1a2c1e4821888db 0xf262da86750f0a 0x28ec49a846d1435 0x110401883c9122e))) (q (q (w 0x15cc2df85830b6a 0xd42008363005e 0xb7c33a812707a6 0x112c1af8412805f) (w 0x23743488e6c86c7 0x309412587bf0db6 0x1e7c6c989b90432 0x10c42018e03092e)) (q (w 0x19d41e98e930826 0x245c01782df0b0a 0x28ec0fa8935024e 0xdc39388ca8497) (w 0x7146948c0d04e2 0x6dc50d84dd0aea 0xd4c12583fd0b4e 0x161433a84e91476))))) (q (q (q (q (w 0x245c38c82df06c6 0xbc5068935024e 0x364c20c86da8497 0x1a1401d84971d26) (w 0x247c34d85b70456 0x19d41e9824b1d1a 0x2834093891705be 0x245451e422b805e)) (q (w 0x16143c58b770d4a 0x1e7c4dc83530206 0x104c51d86911c06 0x8ac33382ad0c5e) (w 0xf4c48b8935141a 0xbc16f8675024e 0x1e6c3c78e028457 0xbc11580390826))) (q (q (w 0x24a42df402f85be 0x5fc381809109f6 0x9a43258d29123e 0xf4c38c802f000a) (w 0x4c2017c675024e 0x142438184df1bd6 0xf4c38c802f0a0e 0x42017c675024e)) (q (w 0xebc27d80911a92 0x2a1438184dd0db2 0x1c646b18507109a 0x246017867507a6) (w 0x1b641d784b71e0d 0xf4c6b184df043e 0x12dc4ce417f8cea 0x934051422b8022)))) (q (q (q (w 0x10f421b86b50996 0x34a408e83ad0762 0x8ac0938d6302fe 0xbc04885b90b5a) (w 0x9da125c3d30cea 0x2442d6824b0806 0xbe33a83d3005e 0x87c115816508a1)) (q (w 0x2c5c69481550e06 0x19d438c8d63025a 0x2461e9802f0e6a 0x10dc38f84c7036d) (w 0xeb42268451075e 0xbc39a86751ac6 0x3c4a048c09107a6 0x1b3a0dbc22b097e))) (q (q (w 0x2420b2c1650e06 0xbc0b283d3036e 0xbd431740918cea 0x11547898d290da6) (w 0x1cd46b1867502ca 0x24426e83d3005e 0x245c5ed8eb2805f 0x286c4798983038a)) (q (w 0x87a048c935122e 0xc1a0b2c4df09ba 0x16e21d805b00b2 0x18ba032c0651c35) (w 0xe3a115c69f0426 0x13740bf424b8dee 0x32ac2bb8a6a82ff 0xe7c3d0424d8e7a)))))) (q (q (q (q (q (w 0x1af412542718db6 0x19402d427799a6 0x9de13b841280b7 0xda08bc1170201) (w 0xde1b883871b9a 0x165c3f188ff0e49 0x31dc47488e50aca 0x2a3c6568a4d1d0a)) (q (w 0xdc41c38383147a 0x10545498d6300b6 0x151450d8a2f09d2 0x28a41e98e990456) (w 0x152c2998a0d0cce 0x19d435a8705005e 0x1d7c77688da85bf 0x276c04283638672))) (q (q (w 0xbe2042c70309f2 0x2a3c042812f06c6 0x283427484150e32 0x18bc34887050a66) (w 0x152c50d82df09f2 0x1c0c1e9802f0a8a 0x1b4c18486750d6a 0x2161e986750c5e)) (q (w 0x8fa16fc3091371 0x2a3c15882470c72 0x202453e8cb30612 0x172c2ff8897111a) (w 0x283401e8a2903ea 0x286c0e684a30a66 0x132c479807d0a8a 0x152c042820f1306)))) (q (q (q (w 0x13a420a802f1526 0x91e366877e847f 0x91c3e782f51a11 0x358c37e823f147a) (w 0x2141e986750456 0x8fe017854b096e 0x4b449a859b0121 0xb7a048ca1b01ea)) (q (w 0x223c533875f069e 0x16142d689350c02 0x18ac34880911b52 0x23cc0b281cd047e) (w 0x132c25f84b70d0a 0x2a4c09387190946 0x151450d84e9082a 0xf4c33a802f0a96))) (q (q (w 0x29aa048c085041e 0x8fe0e7873d0b96 0x8fc51e8c710e41 0x91e506888f14ce) (w 0x13dc1848a8f1646 0x13a420a8a930b0a 0x152c50685451436 0x2c8c50642f58a66)) (q (w 0x15142a58a1b0a66 0x137c1234363805e 0xdc395805b13b6 0x223411f8a7d147a) (w 0x13a420a8a9306c6 0x244315869105a6 0x21410b8533141a 0x1c641e986750456))))) (q (q (q (q (w 0x15142a58a1b1ac6 0xe1c74a4037805e 0x133c26f89db00b6 0x24d40968da90df2) (w 0x105454980370b36 0xb4c2a28a1b09d2 0x244315869105ea 0x85c2a58533141a)) (q (w 0x19d4017822b010a 0xb7c6b1871907a6 0x65a01bc02f0a96 0x33c07689350196) (w 0x10ec328827f0146 0x1dfc13b82990b82 0xf4c6b182710db6 0x286c5498675024e))) (q (q (w 0x1bdc2998a0d0a8a 0x10542748a8f0dfa 0x28e017854b13b6 0x8dc32880ed1b8d) (w 0x1e843bd86bf11a6 0x276c08f82f30146 0x286c093805b09f2 0x8ac01785450a96)) (q (w 0xf410b875307a6 0xc2438186fd05a6 0x24401b86f70c4a 0x358c33a8085041e) (w 0xdc1c387a0806f 0x8ac2a28d630612 0x152c3a983d30cea 0x17345064037805e)))) (q (q (q (w 0x151450d8533010b 0x1d9a048c02f0a96 0x28e38c8da905ee 0x2ea41ba83231acd) (w 0x3ab477e81891dd2 0x225c446883914fa 0x71451e85cb0bf6 0x16142dd89350f02)) (q (w 0x1bf438189830146 0x1a6c156862b03ba 0xf4c38c80371476 0x13a420a8a930cea) (w 0x28342a28a1b145e 0xde01785330a96 0x1efc0818e3d1d59 0x28f42e585fb112e))) (q (q (w 0x7d449a8781038a 0x2a4c1e982ad0b76 0x151450d84e9082a 0xbc299854b141a) (w 0x236a051c585006e 0x32e3488e6d1b5e 0x1cf42e581bd14d5 0x32c4dc878d147a)) (q (w 0x19d41e9862f0d22 0x286c27484151526 0x16142998a0d0a8a 0xbc2a580a31476) (w 0xbac74340cf806e 0x204c10c8a631e32 0xb0c446829518d2 0x2dac655834106a2))))))) (q (q (q (q (q (q (w 0x6f4606824d0bf6 0x1cf40fa8a2f13b2 0x251c23e86850b96 0x73406b88f281db) (w 0x9e4126849f0362 0x251c07682731b26 0x24d42d685b90d0a 0x28f439e85cb1096)) (q (w 0x2a4c33a878d0b0a 0x151450d84e9082a 0x28ec01b8533141a 0x33c017854b0146) (w 0x73c2e681ec832f 0x7d40cb8a8f0692 0x16140518a3b019e 0x286c27484151526))) (q (q (w 0x14cc2a58a0d0a8a 0x592051c037005e 0x1c646d48d0909f6 0xc7a067c0a307a6) (w 0x342427d817f0422 0x1c640488ed91b52 0x14cc506812707a6 0x286c54981cf0146)) (q (w 0xdc1a485450a96 0x105401784e9151e 0xe541b882488123 0xec418873309fa) (w 0x20745748767148a 0x3adc51e86fd1a12 0x28ec34d87810c56 0x1c6454781cf0122)))) (q (q (q (w 0x1054549867507a6 0x28342a28a1b09d2 0xdc01785330a96 0xc440bfc1f50146) (w 0x16c2518a48832f 0x309c0ad41b18736 0x28f409d81bd17a6 0x276a0eec371070a)) (q (w 0x1c1437b8f830362 0x3d410c869f0c56 0x28c0cb86d91b52 0x5fc38c83d30cea) (w 0x286c2998a0d006e 0x13a420a8a930a8a 0xc1a0d8c02f0a96 0x6c4134871b046e))) (q (q (w 0x18ac37b870503ba 0x96c362869f01ea 0x2a4c36c82191b52 0x151450d84e9082a) (w 0x1e5c51d8533141a 0xf4c33a80a302fe 0x65c01b81270e32 0x1d72093c02f0a96)) (q (w 0x6f442b87e305d6 0x2da42c4859710fa 0xf9c3c68a3d01da 0x13ec23e84b70876) (w 0x342406784cf09ba 0xec10a80311b52 0x65c4c181270032 0x7d40bf87971476))))) (q (q (q (q (w 0x2a4c33a83d30e32 0x28bc4ec84e9082a 0x152c50685451436 0x28c01b802f0a66) (w 0x132c6d682be8077 0x2a4a02dc05b0946 0x286c2748415037a 0x33e01785450a96)) (q (w 0x3034076c78d1479 0x49e49a859b06a6 0x49c506417f823a 0x172c1c1805a824f) (w 0x4ac4ed878d147a 0x3d4506817f024e 0x2a4c6b180cf1306 0x151450d84e9082a))) (q (q (w 0xab451d8e990a66 0x3424317869f0e0a 0xf4c33a803b0d6a 0xbc2a580370146) (w 0x290c037844880b7 0x16242cb861f10ea 0x32c1a4833309ae 0x260c02d8a8f039e)) (q (w 0x276427484151526 0x28342a28a1b145e 0x199c51480370a66 0xbc2a582ad1476) (w 0x342407a862f0d22 0xf4c33a803b0d6a 0x24451d40378146 0xec017854b055a)))) (q (q (q (w 0xc4401b402f87a6 0xd9c782402f805e 0x175c392403780de 0x1f7c4348c228077) (w 0x2b0a02dc0370f66 0x1be53e8a630b96 0x2462ec85df0b45 0x2a92051c21305f1)) (q (w 0x2cc40af40cb895e 0x49e2c485fa819f 0x32d20bfc5d306f9 0x1e6c4c041978b72) (w 0x2eec1bd86448363 0x12842e181b083bb 0x14f45f541b19306 0xecc0fa84f0841f))) (q (q (w 0x846085862b0c5a 0x8561da84ab0841 0x8ae2ec85df0891 0x8fe61e82871c3d) (w 0x181a123c2570929 0x9363f182499566 0x9c627a845b1e59 0x9ce24083490afd)) (q (w 0x39ba13bc14b0a59 0xd247368bbf0c2a 0x8aa13cca670b26 0x4441e1422b87ae) (w 0x1b7c4cb8d2284ff 0x203c57d84f30dce 0xa562f08946850f 0x112c01680c104c5)))))) (q (q (q (q (q (w 0xa662c58416805b 0x27604e809f027d 0x4fe77a87b11191 0x3842156c66b0ff9) (w 0x3a240d842c38a72 0x24cc6628f8885e7 0xbde0408d3485eb 0xc1e5548a6714a1)) (q (w 0xc46268834916f1 0xc8e08380771d89 0x1f8c4048c23027d 0xc640d843339072) (w 0xc5e18b81b086c7 0x1cc029c0530849 0xa1e087828686fb 0x4621c1cc290ee1))) (q (q (w 0x5244ed438594fa 0x2c945004145828a 0x1d6c60082ec8293 0xd4c2cd875e85db) (w 0xdd41558814871f 0x3ba46ee83950732 0xe7e0e78c048737 0x5c4a58eff1319)) (q (w 0x243a00bc143028e 0x245a0a1c1c10376 0x2e320a3c9350386 0x215a0e1c30d1292) (w 0x1e6c4b643ad8bb2 0xc544ed43c38756 0xf4e6f089488793 0x1e1443f82d11101)))) (q (q (q (w 0xeac18a89430f1e 0x276c42e83c3117a 0x104e2b186648807 0xbbc1678f171975) (w 0x73c0f882ed0402 0x23644a18c23054e 0x227c18a88090f7e 0x153c43381ff1146)) (q (w 0xe8441683190362 0x21641e188bd0766 0x1cec01c888b0a6a 0x100c26d870f1bda) (w 0xeac443896d0e46 0x7c43c7897083e3 0xd8a0f8c3ab12da 0x222c0f882cf8cb6))) (q (q (w 0x21641d5896d0072 0xeaa0f8c3ab11fa 0xccc45142ed91fa 0x25240ff88671ebe) (w 0xe43c2888b1102 0xf244a181cf12da 0xeac1d983a1105a 0xf0c45e82ed10b2)) (q (w 0xeac4b6836303e2 0xe4167888a83e3 0x7c64ed81f110b2 0x217418a83d31285) (w 0x3943c28974859f 0xe8441683151286 0x23f430983c3117a 0x2f1443f80391116))))) (q (q (q (q (w 0x13a464783b10ce6 0x7c41d58d6310b6 0xb3c4a483190362 0x19cc47e8bc510fe) (w 0x22f41d58c8f0762 0x35b2072c1f10786 0x3944ed41f18e62 0x21fc3c789da81cb)) (q (w 0xbb618d89da859f 0x87a18cc67f0361 0x9840bd421f802a 0x24e0e9809282f7) (w 0x1a22069c12b01a5 0x1a3401342618896 0xeae394863e804f 0xeda1e1c4c508ad))) (q (q (w 0x197c78543d39886 0x7a638981e88807 0x3220bcf75076d 0x241ee400d89c6) (w 0x10663408e0687bb 0x139a074c0eb01d1 0x1a0c47c40eb8de6 0x10f63408cae8863)) (q (w 0xa2220c5411ad1 0x172411340298746 0x8fe146823e844f 0x13521d1c0071bb5) (w 0x1441db444d8b26 0x2260e9808880a3 0x16020c1cad90305 0xd4c14344518212)))) (q (q (q (w 0x97612e840a850f 0x6c215dc2bb0361 0x82c0d842bd857a 0x115633b81b08417) (w 0x6c222bc66d0361 0xad40d842c5858a 0x28605081b0856b 0x6c204ac0950361)) (q (w 0x8a40d8408b8116 0x8be11781b08453 0x6c2106c20d0361 0x8b40d8409b8136) (w 0x6c612781b0845b 0x87211bc239046d 0x8e410c421d8472 0x29611c80a48433))) (q (q (w 0x62211cc239063d 0xd2430f4189839e 0xc7e32f83be849f 0x215c1dfc58915fd) (w 0x18c413d821888b7 0x333a13dc70d170e 0x1cc704446d8e4e 0x37843cd88bc8923)) (q (w 0xb3c24bc31510c6 0x127e4ed82ed112a 0x9ea1e4c3c910c5 0x3c8c167427b8ce6) (w 0x1e7443181cf0692 0x161416787851102 0x4c463388bd0192 0x217426d80e50722))))))))) (q (q (q (q (q (q (q (q (w 0xe461768895093e 0x3324153804f1709 0x20c0ff87b70806 0x127e5598cc4809f) (w 0x276a18ecf7d0639 0x1a4c0ae44a18722 0x191c11384491bbe 0xfb404185d5146a)) (q (w 0xc8c32d82eb00b6 0x16e0e7834903fe 0x20c43ed8367027d 0x152c3c2840b1102) (w 0x196c02d82eb10b6 0xd8c13d885903fe 0x20b41d080391116 0x128444383b101ca))) (q (q (w 0xd241768895039e 0xb3c0be88bd0792 0x125c4ed405b93b6 0x2254167805b10ba) (w 0x25244ed405b85da 0x3df40ac405b80b6 0x221442b818502de 0x1fd447381ab13c6)) (q (w 0xca443e87a90fb2 0x28cc4ee89311e1a 0xe451585cd076e 0xdec4c58a6508ba) (w 0x396497813b037a 0x221419988e913c5 0x7fc32d85db05d6 0x33d40178a230c1a)))) (q (q (q (w 0x3944f9894906c6 0x28fc1bd8a651316 0x28cc4ee89bb0f0a 0x144c491813b076e) (w 0xe4515892f037a 0x1a3417c40e5862a 0xb943738ac082b3 0x6e00f80210036)) (q (w 0x26ea00fcea9145d 0x98a010c3150f1e 0x28f20aec2bd056a 0x31243c084a5118e) (w 0x16441a286dd1476 0x9e45b9887b119a 0x2aa452a847b119e 0xeec50d8151120a))) (q (q (w 0x39e20b7c65f03fe 0x197c1dd8487198a 0x5f651781c1111e 0x197c4be849110a9) (w 0xd142c3817c84f3 0xd140be427b8676 0x1a64466417d8676 0x5f440d886d113e)) (q (w 0xd2432f83bb04f6 0x10b471388b3068a 0x110c255804a82fb 0xeec0f1884502fa) (w 0x9e44ef88490cbe 0x3fc19d83451002 0xdf42168111145e 0xeec517833b04f2))))) (q (q (q (q (w 0x10b408880ff0cbe 0x90a0bec8491002 0x2124400807300a6 0x30742a182e680a7) (w 0x12ac23f82cd1172 0x332421484251976 0x78c32f81ff0776 0x10b407f81110f62)) (q (w 0xfe4221869884f7 0x151c44f8a4f119a 0x95416682e71046 0x95632f81ff0776) (w 0x1fe441883eb1cb9 0x9e43d88cbb0f4e 0x22cc0f1884504aa 0x7fc32f80531c4e))) (q (q (w 0x444400817d0776 0x2414517842d01fe 0x39ec5c0425582a2 0x219c44f886d1046) (w 0x107412a8c1d0096 0x9ec21681e3108a 0xeec0ff865f00a6 0x28bc400884902fa)) (q (w 0xb9a025c151120a 0x21b43df889f1b96 0x22e460e84ed10e2 0x12c2108215094a) (w 0x21240be805303c6 0xeec5178151120a 0x10b4088865f03fe 0x28042ab804b82de)))) (q (q (q (w 0x14f450d81511a8a 0x155c6ff4053997a 0x112c289896d13e2 0x164c736416f88a6) (w 0x28ec1a4887682fb 0x9562f1829483c7 0x14cc57183050fa5 0x1f9213dc4db0b76)) (q (w 0x2e246048139026a 0x2d1413d8a0104fe 0x1fd43df8aa91566 0x238c47388390fc6) (w 0xdec4ec8a2f11d2 0xd1419d8df51476 0x9fe67a8935118a 0x136c1ed812b0a1d))) (q (q (w 0x269c5008ad3052b 0x2c02d42b58896 0x35a005c0150022 0x16a008c0db00ae) (w 0x8cc11a826302ee 0x403d8e2e802b 0x347a000c7fb0f46 0x16b44c840579716)) (q (w 0x1ee3eb80571996 0x14220bbc17705b9 0x33ea119c5b907b2 0x345c38d42cf99ca) (w 0xb961ef887285bb 0xbb61e78675166d 0x6da1becaf90edd 0x136c16741b78c96)))))) (q (q (q (q (q (w 0x16402e8cfa859f 0xe861a08e5680b3 0x18621d8c31b1435 0x1a5444e86950406) (w 0x172c78c420386a2 0x10ac2af85268793 0x1e644d543cf8822 0x2ac15d828287b7)) (q (w 0x8343164283841a 0x39fa106c7130d52 0x38ec51942bb87ce 0x104625285f887f3) (w 0x16a210c5c70ae1 0x260098009001e 0x2cc404389731751 0x25342288be70272))) (q (q (w 0x3e085826714be 0x243a009c6a90505 0x50c40542838762 0x10a60e98cb48763) (w 0x28e34783610145 0xd9410986a917a9 0x11467b282f486c3 0x2f8c6588cc51021)) (q (w 0x1066232841888bb 0x164c5338e61177d 0x11ee3f18bf688cb 0x1062243c0f50655) (w 0x164c0be8bbf0e82 0xbd20bec34914ce 0x11f456a42f586e6 0x14bc15d88568833)))) (q (q (q (w 0x383a15dc1331662 0x18c297449180fe 0x2bcc62f40639be2 0x14cc02b807b15ba) (w 0x11da24bc0090fae 0x37c46bc44a18256 0x1dfc46986bd05b2 0x8a43a644bf8012)) (q (w 0x12fe00484bf0e02 0x27ba172c71905c9 0x74c6af44d592c6 0x13760e78f0089af) (w 0x194a273c4011c8d 0x3840ba44ed845e 0x2f82070c1af035a 0x11220bac2cb03e2))) (q (q (w 0x171425585f70736 0x29ec7818ad483e3 0xd8c18b89168737 0xc0e166830289e3) (w 0x20cc41b8b3d0491 0x58420e86408493 0x239456a87e31152 0x20ac3ba84a511d2)) (q (w 0xa5c1a28a7b1ab2 0x302220ec1cf0606 0x1f8c3df8aa9001e 0xafc44b888f1072) (w 0x3e0e7810b0bfe 0x99a015c02b14e1 0xbfa133c8390f7e 0x115473a42ff8b9e))))) (q (q (q (q (w 0xbbc51083b303ea 0x2ba40858e0113aa 0x13ce1ca883108ab 0x1fc44b82b30479) (w 0x129440c82bf0bfe 0x39c456a87c11822 0xdec18184f3068a 0x13ce08589d9145e)) (q (w 0x1dd4474824d11cd 0x107412483971b7e 0x13cc1bc810b0ba6 0x204445f8781147a) (w 0x16441b18a2f13b2 0x13cc1bc82ff0b0e 0xd8c4f88781147a 0x382126c5870b22))) (q (q (w 0x20ac474828b0fea 0x38612886b10736 0x3562128c7e90ba6 0xa2e2e784a50d5e) (w 0x1c2c34d801316fd 0x13c2009c0091442 0x3914015424d849a 0xae57489d505de)) (q (w 0x22b44748ca10919 0x1e044b442ff912e 0x2e7a246c363083b 0x307456a8ddd0056) (w 0x13de18185910b0e 0x120c25482b31641 0xd143e08819001e 0x28bc27b85cf052e)))) (q (q (q (w 0x10543c08a3d13b2 0x13c4085848d0606 0xace1b181c1049a 0x2c8411786ad0aa9) (w 0x3c07082571452 0x60460e87e90ba6 0x276451785910b0e 0xc0c20a8781147a)) (q (w 0x3e278810b0382 0x12a4479827f0025 0x173c3598d590eea 0xacc142835d001e) (w 0x70412684f1091a 0x16141b18781147a 0x294c61d424d8012 0x13c2159caa914fa))) (q (q (w 0x7042c8858709e6 0x832246c781147a 0x1a6c3b38b7f0dfa 0x241ae8a210e16) (w 0x23a420f8b60841b 0x2d0c146830b1ab2 0x13c408585d30492 0xde40e089d9145e)) (q (w 0x9342468781147a 0x12a41a2881686bb 0x1abc6ac82971056 0x107e18184f70b9e) (w 0x198414b8ddd115d 0x107427b841f0b9e 0x9340e089d9145e 0x13c40858781147a))))))) (q (q (q (q (q (q (w 0x9fc3ba441d86ba 0x3c10685cf0d66 0x28f420e828506f2 0xd744f8878109e2) (w 0x93432b85850382 0x387417d400f86c6 0x214c46283451bba 0x16942e784a51112)) (q (w 0x9364ec8a2f101a 0x32c1a2833b102d 0x20e45598395072e 0x17144f188e911ce) (w 0x3a5c2578bb485f7 0x4a1aec9f111e6 0xa1441c88a90c7a 0x278c17d88e911ca))) (q (q (w 0xe2c3804013945e 0x1b6c52d87490d76 0x1a8426282b5148a 0x115c1178407128e) (w 0x231419c80131452 0x17141ae82c506f6 0x28f40e78ad30ac2 0x245c4f8838d0f02)) (q (w 0x205a009ca011a8e 0xd1419d80c70d62 0x23140f7835d1ab2 0xdec0e78a2f0ba6) (w 0x28f46a3891715a6 0x31a2063ca010f02 0xd1419d838b851a 0xdec46281ef1ab2)))) (q (q (q (w 0x12ac063841d8ba6 0x27c4009824d0886 0x245c0e781810ea6 0x28043c08a3d1a8e) (w 0x2912009c585001e 0x1a6c46288c70e76 0x1e0451e86591442 0x28f422184ab083a)) (q (w 0x1e0413d801313e2 0x28046a38917039e 0xdec17d40c7801e 0x28bc32c820d050a) (w 0x1e0413d89f1147a 0x195c6a38917039e 0x1bd40b98700841b 0x28f41c688c5148a))) (q (q (w 0x1a8415a8a5b0012 0x28a41178407128e 0x31c1268561041a 0x9ec4f880130cae) (w 0x1d4c2c28781147a 0x351c48b81cf0302 0x782007c00f1402 0x4e00280c510d6)) (q (w 0x28f2007c363001d 0x5ce3c080c799ea 0xd8c007820d926a 0x2c30880e8801f) (w 0xa6c14e8e5881d3 0x131404a80d50026 0x2c437d81e1058a 0x250441b4013800e))))) (q (q (q (q (w 0xdc41c38d810166 0x2b5204ac009039e 0x20e41f58c9312e6 0x23cc74b8897169a) (w 0x2cc25184c50bfe 0x16c0bb826304ca 0x2546bc8229045a 0x13fc51086590026)) (q (w 0xe3437987190a06 0x136c4ec8a2f0be6 0x17044f881cf02a2 0x14842f485e71186) (w 0x1de43e140138012 0x2b5c68a40b18e52 0x2ad46c040b394d2 0x208442b8dfb198a))) (q (q (w 0xbc413280b301f2 0x2fc16582d904c6 0x22c11680d51cb2 0x1df4058805b0086) (w 0x184432c835d058a 0x135423584751442 0xd244ec8a2f18fe 0x27c451481cf1476)) (q (w 0x17a42f388c30b82 0xc740b0408b8012 0x209409a87e11566 0x396416582e91a2a) (w 0x47404a805b045a 0xa5404580f50a02 0x170446185210026 0x28ec1a489d9145e)))) (q (q (q (w 0x4e4f88a29039e 0xaec045c337030d 0x2acc1028cc510ae 0x20dc52a8b47167a) (w 0xd246c088311066 0x2560e785890b2e 0x12941f585d111f5 0x2bc1058ad50082)) (q (w 0x251c0b388d304ca 0x1bb44ec8a2f1d06 0x18c6bc40418012 0x340208a5b00b6) (w 0x30e435e86c70d9a 0x2541b8837706e6 0x13fc510860d0cb2 0x1bb437987190a06))) (q (q (w 0x1ca426d89d9145e 0x4c4f88a29039e 0x28042cd893509e2 0x28ec2cb85890b26) (w 0x2cc2006c585001e 0x215c04581350c16 0x20dc59e8ab3198a 0x73c1a48d811066)) (q (w 0x12fc23e8c9a8083 0x1c22031c42b079e 0x251a045c72905fa 0x1cec3a582030832) (w 0x183432c80630116 0x11dc14a8a210c22 0x276451780050256 0x164f88a2909b6)))))) (q (q (q (q (q (w 0x225c0d887bf1be5 0xb2c61c82f50d96 0x1943808265057a 0x18c03384bf00ba) (w 0xdcc0028a5b0856 0x34020837106ee 0x276451785f30026 0x28042c485970692)) (q (w 0x73c0a88729126a 0x164c2cd84f113e2 0x162c2800f1476 0x354510865906b9) (w 0x57423a83d908d6 0x19437982d901d6 0x33ec167880500b2 0x230c2f480d314b6))) (q (q (w 0x28a40a887290b82 0x3600483ab13e2 0x34c37686bd1871 0xdc4006823b1a2e) (w 0x27c400280410756 0x16242cb89d9145e 0x73c50084db126a 0x164c2cd8a3d09e2)) (q (w 0x162c2800f1476 0x1ec3e98b17128d 0x136c299856b182e 0x148c6bc400d8012) (w 0x194c32786350496 0x28bc0208371045e 0x115c4f8872913b2 0x13c400680050d6e)))) (q (q (q (w 0x16242cb8585147a 0x166c49a85931402 0x28ec6fa800f1476 0x296c67d4005801e) (w 0x231451e8729092e 0xd8c002400f8a66 0x30741288ad4800b 0xdec1a2833b0516)) (q (w 0x4e2c88587118a 0x1f8c7708ef515ad 0x2b5444b84a50ba2 0xdcc1bb81cf05ea) (w 0x54411c40598082 0x9844a34063871a 0x7dc51a40679ece 0x11a42f5816a8117))) (q (q (w 0x7041ca83710296 0x23cc0e980958692 0x233c4188801066a 0x1c641d98a210cbe) (w 0x48c28585090de6 0x27c403189171a8a 0x18e26d83490a26 0x18c2998d1f001d)) (q (w 0x3e1a48a01126a 0x7dc02c878513c1 0x18e6fa80831aee 0x2be0ff8d3110cd) (w 0xeac2f4896313d6 0x1a1c03189ed13ea 0x14d401c83491bea 0x32449e80f50766))))) (q (q (q (q (w 0x162031c00904de 0x279432e80830116 0x18c3a789ff1386 0x166c2cb8589001e) (w 0x18e2c280050b26 0x24e408e830500b5 0x34643c284db1bea 0x22e29f84db127a)) (q (w 0x22c6fa87851409 0x18c2c985850b36 0x142c9859b001e 0x3b1c48d40638b0a) (w 0x52449e87851bea 0x164c2cd800f00c6 0x7ba007c0050b0a 0x169425288531976))) (q (q (w 0xe2c0f74063901a 0xdec22184ab1ab2 0x2c844218de28117 0x13471840b186f6) (w 0x1fe447488090fea 0xe2c3e0830b0167 0x197c0ff80b1054a 0x20c0e78a2f1442)) (q (w 0xcec1a2837b13e2 0x28a40338a3d118a 0x111c2b085670f02 0xd1419d808b00c6) (w 0x73c4ec8a2f118a 0x17043c08a3d09d2 0x144f8800f1476 0x197c0338a20817f)))) (q (q (q (w 0x28ec13d80be81a7 0x273205fc935001e 0x7fc05940d5801e 0xe2c51087c10616) (w 0x34c0588067054a 0x18c22385610ace 0xdec1a2833b0116 0x35451e85d3118a)) (q (w 0x73c4ec8a2f001e 0xd544f8808309d2 0x22e0028a29017e 0x18c44284631691) (w 0x20e43f1813e80c7 0x23a409c81350163 0x1d0c2b389e30706 0xdec19d828b00c6))) (q (q (w 0x197404181cf118a 0x35451e80638ba6 0x2764517800513e2 0x9ec04584e9001e) (w 0x22e0078a3b126a 0x3b740fa805f1441 0x73c4f880831d8a 0x325a059c103068e)) (q (w 0x2cc61a853305ba 0x60438a84db02a2 0x28f417f84ea8167 0x1f843f18781106e) (w 0x27c4041865d02c2 0x2fe0e789d9145e 0x141c057c3b3015d 0x2fc01785331442)))))))) (q (q (q (q (q (w 0xd1c08180b31452 0x1c5404585990b16 0x28ec002858509b6 0x1a6c108408b801e) (w 0x2ba4554860f0cc6 0x1b943ed8a210e16 0x42c0e789f10f8e 0x2bbc0828b648167)) (q (w 0x7fc13f8a5317c2 0x2fe1bd810b039e 0x1a6c1af83c10015 0x2fc5108a470e16) (w 0xce459d88f30996 0x1cb408588c506f6 0x1e0451e866b0802 0x28f42e98a290166))) (q (q (w 0x28042ca89350f02 0x140078a3b0116 0x23a423d8ba88167 0x29ec590830b054a) (w 0x73c46283450676 0x143c08a3d017f 0x3c51d89d9145e 0x22c50085910b0e)) (q (w 0x351c106408b8166 0x245c0078a011476 0x144c02540b38116 0x34e4f8804b8be6) (w 0x23cc35682b11641 0xce42148f091b26 0xfc46283e10432 0x1e0434d8e65147a)))) (q (q (q (w 0x1c2c307805f0cc6 0x13a451d80d31442 0x2a7c0f540d381ea 0x28f433588c50672) (w 0x161406980d58f02 0x245c0078a3b000a 0x2cc2ca89350116 0x364c356830a81a7)) (q (w 0xf8410c88e31e12 0x28f41d9803f179a 0x1e0434d8e6503ea 0x1c2c307805f0cc6) (w 0x144f8842d1442 0x2cc274800f1476 0x28ec2c280d501a6 0x28a40458917001e))) (q (q (w 0x70400982c881a7 0x3c51d89d9145e 0x4e06980b30b2a 0x51439884410af1) (w 0x2b54479847d0d4e 0x29ec59082a50562 0x231419c83450676 0x28f44ec8a2f0be6)) (q (w 0x27c42ab87810012 0x142c285130026 0x22c48b800f1476 0x165449a85910b0e) (w 0x28aa009c0d30166 0x4c01c800f0f1e 0x3d449e856c8117 0x29f40ba40b38b0a))))) (q (q (q (q (w 0x219c0a78d431132 0x17041d9839115e2 0x14d468c870f150a 0x280c26d826f0192) (w 0x2f043c780090e46 0x3c00980b30b0a 0x27ca059c08b000a 0x288c48c802f00c6)) (q (w 0x1e3c4ee8a331406 0x4c0458bc10302 0x18e0598005001e 0x16140318d5b0ad9) (w 0xb3a031c013001e 0x346401782690e36 0x288c26d8535127a 0x1c8c01c878f1406))) (q (q (w 0x40c05740b38636 0x24dc47089190192 0x1614059878f1406 0x3c00280630636) (w 0x2fa031c08b0026 0x28cc4ee85910b0e 0xc6c5e0878f1232 0x3c009808b00c6)) (q (w 0x14ec4874005800a 0x3e3cd85c10692 0x1e6c009c785143d 0x24f407a800f00c7) (w 0x3e79e800904de 0x3e0078d5b1e79 0x24ba045c34909c9 0x142c2878f001e)))) (q (q (q (w 0x2be5e38f3a801f 0x20c0a184611a75 0x243c378834913d2 0x2bc0e540b3925e) (w 0x20c40158384815f 0x34ec18185df105e 0x10540a1837b0a76 0x16742c683490166)) (q (w 0x28544e58a17125e 0x4c48786f10072 0x14007878f06c6 0x24ba007c79b0636) (w 0xf3407440138f1e 0x4c41678d3312a2 0x346438782690e36 0x136c0648535127a))) (w 0x3cf4015c7230072 0x167 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,65969876607802838155950695660552364073),(1,16979255381),(2,968327252440260661),(4,163),(5,14631420108),(6,77078171576403299642450077),(7,9187446908945145798709),(8,7674638256168252833927),(9,16711123040),(10,69821812514896399675121796),(11,68008054787536537946587164),(13,1866192151478474986872263139205125),(14,1261025489527685125),(15,876608),(16,16711123008),(17,693328631907169929454030012421),(18,9887797135016103903245),(19,8117540287063797243956),(20,262470492258846274375459053589),(21,75263749806794126671413301),(22,4219253760957356236317245979197585),(23,15369674953),(25,564563529583925776382690467982),(26,123709488275657),(27,1012719580152844824450391343129),(28,2040039),(29,846835615589746799793427546137),(30,15504023604),(32,170158797699029965600570773317827646890009),(37,41210428966237358146481997438026948649),(38,10551960982613844508679),(39,19084571779725703922560662339504093082221848504285007316140036),(40,314468810091766587698415312928),(41,614083849356421307383543144489),(42,1040455223410811033),(43,7969952819826344042629),(44,1393940870750453478199875775019639134916780057),(45,9798992004),(47,139103724937380),(49,16711139424),(50,1107994922492248199),(51,9150625517982573060309),(52,609136323133350497794323972231),(55,15237582622516415488022),(61,631415616694129672019758039197),(66,136353803935839),(67,178283314408939000453610389508),(68,4381522934052627903213456376086673),(69,38388006882157006342717460),(70,139654687866904),(72,2576128491969815615465634470051868),(73,7969700589106730508421),(74,1961815805537148188081408148532645600913697643776337944617),(75,65289853509024612403519621),(77,110510113595432),(78,76472970765273749857050711),(80,110511187370024),(81,8449410521610939695156),(82,7379382251952721133609),(83,1207024624592855044),(87,2398346968101550194705),(88,589390163151597349977310011418315700977670),(89,616560638417000778310676545589),(90,1540284404982276118),(91,76167935017930529062690840),(97,13134568225872583925796),(99,9372062935482716561437),(100,1121517267924459716),(101,12986944728737325260817),(102,4949472509238775234883043886080148),(103,119996218070688392208777220),(104,467994533489602041545992814728),(112,1728750012462785400515650242660890895220494952491670306844),(113,10367633169960086642720),(114,1135044003617234969),(115,4706091021635264689054720682377348),(118,16644579454),(119,4686036011752366972993),(120,9335083923479846879284),(121,1139533865390080096),(123,3468379716619109343251),(128,172881056634404904272801227475779668123673),(137,20771337599837721755763337266649415684),(138,257515709381282286892631638024),(139,172881056634404904272801227465333502320657),(140,7748194943147648823083879971110956),(141,86321663205428),(143,117107988783156),(144,7342241041083630362646),(147,12987070831177568575520),(148,86321663090740),(150,117108525670452),(151,117107988668468),(161,123155503390753),(163,1116978479695929377),(169,954878033323925636),(170,9002997515050206601364),(172,7859159749997756579892),(178,117112150016204),(180,1108012517094449353),(183,74961592138863465479716936),(184,262466865186185465618499870747),(185,9335169447335297458205),(186,115460348620828791330816051),(187,7748474770410060284051),(188,1031444175261311109),(189,986394433817002141),(190,8458074319959292453412463599534124),(191,210015244525627),(193,5132058767558347808823805551616052),(196,8052730660229118212312928069328921),(201,14905446628856040898589),(203,64382863906313925882445969),(206,76772397918730644395302936),(209,257511175503540295367743766536),(219,4949482412759089477387345653194805),(220,1261030437330010129),(225,4362502177),(227,11806479192864413949969),(236,68010268680586249578455185),(238,4686035992508765798432),(241,628949711433878560671468527636),(242,4612122914324513988633),(243,1040449724912705683),(244,9335092958719869878472),(245,1040449725517078681),(246,309514329740872973494287368224),(247,572010484359241776),(248,3568292112821534112499934936021202642653323305),(249,70125999554385140944257157),(252,2535558721303479567159450054754309),(253,89464348029149190027550728),(256,2109620683221846651329439890481184),(257,37783433336941040000999469),(259,1585336894333091865),(260,10773389486384832880644),(263,1013431976379170969),(265,125905692565556),(266,99135754568062822179741766),(267,125905155432500),(268,774709854475821097),(269,29319845655362830996938769),(270,1026915284114505769),(271,119860929085644),(275,31435650370187261385113608),(277,2576175536713622932381563565350958),(279,15503515688),(280,8781505959783715446919),(281,8449581680390233628820),(283,1035923583015108649),(285,9150584978438899777668),(286,15975317252734615683097),(287,115465624213968196416708655),(288,38387453493361539474243616),(291,29231426687488808817564277442019774767108844896281),(292,97020208170713515693719577),(293,1148548762098712766),(295,382498151756759435198178190410558245904404),(297,1107983374934859815),(298,1117016417613045964),(299,17614096561584327188257083269163991089),(300,307041168527758110209454997532),(302,8458299659199629918008132288028713),(303,8032705744873831707122461506551840),(305,102266259734690),(307,15975173130948329078804),(309,114859759342613973703311405),(311,9187478468785342161058),(312,56497869158019043824793587025449263124),(313,63144820480370397701593152072028954656),(315,1013428127551529113),(316,3300654585889090928969156612836980741860638724),(317,9335169512216416821405),(320,138554371768461),(321,15033171992),(323,37782326446710080351412253),(325,38387195238936259928244256),(327,37782658519626953905217568),(331,314465182133603519358027694100),(332,3579078225699197419549),(335,4686036004053637832729),(336,3925099952609621029030692009547774545323360284),(339,1387177408666705956),(340,40878426359450087458611458900663386260),(342,8781690634309627207881),(343,517282369375186869726752533728843304239136),(345,8458787381582317729345535205687316),(347,106115355779234),(348,102266460979345),(351,29319919473846178935898120),(353,68010268698601747129802897),(356,16980574334),(360,572025878663045185),(361,1466420),(362,9002853371271070253108),(363,1032474032692810695355735900166),(367,16643522612),(369,8782540869556344792471200375939080),(370,8449581681490282053765),(373,3209972179399069605907),(374,1031443075682607240),(377,426024),(379,257513593465923039463133675537),(380,9002857882567748780084),(383,130568674459805665699946528),(385,2398355985198288732180),(386,972895731106521223),(387,15385147566806989971524),(388,1581108),(390,1253428),(391,1121514519010656351),(392,2576175536713327825012629216698421),(395,1253416),(396,15638011944),(399,95044101629423264749338153777749519144639299129180168),(401,18135842833758628912242693),(403,1135025313731870844),(404,3579060206902842753046),(405,5111711971772292256281481385705525),(406,314474552489441271389002047513),(407,9372062935482716618805),(408,68725181423645),(409,39553304301884672546131437626621137573016617820178),(410,11806353092076122742801),(417,1711436584052023325),(428,69219305198682468769243342),(429,1139514621251829812),(430,2765624556766043235063649273104542537233989657),(432,76473007492139706985095220),(433,2039848),(434,139100905775156),(435,10330568516987066195975),(436,1135012671898640437),(437,983009018693486852242999001106),(439,1013428127953821748),(446,38387896273750158727315488),(448,986374640124461203),(449,38387896201690913408499734),(451,140200551743650),(452,9003024536647970824339),(455,14020088505352818434077),(456,9187446902900583858229),(461,519972560299817519759766127567471764783148),(463,240182432915918712263783161878),(464,1387177408666705940),(465,8117549285463603519621),(467,1540300898059345987),(470,119688342092276803060727874),(471,950348591616016516),(472,3568500385237318224431173835825506336647749657),(475,8322211925),(476,3579082729298825060374),(478,1950128462002356249),(479,1585335794821455904),(480,9335151509363181977757),(481,923344037020311688),(482,11953868503918762827780),(483,4021840607618468773892),(484,103367843513969610435272711),(485,1032512118910716586802417246261),(487,347129224992735438205502181885393776066694),(488,9335025395928023670917),(489,12986944728738264948768),(491,15089999660526313381934),(493,1139534415010627648),(494,7674683292164526555269),(497,1026932878649892996),(498,1026937276964839556),(503,479170744280076426255796091080669873537065),(505,262474421489161483201370275844),(507,334873742567327671813788356026367459196953),(508,1711506409751666741),(513,89464237222577361268318233),(516,8191327264457945718919),(517,8458299659199629899992081759641641),(519,1044962122311327879),(520,1585320401323024457),(521,14020088499305101885472),(523,53332153114649),(528,15385147560759608909850),(529,4686035992508765741081),(531,11843381705806361255968),(533,9408839394920943370390),(535,7969952819276588228761),(536,33551455035463848864268334),(542,32946918338680239438708780),(544,532374972757682964120619630737),(546,1513259508011958288),(548,15053020595190753755202),(550,309517049787042104611669819408),(552,58488567378209362339718681320772436000),(554,8458391277339162060600403902660633),(555,15638257704),(557,8032705750616561405189478536462368),(558,1002837821204430749560088313888),(562,1032552009625728512242911510572),(566,1148544913740734662),(567,84627131806907362793652232),(568,9335083938325132976273),(569,139104865665236),(571,8449599695888791535749),(572,14093884498192760496175),(579,5111711971772292256281480848121877),(580,7933059331129169125523),(581,519972560299795235629690440237428496515116),(584,1480779323962796200058800211902473),(586,435582200996410978102041023924234304749593),(591,1932097571758088224),(592,8449599695888791609477),(598,309515538777373061912037949457),(601,262472305868950137102397882384),(602,8560302678328783478946),(606,15384998935372755279892),(608,37783433323410446352719904),(617,9335020892328060756020),(618,69219120722232883017269396),(619,7563957790077264994440),(622,864774697848676377),(627,8523368657784785150148),(629,3568292112821534100119627774984186879459794973),(630,1148545463832068136),(644,990910679573102740),(646,14130777953351474946080),(648,9261364524272049627284),(650,3579060207452598640665),(653,41211017331939319483696475488218448020),(658,119687567144357779625836585),(662,1013428127551529110),(669,38386863053417298377515028),(679,8412152194057900466201),(680,1130524467044843668),(684,5152261935697389953410177455005721),(685,63473212966837899587181743815665393708),(692,1531276106215890964),(694,136903425753172),(700,628947897159993720095716720790),(724,1117016417478754461),(727,9335092958719668560078),(734,11363757328498919055401),(746,4612122917624860950560),(749,38387232159456451411697686),(759,15385147564608570695757),(762,628943061641223229214865694773),(776,15436906723),(779,12986944724889437282336),(787,4612100396326712680468),(793,8707894651364685422644),(797,314474552969101674194794111049),(804,9335025395928627650713),(809,1148545463832068262),(810,51178016225478991900676069276831260692),(818,4612122919274396745760),(820,15385021453372368724041),(823,37782510824075525559132180),(824,49183545467200383874201322732220628996),(828,12986944728737727979552),(834,136354073288905),(835,107),(837,76775349870719781553152165),(838,16443416628),(839,16443547700),(851,8117414155484079988869),(860,9335025395928627650612),(865,134698496589876),(868,28413151353713248545480726),(882,3726625148993387438105),(884,1878068121400131634),(885,1148552610657673382),(890,9335183032362355490978),(901,16980549732),(907,1139537709519003701),(910,15385147560757058314260),(923,8117553797861739757620),(924,9297843628468399939605),(927,8117526774615043514420),(928,1711436584052072507),(936,584376917663376681140766351505),(944,574474001627545014367587459225),(945,122608030015634),(946,1040455223679312073),(953,106390084249001693230407705),(955,38387232159450403762200638),(963,11363464594522804396052),(964,13023838211936069525533),(969,1711437685778513980),(977,14648255077280830267396),(980,3514711),(981,572025878662783005),(982,122060220833945),(983,1751958533056086060),(984,1823994134176776196),(985,1842008532686258180),(986,8052809885368284702762095335383058),(988,945888953394594157173219557438),(989,517285692445210994337682371364177278681104),(990,11363433067675876794373),(991,3547445),(994,11806353092076257017881),(995,84633957858827069777190932),(996,3318029),(997,24483625863555102978187268),(1000,3481873),(1001,614084758375580238029186572422),(1002,207993875794555023565875363844),(1003,1148536116775346377),(1006,16644841598),(1008,3514649),(1009,3547417),(1011,1148538315932352583),(1012,3350811),(1014,139654687866976),(1015,3547421),(1016,3383583),(1018,3547423),(1019,3252517),(1026,126457260597391),(1028,3547433),(1030,2515281262251981731506388558430236),(1031,15790975927630359339028),(1032,14942340130748496445506),(1033,1819512527466643500),(1040,1787965337157812228),(1043,257520848017045989606123896840),(1044,1860056472475123774),(1045,38387453479834795660148768),(1052,3547457),(1053,3252549),(1054,46525129998359798981596954183455735833),(1056,3318097),(1063,3514697),(1067,14610298737421724516418),(1072,8376949633909195151592244694401028),(1075,13134545706772720951337),(1076,3481897),(1077,62870636581019528467644549),(1079,314466089898014508338584485908),(1083,628948498966022859168418275348),(1089,8707908163811694452869),(1090,2515281262251981731508037960089628),(1097,11806479192864883712025),(1101,14021056788617746849869),(1106,9076811516241478590614),(1109,3481959),(1112,127558852821167),(1117,3468379739159299039239),(1120,1135012671898640540),(1121,1148554259388358860),(1122,572010483352567861),(1123,572024229395562561),(1124,1000352270494106844472881258528),(1130,1040455222470844551),(1151,3449175),(1152,8523368657784918974599),(1155,51177427936563469212387987540404125700),(1156,29319919527907518889558048),(1157,29319919527919614859722784),(1160,1148541614467752086),(1168,572025877857476637),(1169,138552828133500),(1175,138555176222816),(1181,6896281736338326593711902633959430),(1182,1121517267924459668),(1183,1720444885033271343),(1186,1121518367436087446),(1187,136354073264332),(1188,2039860),(1191,136349710737540),(1196,240188780772654411993527296020),(1201,1031444175731146949),(1203,73752444949314405024374917),(1205,972895731307823239),(1213,14499438108649850052614),(1220,38386973855492675073212436),(1221,38386973855493774584840214),(1223,38388006895661207014055961),(1226,1148538315999994006),(1229,65289669010057028514914437),(1231,8523368657784785150085),(1243,29319919527907518755242016),(1251,4612235510914549817373),(1252,27808430103891370167140360),(1254,17114792060),(1256,12987079838376621506589),(1261,136349240836228),(1263,2150190453584585897409895756611588),(1265,1720444883154198590),(1271,8449599695888791928980),(1284,2576175538225075449395465035399212),(1285,118761685827731),(1292,11363649245956354228265),(1306,2535558721303479567159450793091080),(1312,12618036868861838114889),(1314,626473226892776360596723966005),(1316,436896997979660308),(1318,1720444885033271358),(1322,3416421),(1323,28412966809682178847457300),(1324,28412966809682178847457288),(1325,136353871487108),(1326,1540284404713701401),(1328,9408879927867479834831),(1329,3383639),(1331,3416445),(1332,19647332235247982129446932),(1334,37783433323428041827393568),(1338,1540282755446104086),(1339,14056914437307206746182),(1341,314470321470415540720478142508),(1342,3383679),(1343,4686035995259021303868),(1346,9003002018649833971859),(1347,3468379734762661847065),(1348,38388006873149807692054560),(1351,977386677893398592),(1352,119307279958088),(1354,1103503968993730758),(1355,8560302678878136598664),(1360,1724931989905735712),(1364,3416405),(1365,29319919527918515348176916),(1366,1139529467276009619),(1368,37783433305411993916112928),(1369,3514721),(1370,2892097),(1380,99135643833552435346219033),(1381,628949711360505988119847649435),(1384,3514653),(1385,16980549716),(1386,262470492037476332793191841836),(1387,262463238002884740209696759812),(1389,74357940935342691024519315),(1390,7933005284632488460420),(1391,14942245541958624911366),(1392,10330361346456203501573),(1393,9335025395928627650708),(1394,62870636653085369849487502),(1396,3416373),(1398,76473118312215738227761288),(1401,7969952819276588228755),(1406,3383655),(1409,1607802660835196936),(1411,15237582613719651172374),(1412,126035128835757662777286697),(1417,37783433282875301464145940),(1418,136902620446792),(1420,136903559659584),(1422,1878069769794920477),(1423,436899747228958745),(1424,572017632325673008),(1425,1585320401323089985),(1427,3137879),(1428,38388006895683750760792096),(1429,1144052852139499615),(1431,4685909893919564873760),(1432,1787965337627713540),(1434,127008962699399),(1436,8560262144832491298952),(1437,2398355975300804935697),(1438,3449113),(1439,4686035992508765798425),(1441,1441221704109391897),(1443,3449161),(1445,38387896201692564689485856),(1446,257520848090832965900962103304),(1447,136899398729752),(1449,4612100396326712680473),(1451,314473645684265489936201023517),(1452,3449129),(1453,37783433354935644885319712),(1457,37783433305410893599178784),(1458,250079908047615781915729231880),(1461,38387896215219308503482400),(1463,436896997308571656),(1467,15385147558008749203476),(1469,136903425425472),(1470,1116971876787560489),(1471,626471413061253001856599474333),(1478,136349642924065),(1479,38386604835034561826332697),(1480,1531274456545517588),(1481,136902083592256),(1482,38386973855486076594102292),(1483,38387195193896964582613017),(1484,1751958533525987372),(1485,2398355975300804952081),(1486,10330613552982870114321),(1489,29319919505397767626555414),(1492,1783483730447679532),(1493,38386973864499874327928857),(1495,1720444885033402430),(1497,37783433354950489835978772),(1500,70125556787483129102409863),(1501,1720444885033214017),(1502,4686035992508765642769),(1507,2629913),(1511,11363577184513824161817),(1516,69288118900976797830923147639467089926),(1518,29319845686869884097691656),(1520,1720444882952634419),(1524,106389051217826614702506001),(1526,3468379745757778149401),(1527,8215069157966257656968425051930630),(1529,1581096),(1531,119996218156275477900427289),(1539,10330505466592283009046),(1540,10330559516384881221654),(1542,38388006895682650913603616),(1543,4686035998008135876640),(1544,122408425186410819356295234),(1550,123314344747336099095494722),(1552,62871559003799854209179781),(1553,89464348038143194538647559),(1554,11363757328497979400217),(1555,3137817),(1557,7748434234164989026331),(1561,11806479192864682352657),(1563,16710631448),(1568,15532302638996890222600),(1570,563000535318749216),(1573,12987070831176427241489),(1574,107598235323386772274356229),(1575,262470492148165809933201719312),(1577,10330469431197724491796),(1578,25390246441303524251942918),(1579,9076798001594171465878),(1583,8043748802220925706402),(1585,572024229395660865),(1586,2535563673064374704558034179661849),(1588,4095636594410358423596),(1590,5679282685921314877181950060199942),(1591,65803925514002631188525785215066701853),(1593,168797668231353639991157475904853425307652),(1594,210015244607582),(1597,1540282755445891091),(1600,871611341004838065631303827472),(1604,11806488233050628382752),(1609,1441220604597854240),(1610,604181237950603220591673122964),(1615,96717939678192776861974537),(1618,999917878962102407),(1619,12986944727637142274071),(1621,38387896273767753061204000),(1625,1720444885033402462),(1627,1589788262325731336),(1628,4686022485558174384160),(1629,14905446628855839596585),(1632,136904230830144),(1634,1585320400450560032),(1637,1148538315999994054),(1640,12986944728737324933137),(1644,16912449588),(1649,8486470664937689784454),(1652,309514329740872988338164072470),(1655,6493974569610265034833),(1656,14020088513049064382509),(1657,1585320400987488321),(1658,572010483352510493),(1661,9076770979996407218326),(1666,46525129998359798723265975957856714777),(1668,1022438075987951764),(1669,1261055728781828104),(1670,4612122917624860639254),(1671,114859759342597481028755488),(1672,10367642179909597126688),(1673,1585320401457225760),(1675,9003002018649834406021),(1676,9187469459386929922181),(1678,232759023736076107084845989908),(1679,8117540287063193264261),(1685,70126220946839223790018693),(1686,9335178530960543547549),(1687,13134550210372281212969),(1689,9076770979996205965462),(1692,1441187619047546897),(1693,1441221704109490201),(1695,8597146621932096512134),(1697,9076770979996205637767),(1698,119311306506264),(1699,1139528917520195737),(1701,1116979029519540358),(1702,65894427067769522454855813),(1703,16979787800),(1704,8117288054694580748349),(1706,8276094660117651752209828521984032),(1707,1144037465621504206),(1711,7563957791726800871560),(1712,15975317252734615625745),(1714,3568500369119495732698076815473187578810990617),(1715,11806353092076257116189),(1717,232759023736076107085114449942),(1722,262470492037476332790977060868),(1724,968378385436033174),(1725,139653010940109),(1728,96718677692073663508422681),(1735,3800466176181677531144),(1736,3800466176181677662233),(1737,1071984268623061157),(1738,1441187619047645213),(1746,12986944727637813633041),(1749,16980574304),(1752,122060287959187),(1753,11363649242107862130708),(1754,20771398479259925572409333558976823340),(1756,17613609744133712665672854680073576454),(1758,12987651859851130929184),(1760,15089819494548301324294),(1761,990909029500002437),(1764,1540300897388216345),(1772,10330568534581466963993),(1776,4612122914324849532953),(1778,11363464594523139940357),(1780,119688342114800850189107244),(1786,572025878662881333),(1788,63473212966837899587181743815665336364),(1789,1783483730917580844),(1790,14093884496543895789647),(1792,126034243319974085320417305),(1793,1135030266232430748),(1794,12618144960200965808201),(1796,2150098845719447346883892655210500),(1797,1000352269719158943043914375200),(1798,871608923411475771952847912968),(1802,15089828501747556081668),(1806,14905541226988472623148),(1808,435579043897361968613270922097335309008913),(1817,66498779238544706290983045),(1819,67405252188283597323616392),(1820,119687567144357779625852969),(1823,93091014645392451370721300),(1831,1148544912062988454),(1832,1540300897656692758),(1836,1148522370530853014),(1837,119688268305299409180672066),(1839,15089733919010300411908),(1842,1099008066954502340),(1846,14020088505352482988085),(1847,15385147558008749203492),(1851,9076811514592278274198),(1854,4686035992510108016665),(1858,4686035992509906690073),(1865,574473699433001609407595872390),(1867,1117002668414541833),(1870,1261055728781828116),(1871,2535563671855448907461402672087084),(1872,1117012568047149199),(1873,17114792032),(1874,19647332235236435579535368),(1878,2072640),(1879,314470018906806646047871598609),(1880,136902083084340),(1892,15638257736),(1893,314465182650125865319953457184),(1897,84633957858852360759353369),(1899,28412966764657727915630612),(1904,240188780329932554224498057238),(1905,2150158270771006118245676664365097),(1906,1002763471934451529142858489922),(1907,12986944719391476154397),(1908,11806488200064071442464),(1909,515044718533180521813973803150),(1911,70125556787483128968192145),(1914,10330415394599735599109),(1915,419244659253953566905695262797196106547206),(1918,11806208965891655467037),(1919,1013427027301343385),(1922,15089733919008555704326),(1926,15237582618667453587521),(1928,2150098845719558013830939430526982),(1932,12618036868861837647879),(1934,16644251712),(1937,4686035995257544867872),(1939,968382232652865668),(1940,972894631259168916),(1941,1010196854899879905402200621122),(1943,118207835963539),(1944,1873567268337057817),(1947,257520848090801439051752808456),(1948,76774611528019490816663605),(1949,11806208974137992618001),(1955,1035942826683719814),(1956,4686035995257544638493),(1962,1950094376940412945),(1964,8707908152267560771760),(1965,1441187618913329169),(1966,886471457400942560273295024160),(1970,12987070831176427577376),(1971,127008962699471),(1976,1040450275608535175),(1981,571997517233665424539738456211),(1983,9039863975001919627396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755209 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6c496859f0025 0x3c00285850166 0x119c048400f8636 0x2e341bd829f1696) (w 0xd2448b89d9145e 0x6043ca8a3b0e7a 0x1f7400780051436 0x4e002800f1436)) (q (w 0x2461cb8bc70f8d 0x2ce00780051b55 0x28a470082ad13e1 0x1ab41368a7b087a) (w 0x29f45748baf05de 0x17042ef882f1062 0xdec14f8d3b0606 0x1450d8b8d10ee))) (q (q (w 0x1da448b810b13b2 0x4c2ce858d0692 0x1f7400780b31476 0x4e00780051436) (w 0x2fe47981bf1695 0x58c062825b0655 0x2b46af801101ae 0xb04243808a81a7)) (q (w 0x2b4069838d0546 0xdec05f8a3b071a 0x95451e84c30e7a 0xd242e085e30bca) (w 0x22e0ea87951476 0x130c4a384e1041d 0x75404586090972 0x286c009808b8a7a)))) (q (q (q (w 0x4e0078585000a 0x17042f2853b1479 0x24d448b8103068e 0x34e3ca8a3a817f) (w 0x286c2988a010b3e 0x3c0098935000a 0x20cc0998c4081ab 0xd1c3988d3b0a52)) (q (w 0x2fc48b8103028e 0x280426d80051436 0x3c00989350b3e 0x27c404187dd017f) (w 0x28ec2cf8a01006a 0x245c49a80d50f2a 0x3c0028a1b0026 0x29a472f844881ab))) (q (q (w 0x1c40f1837b0bbe 0x27c451e80bf00f2 0x168450080350f16 0x1e5451d859f0b1e) (w 0x51c1a389d9145e 0x4c49a89170206 0x1c600780051436 0xd1c51d84551e61)) (q (w 0x1e43c18a3c80f3 0x28044f8859f1476 0x35403885310a72 0x286c0098935122e) (w 0x44a038c00f000a 0x6b40268775091e 0x61441787f114fa 0xa5c6ca80fd021a))))) (q (q (q (q (w 0x28bc2e081b506f6 0x16840388151068e 0x4c49a80b31476 0x280403887ad001e) (w 0x24d40598a3b0b3e 0x286c3ee800f0026 0x2822002c005001e 0xe840ba876d0b7a)) (q (w 0x214442387bf14fa 0x1cf4041865d084a 0x240c4d983e706c6 0x26bc4d489a51376) (w 0xc54793896b060a 0x3d406483b30072 0x2a141c88d43127a 0x161468c870f0056))) (q (q (w 0x170400484db0e46 0x3e3c7800516f6 0x4e4d785931375 0x143c7800f062a) (w 0xae0028eac801f 0x13a009c0131355 0x20243df8a5514ce 0x225c447810701f2)) (q (w 0x12bc66882bf1dc2 0x13e18a8012809b 0x1400785350056 0x1e3c002804e801f) (w 0x242c2800f04de 0x13e1a88786801f 0x1c600287530041 0xd8c43380831605)))) (q (q (q (w 0x2c4d883cd1352 0x17a41d980f512c6 0x32449e84dd0bce 0x26f44d9801304de) (w 0xc5400480390b0a 0x3c0028071169e 0x26e2007c0051982 0x1c6002801397e6)) (q (w 0x1e62528aa11bf9 0x27c44798e971e6d 0x27c42998d1e8167 0x73432f804c817f) (w 0xb1c677404d80fa 0x19740598b4d03ae 0x184206805d1452 0x1761f389f10106))) (q (q (w 0x18843118f471eb1 0x2b2c15b806709aa 0x3cbc0bb838113de 0x17402d811d05b6) (w 0xbc2508a5b0a5e 0x2439884db0e32 0x75c1ce8e3280c3 0x26e42c2804d11e6)) (q (w 0x28844ec8a2f000a 0x166c49a85931402 0x28042c280bf1476 0x28ec2cd89350b26) (w 0xf0c75080d88193 0xb1c251811d0702 0x2d3402d80a503ae 0x174041865f0166)))))) (q (q (q (q (q (w 0x315c29789f107ce 0x18451080c914b6 0x24d400289b90b0a 0x164c50084db0b36) (w 0x6f403885d30ed2 0x28ec50d89170e62 0xe6a02ec00f0056 0x2ba453e83a1009e)) (q (w 0x3c140b087db0fb2 0x6f439e80790892 0x2cd451440618106 0x2764517804300c2) (w 0x126c24986da8167 0xadc26a86210c46 0x5dc1c089ef1596 0x16c08e82db1e5e))) (q (q (w 0x12844f88a5b0166 0x1da426d8719005e 0x2ce0048a3b0e62 0x2a41ab87630331) (w 0x4ac00381d71c66 0x23cc02680be800f 0x1e4ec8a2f000e 0x2d940b08c2702e9)) (q (w 0x112424f8806817f 0x41c07c8f050ce2 0x1845148235017e 0x6f44ec8a2f0086) (w 0x18632f808303fe 0xe042f6849d1c6d 0x18402d80a5023a 0x13447981d7058e)))) (q (q (q (w 0x1da44ec8a2f082a 0x13650d891714b6 0x2b74030c38118bd 0x14cc29583050fa6) (w 0x1c52d804d13e2 0x1746bd80b31442 0x144dc85850e62 0x166c49a85890b2e)) (q (w 0x1da42c98a0109b6 0xac51d80710ba6 0x240078a1b122e 0x1400789b901da) (w 0x17842f18358800f 0xae3cf89b8801f 0x1c3cd8007000a 0x144dc8313000f))) (q (q (w 0x14a42be8946800b 0xc6c002404d9a66 0xe347564005800e 0x16e42d6800a800f) (w 0xd041a88ba880bb 0x1ec2dc800a80e3 0x24299800d0fae 0x35ec02b823a801b)) (q (w 0x353203dc4db0896 0x26c1ea845307f6 0xdec4c4409b80ae 0x1f6c38e89cc8167) (w 0x17ec1398600817f 0x1f8c5338837112e 0x1242064c7db0fc2 0x56c0b0828d026a))))) (q (q (q (q (w 0x225c41c87e3072e 0x174c10383450482 0x140e788c506f6 0x2ea206ac9f113b2) (w 0x2d0c1468491019e 0x90444b88390fc6 0x174c10383450676 0x3e40e788c506f6)) (q (w 0x28bc00280d5020e 0x27c450d89b913b2 0x223c6538d80819f 0xd245bb815b1062) (w 0x144ec81cf0192 0x215c0d3836a81ab 0x3d9420883bf0082 0x1060e780c90bf6))) (q (q (w 0xddc2488ad702bd 0x299c6c083991a1e 0x10444b888f1072 0x32406a810701f2) (w 0x28f43c08a3b0692 0x27645178005019e 0x27c450d89b9039e 0x230a067c91717e6)) (q (w 0x4cc0358c571672 0x28f405f8c5302c2 0x26e40e7853319ea 0x241a06ac7310206) (w 0x11c00d87bf04ce 0x30240b088710512 0x12041388d670732 0x17ec30088310fb6)))) (q (q (q (w 0x3545008789097a 0x73c4ec8a2f000a 0xc6408189b9068e 0x47424480608037) (w 0xc1452d805b0a56 0x136c299809b0e62 0x6e004801b126a 0x28ec3c080b31479)) (q (w 0x280408580479bc2 0x26e40e780050036 0x2fcc50d8917019e 0x2aa45c88db28037) (w 0x81c51e406195d2 0x5843f180bf112e 0x6c00289f10106 0x245c0818a1b038a))) (q (q (w 0x28f467a8eac8137 0x2ce49a8a1b0f02 0x11ba05fc78d1371 0x32ec3e480a700ee) (w 0x2fc33781c71126 0x62c0c78343071e 0x28f43df8ad111ba 0x309440788310fb6)) (q (w 0x28ec1a9871d131e 0xbc51081ff0166 0x24d40e281030136 0x286c48b8a2f000a) (w 0x2e5451e409b8036 0x100c21e40a78f02 0xe843ab8f6515aa 0x299c4348897009e))))))) (q (q (q (q (q (q (w 0x1f6c3ef87e315d2 0x25640b085c50b9e 0x3b4059c73d0106 0x27c40538a3b037a) (w 0x245c4ec8a2f000a 0x296a053c01b1436 0x251c1e28d330032 0x31a42b0883b10ce)) (q (w 0x12a46598ad500e2 0x2f842fe869306fe 0x29f444b8db30eae 0x1f8c5748a5514ce) (w 0x276451787db0fb2 0xd042e984db09d2 0x7fc39e8b1306a2 0x16a00cc731000a))) (q (q (w 0x355c02b87d31e5e 0x1cc462b8d33009a 0x136c299830500f6 0x23cc00c8156809b) (w 0x12dc21c809700d6 0x296c02b83d507f6 0x28ec03d804d0266 0x288451e81bd04f6)) (q (w 0x10540178533001a 0x286c48b89b9014e 0x28f200cc09b0036 0x18043c084a503e2) (w 0x32441b88971476 0x25640b087e10fc6 0x28bc00289f10106 0x28ea03dc1cf13b2)))) (q (q (q (w 0x3451e8df504f6 0x286c48b801900f6 0x1c200cc09b0036 0x29f46038b31127e) (w 0x303c44b888d0fc6 0x6f408385d3040e 0x3ab451d80ed00e3 0x2764517800513e2)) (q (w 0x32dc103407b9372 0x5fc4ef40a7837a 0x2fe40088e30486 0x15bc3ff87f10351) (w 0x315437482430172 0xb8434989df0052 0x2c2412e82a710ce 0x80c05f8ae914aa))) (q (q (w 0x1ac51488f30c1a 0x353427380970cae 0x11f41fd84b7086e 0x296c02b83d508a6) (w 0x6f42e9804d0266 0x28f451d81ff0e7a 0x14cc006827b1442 0x1403d8415005e)) (q (w 0x13a450d89d9145e 0x7c2014c0f9020e 0x2ac446e84a51072 0xd2439e879316c6) (w 0x225c09c80b080af 0x1ee0e78207014e 0x1ec4058cc931c15 0x301c44b81391072))))) (q (q (q (q (w 0x28ec06483490082 0x20c03d8a3d0f02 0x2764517800513e2 0x37d451d4041839e) (w 0x345718a3d0173 0x3e401480410a66 0x26c00c80f5020e 0x6c50d891709b6)) (q (w 0x10f43ab8a3a8033 0x12945e781f70f2e 0x15a430086e70dbe 0x2aa4533889709de) (w 0x1f6c3f183b515d2 0x27643e389591392 0x27c437280830216 0x286c00d8005037a))) (q (q (w 0x26e448b80191402 0x1b9c3de83c68053 0x299c27784f50eae 0x1840858ae91552) (w 0x42c103873d111e 0x3b4020c1e506a2 0xa420a87971476 0x286c00d80051372)) (q (w 0x6e48b80191402 0x42c00d81cf008d 0x245c00280191402 0x39dc00540199436) (w 0x98a00dc5390a5a 0x241c340298012 0x186004835a808f 0x317a04dc009075d)))) (q (q (q (w 0x245bf40bf8012 0x35600486f4819f 0x3dea06bc0090969 0x2415c40d98012) (w 0x3ae004844081d3 0x39a044c0090111 0x2401640e78012 0x5e0048016805b)) (q (w 0x62004c0090029 0x1e5400c40158056 0x1e4c1de88dc820b 0x143c58a3d0227) (w 0x541a489170032 0x44a00ac1051476 0x36402d40198692 0x41609282e481b3))) (q (q (w 0x362089c5e902dd 0x35144808067020a 0x19e26d851302a2 0x5206cc3311401) (w 0x4764dc81058626 0x24d2092c93502e6 0x5c2095c11d19ea 0x62c2fe8efd094a)) (q (w 0x2b44559883106ee 0xd1c407871d0cde 0x1df403241318392 0xc5c09880f51e52) (w 0x4ac51e88c308b2 0x33ec2e081251476 0x144c6a28ce30f5a 0x5444ec8a2f000a)))))) (q (q (q (q (q (w 0x1cc408e89f1126a 0x49650d80150296 0x286a095c3170029 0x4d649a811d02e6) (w 0x280409a83311475 0x15a092c935024a 0x27c451789d9000a 0x47409589350392)) (q (w 0x4fe09a8a3b1436 0x324c794825304f1 0x3d407e810d072a 0x2c2409888311002) (w 0x17044618a2108b2 0x1429b87ad00ce 0xd1c4f88a2f13b2 0x49439689350392))) (q (q (w 0x28ec00a814b0256 0x28f450d811d026a 0x4d451d80d9027e 0x6d479140d9926a) (w 0x24443ca8a3d1476 0x36449a8347000a 0x49600a814b023a 0x1f72098c79501b1)) (q (w 0x28040988a3b1242 0x36606c8935024a 0x7b2063c0c71269 0x28842e08a3b03fe) (w 0x1401787ad0f02 0x7241a380d9002a 0x1f240124125926a 0x3d6c77e8813031e)))) (q (q (q (w 0x20c41b9837715a2 0xa1c58e866f101e 0x280408787811476 0x26544a38459024a) (w 0x31c095814b0226 0x1408e83470392 0x150420a8935145e 0x9650d801501b2)) (q (w 0x7ac2bc870302d1 0x100439685410296 0x1c0c3428760818f 0x4962368e4f1996) (w 0xa1a098c7950049 0xc640508a970766 0x24d400a8541000a 0x36401280351402))) (q (q (w 0x2882050c1311476 0x28471f801b0bea 0x1e4c46e87bf0e62 0xd1c0a581311476) (w 0x1451e81051372 0x280449a810f002a 0x1e2c06c8025006a 0x267c4ed40a1804a)) (q (w 0x131c05081e711aa 0x5406c8541004a 0xaa42718088804b 0x1ac43348ad48143) (w 0xcec14586df111e 0x2cbc2fd8241068a 0x174c462837b18c6 0xb8c16b40d98382))))) (q (q (q (q (w 0x225c44783f107d6 0xac40e88da5104e 0x20632e8081095e 0x2e206cc0d91401) (w 0x36401280151a8e 0x27c451789d9000a 0x36639880a08173 0x47451480b91479)) (q (w 0x39bc0fb84648173 0x41441880b0820b 0x2c61a481c1116a 0x85441384131dc9) (w 0xfc40398a67168e 0x11743d8888f1122 0x189c07f81110162 0x14c0e089cd0692))) (q (q (w 0x14dc500812b0cba 0x28bc4ec80050a26 0x4744f88a29002a 0xecc10040538172) (w 0x23cc2848a210562 0x230c0e985b90466 0x7040a587ad0552 0x48c26d8a3b0692)) (q (w 0x9400a8a010f02 0x14c05c8729023a 0x27c4514812b0cba 0x52c0e980a080e7) (w 0x189c04080f511e6 0x14c0958073139a 0x27c408e80b90e52 0x9400a8a2f000a)))) (q (q (q (w 0xf02029ca1b1452 0x1ce510870b0d36 0x24c4518f5511e5 0xecc51083e510ce) (w 0xfec21f84390cea 0x1504012844b096e 0x2fa41cd4081802a 0x1abc53e8ab313c6)) (q (w 0x34e4590882f106e 0xdec2e981c10562 0x3ac04085788127 0xcec04988f3013e) (w 0x134462837b068a 0x1451e814b0e62 0x286c0128a2f13b2 0x14c09580150a82))) (q (q (w 0x135a026c11d1452 0xcd41cc88f30546 0xbb45108b091062 0x12a421e40818692) (w 0x17f42108e6d03ee 0x299c5848e6f1566 0x20c441b85c102da 0x352c7ad8db11e5e)) (q (w 0x26404788f313b6 0x1422c8081013e 0x542a0802513b2 0x251a040c1c10692) (w 0x2040a58113132a 0x1e040068a3b1402 0x150408e812b009a 0x5450d8053082a)))))))) (q (q (q (q (q (q (q (w 0x1363cf800d804a 0x34e4479814b01b1 0x1e4c46e883906f6 0x10241a48a3d1a96) (w 0x16a451d878b0bc6 0x1344dc808b0f2a 0x75429e80050256 0x13600a8025001a)) (q (w 0x16a2029c02b0019 0x134029808b04ee 0x360128015001a 0x27c4095804b0029) (w 0x1bcc066404b9436 0x200453081d3012a 0x102c51e88f31062 0xd246fa865f0436))) (q (q (w 0x136c0338a3b1442 0x146a381230a6e 0x27c40068025002a 0x136095811d1436) (w 0x33c0bc81531b25 0x1cc32688b11cca 0x1c2c0f4805f0d36 0x90451d83390d5a)) (q (w 0x174c1bd8df5118a 0x288430786630382 0xf2c447845c80a7 0x28f43c08a3b0162) (w 0x27c451789d900a6 0x28843318a010382 0x28040258a211ece 0x1cb40128005009a)))) (q (q (q (w 0x4740958a1b001a 0x22c02a85a88097 0x54025879f1372 0x32012c00d004a) (w 0x12e00a8025018e 0x19ac20085410249 0x23540f989da809b 0x19ac026804b0eca)) (q (w 0x942a081e70802 0x912006c015001a 0x7c200ac223047e 0xc3c2fd4025978e) (w 0x2ddc0ad888f0266 0x3c2d8800a8097 0x3784502400f8bc6 0x2b6c05f404d947e))) (q (q (w 0xd8c006405385b6 0x19e18a800c80ab 0x26ec0de80710165 0x26d44d280050f1e) (w 0x26a44818055137a 0x26ba038c00d00ce 0x19c03880818f36 0x19e0068785001a)) (q (w 0x1c64f28de11629 0x28aa045cb53125d 0x23e4e98a2d00ae 0x73c4ac802502c1) (w 0x1ea012c4a50106 0x277451f802501f2 0x29da03dc0830d0e 0xe941d48ab10ed6))))) (q (q (q (q (w 0x15c39e8a890f26 0x17b202bc3490cba 0x24e44a28d330b5a 0x3d40818133127a) (w 0x2784064804b180e 0xfdc03d834900ae 0x1c8c01c808f0cba 0x14d43c784db0f36)) (q (w 0x27ca03dc1cf0d0e 0x1e3c03d89f51bea 0x64497407b86c6 0x1e6c3c7807b143e) (w 0x960128bdc8033 0x73c4e989fd0216 0x73c012407b8106 0x2774501810b0106))) (q (q (w 0x1340e7807b00ae 0xd8c01c86870f1e 0x9600c80710032 0x944fc878f0115) (w 0x2da00cc79b0032 0x1e6c48780258f1e 0x1400680191236 0x1e6c487401980ce)) (q (w 0x343c28018809b 0x2a1457980528033 0x24944b3805b1416 0x26c40ff8305131e) (w 0xbc26d870f0c22 0xc5429f87230072 0x1044d540538042 0x26f4002805500a6)))) (q (q (q (w 0x10540068021062a 0x3418a80810032 0x1ce4595886e8043 0x1060e78a03147e) (w 0x1060208de11e71 0x2a1416d8adb0bd9 0xc9c02d89451a66 0x28fc67a893712ce)) (q (w 0xc1438785f30e46 0x3822029c4db0a7e 0x3e41cc8c931846 0x2c2402588311002) (w 0x32477a81ff0cb6 0x37d451689e1144a 0x184434380530692 0xd8c3c78039005e))) (q (q (w 0x1063c78041039e 0xd450f81431e45 0xd63c7892f0692 0xd43cd8b5313f1) (w 0x140108041125e 0x1600680190f1e 0x240c3c7819d1231 0x34002804d062a)) (q (w 0x3418d800d0f0a 0x363768510800b 0xca42248f051a39 0x93c0ad40199176) (w 0x73c1a38d6a8043 0x1060bd8028806b 0x245c5148d910025 0x12e00289f1141a)))))) (q (q (q (q (q (w 0x29d43de886101d9 0x1f6c3ec8ae914c6 0x12c31b8013180e 0x4ec4dc89d913e2) (w 0x28342e68917037a 0x1b7c536404b800a 0x6f409d803b0a32 0x1a4c77b403b8b9a)) (q (w 0x219c0618f1914ea 0x1f645748a5514c6 0x1122026c1ff0fb6 0x28f439e85db14da) (w 0x13401b878d1a1a 0x7fc17587971476 0xbc510860d0cb6 0x27645148bed1402))) (q (q (w 0x6f409d89b9145e 0x1450685cd122e 0x14e009804b082a 0x29f403784790861) (w 0x10202ac7d91a22 0x2ac14086db0d76 0xf0c23e80db128e 0x112426582c703ae)) (q (w 0x6e401b806b11e6 0x2884536805502be 0x34345008935005e 0x28f439e80510f56) (w 0x1c5c7648a3b0f1a 0x105400980530c6e 0x27640de85cd0096 0x283409d89b9145e)))) (q (q (q (w 0x37e2009c917000a 0x1efc473804f0742 0x16742c6887d0f52 0x1cf42ee86c91b92) (w 0x10608584d10276 0x40c0d983531a39 0x1e7c50d404b8276 0x82009c9b90026)) (q (w 0xa4c05e4021839e 0x20342b381a90356 0x276419483b91a26 0x62027c5cd145e) (w 0x13c1a48d0d1a26 0x25ec3fa888d0f9a 0x295c43e8a6300fe 0x29745b788bb17da))) (q (q (w 0xfb409d85cd150e 0x283451789d91452 0x286c0e7800513e2 0x194a027c9170026) (w 0x6411785970242 0x17340ee8665147a 0x115c51d83490276 0x28bc4ec804f0e2e)) (q (w 0x73c00289f1141a 0x6648b80131436 0x28ec38b8d911451 0x245c00289f1141a) (w 0x162027c0191436 0xe7c33284ab0556 0xd2409d85cd0a2a 0x286c0e78019009e))))) (q (q (q (q (w 0x4c5068a2f13b2 0x6648b800513e2 0x1f72027ca3b0f2a 0x145068b8d03ba) (w 0x4c02783490032 0x142ee8a0c8033 0x11242cb84ac809f 0x212029c06d1e0a)) (q (w 0x13c3ee4055800a 0xd2027c0551436 0x4c49a804f0276 0x36ac48b8005141a) (w 0x140258a0c806b 0x28ec49a804f122e 0x298c7284035806a 0x262c3ec8d11110a))) (q (q (w 0x4ec524837b1d3a 0x3aba025c1cf076e 0x1ec45d48e1d0d62 0x12a02ac0751042) (w 0xd40c08a2f13b2 0x1450689170026 0x28ec6d58a3b0592 0x12e34e8750806b)) (q (w 0x145068b8d1dad 0xd41a4804f122e 0x2d46aa40358026 0xfd453188971e0a) (w 0x29643ec87e31a22 0x1b402a405782be 0x344c62a886680ab 0x21f444b88a30792)))) (q (q (q (w 0x42c0ff865b0666 0x6ba02cc1cf01f2 0x3c64022887d0fea 0xd1419d8055010e) (w 0x4ec1bd88c500ae 0x276438b8a2900b2 0x41c0278415145e 0x28040178a2101f2)) (q (w 0x28f400c80350216 0x245c0e78005141a 0x12a402940458026 0x108c51d40539746) (w 0x4c51e804500ab 0x11648b8005141a 0x11450d879500a9 0x4c0028a0d147a))) (q (q (w 0x1563c08045922e 0x15e79d8bc71739 0x193c3818c951a11 0x1adc1178e4f0dd6) (w 0x296202cc3190e56 0x33a2029c66500a6 0x13b451483f30b2e 0x19e3328a2f07ce)) (q (w 0x164514860d0c85 0x313c24180491156 0x21c43c85850b2e 0x14741dc8ba300a6) (w 0x276418c806714b2 0x41c07a8415145e 0x13c332804501f2 0x28040178a21039e))))))) (q (q (q (q (q (q (w 0x4ec00c80350216 0x15451d8349122e 0x1260028a0d0026 0x2ba45318a751431) (w 0x2f62029c7db0fb2 0x223c02cc839193e 0x16443a4067912e 0x11fc52e405990fa)) (q (w 0x112403385ff00b2 0x14c6858367006e 0x1240ff81ed0b2e 0x27640e786650276) (w 0x10540028a0d145e 0x28040178a21009e 0x6448b80350216 0x4c02a8a3b0692))) (q (q (w 0xc4c009c0451d46 0x31a465540199372 0x28f467a8018806b 0x12618b8012808b) (w 0x13e0658ab50669 0x7ba029c32f0031 0x26a02ac4af0562 0x342426f816500d2)) (q (w 0x17c04e83e30a1e 0x253c05582190012 0x65c353819b033e 0x1cbc02a88f303a6) (w 0xce402489f1147a 0x16ec50683b715a6 0xd2451d84730246 0x24d4002801900a6)))) (q (q (q (w 0x278a004c013008a 0x33cc4428e05164e 0x3c34145888d1b7a 0x2451481c106f6) (w 0x1140298349076e 0x6451789d913e2 0x260028a0d147a 0xffc36986d11771)) (q (w 0x1bfc0b2809b148a 0x192455683d1085e 0x28ec49a8a011522 0x37d467a88c500a2) (w 0x283451789d90382 0x28f400c8013000a 0x1e8a004c009082a 0xb9c2de8dfb03fa))) (q (q (w 0x20e43df8a63072a 0x1161a48897111a 0x298c5748de50f45 0x185c417883110ae) (w 0x199402283ef1eca 0x2022c3490b9a 0x2d6428b8a410836 0x20bc419885714c6)) (q (w 0x19941f78cf30c2e 0x2b52000c3490b9a 0x145c15282ab07d2 0x223441c8a630732) (w 0x2ac42cb8001112e 0x11437086e7059a 0xd2402485cd0cca 0x28bc4ec87811476))))) (q (q (q (q (w 0x28344f880190012 0x7fc0be4001800a 0x7b444782890556 0x164c1e98909136e) (w 0x1734029c3b70692 0x640e0800080b3 0x68423f851e8003 0x1b7c46e818b055e)) (q (w 0x203c58987bf15a2 0x39bc43a88311c7e 0x3bba033c34703fe 0xf5404b8e031a7e) (w 0x1a6265854d1b86 0x1f2c46e87ef0319 0x1b60d480bb055e 0xb6c036894f1855))) (q (q (w 0x504034805b09be 0x3f408688210086 0x217c222806701ea 0x17346fd8b990bfa) (w 0x223c0e38d6711e6 0xa3c73788310fe6 0x24d40e483470b36 0x28342f98a2f13b2)) (q (w 0x640098415000a 0xbc510804903fe 0x243c08a3b0002 0x251c1c0805a80cf) (w 0x142a034c3fd080a 0x1a423686ef0e06 0x196c6e18a29129e 0x2884584840b0b0a)))) (q (q (q (w 0x28ec1a48049005e 0x48c00c80090f02 0x4c2a68067085e 0x253c0b540698002) (w 0x74c04f84cb1842 0xcd41cc88f30546 0x48c0e080691062 0x1e0451d80670692)) (q (w 0x24009854d0092 0x162000c0010032 0x450080490382 0x60028a0d0032) (w 0x276418983111371 0xedc4f88013145e 0x260028a0d147a 0x2ac57280110189))) (q (q (w 0x67c195836904ea 0xd4c0da81dc8033 0x1450687951476 0xc4c4dc8935147a) (w 0x16600980011436 0x162004c0091401 0x19e0008a1b0f16 0x28343ca8bbd1475)) (q (w 0xc4c4dc8049000a 0x28f400980011436 0xe24044850a80d3 0xcc1d18719002e) (w 0x6042258453093a 0x15240ec84e903aa 0x3dfa00bc1231dfe 0x6422781550152)))))) (q (q (q (q (q (w 0x3bfc09180170be2 0x1e54189854903b2 0x14009806703aa 0x240008a1b099a) (w 0x29fa004c06911e6 0xd2450680090b0a 0x26e400287951476 0x4c0008a1b0626)) (q (w 0x450d878b147a 0x28ec5de8f1c8013 0x12400988f30f2a 0x283451e80011436) (w 0x19546a54017800a 0x30844a7816b01ea 0xe4c13582a3054a 0x238c41c87bf14ce))) (q (q (w 0xd245dd837b11d2 0x1cf402c83131372 0x27c0ed87951476 0x276451e80170992) (w 0x1240028a0d145e 0x286c00980090aa6 0x450d878b0002 0x260fe83228003)) (q (w 0x17ea009c78f141d 0x12ac41340178542 0x3d7422440198b2e 0x1f6c44788a7006e) (w 0x40028b188067 0x1262e78078806f 0x40098df5006d 0xd8c0004013800a)))) (q (q (q (w 0x4c3c28a10806f 0x281a009c0050002 0x1400080130f36 0x16618a80008027) (w 0x95a033c4230025 0x20e447383991bfa 0x2e8c28e887d0f52 0x8408380f907e6)) (q (w 0x30342cb86650e7a 0x172c19683750692 0x27d40178a248043 0x1ec421388c880d3) (w 0x108c515406d8892 0xe418a89b30f1e 0x2037c0130002 0x364401b40718f1e))) (q (q (w 0x20203ac06f0026 0x2e5c000807500b2 0x166009803700de 0x7fc175804d02bd) (w 0x2acc0938032809b 0x132019c8a114aa 0x6dc749806b0276 0x29b4019861b0766)) (q (w 0x1c3c0a88039000a 0x13a454789a5003e 0xdc32d81ff0cfa 0x1bc01789b10c1a) (w 0x172c3c789bb0e7a 0xc544d4879b135e 0x6f4009800100b2 0x418a879b135e))))) (q (q (q (q (w 0x165c70a806c8067 0x19940048137027a 0x73c1a48021181a 0x1c407240098b96) (w 0x1bc01b80010012 0x86019801300b2 0x273c52a865b1a5d 0x26fc1d3802f10ea)) (q (w 0x238c53383f8809b 0x1340108c750f1e 0x1bc00980370b96 0x860008059062a) (w 0x1c449780670065 0x217a010c0010042 0x12c41a083510f5e 0x1ac435781e508be))) (q (q (w 0x1cf45d98aab039a 0x42c02885930ab2 0x26944d583b709a2 0xe4002801f1366) (w 0x4c2e580210ed2 0x7e0008075062a 0x27fc4e180090ad9 0x7c0e7805313fa)) (q (w 0x401c85cb00ea 0x260108013006e 0xe00183db01e5 0x26cc4d280411355) (w 0x401b8039062a 0x4c00480031246 0xeda001c021000a 0x108c491401f9cfa)))) (q (q (q (w 0x4c00289f90f22 0xc00480210002 0xe0018013003e 0xc00083151725) (w 0x29d40228a2a800b 0x37643ec8a6300e2 0xdc009813b0b9a 0x289c4e98005039e)) (q (w 0x4c6c880010072 0x1e145164009806e 0x18c00040218072 0x2600480338006) (w 0x102c3ed88750075 0x1e3c32d8a3f0692 0x28144fa80690a96 0x240108037146e))) (q (q (w 0x1400980010006 0x2601980010f0a 0x378400187ed0001 0x240028013076e) (w 0x2001c0010f0a 0x2002c003186e 0x2004c003004a 0x1600280090636)) (q (w 0x1400080030119 0x143c28000800b 0x143cd8282800b 0x2042000c0010006) (w 0x3b9c4e88c110cf2 0x103c02d40038392 0x267b385ae800b 0x3592009c5df0879))))))))) (q (q (q (q (q (q (q (q (w 0x165c79540218376 0xc0c984ea804b 0xce000830c8007 0xde00083651a59) (w 0x56201cc00105e5 0x4b41b286b90e0e 0x60c02f403b8002 0x434d872d0012)) (q (w 0x10600083088013 0x1162dd800d006d 0xb92026c00119b1 0xcc6a74051825e) (w 0x3a436d4053809a 0x174c463835d0946 0x1d244a380cf0d82 0x5641ec86290e76))) (q (q (w 0x134c01b83c10146 0x1a3c2dd812d06ca 0x1a6c02989b9039e 0x28a432e8781147a) (w 0xbc4f8804d0012 0x16600082d30072 0x251c07484a30059 0x1d1c3a483d9118e)) (q (w 0x1a3c3b389ef0e76 0x43c08a3d0d36 0x1ac409c8f10805b 0x90448480a712b2) (w 0x154479802d0b0a 0xcc0ef85d306f6 0xe404189d9145e 0x14c4dc81cf0be6)))) (q (q (q (w 0x1e0451e802f13e2 0x16449a80091452 0x402682d301e2 0x27447738002805b) (w 0x20dc44b82ff002a 0x1f8c57e8a7d10d2 0x19743ec87df0fc2 0x24241458c728007)) (q (w 0x73c2e9837b0272 0x301c07a802d0672 0x24d40018ae102c2 0x2451e8a2900b2) (w 0x2764517804d0f02 0x26e40e780390106 0x36ac01789f100a6 0x104026878f009a))) (q (q (w 0x62414c88568013 0x172c0e789d9145e 0x40968044802b 0x38743a28b4a805b) (w 0x5845f78ba91e22 0x20e43f18efd1dd2 0x62407b8c6f112e 0x276451785cb1176)) (q (w 0x24d416481cf0106 0xbc4f8869b005a 0x245c01785f30aba 0x28ec0048a0d0066) (w 0x28ec6d580391372 0x2522003ca3b000e 0x1e00380098002 0x3a022c00100a1))))) (q (q (q (q (w 0x3e29888a51cee 0x1140a6814f00b5 0x3e3988531001e 0x136000830d122d) (w 0xf5a028c5d31971 0x9419f87e901c2 0x318c02885970b12 0x28bc39e85d306f6)) (q (w 0x28a439e804913b2 0x1c4f881c3007a 0x4017800f1436 0x14c1a7805080a7) (w 0x3c50d81c30e7a 0x1460008007141a 0x2cf43e880230f65 0x9406e8139034a))) (q (q (w 0x2bc41988350ba2 0x3d6c027821b00ae 0x3041ee4023895e 0x11dc02e81950976) (w 0x342027c001025a 0x3964797829b0322 0x13c52d89db014a 0x8c47980e90462)) (q (w 0x56401483390d7e 0x28bc003868f05aa 0xe40a889f113b2 0xbc026800f1436) (w 0xb4c05180470386 0x1252011c001025a 0xefc6628c931dc6 0x213c55988351c1a)))) (q (q (q (w 0x884121880710d2 0x7d410b8a5b1cb2 0x20c4ec8a2f0046 0x28a44f880390cba) (w 0x70c017804d007a 0x11c003800f1436 0x409682d30146 0x25646dc89b68047)) (q (w 0x194190842b0b82 0x1cc4169804706da 0x53c02181c3071a 0x1f9c4a340298002) (w 0x128c25d84c5104e 0xa4160827d0022 0x20c4ec8a2f029e 0x86c47989350386))) (q (q (w 0x225c22840298002 0x1f8c07182a50087 0xc840998c07073e 0x1d4c023836d1cb2) (w 0x40e1838d05a6 0x3d1c2258eea809f 0x170429783cf100a 0xb4c6bc83711212)) (q (w 0x14e00081c30e62 0x18cc29086cb0495 0xc0402283df1106 0x1a7c160805314b6) (w 0x23040148237009e 0x19744ec8a2f0ea6 0x23cc26d803d1452 0x24d41a7859b0436)))))) (q (q (q (q (q (w 0x286c01c89f1000e 0x3c01181df005e 0x41c6804d02a2 0xddc1b980428053) (w 0x58475287e301c6 0x562021c59b069e 0x10c07a82d30052 0x286c0e18023126a)) (q (w 0x13401c8083001e 0x28bc4ec802f13e2 0x10f2014c001000e 0x1d7c70683bf198a) (w 0x201c533884f1566 0x396411082431002 0x85c51a804714b6 0x184c01481f50426))) (q (q (w 0x197404182d313b2 0xf451489f10072 0xd3c0e1802f009a 0x1c01189350b36) (w 0x28f4000800f1436 0x416f8a0d00a2 0xf46c78a28800f 0x1c02680390106)) (q (w 0x3e000802f13e2 0xfb40268b8f0071 0x28a401789f1000e 0x286c3ee8001007a) (w 0x1e00082df001e 0x3e00085b3004d 0xf5c5a581f91c39 0x1ac440884491c2a)))) (q (q (q (w 0x1242ea801914b2 0x20c0e785cb0c76 0x6639e865d07da 0x1e0008949000d) (w 0x4b2011c00105f1 0x408f40278002 0xbe000812e8053 0x1a3a021c0010d19)) (q (w 0x416940458002 0x1260008364808f 0x1b0a027c00100c1 0x412c40518002) (w 0x15600087d480a7 0x3ac202bc0010a9d 0x410440598002 0x17e000836e80bb))) (q (q (w 0xf2030c0010e6d 0x439f403d8002 0x196000811a80c7 0x70a033c0010251) (w 0x40ac40698002 0x6000836080d7 0x16a036c1bf05ed 0x24bc51d406780ce)) (q (w 0x240038a0080df 0x161436080ce80e3 0x11c400082410016 0xac436d88f30d5a) (w 0x1a401c80450546 0x174c1bd86750d36 0x184c02480730d0a 0x2acc5fb825e8003))))) (q (q (q (q (w 0x20cc41b86af167a 0x2cbc2e98b431642 0x2eac49a404586f6 0xdec2e980450002) (w 0x1c434380690072 0x286c01e8a2913b2 0x1f1a000c033122e 0x30743f181391b82)) (q (w 0xc9463188e90706 0xe542e9874502fe 0xdec4ec89f10492 0x84001805280e7) (w 0x3ba41ca82ab00e6 0xdec12480450516 0x44f8808313b2 0x28a434380690072))) (q (q (w 0xcc48b8a1b007a 0x28ea000c0711476 0x606980010592 0x2fdc6498525072d) (w 0xb440004003907a 0x952010ca1b00e2 0x24d4022c2c30096 0x12e26385850b3e)) (q (w 0xd3c49a85a90089 0x4034804b1512 0x19d406b84c700e2 0x4646138bf6808b) (w 0x4c5a5404b9752 0x184c025833f16b6 0x1cf44ec868700d2 0xcc48b803d1452)))) (q (q (q (w 0x167401c82ab054a 0x4e03880010b1a 0x42456f805d1845 0x1f7c4e4830710d2) (w 0x12c5fb83b50fb6 0x1fdc01c80830c26 0x2a2419f8cbb1752 0x23cc02289f10026)) (q (w 0x1a415282ab0562 0x28a44ec80710d0e 0xcc48b8001007a 0x396a009c0210072) (w 0x1d04682404b97ee 0x299c59e804b19e2 0x20c441986b10d5e 0x1a4009839706fa))) (q (q (w 0x1cf44ec80710d0e 0x245c01e8a290002 0x4e1bd80390066 0x19744f8837b0089) (w 0xe401e8a290026 0x2fdc1d640458042 0x29f459e8459149a 0x20bc41986af0036)) (q (w 0x2e6c1cb837d0266 0x1c4343873100d2 0x245c000873d13b2 0x4c32e89f10066) (w 0xac4010803d1452 0xdec01c804511e6 0x1dcc44d8c808027 0x1f8c5548a67112e))))))) (q (q (q (q (q (q (w 0x21045fb801b8fb6 0xa942c98cbb1752 0x311463282b10556 0x1a401c80218b26) (w 0x276400080710d0e 0x226c5fb845a807b 0x2acc3b985fb0902 0x20dc5548a67167a)) (q (w 0xf43e288311066 0x1a401c8033122e 0x286c2c989d90d0e 0x8201ec0710002) (w 0x286c4ec868700d2 0xcc48b80390002 0x312c710404580e2 0x1f8c44b8773077e))) (q (q (w 0x2e72001cc330006 0x20dc59e8ab3194e 0xdcc2c980031066 0xec4432801a8007) (w 0x164c1cc834d07ae 0x12043dd401b98ca 0x2acc3b985fb077e 0x20c441b8aa914ce)) (q (w 0x31941bb80030036 0x245c02280038b26 0xe450d803d0066 0x1c4000868700d2) (w 0x4c51e878b13b2 0x2402640138012 0x39f40098a0c8037 0x6c00380011402)))) (q (q (q (w 0x28f420b8ea28003 0x1c0008a01141a 0x6004801b0026 0x4003c0411371) (w 0x15c01c40018012 0xa4017805a8027 0xcc00989168053 0x872009c0011436)) (q (w 0x194033402f807e 0x1160048012807b 0x112419f8dc11d49 0x12e2ce858d1d3e) (w 0xb401d86a30439 0xba029c00107a2 0xb401d85090d46 0x215a016c0010b76))) (q (q (w 0x344c1db80170f6a 0x2df44154017839e 0x364c21a86ad15da 0xdc00586850aa2) (w 0x1da4351868b0782 0xbe02985bb0092 0x21ac43e8d6111e5 0x2c1f384990a2e)) (q (w 0x1a1435086d50876 0x154403084cf006e 0x87401f803100c6 0x42dd85cb005e) (w 0x18dc1db805106f6 0x11c024806b039e 0x10cc2a88036805f 0x16ec029802f0da2))))) (q (q (q (q (w 0x26dc1ba8e38805f 0x13c08082851212 0xee0e785cb0672 0x10d408b8aed11e5) (w 0x15440068b6b0016 0x1a2c3b3873b0e8e 0xec0e787690d46 0x276451785cb0312)) (q (w 0x542cc890a809f 0x1a143bb843b07ce 0xc40318061099e 0x172c027821d007e) (w 0x288432d8637039e 0x10cc00640158002 0x1b443b3400d8aa2 0x4044db400d801a))) (q (q (w 0x73c2e582ab0696 0xec00680148063 0x276451785cb0312 0x90419e8de8801b) (w 0x342c280159212 0xc42e58189039e 0x2ea2006c9d9145e 0x34027c37906ea)) (q (w 0x62401d806b0062 0x1442e5802f126a 0x11c51789d9076e 0x2ea4152882a801b) (w 0x4042c5833d14f6 0x540e785cb0b32 0x13c01881cf0b96 0x9c49a81890062)))) (q (q (q (w 0x28bc4ec85cb001a 0x1a840b4821e801b 0x18c01b8d0900c2 0x1cbc10e80d5007e) (w 0x12403585bb0cd6 0x2a00ac001008e 0x1bf437f81690a36 0x5435183c1006e)) (q (w 0x2e39780490b76 0x5a00ac74516ad 0x29f459e8ab313c6 0x20bc4198837084e) (w 0x3dc00a8ba91dd2 0x13c01881cf0b96 0x27642e581890062 0x2c5144015945e))) (q (q (w 0xedc0288513001a 0x5449a802702a2 0x1574016400b808a 0x5449a80270016) (w 0x1140a885131476 0x280401c804d1372 0x1872005c045076e 0x145c03b86e318da)) (q (w 0x17fc23f81f51042 0x1ac5d4836718f6 0x295447f8ab315aa 0xce419f87550fc6) (w 0x238c47288e70b12 0x29345948b4b11d2 0x13042e58a6d09d2 0x27641bd873d039e)))))) (q (q (q (q (q (w 0x24d40138047145e 0x1cf42e58a21138e 0x24fa006c001082a 0x9401a40158a1a) (w 0xc7c113833f07ae 0x27c4041865f0032 0x28842608015001a 0x172c0e789d9145e)) (q (w 0x26e400080450e7a 0x360058039009a 0x26e439e80ef1401 0x104004800b001a) (w 0x360048a1a8017 0x24510400b8016 0x1c0c00240158002 0x34ac20080e71416))) (q (q (w 0x1626385390cd6 0x1ba00bc0591371 0x6600585f30f2a 0x2d2c1c1816d1aa1) (w 0x2c2e086030c0a 0x2aa42f7893a804b 0x8c01f899a804f 0x2a241fd8339152a)) (q (w 0x2c29c85850b52 0xb603e804a8047 0xb43a08db50ead 0x29f45338a4d0bb2) (w 0x20c411182250d5e 0x34e40d1837d105e 0xb0c479807d0562 0x36c401e805b0046)))) (q (q (q (w 0x280402389d9194a 0x1304005853900be 0xf2011c37b0e7a 0x2cc405680250022) (w 0x31345d488f30546 0x29547748d391686 0x23a4471833f1072 0x95430287711696)) (q (w 0x13041bd80230b82 0x17c50089d90e7a 0x28a4015860d0016 0x4600584c7000a) (w 0x9c011c4a71591 0x20c44198139168e 0x961dd8d391736 0x29f45a380230915))) (q (q (w 0x20ac41788330522 0x54158806d1a72 0xacc3ec402386f6 0xae4f887c70fb6) (w 0x8c08485df1ae9 0xdec00d8b9b1676 0xac152822a8047 0x20c4ec8ea50122)) (q (w 0x2b22015c37b13e2 0x29f45a387750906 0x2ea4644882f1066 0x20c09c8b310096) (w 0xb61bd873d0982 0x1f6422684831051 0x541dd815f022a 0x396c1528eca805f))))) (q (q (q (q (w 0x540178b31005a 0x452016c37b0106 0xb42ef844d1aea 0x1674011802b0212) (w 0x6c04189d90b1a 0x1cf426089f10776 0xa444154023802a 0x1ec45d48cbb0346)) (q (w 0xae1bd81391662 0x1f645548a7d0f71 0xdec015815f0fb6 0xae4e480fb0212) (w 0x9c5d488311dd1 0x1cf426081391662 0x9e1bd8a89067e 0x4543ed85ef0965))) (q (q (w 0x177c2ec802702be 0x9419f81090056 0xdec0118a891392 0x1cf400585f30982) (w 0xeec00d808313b2 0xe4008801513e2 0x280402089b9171a 0x54400a800b00be)) (q (w 0x4634380190036 0x3dc42e0855b1451 0x142c68b80290476 0x29f402184db0a62) (w 0x167c34a882f1402 0xe542c285a10b1e 0xdec1a78f4916b6 0x1c4ec873d0016)))) (q (q (q (w 0x5400889350366 0x4600480190036 0x196c4f880051451 0x5400880390cbe) (w 0x16005879b0016 0x1600280091419 0x1e5451d834f167d 0x133c7424011926a)) (q (w 0x1514029800f1476 0x1774583400f8016 0x3c008401586f6 0x2c00a87d91da6) (w 0x2802005c9b90276 0x1044dc800b003e 0x24002804d0072 0x2e2e68ce8800b))) (q (q (w 0x3e00280091479 0x2732008c7851435 0x121462740158f0a 0x1fd444681a919e6) (w 0x2c7c43e8a630b2e 0x4ec0e78d0d0a32 0x401c80570b9a 0x7402a84d901be)) (q (w 0x73c1b381b91d3a 0x1e144ec8a2f002a 0x6c02b813b001e 0x91a00cc0010072) (w 0x33cc1df8d1308fe 0x20dc44b8a5d1926 0x1f643f087e314c6 0x15c0e785cd0032)))))))) (w 0x276451780150036 0x401c800f0f0a 0x198302 0x0)))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,20462717949426526881227927550184892603837735763993),(2,127),(3,2031680),(4,249),(5,37782510945686459863269398),(6,1835104),(7,254),(8,17114595424),(9,16644833366),(10,2089084),(11,1572928),(12,707118473448849473),(13,24),(16,20771337609743357321480486572135809049),(25,153),(28,40),(32,193),(43,1026874047126118425),(52,532513),(253,89464348029149190027550728),(275,31435650370187261385113608),(286,15975317252734615683097),(475,8322211925),(479,1585335794821455904),(552,58488567378209362339718681320772436000),(586,435582200996410978102041023924234304749593),(650,3579060207452598640665),(1008,3514649),(1009,3547417),(1076,3481897),(1425,1585320401323089985),(1609,1441220604597854240),(1669,1261055728781828104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755209 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x166c1a7813b0015 0x73c3c28019126a 0x3c00a801b00ae 0x1a005c0010072) (w 0x2c00840078f0a 0x3a003c00f000e 0x1e003800b8f16 0xefc22882a50929)) (q (w 0x20dc44b81fb1926 0x1f843f184ab10d2 0x342c28a82270fbe 0x28844ec8a3b0cbe) (w 0xe402b8083145e 0x3403480090002 0x3c003801b0f02 0x402080168003))) (q (w 0x1451e40018016 0x225c001823c800b 0xedc2c98b230042 0xcc48b80390002) (w 0x26e403489d9145e 0x12000ca1b0026 0x10400480010f16 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h15 h28 h44 h58 h59 h64 h91 h92 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3509,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z899,(R Z4121 u60 60),Z899,Z899⟩,Z1799,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z160,Z3735,Z160,Z160⟩,(R u85 Z1112 85),(R u37 Z1960 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z470,Z3923,Z470,Z470⟩,(R u92 (R u91 Z1373 91) 92),Z2158,(R u121 Z2941 121)⟩,⟨⟨Z671,Z4025,Z671,Z671⟩,(R u91 Z1580 91),(R u101 Z2322 101),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,(R Z4145 u60 60),Z936,Z936⟩,(R Z1839 u44 44),Z2570⟩,⟨⟨Z187,Z3782,Z187,Z187⟩,Z1180,Z2009,(R u120 Z2793 120)⟩,⟨⟨Z496,Z3943,Z496,Z496⟩,Z1447,Z2203,(R u121 Z3027 121)⟩,⟨⟨(R u15 Z736 15),Z4048,(R u15 Z736 15),(R u15 Z736 15)⟩,Z1659,Z2349,(R u128 Z3313 128)⟩⟩,⟨⟨⟨Z87,Z3639,Z87,Z87⟩,(R Z1011 u28 28),Z1870,(R Z2619 u59 59)⟩,⟨⟨Z336,Z3825,Z336,Z336⟩,(R u120 Z1224 120),Z2050,(R u120 Z2842 120)⟩,⟨⟨(R u15 Z530 15),Z3987,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1507,Z2258,(R u57 Z3112 57)⟩,⟨⟨(R u15 Z787 15),Z4080,(R u15 Z787 15),(R u15 Z787 15)⟩,Z1729,Z2382,Z3340⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1069 85),(R u37 Z1909 37),(R (R Z2672 u56 56) u60 60)⟩,⟨⟨(R u1 Z417 1),Z3881,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1294,(R u121 Z2102 121),(R u57 Z2925 57)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4003,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1543,Z2276,(R u128 Z3186 128)⟩,⟨⟨(R Z828 u79 79),Z4101,(R Z828 u79 79),(R Z828 u79 79)⟩,Z1760,Z2409,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3515,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,Z4125,Z908,Z908⟩,Z1809,Z2483⟩,⟨⟨Z172,Z3749,Z172,Z172⟩,(R u21 Z1131 21),(R u37 Z1970 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z474,Z3928,Z474,Z474⟩,(R u92 (R u91 Z1421 91) 92),Z2165,(R u121 Z2945 121)⟩,⟨⟨Z690,Z4035,Z690,Z690⟩,(R u91 Z1597 91),Z2332,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3598,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z967 91),(R Z4151 u60 60),(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z1844 u44 44),Z2583⟩,⟨⟨Z284,Z3787,Z284,Z284⟩,Z1190,Z2020,Z2797⟩,⟨⟨Z502,Z3949,Z502,Z502⟩,(R u21 Z1461 21),Z2219,(R u121 Z3037 121)⟩,⟨⟨(R u15 Z746 15),Z4067,(R u15 Z746 15),(R u15 Z746 15)⟩,(R u37 (R u1 Z1678 1) 37),Z2359,Z3320⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3653,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u92 Z1017 92),(R u37 (R Z1888 u5 5) 37),Z2636⟩,⟨⟨Z375,Z3854,Z375,Z375⟩,Z1229,Z2055,(R u120 Z2889 120)⟩,⟨⟨Z547,Z3991,Z547,Z547⟩,Z1513,Z2262,(R u121 Z3138 121)⟩,⟨⟨Z793,Z4084,Z793,Z793⟩,Z1736,Z2387,Z3378⟩⟩,⟨⟨⟨Z139,Z3708,Z139,Z139⟩,(R u21 Z1078 21),(R u37 Z1915 37),(R u120 Z2678 120)⟩,⟨⟨(R u65 Z440 65),Z3886,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1311 u28 28) u58 58),Z2117,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u92 Z610 92),Z4008,(R u92 Z610 92),(R u92 Z610 92)⟩,Z1548,(R u37 Z2287 37),Z3211⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4105,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1770,Z2425,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3522,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z4132,Z925,Z925⟩,Z1814,Z2537⟩,⟨⟨Z177,Z3760,Z177,Z177⟩,(R u21 Z1142 21),(R u101 Z1985 101),Z2753⟩,⟨⟨Z479,Z3932,Z479,Z479⟩,(R u92 (R u91 Z1425 91) 92),Z2169,(R u121 Z2976 121)⟩,⟨⟨Z700,Z4039,Z700,Z700⟩,Z1609,Z2340,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z979 91),(R Z4157 u60 60),(R u91 Z979 91),(R u91 Z979 91)⟩,Z1851,Z2591⟩,⟨⟨Z291,Z3810,Z291,Z291⟩,Z1199,(R Z2034 u56 56),Z2824⟩,⟨⟨Z506,Z3955,Z506,Z506⟩,(R u85 Z1488 85),Z2250,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z777,Z4071,Z777,Z777⟩,(R u101 (R u65 Z1704 65) 101),Z2366,Z3325⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3660,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1044 21),(R u101 Z1894 101),Z2644⟩,⟨⟨Z400,Z3873,Z400,Z400⟩,(R Z1256 u27 27),(R u57 Z2067 57),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z565,Z3995,Z565,Z565⟩,Z1518,Z2266,Z3155⟩,⟨⟨Z797,Z4088,Z797,Z797⟩,Z1751,(R u15 Z2391 15),Z3395⟩⟩,⟨⟨⟨Z150,Z3715,Z150,Z150⟩,(R u21 Z1086 21),(R u101 Z1936 101),Z2683⟩,⟨⟨(R u65 Z450 65),Z3909,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1319,(R (R Z2141 u44 44) u58 58),(R u121 Z2933 121)⟩,⟨⟨(R u15 Z621 15),Z4014,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1553,Z2299,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4111 u60 60),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1775,(R Z2434 u79 79),Z3460⟩⟩⟩,⟨⟨⟨⟨Z35,Z3546,Z35,Z35⟩,⟨Z930,Z4136,Z930,Z930⟩,Z1821,(R Z2563 u58 58)⟩,⟨⟨Z182,Z3775,Z182,Z182⟩,(R u85 Z1156 85),(R u101 Z1997 101),(R Z2777 u56 56)⟩,⟨⟨Z489,Z3938,Z489,Z489⟩,(R u92 (R u91 Z1429 91) 92),(R (R Z2193 u44 44) u59 59),(R u121 Z2980 121)⟩,⟨⟨Z719,Z4043,Z719,Z719⟩,(R (R Z1632 u28 28) u64 64),Z2344,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,Z4161,Z989,Z989⟩,Z1866,Z2601⟩,⟨⟨(R u15 Z305 15),Z3820,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u120 Z1218 120),(R u120 Z2045 120),(R u120 Z2838 120)⟩,⟨⟨(R u15 Z517 15),Z3960,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1500,Z2254,(R u128 (R u92 Z3097 92) 128)⟩,⟨⟨(R u15 Z782 15),(R Z4076 u60 60),(R u15 Z782 15),(R u15 Z782 15)⟩,Z1725,Z2373,Z3333⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1905,Z2650⟩,⟨⟨Z404,Z3877,Z404,Z404⟩,(R u121 (R u91 Z1274 91) 121),(R u57 Z2080 57),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨(R Z587 u44 44),Z3999,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1532,Z2271,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z818,(R Z4097 u60 60),Z818,Z818⟩,Z1755,(R u15 Z2398 15),Z3432⟩⟩,⟨⟨⟨Z156,Z3721,Z156,Z156⟩,(R u85 Z1108 85),(R u101 Z1941 101),Z2687⟩,⟨⟨Z462,Z3918,Z462,Z462⟩,Z1339,Z2145,(R u121 Z2937 121)⟩,⟨⟨Z651,Z4019,Z651,Z651⟩,Z1562,(R u101 Z2313 101),(R u128 Z3240 128)⟩,⟨⟨Z895,Z4115,Z895,Z895⟩,Z1791,(R (R Z2456 u44 44) u64 64),Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3510,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z901,Z4122,Z901,Z901⟩,Z1800,(R u128 Z2464 128)⟩,⟨⟨Z161,Z3742,Z161,Z161⟩,Z1128,(R u37 Z1961 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z471,Z3925,Z471,Z471⟩,(R u92 (R u91 Z1375 91) 92),Z2159,(R u121 Z2942 121)⟩,⟨⟨Z677,(R Z4031 u60 60),Z677,Z677⟩,(R u91 Z1584 91),Z2325,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3568,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,Z4146,Z943,Z943⟩,(R Z1840 u44 44),Z2573⟩,⟨⟨Z188,Z3783,Z188,Z188⟩,Z1182,Z2011,(R u120 Z2794 120)⟩,⟨⟨Z498,Z3944,Z498,Z498⟩,(R u21 Z1449 21),Z2214,(R u121 Z3028 121)⟩,⟨⟨(R u15 Z740 15),Z4049,(R u15 Z740 15),(R u15 Z740 15)⟩,(R u37 (R u1 Z1666 1) 37),Z2351,Z3317⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,(R Z1013 u28 28),(R u37 Z1873 37),(R Z2620 u59 59)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z3830,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u120 Z1226 120),(R u120 Z2051 120),Z2851⟩,⟨⟨(R u91 Z541 91),Z3988,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1510,Z2259,(R u57 Z3117 57)⟩,⟨⟨Z789,Z4081,Z789,Z789⟩,Z1732,Z2383,Z3341⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3694,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1910 37),(R u120 Z2674 120)⟩,⟨⟨(R u1 Z421 1),Z3882,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1305,(R u121 Z2106 121),(R u57 Z2926 57)⟩,⟨⟨(R u92 Z605 92),Z4004,(R u92 Z605 92),(R u92 Z605 92)⟩,Z1544,(R u37 Z2278 37),(R u128 Z3195 128)⟩,⟨⟨Z830,Z4102,Z830,Z830⟩,Z1761,Z2413,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,Z4128,Z921,Z921⟩,Z1810,Z2488⟩,⟨⟨Z173,Z3756,Z173,Z173⟩,(R u21 Z1132 21),(R u37 Z1971 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z475,Z3929,Z475,Z475⟩,(R u92 (R u91 Z1422 91) 92),Z2166,(R u121 Z2973 121)⟩,⟨⟨Z694,Z4036,Z694,Z694⟩,(R Z1603 u79 79),Z2333,(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3602,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,Z4152,Z969,Z969⟩,Z1845,Z2588⟩,⟨⟨Z287,Z3789,Z287,Z287⟩,Z1193,Z2022,Z2804⟩,⟨⟨Z503,Z3951,Z503,Z503⟩,(R u85 Z1481 85),Z2220,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u15 Z747 15),Z4068,(R u15 Z747 15),(R u15 Z747 15)⟩,(R u101 (R u65 Z1692 65) 101),Z2361,Z3321⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3654,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1027,(R u101 Z1889 101),Z2639⟩,⟨⟨Z391,Z3861,Z391,Z391⟩,Z1235,(R u120 Z2056 120),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R u91 Z548 91),Z3992,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1514,Z2263,(R u121 Z3143 121)⟩,⟨⟨Z794,Z4085,Z794,Z794⟩,Z1737,Z2388,Z3380⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,(R u21 Z1080 21),(R u101 Z1932 101),(R u120 Z2679 120)⟩,⟨⟨(R u65 Z441 65),Z3898,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1312 u28 28) u58 58),Z2135,(R u121 Z2930 121)⟩,⟨⟨Z613,(R Z4011 u60 60),Z613,Z613⟩,Z1549,(R u37 Z2290 37),Z3231⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4106,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1771,(R Z2431 u79 79),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,Z4133,Z927,Z927⟩,Z1817,Z2541⟩,⟨⟨Z178,Z3762,Z178,Z178⟩,(R u21 Z1143 21),(R u101 Z1986 101),Z2770⟩,⟨⟨Z481,Z3934,Z481,Z481⟩,(R u92 (R u91 Z1426 91) 92),Z2170,(R u121 Z2977 121)⟩,⟨⟨Z705,Z4040,Z705,Z705⟩,(R (R Z1628 u28 28) u64 64),Z2341,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z980 91),Z4158,(R u91 Z980 91),(R u91 Z980 91)⟩,Z1858,Z2592⟩,⟨⟨Z293,Z3813,Z293,Z293⟩,(R Z1205 u56 56),(R Z2035 u56 56),Z2826⟩,⟨⟨Z512,Z3956,Z512,Z512⟩,(R u85 Z1490 85),Z2251,(R u128 Z3090 128)⟩,⟨⟨(R u15 Z778 15),Z4072,(R u15 Z778 15),(R u15 Z778 15)⟩,Z1712,Z2368,Z3327⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1045 21),(R u101 Z1895 101),Z2645⟩,⟨⟨Z401,Z3874,Z401,Z401⟩,(R u121 (R u91 Z1265 91) 121),(R u57 Z2070 57),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z566,Z3996,Z566,Z566⟩,Z1519,Z2267,Z3158⟩,⟨⟨Z814,Z4089,Z814,Z814⟩,Z1752,(R u15 Z2392 15),Z3412⟩⟩,⟨⟨⟨Z151,Z3716,Z151,Z151⟩,(R u85 Z1103 85),(R u101 Z1937 101),(R u120 Z2684 120)⟩,⟨⟨Z455,(R Z3915 u60 60),Z455,Z455⟩,(R u92 Z1325 92),(R Z2142 u58 58),(R u121 Z2934 121)⟩,⟨⟨(R u15 Z622 15),Z4015,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u15 Z1556 15),(R u101 Z2304 101),(R Z3235 u64 64)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4112,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1782,Z2435,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3557,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z931,(R Z4138 u60 60),Z931,Z931⟩,Z1824,(R Z2565 u58 58)⟩,⟨⟨Z183,Z3776,Z183,Z183⟩,(R u85 Z1167 85),(R u101 Z1998 101),(R u120 Z2790 120)⟩,⟨⟨Z491,Z3939,Z491,Z491⟩,(R u92 (R u91 Z1430 91) 92),(R (R Z2194 u44 44) u59 59),(R u121 Z2981 121)⟩,⟨⟨Z720,Z4044,Z720,Z720⟩,(R u128 (R u92 Z1639 92) 128),Z2345,(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1001,(R Z4165 u60 60),Z1001,Z1001⟩,Z1867,(R Z2615 u59 59)⟩,⟨⟨(R u15 Z318 15),Z3821,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1220,(R u120 Z2047 120),(R u120 Z2839 120)⟩,⟨⟨(R u15 Z519 15),Z3981,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1501,Z2255,Z3105⟩,⟨⟨(R u15 Z783 15),Z4077,(R u15 Z783 15),(R u15 Z783 15)⟩,Z1726,Z2374,Z3335⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u37 Z1906 37),Z2651⟩,⟨⟨Z405,Z3878,Z405,Z405⟩,(R u121 (R u91 Z1277 91) 121),(R u121 Z2093 121),(R u120 Z2908 120)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4000,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1533,Z2272,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z821,(R Z4098 u60 60),Z821,Z821⟩,Z1756,Z2399,Z3433⟩⟩,⟨⟨⟨Z157,Z3722,Z157,Z157⟩,(R u85 Z1109 85),Z1957,Z2689⟩,⟨⟨Z463,Z3920,Z463,Z463⟩,(R u92 (R u91 Z1369 91) 92),Z2152,(R u121 Z2938 121)⟩,⟨⟨Z654,Z4022,Z654,Z654⟩,(R u15 Z1563 15),(R u101 Z2316 101),(R u128 Z3245 128)⟩,⟨⟨Z896,Z4116,Z896,Z896⟩,Z1796,(R (R Z2458 u44 44) u64 64),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3512,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z903,Z4123,Z903,Z903⟩,Z1801,(R u128 Z2471 128)⟩,⟨⟨Z163,Z3746,Z163,Z163⟩,Z1129,(R u37 Z1962 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z472,Z3926,Z472,Z472⟩,(R u91 Z1384 91),Z2161,(R u121 Z2943 121)⟩,⟨⟨Z678,Z4032,Z678,Z678⟩,(R u91 Z1586 91),Z2329,(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z946,Z4147,Z946,Z946⟩,(R Z1842 u44 44),Z2574⟩,⟨⟨Z191,Z3784,Z191,Z191⟩,Z1187,Z2016,(R u120 Z2795 120)⟩,⟨⟨Z500,Z3946,Z500,Z500⟩,(R u21 Z1455 21),Z2217,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u15 Z742 15),Z4065,(R u15 Z742 15),(R u15 Z742 15)⟩,(R u37 (R u1 Z1672 1) 37),Z2354,Z3318⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1014 u28 28),(R u37 Z1875 37),Z2624⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3833,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u120 Z1227 120),(R u120 Z2053 120),Z2858⟩,⟨⟨Z542,Z3989,Z542,Z542⟩,Z1511,Z2260,(R u57 Z3118 57)⟩,⟨⟨Z790,Z4082,Z790,Z790⟩,Z1734,Z2385,Z3351⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3696,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R u37 Z1911 37),Z2675⟩,⟨⟨(R u65 Z434 65),Z3883,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1309 u28 28),(R u121 Z2109 121),(R u57 Z2927 57)⟩,⟨⟨(R u92 Z607 92),Z4005,(R u92 Z607 92),(R u92 Z607 92)⟩,Z1545,(R u37 Z2281 37),(R u128 Z3196 128)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4103,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1763,Z2414,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,(R Z4130 u60 60),Z922,Z922⟩,Z1811,(R u57 Z2490 57)⟩,⟨⟨Z174,Z3758,Z174,Z174⟩,(R u21 Z1133 21),(R u37 Z1972 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z476,Z3930,Z476,Z476⟩,(R u92 (R u91 Z1423 91) 92),Z2167,(R u121 Z2974 121)⟩,⟨⟨Z695,Z4037,Z695,Z695⟩,Z1606,Z2335,(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z970 91),Z4153,(R u91 Z970 91),(R u91 Z970 91)⟩,Z1846,Z2589⟩,⟨⟨Z288,Z3792,Z288,Z288⟩,Z1194,Z2026,Z2806⟩,⟨⟨Z504,Z3952,Z504,Z504⟩,(R u85 Z1482 85),Z2221,(R u121 Z3039 121)⟩,⟨⟨(R u15 Z748 15),Z4069,(R u15 Z748 15),(R u15 Z748 15)⟩,(R u101 (R u65 Z1698 65) 101),Z2362,Z3322⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3656,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u92 Z1029 92),(R u101 Z1890 101),Z2641⟩,⟨⟨Z393,Z3866,Z393,Z393⟩,(R u57 Z1242 57),(R u120 Z2057 120),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u91 Z554 91),Z3993,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1515,Z2264,(R u121 Z3144 121)⟩,⟨⟨Z795,Z4086,Z795,Z795⟩,Z1749,(R u15 Z2389 15),Z3384⟩⟩,⟨⟨⟨Z146,Z3712,Z146,Z146⟩,(R u21 Z1083 21),(R u101 Z1933 101),(R u120 Z2680 120)⟩,⟨⟨(R u65 Z443 65),Z3901,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1313 u58 58),(R (R Z2138 u44 44) u58 58),(R u121 Z2931 121)⟩,⟨⟨Z618,(R Z4012 u60 60),Z618,Z618⟩,Z1550,(R u37 Z2291 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4107,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1773,(R Z2432 u79 79),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3525,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z4134,Z928,Z928⟩,Z1818,Z2560⟩,⟨⟨Z179,Z3763,Z179,Z179⟩,(R u21 Z1144 21),(R u101 Z1995 101),Z2771⟩,⟨⟨Z484,Z3935,Z484,Z484⟩,(R u92 (R u91 Z1427 91) 92),Z2188,(R u121 Z2978 121)⟩,⟨⟨Z713,Z4041,Z713,Z713⟩,(R (R Z1629 u28 28) u64 64),Z2342,(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z982 91),Z4159,(R u91 Z982 91),(R u91 Z982 91)⟩,Z1859,Z2593⟩,⟨⟨(R Z295 u69 69),Z3816,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u120 Z1215 120),Z2042,(R Z2829 u56 56)⟩,⟨⟨(R u15 Z513 15),(R Z3958 u60 60),(R u15 Z513 15),(R u15 Z513 15)⟩,(R u85 Z1493 85),Z2252,(R u128 (R u92 Z3091 92) 128)⟩,⟨⟨(R u15 Z780 15),Z4073,(R u15 Z780 15),(R u15 Z780 15)⟩,Z1723,Z2370,Z3328⟩⟩,⟨⟨⟨Z113,Z3663,Z113,Z113⟩,(R u21 Z1046 21),(R u101 Z1898 101),Z2646⟩,⟨⟨Z402,Z3875,Z402,Z402⟩,(R u121 Z1268 121),(R u57 Z2074 57),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z567,Z3997,Z567,Z567⟩,Z1525,Z2268,Z3178⟩,⟨⟨Z816,Z4090,Z816,Z816⟩,Z1753,Z2394,Z3417⟩⟩,⟨⟨⟨Z152,Z3718,Z152,Z152⟩,(R u85 Z1104 85),(R u101 Z1938 101),(R u120 Z2685 120)⟩,⟨⟨Z459,Z3916,Z459,Z459⟩,(R u92 Z1328 92),(R (R Z2143 u44 44) u58 58),(R u121 Z2935 121)⟩,⟨⟨(R Z643 u5 5),Z4016,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1557,(R u101 Z2310 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z883,Z4113,Z883,Z883⟩,Z1785,Z2437,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3563,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,Z4139,Z932,Z932⟩,Z1825,(R Z2566 u58 58)⟩,⟨⟨Z184,Z3778,Z184,Z184⟩,(R u85 Z1169 85),(R u101 Z1999 101),(R u120 Z2791 120)⟩,⟨⟨Z492,Z3941,Z492,Z492⟩,(R u92 Z1440 92),(R (R Z2195 u44 44) u59 59),(R u121 Z2982 121)⟩,⟨⟨Z722,Z4045,Z722,Z722⟩,(R u128 (R u92 Z1645 92) 128),Z2346,(R u128 (R u120 Z3308 120) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1008,(R Z4166 u60 60),Z1008,Z1008⟩,Z1868,(R Z2616 u59 59)⟩,⟨⟨(R Z323 u5 5),Z3823,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1221 120),Z2048,(R u120 Z2840 120)⟩,⟨⟨Z521,Z3983,Z521,Z521⟩,Z1503,Z2256,(R u57 Z3106 57)⟩,⟨⟨(R u15 Z784 15),Z4078,(R u15 Z784 15),(R u15 Z784 15)⟩,Z1727,Z2375,Z3337⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),(R u37 Z1907 37),Z2657⟩,⟨⟨(R u1 Z408 1),Z3879,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1280 121),(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4001,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1536,Z2274,(R Z3182 u64 64)⟩,⟨⟨(R Z824 u79 79),Z4099,(R Z824 u79 79),(R Z824 u79 79)⟩,Z1757,(R u15 Z2401 15),Z3434⟩⟩,⟨⟨⟨Z158,Z3724,Z158,Z158⟩,(R u85 Z1110 85),Z1958,(R u120 Z2690 120)⟩,⟨⟨Z465,Z3921,Z465,Z465⟩,(R u92 (R u91 Z1370 91) 92),Z2154,(R u121 Z2939 121)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4023,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u15 Z1569 15),(R u101 Z2317 101),(R u128 Z3247 128)⟩,⟨⟨Z897,Z4117,Z897,Z897⟩,Z1797,(R Z2459 u64 64),Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3514,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z904,Z4124,Z904,Z904⟩,Z1808,(R u128 Z2475 128)⟩,⟨⟨Z164,Z3747,Z164,Z164⟩,(R u21 Z1130 21),(R u37 Z1969 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z473,Z3927,Z473,Z473⟩,(R u91 Z1393 91),Z2164,(R u121 Z2944 121)⟩,⟨⟨Z681,Z4033,Z681,Z681⟩,(R u91 Z1592 91),Z2330,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z962 u27 27),Z4148,(R Z962 u27 27),(R Z962 u27 27)⟩,(R Z1843 u44 44),Z2577⟩,⟨⟨(R Z270 u5 5),Z3786,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1188,Z2018,Z2796⟩,⟨⟨Z501,Z3948,Z501,Z501⟩,(R u21 Z1458 21),Z2218,(R u121 Z3036 121)⟩,⟨⟨(R u15 Z743 15),Z4066,(R u15 Z743 15),(R u15 Z743 15)⟩,(R u37 (R u1 Z1677 1) 37),Z2356,Z3319⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3652,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1015 u28 28),(R u37 Z1879 37),Z2630⟩,⟨⟨Z353,Z3835,Z353,Z353⟩,(R u120 Z1228 120),(R u120 Z2054 120),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u91 Z546 91),Z3990,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1512,Z2261,(R u121 Z3137 121)⟩,⟨⟨Z791,Z4083,Z791,Z791⟩,Z1735,(R u15 Z2386 15),Z3372⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),(R u37 Z1913 37),Z2676⟩,⟨⟨(R u65 Z437 65),Z3885,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1310 u28 28) u58 58),Z2112,(R u57 Z2928 57)⟩,⟨⟨(R u92 Z608 92),Z4007,(R u92 Z608 92),(R u92 Z608 92)⟩,Z1546,(R u37 Z2285 37),Z3209⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4104,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1765,Z2420,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z4131,Z924,Z924⟩,Z1813,(R u121 Z2516 121)⟩,⟨⟨Z176,Z3759,Z176,Z176⟩,(R u21 Z1140 21),(R u37 Z1974 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z478,Z3931,Z478,Z478⟩,(R u92 (R u91 Z1424 91) 92),Z2168,(R u121 Z2975 121)⟩,⟨⟨Z697,Z4038,Z697,Z697⟩,Z1608,Z2339,(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z971 91),(R Z4156 u60 60),(R u91 Z971 91),(R u91 Z971 91)⟩,Z1848,Z2590⟩,⟨⟨Z290,Z3800,Z290,Z290⟩,Z1196,Z2029,Z2823⟩,⟨⟨Z505,Z3953,Z505,Z505⟩,(R u85 Z1487 85),Z2222,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u15 Z749 15),Z4070,(R u15 Z749 15),(R u15 Z749 15)⟩,(R u101 (R u65 Z1703 65) 101),Z2365,Z3323⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3658,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,(R u101 Z1891 101),Z2642⟩,⟨⟨Z396,Z3868,Z396,Z396⟩,(R u57 Z1245 57),Z2064,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u91 Z558 91),Z3994,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1516,Z2265,(R u121 Z3150 121)⟩,⟨⟨Z796,Z4087,Z796,Z796⟩,Z1750,Z2390,Z3385⟩⟩,⟨⟨⟨Z149,Z3713,Z149,Z149⟩,(R u21 Z1085 21),(R u101 Z1934 101),Z2681⟩,⟨⟨(R u65 Z446 65),Z3903,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2140 u44 44) u58 58),(R u121 Z2932 121)⟩,⟨⟨(R u15 Z619 15),Z4013,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1552,(R u37 Z2294 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4109,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1774,(R Z2433 u79 79),Z3458⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3545,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z929,Z4135,Z929,Z929⟩,Z1819,(R Z2562 u58 58)⟩,⟨⟨Z180,Z3764,Z180,Z180⟩,(R u21 Z1145 21),(R u101 Z1996 101),(R Z2776 u56 56)⟩,⟨⟨Z486,(R Z3937 u60 60),Z486,Z486⟩,(R u92 (R u91 Z1428 91) 92),(R (R Z2191 u44 44) u59 59),(R u121 Z2979 121)⟩,⟨⟨Z718,Z4042,Z718,Z718⟩,(R (R Z1631 u28 28) u64 64),Z2343,(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z985,Z4160,Z985,Z985⟩,Z1865,Z2594⟩,⟨⟨(R Z298 u69 69),Z3817,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1217 120),(R u120 Z2043 120),(R u120 Z2837 120)⟩,⟨⟨Z516,Z3959,Z516,Z516⟩,Z1496,Z2253,(R u128 (R u92 Z3096 92) 128)⟩,⟨⟨(R u15 Z781 15),Z4074,(R u15 Z781 15),(R u15 Z781 15)⟩,Z1724,Z2372,Z3331⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1052 21),(R u101 (R Z1904 u69 69) 101),Z2647⟩,⟨⟨Z403,Z3876,Z403,Z403⟩,(R u121 Z1271 121),(R u57 Z2076 57),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R Z586 u28 28),Z3998,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1529,Z2269,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z817,Z4093,Z817,Z817⟩,Z1754,(R u15 Z2395 15),Z3418⟩⟩,⟨⟨⟨Z155,Z3719,Z155,Z155⟩,(R u85 Z1107 85),(R u101 Z1939 101),(R u120 Z2686 120)⟩,⟨⟨Z460,Z3917,Z460,Z460⟩,Z1331,Z2144,(R u121 Z2936 121)⟩,⟨⟨Z650,Z4017,Z650,Z650⟩,(R u15 Z1561 15),(R u101 Z2311 101),(R Z3237 u59 59)⟩,⟨⟨Z894,Z4114,Z894,Z894⟩,Z1788,Z2444,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3564,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z933,Z4140,Z933,Z933⟩,Z1837,(R Z2567 u58 58)⟩,⟨⟨Z185,Z3780,Z185,Z185⟩,(R u85 Z1170 85),(R u101 Z2000 101),(R u120 Z2792 120)⟩,⟨⟨Z495,Z3942,Z495,Z495⟩,(R u92 Z1446 92),(R Z2196 u59 59),(R u121 Z3026 121)⟩,⟨⟨Z723,(R Z4047 u60 60),Z723,Z723⟩,(R u128 (R u92 Z1650 92) 128),Z2348,(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1010 u28 28),Z4167,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1869,(R Z2618 u59 59)⟩,⟨⟨Z332,Z3824,Z332,Z332⟩,(R u120 Z1223 120),(R u120 Z2049 120),(R u120 Z2841 120)⟩,⟨⟨(R u15 Z525 15),Z3984,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1504,Z2257,(R u57 Z3111 57)⟩,⟨⟨(R u15 Z785 15),Z4079,(R u15 Z785 15),(R u15 Z785 15)⟩,Z1728,Z2379,Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3689,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1066 85),(R u37 Z1908 37),Z2663⟩,⟨⟨(R u1 Z411 1),Z3880,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1288,(R u121 Z2100 121),(R u57 Z2924 57)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4002,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1540,Z2275,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z826 u79 79),Z4100,(R Z826 u79 79),(R Z826 u79 79)⟩,Z1758,(R u15 Z2402 15),Z3436⟩⟩,⟨⟨⟨Z159,Z3733,Z159,Z159⟩,(R u85 Z1111 85),(R u37 Z1959 37),(R u120 Z2692 120)⟩,⟨⟨Z469,Z3922,Z469,Z469⟩,(R u92 (R u91 Z1372 91) 92),Z2157,(R u121 Z2940 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4024,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u15 Z1573 15),(R u101 Z2320 101),Z3263⟩,⟨⟨Z898,Z4118,Z898,Z898⟩,Z1798,(R (R Z2460 u44 44) u64 64),Z3508⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

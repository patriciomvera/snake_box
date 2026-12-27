import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2506950 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879686309) (lf 6376104027) (lf 3490135)) (node (lf 110511187370117) (lf 101167352037526) (lf 13060772241828601151522) (lf 126453501706256)) (node (lf 47830836387863) (lf 56630687899719) (lf 141303419363565) (lf 983075)) (node (lf 319523) (lf 14027448519) (lf 3522841) (lf 123158724870216))) (node (node (lf 1409359877) (lf 7449600047) (lf 6241820749) (lf 3309923)) (node (lf 25840603766799) (lf 4094074909) (lf 8121016393) (lf 10201423896)) (node (lf 118207768879239) (lf 1646665) (lf 8523833403) (lf 139649252048936)) (node (lf 30239321546759) (lf 101553901283135817486237712) (lf 3260715) (lf 126458199326806))) (node (node (lf 1543577607) (lf 3288670225) (lf 69825364451415) (lf 3391859)) (node (lf 1543675923) (lf 8523341855) (lf 1941613) (lf 10469965852)) (node (lf 6789122479188201341064) (lf 12175328519692063703106) (lf 140754603065534) (lf 109963377180726)) (node (lf 2751782949) (lf 8855378520966094717072) (lf 3522871) (lf 16107044971))) (node (node (lf 13745036271623) (lf 92484965266054652776169490) (lf 1144037465621479630) (lf 3539325)) (node (lf 46732801155093) (lf 581699) (lf 110620845065368920025317422) (lf 17046683678)) (node (lf 121506572181645) (lf 14027432133) (lf 3416479) (lf 15033172035)) (node (lf 483373) (lf 1540282755446358038) (lf 3162443) (lf 483373)))) (node (node (node (lf 1106053) (lf 12684992677) (lf 14967070875) (lf 3178845)) (node (lf 110512261177481) (lf 12416630936) (lf 7449927751) (lf 10200793112)) (node (lf 30238650327059) (lf 98531217785703672605851654) (lf 1153054011731607728) (lf 100066832859176)) (node (lf 1368227) (lf 16040714439) (lf 3522847) (lf 131954818023496))) (node (node (lf 4630683653) (lf 16040468655) (lf 123709890863261) (lf 3211625)) (node (lf 26939175854089) (lf 4094074925) (lf 8121098281) (lf 139648178307096)) (node (lf 963853893275631750) (lf 119310502125765) (lf 208915397443644) (lf 13422362676)) (node (lf 88859811084653856798556166) (lf 132506252353743) (lf 3211569) (lf 139652339056726))) (node (node (lf 4764917767) (lf 91882494582086001678942224) (lf 52232641437727) (lf 3408249)) (node (lf 10403094675) (lf 69823216607263) (lf 16175177933) (lf 426014)) (node (lf 7969822190145161576584) (lf 1695939) (lf 141304358904033) (lf 126456051843126)) (node (lf 97318121824421) (lf 6107619411) (lf 3408193) (lf 17046683755))) (node (node (lf 13745036271621) (lf 1387141674136125460) (lf 1585320401457348688) (lf 3441023)) (node (lf 83417800140907063963435012) (lf 1630403) (lf 140203907735727) (lf 12215148598)) (node (lf 8117414155484147122316) (lf 13758931085) (lf 3383707) (lf 876611)) (node (lf 1433773) (lf 122609976533143) (lf 3293515) (lf 1433773)))) (node (node (node (lf 1204359) (lf 15906218125) (lf 6510321755) (lf 3375457)) (node (lf 9887797121271134789636) (lf 4094124083) (lf 15973802182) (lf 100065759117336)) (node (lf 47830836371463) (lf 118210990497927) (lf 811059) (lf 11274977320)) (node (lf 10773096719422698307588) (lf 62128917192783) (lf 3309861) (lf 15033172052))) (node (node (lf 13221568645) (lf 16040452239) (lf 69825498701915) (lf 3244397)) (node (lf 10035389090457605750792) (lf 4228341815) (lf 1621361843396739112) (lf 100066027552796)) (node (lf 153933305790472) (lf 972891882211819716) (lf 69826438225983) (lf 15435874356)) (node (lf 127004935774343) (lf 114912724066449) (lf 3375413) (lf 131956428636256))) (node (node (lf 11208302727) (lf 132503030833297) (lf 105785658223678075989245982) (lf 3539321)) (node (lf 29138736029715) (lf 105015844192430) (lf 1957999) (lf 13422362654)) (node (lf 120407060603027) (lf 1679437) (lf 3187075) (lf 12214796342)) (node (lf 101716705222821) (lf 1531274456545771588) (lf 3522881) (lf 17046683768))) (node (node (lf 40133852274697) (lf 1396149973036711974) (lf 193520556802128) (lf 9664102416)) (node (lf 83572884127876) (lf 11953832472922519257092) (lf 8855513644349823500462) (lf 13423108168)) (node (lf 52231030431767) (lf 8707854109071898083468) (lf 3457297) (lf 16107044931)) (node (lf 1053944579064430754) (lf 118761685827734) (lf 3293521) (lf 1053944579064430754)))) (node (node (node (lf 1597587) (lf 4228259887) (lf 6510321749) (lf 3514795)) (node (lf 112710479093893) (lf 4094124085) (lf 130857387475110) (lf 10201235480)) (node (lf 84023517438318590189256710) (lf 127008023044231) (lf 1040507) (lf 11275165736)) (node (lf 11611185285) (lf 53331750395921) (lf 3522857) (lf 16107044948))) (node (node (lf 13221666949) (lf 7583703087) (lf 53332690001951) (lf 3285391)) (node (lf 7674638256168252850316) (lf 4228309023) (lf 876643) (lf 117658213859356)) (node (lf 101715094462601) (lf 972891882211819656) (lf 1720444884026638398) (lf 983092)) (node (lf 8486285992611741450374) (lf 132506252353737) (lf 3522869) (lf 15772467302))) (node (node (lf 11208417415) (lf 3959857203) (lf 140202833862871) (lf 3391869)) (node (lf 29139004497941) (lf 21475344432) (lf 69826438291535) (lf 15435874334)) (node (lf 1286173) (lf 5436448781) (lf 3260675) (lf 688195)) (node (lf 828755251310133384) (lf 1531274456545656852) (lf 3293509) (lf 828755251310133384))) (node (node (lf 110511187370119) (lf 105015777091751) (lf 9445746397716005191840) (lf 109960827043856)) (node (lf 30238247673875) (lf 918844288368394372) (lf 7584211053) (lf 15436374118)) (node (lf 123705863938193) (lf 6375989319) (lf 3375385) (lf 17046683715)) (node (lf 7315267629) (lf 119311441666201) (lf 3490133) (lf 7315267629))))) (node (node (node (node (lf 155653) (lf 12685025453) (lf 6376087635) (lf 3539287)) (node (lf 110512261111941) (lf 104465886920854) (lf 15839297700) (lf 131951059927056)) (node (lf 30238247673863) (lf 47833655336967) (lf 1153054011731837136) (lf 1335416)) (node (lf 417827) (lf 16040730831) (lf 3293467) (lf 126457259802696))) (node (node (lf 2483101701) (lf 11879702695) (lf 6241820701) (lf 3342691)) (node (lf 9961593105863934074886) (lf 499765) (lf 8121016361) (lf 15771828248)) (node (lf 118209782161559) (lf 4899528773) (lf 8255283293) (lf 12214255668)) (node (lf 56628540153895) (lf 123709085573321) (lf 3309867) (lf 15772336214))) (node (node (lf 2617319431) (lf 7583703081) (lf 52232909938719) (lf 3506547)) (node (lf 3422724115) (lf 69823216705591) (lf 7584194637) (lf 139648446742556)) (node (lf 7969714099905612644488) (lf 1695949) (lf 140754602934462) (lf 12214501430)) (node (lf 2751782921) (lf 5839167571) (lf 3277119) (lf 16108052592))) (node (node (lf 22541129293831) (lf 33538661834773) (lf 1843297) (lf 3359103)) (node (lf 46731190509573) (lf 680003) (lf 140203907735783) (lf 11275624488)) (node (lf 8117288054694580748428) (lf 14832771277) (lf 3449251) (lf 15033983072)) (node (lf 483375) (lf 1540278906820018198) (lf 3195211) (lf 483375)))) (node (node (node (lf 1204357) (lf 11611185293) (lf 122060556427418) (lf 3211615)) (node (lf 110512261243017) (lf 12416516248) (lf 6912794663) (lf 10939990040)) (node (lf 47830836371475) (lf 118211393167559) (lf 1153054011597390000) (lf 11274838056)) (node (lf 1351717) (lf 13893165199) (lf 3178789) (lf 13422755912))) (node (node (lf 4630814725) (lf 12819226791) (lf 121510666272924) (lf 3228009)) (node (lf 44533509398537) (lf 4094074909) (lf 7583899689) (lf 10469228572)) (node (lf 1253401) (lf 110514274869385) (lf 208915397312572) (lf 688180)) (node (lf 127005338443943) (lf 123709085573265) (lf 3277107) (lf 126458870415456))) (node (node (lf 4765048839) (lf 132503030849705) (lf 69825364418591) (lf 3424633)) (node (lf 10403111059) (lf 96114251522628260181950494) (lf 16175177901) (lf 12214255646)) (node (lf 7969822190145161560200) (lf 1794255) (lf 17249059056) (lf 12214689846)) (node (lf 92919941079177) (lf 5839151123) (lf 3440961) (lf 17047576702))) (node (node (lf 22541666164741) (lf 1387137825643986964) (lf 193520556818524) (lf 3539327)) (node (lf 83418980732527781374738436) (lf 1613893) (lf 140203773452495) (lf 548899)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 3178761) (lf 1925187)) (node (lf 1417379) (lf 122060287959238) (lf 3342667) (lf 1417379)))) (node (node (node (lf 1335431) (lf 8707709976289488437388) (lf 6241869909) (lf 3408225)) (node (lf 86321394720901) (lf 4228341811) (lf 15973802150) (lf 10201096216)) (node (lf 47832447049751) (lf 127007083520135) (lf 679987) (lf 117659019165736)) (node (lf 95119098552453) (lf 53331750412305) (lf 3326245) (lf 15435874388))) (node (node (lf 10000375941) (lf 1450033) (lf 53332690034719) (lf 3309933)) (node (lf 6493974569610265067656) (lf 4228341791) (lf 1925227) (lf 10469531676)) (node (lf 153933305774088) (lf 7969930299079227113608) (lf 1720444884832075870) (lf 876596)) (node (lf 127005875364007) (lf 132506252353741) (lf 3391797) (lf 15033368672))) (node (node (lf 13355786375) (lf 132503030800529) (lf 123710025195735) (lf 3187075)) (node (lf 46730922074131) (lf 175926021685296) (lf 69826572574823) (lf 688158)) (node (lf 120409073885339) (lf 5436448837) (lf 3195139) (lf 139650191573046)) (node (lf 97318121808009) (lf 1531274456545771540) (lf 3547567) (lf 97318121808009))) (node (node (lf 40134926082057) (lf 1396149973036711958) (lf 141302345441489) (lf 100065222246416)) (node (lf 85771907383428) (lf 13758963909) (lf 9372026984762365821102) (lf 1335380)) (node (lf 10551816850382935736334) (lf 1695823) (lf 3178773) (lf 16107724912)) (node (lf 1417261) (lf 122060220711062) (lf 3375445) (lf 1417261)))) (node (node (node (lf 873787397950718084) (lf 7449485359) (lf 53332555767837) (lf 3539297)) (node (lf 112711552966797) (lf 499771) (lf 8121098343) (lf 117657945423896)) (node (lf 100615582834835) (lf 7896134315035445444742) (lf 1007707) (lf 15771959336)) (node (lf 774711505958748292) (lf 62128917192777) (lf 3162411) (lf 983124))) (node (node (lf 13221798021) (lf 3288703017) (lf 69825498701903) (lf 3342703)) (node (lf 7674638256168252850312) (lf 8523341879) (lf 1007723) (lf 126454307012636)) (node (lf 119309428007063) (lf 972891882211803272) (lf 141304358887615) (lf 17046683700)) (node (lf 8486322024707295297670) (lf 123709085524113) (lf 3359031) (lf 131956831289446))) (node (node (lf 13355901063) (lf 3557187603) (lf 140202833862863) (lf 3416479)) (node (lf 46731190542357) (lf 21475328048) (lf 69826438291503) (lf 1925150)) (node (lf 51131384569877) (lf 6241755205) (lf 3293443) (lf 1597524)) (node (lf 828759099802173576) (lf 1761367) (lf 3227975) (lf 828759099802173576))) (node (node (lf 84122371432581) (lf 105015642742935) (lf 9445746397716005126304) (lf 9664364560)) (node (lf 47830433718291) (lf 1630279) (lf 62129856946257) (lf 1335403)) (node (lf 123705863905425) (lf 7449731143) (lf 3408153) (lf 17047249022)) (node (lf 4094009381) (lf 123709622395033) (lf 3359063) (lf 4094009381))))) (node (node (node (node (lf 548871) (lf 11879686285) (lf 104576584825608357357961242) (lf 3391835)) (node (lf 92919001391241) (lf 101717107875993) (lf 1892455) (lf 9664659472)) (node (lf 47830433718279) (lf 56630687948871) (lf 1153054011731837104) (lf 17046986878)) (node (lf 811043) (lf 14027448463) (lf 3440925) (lf 13422649416))) (node (node (lf 4630585349) (lf 12819243183) (lf 105180088500219139439820828) (lf 3359079)) (node (lf 113809185431687) (lf 499757) (lf 6912811049) (lf 131951596797976)) (node (lf 118209782145171) (lf 40136939708425) (lf 7315628093) (lf 548916)) (node (lf 56628540203047) (lf 132505178595529) (lf 3326251) (lf 131955757547606))) (node (node (lf 4764803079) (lf 62125695639569) (lf 69825364451359) (lf 3252619)) (node (lf 3422740499) (lf 69823216705567) (lf 7584194605) (lf 1335326)) (node (lf 7969822190145161576596) (lf 1679555) (lf 1153061708313116862) (lf 117659958689846)) (node (lf 3288670245) (lf 6107603027) (lf 3350935) (lf 983147))) (node (node (lf 22541666164743) (lf 29140480991253) (lf 53332690051153) (lf 3383707)) (node (lf 46732801187861) (lf 811075) (lf 132507192058063) (lf 426019)) (node (lf 8117414157133615939732) (lf 14027432077) (lf 3514795) (lf 15435874371)) (node (lf 876591) (lf 1540282755446259734) (lf 3244363) (lf 876591)))) (node (node (node (lf 1335429) (lf 15906218149) (lf 1810525) (lf 3318163)) (node (lf 7379382255801213173892) (lf 1531963) (lf 61029808136231) (lf 92369177608216)) (node (lf 47832446984211) (lf 127007486189767) (lf 1007699) (lf 13087604776)) (node (lf 29140078370853) (lf 1712209) (lf 3195173) (lf 139651399532616))) (node (node (lf 9463472261) (lf 11745419407) (lf 1826911) (lf 3342697)) (node (lf 10035244958226898321416) (lf 12685099180) (lf 8120770601) (lf 92369446043676)) (node (lf 153933305790484) (lf 114912455598217) (lf 208914457788476) (lf 14362001460)) (node (lf 100616656707719) (lf 123709085556937) (lf 3309875) (lf 15033262176))) (node (node (lf 9597689991) (lf 97318390276241) (lf 69825364353055) (lf 3449251)) (node (lf 84672462880915) (lf 140200551866551) (lf 15906480301) (lf 548894)) (node (lf 1269787) (lf 1794243) (lf 17248944352) (lf 15772074038)) (node (lf 101716705222823) (lf 51132995624981) (lf 3473729) (lf 16107110512))) (node (node (lf 40133852209157) (lf 1387141674136010772) (lf 1585320401457348688) (lf 85771570872336)) (node (lf 86321931657363) (lf 46734412161093) (lf 140203773452463) (lf 1335363)) (node (lf 52228882915351) (lf 14832738445) (lf 3178765) (lf 1597547)) (node (lf 1532077) (lf 999917878962077846) (lf 3359055) (lf 1532077)))) (node (node (node (lf 1597575) (lf 1433647) (lf 6241869853) (lf 3440993)) (node (lf 95118293082253) (lf 12685107355) (lf 130857387475110) (lf 13087473688)) (node (lf 47832446984199) (lf 127008023109831) (lf 1666398938913718322) (lf 123156577386536)) (node (lf 11611218085) (lf 53331750395977) (lf 3211559) (lf 876628))) (node (node (lf 11074117765) (lf 3288719401) (lf 53332690001999) (lf 3342701)) (node (lf 7674566190327676371080) (lf 8523341883) (lf 893035) (lf 109961632350236)) (node (lf 101715094462613) (lf 936859236700815496) (lf 1720444884832075838) (lf 1925172)) (node (lf 127005875298439) (lf 123709085556881) (lf 3424565) (lf 139653010145376))) (node (node (lf 11208351879) (lf 1080961229026328744) (lf 140202833862875) (lf 3219847)) (node (lf 46731190509587) (lf 21475344444) (lf 69826572574799) (lf 14362001438)) (node (lf 119857237680274) (lf 6241787981) (lf 3227907) (lf 13422362691)) (node (lf 828759099802173604) (lf 1531270608053633044) (lf 3178821) (lf 828759099802173604))) (node (node (lf 79791760605864921497911300) (lf 1396146124410372118) (lf 9445746397716005191888) (lf 9664225296)) (node (lf 1237015) (lf 112713432342661) (lf 9372022478413690945710) (lf 14362632278)) (node (lf 88521223381137) (lf 6376005711) (lf 3211543) (lf 983107)) (node (lf 3288703013) (lf 123709622509769) (lf 3391829) (lf 3288703013)))) (node (node (node (lf 1089541) (lf 4228243495) (lf 6510321741) (lf 3195235)) (node (lf 918828891648401540) (lf 4094124085) (lf 7584145481) (lf 123155503644696)) (node (lf 118207768879251) (lf 8486430125394151096454) (lf 1007675) (lf 131952670539816)) (node (lf 1368103) (lf 53331750363153) (lf 3195179) (lf 17046683732))) (node (node (lf 7231862348606289805445) (lf 3288702993) (lf 53332689936415) (lf 3482023)) (node (lf 7674638256168252833928) (lf 4228243487) (lf 1941739) (lf 15771861020)) (node (lf 101715094446217) (lf 745549) (lf 140203773386943) (lf 12214362166)) (node (lf 1384489) (lf 132505178546321) (lf 3408183) (lf 15436021862))) (node (node (lf 13356032135) (lf 3959873587) (lf 140202699612375) (lf 3441021)) (node (lf 29138736029701) (lf 1597507) (lf 61029808201775) (lf 16107044894)) (node (lf 10478164998020038606868) (lf 7315497029) (lf 3326211) (lf 14362001475)) (node (lf 828759099802157192) (lf 52232641372183) (lf 3293511) (lf 828759099802157192))) (node (node (lf 92918464454789) (lf 104465954168998) (lf 9445746397715736690848) (lf 117657408552976)) (node (lf 17044108140551) (lf 47834058006599) (lf 62129856946225) (lf 1925283)) (node (lf 123156108116112) (lf 7449862223) (lf 3424537) (lf 13422461000)) (node (lf 7315234853) (lf 119311374549144) (lf 3408215) (lf 7315234853))))) (node (node (node (node (lf 9518817198302440767492) (lf 15906250925) (lf 14967087323) (lf 3440987)) (node (lf 110511187435657) (lf 12416630952) (lf 7449927779) (lf 85772107743256)) (node (lf 47832447000599) (lf 56630687883271) (lf 1085498367919390896) (lf 11274715176)) (node (lf 1351843) (lf 14966972615) (lf 3490077) (lf 15772221512))) (node (node (lf 2483200005) (lf 11879702671) (lf 123709890977949) (lf 3178857)) (node (lf 113261375774854) (lf 499741) (lf 8121098313) (lf 10201530392)) (node (lf 118209782145159) (lf 114912455614661) (lf 208915397443676) (lf 1597492)) (node (lf 56628540137479) (lf 114912858284177) (lf 3178801) (lf 14362280022))) (node (node (lf 2617434119) (lf 7583703057) (lf 69825364418639) (lf 3375481)) (node (lf 10134659219) (lf 69823216672799) (lf 13429734148749316948012) (lf 11274616862)) (node (lf 7969822186296669536392) (lf 1794253) (lf 140203706269886) (lf 123157516910646)) (node (lf 10920688686960707141640) (lf 5704933395) (lf 3375425) (lf 1925240))) (node (node (lf 40133852209159) (lf 1387141674136125476) (lf 1585320401457348688) (lf 3408255)) (node (lf 46732801122309) (lf 1614019) (lf 140203907735759) (lf 1335348)) (node (lf 8117414157133615939724) (lf 14832738501) (lf 3547567) (lf 15436636262)) (node (lf 10994736881380318609442) (lf 12617996332616565440534) (lf 3260747) (lf 10994736881380318609442)))) (node (node (node (lf 1597573) (lf 15906349229) (lf 53332555817045) (lf 3342687)) (node (lf 7379454313395251101828) (lf 4228358203) (lf 13208364209366475784230) (lf 10200973336)) (node (lf 30238650327047) (lf 127008023060679) (lf 1007667) (lf 109962437656616)) (node (lf 29139809902597) (lf 53331750412361) (lf 3227941) (lf 14362001492))) (node (node (lf 10000343173) (lf 16040452263) (lf 53332690034775) (lf 3178861)) (node (lf 10035389090457605750796) (lf 1564735) (lf 1621357445350228008) (lf 10469408796)) (node (lf 1261021641035644936) (lf 119310502109321) (lf 2089087) (lf 15033172020)) (node (lf 127005875314855) (lf 132505178579145) (lf 3326259) (lf 15772418144))) (node (node (lf 10134560903) (lf 132503030833321) (lf 105785658228184424664121374) (lf 3506553)) (node (lf 1220629) (lf 140200551833775) (lf 1080994218401956012) (lf 1597470)) (node (lf 10404224882845128286226) (lf 1053962173398220994) (lf 3162371) (lf 131953610063926)) (node (lf 101716168335497) (lf 51132995510293) (lf 3506497) (lf 139654083887216))) (node (node (lf 22541666230281) (lf 1499191) (lf 193520556818512) (lf 10939924496)) (node (lf 86321931657349) (lf 46734143692805) (lf 9372026984762366017742) (lf 1597603)) (node (lf 52228882882575) (lf 15906480269) (lf 3211535) (lf 1925315)) (node (lf 1532079) (lf 122060287959190) (lf 3178833) (lf 1532079)))) (node (node (node (lf 1335443) (lf 3288719399) (lf 53332555767885) (lf 3490145)) (node (lf 112710479126669) (lf 1548349) (lf 15503769766) (lf 109961363914776)) (node (lf 84022336846697872777953286) (lf 118211393151111) (lf 3080313) (lf 126455112319016)) (node (lf 11342749829) (lf 62128917192781) (lf 3309863) (lf 1925204))) (node (node (lf 13221601413) (lf 3288719377) (lf 69825498701911) (lf 3211631)) (node (lf 7674638247921714299016) (lf 4228309039) (lf 909419) (lf 10469670940)) (node (lf 101715631349911) (lf 972888033719779464) (lf 1720444884831944766) (lf 16107044916)) (node (lf 6715398561535624495238) (lf 132505178579089) (lf 3506485) (lf 15435915366))) (node (node (lf 13355835527) (lf 3691421747) (lf 123710025162959) (lf 3375485)) (node (lf 46732801122323) (lf 175926021685296) (lf 69826572574767) (lf 15033171998)) (node (lf 119859250946194) (lf 7315529805) (lf 3252619) (lf 13423370312)) (node (lf 792726454291169416) (lf 12544200348022960848916) (lf 3227973) (lf 792726454291169416))) (node (node (lf 92919001325703) (lf 1396149973036613654) (lf 8302034753247350751392) (lf 13087408144)) (node (lf 17044108140563) (lf 13490495621) (lf 1974385) (lf 15033720928)) (node (lf 123705863938201) (lf 7449747535) (lf 3277079) (lf 1597560)) (node (lf 4094042157) (lf 123709622509721) (lf 3424597) (lf 4094042157)))) (node (node (node (lf 872488965) (lf 7449468967) (lf 6510321693) (lf 3228003)) (node (lf 918828892453707908) (lf 4094074925) (lf 7584145449) (lf 126454038577176)) (node (lf 100615582834823) (lf 8486466157489704943750) (lf 8523833435) (lf 11275272232)) (node (lf 30239724216359) (lf 62128917192721) (lf 3244331) (lf 123159664394326))) (node (node (lf 1105927) (lf 7583703085) (lf 69825498701855) (lf 3359091)) (node (lf 1204243) (lf 8523341871) (lf 1958123) (lf 131951865233436)) (node (lf 101715631349897) (lf 647235) (lf 140754603065566) (lf 13087719478)) (node (lf 26940786663461) (lf 132506252353681) (lf 3506487) (lf 139653412798566))) (node (node (lf 1122313) (lf 3691405331) (lf 140202699579599) (lf 3506557)) (node (lf 46730922074117) (lf 565315) (lf 69826438094895) (lf 983070)) (node (lf 10478164998020038557708) (lf 7315628109) (lf 3350935) (lf 14362894422)) (node (lf 385069) (lf 1540282755446358086) (lf 3342663) (lf 385069))) (node (node (lf 92919001325701) (lf 104465954168982) (lf 9445746396616225063072) (lf 123154966773776)) (node (lf 30238650343447) (lf 56630151028807) (lf 7584194609) (lf 16107462768)) (node (lf 303139) (lf 100949364644900102929432590) (lf 3490073) (lf 117661166649416)) (node (lf 7315365933) (lf 1794139) (lf 3424599) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d3a3e9c2b905a9 0x18523eac7490936 0x14da30ac57d0c9a 0xf0c1f047d78a32) (w 0x149c28683d08fb3 0x1f7628685368fb7 0x15e42b485fb07c9 0xda404e47df8262)) (q (w 0x1f8621c83e4813b 0x95c3f1c0e104d1 0x1f9e22f83ea8fcb 0x16ea3f4c6650bf5) (w 0x9cc2bc85bb8cca 0x1fae0708257025a 0x184c3f6c65b0cb1 0xda41b381688fdf))) (q (q (w 0x1fc6083812c82d3 0x55a3f9c4d30a69 0x1fd60b1816b052a 0xf843fbc7e90af1) (w 0x14dc28782728ff3 0x159433485bf0ff7 0x1ff62ff86010ac6 0x9ca3ffc51307c1)) (q (w 0x200e089880184ae 0x198a402c3c307a5 0x14dc32b88078cca 0x202628c844b0a56) (w 0x202e1e1811307c5 0x44c22587fd07c1 0xc2c1f6480d8786 0x364134480f88ae)))) (q (q (q (w 0x1f82408c5130542 0x9e40dd47e18202 0x199432348138456 0x205e28b88158cc6) (w 0x17ce2fd86650be5 0x178a40cc65b0b91 0x1994308481b8caa 0x145240fc663103b)) (q (w 0x16d231fc5690c7e 0xfe43cf48218c9a 0xfec3bf48238f02 0x16c2411c82307ee) (w 0x196c2fa48258b76 0x145a414c613104f 0x17ea415c5630c96 0x6bc24b481d903a))) (q (q (w 0x125a417c30f105b 0x186430b4831861e 0x16ca41ac5cf1067 0xc3c1f848379032) (w 0x20ee32685f69073 0x11a241ec50d0a65 0xfb2234c3d91052 0xaec29b483f8622)) (q (w 0x210e33285c69083 0x171a08bc575022d 0xee423f45758b76 0x211e12b826a908b) (w 0x193a2c3c5650b0d 0x185e30b85170aca 0xd042d1860d0bd1 0xc4400d484983ce))))) (q (q (q (q (w 0x2136157827e9097 0x16960f3855f0b49 0x1922427c31107e1 0x214628b85b30cb6) (w 0xa143914853908e 0xa1435848558e0e 0xd8419c48578d5a 0x196c2d94859866e)) (q (w 0x1c0c3bb801a90b7 0x217630c85b68eef 0xfe43d3485f8bf2 0xb340f848618f16) (w 0x198e421866290c7 0x212a421c6190bf1 0x5dc36b484b85d2 0x61c0c481d890cb))) (q (q (w 0x21a6326864a90cf 0x209c324486b8b96 0xf0c436c51707aa 0x20fe229883e90df) (w 0x14da312c6650c49 0x144c1ea48718a3e 0x168e2d181e690e7 0xd3a43ac1af0501)) (q (w 0x11fc1c3840706ce 0x544205440788fa 0x21e612781dc90ef 0x1b3e36286cf0035) (w 0x21ee36a8121023a 0x1ba20afc41f02bd 0x6a43ec1890502 0x1dec3a9811f0236)))) (q (q (q (w 0x22062ba82d490ff 0x1972410c8210cb9 0x208429548838c9a 0x221604381429043) (w 0x9c2443c2bb04e1 0x222e15d88899102 0xb54446c8190cb1 0x224612382da911f)) (q (w 0x1b4a449c0ef0295 0x159c30148958572 0x9a21f3c5c107ce 0x206c31b46038a26) (w 0x17fa44bc4e10682 0x226e33488998c9a 0x167c44ec6450aa9 0x22742f2489f800e))) (q (q (w 0x14aa44ec341000e 0x228e23888a18fde 0x1792452c25704cd 0x10dc1ef48a78c8a) (w 0x22ae15d82d89153 0x29a456c25704e1 0x207c29b422d845a 0x15762af855c915f)) (q (w 0x16fc2afc6190c01 0x22ce308846a9163 0x17ec1ef48b58832 0x22d61e188b50ad2) (w 0x15a62fd85691165 0x146429348b387be 0x22e615d88ac916f 0x22ee20d80e507a5)))))) (q (q (q (q (q (w 0xb523f7c7ef08e1 0x1f9245ec46b106a 0xa8c13448bf8546 0x223e447852a9183) (w 0x9a441bc83705a9 0x2286450846a9187 0x231628482070a05 0xb6c463c88d0a51)) (q (w 0xa8c44548c98546 0x22c413a48cb84ae 0x41c12b83e51163 0x233e2628528919b) (w 0x1602468c4fd0a51 0x36c35745818ace 0x20ee41d865c91a7 0x17e4295850d07a5))) (q (q (w 0x16dc2b185650cba 0x155400345658b6a 0x17dc1e945558aae 0x9a432e85130ac6) (w 0x22a22abc5650a56 0x158e1e183d30be6 0x16d6135851307a5 0x4ca46ac2a30aad)) (q (w 0x10fc36448d780e6 0x10dc45a48d988d6 0x235607088d4916b 0x149a46dc5a50c75) (w 0x159c2cc48dd86ba 0x17062b385c08b33 0x14d20d5c1ab03e1 0x38442348df855e)))) (q (q (q (w 0x159e2b385b891c3 0x9a22dcc89f03cd 0x227e28785658aca 0x235646a82a301c2) (w 0x106446a48e38e0e 0x167e2cf81e691cb 0x239e1e9850d0a4d 0x14b22f2c5e50681)) (q (w 0x143429548e9911a 0x15842fa865907a2 0x23b6216854691d7 0x15ea168c1ed05a1) (w 0x1ad2477c5b30cb6 0x38413548f181b6 0x234e07088d291e7 0x5aa47ac0ff0d91))) (q (q (w 0x143c29b48f78126 0x23ee413857a91f3 0x1a47ec41707a1 0xf8a2a7c5510a9e) (w 0x22c41f145518fee 0xf4c47d812c8fef 0x15f6326857c9163 0x23fe09688fb8b96)) (q (w 0x1b22480c2c10da9 0x241616c89038582 0x22a2483c2b904ed 0x20642fa49098786) (w 0x242e08086ca9033 0x9a2486c25704e9 0x4c2487c5610b66 0x23ee03982db11f6))))) (q (q (q (q (w 0x223e28c82bb111d 0x4ca488c2a30a51 0x2204456491381ba 0x245e21683ee922b) (w 0x14aa48cc0950171 0x196448dc2690a1e 0x24522b0c5610b66 0x217413445b38546)) (q (w 0x11ba32cc12d0afe 0x246a42ec3e5103a 0x2d22dbc65f0b6e 0x21405d465f80f6) (w 0x2036163880c922b 0x159615580e50ac9 0x99a48ec2b91159 0x247e1518837906e))) (q (q (w 0x15a621c856907c9 0x236a490c2c10a6d 0x88428a84e1030a 0x13ec14e826306ee) (w 0x14cc3eb84b503fe 0x190c293852b08ce 0x186432b86110cd2 0x17fc30086650c9a)) (q (w 0xf0c48485630bf6 0x13ee21b84190a32 0x22222b1c2c10fad 0x17ee15182570572) (w 0x16da2ffc1130dc1 0xf7a2fcc5f90c32 0x206c30546019132 0x197a228c4510682)))) (q (q (q (w 0xa5415646438126 0x206e045814a8cbf 0xfba444c24105b5 0x94c48a48db8246) (w 0x245628c88409213 0x20941344923886e 0xb642ba8276904b 0x249622c853e8aeb)) (q (w 0xb6a493c38108ed 0x23fc16d49298546 0x1596211856491ff 0x2482495c91d0dad) (w 0x20ec29549218896 0xaac0728423100a 0x24be2118804925b 0x108c1e9493181b6))) (q (q (w 0x24d622b83ea9267 0xfc249bc45307d5 0x1741404939824a 0xe24279493b80b6) (w 0x136426d8848927b 0x24ec11581b8927f 0x48c1f8828104fe 0x20142f983e28373)) (q (w 0x21f22f9c3c30602 0x11e20dcc1b90246 0x224a402c453084e 0xbc0a249418102) (w 0x220c325402f8292 0x191a441c52b0c97 0x134424849438fd2 0x12b42518782928b))))))) (q (q (q (q (q (q (w 0x25260298496928f 0x1b722aec55d000d 0x5724a5c74f0226 0x17f42c283df02da) (w 0x17d42fb865b0c9a 0x5b6160880882bb 0x14e2167c2cf10c5 0xc4c19c45858cc6)) (q (w 0x17de22c83ee8beb 0x5b216bc81905ad 0x1742326c2a70846 0xb3c13f45d18ba6) (w 0x248444d83e09013 0x14aa40cc5190896 0xee419c48638a32 0x251617d89449137))) (q (q (w 0x1ef24a6c0e51265 0x112c300494f893e 0x174c2c446018cd2 0x174e28c85348b13) (w 0x22224a8c3131135 0x14644904953854e 0x145c43582d89243 0x1ac24abc2c112ab)) (q (w 0xa9c35a4959854e 0x2576157854292b7 0xbc41a088a70bad 0x12b425487888baf) (w 0x257e49986be914f 0x8b204ec0370139 0x12fc27a405580aa 0x13be25f84ee845b)))) (q (q (q (w 0x13c218fc2e9063d 0xba418e44f1897e 0xc6e174831a863b 0x203a17cc2e705f1) (w 0x6240db44f587ea 0x6ee0c481ba836f 0x133a279c4bf09e5 0x61c0cd44cf897a)) (q (w 0x203e0c488128337 0x131a409c4bf1279 0x6040d444c7896a 0x6a60c182608303) (w 0xc22130c2df05e1 0x12dc27042f185c2 0x120625c84808613 0x21fa0c8c17f0321))) (q (q (w 0x5d432144e18e0a 0x21fe08989068c87 0x24fa203c2e7080d 0x9bc0dc493d896e) (w 0x156e2ad80068373 0x1a2a9c553000d 0x166c0f340078ab2 0x166e2ce81e68ab3)) (q (w 0x6a20f3c5a103cd 0x16b40d4459d8b56 0x6a62d781a88b43 0xd022d5c5e10681) (w 0x179c1a045ad8bc6 0x17862f483408b5f 0xdfa1a0c5eb0681 0x1814202437f8bda))))) (q (q (q (q (w 0x101630384048bc7 0x12022f3c61f0901 0x187424045e98c46 0x120631084808bd7) (w 0xdfa28ac6410a29 0x196c2f1437f8cca 0x145632d85148bc7 0x15fa2b8c63d0ae1)) (q (w 0x194c2ac457f8c32 0x16ae32985aa8ab3 0x154a2c6c6550b19 0x19542cd45538caa) (w 0x16b632a85ac8b37 0x163a2f5c6550bd5 0x19142ed458f8c8a 0x17b6322862a8bb7))) (q (q (w 0x1a2f3c6450bcd 0x18e40f340078c72 0x16be31c85ae83cf 0x17622c1c60d0b05) (w 0x18342ee45d98c1a 0x17c630685f08bbb 0x17822adc60d0ab5 0x17142c945e18c1a)) (q (w 0x6a62e281a88b27 0x6a2e2c76f0035 0xb9c00d43498692 0x18163b6801a85cf) (w 0x6a16ec2dd0035 0xd1400d42e985d2 0xd361a6801a868b 0x6a303c70d0035)))) (q (q (q (w 0x1d6c00d460d8eae 0x18763bd801a8c33 0x6a30fc7730035 0x1cfc00d46218ebe) (w 0x18ae3b3801a8c47 0x6a31cc6950035 0x1c9c00d463d8ec6 0x6e33b801a8c83)) (q (w 0xd3a00cc019069d 0x3c1a746458dde 0x5600a834e801f 0x17121a7c6fd0c89) (w 0x1bec30245c58dfa 0xb7637682dc8c0b 0x12022f4c1850bd1 0x6142f54481830a))) (q (q (w 0x6160c285e68bd7 0x18322f3c6e30c0d 0x1bcc30c46078de2 0x1866382861c8c1b) (w 0x188230ec6ff0c3d 0x1ba4311461f8dea 0x188e37c862a8c43 0x18f2315c68b0c71)) (q (w 0x1b9c32046398dee 0x6e337801a8c7b 0x2532320c07912a1 0x17e607284230bf2) (w 0x63c12d82590b71 0x1dda2dcc26d04d2 0x1f1c00780150032 0xee417b833a8c8b)))))) (q (q (q (q (q (w 0x47c08d82e68ca7 0x196e2b085c88cab 0x394150842305b6 0x47c08d87768ccb) (w 0xae408982728cdf 0x19ac2e082728cef 0x25340ae85f28d2b 0xc041e180e50556)) (q (w 0xecc281415d8846 0x116c00a45f38992 0x21ac16a46e988aa 0xa8416086ef8a2e) (w 0x112422185e08de7 0xb0415c87528df7 0x1c3612b86768dfb 0x47c32a82e9066d))) (q (q (w 0xa9c35747278236 0xea423a473f8546 0xae43a0475788b6 0x2094401475b8da2) (w 0x145a3afc2b904ae 0xa9c3e9876390d6 0x47c08d863c8ecf 0x1dbe0d784928edb)) (q (w 0xf1444e477389c6 0x21cc13443c7878e 0x155a3bdc85b104e 0x3e42aa4557913e) (w 0x10c62188870904b 0x21ae1c883970681 0xb6a438c43308d5 0x97c13948738486)))) (q (q (q (w 0xf4244fc0f9113b 0x103c438493f881e 0x34c07b812c881f 0x2546289827290e3) (w 0x1b324b0c2c10dbd 0x3d43fd49638572 0x25961f583f1085a 0x9c24b3c0930179)) (q (w 0x68413a49698a1e 0x3c00a861892d7 0xe5c238496d8f96 0xb161628536872f) (w 0x25be03280fd0261 0x9ca412c1031049 0x201c3fd497181fe 0x186c30885c10ff7))) (q (q (w 0x25d620c847092e7 0x25de25a84bb0a51 0x14aa4bcc4bb0a4d 0x86c29a497b8a3a) (w 0xb7c1e8497d8432 0x86c29c497f85c6 0x25a44be49818432 0x17ba4b4c219042e)) (q (w 0xfaa2f7c3a10b56 0x85c13b4983861e 0x12d44bc49858432 0x261e0fb852c92f3) (w 0x4ca4bdc29b12f5 0x19424c4c06b01be 0x138c284498b8b02 0x12ec25b8532931b))))) (q (q (q (q (w 0xad42908536931f 0x264e18784909323 0xddc299499589c6 0xb5221dc43b08de) (w 0xec1734997856a 0xa6c15982d49333 0x261e0fc89869337 0x26624cec4e30931)) (q (w 0xaf416c4999830e 0x26862908534933f 0x1f6a4d1c01905d1 0x131a1a9c35306ae) (w 0xc224d2c5e10c66 0x138c24849a78c76 0x185630a81309353 0x265a4d5c4e30925))) (q (q (w 0x8ec2d149978536 0x6cc24949ad846a 0x3c00a861e8367 0x14da4d7c7a30032) (w 0xb2a4d8c5c7100e 0x49c1f842cb8b86 0x174416a45c38622 0x26d64d882d49367)) (q (w 0xb524dbc3c507a1 0xb624dcc57d0b96 0x15bc05145858b0a 0x15be2dd87fa8147) (w 0x25bc43889890aa9 0x25be271853e8ff7 0x24fa463c8c705a9 0x644b6493f878a)))) (q (q (q (w 0x20d4235496d8f96 0x26ee20c846a906b 0x268a4dec39908e1 0x18724d1c30b0622) (w 0x26fe3e18019002a 0x27062e385bb04e5 0xa9426288e905b5 0x270e18783ec91d3)) (q (w 0x6da2b7c2bb0add 0x271624b8491045e 0x271e19c80310661 0x20a6235882907a5) (w 0x49e188812707d9 0x207e235881f0a65 0x14ca4e4c38d08d9 0xb042c249cb8a32))) (q (q (w 0x8dc4cf49cd887e 0x273e30b846a933f 0x1d624e8c61708e1 0x176431949d392fe) (w 0x7fc01484c704c2 0x69413849d587a6 0x10f423749d7856e 0x276e260852c93b3)) (q (w 0x145a4eec45d07d5 0x278641389df8c92 0x3fc48349e392fe 0x2796419864e920f) (w 0x11f21ccc39908d9 0x145433349e78746 0xdb40b0809e93d3 0x2d405d82050066)))))))) (q (q (q (q (q (q (q (w 0x5861c3831e8067 0x142a102c0511291 0x20741f0436d8992 0xc04459481d88d6) (w 0x27964f2846e9293 0x3bc03dc07b0295 0x27b609183f093d7 0x1f624f7c4391039)) (q (w 0x128438b49f18226 0x143440e49f38e1e 0x175413049f59142 0x1fbc29649f78a9e) (w 0x27e6253871c8fdf 0x125a4fdc43908dd 0x22bc23549fd836a 0x27fe1678542915f))) (q (q (w 0x2072500c3b90a15 0x2076208842f0792 0x280e152898705b5 0x281628c88170a69) (w 0xf4a503c3b908f9 0xf8a201c4010806 0x250c28b4a09820e 0xb8c070886c9417)) (q (w 0x16ec3234a0d85be 0x9cc508c517141f 0x9a250ac2571427 0x146428a4a1784ae) (w 0x286e211888e9433 0x25fa50ec82707a1 0x19dc366497f8832 0x288606c812c943f)))) (q (q (q (w 0x1b32511c2b905b1 0xb8c17083e30226 0xb4c4688534944b 0x18fc2e486670cae) (w 0xb8c12b82a30a2a 0x195e15d851905ca 0x1de432387e91151 0x289e4f0897e91a3)) (q (w 0x11d2514c6470a2d 0x1d52515c3b907ea 0x11ea516c3bb094e 0xfdc1f74a2f877e) (w 0x9cc3ae80f51463 0x1a4c36682b90cee 0x19442e08759141a 0x1cf420482570a2e))) (q (q (w 0x202c3ae4a338eea 0x1c92405c2e107ee 0x2a40514a339466 0x4c40b982a50b36) (w 0x162416a899b130a 0x19442e885c10b02 0x1bac19f851712aa 0x3fc15c80050ed2)) (q (w 0x28e2508754800b 0x160a680050d99 0xae450a40a98d26 0x191c3f48a2482e7) (w 0x1d6219fc75d0a2e 0x1bae3b08589944e 0xf8a3b4c7751466 0xb8407a8a279416))))) (q (q (q (q (w 0xc342484a3385c6 0xf7a51bc4eb146b 0xa8c16a4a399416 0x28f632885169477) (w 0x10b422c87d70ef1 0x249e22b8926947f 0x3c04cc0990fe9 0x29063b582dd02aa)) (q (w 0x17dc1f580cb124e 0x28fc1f74a4388b2 0x25944938a410196 0x194432385c1100e) (w 0xfdc52187790a2e 0x1aca493c6cd0572 0x1b3449381770ece 0x5560bb81548ecf))) (q (q (w 0x21b2493c4a70ee1 0xb8c3b3886d819e 0x1d923b3c75905be 0xf8a4b2c7710936) (w 0x1c2a51fc2e305c2 0x95c50c4a41895a 0x1dc42a487250ef2 0x286617282e3094e)) (q (w 0x1bac3b38a250eb9 0x1d9e505873d0ed2 0x1da6273845b0a89 0x290e00c800f05b9) (w 0x287628b8a1d0c91 0x1d9c3ac840d13c5 0x278e07282688ecf 0x642522c08b028d)))) (q (q (q (w 0x1d9c0544a478b1e 0x170450f47678e7a 0x25c612b8970943f 0x29260c5823303ad) (w 0x270615189c105a9 0xb62525c2570572 0xf9c4014a4d8482 0x1b343ae82b90226)) (q (w 0x10b417182e108b2 0x14644f4891487cf 0xb8c21683e70ef2 0x14d24f4c25705ca) (w 0x1d9c3ba4a4f8576 0xfac02d83ee8ecf 0x294e204815694a3 0x126218bc31707d9))) (q (q (w 0x295629c849989a2 0x295e12b82bb04e5 0xb7c17180e107a9 0x296e2c4877494b3) (w 0x50a509c50f1425 0x297616f82e310da 0x1dd252fc31110b1 0x139c2a2433f867e)) (q (w 0xc4c0d8849694c3 0x299612b851494c7 0x1b32533c3f714a1 0x1d6432387e91016) (w 0x299c19f480b8a2e 0x2a63ba80a90812 0x1c9219fc88112e1 0x48418883ed13d2)))))) (q (q (q (q (q (w 0x21bc3ac488187f6 0x22043ae82df019e 0xb4a4b8c0050d26 0x216c2e382671492) (w 0x200c14385bd0b76 0x1c9415c82570546 0x52c0a180590d9a 0xfec440875d12e2)) (q (w 0x14349815500f2 0x1d8405480110eea 0x220639e876714b6 0x1d7428b8943147d) (w 0x1d624b8c0f50242 0x1dc5204a3f94ba 0x440aa8971147e 0x1d5440580050d26))) (q (q (w 0x2a400286931102 0x1d8439e87670eea 0xeb423b400594b6 0xeb417983328153) (w 0x1d64506872482ab 0x145c50f86508ecf 0x1d9c34983f70eba 0x21ba405c73d04ae)) (q (w 0x202c3924881819e 0x25c625687549017 0x210628c88171081 0x11fc21685490ef2) (w 0x193c28b4a1f88ee 0x13d441f8014947f 0x290600a8a42907f 0x2902521c76305b5)))) (q (q (q (w 0x48418b4a418ed6 0x194e0408652862f 0x4841888155107d 0x844267415580f2) (w 0x29261d6833a907f 0x1d6416f82e310d9 0x28644f4847890db 0x5dc50f83b90eaa)) (q (w 0xf5420680e50d66 0x1a4c324882713a6 0xb7c1718a0d0a2e 0x1cf440587590e4a) (w 0x91c4b182d293d3 0x115c52049638cea 0xf7c3ae8a1988a6 0x258c5168477085a))) (q (q (w 0xb4a4b1c2e305c2 0xf9c12387790576 0xd9404b84770cea 0x58c0b2829712c6) (w 0x103407286b302ee 0x209c3f489d307aa 0x192432386930ba2 0xb8c28b8a0d0ca2)) (q (w 0x1d64392800505be 0x1dc439e880b10da 0x1154205400593d2 0xd96040833282cb) (w 0x1dd21f3c2a5119d 0xa8c2964005800a 0x1cf615182668ceb 0x2f2405c4390d99))))) (q (q (q (q (w 0x14221dbc3b7012e 0x145c3ba486d874a 0xd2403c8336919f 0x274e0c5848292c7) (w 0x28ea4f4c2af05a9 0x1fc16e4a1f855e 0xc741f54a2d80ee 0x1dd400286ea94b7)) (q (w 0x290449c8962800b 0x143b586ed1346 0x22c09e81b892c7 0xcea09ec1231072) (w 0x209c309813d1392 0x1acc3ac841b07ae 0x1d8406680cf01da 0x10b42048a1905ba))) (q (q (w 0xb8c4b183ef0b86 0x4f6002812305be 0xcdc1d7830f12c9 0x4f609e87750676) (w 0x1c2c41c84a30ec9 0x1dd4091813d0116 0x28641f7413d800a 0x128c38541b9875a)) (q (w 0xcdc1878765050a 0x11a2204c0050102 0x1acc3ac841b122e 0x10240a380cf01de) (w 0xcec1c681b90ec2 0x48c16f813d0102 0xa0209ec0050eea 0x1c2c0dcc1af050a)))) (q (q (q (w 0x1425084ad0eca 0x143ba81230813 0x1209ec13d0eaa 0xee423b446984fe) (w 0x10b436684390ec2 0x1fa41e883df081a 0xb843248647104e 0x1dc428b82df05c6)) (q (w 0x12b43aa87590952 0x1dd4142870b027e 0x4fe09e875d000a 0x1d822e1c3b90675) (w 0x1acc48bc1771016 0x33c07280f50286 0x1fa41ea83e307be 0x145c3248647104e))) (q (q (w 0x1d6416f82e305c2 0x1d743928775027e 0x202c1ef413f827a 0xb8428b86470fd2) (w 0x1d62405c75d05c6 0x145c324882707aa 0xb8c5198147019e 0x4f43ae813f05be)) (q (w 0x174450f8468827b 0x145c392813f0ca2 0x1c2c0408970827f 0x13c08d8a2d05ba) (w 0x4f6002813d027e 0x65c09fc1af03b1 0x12b4250870b0eca 0x1e40a44469800a))))))) (q (q (q (q (q (q (w 0x4f609e877492c7 0x48c3ae82e3144d 0x1dd400280f505c2 0x25c62a4896e92cb) (w 0x1fa41ef842d124e 0xb8c17085170c8e 0xfec3aa83f70eba 0x1dd42c4813d0ec2)) (q (w 0x249e20487548b13 0x1dd44b2813d07f2 0x1d841fd89269393 0x1c944e4875d09f6) (w 0x259409e82e10eb2 0x1dd42c48779090a 0xfe4405876089f7 0x4f4250875507f6))) (q (q (w 0x4f63ba84fb0eca 0xee427dc08b0675 0xc401c81468b13 0x202e02989ec8073) (w 0xb8c170843907bd 0x249e493877492cb 0x51a4e4c3f91071 0xc3c195875d1102)) (q (w 0x1d6409e82df0652 0x10243ba48818eea 0x1acc0ad82d49433 0x1744413817707a2) (w 0x33c3288649028a 0x1d74157886f0a2e 0x6d416e893904fe 0x1d5444083fb092e)))) (q (q (q (w 0x1dd416f82e31432 0x1bb400286550eb2 0x56e3ba86eb027a 0xc417b84690ea9) (w 0x56e3ba813d02b6 0x504250832f0ea9 0xcbe3ba813d028a 0x1d72234c4a30ee9)) (q (w 0x51c36683f912ca 0x11a438589270116 0x48c1f1875c8dd7 0xf5406786eb01ea) (w 0x192432388270fd2 0xb7c17182e10a2e 0x1dd43b28759000a 0x22c0a446eb82b6))) (q (q (w 0x1924467488187f6 0xb8c06783d5104e 0x2802467c75905be 0x1dc4265824f0a92) (w 0x102424d88090eaa 0x1acc36686f30ef2 0x1c94467832f02ee 0x143b586ed0caa)) (q (w 0x11a43858775027a 0x1bac3b0815b0eca 0x4f417b80a2865f 0x28e0ad87650eea) (w 0xcba0adc23312a9 0x82c0cd40a38146 0x24e40da82dc8417 0x128c3b2830f092e))))) (q (q (q (q (w 0x1c2c256875505ee 0x140518775050a 0x544066432f827a 0x12442728a4102a3) (w 0xb7407681430656 0xbcc2548771036a 0xbdc32a84a30eca 0xa1438584ad0eaa)) (q (w 0x1bb400280a30eea 0xcac52e4409827a 0x128c3b28759092e 0x12b43aa82f70caa) (w 0x28c3ba82850e16 0x102409e86ed000a 0x1fa435983df122e 0x145c437864701ca))) (q (q (w 0xb8c170832f0eba 0x1dd4392875905be 0x138c4688516865f 0xca43b0875d0922) (w 0x1d9419783fb07f2 0x12a425187550ee2 0xa143ba870b095a 0xb8c170813d0146)) (q (w 0x1d9c34940a3800a 0x1ffc13a413d8146 0x3c00c860c865f 0x13ca204c797002a) (w 0xf0c51344698452 0xd7c20083408d67 0x106428c881e8dd7 0x35c073855c8ddb)))) (q (q (q (w 0x1d9e20c88ea8ebb 0x3c00a80190c55 0x129c3dd481f8d46 0x3c4df48cf8942) (w 0xaa429548d18f86 0x40450583e0922f 0xfdc1f649278786 0x25ac0c849658246)) (q (w 0x167c2ad858f022a 0x7f4296496b8b46 0x1fb442d82a904ce 0x7a40f782ac937f) (w 0x9d402583e29433 0x194432385c10fd2 0x60c39e4a1f822a 0x157c3ec417f82fe))) (q (q (w 0x60e40181130b7e 0x1f720bfc85b02fd 0xb0450583e1102e 0x26e4096473d8896) (w 0x26e615789548fbb 0x262e28b898b0265 0x4b4513c57f147d 0x1cf6080873c945b)) (q (w 0x141a519c42d07c1 0x20f41f04a3f8772 0x146421b8532907b 0x297626385289483) (w 0xc6a533c39d08e1 0x1b92534c4930712 0x29a4416417f82fe 0x21b6273886c8dcb)))))) (q (q (q (q (q (w 0x277a535c19303b9 0x21120bfc70102fe 0xfec40d470187f6 0x1b960d786e49037) (w 0x99a1cbc417072d 0x22c0a1484590a2 0x29be16082d494db 0xcda538c85f07a5)) (q (w 0x47441c4a7385f6 0x5ec1df847c94eb 0x28e051869294ef 0x612240c2e50901) (w 0xb942f4418585ca 0xb9617285ea8bd3 0x28a1b7c36f107d 0xfe453a45eb94b2))) (q (q (w 0x19061fd86408d27 0x28a3abc5490ead 0xfec329483f941a 0x1bae25a86ea8ca7) (w 0x17e20aac3f902a9 0x8fc47445f98556 0xd4e210835291d3 0x27da4f9c94713e5)) (q (w 0x152451749f782fe 0x28be42f826c941b 0xcbe2dd87e9065d 0x144c295883b1265) (w 0x41c097483b8a1e 0x11641fb8a7694b3 0x1dc0d681d894eb 0x48408e861894f3)))) (q (q (q (w 0x4400480f294f7 0x16b4305844e81e7 0xf8a53ec7790f92 0x97c13a4a7f8602) (w 0x23741e8425f821a 0x23763f688270842 0x5fc2a7857301d1 0x2a0608d863881d3)) (q (w 0x462441c8830a2d 0x4661398271008e 0x13e027805307d9 0x14d2541c30f126d) (w 0x177c1784a859426 0x110422388488bbf 0x9643f14a8782fe 0x2a2608081308fc7))) (q (q (w 0xd56237835508d5 0x16e249ec17f1279 0x5fc2a745b982fe 0x1e0bf80068a9f) (w 0xf1a2a9c17f0aa5 0x5fc2ae43c782fe 0x15560bf85548abb 0x168a2adc17f0ab5)) (q (w 0x5fc2d245a382fe 0x167e0bf859e8b4b 0x166a2acc17f0ab1 0x5fc0f3459b82fe) (w 0x21260bf884883cf 0x1fea4d6c17f1359 0x5fc41247fb82fe 0x1d760bf875c904b))))) (q (q (q (q (w 0x21220bfc17f12d5 0xa8c431496b871e 0x1dc0d681da9517 0x3b40778776951b) (w 0x156c2cb8180951f 0x2a4e2ad85a29523 0x2a562f7823d1091 0x19aa2b1c43f0ac5)) (q (w 0x158e16085631366 0x2a5e10682010a0d 0x1d603a854f0ad5 0x15ae0c8855b0b21) (w 0x6400780150c71 0x15741a04a998f5e 0x2a7609283ee9537 0x24b6496850f0ac9))) (q (q (w 0x83e108820f02d5 0x50a0d5c1890355 0x1092027c121009e 0x15aa108c5ab0c12) (w 0x10961338269004e 0xf7a0ccc1990905 0x45a2b5c44705fa 0xfe444241178aa6)) (q (w 0x3a606080e88c13 0x246a442c21b0611 0x1fb442d842301ca 0x2a7e16785469237) (w 0x2a6a4f1c2a113c5 0x41c1394aa185da 0x209c2da4aa384ae 0x16d632886490ace)))) (q (q (q (w 0x1242552c0530635 0xbc2553c49300ba 0xa022edc5e50bb6 0x31c0a54aa98246) (w 0x68c45640c78292 0x1fce28c87f29557 0x1252556c4c51091 0x15742ef4aaf85f6)) (q (w 0x9d42898a088bbf 0x191c2e087e91563 0x1d3408385170ca2 0x12440ce81af05f6) (w 0x12fc4c987a30926 0x2ad609181489567 0xba255bc4390db5 0x5d40a180ef01da))) (q (q (w 0x2aee25f876e9573 0x170408389511411 0x254632387e90ca2 0x24a255ec2b90db5) (w 0x145c32885d10466 0x12fc4924abf8e6a 0xa6414f85a4924b 0x2b0e07a82809583)) (q (w 0xce2375c75d0dd5 0xa944244ac5810e 0x2b161fc8ac4958f 0x2b2615780f50505) (w 0x167a565c5490a05 0x104c2934acd8b1e 0x4043ec4acf8a36 0x2b4e2d2863a95a3))))))))) (q (q (q (q (q (q (q (q (w 0x1f1a56ac2a31485 0x14642944abf957e 0x2b6608986da95af 0x109256dc23f1091) (w 0x2aac13482730182 0x22e41f381a704ae 0x159c2e085190546 0x1fcc33387ed0cd6)) (q (w 0x67445c47f38576 0x12fc55d84930e9a 0x29fe3f48a7e95bb 0xb6a56fc0e10ef5) (w 0x1ffc34a4835906a 0xc7234ac9150ffa 0x3e409647fd80ae 0x2b8612c826681f3))) (q (q (w 0x1b6a571c4a10f8d 0x145c32885c1120e 0x2aec249874d033a 0x1c6a483c7c7097e) (w 0x2b8c3dc8907095a 0x18ba483c6a30f8e 0x26b416d4ae38ab2 0x11c420c879695cb)) (q (w 0x1f1c28b864f1066 0x141c1c683b90f5e 0x1e1c55f84bd097e 0x145c55b89e495cf) (w 0x1f0a4f2c7a3071a 0x2682483c90715ce 0xeec23b49a1856a 0x11bc208886a95cf)))) (q (q (q (w 0x4142ae4ae988d6 0x12a438d40fb81f6 0x14a2575c9070f8e 0xc6a576c51d053a) (w 0x8fc1694aef80b6 0x3844294af1854a 0x105e20b847095e7 0x41c02280431561)) (q (w 0x6042cd85949563 0xafc15a85a295eb 0x1ee45598786856b 0x2bac351849b094e) (w 0x2372351c7c7120e 0xcac24149078786 0x2ace0ce82768657 0x28fe3e18a3f0f0d))) (q (q (w 0x12f425f84a9095a 0x2bae3d787c7157e 0x12fc24d84a1147d 0x1ebc3e38abf097a) (w 0x1ee45088adc947f 0x1f1c575871b147e 0x2b643594a118e6a 0x1c6c55d874d0f2e)) (q (w 0x124417d87c715d6 0x2b6625f8a3f0f72 0x15243c384a70f85 0x2b643d189251326) (w 0x28fc3dc8a110f96 0x1ebe3e384bf0f5e 0x19da1bbc3771091 0x1f2e21c81130ffe))))) (q (q (q (q (w 0x1b6a492c41d1379 0x6fc45649bd8f96 0x1c2bb41bf85a6 0xfe452240078232) (w 0x278c28988ba8233 0x22ee1fc8a6c8aef 0x1e1c283899313c9 0x128c25687c30f72)) (q (w 0x12f425f871b0952 0x1c6e3d787c7157e 0x2adc07681190f45 0x15dc23785c50d7a) (w 0x159c4138833032e 0x1944324864f03ba 0x1cd428b808b071a 0x12843e187870a0e))) (q (q (w 0x2aec54687b90936 0x2afc25e84bf050a 0x1c6c3d787c70d46 0x17044de87a28233) (w 0x145c32387e90ca2 0x1ebc3e381190e9a 0x15de0738554897b 0x1b6c423859f0212)) (q (w 0x62c4eb81f70532 0x75c3dc82d905aa 0x12cc25f808b1326 0x17443518abf0ed6) (w 0x67450a804704ae 0x1cd455e85c1115a 0x145c3288567097a 0x1f1c38d81190e9a)))) (q (q (q (w 0x128424987b88967 0x22b40ce84b30f0e 0x19442e08abd0e6a 0x12fc08c874d0a2e) (w 0x2adc1f041198f8e 0x3d428b86470fd2 0x1ebc3e383c30232 0x3d40b987c68967)) (q (w 0x1e8c091874d0db6 0x1cd408c86a30966 0x41409741198f2e 0xa4416944b380ca) (w 0x272a25ec5a10526 0xdee22383df06f6 0x19608280650261 0x12fe209851b1105))) (q (q (w 0x2972149c2930b41 0x14a22d0c62f0a3a 0xc944fb45c58a3a 0xc942eb46a3804a) (w 0xf8c0978379004a 0xf541ad87d90806 0x9da192c3c307a6 0x113c15d8a85091a)) (q (w 0xde42a985df0c16 0x123602281308807 0x2442292c52504d9 0x1b22305c4b50976) (w 0x40436446bd81c2 0x1c6e1dc83308db7 0x171239ac455103d 0xbf454d45c58536)))))) (q (q (q (q (q (w 0x12e431f474d85de 0xa7c136476b8976 0x14841624787831a 0x14861fd871a858b) (w 0x1c023cbc5e10901 0x104c2f2470182ee 0xa7457047a38842 0xacc15e859e8f5f)) (q (w 0xf541ad89f68f73 0xc0c3a647c387a6 0x4443ae474d85da 0xbb43a6834107c6) (w 0x281a3e3c0d70786 0xd410549bd87f6 0x131c0c286308417 0x17642c849e58c7e))) (q (q (w 0x281e22586c88bb3 0x7c2086c10d1139 0x46420341f18232 0xb3e08c82ce880f) (w 0x3a404c1191011 0x46400a400f8232 0x6608c8018802b 0x268a374c1190dd1)) (q (w 0x4644ff489d8232 0x55608c81549347 0x6aa4ffc119153d 0x97431f41198232) (w 0x1bfc4d586f88357 0x6aa508c1890e0a 0x3c31e41ab8a3a 0x28c08880e8947f)))) (q (q (q (w 0x3c00c862081d3 0x29762258688948b 0x3c00c80150c45 0x2a7e12b8a1e951b) (w 0x5451f4ab78eba 0x132c2414a3f8032 0x179a55ec1951577 0x1a4255fc00f0032)) (q (w 0x1a2256cc72301c2 0xf0c55b46bd8d7a 0x2b762878266956f 0xb4a536c3fb14d9) (w 0x2b86133842503ea 0x2bae14c829f0b45 0x226a57bcadd0a55 0xf8a44dc3fb0116))) (q (q (w 0xfec2c44af98606 0x2bee33b86e08b13 0x2bf635280e10e6d 0x234c34380e50d1d) (w 0x4ec53983e291a7 0x45457c413b81ea 0x1aae43286aa94e7 0x219639d825715f5)) (q (w 0x2bee04583fb028d 0x4b257fc1130d91 0x4045104b018202 0x2c0e2c581909443) (w 0x109257cc11115f1 0x20cc4dd4b0581ae 0x146c2f14b078c9e 0x2c2601587c28bc7))))) (q (q (q (q (w 0x19b2585c7a307a1 0xb6a336c17702f6 0x5455f4b0d83ea 0x291600a8a44957f) (w 0x2c3e15b823912a9 0x188a588c21d0301 0x16043f84b13905a 0x1fa44f847f18ca2)) (q (w 0x2a861778aa0962b 0x157258bc9210d8d 0x1b2258cc0d301be 0xad45024b1b8e7a) (w 0x14d444282d2856b 0x2c7e1d4847a963b 0x1e8a590c97d05a5 0xf4406b80e70aaa))) (q (q (w 0x5dc5364b2387aa 0x2c9e0fd8190964b 0x124a534ca69092d 0xdbc01e48139026) (w 0x1b7a594c483007b 0x112c36f4b2b8872 0x18063008920965b 0x1912597c4270c89)) (q (w 0x19121dac3ab076a 0x2cc622d84550852 0x209c2bf855f0649 0x177a599c5bd0b7e) (w 0xafc3eb4b358096 0x2ab62618aac966f 0x2ce621384290031 0x1b7a59dc2b90d91)))) (q (q (q (w 0x25bc3de4b3d8202 0x2cbe2148b2e967f 0x2d0626482f30905 0x2d0e22a845b0c89) (w 0xc6a590c2bf1641 0xbdc2414b4589d6 0xeb43224b47832e 0x1ffe3ff82689693)) (q (w 0x2d2e2e8856715c1 0x65c17b803d168d 0x2d36015877a807b 0x1f6413a83791669) (w 0xba259ac3c307c6 0x217c4f1493b9276 0x6ee11181ba90bf 0x2122111c38b0665))) (q (q (w 0x131a199c4210826 0x1d345914ae395c6 0x209c44c83df05fa 0x44433386690826) (w 0x2484225816d0216 0x21b418f416d9032 0x226652387b88e9b 0x157c3e38af91645)) (q (w 0x16fc2248443104e 0xae440181830b7a 0x1b7c15183c30ebe 0x157e42f894c8307) (w 0x1ee20c1c7750305 0x41c48545bd8aaa 0x1f1e15c87ea8b7f 0x1fae18383051535))))))) (q (q (q (q (q (q (w 0xf5224cc2fb0931 0x209c13587c30056 0x91c16c480390b6 0x242e566819090bf) (w 0x1fde0d383070fed 0x209c3bd8b0904d9 0x394361494d90b6 0x45608a87f6948f)) (q (w 0x1fde1c3838108f5 0x1dda54dc2df1541 0x16424b4aa180f2 0x2b36453870e80b3) (w 0x2c2635684a90d7d 0x2c8e37184a91421 0x219e378808b10cd 0x1a92276c4ed0925))) (q (q (w 0x1c1a5a7c68d0952 0x1eea5a8c7370952 0x6ca5a9c7170952 0x204c24b41b38452) (w 0x17ac12d87c28453 0x3c00a86068f87 0x250c3ec48138032 0x1f924a1c1070a2e)) (q (w 0x1cca470c8e1164e 0x23bc1364b2794ca 0x7c408c84ec96ab 0x13b60ca88788233) (w 0x102a43cc0811541 0x139451a440b82a6 0x23e633188f8946b 0x1b1a550c4a50f79)))) (q (q (q (w 0x156c5754b578872 0x20a61e1882896b3 0x2baa5adc25713c5 0x253c3e64aeb8472) (w 0x2d7e24f87cc96bb 0x23da5b0c18d04cd 0x23e446148f781de 0x1f325b1c2d311f3)) (q (w 0xfd45414b658956 0x2d9e22e83f29507 0x29d253cc28514f1 0xb8c1e34a758a92) (w 0xf1e16f89f685c7 0x177a08bc0a3022d 0xb8435145df85c2 0x3a608080e88d47))) (q (q (w 0x20ea01ec0830079 0xb7c2eb483b8846 0x176e17085da8baf 0x1faa4fbc4b51559) (w 0x3fc3e347eb85c2 0x4e609c813a8f8f 0x100a09dca251669 0x11435142e185c2)) (q (w 0x1a8e155891a8807 0x1b4216bc2af05ad 0xbe4241491b8f8e 0x2ab60388132944b) (w 0x20b443a838915dd 0xe8c0074aef8ede 0x23e416a4b35875a 0x4c402f833491f3))))) (q (q (q (q (w 0x2dae1e189ee96d3 0x1cea478c8f10d2d 0x39435d4a47948e 0x12c2ef4b6d8e62) (w 0x37c0838a0904ee 0x123a5b7c10d0786 0x45e08b8047060e 0x36e34f80db0d75)) (q (w 0x123e11f82390b49 0x1c7624d84a30e39 0x1efa5b8c4a90f61 0x2b325b9c7210946) (w 0x2b3645389f993f2 0x25524f8ca0b13e1 0x111c5b74a0b848e 0x17044a18107064a))) (q (q (w 0x192441386510b02 0xc9628b86470fd2 0x13b45b7c2851011 0xf7a276c2850eda) (w 0x26ac3824b758912 0xba424847058312 0x2de6167827c96ef 0x126c3984b7b835e)) (q (w 0xa642124b7d8e6e 0x19dc36b442583c2 0x3d452b4b7f84ae 0x2e0e24d86dc9703) (w 0x2e163c4849b0f05 0x1fe247cc96111f1 0x1b1a3fccb010202 0x2bac16c49618582)))) (q (q (q (w 0x79c1654aeb85aa 0xb2e56482d483cf 0x10125c3c2e91059 0xf2622083c90a3e) (w 0x20f2202c25904d1 0x1fa440383e50932 0x13445578950907b 0x41c4038a850a2e)) (q (w 0x2a1608385bb1566 0x16541e5876b0b35 0x7ec14781811522 0x285c10e80231562) (w 0x1fa4551827514b2 0x191c2e085810ace 0x95c42985170ca2 0x606083826f000a))) (q (q (w 0x7ee14f8b0d04d9 0x87612b86770d11 0x1b42147c2471485 0x1cf436543cb894e) (w 0x19c18187de8cef 0x12ae255878a8607 0xc0a548c7cd0e3e 0x2c6c39c4303820a)) (q (w 0x95c0c6817e9547 0x1e620bfc26f000a 0x21dc00c4aaf894e 0x2ac6094828290ef) (w 0x28c2a7857301d5 0x15ce25386be81d7 0x2ace142811b10e9 0x11da586c4a70f61)))))) (q (q (q (q (q (w 0x16944d34b1b8782 0x15ec42d8810934f 0x1fe606c8a210ff2 0x204609688ef142d) (w 0x1ffa1c3c3870635 0x15ec2bc885b0fd2 0x1fa43e547ff825a 0x1c43c547cb8b76)) (q (w 0x7a416848ef8d0a 0x285e5aa813285a3 0x288632885c116fd 0x1ffa408c1071021) (w 0x233c5c24b558202 0x28ce5198542919f 0x1a5616381130d29 0x1e325bfc2330175))) (q (q (w 0x1f2c3084b85895a 0x3ee03580fa9713 0x1f22035c06b1225 0x884184498f931e) (w 0x1242ed42218a66 0x2da2024c3df07c2 0x14e2184c2fb07ba 0x3442ae42c98592)) (q (w 0x17742cb43dd81ba 0x14ce253878c87c3 0x165e3a784a70e81 0x1a921e5c3cb0db9) (w 0xf922eec69f0936 0xcbe3f4832f0916 0xf9635d849b0d7d 0x1ad2299c5330f9d)))) (q (q (q (w 0x12843c645738ae6 0x12843944b698f7e 0x128434b4b8b8e62 0x21fc36b4b8d8d3e) (w 0x2b9e0bc8ae6971f 0x2a12212c2590849 0x288428b4a858576 0x30606080ea9443)) (q (w 0x1c225c4cb8913f5 0x1a525c8c7210576 0x12ac3e646958896 0x272609189c89727) (w 0x2e5622c83f507d5 0x14f61f9853d0929 0x24425cbc2a3118d 0x2e6e3248b998fda))) (q (q (w 0x1cca5cec4191105 0x2e643994b9f9222 0x12d43e285170c92 0x20ac32e4b998976) (w 0x20ae07a812e8cbb 0x2812272c4e50921 0x5c40964ba18582 0x2e5e1608b9682e3)) (q (w 0xf4a5d1c2c10a71 0x8b454b46038c06 0x8b60f48343075e 0x24425d2c43d08d9) (w 0x10540754ba78982 0x28c2aa85e50f46 0x1056091828281d7 0x1b4a5d4c35d098d))))) (q (q (q (q (w 0x1740db4bab8872 0xc725d6c4930922 0x129c3bf4baf94a2 0x96c4a64bb18f4a) (w 0x1f4c3a9494d8a26 0xc2c1f54bb38dc2 0x279a5dac45707ea 0x1c6a4f3c3f508ae)) (q (w 0x3c46882e7113a 0x23461fa80150032 0x124230ac0730c29 0x1512275c4eb062a) (w 0xe1e2a489a9070e 0x12664e5849907bd 0x8609880210259 0x2a1e152829b150d))) (q (q (w 0x280c5dbc97b0b3d 0x26a402e89aa9773 0x2d861548b6080bb 0xf4c020802505c5) (w 0x106096813307b2 0xb8e11b82390bdd 0x1fb4475897b158d 0x33609280cc9777)) (q (w 0x255428b8a0f1309 0x9740218a92941f 0x9cc13b80210262 0x170444f8581141e) (w 0x25a2021c5170ca2 0xbcc566425d902e 0x227e1518562902f 0x120a4b4c2a305a5)))) (q (q (q (w 0x9a40c5850f174e 0x2e1a549c2a304da 0x6bc0ec8a7900fe 0x21125c3cab3050a) (w 0x62424b48458546 0x28fa37ac6f5061e 0xd3a5d3c45f08ba 0xae43624bbd884e)) (q (w 0x2f0625386fe977f 0x10545dfcbbf0c41 0x4c0068017055e 0x10a45de44158312) (w 0x28143828bc0977b 0x10540c4849309a2 0x5c009800d0c0e 0x4c53444158df2))) (q (q (w 0x105637c84150312 0x1b3a108c35f0421 0xb043624a698582 0x8cc4b4863c9783) (w 0x2814591808b03ae 0x61c009800d002e 0x145c32885d10312 0x219c1428bbe9787)) (q (w 0x5c5e18bc11646 0x10541908013001a 0x62437c849309a2 0x8cc494863c882b) (w 0x194404581d70ba2 0x61c25185170dc6 0x3400b84150312 0x128430348678026)))))))) (q (q (q (q (q (q (q (w 0x4c006801710ce 0x1056381868b082a 0x2a2345c7d30d89 0x39c00340a98852) (w 0x1872003c25701ae 0x128424d86f11682 0x61c009800d002e 0x51445d82868d8b)) (q (w 0x1a2e345862090cf 0xc722bbc0d70aed 0x33c0a548bb8702 0x2c8e25387769253) (w 0x1f6e17684c30fb5 0x239a269c4d31399 0x145c32488270fda 0x2efe253860691cf))) (q (q (w 0x129c37c88310de1 0x343bb81890936 0x1a2a5e0c013002e 0x3400b80130546) (w 0x1a2c4f48ab08d17 0x145c32885d10546 0x62400687770c7a 0xf6c20a812b002e)) (q (w 0x1fdc18d41898026 0x6245e0861e8d17 0x6260098017001a 0x129c40983bb0661) (w 0x2ac6209852a8fef 0x2e54591cb230c0d 0x1dda5cac18905d2 0xfe45df4bc18a2e)))) (q (q (q (w 0x624174812307e2 0x2f0e472860c977f 0x174416a82a30c79 0x27025e2c5170ca2) (w 0x2f1432249c184ae 0x6241a2834d0692 0x2f1e15c86ce978b 0x1ddc5df8bc30c55)) (q (w 0xd141a48b951532 0x2e5631e8189069a 0x2f145ca8bc70c41 0x126c24b8622972b) (w 0x1b3a5dfc18905d2 0xb6411f804301fe 0xaec5e086510ba2 0x2e5430c82dd0c0a))) (q (q (w 0x126c5894bc18eee 0xba44aa82430bce 0x10843ed4bc38312 0x18645348bc28fb7) (w 0x2f043108777172a 0x207c1fc8b2294d3 0xd341a4834514d2 0x1fdc00d4b238312)) (q (w 0x15bc2e382d9048e 0xd2417482e7069a 0x2e5430c8189068a 0x118431086451646) (w 0xba41f880f50246 0xd14534881f172a 0x2c8c0c4834d0692 0x2c8c1f5401b885a))))) (q (q (q (q (w 0x6e00d818905d2 0xb0443d8b2307e1 0x1864534881f0036 0xd24174834d172a) (w 0x6e1ed8189068a 0x118606980df0ab5 0x125c248822f09e5 0x29a625487768fef)) (q (w 0x170413a81130d9d 0x188412b85170ca2 0x126c5df8b13033a 0x29a42f382e90eee) (w 0xd141a6801b135e 0x6e31e81890692 0x2942534c18b1089 0x4ac1454b1388a6))) (q (q (w 0x1ffc22487a29647 0x1ce415180e111aa 0xc843cd84b10bda 0x40424287750f8a) (w 0x3843cd44b1837a 0x75c11988ff172b 0x1b940d782a300a6 0x40409587390512)) (q (w 0x2c8c3d384b10f4e 0x46c08f861e8963 0x2d560708b549647 0x2236296888d10e5) (w 0x2bde42d87ed15ed 0x13925dfc41d08e1 0xe1405944e5862a 0xe3c42e4385817a)))) (q (q (q (w 0x1644e2485d886a 0x24d618a893480b3 0x290a5e0c45307dd 0x21120ffc1ff03f2) (w 0xadc5074bc384ae 0x11ac1ba83a0941f 0x9bc5d943a188e2 0x145c32885d1054e)) (q (w 0x2e165c287209767 0x197e0b1865f02d5 0x2f162b387ed1525 0x21bc328864905d6) (w 0x1f445e4c517178f 0x2f143244bcb81c2 0xc3c38d4bc58ca2 0x2f3612b88c28e37))) (q (q (w 0x15244c64bcf8576 0x2dae0808b6a931b 0x2f4620c835313a1 0xfc25e9c5170e71) (w 0xc2c0074bd5823a 0x1854237489d913a 0xd1c21480988c2b 0x2f5e07781428133)) (q (w 0x2f66090811d0c79 0x190a4b9c97308d9 0x88e04083a70446 0xe9e1d483b3147d) (w 0x20a23fbcbb50fed 0x25141ef48298832 0xebc1b649459396 0x2f6e22c8970976b)))))) (q (q (q (q (q (w 0x1cda513ca270261 0xfba5eec729094e 0x2ebc4ee4ba7974e 0x1b40338554975f) (w 0x2e2c1dc8b7c80cf 0x2f861fc88da97bf 0x2f8e4d4805d0635 0x2f961d18a83147d)) (q (w 0x13a038c071144d 0xe043f3404f81e6 0x24f428988dc8703 0x146415d8a4f04e6) (w 0x2e8e21f8ba297cf 0xf4c5f4c0290bad 0x103c3644beb87a2 0x2fbe44e83ec97db))) (q (q (w 0x13cc187822f092d 0x8cc482422f89de 0xbb617688fc89df 0x259a110c2210a6d) (w 0xc641f8407d80fa 0xf0c2178bea91fb 0x259e20c8b6a920b 0x21225b5c4ad0e71)) (q (w 0x115c51f4beb8866 0x7fc4244bf188a6 0xb6c15e8ac697e7 0x2762563c99b05b2) (w 0xaec5264bf5871e 0x2ec0ba809e97ef 0x3bc04c409f816e 0xbe2005c1770016)))) (q (q (q (w 0x183201bc03706d2 0x289a04cc11f0236 0x11641f540bb81ea 0x16c0798afa97f3) (w 0x374011885281e7 0x3f42de4bfb9226 0x3f42aa45bd81ee 0xacc2ac4bfd81ee)) (q (w 0xc4c4fe4bff857a 0x300e15386b69803 0x1872602c9210dad 0xc644fe401b8036) (w 0x27f60c486fe8c3b 0x12c635384b10dbd 0x20ee2b280e51075 0x1e3c39685650d71))) (q (q (w 0x1df42b286b4980f 0x1e941e1855e8acb 0x2a42604c7990d7e 0x65453c4a91959a) (w 0x27f45488a7996de 0x2b3600d805b0626 0x2a42605c20b06e1 0x1aba606c01b0626)) (q (w 0x303e395868f1262 0x303c2b284a71811 0x301c28b8649104e 0x1e64469895e8acb) (w 0x23c44a6872891a7 0x129c3aa877d12b6 0x145c324882711a6 0x80c0b485650a26))))) (q (q (q (q (w 0x6540eb84b10906 0xb3c1668157099a 0x303407882831276 0xc4c029805b159a) (w 0x6d401f89fd0632 0x2fca078c01b002a 0x104c2f141578146 0x6bc24c4169878a)) (q (w 0xf7c4e584890d3e 0x145c32387e9100e 0x1d8c16941b58786 0xf3413443c583f2) (w 0x19ac33385150ace 0x6142d2853704b2 0x281426c84df06fa 0x18bc31a86310b56))) (q (q (w 0xa8c28c83c5098e 0x108420986a1107e 0xf1432e8ad6878b 0x146444183c58546) (w 0x100444b43cd8546 0x14d410d84fd06fa 0x19442e882d30a6e 0xd7c4bb8647100e)) (q (w 0xa8c43185191222 0xcda10dc6490fda 0xcea258c2e905ce 0xd5c42443af875e) (w 0xb6c16a852d0432 0x2c4226fca0312f6 0x1bfa178c2f107c2 0x1b9a1f0c1890e0a)))) (q (q (q (w 0x19442e889e90546 0x128450844fd8a2e 0x5e450641898312 0x6260c486f08acb) (w 0x41c4a8848b04ed 0x25aa2f1c6510b82 0xd54235846f0822 0x9cc58882748c5f)) (q (w 0x221412e8ad28cbb 0xb4c0fc852884bb 0x1c745a94667854a 0x1bfe0918b228de3) (w 0x1c6a382c17511ed 0x195c3f9471b87ea 0x1c761d68be48caf 0xbc23b1c2ab1075))) (q (q (w 0x12dc4d3404b8096 0x1fce1a788d085e3 0xe1a41dc2fd10b9 0x794171438780ba) (w 0xb8e1fc886683cb 0x2ee20f2c1e51529 0x28c003485d92f2 0x137e4bc84de800f)) (q (w 0x2f405a8227014d 0x22c1fd833890cf 0x234e179833a91a3 0x1d22478c3b91319) (w 0x1aca47bc7410942 0x19442c0812f0806 0x192441383d306b6 0x4be43783c30a2e))))))) (q (q (q (q (q (q (w 0x1d2a1adcb830db1 0x100e25d84b9164e 0x1f640e183790095 0x15ec2fe8a591412) (w 0x602025c1070786 0x12c42d88470382 0x95c599827504e6 0x2f1a025c10701c2)) (q (w 0x2d440c0c51701c2 0x14b41ae83c68387 0xa9c071842307a2 0x2bdc26089d281c7) (w 0x1fb417583cf0cea 0x8240b543c78546 0x197a104c20b0cbe 0x197a105c36f041e))) (q (q (w 0x1c9c02c409d813a 0x16619683270286 0x1ba422a80190035 0x11fc23b854b146e) (w 0x120c40b82f700b2 0xf4420682090416 0x5dc5e480cf078e 0xfec5a885f91612)) (q (w 0xf0c37881c3169e 0x145c324882713fa 0xb44278854680b3 0x7a443b801b14c6) (w 0x11e404e854b007a 0x216420683a30776 0xbec21683d111a2 0x4e435987d905d6)))) (q (q (q (w 0x206c536828501ea 0x1fa432488270786 0x22c1fd85170c8e 0x2f245be403d80b2) (w 0x6c17583370626 0x33c07680ef10de 0x16404583fb007a 0xf942fc8b7c807b)) (q (w 0x4e204ec03d0786 0xf4440d8a6d05d6 0xf0c4978423019e 0x191c3f48649104e) (w 0xf435780590a2e 0x3d412b813a8273 0x39c40d8a6d10ae 0x1a8c5e480cf01ae))) (q (q (w 0x170432483210272 0x145c32387e90ca2 0x121401e8059037a 0x2bfc42a403d813a) (w 0xbec1f180f515f6 0x33c1e882eb066e 0xf0c351892f0846 0x191c3f48649104e)) (q (w 0x22c1fd81bd0a2e 0xa8c147409d80b2 0x5dc35f86af0cda 0xf8a01ec03d013a) (w 0x20b40d782fb0596 0x27410e8690813b 0xf0c5e480e10546 0x1fa432885c10ba2))))) (q (q (q (q (w 0x16401e85170c8e 0x2740c085dc813b 0x12342ef409d807a 0x1c8c3f880df01a6) (w 0x1f641bc86510b02 0x121428b86470fd2 0xc8435982fb105a 0x2745be809d00b2)) (q (w 0x1a3a02cc09d0db6 0xf602c809d007a 0x16628b8ab710dd 0x27605186910d1e) (w 0xf441ef84470f45 0x191c41384030fd2 0xbec17585170c92 0xf41e1889b0b12))) (q (q (w 0x146453286488273 0x4e4348868f0a2e 0x16b209dc0a30786 0x241c1ff81c3888e) (w 0x146440f81b50c92 0x20b4350830d0a2e 0xb942f6813b170e 0x13dc0de84af0c52)) (q (w 0xc8420a80a3090a 0x1cd20f4c03d1682 0x8263548971146e 0x1d4a107c45512e1) (w 0x64107873b00b2 0x2e1c258830d05d6 0x226c2c486530c82 0x7a410483fb0116)))) (q (q (q (w 0x6f4257862d1682 0x28c242803d09ee 0x1d4a02cc321082a 0x2acc09c873b1786) (w 0x192448381c28273 0x145c28c813b036a 0x7a605186a90d42 0xfec04586410961)) (q (w 0x18ac600813a8413 0x105401e82090d52 0x4ec22081b48413 0x82409c86a903d2) (w 0x7244d541398146 0x65c09c813b931a 0x17b41dc80590316 0x6f4257862905ca))) (q (q (w 0x1214190803d09ee 0x1f24025875280b3 0x70a09cc0050e76 0x250c32489070882) (w 0x1ccc39185170a32 0x7a60c081c3800a 0x12bc31481af0272 0x121419084f7037a)) (q (w 0xf41dc813b00b2 0x1e8c22384988413 0x191c2da87e9100e 0x384579874b0a2e) (w 0x70e1e180050386 0x201c141850f11bd 0x191c07a81051006 0x145c359883f0c92)))))) (q (q (q (q (q (w 0x1acc36d80e10786 0xbec17484d1017e 0x70c416876f1802 0x6f425785ed0c52) (w 0x70e242832109ee 0x70c10ecbcb0e75 0x62c0cb813b0412 0x16401e83b9030e)) (q (w 0x61e3b9821c8277 0x10b452288cd147d 0x28dc10782fb033a 0x4e44d489ab12e2) (w 0x1642428321030e 0x4e601e813b1682 0x12bc314805903d2 0xc8401e84f7037a))) (q (q (w 0x2b243594059890a 0xbec268813b940a 0x20b40d781878ede 0x4ea02cc13900b2) (w 0x124c268849705f6 0x13246058b408273 0xf4c4bc8be88277 0x26242eb41c387a2)) (q (w 0x2f24383868f0e66 0xfec0f4c6bd10de 0xf41dc832108ea 0x118c35581e88413) (w 0x3d44268a0483d3 0x176c0e386b3110a 0x40158025095e 0x16b42eb86270c6e)))) (q (q (q (w 0x192428c89070b56 0x628b86510b32 0x55a147c4b5173d 0x98c1e28ad7057e) (w 0x19243f680e104b2 0x22144d041578a2e 0x30c0ab859d097a 0x61431b886f0a2a)) (q (w 0x17942d685e10002 0xfec145828f0b5e 0x108c0f48477027a 0x111c22581c3081a) (w 0x201c4a2842d0882 0x160441387ed0fd2 0x192432389070ba2 0x67428b85190ca2))) (q (q (w 0xc841e1826f0272 0x121401e83b909ee 0x2a1404e400180b2 0x7a423b83fb15b2) (w 0x1241a0842d0896 0x121401e83b90642 0x1464483800500b2 0x420186510b02)) (q (w 0x103443786470fd2 0x209c1e884230826 0x2761e185170c92 0x71a09cc3c31289) (w 0x8540ce85a503ee 0x2b5c5d684930522 0xad209ec4c10a02 0x66c0f98a9709a2))))) (q (q (q (q (w 0x12bc28a813d0906 0x7401580250412 0x175c2068627030a 0x16ac1a085e50bc2) (w 0x10b4220844b0386 0xc8404e82eb0272 0x121401e83b909ee 0x1464483800500b2)) (q (w 0x209c32885990b02 0x432484030fda 0x191c3f4880706f6 0x21ba000c3c30a2e) (w 0xe00180c30bae 0xae14982911639 0x11da04ec98f0091 0x30e23183fb0d56))) (q (q (w 0x12fc56789d5136d 0x209c1e1833d0826 0x4e628b86490fda 0x5400782e91351) (w 0x28ba09ec96d0032 0x291c36183d30556 0x138c56541578e76 0x62c206842902ae)) (q (w 0xbcc2648b410276 0xee41e18a35027a 0x41f08059007a 0x13840a8861880b3) (w 0x2f2435480cf0ca6 0x1cec600826f1796 0x401e8059041e 0x5465e586a88277)))) (q (q (q (w 0x1cec09d85f90d85 0xf402c820f0786 0x2ecc361413b8002 0xf402c820f0ea6) (w 0x1b820abc0010276 0x145c2168647162a 0xee41fd817708ee 0x10a0e3c427007a)) (q (w 0x1f4c37e81e9854a 0x143c50f8b188413 0x108446e860f07a6 0x209c1048a7d089e) (w 0x194432483790ba2 0x118c28b89430d66 0x41c3e487790786 0xa2e35482098ea6))) (q (q (w 0x4ec3a98157038e 0x402c83ff041e 0x108c1e84001807a 0x16240e382eb0d86) (w 0x192441382090d52 0xf0c5b987530a2e 0x1aaa02cc3ff007a 0x209c0a183d10846)) (q (w 0x16c4378649019e 0xc7c17585170d2a 0xfec045889b0b12 0xf41e183db08c6) (w 0x201c1bd81c28277 0x241c41387ed0fd2 0x146421186490c8e 0x55e1e186870a2e)))))))))) (q (q (q (q (q (w 0x1a5436384a30db1 0x24f209dc34b0276 0x293c33384870356 0x17443f688070576) (w 0x19443248647120e 0x4ec34f85170a32 0x141ff80010786 0x108c21680c28277)) (q (w 0x70c30083df081a 0x201c44d837b05f6 0x1c2441387ed0fd2 0x128c3248647120e) (w 0x1a443a485170a32 0xee419083c30276 0x4ee1ff8001007a 0x1fa4365844b15a1))) (q (q (w 0x16409d85170c8e 0x12dc19241ab8002 0x201c15d8a4f0bc6 0x82628c81c78c8e) (w 0x16409d81ab0a2e 0x16600280010642 0x4ba09dc50f11b9 0xae412f82e101be)) (q (w 0x250c2f1848b060e 0x19442e081070d66 0x4be28b8647100e 0x1b643e982b903d1) (w 0xc84231812f0f6e 0x41c00283ff0002 0x6ae28b86510ba2 0x354071850f0229)))) (q (q (q (w 0x108c15389330a56 0x122c35940d58786 0x1aea071c11310fe 0x26f4340817712a6) (w 0x128c34f83fb14ee 0x18b455b8bc8822b 0xa4628b84af0e62 0x118c34486ab1379)) (q (w 0x35407184550a92 0x209c3f681150522 0x194432485d10b82 0x13dc19081ab0a2e) (w 0xf42a480050002 0x2c2a06ac05908aa 0x21c417580e38aaa 0x17c0348581066a))) (q (q (w 0x19cc28b8a270ca2 0x1ac421385650d96 0x141dc83c31262 0x1acc17d874b007a) (w 0xc1418389e108aa 0x43a480590d66 0x1922034c5bf01aa 0x10344ac81ab91d6)) (q (w 0x11d40bb82eb0a2e 0x1a441fd89bd0b12 0x1d24251870900d2 0x1642a4845501aa) (w 0x166000803d0772 0xb3c265815b1401 0x150c20a82af00d3 0xc7a06ac54908aa))))) (q (q (q (q (w 0x3ce142889b01e6 0xf6c07981570d51 0x3541ff834b0642 0x3ce01e800100b2) (w 0x1a2428b88151241 0xa460bb81578d52 0x6d63548a5d0369 0x6d414286551101)) (q (w 0x1054079829105ee 0x3ce01e805901aa 0x354079858902ad 0x2c5a079c03d00b2) (w 0x2dcc28b8647100e 0x16406a84a301e6 0x30a079c03d0002 0x10b4225840d0846))) (q (q (w 0x201c1bd809d0386 0x241c41387ed0fd2 0x145c28c86490c8e 0x354079869f0f7e) (w 0xf41dc83210786 0x35602c83ff0002 0x604001802b0351 0x17840c286370c7e)) (q (w 0xdec1a085e50b5a 0x241c2e887e9100e 0x146432886490c8e 0x1edc3b287bf0a2e) (w 0xf427b83210786 0x16413783ff0002 0x2a1c2d0400381aa 0x136c25b85ab127a)))) (q (q (w 0x145c32487ed056a 0x604364402b8bc2 0x55e06a844b01e7 0x55c0d4cb751395) (w 0x145c32387e9100e 0x352001c0030786 0x1a2001c003043a 0x11542a182af09fa)) (q (w 0xf402c80030a92 0x16608386b28007 0x16602c8bc30d1d 0x16456c8bc90e45) (w 0xbcc0e9833505f6 0x2ccb410316 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8523409182479010685013),(1,8302021231996731842645),(2,1491011),(3,51509329334359951176778211917119528966),(5,1013422626637553797),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,131951194325124),(16,153933305790469),(21,1416262035383626435155007083151378577478926380),(23,7969822190145161576581),(25,66800826099900788803485832),(27,13423386765),(28,7969880750134456926341),(30,8855450575805782614101),(32,6896712543703496560642099014475796),(33,299613528476531285344798318614),(36,56826647007791321735487001621160362056),(37,20106723624230904941800002450717319193),(39,67103352950413653007605895),(42,13825794191),(44,328066765798066762248429481387116466987093),(46,140203907670151),(50,1261055727171215367),(51,14647043593583743614985),(53,1261037035473543173),(56,544975688764145681),(58,178283314408939000453610389508),(61,65288783381669163501232261),(62,62870636635070971340005509),(76,824242854582845524),(78,520008286303998384834219109901556177797192),(79,4219246330294658315468693994274948),(81,548888),(84,68010268680581851062206621),(93,83021248274440),(96,25388475337674377253666820),(97,557140121178913987289684361244),(99,7969822190145161552008),(102,968374535534575763),(109,8486204919017993052181),(113,56494339966751504211291841659926528004),(116,26296055177628833498177540),(117,2150165698411241641351949769031684),(120,5172608729973542731650409788752004),(121,544983389372137497),(124,1261038133911388179),(125,123615875086324775648419849),(134,1396163717401862163),(138,53174312725011790215996689382080061464),(139,487302628405056773992755813489147730083844),(140,9408879911371919401122),(147,8191327264457543311495),(151,2454426606707485386178516195139609),(156,4464616519029595217992),(157,1878047779361234995),(158,72846304009441443744858238),(159,8523224525001905701000),(168,9371630605862884253749),(170,1013428127148482695),(173,11879260222),(174,31133049971391630768594973),(175,10478187516018175410188),(176,1035950524204638342),(178,1148541614803345562),(180,1878052727767605274),(182,21103644583930786094330681342072102943),(184,10330604557878645956628),(185,544965795038617622),(191,421967749017621098016838501415330152333316),(192,544983389372325913),(193,36271685690042403390939189),(194,26643054691),(195,4685729373893763443814788722516053),(196,109962102554745),(200,1315075283132653572),(204,129755526832261),(205,94569275629700),(212,115465033918157287351574610),(213,1697907642758365244),(217,127005875380399),(219,819750800968704134),(220,1040432130579177622),(221,1035927981732978822),(223,792375319181330021054232731685),(225,7708157476422963467607679169036360),(227,62642445469477767074528193005182443545),(242,18611342099260499994968271632409772081),(243,311992928758686608703401328670),(244,299613528476531288644071399446),(248,102266259734690),(253,1441321209106374676),(255,8121065517),(258,15503270023),(260,7646782893919874396074851283951641),(261,8855504629449289343124),(263,1148550411634614491),(264,2211045119104011747347490360803356),(269,13909417044809200681013),(270,1143983580423823385),(272,945896811412547764048678862926),(273,534852666298923245296348700805),(276,1144046262251012262),(278,76775681912113108325081253),(279,9372026984761090752713),(302,3456788389321487764654666310379947648509943852),(303,1396163716931960851),(304,1459208065542299652),(325,5152289167356935878990421128044629),(327,25502367851),(328,76775091305527981682384920),(354,1720444882952609823),(356,14093884489946221633567),(359,1148522920622260386),(363,187479550820400),(366,80273342496835),(369,64987179215147052760744084),(371,887298196832829572),(372,896305396087570564),(374,12544222866021097775177),(376,33854018585804027250196524),(380,112163609419908),(385,423386198627786759),(388,693309293558906790051440025625),(395,8191327264457945718919),(397,963883583378350214),(398,1035941177416278150),(399,1035945575865442438),(405,1062960026334036105),(407,15237474527328594223126),(409,262471398990104467996261335084),(415,2287666511357753417753),(416,15053020595190753755202),(418,923326993851793540),(420,932334193106534532),(422,986377388634980484),(423,119860593524899),(425,1711554781082427469),(426,193520556818509),(429,131956831363102),(434,65289669010057028514816133),(438,1153054009718317232),(443,2251609936497483573855380341899308),(445,14094852773211485651023),(447,124825649582289029129879566),(448,1148536666665394383),(450,7637744768020833730696),(451,631422266597866355915419615422),(459,1585329197751640141),(460,12986944728738600427537),(464,871611341558262914637089013776),(467,1085491219885858868),(471,8892303533760948240520),(474,1013429776952729720),(475,72845344589573134576918664),(483,1878047778488623125),(484,15495837029652341907482),(485,131954818097182),(486,376372159802144883775013036056),(494,15089733919008555704326),(496,15503483006),(498,1080990364876087324),(499,208915397484589),(513,229260389081170),(514,1387141674538803220),(515,77379554463061318557016224),(516,119860593524820),(517,999920078253678749),(519,1585320401255964703),(522,1335320),(523,1585320400853270605),(530,93089723346285693870686214),(536,1720444883154198590),(541,14094897809210108289103),(552,2555846082063747991168796903096350),(560,14942245541958624911366),(564,1144046262788145329),(576,27112816739),(583,1842034377115516977),(588,945889561694751010234621943890),(597,109959216767017),(600,65289410579971019784634500),(601,10330568516986596392967),(611,1639371844329504812),(615,131957301805228),(617,4685981958111477760031),(623,940931147317064457321787703356),(626,132506655056079),(629,140203236450511),(630,5172611191344703487932510428495924),(631,175933739753524),(633,1144046262788145326),(634,1013428127551529110),(637,7969930299079092674713),(638,12819128441),(650,1878068121400131634),(656,8892344063958369992857),(658,11363685292895314935828),(665,1144046260170244217),(670,77077544364577448055324822),(679,1751936540138848260),(680,1265559329550417942),(681,1769950938648330244),(682,1787965337157812228),(683,414377898989232148),(684,1751958533056086060),(685,1823994134176776196),(686,1842008532686258180),(687,382851051860410397),(688,1878051626175340564),(689,69825498415135),(690,77077913344508114605678737),(691,3547445),(692,3579082729298824781846),(693,12618144951404268740681),(695,1860056471401062422),(696,3481873),(697,1080973872201670684),(698,279253416688271382),(699,14647097636781151133702),(702,3449113),(703,3514649),(704,3547417),(705,3318043),(706,572017632124321840),(707,3514653),(708,8892344063958235553945),(710,3219749),(711,3252517),(713,3350821),(715,1080973873946501174),(717,1769972931565568044),(719,1783483730447679532),(721,1819512527466643500),(722,1842030525603495980),(725,14352044320389790793794),(729,34088551882790),(730,13909259409475521249300),(731,1927591222076416020),(732,51177427936563469212387987541813526534),(733,3383607),(734,262463237929012188375112933380),(736,3547447),(737,8892344072204908527752),(738,25502253115),(744,3547457),(745,210015244632126),(748,2662693),(750,1080990364607651864),(752,14942340130748496445506),(754,14610298737421724516418),(755,756685010740740136),(756,27381252195),(757,186922681524277),(758,3252585),(759,2271892346101135253292025345753104),(760,3318097),(761,1153054011731747021),(762,8523368653936024158343),(763,1148541614534877334),(765,30240126844959),(767,1143983580423577623),(768,572004986935361567),(769,102770058275970783923052564),(770,80273342496875),(771,900800198816596040),(772,64987179116064012466552977),(773,25502244917),(774,80273342496852),(778,29319919473868719998050326),(779,2891897),(780,1143994578694602878),(782,127008022913159),(783,963850593599782998),(784,819735405523927094),(785,1035908187637710950),(786,3383655),(789,684627416702812184),(791,7139670653093635932187386523795500),(796,1008886589873487968),(798,80273342496820),(800,8892371098750474723463),(801,7674552683927042113669),(802,119860593524856),(805,3121529),(806,572004987136368669),(809,1085491218744549509),(810,7268841412844082880644),(811,572019281995685941),(812,2213848007114865426452),(813,1445706061947772948),(814,767611684168060962188527058950),(815,8117342099539577962636),(817,3137857),(818,46732801343517),(819,1711543788449021997),(823,824242854582845560),(826,208914457788469),(827,6715186866509245235225),(837,633893310308999296356407574662),(841,1040449724912705683),(842,69824827285535),(857,544983389372465174),(862,83568588210197),(866,112710881583207),(871,80273342496798),(877,47832245674007),(882,8523359642337515217030),(884,1148541615004549255),(885,2211017883516157902312198535028742),(886,572017632325910613),(887,8120680508),(888,131956831748217),(889,572023676686557213),(890,127007083225174),(893,122407650373614628820762655),(894,139650191056927),(895,824242854582845526),(896,77380144799410671112659097),(898,8117414155484079988869),(902,1396163716932083743),(909,8892371098751414640836),(910,8523409190181498593332),(926,572023678968258585),(927,1278013),(934,5192928280801130270406843584348294),(939,9408924968811891458255),(941,109963377180735),(942,15089819494550180372486),(943,3210003715043230998548),(945,5704687645),(947,1878054376632254524),(948,9445881516150522241214),(949,227056332455986),(950,824242854582845492),(951,130857387352233),(955,80273342496888),(957,15384967400829514850324),(963,1387137825308483604),(971,32040297801484556246286402),(977,14610298739071461736514),(983,169328750534692),(988,1783483730783207455),(993,6896229739833882330754129684643844),(995,382836208453279769),(997,1860039978256883743),(1001,175925887426591),(1002,1080990366620917814),(1003,210015244501054),(1005,14021056782020677050441),(1006,279256163923705876),(1007,3468379737509561810952),(1008,12618009843414641926169),(1009,11363577188362718978073),(1010,11363577188362450542617),(1011,1148536666665377990),(1012,3383639),(1013,262474421489161483201370275844),(1014,3416445),(1015,486442092244631612),(1016,1697904891965677588),(1017,68010121102126211715899504),(1018,66498963579883003948712076),(1019,76775645023139556589379782),(1020,3468379728164115685401),(1021,119996218156275477900419097),(1022,1035941177416278159),(1023,28412966764657727445843988),(1024,1396149973036736534),(1026,77379554476576516559077533),(1027,3383679),(1028,9408668240540165488790),(1029,7969961814377993674887),(1030,572004987136565279),(1031,1035932930072174726),(1032,3210003715043230949396),(1033,981897982156275784),(1036,572004986935042070),(1038,53332421566486),(1039,981897982155882520),(1040,169882734526524),(1041,977365238222078024),(1042,14647012062339038109700),(1043,3416405),(1044,436900846740611092),(1045,1261090910469521416),(1046,127006882062505),(1047,1040449724912951465),(1048,127008023060646),(1049,3514721),(1050,436900847075950640),(1051,279256165802983460),(1052,1040450275608436886),(1053,436896997912944662),(1054,124830114018639879542071318),(1055,66526158282805),(1056,69827109306423),(1057,3514709),(1058,66524010659876),(1059,1387138925356941332),(1060,262470492037476332793191841836),(1061,7933005284632488460420),(1063,972895730502123655),(1064,2531449),(1065,544965795038658580),(1066,833250047327371304),(1068,972890232944377992),(1069,3416373),(1070,1783634381123584046),(1071,175929444253713),(1072,977365239832690760),(1073,208915732856892),(1074,1396255530918010935),(1075,62871743399174749788635270),(1076,3449209),(1077,123314603042287727034376258),(1078,9445881516149314232496),(1079,544983389372448788),(1080,1261054626988498963),(1081,175929444237353),(1082,1040432681274646678),(1083,8191345273908451582099),(1084,905307647540011128),(1085,689133764974657566),(1086,101166009729078),(1089,67078330220604),(1091,1396185707164614694),(1092,175925887311889),(1093,571990141716283430),(1094,508966137695273001),(1095,69825162870839),(1096,175929444237329),(1097,65288783381671362859958405),(1098,5637660727),(1099,2271904730338006202848682145497134),(1100,32038858707721336853356548),(1101,8892344063958369771673),(1102,8043748802220925706402),(1103,69825498357791),(1104,549492487162134588),(1105,549492487027818556),(1106,1387141674270367780),(1107,131954818097193),(1108,12618144956902162448454),(1109,175930383720496),(1110,1396149973036736550),(1111,4686022487209388245054),(1112,3394583760612538630164),(1113,3579091739247999860806),(1114,572010484829167686),(1115,208915732987996),(1116,1396185707164639270),(1117,1035942826683719814),(1118,436900847075967036),(1119,1387155418165714969),(1120,169328347856916),(1121,279256165802983444),(1122,1153054011731607725),(1123,67077457559612),(1124,67077457485872),(1125,69822679785510),(1127,131956832010361),(1129,972891882480279688),(1130,50583239565337),(1131,1261048030589820948),(1132,1585336894333091892),(1133,999917878961954969),(1136,762659318920820336917485920260),(1137,756655320637702169),(1138,53332018634777),(1139,544994934714441748),(1140,7584055341),(1141,1878051627853185084),(1142,140203706007647),(1143,900799098364567561),(1144,9408924972110761762992),(1145,11363577184513824161817),(1146,30240059629591),(1147,1035937877672796214),(1148,4686013478358584041492),(1149,2693494877130267500566),(1150,1040450275608019079),(1151,270242367599198228),(1152,117656267702335),(1153,8523341876),(1154,56494339996465994679649128708498358344),(1155,1878068120661958733),(1156,72845455238512379174199438),(1157,32038674249289998237212676),(1158,1396146124611698710),(1159,1878034033519509524),(1160,208915397443637),(1161,1261037034399662085),(1162,210015244501047),(1163,1711434934784532525),(1164,62870636653085369849487502),(1165,7379080475038257160217),(1166,1396146124611698719),(1167,34088417640484),(1168,210015244443679),(1169,1720444883154165815),(1170,193520556679185),(1171,4464535452037144633369),(1172,7969822190145161461781),(1173,11437990184796702548006),(1174,47834460495901),(1176,1531271707766267929),(1178,1040455223477985487),(1179,1013430327178879174),(1180,972895730301067411),(1182,314470321470415540720478142508),(1183,1531277205727518788),(1184,65289410679057909577621637),(1185,4464535452037144829977),(1187,126457259958313),(1188,31133418946815949248544841),(1189,1080963973643952151),(1191,126451891183657),(1194,8120680496),(1195,69827108929567),(1198,140754602934335),(1200,92367500075048),(1201,65289410679057909309161607),(1202,8302034750497363517593),(1203,436896998315253785),(1204,175926021627952),(1207,1153061708514517214),(1208,1148550411634614494),(1209,314466089898014505589604278294),(1210,193520556744784),(1211,25502244924),(1212,25502244956),(1213,25502122043),(1214,1720444884831576111),(1215,186923486978115),(1216,1720444882952527919),(1217,1040453574210543817),(1218,1396146124343336982),(1219,208913383694381),(1221,66522131365896),(1222,9408924972110761820336),(1224,210015244501051),(1225,130857387614409),(1226,1148550411634532553),(1227,21475876923),(1228,108312969494662),(1229,21475319839),(1230,1148550411634393254),(1231,175925014814737),(1233,9445881505702342918306),(1234,277331515939624790701357154348),(1236,140203907670214),(1237,140203907670182),(1238,1819512527466668073),(1239,981902380337037398),(1240,1445725307562344510),(1241,29058646076),(1242,572024229194088508),(1244,12818784304),(1245,193520556818517),(1246,77380144799411770624311449),(1247,1878051625705553965),(1248,34088551882774),(1249,8523395679932774949014),(1250,1040440377788924038),(1251,972891882211819653),(1252,1040449724912951449),(1254,572017632325533727),(1255,66526963810396),(1256,66526963794000),(1257,15839297573),(1259,1396172513025081391),(1260,1585320400517718047),(1261,208923114831932),(1262,1148538315999994054),(1263,3407993),(1265,1387155418031472669),(1266,8376937257531670316707222810673196),(1267,9445746393866841956512),(1269,65288783381671362860032133),(1270,972895730301067417),(1271,3579082729299630088214),(1272,4464535452037144829983),(1273,126457260343417),(1274,3579091739247999680534),(1275,34156176199688194714189870),(1276,1080973873006977064),(1277,1585320400987488287),(1278,1966243),(1279,9408911456361258516642),(1280,9445818463006959935664),(1281,208928684867629),(1282,69827109437502),(1283,69825364418612),(1284,12617964804669589348377),(1285,66528037290001),(1286,77077913344508114605703313),(1287,66524144853014),(1289,554009278781251606),(1290,544969643463712790),(1291,2213847999418284015624),(1292,1548463),(1293,572003885947215901),(1294,544986138151632964),(1296,8264686333359188009013),(1297,175925551824927),(1298,1062961675668586628),(1299,66522131382280),(1300,3375225),(1301,77380144799411771899830473),(1302,66522131382292),(1304,1013431976378704022),(1305,103372603458538898151063574),(1307,140203236384969),(1308,544987237797478470),(1309,21475344437),(1310,3539065),(1311,119860593524788),(1312,1720444884026662999),(1313,8120664112),(1314,981897982156128310),(1316,8302007723402242588808),(1317,30240126787606),(1318,175926021529617),(1320,122060287959175),(1321,122608030015634),(1322,115460939060763134205345854),(1323,1396185707164639254),(1325,69521425955105635424600198),(1327,7969961826475842797703),(1328,9445881516150320914622),(1329,127007083274375),(1331,1585320401322975249),(1332,90717829898290),(1333,6789194547778630516869),(1335,175930383761439),(1336,1391662868097286164),(1337,12617964804669790674951),(1338,9408924968811555397777),(1340,77075773269960995319758983),(1341,9371914347487110922366),(1343,15237474523479968129046),(1344,67706598095883976588689504),(1345,1040455223679312073),(1346,124830113842996195069714457),(1348,1261055726500126728),(1349,208915732856885),(1350,1035947774888738918),(1351,707149264137011320),(1352,16107765928),(1353,1711537196345237524),(1356,1008926177124515936),(1357,262470492295739760873408970758),(1358,999917878961954963),(1359,13909236889828251312135),(1360,126451890855977),(1361,69824827260953),(1362,963883583378350217),(1363,15973802119),(1364,968375087236694169),(1365,11437445230550093045801),(1366,1261048029516038161),(1367,131949516193865),(1368,1711434934717685820),(1370,65289927187904618030112904),(1372,4381493223491685054086858595696774),(1373,132504305901732),(1374,132504305901737),(1375,981897982156013608),(1376,1842030525804879918),(1377,101167352037399),(1378,7933036810931807658129),(1379,792313664997628419433094840351),(1383,208914457780309),(1386,8120606768),(1389,2292174755704676234238832587186222),(1390,1387176309222187044),(1391,15384967400829514850329),(1392,53175366976981385380365088319374245894),(1393,33853944816841031409844268),(1394,14906410421716219543593),(1395,68010268698602296885616785),(1396,123323420617485105863835714),(1397,14906410425567597281333),(1398,208914457518133),(1399,8523359642337582440617),(1400,175929444253741),(1402,262474118076930293647676858374),(1403,1878051626175340580),(1404,12617964804669790478343),(1406,1080947480969519125),(1408,1261055726500126740),(1409,1747420847360221188),(1410,51177002005961792527327099047978901510),(1411,207264452165717),(1414,1080987063992189001),(1415,66528037232687),(1417,1013430327178879111),(1420,15089819494548301324294),(1421,39881403965420174145668540129143423120),(1423,77380144799411771899764896),(1424,14094753694022032130095),(1426,68009493705635181274251412),(1428,8855319951077436096645),(1429,65977208004695),(1430,69827042205783),(1431,1013431426018943096),(1432,9408852910118408527992),(1434,1013429776953188485),(1435,210015244501039),(1436,1013431426018943123),(1437,4228309044),(1438,65976536342551),(1439,9445881516150320201830),(1440,132504910110884),(1441,1148541615004549240),(1442,77077839584549018143350918),(1443,129755862343813),(1444,8302016732800856170616),(1445,8782446785206923015799314571214854),(1446,126033652911562739270451205),(1448,131952670613556),(1450,28412966877251568299925529),(1451,756658070088245288),(1452,262463237855265752722788368388),(1453,1387155418165714973),(1454,131956831354921),(1455,131949449240617),(1456,1387137825644060713),(1457,38386863039906499495591956),(1458,131949448994857),(1459,1148538315932745878),(1460,1144040762612105337),(1461,4899373097),(1462,1035913683047981077),(1463,77075773283475643096572054),(1464,1080987063992188969),(1465,1144040760464621689),(1467,8781690599669909995652),(1468,9408668240540165521570),(1469,77077544224957611994587298),(1470,131956831363124),(1471,7674566190327676338225),(1472,1396198906136027189),(1474,1144024267790205049),(1475,8523220013705361375385),(1476,436896997979906079),(1477,126457259958324),(1478,1035937875659530264),(1479,11437990184798850048038),(1480,1144014372185038888),(1481,131954818089001),(1482,65974254641173),(1483,572024230133538847),(1484,107),(1485,207266130001973),(1486,549505681502937148),(1488,69827109437471),(1489,1720444884026662943),(1490,12986944727638283509791),(1491,9408812373322574774324),(1492,1639371844329447468),(1493,53332690002004),(1495,631418941461512557183219908808),(1496,1080981571735855190),(1498,1153054009516957872),(1499,14611532732516656332844),(1501,69288159443514898147924996251183497262),(1502,1013431426018992285),(1503,193520556703821),(1504,1013430327178879126),(1505,66524144902180),(1506,207271095607316),(1508,544983389372325908),(1510,279256165937225748),(1511,571990141716307988),(1512,14021056786419528933453),(1513,3080244),(1514,972895730300821651),(1515,65287897924442826694787205),(1516,968358042658701364),(1517,1148550411634614487),(1518,131954818097204),(1519,1035951623380082740),(1520,999917328266616985),(1521,9408924972110023606472),(1523,4650225376860451076710375193387131783809957910),(1525,17614238573113873849913672600012554271),(1526,1585320401255964724),(1527,549711271869839665271319838870),(1528,1013432526134935604),(1530,1585320400450560031),(1531,1441221703438245905),(1532,1148541614534877382),(1533,10330721647072387473413),(1534,14647012049144898576388),(1535,1751958533391613983),(1536,127007083389063),(1537,10469670973),(1538,1720498211481452631),(1539,117658213859378)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506950,get4 s2506950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc842a481390515 0x1efa034c03d09ee 0x42318753025e 0xc8401e84f70272) (w 0x2a340978a4481ab 0x423180d510da 0x13dc09c8bb50006 0x207a0abc321007a)) (q (w 0x2ed40ab86a910da 0x55e0348003007a 0x17b450787a310b9 0x4bc1bc87b7095e) (w 0xf0c08389431412 0x1fb432885d10272 0x145c32387e90c92 0x116c4dc8544825f))) (q (q (w 0x4bc52281b589ce 0xc000846301aa 0xc8401e84f7000a 0x1aa40da881e81ab) (w 0x55c119805901aa 0x1a4001803d0772 0x9d409d87ea80b3 0x122c2e080df01a6)) (q (w 0x1acc32886490fe2 0x41c1e185170272 0x1c2434687170e32 0xf427b832100b2) (w 0x71c33b40598002 0x145c28c8321000a 0xaec333802a81ab 0x1a44350869f122a)))) (q (q (q (w 0x1fa4403837b01aa 0x191c48385d10fda 0x146409c86510c92 0xc841e180590a2e) (w 0x14000803d09ee 0x145c190820880b3 0x149c0cf833281ab 0x284c3338277051a)) (q (w 0xabc11284c103e2 0x4be2a28503118a 0x4ee1dc82f30611 0x2a3443684e7025d) (w 0x3540348b730276 0x17442e085810fda 0x1944324842d06f2 0xee428b89430d66))) (q (q (w 0x1be40de8003007a 0x1d2408387b7000a 0x402c84a30d3e 0x1a7c0c0873080b3) (w 0x2afa06ac00100d3 0x139c12782011682 0xee426588c51402 0xd3c27e8a60825f)) (q (w 0x128c09789a30d8a 0x55e10e86a88277 0xcd413f81cf0505 0x3c0b082e70252) (w 0x116c374834f0032 0x7240e8827c8253 0xee40948b41176a 0x13f416741298276))))) (q (q (q (q (w 0x1a3449386c682c3 0x4ec21681610252 0xf41ed8157025e 0x128c02c80030002) (w 0x15240ab40d581aa 0x3ca06ac03d01aa 0x45a079c0d50e7a 0xc1c42286b30a22)) (q (w 0x1d7407380d703fa 0xf345e489110a62 0xd04079868f0056 0x9bc0d4844b0d9a) (w 0x1fa4403837b0c4a 0x13dc09c89070c8e 0x1641478321007a 0x19243f685190786))) (q (q (w 0x403480d50a2e 0x2afc20687568057 0x2dcc17582f307a2 0x6a417d889b0a42) (w 0x401e83c307be 0x128c01583fb0006 0x201c3f48649104e 0x1b0a02cc5170c8e)) (q (w 0x30c2a482910896 0x1034211847508ee 0xfec095803d0772 0x1b1a034c42d0056) (w 0xd7429682a701d2 0x1acc18f83730386 0x170c17d8079078e 0xbac01485890a42)))) (q (q (q (w 0x16403483d307a2 0x4e432488270fda 0xc841e183db0a2e 0xfec000803d09ee) (w 0x2db2014c4a30056 0x21bc07a80cf164a 0x162417d82eb0d66 0xac000803d1136)) (q (w 0x241c0e140598052 0x15245b9851906f6 0xf0c2168069022a 0x16438b802b0256) (w 0x13dc09c80010052 0x19442e88321007a 0x1fa432487ed104e 0x16628b8647100e))) (q (q (w 0x2a3421083730091 0x148417582f307a2 0x1fa402c83df05f6 0x4e43248647104e) (w 0x13dc19083c30a2e 0x1edc0158003007a 0x1502000c0010052 0x4f2001c2331372)) (q (w 0x83c46283a90766 0x7ac2a4852f09c6 0x77440785428053 0x3c018845503ae) (w 0xea41d982f90012 0x132c55e81950a16 0x152401489f3049e 0x290c1518b8a8053)))))) (q (q (q (q (q (w 0x2a341d9836d0466 0xf627183868057 0x8cc52182a30e51 0x128440983b306da) (w 0x116c22a803d0056 0x6241ed89a302c2 0x401485490a5e 0x44c1978a288057)) (q (w 0xf600084a10da2 0x23dc01e89f10db1 0x10b422d8be30002 0xf6015800107b6) (w 0x12601e85490a7d 0x204a02cca71108d 0x1aea034ca8d0942 0x24b4061c6b50942))) (q (q (w 0x3a6213840a81ab 0x3a406ac0d51715 0xf44b884e700d2 0xa402484e903e2) (w 0x126000852f0312 0x11d41fe817701a9 0x15241d983db08f6 0x401e89710092)) (q (w 0x2e2c072805880d3 0xd9c06184830316 0x1324034840d0852 0xf44b888f70092) (w 0xae00083c30056 0x3940c585b50a2d 0x10a41b585730906 0x3c201ecbdd081a)))) (q (q (q (w 0x20b437280110012 0x15ca004c3470686 0x29a424140118abe 0x2bf40bb820a8093) (w 0xf40248bc9019e 0x242cb82570022 0xac54888cf17ba 0x1661ed83c30002)) (q (w 0xf410580cf1791 0x14025869702ee 0x16425384850f0a 0x242cb82570022) (w 0xac54888cf17ba 0x1241ed83c30002 0x242cb8bdd04ae 0xac1ed8a91119e))) (q (q (w 0x5dc1fe40118002 0x282a01ec47b08ea 0x1260bc86790eb6 0x2f7412b8a9f1609) (w 0xa5c14a811903e6 0x15cc024816302d6 0x159c41383d10846 0x21bc3288649019e)) (q (w 0x6241e187890a2e 0x233c4538a910a5e 0x40158597000a 0x2f7412b8b048093) (w 0xa5c14a811903e6 0x14bc0c4816302d6 0x1446788a71522 0x1a92025c0cf0b2e))))) (q (q (q (q (w 0x5dc341894b00e2 0x1fa4539804b02f2 0x21bc32886470ace 0xac2cb83c30a2e) (w 0x12602484a70002 0x1242b984231439 0x44175803706ce 0x2a4446780090786)) (q (w 0x261ed80010056 0x28e2008c76317b9 0xf2a024c82d05f6 0x233c024859713e2) (w 0x401583c31522 0xf40bc83c08093 0x109c141853b08f2 0xe2453c801507fa))) (q (q (w 0x6bc3b786e500b6 0x44c1e5403d905a 0x165c17d86b30097 0x10b40088573007a) (w 0x2a4446780090092 0xac1ed852f0312 0x3c00d40598002 0x1c612b8bdc80d3)) (q (w 0x674038804b04e9 0xf42cb8059092e 0x4432885730b82 0x24024842d0a2e) (w 0x6240158a91119e 0x2600083db0a5e 0x17843d1814f0791 0xb0c24081850b06)))) (q (q (q (w 0x1c43b582710a2a 0x12141e1819d04be 0x21a432386490a32 0x1428b86510b82) (w 0xf6c3728597101a 0x1452015c8cf1522 0x1c401ec76b0f2e 0x165c01584990882)) (q (w 0x2a441ed86e5000a 0x241c00888cf090a 0x201c1bd85190c92 0xf0c28b86470fd2) (w 0x126422583ca8023 0x1fa440380110362 0x233c29985170c8e 0x20b2008c3c31522))) (q (q (w 0x1d74437402b830e 0x100c3a083411536 0x241c1bd84410056 0x96c28783c30932) (w 0x201c3f48649107e 0x6c401f85170c8e 0x2bbc14281508093 0x1782025c3db0ea6)) (q (w 0x15ac24c80598882 0x14543f488070902 0x145c3248647120e 0x143a0874b0a32) (w 0xf0c02580490056 0x162015c1b1090a 0x201c240849906f6 0x241c20185150fd2))))))) (q (q (q (q (q (q (w 0x146428b86490c8e 0x6c400284850786 0x24015826f04ae 0x17fc32e40498002) (w 0x39c06b85530b2a 0x145c32885c11792 0x9bc12b80050092 0x121400080090056)) (q (w 0x1262015c1bd007e 0x191c3f48807140e 0x6c4015873b0a2e 0x1c1a015c0090786) (w 0x2f24024c729095a 0x98c4bb83408097 0x17a411085150882 0x12c41f875d0c76))) (q (q (w 0x1fa4403837b0092 0x192432387ed120e 0x13dc1e185190a2e 0xfc24280090022) (w 0xac5c280010056 0x131a015c0090002 0x3ac31a88b7122e 0x146407380d70eba)) (q (w 0xf40628a9a8097 0xf4c19184130d66 0x241c41383c310de 0xd042208220807b) (w 0x1b9436540598c76 0x1b1c015800107b6 0xf0c5398af9095a 0x1c628b86470fd2)))) (q (q (q (w 0x274062c44b0da1 0x4e428c837b120e 0x201c038809d8f1a 0x145c32486470fd2) (w 0x2400884f70786 0x1ca2038c4850002 0x241c1a08b191792 0x1e3409c851906f6)) (q (w 0x13dc1e187850eaa 0x403880090022 0x192432388070fd2 0x1b943a540d58a2e) (w 0xb7c01e40e98e32 0xdec28c864910de 0x145c32388070fd2 0x2c6402c403d8786))) (q (q (w 0x38402486e5000a 0x12141ed80e9007a 0x201c3f4837b095a 0x146448383c30c8e) (w 0x13dc54285170c92 0x1c401580090022 0x35428b86470002 0x37c06980e280b3)) (q (w 0x28243f882fd0646 0x1de439086e50ea6 0x35425680590f92 0x192432388270fd2) (w 0x41e183db0a2e 0x166038802b0012 0x1c8437288650ea5 0x145c32885c10056))))) (q (q (q (q (w 0x12b41ed80010012 0xf402586c881a7 0x28c24284f70806 0x201c3f4837b0fda) (w 0x146448383c30c8e 0x203413785170c92 0x124372872281ab 0x354074803d0096)) (q (w 0x28c24284f707b6 0x1fa41bd84ad0fda 0x241c1e18647100e 0x34c28b86490a32) (w 0x4402c80710056 0x201c04e80010012 0x145c32486470fd2 0x2400884f70786))) (q (q (w 0x1b62008c4850002 0x145c32388071242 0x1284004800116d2 0x3140d4402b8022) (w 0x1fa4403802b0f06 0x445b485170c8e 0x61e180010012 0x139454182f30fe5)) (q (w 0x14aa008c4f70e36 0x29ba015c51b0802 0x105a01ec9210cc6 0x48431c404b872a) (w 0x11645284059823a 0xeac22b847680e3 0xb044d88a6e813b 0x34e15186ee818b)))) (q (q (q (w 0x11f206ac38108f9 0x2f5a071c47906c6 0x101c2e140e98102 0x3c6054889c81d7) (w 0x6fa079c3f91385 0x29aa08ac5c10ba2 0xfe44b141178106 0x4742fb41198242)) (q (w 0x2f44482412987ee 0x19244598827086a 0xf0c39987390a2e 0x4ca097c72d0e56) (w 0x2efa07dc12d01f6 0x10d4217834110d6 0x1f2c364413995d2 0x4f621b8b368277))) (q (q (w 0x1caa0a7cb8b0e71 0x55e39681518002 0x58e397873908b2 0x1cb41798bd9174d) (w 0xfec383800909f6 0x2f7c25186530e56 0x1ce44b887311716 0x2c4c18b8a3e8013)) (q (w 0x28fc18e89368303 0x61e34a86c8830b 0xcea0d4cb3b0e45 0x21220dac2f70106) (w 0x10fc45741bf887a 0x70e28c86c90582 0x71e18880871571 0x70e39584190385)))))) (q (q (q (q (q (w 0x61c39641cf8e5e 0xd042638ace830f 0x122437641d38c6a 0x1cea0f5c437116a) (w 0x20bc39642099546 0x1b245d08738843b 0x240c502422189a2 0x1ce439d876f09a2)) (q (w 0x97e5a88738844b 0x122110c2210e75 0x82439682211326 0x2592104c2250e72) (w 0x1f5a110c31508ae 0x122112c42d1206 0x1ce45a887390022 0x1ce2024c72f037a))) (q (q (w 0x1240a8c72d02a2 0x70c39d40498e5e 0x3b431e40498092 0x2e1c0cb876c8387) (w 0x1c1c37382090d1e 0x12438381b90092 0x2e1a024c2090d1e 0xc40cc41b9832a)) (q (w 0x934103832b011a 0x6540dc81d5027e 0x6bc416805b16f6 0xc6373804910ea) (w 0x17c046c19503ad 0x155209fc739144e 0xb6433887b900c2 0x8409f8233049a)))) (q (q (q (w 0x145c32885d10b02 0x1ccc07a86c9144e 0x215434781af0e4a 0x1ce401881bd04de) (w 0x23205fc0bf03e6 0x289c4aa805f0466 0xabc39c872d0db6 0x234187853c811b)) (q (w 0x6bc02480bf0506 0x9bc01888550d1e 0x81c5a34031837a 0x18f40c9808303ae) (w 0xc60d7803114c6 0x20b417d86b30e55 0x6bc14180f50e72 0x1243738031059e))) (q (q (w 0x26ac5ee4031843a 0x1240d780310e72 0x23620f84708063 0x1cac1e188ed07bd) (w 0xbec28b86470fd2 0x12412f84e31352 0x2fe39c872d0062 0x1ca45a889950091)) (q (w 0x4fe25680310e72 0xc43838739017e 0x4fe09f8706817f 0x266c5e881bf1375) (w 0xb6411a8193881e 0x174441387ed1066 0x1ccc32886490c9e 0x145c39c81f30e4a))))) (q (q (q (q (w 0x584364872b0e0e 0x12401880bf055e 0x4fc39640498e72 0x1cac024872f0002) (w 0x84a018c0310e72 0x2af40ca8a01006e 0x8d42cf40378996 0xa5c01b87070ff6)) (q (w 0x25744aa82d50466 0x19442e885811336 0x1c94399868f0a2e 0x15244d181f30e72) (w 0x28c201bc0090dce 0xfc0c240498246 0x11841dc83a908e6 0x2ea41ec85050a0e))) (q (q (w 0x18d445b83510982 0x16942d18333127a 0x25f426884d9088a 0x1464502899b0fae) (w 0x1fb44038a6f03ee 0x192432385d1104e 0x255c28b82330ca2 0x1cec16080490d1e)) (q (w 0x1cc43928733006e 0xde27b87390062 0x14e40fb851f1279 0x201c5378537058a) (w 0x145c32886470ba2 0xb0439c872512ae 0x11645f8873b06a2 0xc43988037085a)))) (q (q (q (w 0xfe30b89ba806f 0x25d421e899f0bdd 0x2f4420789bb0326 0x209c3f688331406) (w 0x1944324864f0ba2 0x1ccc19084190a2e 0x1cbc39c84f70e4a 0x1ce40188b8b006e)) (q (w 0x13b41278116806f 0x1cec42a808b16de 0x27bc0f5868f01ea 0x1cbc20c870712ce) (w 0x41e18b8b0946 0x9bc37380370e5a 0x2df439c80310e62 0x1ce2018c7390062))) (q (q (w 0xc4364403796fa 0x2fe17d85688063 0xa9c08bc4df08e1 0xc4395413f883e) (w 0x119c1ab85268063 0xbec0974185883a 0x248c398873b1352 0x1cb425184ad0832)) (q (w 0x201c32487ed0e56 0x1ce439185170c8e 0x1ca2097c0310e0e 0x128c2568731132a) (w 0x15620dcc7070e72 0x6e439d41bf856e 0x1cac20c88d9025e 0x1ce428b864f1066)))))))) (q (q (q (q (q (q (q (w 0x4be39c8b510e5e 0x1ce20dcc4371081 0x4ec39141eb9452 0x4ee0f5872f0062) (w 0x145c3958b070e5d 0x261456341eb8e72 0x2fb4228884901fe 0x2f44501897506ea)) (q (w 0x1c94399841912f6 0x1a3c0f5813b039e 0x209c32885c10ba2 0x193c41986490fda) (w 0x1cbc391872b0a2e 0x20c2104c0310e72 0x64c3644213833a 0x1c9439984191406))) (q (q (w 0x209c32885d10e56 0x193c41986490fda 0x1c8c39b8b0f0a2e 0x64e39c872f0062) (w 0x2eea10ec2b910bd 0xbac07a893f141e 0x1ccc1fc84fb07de 0x2f44216812f0e4a)) (q (w 0xe3432487ed104e 0x1cac20c847106ea 0x1c8c28b864f1066 0x4ec39682090062) (w 0x97e0f587390e5e 0x7ac216838b07e5 0x82409d872d17b2 0x15c10a80a684c7)))) (q (q (q (w 0x28fc1ff8b671092 0x2f45ec809704c6 0x5d4129890900fa 0x1ca41ce8671010a) (w 0x11c41c6837504be 0x10644bd8a0317a2 0x209c3f688330326 0x1944324864f0ba2)) (q (w 0x1c9439986af0a2e 0x73c39d812f0e5e 0x1cb4104872b03d6 0x4fa03ec7390276) (w 0x20cc015847106ea 0x193c15385d10fda 0x1c9428b86510c92 0x1f420d873903d6))) (q (q (w 0x2203ec72f0e56 0x2603e846302c6 0x1c8c395873f1435 0x1abc004873b0062) (w 0x4ee03e8177025f 0xfb427a83151715 0x109c51f8bf10e72 0x4fe097807d0852)) (q (w 0x111410f8be705e1 0x1704403856f04ee 0x1924323829b054a 0x145c50288830ca2) (w 0xdcc364813f01ea 0x10342148427147e 0xaec27b807d0e4a 0x146439c80310e46))))) (q (q (q (q (w 0x2439d872b025e 0x265c25082f0827f 0x19243f68667133e 0xdf432885d10a32) (w 0x145c32388070fae 0x19c436482bb140a 0x201c1128477077e 0x13dc03e85170c8e)) (q (w 0x1cec39c80310e46 0x3a40e141638012 0x11dc1f483110286 0x1ca41dc889b0116) (w 0x4bc03e813f02c6 0x1cec0188723030e 0x55a004c13b0012 0x4be03e873907ee))) (q (q (w 0x1ca425180110e61 0x1cac000872d16d6 0x24383873900fa 0xc40d44009825e) (w 0x1f4c07f81e88277 0x150c36482af01ff 0xc439187250e66 0x11642a480090d1e)) (q (w 0x19442e8873900fa 0x1f439c815717a6 0x22dc2e283328013 0x130433384db09b2) (w 0xee42838519140a 0x17443f684ef029e 0x1cac28b86510c92 0x1cc403e87250e66)))) (q (q (q (w 0x1cec01887230576 0x281209fc7390012 0x1cec15d813f09a2 0x1ce401887230012) (w 0xdf412e88aa8013 0x10842098896827f 0xdf409f81e312f6 0x1fb440386670fae)) (q (w 0x192432385d10b82 0x1cac28b8a050ca2 0x1c9439982bb0a32 0x1ce401884f70e46) (w 0x142209fc009090a 0x138c1d3813b02b6 0x4fc39d8549041e 0x2603e87390012))) (q (q (w 0x10a09dc15100f9 0x19442e882b915e2 0x2f72021c6c90a2e 0x2409d807d0e3a) (w 0x1ce40048b7d0e72 0x2d440da8bdc827f 0x2439c804f0c7a 0x1cec094812f08b2)) (q (w 0x1f9a027c13b00fa 0x28fc31e86430716 0x13c21484270302 0x4bc094817b08ee) (w 0x1cec09d807d08b2 0x13c021868e809f 0xc439187250e66 0x4fc39c80090e6e)))))) (q (q (q (q (q (w 0x2df410985748087 0x91c36482b917ba 0x1cdc09d80310e46 0x10c33887390012) (w 0x13e47a868e8087 0x1ce45ee830f16f9 0x13a097c13b0012 0x3d409783ed07ee)) (q (w 0x1cec09d84590086 0xc603e80310e46 0x1cac00087f70e59 0x2403e873917ba) (w 0xda018c0310a5e 0x55a018c0310012 0x1f439c8bdd061e 0x245be80310012))) (q (q (w 0xe2c3fe40098e72 0x1f6c250825c8063 0x265c4ab897d1092 0x199c41385c1140a) (w 0x1fb428c86510ba2 0x1f5c222844d0c92 0xb0428b8647100e 0x11bc0fb8376806f)) (q (w 0x260421882c506aa 0x201c4198a6f1746 0x1944323864f0ba2 0x2c7a021c2c112aa) (w 0x116c4d7404f88b6 0x10e430a407d88aa 0x4ee15c8bcc825f 0x229209fc8510fc9)))) (q (q (q (w 0x211a08ac567022a 0x11741f7414f8aee 0xaac211882082a3 0x2f4421e804082af) (w 0x160407084191376 0x19243f688270ca2 0x268a0adc64f1066 0xc3c4e3416388b2)) (q (w 0x61e07085b48303 0x64e3d480010f39 0x6a635c80010d6d 0x6d64d780010811) (w 0x49449c8bc11139 0x43c9412587ea 0x9b20e7c7a10387 0x107c35b41e383fa))) (q (q (w 0xa643f141e98832 0x1a94472879883d7 0x1724287890e8413 0x143c48842139192) (w 0x87e01e86d2842b 0x8964fe865504fd 0x301212ec519172d 0x854134425f900e)) (q (w 0x4be080812e842b 0x98e2148427001d 0x2302075c3b901d5 0x11c003427184ae) (w 0x295c45c826b000f 0x95c15d85c10ace 0x17040038a5684d7 0x232c2b188630cc2))))) (q (q (q (q (w 0xfca003c2a30576 0x6a13bca5701ea 0x77c26342838242 0xdf42f088970c66) (w 0x245429a840106be 0x19ac43189770a52 0x1428c81150cc2 0xfba0efc2a304de)) (q (w 0x4741f742838506 0xaec0ef42838506 0x81610285f483bf 0xba2145c39b1711) (w 0x271a131c2631672 0x8c405c428d966a 0x1a2118c46909e6 0x2ce42138069802a))) (q (q (w 0x64034428f8852 0xa4626a89f680d3 0x230a149c29915e9 0xeb403442958532) (w 0x4c406880668537 0xa9615d89c08263 0x1dec153c2eb1525 0x5dc21542b58fda)) (q (w 0xd2c1a1847508fa 0x6fe15881be857f 0x273a161c2070331 0x2a0c14642c58872) (w 0x2cc02988ba8597 0xc601880951232 0x137a021c43f0085 0x145c38f42cf8056)))) (q (q (q (w 0x19e033891285a3 0x2eba16cc2a30aad 0x228216fc34b08ba 0x2b72170c51b0822) (w 0x7fc16d891103ea 0x144c47941ff853e 0x8e012802307aa 0xb7a012cbc50a2d)) (q (w 0x44c52542df87ee 0x39c0c788528227 0x39c5a6826c85cb 0xbc632885670c92) (w 0x132428583610905 0xfd41878bf885f3 0xc1632d887285fb 0x224214dc3a30535))) (q (q (w 0x84e15182470426 0x11fa15ac85b0569 0xfd459788051692 0x235c3c5430993ce) (w 0x216c3f68214862b 0xc8e47c87d0862f 0xc963f984f700d1 0x352193c21b0a2d)) (q (w 0x6a436040d588b2 0x216c41386028657 0x6840878274865b 0x3bc07683448343) (w 0xcbe1af84c684eb 0xcce151852b1222 0x1b5219ec43b1091 0xd3e2d885bb123a))))))) (q (q (q (q (q (q (w 0x1e20c800705b1 0x22941abc1bf1605 0xd8607385671366 0xb6415183c70ecd) (w 0x10c28b43638832 0x7841978aec86cf 0x120a0f0c6490fda 0x1e9a197c7ed13b6)) (q (w 0x2cf43ff436b9656 0xdbe26986de86db 0x3ee07d806507b9 0xcf21bbc5490ed1) (w 0x107420881f9132e 0x218c4888b211486 0x19442e885190546 0x193c4198647100e))) (q (q (w 0x4345a541f98a2e 0xde614c8404867b 0x1f5c334886905a1 0xfc38842d192c2) (w 0x1c7a1bdc71f007f 0x28ac4f9437d8de2 0x121438f845906fa 0x1c7c2a486f086fb)) (q (w 0xb44390848506fa 0x2ab21bec37b0e2a 0xa9c56f438181c2 0xa9e3f682a301c2) (w 0x1c441c3c0010e3d 0xdf41c387128717 0xdf6388837b0e2a 0x1c7a09fc2a3027d)))) (q (q (q (w 0xa9c004438793f2 0x145c32886490ace 0x15242f98abe8737 0x1c4c27284e3041e) (w 0xe9e38f87110002 0x1c521d5c36313bd 0xb4439083a7007e 0x2a441be87170e3e)) (q (w 0xb461bd8714807f 0x1c4438f87130002 0x2714179812486f7 0xa3410283310bce) (w 0x2a0c1fa80110536 0xb44008c30f0dc6 0xdf438b803f06f6 0x1a344728008807f))) (q (q (w 0x10b438883eb07f2 0xfc0088715061e 0x1c845c88a048023 0xb461d58008824b) (w 0x61a1bdc7110e3e 0x19442b380e10a4a 0x19242b382a6830f 0x1a34153c5170ca2)) (q (w 0x1c5401f842d0092 0x1c44004871f06f6 0x170445c872086fb 0x145c11586510a8e) (w 0x241be8709036e 0x10b45538493033a 0x4920dbc71f007e 0x1c7c0db84d10a5e))))) (q (q (q (q (w 0x3840b886c6824b 0x160409280490d1a 0x10b428b8a050ca2 0x1c54388871f007e) (w 0x240db84d106f6 0x1c842718386824b 0x460db8011024a 0x1c7a01bc0370d8d)) (q (w 0x38400441258942 0x145c3288581025a 0xfbc07a87110d1a 0x220b8c03f085a) (w 0xae41f780f5142a 0xfc21688db0e12 0x5c638f81710d8e 0x25d20dbc43d0d8d))) (q (q (w 0x1c4428b864f1066 0x5c41fa87150e3e 0x18424d85ee8457 0x37c58c8bfd144e) (w 0x16041a085e50082 0x145c32488270ca2 0x10cc115846506a6 0xfc38587190d8e)) (q (w 0x1a341fa87150642 0x19243f6882707f2 0x5c438f87110a2e 0x1c52020c0110e2e) (w 0xfc0b883f5036e 0x49438740418082 0x4600887170082 0xfc0008b570e29)))) (q (q (q (w 0x1c7c38880110e26 0x1ab43b180088023 0xdc384403f8e22 0x1c44385871911b6) (w 0x1c3c38f83f708ae 0x442148427157e 0x15245484037807e 0x10a42138abf01aa)) (q (w 0x1c840bb83f70022 0xfc1c58713006e 0x1034471868c806f 0xdc020c0110e22) (w 0x22b40238800806f 0x19244df836080c3 0xb6428b82570ca2 0xeac38840d58546))) (q (q (w 0x2401b87150e3e 0x49619689de806f 0x5c61ba82a3059d 0x6de1bd838b0e29) (w 0x442148427157d 0xd92115c37b0e2a 0x13d408e85e705ee 0x109c115889d0746)) (q (w 0x1040aa803f0852 0x1c540db871307ea 0x1b8c008803706f6 0xde44e87e68023) (w 0x278a01fc0ab05b5 0xf5c289850d02ae 0x1912020c5b71086 0x12743de40ab88a6)))))) (q (q (q (q (q (w 0xd2c1a383c082af 0x3c607883ec836f 0x2ac2115c3f515cd 0x2fd45f542cf8a36) (w 0x129c34b432d8c5e 0xaec10d43478d4a 0x129c3be43538a2e 0x124c5a2849686c3)) (q (w 0xdee1b1879c86cb 0x1d1c3a180010e89 0xe1e15c880086fb 0x5b61e182a302d9) (w 0x145a1c5c0e10cb1 0x39402041ab8356 0x19442e881168083 0x193c41986490fda))) (q (q (w 0x7760ee8010822f 0x12c21d3c497128d 0x4843bb43c58dea 0x2a843c543c9823a) (w 0xf3e5d58790879b 0x421e8c4391291 0x764008407780ee 0xf6c34983c483b3)) (q (w 0x6745c743c587f2 0xf5642c8a9887a7 0x184060c0270181 0x129c3de43d9942a) (w 0x433d43e9893a 0x27621f5c67d0d0a 0xa7c560884910d6 0x1e5402186d287ff)))) (q (q (q (w 0x100e1b386d08803 0xe6c30644058f0a 0x101e25086228737 0xb9c20a839b0eed) (w 0xa6e1dc829a85cf 0x13a03ec45900f9 0x2ef4131404f8a92 0xe6e22f898284c7)) (q (w 0x2b8a0b1c54902c5 0x12d44d24409896a 0x71e1fc81c68817 0xc5a148c4d70521) (w 0x38445843178546 0x105e28c8b208823 0x5fa21dc3f50bed 0x37c011417f831e))) (q (q (w 0x10615580408047 0x37e137887d1011 0x42126c24d0021 0x94c008424f849e) (w 0x7260e4801084a7 0x42125c24b0021 0x21400841cd839a 0x2260448010810b)) (q (w 0x42045c08b0021 0xa14008407f80fe 0x6c60d88010850b 0x420d7c1af0021) (w 0x65c0084195832a 0x20e0418010832f 0x420e8c1d10021 0x6b400841cb8396))))) (q (q (q (q (w 0x7560ea8010835b 0x420edc1db0021 0x6f40cd401183ae 0x75e0de82548337) (w 0xa1a047c1bd011d 0xa6c19841bd837a 0xb1c502425587ea 0x18640d784d10c42)) (q (w 0x6c4d484970922 0x12b436782e9080e 0x145c0ad8008850f 0x181c12a860d1532) (w 0xb9c30286cf050e 0xd241a6834505d2 0x6bc24b415b8c56 0x26541b386188663))) (q (q (w 0x181c19286231532 0xb7430284ad0946 0xd241a683450036 0x1dda16ec6cf0eee) (w 0x22c19b4287850e 0xa1c303832587f2 0xb9c3bb815b05ba 0x2ec1f9415b85d2)) (q (w 0xba430383250c56 0x185c4dd842d05ce 0xe3419a805f0c1a 0xd3412a8a9913a2) (w 0xba430383450692 0x106430640bb85ce 0x181c12a8a990176 0xd341a282e905ce)))) (q (q (q (w 0x143c5cd40bb8692 0x183212ac8450a2e 0x10540ad428785a2 0xa1c31c80010c3e) (w 0x56e3bb860d0256 0x56c31580e11789 0x56e3bb851705ce 0x6c27183e116ed)) (q (w 0xa8c447401b8c32 0x145c32581f885bb 0x56e0ad860c83f3 0x15544d681e110b9) (w 0x18d42dc80d10ab6 0xa8c07d806500d6 0x19442b385810ba2 0x22032c6490fda))) (q (q (w 0xac08b40fb82b6 0x11c41ba86490fda 0x1f0a015c64f1066 0x22c0ed41178a26) (w 0xa1404581d883c3 0xba61428aa885cf 0xca61f9832907dd 0x7c6127824b03e1)) (q (w 0x1c0c3c5886117dd 0x92e1a5834307b6 0x27b219ac4190ce9 0x48c0a38a8f0622) (w 0xd16142808b07f2 0x9821a4c3911749 0x6bc0ed434b8986 0x65c17b8b28869b))))))))) (q (q (q (q (q (q (q (q (w 0xf86045833886eb 0x168a055c4570155 0x2e21f9c1e70df6 0x3ea026c0bd009a) (w 0x2e60638149023e 0x101e0d78ac31079 0x1ebc13480270321 0x166c14ec29d04b2)) (q (w 0x3b407d44158b1a 0x111e04281488883 0x5240a2880b0881 0x271c07d44418246) (w 0x264c1178383040a 0x46c07d4205861e 0xe6c4ee83d4845f 0x126c04587ab061e))) (q (q (w 0x22745ea43838952 0x1bdc02c80fb02a2 0xba60d782e880b3 0x227454c845f07d9) (w 0x2da1eac1510dee 0x76c19d805506d2 0x2de1d8834304a6 0xeba116c22d0335)) (q (w 0x1a4c102433b85e6 0xd0e0848b58840b 0x6ee0ee81bb03b1 0xa0212fc25f0c8d) (w 0x1dc03f80fb0236 0x1ecc12f851686d3 0xebe0d789aa84bf 0x454030810d15c1)))) (q (q (q (w 0x17042e882b704ae 0x2a04404410d8ace 0x76c0ca8197035a 0x8dc33f808503ba) (w 0x8de14286f70466 0xec616982bd0dad 0x19442e882a3046e 0x8d41d842378a2e)) (q (w 0x17440868747046e 0x2428b82a30ca2 0x97c3da87b30ec2 0x8de0d78492821b) (w 0x20221d8c1af0501 0x7740ca8197045e 0x1eac25087810116 0xa1437b81af035a))) (q (q (w 0x8bc1b481da845f 0x97c3da87b3050a 0x12844d587aa845f 0x62c008808b0f02) (w 0x1ed43d980091786 0xf4c117874704be 0x1d1c28b86510b82 0x22117c7b3045e)) (q (w 0x8cc3d9836995aa 0x9944f2422f845e 0x7cc4ff4265831a 0x2f0c3d787470812) (w 0x191c37b852304ca 0x99628b86510ace 0x7140bf83f305a5 0x99412a85c5031a))))) (q (q (q (q (w 0xbec21083df085a 0xf1c27189a911d6 0xf0c06b84a30f56 0x1eb43b082a30f22) (w 0x13dc086825f0f6a 0x1fb432885c10ba2 0x145c32387e90c92 0x5fe00487b3045e)) (q (w 0x15841bc835f0811 0x241518787062e 0x1944324856702fe 0x43427b822f0a2e) (w 0x1ecc5b8810d8f66 0x95427f8ad482ff 0x8be3d9810d0f62 0x8cc3a3828503b9))) (q (q (w 0x1ec4123867f010a 0x18419e4265821a 0x9c0c8858b037e 0x7d4132825704e2) (w 0x170415187ad0ec2 0x1ecc28b86510ace 0x6fe0bf822f0316 0x28ca132ca210f65)) (q (w 0xf9c404850d01ea 0x7444c42d383e6 0x47c08d86390dae 0xa14169827f0f5a) (w 0x25a415782650e8e 0x1fa40bf822f037e 0x192432385d10fda 0x1ed437b85170ca2)))) (q (q (q (w 0x4342a687b104be 0xa0200ec0090f66 0xaf456d410d835a 0x9643ee88ff0842) (w 0x38416c84490886 0xa8c0808b550716 0xc1c2a884b282ff 0xc745b34105820a)) (q (w 0x6b622e8be10246 0x6fe265824f0a15 0x296a117c3a9057d 0x3ea038c45900e2) (w 0x6ea12fc65302aa 0x10ac0d683ef026e 0x212c2e1899905ea 0x11641f0808b0622))) (q (q (w 0x5dc09483b907ea 0x5400780fa826f 0x4c0ad400f8032 0x243200ac017001a) (w 0x1fc0ad4019833a 0x8340ee407780ee 0x743cf41ad840e 0x81e24783408377)) (q (w 0x3fa06ac41901a9 0x3fe13780050572 0x163c31842658da2 0x12843bf427f8322) (w 0x300c015846a857f 0x193c419875903d2 0x1df425087928057 0x5a2168c2d103d3)))))) (q (q (q (q (q (w 0x12843c041698866 0xb4616887ab05a7 0x16f217ac2851569 0x3a036c23f00da) (w 0xb7c117817701c6 0x38e22c854907ee 0x73a11fc27f0665 0x8bc038427f857e)) (q (w 0x1164467854907ee 0x58c47b407185a2 0xb4429780290312 0x4c07d4029919e) (w 0x1b62006c017001a 0x992009c7b701fe 0x2e3400984a10f0a 0xa428b86510ba2))) (q (q (w 0xb44000827f00e2 0x132c512401383d2 0x31c08c8286802f 0x1d1a014c3f91282) (w 0x2f5414340718756 0xbcc17b8059113a 0x1661fc81950906 0x4344048151035a)) (q (w 0x5403882850246 0x3fe00983f90116 0x3b4077884b07e1 0x6261fc8015026a) (w 0xb8c36c80f502e5 0x5cc36e41e984de 0x7a4171849b01ea 0xa613780290312)))) (q (q (q (w 0x442cf818b029d 0x1840ce8109084a 0x247411e8233142a 0x1b743418a230572) (w 0x95c24d89d70f82 0x19442b385c10ba2 0x874340414f8a2e 0x5d40a787bb0db2)) (q (w 0x4ac051808b0052 0x159c5ad83e50ba2 0x1ec2014c5170ca2 0xa61fc80290706) (w 0x19243f6860b01a9 0x1b5a0a7c0ff0a2e 0xcec1ea80f5070e 0x19442e08029029e))) (q (q (w 0x22c1fc80ff0a2e 0xe444ec40298026 0xffc10382da81ff 0x178457582bd0566) (w 0x19442e8839701fe 0x103c32488270bd6 0x167a07fc64f1066 0x3f45fe8075133e)) (q (w 0x7ac2f5802310e2 0x160441380e103f6 0x28b432886490ba2 0x159c07085171316) (w 0x1a7436b85170ca2 0xc84011cb990756 0xdd2014c0290026 0x1d8c05d83e501de))))) (q (q (q (q (w 0x22c00a832102aa 0xc2c09b414f8252 0x28ac09bc47d07c2 0x540a783b90a92) (w 0x4c01483f508b2 0x9842ec8190829f 0x9b43bd842103fa 0xa8c46a831705e2)) (q (w 0x38432885670c92 0x28ec15c86bc82ab 0xbdc012417384e2 0xc840938a9d0176) (w 0x961fa8459002a 0x384012813f0fa9 0x58a012c0130bba 0x5446a8691037e))) (q (q (w 0x1524515840d0772 0x159c0b940bb88b2 0x2ec28b86510ba2 0x4c014814f004a) (w 0xfd41dc8136804b 0xa622c85491456 0x943c9849b0f31 0x43426580588177)) (q (w 0xa1409181511012 0x102418b405987f2 0x64412a413786f2 0x266c3dc84090b1e) (w 0x19243f6856703fe 0x4fe28b86510ba2 0x79c28e823f0f5d 0x249409b80dd027e)))) (q (q (q (w 0x86420a85a90492 0x193c4198a4305aa 0x19243f6856703fe 0xa8c28b86510ba2) (w 0x14bc3a180590d32 0x13dc3c88795002a 0xb540fa835680b3 0x99c13480271486)) (q (w 0x145c32885d10ace 0x16415182570f2a 0x16601280130176 0x1d0c36982af067d) (w 0xa8c0df81630a86 0xee42a480290d32 0x9402c84590176 0x1a72012c0150026))) (q (q (w 0x145c1d581bb02aa 0x9400980298642 0x2ee0bb81a880b3 0xa1405cc9410171) (w 0x3761fd81770116 0x11d4195840d0081 0x3ac175807d02ee 0x22c1f085c30676)) (q (w 0x42a483b907f6 0x1f60aa85168083 0x126c3d280410d36 0xc8402c81cf0002) (w 0x1b4a020c0250026 0x16632885c10e1a 0x8641c985a70491 0x266c16a81e517fe))))))) (q (q (q (q (q (q (w 0xd5417081ff15aa 0x1e5436983cf13f6 0x159c2e887910eb2 0x20cc32487ed0ca2) (w 0xc8415185170c9e 0x7245bc40eb8f1e 0x6d45da8b4103a2 0x5844d1837708aa)) (q (w 0x4fe1dc8549037e 0x1d0c02cc0590a2d 0x126c3cc80eb027e 0x9402087930f1e) (w 0x3a009c013002a 0x342148427006e 0x11642a48a2b07ea 0x4e0098008802b))) (q (q (w 0x6ac32482eb065d 0x2240ee40258a2e 0x129c3c280fe806f 0x7dc14940418a2e) (w 0x288c10b82d500c2 0x1f04044c91d0572 0x19442e085d10082 0x165c24283cb0a2e)) (q (w 0x2c343c040418026 0x1a72020c04101d7 0xba41a340ff8376 0x53e0208013027f) (w 0x53c075c8e501d5 0xa041428346829f 0x6bc24b836500b6 0x4c020814f01d6)))) (q (q (q (w 0x3d43ad88008083 0x208c32885c10bee 0x165c25385170d2e 0x3ae020800108c6) (w 0x3d440082b90db9 0xfdc32885f70b82 0x3ac3a786a50a2e 0x129c48d40eb8082)) (q (w 0x1f1c36e414f8b2e 0x2ec4075814f0e9e 0x4fa075c0410002 0x2ec40758013054e) (w 0xf12020c0410002 0xc3c045832505ee 0x8c075c8310362 0x216403440238642))) (q (q (w 0x22c1fc89dd0736 0x8c0204069861e 0xa402040238026 0x58413e40238046) (w 0xa1417381db0402 0x6d2014c1af0116 0x120c06582f302ca 0xdd410581430036)) (q (w 0x33c0c5828f02ee 0x278c13882670352 0xdf412b808b0a5e 0x28dc15184630052) (w 0x10401182fd07f6 0x4ec36a401b8026 0x118c014837d0002 0x32e00982fd0546))))) (q (q (q (q (w 0x33c07280bb0285 0x22c00982fd0196 0x4d40ec40bb87f6 0x21ec17b81971652) (w 0x2ec07a88010572 0xc4c00d85b10b76 0xdf40458001092e 0x8c17e84630052)) (q (w 0x6a05dc0410026 0x2ec0ce81b1069e 0x118c014837d0002 0x4c020802305fa) (w 0x1a6c190807c8037 0x4c02082fd0036 0x24aa00dc0230002 0x145c1d586510b82))) (q (q (w 0x26ac0d7819d00e2 0xd32011c0130036 0x46c166807703e2 0x6bc142828104fa) (w 0x94206868a8083 0x5dc2a4805d1352 0x2f0c45f818b0d36 0x194460385670546)) (q (w 0x95c5ed80010a2e 0x9400188f0804b 0xebc3a2854909c6 0x6c0118bdb0002) (w 0x1df2001c0090026 0x4c0d784a71062 0x2aba00dc0030f32 0xdc33d40238006)))) (q (q (q (w 0xa2452188910466 0x1744011877d00d2 0x145c5e186510316 0x4c151801b0e86) (w 0x169200dc0030f32 0x7fc11c8593053a 0x159c2e88a430272 0x20cc32487ed0ca2)) (q (w 0x1e3c15185170c9e 0x1e443ac87950036 0x4c1d780030f32 0x4ac44a83d88047) (w 0x159c1388bc30b82 0x145c328802b02b2 0xc3c880230e86 0x7544128018804b))) (q (q (w 0xadc15882330b3e 0xa2451d8a4303fe 0x62c01380250d32 0x1fb41518bc304e2) (w 0x19242e885c10ace 0x8c3a185170ca2 0x6600187590f2a 0x125c1b2805b0501)) (q (w 0xa41b04023835e 0x9600980030f32 0x2112014c2fd06c1 0x441f1818b0a26) (w 0x17c03a8233008a 0x2a2401080d105b6 0x1d640808b01094e 0x224432387e90b02)))))) (q (q (q (q (q (w 0x145c32885d10546 0x4c0d787990da6 0x9434c801b0f1e 0xa4009401b8006) (w 0x1e3a010c0190006 0x1d0c3cc802100b2 0x1d0a00dc0030036 0x138c2e0870d046e)) (q (w 0x6c3698bdb0f1e 0x28f400180130032 0x128c3dd40038012 0xa00cc0030952) (w 0x2724453401b8952 0x452010c0190006 0xae40cf88010686 0x95c2e081a1123a))) (q (q (w 0x145c17286510dba 0x1dc400180210e9e 0x1ec4104801b0f82 0xbf445340218036) (w 0x6600c80210006 0x1e9400083ab0f61 0x75a00cc0190036 0x544078401b844e)) (q (w 0x6c05a402188b2 0x6600c80088037 0x6400184a90f31 0x3a4600815a8033) (w 0x2fd42f0402587f6 0x1e02014c40f0096 0xd742044037932a 0x1d9c5d4852c808b)))) (q (q (q (w 0x112025c4190fda 0x106419a876712f6 0x74a022c2a30fda 0x2f4423883a1071e) (w 0x25ec2d185a50be2 0x1fb4413897f0832 0x8ec4ef80598c2e 0x1eac3db8241046a)) (q (w 0x6427b80030946 0x118407c405b86d2 0x17613780050ab6 0x261c120823500b1) (w 0x1fb44bc87ed0832 0x13dc20c85170c92 0x16600183690032 0x2428b818704a9))) (q (q (w 0x71402c803701fe 0x64001805b095a 0x132c500403786d2 0x103426088e680b3) (w 0x545158a0101b6 0x2f6c340878314ea 0x8cc22c84a3095a 0x90401b80190a92)) (q (w 0x73a02dc3690006 0xfac1df84a3131a 0x64001824100b6 0xde01b83690466) (w 0xcb202dc23500c9 0x2dfc56a40658566 0x26ac043817500aa 0xef401589a9061a))))) (q (q (q (q (w 0x174415188890cf6 0x1e4c00485170ca2 0x12b43be80190946 0x16a015c0370006) (w 0xac34c8a4303fe 0x17442b387ed0546 0x2428b86510c92 0x1e3c3ac879509ee)) (q (w 0x12b43be8019132a 0xdc00184a30f26 0x83c2f9800e8057 0x1e4202dc4e30a92) (w 0x26a4186805b0056 0x128c25687930efa 0xe01b80190006 0x20c00cc19703b9))) (q (q (w 0xde12680b28057 0x1aa2038c19503b9 0xc5b4875305d2 0x1b2c17486d880eb) (w 0xd9c03ec6d10942 0x1a2403a80a31732 0x1d40518b9906ce 0x1f2406a40b391ca)) (q (w 0xf6c00380b30006 0x164447040078166 0x4b45fd810300ba 0x159c2c0800701c2) (w 0x1e05985170ca2 0x100202ec1970905 0xc3ce85170eb2 0xb244244007800e)))) (q (q (q (w 0x2d8420440b3927a 0x32e14286a68177 0x1f72068c2590529 0x19c5fe40d58262) (w 0x2fd42f280d501ee 0x172c2e7857d1066 0x1b7a033c2a31476 0x10643cd40d5913e)) (q (w 0x185403585bc81b7 0x186c1c7843d0b02 0xacc15e80651092 0x5d4304406580ce) (w 0x46406380fa80cf 0x102a035c08b1282 0x172442d826d03fa 0xc8c12e8a6f089a))) (q (q (w 0x3843ba84f70dbe 0x104c151852f0d4e 0x174a074c79b0842 0x3442e38291100e) (w 0x1b7c160825d14de 0xa8c20980e90f9a 0x1a9c3cd80e10eea 0x62c1758aba81a3)) (q (w 0x58c1518a1715be 0xe042bd87c70ea2 0x15943c5868511de 0x116435380e1002a) (w 0x1bc41540e9801a 0xc5411586850876 0xa8c43985cb0afa 0x3c63e6845901c2)))))))) (q (q (q (q (q (q (w 0xb6c096806d0265 0x1b62e4857b05aa 0x153c5ff80fd0fb9 0xbbc12d81910b16) (w 0x2b7c134826d098a 0x1e2c036885b062e 0x1a9c07087750f8a 0xbdc02e406d8546)) (q (w 0x1a143bb82130982 0xfd41158127153a 0xa8c09d875100da 0x1b7c07487cd01e2) (w 0x38406887d108b2 0x1ecc20686a70f36 0x1464062405d81b6 0x1b7c21684590fa2))) (q (q (w 0x2aac0ef406d8546 0x1242e387510b76 0x1f4434282c1149a 0x11e423b8549077e) (w 0x5dc27b86df00da 0x113437540c587ee 0xa9446389b5008e 0x1d4412b8bcf1116)) (q (w 0x1f4428c82c10092 0xa8c03684790a92 0x5dc1fb87750f36 0x36c3d9805d0dbe) (w 0x19c2554047881a 0xb042168b63019e 0x2c1e487d10dbe 0x36c3d984590156)))) (q (q (q (w 0x11c3e6824300ba 0x7bc0eb804c80cf 0x3245298a8f03da 0x19c14b816702d6) (w 0x11c206805d02ee 0x2ac04b8453076a 0x1e2a033c0db0f66 0x2b1424a806d87d2)) (q (w 0x2d443381cd00ae 0x19c0428149017a 0xfdc1da80970462 0x1164229845702ee) (w 0x2c1e480470f9a 0x17406d87b30156 0x146427c88c880af 0x1f44160842d0b0a))) (q (q (w 0x36c3d986df08b2 0x1f3402b8685048e 0x32c2204057808e 0x27ac14140678256) (w 0x5dc1fb8049037a 0x88407983c08157 0x2e0401740b58246 0x2c05a81bd0ea2)) (q (w 0x16ec24f87bd0506 0x2ac3428a4d0b8e 0x11c3e686df0582 0xfdc0bb805708ee) (w 0x103406d87b300ba 0x2a3c0de807a8157 0xed458980490506 0x1ee1fb817708ee))))) (q (q (q (q (w 0x20401681b70fe9 0x9c4067814b0506 0x216c02481bd0ea2 0x1ec34288890b92) (w 0x2ac3e881290546 0x5dc02b8477008e 0x36c3d9805d07ee 0xbc033402d881a)) (q (w 0xbe09580cb0246 0x11e4023852f0a95 0xfdc0bb840d00ae 0x11e02e80db0f66) (w 0x286415680a7006d 0x54c14187050126 0x2741da81651626 0x1dc1fb817708ee))) (q (q (w 0x3d44e040378252 0x4ec06781430093 0x1f4409480770546 0xbc3a880470572) (w 0xfdc0bb86df005a 0xb606d87b300ba 0xb436084230f35 0x11e0bd8446805b)) (q (w 0x11c202bc5bd05a9 0x173c30d846b02e2 0x15ec2bf85810fda 0x3543e8405d8266) (w 0x1ee4cd8ae480cf 0xfd427a8bc1001d 0x120c16184ce8127 0x20c1ba402b8056)))) (q (q (q (w 0x27600689a28107 0x9d2055c00d038d 0x3442540b5801a 0x10600680408193) (w 0x1e6a006c00d0041 0x86353802d11aa 0x1f32065c30f0595 0x654241406d80da)) (q (w 0x117c12540d1835a 0x1d4401682dc81ab 0x3a614283b081b7 0x3c636087630f35) (w 0xcec5a080810459 0x514076807681e7 0x26fc02240f78292 0xb542d985c9034a))) (q (q (w 0x3e615182570572 0x137417f843d06fd 0xbb4022840b0142 0x1844286851b104e) (w 0x299c45187ef0c26 0x191207ec2a3073a 0x2541db8b67070a 0x1a1404281750062)) (q (w 0x37c0f9824f01fa 0x3e43a88123050a 0x3c43ba802d0dbe 0x19c27b878b0f7a) (w 0x12a018c0210f36 0x1ea025caf7031a 0xa8c319804b0b92 0x1ef425280308097)))))) (q (q (q (w 0xc63d9806d0f16 0x841a286570ea1 0x90c1b7407b81e2 0x1f343d987d100f6) (w 0xd0400f855c80f7 0x5bc21980b1015e 0xd2423681a70212 0x15c4419891d04e6)) (q (w 0x171c2e685cf0b76 0x95c123885f073e 0x2ac1f8401f8572 0xd4400f80858d0a) (w 0xb406a81510c8a 0xfe419087c50eea 0x8407883450ea2 0x1d4436f82b90092))) (w 0x1f3401080f1068a 0x1ef403d87b316be 0x1f8062 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123703179010133),(1,2089081),(2,1491011),(3,7933000738147544768552),(4,52),(5,1013422626637553797),(6,631417430082859087363698827414),(7,14631420108),(8,792724804889280552),(9,140203168571432),(10,9408924968811555791005),(11,8892249487814761414788),(12,828759097587310632),(13,4868293341434057538506059779473449),(14,123155570753623),(15,8855473106454611689525),(16,118207701516341),(17,77077544360074947469959208),(18,38386022418157477508578309642585784373),(20,1002837821204430749560088313887),(21,594272881490256802363770708008),(22,118205553811509),(23,534855083486317558314568712232),(24,8486511198433847476277),(25,66800826099900788803485832),(27,2843671721273939172612101356977867333854208040),(28,7969880750134456926341),(30,69824827326495),(31,1441196415006154761),(32,77077913371508267396014120),(33,113945944516667357480370207),(34,126034649202393499058946092),(35,68010047175509187746734120),(37,8194370810484188078972138225475615),(38,7674638256168252833927),(39,9408924968811891384480),(42,13825794191),(43,6490633536406352867387053267148804),(44,9445818456958035165357),(45,1148550411634614478),(46,29319845623831034186596360),(48,1396149973036736519),(50,144295842289531853893382925068397260824601),(51,139646030585909),(52,77077876478037715384999976),(53,534855084150508433008705609768),(54,131956832010360),(56,828759100070363176),(58,64987142069435879087472664),(59,689131016530862120),(62,64987142191033069026476062),(63,84121834528808),(65,1080974421420711976),(66,534855084150386831970005876752),(68,792375320804832650725022826527),(69,110511187370024),(70,193520556703773),(71,7379346223155702169641),(73,1013428127350202518),(76,824242854582845524),(78,1153061707239055532),(79,4219246330294658315468693994274948),(81,548888),(84,68010268680581851062206621),(89,4259615213976105121872004117032728697103548447),(90,923324245542609030),(91,596752388493882877387631296552),(92,534850852282945979700842012808),(93,6247259489439547166593098463952937),(95,7342241041083630084118),(96,25388807397082652425232390),(97,1035937875927965724),(98,4888617853996583879200554072055849),(99,7969822190145161552008),(100,968384434159108228),(101,8523409190731657060485),(102,968374535534575763),(104,882806693645320232),(105,8120680501),(106,77076954032713550567243848),(109,968373983966593077),(110,8301940157310250983464),(111,1148519072331563158),(113,631422266302691423639804551321),(116,1040432129505411112),(117,1040449724912705576),(120,10469965877),(121,628946386224080125195868905513),(123,534845713462651804549718122536),(125,9798992004),(130,31133049957863237821300743),(134,828762946817548328),(137,47832447229983),(139,841824919044295263234681782276),(146,4464526443736700723220),(151,29319661219451688064376857),(155,1032535084184530450935087202324),(158,1720444883154165807),(168,1148538315999994006),(171,126451891183689),(174,31133049971391630768594973),(175,10478187516018175410188),(180,15385021456671104557082),(182,314468809722822692427899772959),(191,279806488622832040881561002009),(192,8523368657784785150085),(193,36271685690042403390939189),(194,14021110830164813267021),(201,1144038014772559993),(203,11074052136),(204,129755526832261),(205,94569074032681),(214,1067454278367510568),(215,127005875298344),(217,127005875380399),(220,572023679639806007),(221,123159664861280),(222,12416630825),(223,1153054009718054952),(225,1035951617474347095),(229,91820295004200),(236,828753601908244520),(237,828759099600601128),(238,828759099466383400),(239,4685977453959276044329),(240,7416419876730840490024),(241,11363685274753373151252),(252,4686017988557764313141),(258,76775645023134608787054745),(261,8855504629449289343124),(264,2211045119104011747347490360803356),(266,14020912664082144206868),(269,13909417044809200681013),(271,69824827523132),(273,534852666298923245296348700805),(274,72542818049827888598032516),(276,1144046262251012262),(283,130857387352104),(295,132503030833192),(297,132503030603816),(302,69826236555295),(303,8892344071655152361618),(305,8302030241950000717958),(309,8782597821146193096093161044033560),(315,93699942342885268139728949),(321,8855437073259546484868),(322,101717107744808),(325,4169401057655868809247),(326,8302016736648811298949),(327,1080987620459790493),(333,123709689569481),(339,66526158168089),(346,1878047777884643348),(351,963880279541080150),(354,544988887400505375),(359,208913316880444),(361,1008916275814785120),(363,187479550820400),(364,50583239565332),(368,53332622925884),(372,1040449723704746024),(376,1697903792789823493),(378,65289927183388373549121576),(380,1153054009516753060),(385,423386198627786759),(386,4169378524812982689812),(388,77379554458553868021375096),(397,963883583378350214),(399,1035945575865442438),(403,4686017986356660650037),(404,999917328266731670),(408,127006882062376),(410,1711427238538944565),(413,1085486271211053192),(416,15053020595190753755202),(418,64987179219649003120427048),(421,11953999126449898430468),(425,4686017986356660592693),(426,193520556818509),(429,131956831363102),(433,229254684647477),(435,4686017988557764313119),(437,117655798030431),(438,36271242968170889123930132),(443,1148550411231813822),(445,1878140691046735925),(446,963870383936372790),(460,12986944728738600427537),(461,9408879927867479810249),(467,900828788266311721),(469,66526963736629),(475,72845344589573134576918664),(482,69823399088004176815374468),(484,968358042658701432),(486,126457259950121),(488,31133418937806000879116319),(494,15089733919008555704326),(496,7969930299079226761256),(500,15435964489),(513,60450976998720016499671106),(514,7379269653163460329538),(515,1022608294705032899583736995880),(517,33853944744784538091667500),(520,3394583760614417702934),(523,1720550988039290927),(536,1720444883154198590),(564,1144046262788145329),(597,109959216767017),(626,132506655056079),(629,140203236450511),(634,1013428127551529110),(679,1751936540138848260),(682,1787965337157812228),(688,1878051626175340564),(689,69825498415135),(691,3547445),(696,3481873),(707,3514653),(725,14352044320389790793794),(729,34088551882790),(731,1927591222076416020),(733,3383607),(736,3547447),(737,8892344072204908527752),(744,3547457),(754,14610298737421724516418),(759,2271892346101135253292025345753104),(765,30240126844959),(768,572004986935361567),(773,25502244917),(782,127008022913159),(800,8892371098750474723463),(802,119860593524856),(806,572004987136368669),(809,1085491218744549509),(812,2213848007114865426452),(815,8117342099539577962636),(818,46732801343517),(823,824242854582845560),(826,208914457788469),(841,1040449724912705683),(889,572023676686557213),(894,139650191056927),(895,824242854582845526),(896,77380144799410671112659097),(934,5192928280801130270406843584348294),(943,3210003715043230998548),(945,5704687645),(955,80273342496888),(1002,1080990366620917814),(1007,3468379737509561810952),(1008,12618009843414641926169),(1009,11363577188362718978073),(1012,3383639),(1013,262474421489161483201370275844),(1014,3416445),(1020,3468379728164115685401),(1023,28412966764657727445843988),(1027,3383679),(1032,3210003715043230949396),(1036,572004986935042070),(1038,53332421566486),(1041,977365238222078024),(1043,3416405),(1044,436900846740611092),(1049,3514721),(1050,436900847075950640),(1051,279256165802983460),(1052,1040450275608436886),(1053,436896997912944662),(1055,66526158282805),(1060,262470492037476332793191841836),(1063,972895730502123655),(1069,3416373),(1073,208915732856892),(1081,175929444237353),(1083,8191345273908451582099),(1084,905307647540011128),(1091,1396185707164614694),(1092,175925887311889),(1094,508966137695273001),(1097,65288783381671362859958405),(1103,69825498357791),(1107,131954818097193),(1108,12618144956902162448454),(1113,3579091739247999860806),(1116,1396185707164639270),(1118,436900847075967036),(1121,279256165802983444),(1122,1153054011731607725),(1127,131956832010361),(1129,972891882480279688),(1138,53332018634777),(1140,7584055341),(1141,1878051627853185084),(1143,900799098364567561),(1147,1035937877672796214),(1149,2693494877130267500566),(1150,1040450275608019079),(1152,117656267702335),(1157,32038674249289998237212676),(1160,208915397443637),(1164,62870636653085369849487502),(1167,34088417640484),(1172,7969822190145161461781),(1176,1531271707766267929),(1178,1040455223477985487),(1180,972895730301067411),(1184,65289410679057909577621637),(1187,126457259958313),(1191,126451891183657),(1207,1153061708514517214),(1209,314466089898014505589604278294),(1213,25502122043),(1224,210015244501051),(1226,1148550411634532553),(1230,1148550411634393254),(1236,140203907670214),(1242,572024229194088508),(1245,193520556818517),(1246,77380144799411770624311449),(1247,1878051625705553965),(1248,34088551882774),(1252,1040449724912951449),(1254,572017632325533727),(1257,15839297573),(1262,1148538315999994054),(1270,972895730301067417),(1271,3579082729299630088214),(1274,3579091739247999680534),(1280,9445818463006959935664),(1286,77077913344508114605703313),(1291,2213847999418284015624),(1292,1548463),(1302,66522131382292),(1309,21475344437),(1312,1720444884026662999),(1314,981897982156128310),(1316,8302007723402242588808),(1318,175926021529617),(1322,115460939060763134205345854),(1327,7969961826475842797703),(1335,175930383761439),(1341,9371914347487110922366),(1343,15237474523479968129046),(1345,1040455223679312073),(1349,208915732856885),(1351,707149264137011320),(1358,999917878961954963),(1360,126451890855977),(1362,963883583378350217),(1395,68010268698602296885616785),(1403,1878051626175340580),(1408,1261055726500126740),(1421,39881403965420174145668540129143423120),(1428,8855319951077436096645),(1429,65977208004695),(1430,69827042205783),(1431,1013431426018943096),(1432,9408852910118408527992),(1439,9445881516150320201830),(1441,1148541615004549240),(1445,8782446785206923015799314571214854),(1454,131956831354921),(1458,131949448994857),(1460,1144040762612105337),(1481,131954818089001),(1482,65974254641173),(1484,107),(1486,549505681502937148),(1499,14611532732516656332844),(1504,1013430327178879126),(1517,1148550411634614487),(1521,9408924972110023606472),(1531,1441221703438245905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xfe41d2830b07c1 0x43c08485548093 0x1fb44df8bb680f7 0x9c0d285c900f6) (w 0x16cc4e08a3b1186 0x1b7c15c82a3123e 0xb41a2875104ae 0x3c401087c50eea)) (q (w 0xce44a080c8804f 0x21c1de8175018e 0x16ec2e38bf70d0a 0x95c0d181bd110e) (w 0x841fc80f104de 0x10c41cc80b280f7 0x173c26c88071066 0x90452689cd0b8e))) (q (q (w 0xa6404282c1087e 0x48c36f8563053e 0xb43e8807b0ea2 0x1ecc07887c50eea) (w 0x7c013802107f2 0x17ea03dc7bd0062 0xe4c20540858346 0x11b40b48675031a)) (q (w 0x5343f68af71066 0x3342e485cf085a 0x1ddc5478889153a 0x21c04080790d0a) (w 0x1dd401683510676 0x13dc01083f901e2 0x54432240ab8546 0x1d44055812301aa)))) (q (q (q (w 0x1ec3cd86df010a 0xc841fc801f004e 0x1ef401087b30062 0x5dc01780da803f) (w 0x9e078802107ee 0x1b401380e30fa1 0xf3401080f1003e 0x5dc2a583088063)) (q (w 0x84078801f0062 0xf2409a808280db 0x5dc035806d001a 0x3c400f803107ee) (w 0x9c3e8400d8042 0xc40068015004f 0x2d74006c0f1003e 0xf240de8940802b))) (q (q (w 0x31459784f50246 0x5dc018800d002a 0x3c4010801f07ee 0x5621f8972801b) (w 0x270408783630181 0x230c16a88370b92 0x4ac36f82a30572 0x1ecc12b80f102b2)) (q (w 0x3401082e90ea2 0xa2018cb93003f 0x1dd402583630c26 0x1e6c27b878b0f8a) (w 0xc400f87b3005a 0x43c139401f8dbe 0x218c33085c11696 0xa615182b904ae))))) (q (q (q (q (w 0x2cbc00580371635 0x1f4422c84eb0506 0x1d443ba802d0052 0x341fb802f0dbe) (w 0x7c01080f102ee 0x1e6c01682d901ae 0x9a014c7cd0956 0x7c014800d17b6)) (q (w 0x31449a8b2e804f 0x7c1fb8029004e 0x7e00680f10042 0x227c3d98a830535) (w 0x1a419c87d10dbe 0xc3c01083f90116 0x812013c00d003e 0x3400f802107f2))) (q (q (w 0xbcc4e98af68053 0x21cc44685c90982 0xe6c4ee86450546 0x841fc802d0052) (w 0x1f34006801f061e 0xe340c04027804e 0xfc407a83c9002a 0x1f444e48751058e)) (q (w 0x1b7c18783f9005a 0x1ecc010801f001a 0x19041468776802b 0x9c4ca80151506) (w 0x7c1fc8693061e 0x1d22006c021001a 0xd432f401583be 0x8601e86de803f)))) (q (q (q (w 0x343d387d10546 0x26c2668370804f 0xb608986de8053 0x20ec1a083dd0ffd) (w 0x341b5402f8606 0x15e42898a7e8063 0x4041518b010cb2 0x1b7a01ac00d0f4e)) (q (w 0x1dd43e6879b02fe 0x1a9c00687a70f8a 0x20741aa802e806f 0x1f843f486110546) (w 0xc0436f81010872 0x1e9c3e287750f7a 0x1a9c3d9800d0f16 0x27d420e802e8097))) (q (q (w 0x1f143ba8751020e 0xa8c170878b0f4e 0x2672034c6a7001a 0xbc0d7841d017e) (w 0xf417080690fa2 0xa8c36f81010872 0x1e9c3e287750096 0x1ecc006878b006e)) (q (w 0x107c02e402f8d4e 0x8ec032404b81b2 0x4bc47d82e1072a 0xa8c36f81010872) (w 0x1f143ba87b3005e 0x1a9c006878b0f4e 0x1761fe847c805f 0x146443182110a51)))))) (q (q (q (q (q (w 0x1e2c01a8b3e80cb 0x10b401780370a92 0x1a9c36f803d0fa2 0x2e5400687a70546) (w 0x843d340358d4e 0x1ef201ec2a3001a 0x1f7c17d83011352 0xf43e886df0202)) (q (w 0x343c580370f4e 0x1b7a034c0350d4e 0x343d386c10ff2 0x17201ac6a7006a) (w 0xd40bc83b71686 0x94c01e87d10a92 0x17c4778073077e 0x343c5802f00d2))) (q (q (w 0x1e9a017c0370d4e 0x17ba01ac00d165a 0x57c046803f06b2 0x15842c388330b92) (w 0x10d420f804b0b6e 0xf606c82a1085e 0x15ec41389310f35 0x36400687a70266)) (q (w 0x9e42a1403f8d4e 0x280410681ad0022 0x462a4809d049e 0x1bc342825100b1) (w 0x27401f805f0022 0x343d388110ea2 0x1a9c06c82a1005e 0xf43d980370a92)))) (q (q (q (w 0x1dd436080350fa2 0x13dc00687a70f8a 0xbc19086a7006e 0xee40df4011885a) (w 0x45a01ec549013a 0x26a43cd87bd020a 0xf8c17d803d031e 0x1b7c13481010a26)) (q (w 0x15e442d88270fd2 0x4cc50b87510af6 0xc8435387a71022 0xdc01782a3085a) (w 0x1ecc01a87d1001a 0x1034506403f8062 0x404342841102f2 0x1d4401e86df00de))) (q (q (w 0x3841518811007e 0x1ecc3cd83c30d4e 0x4401a87d10062 0x1e9c01b802f085a) (w 0xdb43d34011801a 0xa8c00886a7001a 0x1b7a008c6a7172a 0xa14203402f8516)) (q (w 0x1e2c01183e8806b 0xbc3a840378f9a 0x1f3400687a70f16 0xbc1428036805f) (w 0x2e4c00680670022 0x3401687a6805f 0xf4436f402d8ea2 0x19c00880410f7a))))) (q (q (q (q (w 0xf0c016802f0f16 0x343d3879b0832 0x86411d8044807b 0x26ec45e88350c26) (w 0xfe59582a30832 0x343d3879b007a 0xd2a017c02f09ee 0x23ac2a783350baa)) (q (w 0x35c07381110fda 0x26ec41489f50c26 0x1e6c36f82a30832 0x1e9c3ba87cd0062) (w 0xbe0178321001a 0x1fb4475835d0669 0x184c08580e70fd6 0x27bc41482e11166))) (q (q (w 0x1ef436f84391376 0x19c00887c50082 0x10641e1802f005a 0x343d3879b0546) (w 0xbc27b879b007e 0x1e6a017c00d0f4e 0xbec19840318306 0x1f4436f860102ae)) (q (w 0x343d383c3005a 0x343c5879b006e 0x1f34008802d050a 0x89416b83d6806f) (w 0x91c06882eb0072 0x1f3406f80470d0a 0xaac21180e50786 0x22c36f864d0fa2)))) (q (q (q (w 0x374360828507f6 0xb401787b3006e 0x1e6c00687a70022 0x65c524802a8073) (w 0x22c01c866f05ee 0xbc3d9803707f6 0xae008802d050a 0x1e6c1e186010dbd)) (q (w 0xde07487bd0602 0x5dc0a0810d151d 0x1ef436f815d0d82 0xa1401787b301d2) (w 0x1e2c3cd8011005a 0x27201cc00d0f4e 0x2c0ee8b43049e 0x1ef40ae86c1032e))) (q (q (w 0x20643e885490082 0xe407a866f0dbe 0xb4142802f0f66 0x1e6c1e1802b0022) (w 0xe600687a70f16 0xe403b811b006d 0x343d38011005a 0xbe400b40378f16)) (q (w 0x37c140824f0396 0x46c01b87d10a92 0x1ecc01c807700fe 0x440168285005e) (w 0x19343cd40178056 0x1b0400687a70fa2 0x4401686df01ba 0xde00b802f0f66))))))) (q (q (q (q (q (q (w 0x37c086824f0e99 0x3407480370a92 0xee41f0802d050a 0x4400b83fb0056) (w 0xc7a01bc02f0f66 0x6bc13d87d106ee 0xec3cd81d90c9a 0x1b7c01b866f023e)) (q (w 0x3742e183e10d82 0x5c1fd83b90116 0x1e9c01682850056 0xbc3d98011001a) (w 0xae3c58b65002f 0x1e9c3e280310ea1 0x5a016c78b001a 0x1dd40b64031879a))) (q (q (w 0x1e9c3e8878b0f8a 0x29a01bc6df001a 0x80c04a8919009a 0xe60b5865f1432) (w 0x343d382ab0041 0x25ba010c6c10fa2 0xac018854908b6 0x16c010802f0f66)) (q (w 0xac010802f0f66 0xdc3cd40218062 0x5c5f18aa08063 0xac027800d0f16) (w 0x1ecc01081770062 0x231201bc011005e 0x10a45a1809d09ce 0xea401680310a92)))) (q (q (q (w 0xac0108037165e 0x1e6a010c02f0f66 0x5c36082430cca 0x944a7402b8f9a) (w 0x21e405c87cd026a 0x5c3d381130ea2 0x3401581770dbe 0x8401787b307f6)) (q (w 0x66400f40258022 0x50c33782f71652 0x21dc43c80250416 0x44c3a884770746) (w 0x2a400686df0f4e 0x441fd802b02ee 0x7e010802f0f66 0x28404880630159))) (q (q (w 0x1794424856d0aaa 0x35c07384c30b56 0x2234474897b06e6 0x564206828f060a) (w 0xb3c2e68571048a 0xa8c44485c90fda 0x440768024805b 0x82c24140258056)) (q (w 0xbcc014819b004a 0x7c5a183ad0016 0x1dd434286df005a 0x1f34013879b0f8a) (w 0x1ecc00b802b02ee 0x7e0108011005e 0x1d440de89290ebd 0xfec00b800d0f4e))))) (q (q (q (q (w 0x1ecc01581770546 0x4400f8087005e 0xca006c6df0042 0x88a012ca8f014a) (w 0x940a1866f05ee 0xeec0bb83fb051e 0x6c05e4025810e 0x2d0c04b82f30052)) (q (w 0x21c006802515ce 0xac0bb801f0776 0x4401083fb002e 0x36013802f0f66) (w 0x5dc3808b311379 0x9c006854901e2 0x4401787b30042 0x46151821e801b))) (q (q (w 0x9b200bc2a30569 0x1e8200dc7e31216 0x7e00687ab000e 0x3400283670d95) (w 0x860018752800b 0x1b4a012c0030f7d 0x19442e882a314de 0x1b82013c00d0a2e)) (q (w 0xc3da40298006 0xc153879c8057 0xbe04b8038805b 0x1de2018c0030f91) (w 0x78c10a40338006 0xc3e740378552 0x3441f87588073 0xf619887428077)))) (q (q (q (w 0x9dc0ce842d14a9 0x19442e082bb1172 0xc3c01fc647100e 0xc3ce40418a2e) (w 0x182c01d81f8808b 0x3428b86490fda 0x12e001878c808f 0x112026c0030d85)) (q (w 0x13e023800d11ca 0x1fb43288567006d 0x400840378c92 0x111422680648023) (w 0x172425a89b50fda 0xa8c537825d0582 0x11428c80d901c2 0x13c006803b0da6))) (q (q (w 0x105c00d403b81c2 0x2e642e88567100e 0xbc43288647006e 0x9c00682a30a2e) (w 0x174402b401b8076 0x28b4328803705e2 0x1b84151800d0a2e 0xc401980030f3a)) (q (w 0x6e006803b0036 0x201c20b84a9026d 0x191c01b85d10ace 0xb6421086510c92) (w 0xa8c00680e10a2e 0x34016801b004e 0x9e16080d28037 0x3400186a90d12)))))) (q (q (q (q (q (w 0x106c092401b8036 0xc60518366805b 0xc6a019c4191515 0x1bfc01bc11f0ca6) (w 0xe240dd87a501d2 0x6c11b833105d2 0x9401386d88077 0x76a013c00d0076)) (q (w 0x1dfc045800308d2 0x8dc19882e90712 0x6c142800d035e 0x24c14d88d28077) (w 0x116091808b1782 0xec3d587a1119e 0x9c27b84a71046 0x1ea2013c01b001a))) (q (q (w 0xd4a01dc74506a6 0x6c027c12b0146 0x943a48057801a 0xee001803a804b) (w 0x4ac051800d01d6 0xec00640598036 0x9c00d812b0146 0x86c37e807c8077)) (q (w 0x6c09580a30a2e 0x34010800d0006 0x1bf40308b4a80b7 0x170400b86e101ae) (w 0xa8c28b86510c92 0x16c12b80570f3a 0xc00d812b0146 0x9c01d8059001a)))) (q (q (q (w 0x5e013800d004a 0x3dc37f807f1125 0x86a012c01b050a 0x6c09580a31202) (w 0x8e1428022804f 0xe2455281b303b5 0x6bc11b83310452 0x262011c023050a)) (q (w 0xe2400d80e9006e 0x11a40f04037846e 0x8dc1c480370046 0xdf401e8285035e) (w 0x8e00680030036 0x8c001804f0f39 0x6c00e800d0002 0x72011c01707b6))) (q (q (w 0x5c011801b0386 0x224014401d801a 0x145c32885d10b82 0xc0dc837a8047) (w 0xa600685170c92 0xc01480270f51 0x34242801d0a2e 0xc3e480228053)) (q (w 0x1a011c00d090a 0x121400e80290082 0x1d0a011c023001a 0x191c3f680350066) (w 0x10dc011801b0c92 0x3428b8485003a 0x9e01385168053 0x1ea420c82c50dc1))))) (q (q (q (q (w 0x121400e80030f3a 0x9c0148033801a 0x9e019800d090a 0x2e644e480050041) (w 0x740118027000e 0x1600d800d090a 0x1e740c983ab0375 0x6c00680050026)) (q (w 0x6ea010c047003b 0x6c00680210022 0x34c0064011803a 0x4c3d4801d8576) (w 0x86008800d000a 0x1d8c35c80dd057d 0x1e3c1518b9d0f3e 0x6c00987a90a32))) (q (q (w 0x443d080210e8a 0xc2008c00d000a 0x47419440138256 0x1d1c12f85c308a6) (w 0x1243a18a450756 0x1f541fc808b0676 0x4400d801d11ee 0x3200ec00d000a)) (q (w 0x29ec19440218756 0xac32985c308a6 0xcec024800f0042 0xfe404580390f3a) (w 0x743df8b690936 0x4400180050036 0x3244f6401d801a 0x22c0a380ed01de)))) (q (q (q (w 0x86091828507f2 0x1e00880070019 0x208c3c081770049 0x8400380170942) (w 0x441ed801b001a 0x1c404f4021803a 0x94c1de80b70032 0x84024805502fa)) (q (w 0xa14045828105ea 0x74008801b0246 0x1c44f835b0033 0x1ec2011c005001a) (w 0x128424d87810032 0xf6c0068023002e 0x11400d40178022 0x3200cc011003a))) (q (q (w 0x30c03e80238de6 0x1400680170032 0x4400d801d04de 0x1c16940178042) (w 0x341fb83f9003e 0x441ed80050036 0x1ed4067802c800b 0x6415081470f3a)) (q (w 0x5c03a804d0116 0xc0958021000a 0x48c142826f001a 0x16008801b003a) (w 0x152a003c0130035 0x11fc002801b01e6 0x24c14d869304c6 0x3ec047893909ea)))))))) (q (q (q (q (q (w 0x2f040068003000a 0x6c09183f70286 0x1e402883a68023 0x1400d800d00a6) (w 0x1d0418c803e8027 0xfe428b89470096 0x3400284ad0036 0x1efc3db8366802f)) (q (w 0x213a00cc7ab0db2 0x251a00ec01b0242 0x34002801d11fa 0x5e00b801b0242) (w 0x128c25480150f7d 0x6200ac005001a 0x3400d812b0146 0xc3c17b83368033))) (q (q (w 0x3425180030032 0x1014025401d800a 0x28c00e801f8f02 0x14256801b0256) (w 0x1a4c00c401d801a 0xc00d808101f6 0x7c002800d0946 0x12b400d812b0146)) (q (w 0x1d02010c005001a 0x3ea012c04b03be 0x7a013c0810d26 0x8400c801d078a) (w 0x12b4001812b0146 0x1400680170946 0x32c1e2401d8036 0x54012801f804e)))) (q (q (q (w 0x12b4001801b003a 0x3400b84a30952 0x70445c4015800a 0x1944021826b0b82) (w 0x12c3a087850efa 0x541fc88230a2e 0xf6c00d812b0146 0x560068005095a)) (q (w 0x1400684a30031 0x5e00680031072 0x1eea009c01314bd 0x24c009801f01e6) (w 0x3425184a90006 0x5c00d8123000a 0x12a009c01b0246 0x42003c00d000e))) (q (q (w 0x2c21480b5005e 0xecc01186b502ee 0x1c3c08bc1001e 0x2e6400d81230da2) (w 0x229c27284ad0096 0x3400989470c3a 0x12a003c015000a 0x1c1fc88230806)) (q (w 0x6c09580a31732 0x3400284ad07b6 0x19241b1878e800f 0x2e003800d0a2e) (w 0x144c48889910175 0x134424882fb1152 0x10dc09e8a41030a 0x12a43ce87930a32))))) (q (q (w 0x1fb432885670946 0x191c40387e90c92 0x1428b864f1066 0xd8c005800d0006) (w 0x2e00685170c92 0x4ac05182c1064d 0x2c0dd80030326 0x3425180070036)) (q (w 0x1600386d5000a 0xa8c0028001043d 0x6c00581bb0326 0x24003800d0006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h58 h59 h62 h64 h79 h114 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506950 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1103 85),(R u37 Z2278 37),Z3722⟩,⟨Z182,(R (R Z1391 u89 89) u123 123),(R Z2511 u50 50),Z3911⟩,⟨Z519,Z1773,Z2887,(R Z4011 u124 124)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1985 101),Z3439,Z4105⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1144 21),(R u62 Z2346 62),Z3773⟩,⟨Z308,(R u32 Z1512 32),(R u52 Z2655 52),Z3934⟩,⟨Z547,Z1818,(R u57 Z3118 57),Z4033⟩,⟨Z944,Z2034,Z3522,Z4126⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1199 32),Z2394,Z3835⟩,⟨(R u1 Z408 1),(R u32 Z1563 32),Z2753,(R Z3958 u124 124)⟩,⟨Z612,(R u37 (R Z1888 u5 5) 37),(R (R Z3259 u123 123) u125 125),Z4053⟩,⟨(R u52 Z993 52),Z2060,Z3579,Z4154⟩⟩,⟨⟨Z146,Z1256,(R Z2432 u79 79),Z3879⟩,⟨Z475,(R u37 (R u1 Z1672 1) 37),Z2829,(R Z3980 u79 79)⟩,⟨Z715,(R u101 Z1932 101),Z3331,Z4085⟩,⟨(R u21 Z1046 21),(R (R Z2193 u44 44) u59 59),Z3661,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1107 85),(R u101 Z2317 101),Z3742⟩,⟨Z186,(R (R (R Z1443 u90 90) u96 96) u124 124),(R u52 Z2600 52),(R Z3919 u79 79)⟩,⟨Z524,Z1788,(R Z2910 u116 116),Z4018⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1996 101),Z3467,Z4110⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1159 85),Z2370,Z3794⟩,⟨Z359,(R u62 Z1518 62),(R u52 Z2665 52),Z3939⟩,⟨(R Z560 u79 79),Z1846,(R (R u62 (R Z3180 u58 58) 62) u64 64),(R Z4038 u90 90)⟩,⟨Z959,Z2045,Z3546,Z4132⟩⟩,⟨⟨(R u1 Z103 1),Z1205,Z2400,Z3859⟩,⟨(R u65 Z437 65),Z1573,(R u114 Z2791 114),(R (R Z3964 u79 79) u90 90)⟩,⟨Z616,(R u101 Z1894 101),Z3298,Z4058⟩,⟨Z1016,(R u57 Z2076 57),Z3615,Z4160⟩⟩,⟨⟨Z152,(R (R Z1311 u28 28) u58 58),(R (R Z2457 u16 16) u44 44),Z3883⟩,⟨Z480,(R u101 (R u65 Z1698 65) 101),Z2841,Z3986⟩,⟨Z722,(R u101 Z1938 101),Z3341,Z4091⟩,⟨(R u85 Z1060 85),Z2214,Z3668,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1112 85),(R u62 Z2332 62),Z3758⟩,⟨(R Z272 u5 5),(R u21 Z1452 21),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3924⟩,⟨Z530,Z1800,(R u57 Z2927 57),(R Z4023 u106 106)⟩,⟨(R Z906 u50 50),Z2019,Z3495,(R Z4115 u106 106)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1171 85),Z2385,Z3813⟩,⟨(R Z378 u16 16),(R u32 Z1554 32),(R u52 (R Z2671 u50 50) 52),Z3945⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z1865 u116 116),Z3231,(R Z4043 u90 90)⟩,⟨Z972,Z2050,Z3563,Z4137⟩⟩,⟨⟨(R u65 Z117 65),Z1224,Z2408,Z3864⟩,⟨Z462,(R (R Z1600 u79 79) u96 96),Z2806,(R Z3969 u79 79)⟩,⟨Z651,Z1905,Z3318,(R Z4062 u124 124)⟩,⟨Z1026,(R (R Z2138 u44 44) u58 58),Z3619,(R Z4166 u124 124)⟩⟩,⟨⟨Z159,(R (R Z1363 u28 28) u59 59),(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z3901 u90 90)⟩,⟨(R (R Z509 u90 90) u106 106),(R Z1735 u50 50),Z2855,Z3994⟩,⟨Z743,Z1957,Z3395,Z4095⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2220 u105 105) u123 123),Z3694,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1131 21),(R u62 Z2341 62),Z3763⟩,⟨Z291,(R u32 Z1501 32),(R (R Z2645 u116 116) u123 123),(R Z3929 u106 106)⟩,⟨Z534,Z1811,(R u62 (R u57 Z3106 57) 62),Z4028⟩,⟨(R u114 Z928 114),Z2026,Z3515,(R Z4120 u106 106)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1191 32),Z2389,Z3823⟩,⟨Z403,(R u32 Z1559 32),(R u37 (R u21 Z2719 21) 37),Z3951⟩,⟨Z599,(R Z1869 u116 116),(R (R Z3236 u59 59) u64 64),(R (R Z4047 u90 90) u124 124)⟩,⟨Z985,Z2054,Z3570,Z4149⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1242 57),Z2414,Z3874⟩,⟨Z471,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2823,(R Z3974 u79 79)⟩,⟨Z671,(R u37 Z1909 37),Z3323,(R Z4081 u106 106)⟩,⟨(R Z1039 u116 116),(R (R Z2143 u44 44) u58 58),Z3639,(R Z1039 u116 116)⟩⟩,⟨⟨Z176,Z1372,Z2484,Z3906⟩,⟨Z515,(R Z1760 u106 106),(R u52 Z2860 52),Z4004⟩,⟨Z818,(R u37 Z1969 37),Z3432,Z4101⟩,⟨(R u21 Z1080 21),Z2258,Z3713,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1104 85),(R u37 Z2287 37),Z3724⟩,⟨Z183,(R (R Z1393 u89 89) u123 123),(R (R u114 (R Z2590 u113 113) 114) u116 116),Z3914⟩,⟨Z520,Z1774,(R Z2906 u116 116),(R Z4012 u124 124)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1987 101),Z3447,Z4107⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1156 85),(R u62 Z2348 62),Z3774⟩,⟨(R Z323 u5 5),(R u62 (R u32 Z1513 32) 62),(R u52 Z2656 52),Z3935⟩,⟨Z548,(R u52 Z1821 52),(R u62 Z3166 62),(R Z4034 u90 90)⟩,⟨Z945,Z2042,Z3524,Z4128⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1200 32),Z2395,Z3840⟩,⟨(R u1 Z414 1),Z1566,(R u62 Z2767 62),Z3960⟩,⟨Z613,(R u101 Z1889 101),(R (R Z3260 u123 123) u125 125),(R Z4054 u106 106)⟩,⟨(R u52 Z999 52),(R u57 Z2067 57),Z3610,Z4155⟩⟩,⟨⟨Z147,Z1294,Z2435,Z3880⟩,⟨Z477,(R u37 (R u1 Z1677 1) 37),Z2837,Z3982⟩,⟨Z719,(R u101 Z1933 101),Z3333,Z4086⟩,⟨(R u21 Z1050 21),(R (R Z2194 u44 44) u59 59),Z3663,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1108 85),(R (R Z2325 u105 105) u125 125),Z3752⟩,⟨Z187,(R (R (R Z1446 u90 90) u96 96) u124 124),(R u52 Z2604 52),Z3921⟩,⟨Z525,Z1796,(R Z2911 u116 116),Z4020⟩,⟨Z883,(R u101 Z1997 101),Z3488,(R Z4111 u124 124)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1166 85),(R (R Z2380 u106 106) u126 126),Z3795⟩,⟨Z372,(R u62 Z1519 62),(R u52 Z2666 52),(R Z3940 u79 79)⟩,⟨Z565,Z1848,(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R Z4039 u90 90) u106 106)⟩,⟨Z969,Z2046,Z3559,Z4134⟩⟩,⟨⟨(R u1 Z104 1),Z1215,Z2401,Z3860⟩,⟨(R u65 Z443 65),Z1579,(R u114 Z2792 114),(R Z3965 u79 79)⟩,⟨Z617,(R u101 Z1895 101),(R (R (R Z3312 u96 96) u124 124) u126 126),Z4059⟩,⟨Z1018,(R u57 Z2080 57),Z3616,Z4161⟩⟩,⟨⟨Z155,(R (R Z1312 u28 28) u58 58),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3886⟩,⟨Z481,Z1712,Z2849,Z3989⟩,⟨Z723,(R u101 Z1939 101),Z3351,Z4092⟩,⟨(R u85 Z1061 85),(R (R Z2217 u105 105) u123 123),Z3670,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1128,(R u62 Z2335 62),Z3759⟩,⟨Z284,(R u21 Z1458 21),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3926⟩,⟨Z531,Z1801,(R u57 Z2928 57),Z4024⟩,⟨Z921,Z2020,Z3496,(R Z4117 u106 106)⟩⟩,⟨⟨(R u65 Z66 65),Z1182,Z2386,Z3816⟩,⟨Z400,(R u32 Z1556 32),Z2700,Z3947⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1866,(R (R Z3232 u59 59) u64 64),(R Z4044 u90 90)⟩,⟨Z980,Z2051,Z3564,(R Z4138 u124 124)⟩⟩,⟨⟨(R u65 Z118 65),Z1227,Z2409,Z3866⟩,⟨Z463,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2811,(R (R Z3970 u79 79) u106 106)⟩,⟨Z654,(R u37 Z1906 37),Z3319,Z4064⟩,⟨Z1027,(R (R Z2140 u44 44) u58 58),Z3620,Z1027⟩⟩,⟨⟨Z161,(R (R Z1364 u28 28) u59 59),Z2478,Z3902⟩,⟨(R (R Z510 u90 90) u106 106),(R u114 Z1750 114),Z2856,(R Z3996 u106 106)⟩,⟨(R Z745 u16 16),Z1958,Z3412,Z4096⟩,⟨Z1076,(R (R Z2222 u105 105) u123 123),Z3707,Z1076⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1133 21),Z2342,Z3764⟩,⟨Z293,(R u62 (R u32 Z1504 32) 62),(R u52 Z2652 52),Z3930⟩,⟨Z541,Z1813,(R u62 (R u57 Z3111 57) 62),Z4029⟩,⟨(R Z930 u90 90),Z2028,Z3517,(R (R Z4121 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1193 32),Z2390,Z3825⟩,⟨Z404,(R u32 Z1560 32),(R u37 (R u21 Z2720 21) 37),Z3954⟩,⟨Z601,(R Z1870 u116 116),Z3246,(R Z4049 u90 90)⟩,⟨Z988,Z2055,Z3572,Z4150⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1245 57),Z2416,Z3875⟩,⟨Z472,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2824,(R Z3976 u79 79)⟩,⟨Z690,(R u37 Z1910 37),Z3325,(R Z4082 u106 106)⟩,⟨(R Z1040 u116 116),Z2170,Z3645,(R Z1040 u116 116)⟩⟩,⟨⟨Z178,Z1384,Z2485,(R Z3907 u106 106)⟩,⟨Z516,Z1765,Z2862,Z4007⟩,⟨Z821,(R u37 Z1970 37),Z3433,Z4102⟩,⟨(R u21 Z1081 21),Z2267,Z3716,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1105 85),Z2299,Z3735⟩,⟨Z184,Z1428,Z2594,(R Z3915 u124 124)⟩,⟨Z521,Z1782,(R Z2907 u116 116),Z4016⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1988 101),Z3454,Z4108⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1157 85),Z2351,Z3784⟩,⟨Z333,(R u62 (R u32 Z1515 32) 62),(R u52 Z2657 52),Z3936⟩,⟨Z554,Z1822,(R u62 Z3178 62),(R Z4036 u90 90)⟩,⟨Z954,Z2043,Z3525,Z4129⟩⟩,⟨⟨(R u1 Z92 1),Z1201,Z2398,Z3854⟩,⟨(R u1 Z420 1),Z1569,(R u62 Z2768 62),(R Z3962 u79 79)⟩,⟨Z614,(R u101 Z1890 101),(R Z3261 u125 125),Z4055⟩,⟨(R u52 Z1002 52),(R u57 Z2070 57),Z3613,(R Z4156 u124 124)⟩⟩,⟨⟨Z149,Z1296,Z2437,Z3881⟩,⟨Z478,(R u37 (R u1 Z1678 1) 37),Z2838,(R Z3983 u90 90)⟩,⟨Z720,(R u101 Z1935 101),Z3337,Z4089⟩,⟨(R u21 Z1052 21),(R (R Z2195 u44 44) u59 59),Z3665,(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1109 85),Z2329,Z3756⟩,⟨Z189,Z1447,Z2613,Z3922⟩,⟨Z528,Z1797,(R u57 Z2924 57),Z4021⟩,⟨Z894,Z2011,Z3489,Z4113⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1167 85),Z2382,Z3800⟩,⟨(R Z374 u16 16),(R (R (R Z1548 u90 90) u96 96) u126 126),(R u52 Z2667 52),Z3943⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1857,(R (R u62 (R Z3184 u58 58) 62) u64 64),(R Z4040 u90 90)⟩,⟨Z970,Z2048,Z3560,Z4135⟩⟩,⟨⟨(R u65 Z115 65),Z1220,Z2402,Z3861⟩,⟨(R (R Z455 u89 89) u105 105),Z1592,(R u114 Z2798 114),(R Z3967 u79 79)⟩,⟨Z618,(R u101 Z1898 101),(R (R (R Z3316 u96 96) u124 124) u126 126),Z4060⟩,⟨Z1020,Z2124,Z3617,(R Z4162 u124 124)⟩⟩,⟨⟨Z156,(R (R Z1314 u28 28) u58 58),(R (R Z2459 u16 16) u64 64),Z3896⟩,⟨Z486,Z1723,Z2850,Z3991⟩,⟨Z737,(R u101 Z1940 101),Z3372,Z4093⟩,⟨(R u85 Z1062 85),(R Z2218 u105 105),Z3680,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1129,(R u62 Z2339 62),Z3760⟩,⟨Z287,(R u85 Z1481 85),(R (R Z2643 u113 113) u116 116),Z3927⟩,⟨Z532,Z1808,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4025⟩,⟨(R u114 Z922 114),Z2022,Z3500,(R Z4118 u106 106)⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1187 32),Z2387,Z3817⟩,⟨Z401,(R u32 Z1557 32),(R u37 (R u21 Z2710 21) 37),Z3949⟩,⟨Z594,(R Z1867 u116 116),(R (R Z3233 u59 59) u64 64),(R Z4045 u90 90)⟩,⟨Z982,Z2052,Z3566,Z4140⟩⟩,⟨⟨(R u65 Z126 65),(R Z1230 u96 96),Z2411,Z3868⟩,⟨Z466,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2814,(R Z3971 u79 79)⟩,⟨(R (R Z666 u69 69) u79 79),(R u37 Z1907 37),Z3321,Z4079⟩,⟨(R Z1037 u116 116),(R (R Z2141 u44 44) u58 58),Z3632,(R Z1037 u116 116)⟩⟩,⟨⟨Z164,(R (R Z1365 u28 28) u59 59),Z2482,Z3904⟩,⟨Z512,Z1751,Z2858,Z3998⟩,⟨Z814,(R u37 Z1960 37),Z3424,(R Z4097 u124 124)⟩,⟨(R u21 Z1077 21),Z2254,Z3708,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1140 21),(R u62 Z2343 62),Z3767⟩,⟨(R Z296 u69 69),(R u62 Z1507 62),(R u52 Z2653 52),Z3931⟩,⟨Z542,Z1814,(R u62 (R u57 Z3112 57) 62),Z4030⟩,⟨Z936,Z2029,Z3519,(R Z4123 u106 106)⟩⟩,⟨⟨Z87,(R u32 Z1196 32),Z2391,Z3830⟩,⟨Z405,(R u32 Z1561 32),(R u101 (R u85 Z2736 85) 101),Z3956⟩,⟨Z605,(R u37 Z1875 37),Z3257,Z4051⟩,⟨Z989,Z2056,Z3574,(R Z4151 u124 124)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1248 57),Z2420,Z3876⟩,⟨Z473,Z1659,Z2825,(R Z3977 u79 79)⟩,⟨(R Z694 u16 16),(R u37 Z1911 37),Z3327,Z4083⟩,⟨(R Z1041 u116 116),Z2188,Z3649,(R Z1041 u116 116)⟩⟩,⟨⟨Z179,(R (R Z1389 u89 89) u123 123),Z2486,Z3908⟩,⟨Z517,Z1770,Z2863,Z4008⟩,⟨(R (R Z827 u79 79) u96 96),(R u37 Z1972 37),Z3434,(R Z4103 u106 106)⟩,⟨(R u21 Z1083 21),(R (R Z2273 u106 106) u124 124),Z3718,(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1106 85),(R u101 Z2304 101),Z3737⟩,⟨Z185,(R (R (R Z1442 u90 90) u96 96) u124 124),(R u52 Z2595 52),Z3918⟩,⟨Z522,Z1785,(R Z2908 u116 116),(R Z4017 u90 90)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1995 101),Z3456,Z4109⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1158 85),Z2359,Z3793⟩,⟨(R (R Z352 u69 69) u79 79),(R u62 (R u32 Z1516 32) 62),(R u52 Z2664 52),(R Z3937 u124 124)⟩,⟨Z558,Z1845,(R (R u62 (R Z3179 u58 58) 62) u64 64),(R Z4037 u90 90)⟩,⟨Z956,Z2044,Z3545,(R Z4130 u124 124)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1202 32),Z2399,Z3858⟩,⟨(R u65 Z434 65),Z1572,(R Z2776 u50 50),(R Z3963 u79 79)⟩,⟨Z615,(R u101 Z1891 101),(R (R Z3263 u123 123) u125 125),Z4056⟩,⟨(R Z1010 u28 28),(R u57 Z2074 57),Z3614,(R Z4157 u124 124)⟩⟩,⟨⟨Z150,(R (R Z1310 u28 28) u58 58),(R (R Z2456 u44 44) u64 64),Z3882⟩,⟨Z479,(R u101 (R u65 Z1692 65) 101),Z2840,(R Z3984 u90 90)⟩,⟨Z721,(R u101 Z1936 101),Z3339,Z4090⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2196 u59 59),Z3666,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1111 85),Z2330,Z3757⟩,⟨Z190,(R u21 Z1449 21),(R Z2620 u59 59),(R Z3923 u90 90)⟩,⟨Z529,Z1799,(R u57 Z2925 57),Z4022⟩,⟨Z897,Z2016,Z3491,(R Z4114 u106 106)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1168 85),Z2383,Z3810⟩,⟨(R Z377 u16 16),Z1553,(R u52 (R Z2670 u50 50) 52),(R Z3944 u90 90)⟩,⟨(R (R Z589 u28 28) u44 44),Z1859,Z3211,(R Z4041 u90 90)⟩,⟨Z971,Z2049,Z3561,Z4136⟩⟩,⟨⟨(R u65 Z116 65),Z1221,Z2406,Z3863⟩,⟨Z459,Z1597,(R Z2803 u126 126),(R Z3968 u79 79)⟩,⟨(R Z639 u5 5),(R u101 (R Z1904 u69 69) 101),Z3317,Z4061⟩,⟨Z1023,Z2135,Z3618,Z4164⟩⟩,⟨⟨Z158,Z1341,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3899⟩,⟨Z496,Z1727,Z2853,Z3992⟩,⟨Z742,(R u101 Z1941 101),Z3384,Z4094⟩,⟨(R u85 Z1066 85),(R (R Z2219 u105 105) u123 123),Z3689,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1130 21),Z2340,Z3762⟩,⟨Z288,Z1500,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3928⟩,⟨Z533,Z1809,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4027⟩,⟨(R u114 Z925 114),Z2025,Z3505,(R Z4119 u106 106)⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1190 32),Z2388,Z3820⟩,⟨Z402,(R u32 Z1558 32),(R u37 (R u21 Z2716 21) 37),(R Z3950 u106 106)⟩,⟨Z597,(R Z1868 u116 116),(R (R Z3234 u59 59) u64 64),(R Z4046 u90 90)⟩,⟨Z983,Z2053,Z3569,Z4148⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1239 57),Z2413,Z3873⟩,⟨Z469,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2815,(R Z3972 u79 79)⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1908 37),Z3322,Z4080⟩,⟨(R Z1038 u116 116),(R Z2142 u58 58),Z3635,(R Z1038 u116 116)⟩⟩,⟨⟨Z175,(R (R Z1366 u28 28) u59 59),Z2483,Z3905⟩,⟨Z513,(R u114 Z1754 114),Z2859,Z4000⟩,⟨Z816,(R u37 Z1961 37),Z3427,(R Z4098 u124 124)⟩,⟨(R u21 Z1078 21),Z2256,Z3710,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1142 21),(R u62 Z2345 62),Z3769⟩,⟨(R Z298 u69 69),(R u32 Z1511 32),(R u52 Z2654 52),Z3933⟩,⟨Z546,Z1817,(R u57 Z3117 57),(R Z4031 u124 124)⟩,⟨Z941,Z2031,Z3521,Z4124⟩⟩,⟨⟨Z88,(R u32 Z1197 32),Z2392,Z3833⟩,⟨Z406,(R u32 Z1562 32),(R u101 (R u85 Z2742 85) 101),Z3957⟩,⟨Z608,(R u37 Z1878 37),(R (R Z3258 u123 123) u125 125),Z4052⟩,⟨Z990,Z2057,Z3578,Z4153⟩⟩,⟨⟨Z141,(R u57 Z1251 57),Z2425,Z3878⟩,⟨Z474,(R u37 (R u1 Z1666 1) 37),Z2826,(R (R Z3978 u79 79) u124 124)⟩,⟨(R Z697 u16 16),(R u37 Z1913 37),Z3328,Z4084⟩,⟨(R u21 Z1044 21),(R (R Z2191 u44 44) u59 59),Z3651,(R u21 Z1044 21)⟩⟩,⟨⟨Z181,(R (R Z1390 u89 89) u123 123),Z2487,Z3909⟩,⟨Z518,Z1771,(R u52 Z2872 52),Z4010⟩,⟨(R u21 (R u1 Z836 1) 21),Z1983,Z3437,Z4104⟩,⟨(R u21 Z1085 21),Z2276,Z3719,(R u21 Z1085 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

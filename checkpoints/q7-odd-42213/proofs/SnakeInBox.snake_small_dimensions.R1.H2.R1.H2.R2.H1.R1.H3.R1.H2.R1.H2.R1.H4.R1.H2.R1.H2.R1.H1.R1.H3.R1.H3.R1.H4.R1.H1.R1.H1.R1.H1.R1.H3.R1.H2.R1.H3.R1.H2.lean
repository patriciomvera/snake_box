import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 57349) (lf 57349)) (lf 319523) (lf 12953575613) (lf 66528037642341)) (node (node (lf 110512261111943) (lf 86871887822876) (lf 110512261111943) (lf 110512261111943)) (lf 10994736881380318609442) (lf 1695949) (lf 132507192058063)) (node (node (lf 14161240211) (lf 123156577386536) (lf 14161240211) (lf 14161240211)) (lf 106114751783057) (lf 132505178595473) (lf 2072817)) (node (node (lf 121508719730843) (lf 16912449622) (lf 121508719730843) (lf 121508719730843)) (lf 12685107355) (lf 53332690001999) (lf 3244331))) (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (lf 95119098552453) (lf 11953832472922519257092) (lf 132506789404841)) (node (node (lf 9887797112474236461060) (lf 10603487262) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7315234853) (lf 7315628109) (lf 16175194345)) (node (node (lf 47830433718279) (lf 12080472116) (lf 47830433718279) (lf 47830433718279)) (lf 12550840499) (lf 1794259) (lf 3162371)) (node (node (lf 105014031999119) (lf 136354877866086) (lf 105014031999119) (lf 105014031999119)) (lf 68723839311917) (lf 53332690051105) (lf 3375425))) (node (node (node (lf 2617434119) (lf 10939924496) (lf 2617434119) (lf 2617434119)) (lf 11745435815) (lf 47833655336967) (lf 9150666052578913616040)) (node (node (lf 43432789811215) (lf 11275624488) (lf 43432789811215) (lf 43432789811215)) (lf 4228259887) (lf 7449747535) (lf 2039929)) (node (node (lf 1261021641035644936) (lf 138551351017536) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103366442524836) (lf 1558297154291458074) (lf 3293449)) (node (lf 53330676293663) (lf 139100905971885) (lf 59930162274341) (lf 3539273))) (node (node (node (lf 22541666164743) (lf 10200834072) (lf 22541666164743) (lf 22541666164743)) (lf 10920940888539839889416) (lf 12101532530700077023240) (lf 139104396091621)) (node (node (lf 82209907429036952849055752) (lf 15435874339) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416622121) (lf 53331750412361) (lf 1711436585126035516)) (node (node (lf 102815008792731) (lf 13422477384) (lf 102815008792731) (lf 102815008792731)) (lf 12953526441) (lf 12839492372788972978204) (lf 3359007)) (node (lf 123705863954585) (lf 106115691307167) (lf 128108608413863) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (lf 1859747) (lf 12953526449) (lf 66527500738601)) (node (node (lf 92919001325701) (lf 105563585773596) (lf 92919001325701) (lf 92919001325701)) (lf 1925293) (lf 1695939) (lf 16040911023)) (node (node (lf 29139004465171) (lf 15771959336) (lf 29139004465171) (lf 29139004465171)) (lf 132503030833321) (lf 123709085556881) (lf 2040033)) (node (node (lf 990895282853224602) (lf 131956428636256) (lf 990895282853224602) (lf 990895282853224602)) (lf 16845856923) (lf 52232641437727) (lf 3391789))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (lf 125905424130181) (lf 15369576645) (lf 132506789388489)) (node (node (lf 112709673787525) (lf 105563719991326) (lf 112709673787525) (lf 112709673787525)) (lf 12685025453) (lf 15906513101) (lf 16175145137)) (node (node (lf 10268893331) (lf 138550545711156) (lf 10268893331) (lf 10268893331)) (lf 12550824083) (lf 14765670596) (lf 3260675)) (node (node (lf 8191210140627843104918) (lf 16643981419) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570745373) (lf 1585320401457250336) (lf 3506497))) (node (node (node (lf 10134560903) (lf 13087408144) (lf 10134560903) (lf 10134560903)) (lf 15503532199) (lf 113812943986823) (lf 1958123)) (node (node (lf 96217938927759) (lf 12886237248) (lf 96217938927759) (lf 96217938927759)) (lf 7449468943) (lf 7449862223) (lf 2072827)) (node (node (lf 101715631349911) (lf 15033172035) (lf 101715631349911) (lf 101715631349911)) (lf 12819308695) (lf 14832853147) (lf 3178773)) (node (lf 53328528777233) (lf 9298023808194401697948) (lf 13134568226422339960868) (lf 3260747))) (node (node (node (lf 22541666164741) (lf 105563317338136) (lf 22541666164741) (lf 22541666164741)) (lf 101716168335497) (lf 128107132035271) (lf 139104127590605)) (node (node (lf 114909770817673) (lf 16107044899) (lf 114909770817673) (lf 114909770817673)) (lf 35737416605737) (lf 62127843418185) (lf 16980484317)) (node (node (lf 102815008776339) (lf 13422649416) (lf 102815008776339) (lf 102815008776339)) (lf 16711622825) (lf 14832853149) (lf 3227941)) (node (lf 106113677893785) (lf 1564859) (lf 1071984270166999206) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (lf 29139809902597) (lf 581699) (lf 62129453998121)) (node (node (lf 110511187435657) (lf 10469687324) (lf 110511187435657) (lf 110511187435657)) (lf 1925307) (lf 1053962173398220994) (lf 1974385)) (node (node (lf 29139004465157) (lf 105565196386356) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607913) (lf 132505178546321) (lf 1843393)) (node (node (lf 1302559) (lf 15301697636) (lf 1302559) (lf 1302559)) (lf 35738222026781) (lf 15101321423) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (lf 125906229436549) (lf 13758931077) (lf 136905372803273)) (node (node (lf 95118293049477) (lf 123155906297886) (lf 95118293049477) (lf 95118293049477)) (lf 11611185293) (lf 13758931085) (lf 2056371)) (node (node (lf 10671546515) (lf 12885606464) (lf 10671546515) (lf 10671546515)) (lf 169328817643540) (lf 1802436) (lf 3350935)) (node (node (lf 1318945) (lf 136355548954736) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 15101321377) (lf 3227973))) (node (node (node (lf 11208351879) (lf 125353990062096) (lf 11208351879) (lf 11208351879)) (lf 15503515783) (lf 1035941177349128326) (lf 68727060930661)) (node (node (lf 113811198828687) (lf 13422362659) (lf 113811198828687) (lf 113811198828687)) (lf 16040468655) (lf 14027448463) (lf 2056379)) (node (node (lf 101165808427158) (lf 15435874371) (lf 101165808427158) (lf 101165808427158)) (lf 104465954128022) (lf 1810525) (lf 3375385)) (node (lf 53330676293657) (lf 35738356244511) (lf 1062977070778040484) (lf 3293521))) (node (node (node (lf 40134926016521) (lf 10201251864) (lf 40134926016521) (lf 40134926016521)) (lf 6789194545579406164104) (lf 936859236700815496) (lf 9298240007368016167084)) (node (node (lf 7674638256168252850316) (lf 16912449571) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416572945) (lf 53331750363153) (lf 2056431)) (node (node (lf 981886983818403986) (lf 138551887888456) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288604825) (lf 123709890863261) (lf 3326247)) (node (lf 106113677861009) (lf 1564831) (lf 1908841) (lf 3514795)))) (node (node (node (node (lf 873787397950718084) (lf 3375481) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894275589) (lf 1859779) (lf 128108608659657)) (node (node (lf 7379454317793297612932) (lf 15771861020) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4094042157) (lf 7315529805) (lf 13577312605488510992432)) (node (node (lf 17044108140563) (lf 12080300084) (lf 17044108140563) (lf 17044108140563)) (lf 8855301943827497320592) (lf 8855378520966094717072) (lf 16712081633)) (node (node (lf 105014166282391) (lf 138553766936676) (lf 105014166282391) (lf 105014166282391)) (lf 35738221977645) (lf 14966972575) (lf 3178813))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (lf 8412526040113556504708) (lf 1630279) (lf 9150666052579048063176)) (node (node (lf 918828891648401540) (lf 131951999451166) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218125) (lf 8707854109071898083468) (lf 137454121795762)) (node (node (lf 13745439023113) (lf 12885778496) (lf 13745439023113) (lf 13745439023113)) (lf 846777897163571364) (lf 5839052823) (lf 3514795)) (node (lf 35736342749209) (lf 106115557138589) (lf 1013431976714698912) (lf 3408201))) (node (node (node (lf 13356032135) (lf 136349106503696) (lf 13356032135) (lf 13356032135)) (lf 57727112224777) (lf 44535120453641) (lf 68726792429645)) (node (node (lf 26940249612297) (lf 15033172003) (lf 26940249612297) (lf 26940249612297)) (lf 16040583343) (lf 14966972559) (lf 208915598770268)) (node (node (lf 1269787) (lf 16643981379) (lf 1269787) (lf 1269787)) (lf 12953526453) (lf 68725987057741) (lf 3490073)) (node (lf 106113677910173) (lf 12953575611) (lf 1892455) (lf 3473751))) (node (node (node (lf 92918464454791) (lf 15771828248) (lf 92918464454791) (lf 92918464454791)) (lf 8560118009301034123400) (lf 1044949476249731208) (lf 62129856897103)) (node (node (lf 1543675923) (lf 11274838056) (lf 1543675923) (lf 1543675923)) (lf 91882494582086001678942224) (lf 123709085573321) (lf 1958079)) (node (node (lf 51131384569877) (lf 876630) (lf 51131384569877) (lf 51131384569877)) (lf 9150449853405299277976) (lf 9298167940976811278492) (lf 3506473)) (node (lf 8265006124671624773776) (lf 1441187619047702560) (lf 62129454243913) (lf 3539301))))) (node (node (node (node (node (lf 155653) (lf 3211631) (lf 155653) (lf 155653)) (lf 1351843) (lf 12953559225) (lf 62129454227529)) (node (node (lf 84122371432581) (lf 10940022812) (lf 84122371432581) (lf 84122371432581)) (lf 1433773) (lf 1679555) (lf 132507192058031)) (node (node (lf 945853788618670227) (lf 125355600674856) (lf 945853788618670227) (lf 945853788618670227)) (lf 132503030849681) (lf 123709085556937) (lf 2072801)) (node (node (lf 121508719763613) (lf 125359358771296) (lf 121508719763613) (lf 121508719763613)) (lf 16845873339) (lf 53332690001951) (lf 3260715))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (lf 125905692598437) (lf 11953940561512599404548) (lf 136904835915977)) (node (node (lf 9887797121270329483268) (lf 10940039198) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315365933) (lf 7315496973) (lf 16175194321)) (node (node (lf 47830836371463) (lf 15772057652) (lf 47830836371463) (lf 47830836371463)) (lf 12148170899) (lf 1728659) (lf 3187075)) (node (node (lf 122606218043535) (lf 138553901154406) (lf 122606218043535) (lf 122606218043535)) (lf 68723839311901) (lf 1585320401457348688) (lf 3408193))) (node (node (node (lf 4764917767) (lf 92368640737296) (lf 4764917767) (lf 4764917767)) (lf 96218610196615) (lf 98531217785703672605851654) (lf 893035)) (node (node (lf 43432789794823) (lf 12080021539) (lf 43432789794823) (lf 43432789794823)) (lf 4228243495) (lf 5436465167) (lf 25233924200)) (node (node (lf 1261025489527685128) (lf 13422362691) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12819308723) (lf 14967087323) (lf 3326221)) (node (lf 35736342732825) (lf 139100905971869) (lf 1603340847951945796) (lf 3162443))) (node (node (node (lf 40133852209159) (lf 10939990040) (lf 40133852209159) (lf 40133852209159)) (lf 10920940892388331929608) (lf 12101532530700077006856) (lf 132507057823949)) (node (node (lf 97316511015053) (lf 15436374118) (lf 97316511015053) (lf 97316511015053)) (lf 62125695688745) (lf 62127843434569) (lf 1711436585126035516)) (node (node (lf 120407194837147) (lf 123158724870216) (lf 120407194837147) (lf 120407194837147)) (lf 12953526425) (lf 15101305051) (lf 3408159)) (node (lf 106113677910161) (lf 12953575599) (lf 127008828350631) (lf 3211615)))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 12953526433) (lf 57731139051561)) (node (node (lf 110511187370117) (lf 10469531676) (lf 110511187370117) (lf 110511187370117)) (lf 1433763) (lf 1794255) (lf 131407143362735)) (node (node (lf 15944596496389) (lf 131952670539816) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766673) (lf 132505178579089) (lf 2040001)) (node (node (lf 8117414157133615939724) (lf 136354475212896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9224227824150620029082) (lf 12913148743045081579550) (lf 3178801))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 13490495621) (lf 136904835899593)) (node (node (lf 95118293082253) (lf 13087522846) (lf 95118293082253) (lf 95118293082253)) (lf 11879686285) (lf 14027432077) (lf 8892402629997261095088)) (node (node (lf 87421443301511) (lf 12885450816) (lf 87421443301511) (lf 87421443301511)) (lf 1482805) (lf 1802450) (lf 3293443)) (node (node (lf 8191210140627843104910) (lf 16644923512) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 95509714816837451367415836) (lf 1585320401323032608) (lf 3522881))) (node (node (node (lf 11208302727) (lf 109960827043856) (lf 11208302727) (lf 11208302727)) (lf 127004935774343) (lf 127007083520135) (lf 1925347)) (node (node (lf 113810124972175) (lf 1597475) (lf 113810124972175) (lf 113810124972175)) (lf 11879702695) (lf 14027448519) (lf 16980599003)) (node (node (lf 101715094462601) (lf 15033983072) (lf 101715094462601) (lf 101715094462601)) (lf 12416508055) (lf 14698569883) (lf 3277077)) (node (lf 53330676293661) (lf 9298023808194401632412) (lf 128108474179749) (lf 3293515))) (node (node (node (lf 40133852209157) (lf 10201096216) (lf 40133852209157) (lf 40133852209157)) (lf 97318121808009) (lf 114912455614601) (lf 139104127590573)) (node (node (lf 6493974569610265067656) (lf 16107462768) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695672361) (lf 62128917192781) (lf 16980353213)) (node (node (lf 120407194820755) (lf 15772221512) (lf 120407194820755) (lf 120407194820755)) (lf 16711622809) (lf 15101305037) (lf 3309861)) (node (lf 123705863938201) (lf 12819325087) (lf 1044962122311188646) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (lf 55528894308389) (lf 1614019) (lf 66527500509225)) (node (node (lf 110512261177481) (lf 123155772080156) (lf 110512261177481) (lf 110512261177481)) (lf 1053944579064430754) (lf 1679437) (lf 62129722695729)) (node (node (lf 10182728842672787832836) (lf 12080144436) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132503030800529) (lf 132506252353681) (lf 16980582641)) (node (node (lf 86441664234464075638292494) (lf 15772450916) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 68723839311931) (lf 123710025097375) (lf 3473717))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (lf 6641602578041397330052) (lf 125907840311429) (lf 136905372803241)) (node (node (lf 112710479093893) (lf 125354929586206) (lf 112710479093893) (lf 112710479093893)) (lf 15906218149) (lf 15906611405) (lf 1859795)) (node (node (lf 10671546503) (lf 123158187999296) (lf 10671546503) (lf 10671546503)) (lf 169328347742228) (lf 6376054855) (lf 3416479)) (node (node (lf 35736342749213) (lf 138554572243056) (lf 35736342749213) (lf 35736342749213)) (lf 139100906021045) (lf 15101305041) (lf 3227975))) (node (node (node (lf 13355835527) (lf 126453501706256) (lf 13355835527) (lf 13355835527)) (lf 8486285992611741450374) (lf 1646665) (lf 62129722662989)) (node (node (lf 927837190414786694) (lf 13423108168) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226791) (lf 14966972615) (lf 16846119099)) (node (node (lf 101165338640520) (lf 15436636262) (lf 101165338640520) (lf 101165338640520)) (lf 101167016493206) (lf 68725987057755) (lf 3408153)) (node (lf 53330676293649) (lf 35738356146207) (lf 1044961022799544484) (lf 3342673))) (node (node (node (lf 40134926082057) (lf 123155503644696) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123428) (lf 8560226109437932765320) (lf 8855504637150434525356)) (node (node (lf 7674638256168252850312) (lf 16912769148) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446953) (lf 62127843385361) (lf 2056415)) (node (node (lf 981886983952621714) (lf 15033172054) (lf 981886983952621714) (lf 981886983952621714)) (lf 136902151184553) (lf 16980353229) (lf 3408169)) (node (lf 123705863905425) (lf 12819226783) (lf 62129454243941) (lf 3539297)))) (node (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (lf 88255274378863047984037892) (lf 1613893) (lf 128108608659625)) (node (node (lf 7379454317793767399558) (lf 131951865233436) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 3288702989) (lf 5436448781) (lf 13577312605488510795824)) (node (node (lf 47830433718291) (lf 123157382692916) (lf 47830433718291) (lf 47830433718291)) (lf 8855301943827497287824) (lf 8855446076609906966672) (lf 16712081601)) (node (node (lf 122606352326807) (lf 15435915366) (lf 122606352326807) (lf 122606352326807)) (lf 35738221977629) (lf 1008928926708908190) (lf 3211583))) (node (node (node (lf 1543577607) (lf 83572547584016) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 47834058006599) (lf 9150666052579048063144)) (node (node (lf 918828892453707908) (lf 136350046027806) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488437388) (lf 1695823) (lf 991335)) (node (node (lf 18143619751945) (lf 15772155968) (lf 18143619751945) (lf 18143619751945)) (lf 103366442524850) (lf 1540282755446259734) (lf 3547567)) (node (lf 53328528793625) (lf 139101174472885) (lf 15504023779) (lf 3424585))) (node (node (node (lf 7305658333200028598407) (lf 138548129792016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10920688686960707141640) (lf 57729259986953) (lf 68726792429613)) (node (node (lf 44532435656713) (lf 15033720928) (lf 44532435656713) (lf 44532435656713)) (lf 16040452239) (lf 16040714383) (lf 208915598770236)) (node (node (lf 32437673631771) (lf 16644595832) (lf 32437673631771) (lf 32437673631771)) (lf 12416622761) (lf 53332555702301) (lf 3522841)) (node (lf 123705863954589) (lf 12953575599) (lf 61029808136231) (lf 3539287))) (node (node (node (lf 110510650499207) (lf 131951596797976) (lf 110510650499207) (lf 110510650499207)) (lf 8560118009301034107016) (lf 745549) (lf 62129856897071)) (node (node (lf 1812111379) (lf 13087604776) (lf 1812111379) (lf 1812111379)) (lf 106114751783081) (lf 132505178595529) (lf 1827007)) (node (node (lf 85837127663781805736280076) (lf 1925206) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1531963) (lf 1826911) (lf 3522857)) (node (lf 8265006124671490523280) (lf 11806208975238779502624) (lf 62129454243881) (lf 3178861))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3285391) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368227) (lf 106115557105825) (lf 62129454227497)) (node (node (lf 92918464454789) (lf 92369446043676) (lf 92918464454789) (lf 92918464454789)) (lf 1417379) (lf 1794253) (lf 16175194319)) (node (node (lf 15944596496403) (lf 126455112319016) (lf 15944596496403) (lf 15944596496403)) (lf 106114751766697) (lf 132505178579145) (lf 2072769)) (node (node (lf 846764701413228684) (lf 126458870415456) (lf 846764701413228684) (lf 846764701413228684)) (lf 12819325083) (lf 53332689936415) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (lf 99517145063557) (lf 13758963909) (lf 136904835915945)) (node (node (lf 86321394720901) (lf 92369580261406) (lf 86321394720901) (lf 86321394720901)) (lf 90673421238059478307602444) (lf 14027432133) (lf 16175194289)) (node (node (lf 10256777031044682629126) (lf 131953475846196) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1532083) (lf 14698569875) (lf 3227907)) (node (node (lf 7010483411371519295630) (lf 16107044971) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723570810925) (lf 1585320401457348640) (lf 3440961))) (node (node (node (lf 4765048839) (lf 98965710602256) (lf 4765048839) (lf 4765048839)) (lf 127005338443943) (lf 98531217821735768159698950) (lf 909419)) (node (node (lf 87420906365063) (lf 12080930868) (lf 87420906365063) (lf 87420906365063)) (lf 7449468967) (lf 6375989319) (lf 16712016057)) (node (node (lf 1261025489527668744) (lf 704579) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12416606375) (lf 14832853203) (lf 3457297)) (node (lf 53328528777241) (lf 139100905906333) (lf 1603340847951945764) (lf 3195211))) (node (node (node (lf 40134925950983) (lf 92369177608216) (lf 40134925950983) (lf 40134925950983)) (lf 10920940892388331913224) (lf 114912455614661) (lf 132507057823917)) (node (node (lf 114908697059465) (lf 1925155) (lf 114908697059465) (lf 114908697059465)) (lf 35737416622097) (lf 62128917192783) (lf 16980599005)) (node (node (lf 102814874558611) (lf 125357748158536) (lf 102814874558611) (lf 102814874558611)) (lf 16711688377) (lf 123709890977949) (lf 3522847)) (node (lf 123705863954577) (lf 12953575583) (lf 131407143297191) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (lf 29140078370853) (lf 7121298999747529801888) (lf 66528037642313)) (node (node (lf 110512261111941) (lf 13087506460) (lf 110512261111941) (lf 110512261111941)) (lf 1532079) (lf 1794243) (lf 16040714415)) (node (node (lf 29139004497941) (lf 136350717116456) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833297) (lf 132506252353737) (lf 1974497)) (node (node (lf 990895282651873420) (lf 138553498501216) (lf 990895282651873420) (lf 990895282651873420)) (lf 1548349) (lf 15101321435) (lf 3375413))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (lf 125906229502117) (lf 125907571875973) (lf 136904835899561)) (node (node (lf 112710479126669) (lf 109961766567966) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 14832738501) (lf 2056419)) (node (node (lf 10671562903) (lf 13087801408) (lf 10671562903) (lf 10671562903)) (lf 33538661720085) (lf 1720516) (lf 3318163)) (node (node (lf 8191210140627843072142) (lf 16912449643) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115557187765) (lf 15101321437) (lf 3547567))) (node (node (node (lf 13355786375) (lf 9664380944) (lf 13355786375) (lf 13355786375)) (lf 11745419399) (lf 127007486173319) (lf 2056427)) (node (node (lf 96217938911367) (lf 1335363) (lf 96217938911367) (lf 96217938911367)) (lf 12819243183) (lf 14966989007) (lf 16980598971)) (node (node (lf 828750302635278472) (lf 15301640259) (lf 828750302635278472) (lf 828750302635278472)) (lf 12819161239) (lf 16846119067) (lf 3293461)) (node (lf 35736342700049) (lf 9298023808193998979228) (lf 130307497435301) (lf 3342667))) (node (node (node (lf 22541666230281) (lf 13087473688) (lf 22541666230281) (lf 22541666230281)) (lf 128105521160357) (lf 128107132035209) (lf 130307497500845)) (node (node (lf 7674566190327676371080) (lf 16643981347) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416605713) (lf 53331750395921) (lf 139104127525053)) (node (node (lf 120409073901723) (lf 131954818023496) (lf 120409073901723) (lf 120409073901723)) (lf 106115288703129) (lf 16980386013) (lf 3227943)) (node (lf 106113677893777) (lf 12819226783) (lf 1071984270166769830) (lf 3473761)))) (node (node (node (node (lf 1335443) (lf 3539313) (lf 1335443) (lf 1335443)) (lf 55528088969221) (lf 1630403) (lf 132506789404901)) (node (node (lf 110512261243017) (lf 125354795368476) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 5436448837) (lf 62129722499121)) (node (node (lf 10182836931262867980292) (lf 13087703092) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 132504104607889) (lf 8855446076609906966728) (lf 16980582625)) (node (node (lf 86441664369572614550798358) (lf 131956697071716) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860085) (lf 15101321375) (lf 3506485))) (node (node (node (lf 882795696314450053) (lf 3506557) (lf 882795696314450053) (lf 882795696314450053)) (lf 8412490009117514285188) (lf 15369543813) (lf 132506789159081)) (node (node (lf 112711552835717) (lf 126454441230366) (lf 112711552835717) (lf 112711552835717)) (lf 12684992653) (lf 14832738445) (lf 1859763)) (node (node (lf 711652314142883974) (lf 125357211287616) (lf 711652314142883974) (lf 711652314142883974)) (lf 1387141674136010772) (lf 52232641372183) (lf 3449251)) (node (node (lf 53328528793629) (lf 138555109113976) (lf 53328528793629) (lf 53328528793629)) (lf 139100906021021) (lf 123709890896033) (lf 3342663))) (node (node (node (lf 11208417415) (lf 15771762704) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 44535120453701) (lf 68727060930637)) (node (node (lf 927837191354310790) (lf 704547) (lf 927837191354310790) (lf 927837191354310790)) (lf 11745419407) (lf 16040714439) (lf 2072701)) (node (node (lf 828750302635278472) (lf 16107044931) (lf 828750302635278472) (lf 828750302635278472)) (lf 104465954029718) (lf 53332555816989) (lf 3424537)) (node (lf 88521357631641) (lf 1432179320012783646) (lf 1062975421309026468) (lf 3359063))) (node (node (node (lf 79791760605864921497911300) (lf 125354526933016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560081976655523119240) (lf 1044945627757707400) (lf 9298240007368015970476)) (node (node (lf 7674638256168252833928) (lf 98967321215016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695639569) (lf 62128917192721) (lf 2056383)) (node (node (lf 1286173) (lf 15301640278) (lf 1286173) (lf 1286173)) (lf 136902151184537) (lf 14832738461) (lf 3424553)) (node (lf 123708011454617) (lf 1581121) (lf 57731273498697) (lf 3391845)))) (node (node (node (node (lf 1409359877) (lf 3424633) (lf 1409359877) (lf 1409359877)) (lf 88255274414894044026257412) (lf 55530505183301) (lf 136905372803303)) (node (node (lf 7379454317793767399556) (lf 136349911810076) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 7315267629) (lf 6241755205) (lf 13577312605488242360368)) (node (node (lf 17044108140551) (lf 125356405981236) (lf 17044108140551) (lf 17044108140551)) (lf 8855301943827363070096) (lf 8855446076609906933904) (lf 16175079617)) (node (node (lf 87421577519247) (lf 15772467302) (lf 87421577519247) (lf 87421577519247)) (lf 68723839311925) (lf 1843297) (lf 3277119))) (node (node (node (lf 2617319431) (lf 85771570872336) (lf 2617319431) (lf 2617319431)) (lf 56628003282983) (lf 56630151028807) (lf 8855486620552901755048)) (node (node (lf 1171471) (lf 138549069316126) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 5436465223) (lf 991319)) (node (node (lf 10330320810210796666888) (lf 131954281152576) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101167217918116) (lf 6376104027) (lf 3383707)) (node (lf 35736342749201) (lf 106115557073053) (lf 8634112179769926238370) (lf 3457353))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 10920940892388331929636) (lf 12101532530700077023300) (lf 110016382146554406048989228)) (node (node (lf 44533509398537) (lf 15301640227) (lf 44533509398537) (lf 44533509398537)) (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 208915598639164)) (node (node (lf 50029859676187) (lf 16912449603) (lf 50029859676187) (lf 50029859676187)) (lf 12416622745) (lf 68725987057693) (lf 3490077)) (node (lf 88521357598865) (lf 12953575583) (lf 131407277777095) (lf 3359067))) (node (node (node (lf 92919001325703) (lf 136349643374616) (lf 92919001325703) (lf 92919001325703)) (lf 385069) (lf 745551) (lf 13503516619794991923246)) (node (node (lf 10403111059) (lf 109962437656616) (lf 10403111059) (lf 10403111059)) (lf 97318524493969) (lf 114912858284177) (lf 137454927200446)) (node (node (lf 85837127663781805736230924) (lf 16107044950) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 4228358203) (lf 53332690034775) (lf 3162411)) (node (lf 1335331) (lf 1441187619047604256) (lf 66527500754985) (lf 3309933))))) (node (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (lf 1466531) (lf 12953559201) (lf 66527500738633)) (node (node (lf 110510650499205) (lf 98966515908636) (lf 110510650499205) (lf 110510650499205)) (lf 1532077) (lf 1925325) (lf 16040911055)) (node (node (lf 29138736029715) (lf 11275165736) (lf 29138736029715) (lf 29138736029715)) (lf 97318390276241) (lf 114912724066449) (lf 2040049)) (node (node (lf 990879889489084556) (lf 15772418144) (lf 990879889489084556) (lf 990879889489084556)) (lf 12550824091) (lf 52232909938719) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (lf 125906229469349) (lf 125907840344261) (lf 128108608430249)) (node (node (lf 95117487743109) (lf 98966650126366) (lf 95117487743109) (lf 95117487743109)) (lf 11879686309) (lf 14832771277) (lf 16175145169)) (node (node (lf 87421443301523) (lf 136351522422836) (lf 87421443301523) (lf 87421443301523)) (lf 1466515) (lf 14832787653) (lf 3252619)) (node (node (lf 8191075032088930599054) (lf 16108052592) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 68723570810909) (lf 12986944728738600452128) (lf 3473729))) (node (node (node (lf 9597689991) (lf 105562780467216) (lf 9597689991) (lf 9597689991)) (lf 11342766215) (lf 127007486189767) (lf 1941739)) (node (node (lf 113809185431687) (lf 12885426211) (lf 113809185431687) (lf 113809185431687)) (lf 7449600047) (lf 7449731143) (lf 16712007864)) (node (node (lf 88520954929289) (lf 1597526) (lf 88520954929289) (lf 88520954929289)) (lf 12819308711) (lf 16846135515) (lf 3522833)) (node (lf 35736342732817) (lf 9298023808194401697964) (lf 1603338648727093284) (lf 3244363))) (node (node (node (lf 13745036271621) (lf 98966247473176) (lf 13745036271621) (lf 13745036271621)) (lf 92919941079177) (lf 110514274869385) (lf 132507057627309)) (node (node (lf 114910844559501) (lf 1925283) (lf 114910844559501) (lf 114910844559501)) (lf 62126769446959) (lf 53331750395977) (lf 139105067180221)) (node (node (lf 120409073885339) (lf 126457259802696) (lf 120409073885339) (lf 120409073885339)) (lf 12416524441) (lf 16980353243) (lf 3178789)) (node (lf 88521223381137) (lf 12819325087) (lf 1071984270166999238) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (lf 55528357437477) (lf 565315) (lf 66528037642281)) (node (node (lf 92919001391241) (lf 109961632350236) (lf 92919001391241) (lf 92919001391241)) (lf 1925295) (lf 1925339) (lf 8855513644349823500462)) (node (node (lf 29138736029701) (lf 138549740404776) (lf 29138736029701) (lf 29138736029701)) (lf 106114751733905) (lf 123709085524113) (lf 1974465)) (node (node (lf 990895282853224588) (lf 126459138850916) (lf 990895282853224588) (lf 990895282853224588)) (lf 35738222026805) (lf 123710025195679) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (lf 125905692565637) (lf 15369609413) (lf 128108474212521)) (node (node (lf 112711552868493) (lf 10603905054) (lf 112711552868493) (lf 112711552868493)) (lf 12684992677) (lf 15906480325) (lf 2056403)) (node (node (lf 10268893319) (lf 109964048269376) (lf 10268893319) (lf 10268893319)) (lf 169328817643556) (lf 14765670596) (lf 3326211)) (node (node (lf 8191210140077751713934) (lf 16913358972) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115557187741) (lf 15101321425) (lf 3178821))) (node (node (node (lf 10134610055) (lf 123154966773776) (lf 10134610055) (lf 10134610055)) (lf 15503581351) (lf 927851487757353094) (lf 1941613)) (node (node (lf 113810124955783) (lf 1597603) (lf 113810124955783) (lf 113810124955783)) (lf 11879702671) (lf 16040730831) (lf 2056411)) (node (node (lf 87971199107208) (lf 15302418532) (lf 87971199107208) (lf 87971199107208)) (lf 104465954128038) (lf 9224371956933029675162) (lf 3293463)) (node (lf 53328528744465) (lf 1564735) (lf 1062977070778040516) (lf 3178833))) (node (node (node (lf 40133852274697) (lf 109961363914776) (lf 40133852274697) (lf 40133852274697)) (lf 128104447385737) (lf 1044949476249747652) (lf 139104127393965)) (node (node (lf 7674638247921714299016) (lf 16644333688) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446957) (lf 62128917192777) (lf 1139548160517701820)) (node (node (lf 981886983952629915) (lf 136352864600136) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614280857) (lf 15101304989) (lf 3309863)) (node (lf 123705863938193) (lf 1564847) (lf 1071983720075411622) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 55528894341157) (lf 1728707) (lf 136904835916005)) (node (node (lf 7379454313395251101828) (lf 126454307012636) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288703013) (lf 6241787981) (lf 13577312605488510992464)) (node (node (lf 1237015) (lf 109963242962996) (lf 1237015) (lf 1237015)) (lf 8855301943827497320616) (lf 8265082710607389065360) (lf 16980582593)) (node (node (lf 88521357615255) (lf 136354743648356) (lf 88521357615255) (lf 88521357615255)) (lf 68723570860061) (lf 14967070879) (lf 3522869))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (lf 8412526037914533249156) (lf 8412634141899923931268) (lf 136904835670185)) (node (node (lf 112711552966797) (lf 15771877406) (lf 112711552966797) (lf 112711552966797)) (lf 15906349229) (lf 15906480269) (lf 1728691)) (node (node (lf 1253401) (lf 126456722931776) (lf 1253401) (lf 1253401)) (lf 103916265447589) (lf 6376054807) (lf 3482023)) (node (lf 18144022437905) (lf 106115557138605) (lf 15101304993) (lf 3375433))) (node (node (node (lf 13355901063) (lf 131951059927056) (lf 13355901063) (lf 13355901063)) (lf 26940786647049) (lf 57729259987013) (lf 68727060930605)) (node (node (lf 26939175837705) (lf 1335382) (lf 26939175837705) (lf 26939175837705)) (lf 16040452263) (lf 13893165199) (lf 68726792364093)) (node (node (lf 101165808427144) (lf 16107724912) (lf 101165808427144) (lf 101165808427144)) (lf 104465551376534) (lf 68725718605853) (lf 3473689)) (node (lf 88521357631633) (lf 106115691405471) (lf 1062977070777794724) (lf 3408215))) (node (node (node (lf 84122371432583) (lf 126454038577176) (lf 84122371432583) (lf 84122371432583)) (lf 8560118005452542083208) (lf 1044949476249747592) (lf 1957999)) (node (node (lf 1204243) (lf 105564391079976) (lf 1204243) (lf 1204243)) (lf 62126769446929) (lf 101553901283135817486237712) (lf 1958111)) (node (node (lf 51129237020685) (lf 15435874390) (lf 51129237020685) (lf 51129237020685)) (lf 136901614182553) (lf 16980353181) (lf 3457321)) (node (lf 8265006124671624773784) (lf 1441187619047702576) (lf 57731273498665) (lf 3424613)))) (node (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (lf 99517413531813) (lf 55530236715013) (lf 132506789404873)) (node (node (lf 1155085) (lf 138548935098396) (lf 1155085) (lf 1155085)) (lf 4094009381) (lf 7315497029) (lf 13577312604388730732592)) (node (node (lf 47830836387863) (lf 126455917625396) (lf 47830836387863) (lf 47830836387863)) (lf 1482931) (lf 8855446076609772716176) (lf 1135043461647171776)) (node (node (lf 122606218076311) (lf 131956831289446) (lf 122606218076311) (lf 122606218076311)) (lf 35738221912093) (lf 53332690051153) (lf 3350935))) (node (node (node (lf 4764803079) (lf 86871082516496) (lf 4764803079) (lf 4764803079)) (lf 10847144907794593103878) (lf 56630687899719) (lf 9150666052579047833768)) (node (node (lf 17043571204103) (lf 11274616867) (lf 17043571204103) (lf 17043571204103)) (lf 3288719399) (lf 6376005711) (lf 843863)) (node (node (lf 1261025489527685140) (lf 136352327729216) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 103366241173668) (lf 6241869851) (lf 3178761)) (node (lf 53328528793617) (lf 103915996946589) (lf 1876069) (lf 3490121))) (node (node (node (lf 13745036271623) (lf 86871619387416) (lf 13745036271623) (lf 13745036271623)) (lf 89464347790445215167578120) (lf 12101532526851584983048) (lf 110016824881924623630434348)) (node (node (lf 82209907429036952849072136) (lf 15302156388) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450033) (lf 1712209) (lf 1711436585126035516)) (node (node (lf 87421711769747) (lf 16913031292) (lf 87421711769747) (lf 87421711769747)) (lf 16711622837) (lf 12839366271999406604316) (lf 3522845)) (node (lf 106113677910169) (lf 1581247) (lf 131407277777063) (lf 3178845))) (node (node (node (lf 110511187370119) (lf 138548666662936) (lf 110511187370119) (lf 110511187370119)) (lf 876591) (lf 12175328519692063703106) (lf 16175194343)) (node (node (lf 14161207443) (lf 11274993704) (lf 14161207443) (lf 14161207443)) (lf 132503030849705) (lf 123709085573265) (lf 2072825)) (node (node (lf 121506840682651) (lf 16643981398) (lf 121506840682651) (lf 121506840682651)) (lf 12819341499) (lf 53332690034719) (lf 3195179)) (node (lf 303139) (lf 1441187618913386528) (lf 57731273269289) (lf 3342701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe6c37785771139 0x207c3f549b7871a 0xc7c1a849b98eaa 0xabc15881849377) (w 0xf641f18292937b 0xf8e41787f487b3 0x1f5429d47f59016 0x50c4dfc7510e7a)) (q (w 0x2e24e1c5831383 0x160c29d40b98962 0x271e1b6833a938b 0x20e43ea49c98772) (w 0x20b23dbc7b71397 0x273e3f489cd905e 0x274e2d289d18db2 0x34a4eac6590ab2))) (q (q (w 0x1ad42f449d785b6 0x276e290852a93b3 0x61c0c7838102e5 0x277e357852a93bb) (w 0x1abc4f0c42b0a59 0x27964e6880a93c7 0xcc24f3c6970db2 0xc940b849e9821a)) (q (w 0x47c4e249eb864e 0x24fc1bb88f693db 0xf5c1f0829293df 0x27c641787a287c3) (w 0x25021bac37513dd 0x1f124f9c70b0dfe 0xdc448649f59052 0x6921bac9ef06ea)))) (q (q (q (w 0x20e43f349ef87ca 0x27e640f879093ef 0x27ee4da8705127d 0xfc41aa49fd93e6) (w 0x28061f8835093ff 0x1f52501c62f0b9d 0x9242f549f793ee 0x1fbe3f887ee940b)) (q (w 0x28262d48a078f52 0x21f2505c9f10f1d 0xdd4432886906e6 0x27be0ef89ee86e7) (w 0xa4a506c21f0525 0x10942984a0f860a 0x154432786ee9423 0x285631b86c69427))) (q (q (w 0x1d72396c72d0e9d 0x10a448e47398e72 0x1e143f287ca8e9f 0xcea3aec28108fe) (w 0x87c1a04a178646 0xa0439887869433 0x286e19383508f0f 0x14aa50ec1d5029d)) (q (w 0x15d42484a1f8aee 0xc7c19d4a218ad2 0x289615382929447 0x62513c82f0f1d) (w 0x1e524adc8ef12b6 0x15d42984a298fe2 0xfa41494a2b884a 0x28be50583fe945b))))) (q (q (q (q (w 0x9da518c6b70a5d 0x2072519c203040a 0x53a40ec7a5103e 0x1e141404a3583d6) (w 0x28de1f881ac8f0b 0x22ae45188ab0031 0xd4a0bec55d02f9 0x258251cc205040e)) (q (w 0x27e44184a3b888e 0xe9c36e833113f3 0x14aa51ec10d0aba 0x207c4184a219442) (w 0x29064fc86dc947f 0x14b2521c213066a 0x28bc19a4a45895a 0x1b72523c21305e6))) (q (q (w 0x28ac2484a498aba 0xcc2510ca210a42 0x2440a74a4b9416 0x293e405869e949b) (w 0x219a528c5510db9 0x21d2529c36b06be 0x295632786510ba2 0x1dca4f8c9f11059)) (q (w 0xcbc12e878f105e 0x295e10982f30c0a 0x1e924fcc9f9065d 0x174a52cc775103e) (w 0x84c43a8a5b8852 0x129c2984a5d8416 0x2986212847914bf 0xe9c2ae8a41065d)))) (q (q (q (w 0x2982520c86714ba 0x9a6520886504d2 0x9a613486ff10fd 0x1b1a520c35f0d8d) (w 0xd1435c426984d2 0x9a424885210d9e 0x1b1c510885d1482 0x178c2f08415088e)) (q (w 0xd1c37e426990f2 0x1e3c19a4a5d8d8e 0x298e399820b14c3 0x1abc37f85790a55) (w 0x113c24584d314ba 0x5d402c859d082a 0x29962f082690bca 0x10545328481089d))) (q (q (w 0x2952532c26900b2 0x184412e869f0416 0x217a52ac4ef05e6 0x1c1c43d4a678382) (w 0x1ccc3b9880b14aa 0x21941ce86dd105a 0x21fc1b2836910d2 0x1abc29585510aee)) (q (w 0x9a443785e30476 0x217443385e10d8e 0x134c37e4a5594ca 0x16420a8347089e) (w 0x29a60b9818894cb 0x2992535c41b08b9 0x29542f086c70bca 0x9a62f08a4104d2)))))) (q (q (q (q (q (w 0x1fac52ac81f0f75 0x16a4536c46114cb 0x174c159867494df 0xf041494a718b9e) (w 0x1dd640f877494e7 0x29de12e8a75901a 0x168a539c3b314e5 0x1bd41a849d193a2)) (q (w 0x1ccc41686dc8deb 0x29ee4e786dc94f3 0x283419e4a7d8b56 0x29fe21a8a70941b) (w 0x1b6a540c39d065d 0x1f1a541c733105a 0xc7c19e4a85902e 0x2a2633485ce950f))) (q (q (w 0xa4a545c38d0675 0x1cba1dac3b5078a 0xc8c08143c58e62 0xf9c15782928e5f) (w 0xc7c4dd833d0676 0x2a3619286b88e63 0x1814547c21304b9 0x2a4e19282929523)) (q (w 0x16aa54ac9cf0b55 0x29ec2d24a9789de 0x22e44f6897c9533 0x27b44fb85a49537) (w 0x1b441494a9d8376 0x2a864f886da953f 0x270a551c39d07fe 0xb7c1ff49c3823e)))) (q (q (q (w 0x2a9e3f887be954b 0x98c2308aa98ef2 0x2aae179861109de 0x5143adc73b0eb5) (w 0xbcc3288aa2955b 0x2ac627a85a8955f 0x1c9639387250009 0x2654393c0731555)) (q (w 0x117a559c903126a 0x5840d44ab58c16 0x2594328896c956f 0x2aee03681429573) (w 0x1b6255ac0731569 0x2a4c1a8449f893e 0xce255ec205049e 0x1cec3bd4abf863e))) (q (q (w 0x2b0612282928ef7 0x1182561c6511215 0x1cc562c4ef0c22 0x62e0b0818a958f) (w 0x2afa3cbc73b0f2d 0xd7c5434ac9845a 0x2b3653285aa9597 0x1cc4888aab1249)) (q (w 0x2b3e277845c9557 0x26523c0c7810501 0x2b1422f8ad18c16 0x1f1c23f4ad380e6) (w 0x2b561d682928f8f 0x2b5e1df83b10525 0x283256cc9f10dc5 0x283632686b10706))))) (q (q (q (q (w 0x2b6e27780731215 0x2b6c4b682f311f9 0x203e408880e95bb 0x16ac34f8adf8fda) (w 0x13bc5668ac495c3 0x2b9637f899895c7 0x2b9e37f87071365 0x1b3c2cb81630a9d)) (q (w 0x1e3c417875295d3 0x2bb61f187b895d7 0x2594577c2f31521 0x2bc647e896d122e) (w 0x2b143e0877b04c1 0x23dc49e80730c22 0xf8c3b94af3925e 0x1a7c39d881495eb))) (q (q (w 0x57c0fd473b8f56 0x2be6157833a95ef 0x1d5c57dc8110f79 0x2afa57fc14515fb) (w 0x1e941fe4b0186be 0x1cc03788429607 0x1cc57f8ac4960b 0x2c1e1af89ba95ff)) (q (w 0x2222584c66b0ba1 0x12585c1d1038a 0xffa390c7230e42 0x2b5c19d47238f46) (w 0x2c3e18f835f161b 0x1dda588c0ff0d71 0x2c563ab8b139022 0xcea58bc1c50b49)))) (q (q (q (w 0x2a7258cc31f06be 0x193454f4a9d8b06 0xffc53c87a2953f 0x1b3c2cb86fc9637) (w 0x8141278b0e963b 0x84c2e98934961f 0x6ec4e14b1f8416 0x2c8e40f87549643)) (q (w 0x2c9e09f8b258f4a 0xd944984b2987fa 0x2cb603581449657 0x14aa597c21315e5) (w 0x1c9c4b04b318aa2 0x2cce498897d11fe 0x2cbe47b8b2f1221 0xcc259ac4ef12f9))) (q (q (w 0x1fa43c7c7330f1e 0x2ce62f08a40966f 0x50a59dc4350ba5 0x1cc1ff8b3d964a) (w 0x2d060398142967f 0x2d0e15b83830795 0x5125a2c3f10df9 0x182c1304b47821e)) (q (w 0x28842274b498426 0x622510c059082a 0x2cd451d4b4b82be 0x1d645148330966b) (w 0x16a25a6c13f1453 0x22b25a7c53b13ee 0x10e459a84ef153a 0x2bf657e8142966b))))))) (q (q (q (q (q (q (w 0x17845a8c3650d8d 0x2c7c21a801896a7 0x2cbc57980fd126a 0x111c26981ab035a) (w 0x22a451083f109ae 0x10540d881bb1616 0x16411d82050872 0x2ce413485e30bc2)) (q (w 0x2d5612488f71276 0x2bda5abc34b0d8d 0xae40d781ad01de 0xab445480190132) (w 0x2a7c4e18a7f0ba2 0x1bf403989350416 0x134c4978b2f15e6 0x120426b84cb088e))) (q (q (w 0x24ec2ce8439082a 0x1e4419a49c391ee 0x20c42128735163e 0x24ec36786dd0922) (w 0x1ccc58f8a608f23 0x169424887e9084a 0x1e4437e857b0b2e 0x15741d38a9d1152)) (q (w 0x28842278889021a 0x2d5c36383471386 0x1054498870716aa 0x16411d82050872) (w 0x9a42f185e50bc2 0x24ec1278b390dfe 0x1e461248b5311ee 0x17843c88b511281)))) (q (q (q (w 0x10d429847918dfe 0x25c43938ae69387 0x1e4411d8439088e 0x1bfc124890f04d2) (w 0x1e8c5318a5a8e4f 0xbcc52383ff1332 0x227c1cd810d15ce 0x10543938a21089e)) (q (w 0x7442f185e100b2 0x243c4d782690f22 0x14b2393c6ff0492 0x1242530c6af084a) (w 0x10542278a610d9e 0x1bd2530c64d00b2 0x180c48546f58d62 0x2bc45698ab308ba))) (q (q (w 0x6344404a6387ea 0xac4157813101fa 0x2a7621a85d10032 0x27b429d859f14c6) (w 0xb7c3558b33153e 0x1e943bb87bd07fe 0x1cf439a87370faa 0x10543a887550eae)) (q (w 0x45c0e883f50872 0x1abc2a8852f0836 0x63456d888e8e6b 0xabc2c180fd169e) (w 0x174454e80190562 0x45c21c8415086a 0x2acc0398ac28e6f 0x2ccc54f87371572))))) (q (q (q (q (w 0x1abc297864f0872 0x193c39a81430e0e 0xfd436e86db0aa2 0x229239ac11703a2) (w 0x2cca39bc8ad00e6 0xfd439b89ed0e0e 0x1d5656d8af08e6f 0x106c21a870714c6)) (q (w 0x1c1c53f87548eef 0x1ddc29785510b56 0x50c39b81310032 0x1d4c3b987b90fd2) (w 0x20b439e87330faa 0x105408b87351056 0x19341ce81d10872 0x2cd454d47358d5e))) (q (q (w 0x6b239bc4470872 0x1c1c39b81af02fe 0x1ccc3ea87e90b56 0x1b74415882d0e7a) (w 0xd1c29585510af2 0x132c22387350dea 0x2984240848b09ae 0x8142ce86af0de6)) (q (w 0x17942f080590476 0x92459c86ff0bc6 0xe7413481d1049e 0x1b1a0bfc7910e4e) (w 0x2b740a24347868e 0x1c1c37e817f021a 0x74422384d30bca 0xffc2d583cf04d2)))) (q (q (q (w 0x1e8c3a987e907f2 0x1c9c1ce826903a2 0x1bce393839d14f2 0x1bd629183270d71) (w 0x1bcc2ae817f14b9 0x134c2f285e10e4e 0x1cce0af81028de7 0x2aaa39ac523064e)) (q (w 0x1bcc48b88f50e0e 0x9a421c823b07ea 0x2442379c4471672 0x2ce437987910e16) (w 0x1cde1f586fc8de7 0x1fca379c2490de5 0x1054227473d955a 0x1dde02c86f30eab))) (q (q (w 0x24943dec2f31635 0x221c2ae83a30e0e 0x23d44888a2103a2 0x1bcc59c82691246) (w 0x1784363836506d2 0x20b63ca83308fab 0x29763ea8a3d04d1 0x1c1c58d82f31135)) (q (w 0x298e2a8853094c3 0x1bd400c842b14c2 0x288452e817f110a 0xda42f18415040a) (w 0x1e441ce826903a2 0x1ddc36380590de6 0x269a0bfc7d50bc2 0x298c3838b1b05e6)))))) (q (q (q (q (q (w 0x242437a80190856 0x7441ce817f0c9a 0x105410287d50f22 0xda402c82690bc6) (w 0x5fe2f087770d8e 0x2ce40bf87271251 0x2b428a417f8dfe 0x9a60f380eb01e6)) (q (w 0x2b12379ca070b55 0x20c07647278f6e 0x1e4608b814c8eef 0x17843dbc36b0d8d) (w 0x14520bfc17f0fab 0x297607980eb0956 0x55a530c3770d8d 0x194436c4a9b8362))) (q (q (w 0xe241c386b8953b 0x11fc4fa87e28713 0xb54075458b8b16 0x27d605287768fc7) (w 0x1bf21c0c381078d 0x1cda1e3c6d107d2 0xb5406947378da2 0x2ab617b83fa9557)) (q (w 0x295a559c2f107fd 0xdbc3634a57873a 0x2b0e1db8ad49573 0xf1c569c2af0795) (w 0x17945878acb1632 0xa1c1e64ad58e16 0x20c436d43c98792 0x174c25785d0879b)))) (q (q (q (w 0x2b7620d853095b7 0x260a578ca7504c5 0x2b5448d8a5714e2 0x26344c385e30bc2) (w 0x106c26984810dfe 0x1de43f887bf08be 0x24cc179807304c6 0x1c1c4c486110e16)) (q (w 0x1f54439844712c6 0x1c240bf823b0872 0x173c213844e8ef3 0xa4c36784910cda) (w 0x105410283c70dfa 0x17942f185e100b2 0x1de40bf8709130e 0xac23c43c7849e))) (q (q (w 0x173c254866d0466 0x165c24884270ba6 0x25cc227811f1162 0x178402c8415040a) (w 0x21cc12a89870bc6 0x260c1e387790faa 0x1bfc4c6891b14ae 0x1c1c4c4870b1266)) (q (w 0xd1c0bf87090476 0xd1e2f08a410bc2 0x4341e3ca211125 0xffa227c17f130e) (w 0x70c1e345e3964e 0x261c1ce844f0bc6 0x262417986ff131a 0x21cc38589330e0e))))) (q (q (q (q (w 0x1de40bf87090faa 0x290448d4347868e 0x5fc38485e1068e 0xe8c0e183fe868f) (w 0xd1c1248900878f 0xd421a3c17f0e12 0x352227c36b025a 0x2c540a245e585aa)) (q (w 0x1de6039861104c6 0x18443dfc07304c5 0x288627984608fab 0x3ca56ac0d10355) (w 0x5743ae4af38192 0x16ec2f5415b82b6 0x4d2587c61715ef 0x63a58fc009000e))) (q (q (w 0x1a241494b278156 0x28fe51f87f6965f 0xa4a599c52102e1 0x1b1a1d7c3af077a) (w 0x1641a94b358c56 0xac40c74b3980ae 0x2d562dd85e896a7 0x20325abc6230d8d)) (q (w 0x12c0aa4b59903e 0x55c015833c96b7 0x2d7e3fa869896bb 0x94a3fbc81f0fed) (w 0xd4410282cb025e 0x22c0ab481f869e 0x2d8e32886da96c3 0x1b825b2c4390bdd)))) (q (q (q (w 0xb429646e1947e 0x2da6016853096cf 0x2b4a5b5c6170d8d 0x2b4e19e833b06fe) (w 0x118c34f8b590f75 0xd3a3ddc07109e6 0x5841c54b59849e 0x2dbe1ef834e96db)) (q (w 0x2d6a5b8c1610311 0xb345124b5b80aa 0x289602685ea859b 0x279636c89e50d3d) (w 0x17521e2c3c50009 0x1c42314b73855a 0x2dde128835296eb 0x3ca5bcc0c90359))) (q (q (w 0xfbc5164b7b818a 0x2df614683ca945b 0xd3a5bfc2310679 0xb4c1a942d785ae) (w 0xcf2169c31f1376 0x19dc37e4af995f2 0xbcc17888569703 0x2e163288aa09707)) (q (w 0x1a7a3d5c7ad0f55 0x28b44dd4b8789e6 0x2e2e017818e9713 0x13725c6c3df1375) (w 0x1541a74b8f8196 0x80c103833c9723 0x2e562dd85e69727 0xfee3288ad907f5)))))))) (q (q (q (q (q (q (q (w 0x2e5e42382f51279 0x5423b2c7ad0ec9 0x20741fe4b99825a 0x25c41d1888e9737) (w 0x11fc54287b0973b 0x184c307896c950b 0xc7c0968a00973f 0xbc15882349743)) (q (w 0x275e26d89d69747 0x179205cc0310171 0x14455545e580a2 0x2e8e1018ba29557) (w 0x1a3a228c41508a1 0x10642de468f8c92 0x10de20984368b7b 0x19ca129c20504a5))) (q (q (w 0x191c33a46738c8e 0x19c632386708ceb 0x8ca11ac2030469 0x80c11b42338406) (w 0x8e61018238846f 0x2e32373c6e71685 0xd745d04b4386b2 0xb3610182cc971b)) (q (w 0x197232fc6430cbd 0x80411f465d8c86 0x108e2078422847f 0x110a222c4110889) (w 0x103c21044438822 0x19f6322867c8843 0x87210dc1ff0435 0x79c4fa421d83fe)))) (q (q (q (w 0x2e861b48a1493eb 0x1cc23ddc2f50f75 0x1cac002473185a6 0x1639480048e57) (w 0xa02394c77d0501 0x1e0c140477d8efe 0xa963c482a48503 0x11fa3bfc7c308fd)) (q (w 0x1f2423f47838f8a 0x1f0e3e5847e8f13 0x150223fc7cd08fd 0x20e43b045418fba) (w 0x150641c85408ec3 0x1d12152c82f0549 0x1fc43ac47459022 0x1d7e3d6875e8eb3))) (q (q (w 0x20023a3c7ad0e8d 0x209c39447ad904e 0x1dfe413877e8e53 0x1e0a3bec8290ef9) (w 0x205c3b447839052 0x1db640b876c8ed3 0x1eca3d8c8170f61 0x201400247b3902e)) (q (w 0xa064028280800b 0x1d023c4c8050f11 0x1f943a647418fca 0x1f163f287d08e9b) (w 0x1f0a395c7e50e55 0x1e7c3b847c38fca 0x1d0e3cf87428ee3 0x62244c4890031))))) (q (q (q (q (w 0x104c00c4417882e 0x1e7e46580188827 0x6220ac4150031 0x120c00c44198832) (w 0x123624680188907 0x623e4c8fb0031 0x24b400c47cb929e 0x1f464af80188f9b)) (q (w 0x623eec9570031 0x254c00c47e5928e 0x200643680188fe3 0x62402c94b0031) (w 0x212400c4811922a 0x664468018902f 0x124200bc0170921 0x342484827919e))) (q (q (w 0x4e0098490801b 0x16f2248c8e7104d 0x7f43cf45bd8412 0x106610484188f3f) (w 0x1f2a3e4c8c10f91 0x23243e647cb91be 0x1f4647987d08f9b 0x1f923eec8eb0fb9)) (q (w 0x238c3f847e591ae 0x200643188008fe3 0x2042402c8db1009 0x210440b4811918a) (w 0x664418018902f 0x1eea413cabd06a9 0x84c19947bb8c22 0x4bc09487cc9053)))) (q (q (q (w 0x20e610985c8905f 0x227a420c213065d 0x2592424c39b073a 0x11e2436c6130c12) (w 0x220e28686290852 0xcf457c802b0469 0x232e5138840911b 0x34009801712b5)) (q (w 0xf8c2e248cf9356 0x1434216847891cf 0x4a420948fb8c52 0x4a44ad4915825e) (w 0x27e436d492d825e 0x4a4a3c2130ca2 0xcea4a5c58d0b22 0x1ac43688af90796))) (q (q (w 0x254e5168350929f 0x2e1a4abc81d07f1 0x247a4afc2f70ca2 0x1f0a4fcc917087e) (w 0x11d255ec5890b0e 0x4a40978915082a 0xc7c112833c970f 0xe741d18886974b)) (q (w 0x19fc31089d8974f 0x2eae20d85c29753 0x202c5d6c9cd16c5 0x20425d8c95f175f) (w 0x1a7a5d9c12f0252 0x1b427a826514ea 0x193c4db4a7585ea 0x28be517832e976b)))))) (q (q (q (q (q (w 0x2a5a5dbc1d1155d 0x2e141ff4bb983a2 0x2e8c0c74bbb85e6 0x13bc2314bbd8682) (w 0x2b365668462977f 0xa4a5e0c1d11775 0x11fa5e1c30b0602 0x1bba5e2c4e509d6)) (q (w 0xcfc3398bc78d62 0x63c5d180ab015a 0x2f2e32986969793 0x1a7a5e6c10b0289) (w 0x1692509c5ab1426 0xf542aa8bcf8afe 0x2f143cc879b0756 0xdf43c387290efa))) (q (q (w 0xc861908b6c8757 0x1a623bec2f307fd 0x9723ccc6430c8a 0x20523cdc20103fe) (w 0xf744574bd18eb6 0x2f4e0d881bb081a 0x2f563078605132d 0xcfa5ebc359157d)) (q (w 0x15dc5e44bd98416 0x7140e7884d1122 0x2f2634882550362 0x1082002c0050e95) (w 0x1d2e2e185c5042a 0x2f6e18f83590675 0x82c5eec31f067d 0x2f86161825d17bf)))) (q (q (q (w 0x9725f1c44908e1 0x17125ecc2c317b2 0x2f641d582a3053e 0xff41ff86c91426) (w 0xc7c51183591262 0x1e6c3cc894512ea 0x1dec1f187ef101e 0x206c41188210f56)) (q (w 0xcac5e486c3104a 0xa7e4bf86d517aa 0x1f32151c1050e55 0xeae0068013002e) (w 0x118c13285c10d3d 0x24c23cdc07309de 0x1b0c41287ab07fe 0xf0c585838d17aa))) (q (q (w 0xa7e4bf829f0776 0x2c2e052808701e9 0x3d25bdc07b16f5 0x294043800d09fa) (w 0x2f661ac83509793 0x16aa5e9c35917a5 0x1c144984be589d6 0xa7e14f82f317cf)) (q (w 0x1d2e3e387b10e95 0x25344ae86510b85 0x1b6c4d64be9881e 0xf7c2064beb8c86) (w 0x2eae5d5852e97db 0x13ac36c85530e95 0x19443cd869f09ca 0x2a9c40d89cd07c6))))) (q (q (q (q (w 0x1e64412877b1046 0x1d2e3618821101e 0xcfc5f7c6b70a55 0xee40f6818f1746) (w 0x1b642a8855d1122 0xbd4179884d1262 0x1d2c4ba865104aa 0x27345f489751302)) (q (w 0x2f54361881b07c6 0x82c2e2429f853e 0x2c2c5bd895a8e97 0xa7e14f897e96f7) (w 0x2fa627b877f0f9d 0x2ad232fc29d0cbd 0x1bf255ac411081e 0x190c36c4bf18d92))) (q (q (w 0xa6614c86e297e7 0x4925fac3930db9 0x196436c40018002 0xe8c000811497ef) (w 0x1d7407c857f0dba 0x1cc55a81450286 0x1d3439687c509ee 0x2a9c412875b0f0a)) (q (w 0x16ac5fb84bf17e6 0x27345fa88230fde 0x452000c6c31036 0x1d6c4124005800a) (w 0x11f423d84f6822b 0x127425085c888f7 0x1d3625085c288fb 0x1b0a08ac1150d85)))) (q (q (q (w 0x1cc23047c59042 0x2fde32185c4956b 0x11825ecc31f17b1 0x93c56b4bf989c2) (w 0x2ff607c800497f7 0xfe25ffc0330825 0x64a600c39307a2 0x8c13044c38986)) (q (w 0xa6614e82989807 0x301637e867f0e3d 0x301e10a806904c9 0x992604c115027d) (w 0x208a605c145162a 0x19fc2f64c0d954e 0x2f7e5ef8264981f 0x30463b983e30b8d))) (q (q (w 0x1b0a5ffc20317fd 0x2f7a609c3ff103a 0x24ec1d54bdf8ef6 0x30561e983fc8757) (w 0x209436e838d17bd 0x2f7e361881b139a 0x28c27b87430fa5 0x12b42bc40a38936)) (q (w 0x140407844f78a5a 0x155436e47d38196 0x1ffc23f8c130cbe 0x2f745fe83c5071a) (w 0x170c2e3820b042a 0x118c02184bd09ce 0xcac298841b08be 0xf8c4bc894511aa))))))) (q (q (q (q (q (q (w 0x208c553881b139a 0x3e430489310d86 0x25840398143028a 0x1b0c412875b053e) (w 0x2eaa32fc9750c12 0x95c2e247ff8d66 0x82c5fd8bdc84af 0x17a411d825704c2)) (q (w 0x19fc355864f0ffe 0x224446b897b0c3e 0xbc4426851105be 0x1aec4bb42579262) (w 0x20943bd82571757 0x1824361881b07c6 0x2fee33f85e884af 0x9744bb823b0c3e))) (q (q (w 0x2f743ff820b0d76 0x95c609838d0dae 0xf8c412877b0aba 0x182449886c31036) (w 0x1ffe380898084af 0xba4000425784ae 0x1fbc2d282f105c2 0x305e30486c31046)) (q (w 0xe840368be10001 0x304c1fe8bdf071a 0x1c044c08001982e 0x25f419582570b4a) (w 0x20943bd87ab11aa 0x24c436188230fde 0xba43c242578c12 0x93c2f44bdf85c2)))) (q (q (q (w 0xa7c12b46838d06 0x212bc65f12ea 0x1dec3d588d50656 0x208c3f785a5104a) (w 0x1ffc30489310d86 0x95c2a8829f12fa 0xee45ed400192ea 0x197e387897c84af)) (q (w 0x5c00680130fc9 0x197c0004be192f6 0xc545e94001853e 0x2244498884d0772) (w 0x40e281d1039e 0x118a000c29f12fa 0xc562d4829f94ca 0xf52532c1d716f5))) (q (q (w 0x296413143d58f3a 0x1ab437e479d87fa 0x29b653685aa96f7 0x2f4e59187a507f1) (w 0x118a60bcb250289 0x14a260cc75715f6 0x15cc4674c1b8d5e 0x307e51f85c2983b)) (q (w 0x233a610cb1304c9 0x25fa611c4fb0a0a 0x187436340018002 0x14b42568436984b) (w 0x30a60048c278a56 0x14042bc81d701d9 0x117a280c48b0196 0x157454c4c2b8836))))) (q (q (q (q (w 0x30be0068436985b 0x12b6295852d095a 0x17b2550caa107f1 0x169251dc6811476) (w 0x18445684c31940e 0x2c5658a814295a3 0x8ec08b8c3384c6 0x30d618f834f1376)) (q (w 0x1e6a61bc6510d3d 0x1e9c3ba8a55101e 0x135437e479b8f4a 0x30ee26585149873) (w 0x6660d0819901d9 0x16920d0c4ed0b55 0x1ac419e4c3d8aba 0x31064dc85a8987f))) (q (q (w 0xa7c2d14c43828a 0x31161f185c2853f 0x311e19f8ba30309 0x269c00b80130fb9) (w 0x2b6656c83fe9893 0x11da625c3a10cae 0x2c8c5814c4d80f6 0x16f632585bc9607)) (q (w 0x2627c0ad031d 0xf3c61a4c519482 0x25f4179879b07fa 0x1cc0e887070d8a) (w 0x24c44b08c510c16 0x2d623cdc00112ea 0x2a2c5dd4c3587da 0x744520863112fa)))) (q (q (q (w 0x1e6c4c0835f063e 0x1e6e00089751262 0x1c2c3cd86ff0001 0xa407840018002) (w 0xbb41ff402981e6 0x31462c285a88f37 0x179c1a3c3470bd1 0x31561ce86da98a7)) (q (w 0x315e02b84d30ea9 0x8d262cc7ef1045 0x1adc2964c5b8852 0x170a62ecb5d005a) (w 0x12c5124c5f8fee 0x31864e785a6944b 0x318e1a9804b02a5 0xe743288c1f0dc5))) (q (q (w 0x319662c85a8983f 0x1a7a633c08302ad 0x1fc20b4c6989ea 0xbdc27a8ae098d7) (w 0x774095815498db 0x1240ab4c6f80ee 0x10ac62d4c7182a2 0x2a5654a86e298b7)) (q (w 0x31ce19e8af90469 0x1bba63ac0ab01e9 0x18344854c778cd6 0x179c0bf85e898f3) (w 0x7042c185a882ff 0x31f6041814c98f7 0x31fe30b85bb0b9d 0xb2c0754c818c9e)))))) (q (q (q (q (q (w 0xb6416b4c838192 0x32161288b0e85af 0x2e4618f8b91160d 0x94a643c43f0a75) (w 0x8ec1aa4c8980aa 0x185c2dd817e9917 0x78c5e1840c991b 0x32462148528991f)) (q (w 0x1712564c3bf1591 0x67c0c34c938be6 0x273c371419f8336 0x273e2ac8655152e) (w 0xa661d0829907fd 0x251a64ac5bb0d71 0x7142d54c97873a 0x2ac60df8ab09933))) (q (q (w 0x14c264dc6bd1289 0x18345674c9d8856 0x179a567c40f0822 0x32863438c9f888e) (w 0x6b2651cc0d08bd 0x184c22f4ca589a2 0x8ca653c40f0822 0x1a1c2f74ca98566)) (q (w 0x303660686c29957 0x329e0398613194e 0x1bba656c4290a59 0x16ec52d4caf8aee) (w 0x32ce1bb8a149963 0x29323fcc7970ff1 0xdbc19d4a4d83ba 0x2916522852a996b)))) (q (q (q (w 0xff227bc4f70a55 0x15ac2984cb785e2 0xbcc2778a4e9973 0x170c47c894307c6) (w 0x103c2f886250c46 0x19b41194a4f8ca2 0x32f603781429977 0x2b3e567860d1819)) (q (w 0x303603e837104f1 0x14c435b86eb0675 0xe6c19846eb8a5a 0x53c2058152997f) (w 0x330627d84788817 0x152e2a585490a55 0x9b619d826d067d 0x14aa661c64f195d))) (q (q (w 0x140c2dc4cc58ade 0x33262148530998f 0x23ea665c5230a55 0xae433a4ccd8116) (w 0x33462918cac999f 0x16e2669c5bb0ba5 0x1b3c2a74cd58b26 0x13cc34e4cd78b1a)) (q (w 0xadc33a4cd985ee 0x337631286c699b7 0x1a7266fca550f49 0x1afc4a84ce185e6) (w 0x339604a888c99c7 0x3d2673c6bf1289 0x11da674c50b015a 0x72c1fc4ceb888e))))) (q (q (q (q (w 0x33be2c185a499db 0x173a678c6b30b9d 0x32a635985d31952 0x2562679c50d08f1) (w 0x33de1b58cf58d7a 0x2542631c12f18c5 0x1eac1ff4ce799ce 0x339a67dc2f319f3)) (q (w 0x326c4ac4ce796d6 0x326a673cce71937 0x304a673cce706d6 0x293c6714cfd83a6) (w 0x1bfc385895d1256 0x33d467386c7129a 0x1afc6128950949f 0x293c4aa86bd12b2))) (q (q (w 0x206c3614a4f99ee 0x293e527894499cf 0x252267ac3df06a9 0x252664d8a4f0e12) (w 0x339a527c24906a5 0x1eda64dc6091196 0x33940a94cf78c56 0x33fe3b6823e99cb)) (q (w 0xd5a680c2b10465 0x89c5434d0387e2 0x329c4354d0586b6 0x1adc6814ca79292) (w 0x34261ce83f89a0f 0xc82685c08708e1 0x2a7c56b832187d6 0x343618683030526)))) (q (q (q (w 0x343e2b880ad030d 0x8ca507c2fb141d 0x16ec5024d118066 0x2e3e27e8b8e9a27) (w 0x1b0a533c1d114cd 0x5c4004d158c1a 0x345e43c800d0026 0x5c2397c5230e5d)) (q (w 0x140c0094385870a 0x346244d1989f2 0x15d42b48c49934e 0x34760958a1c9a37) (w 0x17521c2c385034d 0x186c6894d1f8cda 0xb6c26d868e9a27 0x2a060ff8a809a43))) (q (q (w 0x2a62691c70911b1 0x14ea692c55d0746 0x1afc4704d278872 0x2f4e5e9813e9a53) (w 0x237445f8bc111d1 0x2f0631586370c62 0x2a32695ca2d069d 0x1e7c14980ff0706)) (q (w 0xd3c11885bb049e 0xf3c46e88e11722 0x9841fc860b0bfe 0x1d5c3ac8b130f52) (w 0x7f410080730286 0x74457c81ff11ca 0xcec1c6870911b2 0x45c1af8acb063e))))))))) (q (q (q (q (q (q (q (q (w 0x23940fe8d2a9a5b 0x2c42695c35f063e 0x9243cf8a0d0b7a 0x89469580550482) (w 0x7f469688bf1a0a 0xd7c5658af90676 0x2f04363479f863e 0x1c2446c879f11a2)) (q (w 0xd7c18f833b071a 0x34a23cfc6ff11e2 0x7f44728ac3049e 0x1cc21f8b2091b3) (w 0x231c46c88d4941b 0x13bc53648d98f3e 0xc7c46c833a9623 0xd7c18f8b6f06be))) (q (q (w 0x2b4a3cfc79f118e 0x23940fe8ac315ae 0xd7c18f82d30dfe 0xc7c19d879f160e) (w 0x19442e241fd86be 0x238430b88dd0f3f 0x31ec3f483e30d7e 0x7fe27785f103fe)) (q (w 0x7fc46886231a51 0x231c47486c711aa 0x23c41af870b0e0e 0x21845c688a10dfe) (w 0x23520fecd2303fa 0x7f60fe88ed0d7a 0xfe20ffc35b1749 0x93c5aa48a18366)))) (q (q (q (w 0x93c1f7834e91a3 0x144c0f980f291b3 0x239628784788a27 0xcf25aac06d0289) (w 0x1acc52d4bc18d6e 0x193c1c686ee9a0b 0x16ac34f8c130aa2 0x34a617b84f503a6)) (q (w 0x1d52695c8e70ee5 0x2814696c5e909aa 0x34c60dd8cee9a5f 0xbcc1ff81d11a45) (w 0x348c38388e89a47 0x34ce1b486c69a47 0x34d625b82b90ce5 0x19ca69bc32516d9))) (q (q (w 0x1c2c4764d39855a 0x1bfc4784d3b8d7a 0x237445f8a5711e3 0x230c10086170c4a) (w 0x23a469d88c703fa 0x238435e88ed184a 0x1af447686c70d7e 0x289c3d18d228403)) (q (w 0x7f4461839d1502 0xda445f836b10c2 0x231c35e88ed0402 0x1af447688f11a76) (w 0x1a2446841fd91aa 0x21864a4886a8403 0x2e42435c4b7199d 0x7bc68748bf86be))))) (q (q (q (q (w 0x231e301895e9187 0x1402468c6c9129d 0xbbc62545018902 0x26c003809c91ab) (w 0xc6c141831c8137 0x147c240851c813b 0xc762918c288637 0x1476486809310b1)) (q (w 0xa8e0fe810b0545 0x108228fcd35031d 0x23763e384218f62 0x171a470c2190665) (w 0x172c21b47f98ff2 0x194454a48e98066 0x1f420b48ed89de 0x80c35b802b111a))) (q (q (w 0x252635f89a091e3 0x1b2435c494f8d7a 0x1f4123827692bf 0x2a5c47387e894af) (w 0x7540b84a818ca2 0x19f25c8c1ad035e 0x7d40ab4c29858a 0x2e961b68ba49897)) (q (w 0x2244667c6bf112d 0x348e35f89a29a1f 0x123420985790a5d 0x1afc4ce448d8906) (w 0x23c42464d3592f6 0x1bc435c48f18406 0x34f634486fc9a77 0x262a4fbc9f70a75)))) (q (q (q (w 0x35064b98d3f8d7a 0x25ca121c24304e1 0x4bc0a94d438d7a 0x351e1b68a229a8b) (w 0x23c2370c6e11925 0x2e941b68279181a 0x23c611383b90776 0x1016202826b02ad)) (q (w 0x9e447880950639 0xc761b68405044e 0x1f450782430525 0xc8c27b848d091e) (w 0xeb41dc82070d6e 0xd0419e83b70776 0x1232121cba506da 0x101c0ab4405882e))) (q (q (w 0x288c1b6824304ce 0x9bc6a2426786da 0x90c1338d47063a 0x4a4202448d86da) (w 0xc741378153091a 0x99c6a383bb0772 0xdb45d282430406 0x99e3248b2e8487)) (q (w 0xb1434e426f8bde 0x7343cd431d857e 0x12361f98ad4880b 0x110a3cdc42b1a15) (w 0x13fc00648f18f6a 0x1acc2974a0f8a12 0x47c0dc814295ab 0x16a424b85a4965f)))))) (q (q (q (q (q (w 0x56e0fe815a974b 0xf12390c1fd0e41 0x7f439243c583fa 0x1cae0fe872a8e4b) (w 0x1e1a3c2c1fd0f09 0x7f43c0478783fa 0x1ca60fe87288f03 0x1d72140c1fd0501)) (q (w 0x7f45ef475d83fa 0x160fe800497bf 0x166a0fec1fd17f9 0x13843ae4bfd8a86) (w 0x342e3168d32981b 0x25da3c4c7890fc1 0x1f864b089751962 0x32c607c80fb0329))) (q (q (w 0xbb65f482ed0eb9 0xd4a6a2c36919b9 0x84c47f4d4793b2 0x13bc4d84d4992ea) (w 0x5cc0c64d4b92de 0x1aaa6a6c009005e 0x1cfa6a7c2b3054e 0x1daa39fc0750e42)) (q (w 0x1a726a8c21b0e56 0x4c4024d5389de 0x35564c38017001a 0x30f26abc3c508fd) (w 0x129c2384c3d8396 0xae415b818e9ab3 0x2b061028ac09ab7 0x2cca169c35d05a5)))) (q (q (q (w 0x1f7c2af41018202 0x8c6a8455f8efe 0x3aa3bfc32f0662 0x1f7e0418bc3014e) (w 0x1f1a599c35b157d 0x2a4a6a8c5810afa 0x2a4e1aa83510482 0xd745bf4d5d86d2)) (q (w 0x358651686fc9abf 0x2ad43ea823b16c9 0x1d525b2c64b0c92 0x1af44bd4d63809a) (w 0x359e30a85e89acb 0x110e3e387b30885 0x1d723d9c1b70285 0x32241a846578cae))) (q (q (w 0x32241a74d69869e 0x11725ecc31f17b2 0x18b43634c89887e 0x1dec52a8b649ad7) (w 0x2d9634f8815101a 0x248a478c3c511e1 0x35944d54abf957e 0x174468885ce9357)) (q (w 0x344632586470512 0x359605284350069 0x1b0a6b6c4350ba9 0xd7419e4b9b9736) (w 0xd746394d6f863e 0xc7c1a74d71863e 0x35d61098a2e9ae7 0x1e760e880730f39))))) (q (q (q (q (w 0xff26bbc3a10eb9 0x1cc1324d7983a2 0x35f63c388089af7 0xffa6bfc67b0eb9) (w 0xda44844d81865a 0x26bc5208923176e 0x1c1c4d386c70dfe 0x2d4449d8709130e)) (q (w 0x34425a8c7b710f2 0x2d444c98a4106d2 0x2bb422e4b518d8e 0x189469a4aed8b86) (w 0x269a484cb511212 0x30c41ff49a78e0e 0x2d443118d34976f 0x18f43288b649863))) (q (q (w 0x1a4412a85f10b7e 0x82c1324b6592d6 0x106c3f985d50ef6 0x192c32383150b52) (w 0x2ad42ed8d528c8f 0x1e943d38a55101e 0x1bf41e7879d07fa 0x185c4ce86470af6)) (q (w 0x1bfc4d78b651326 0x2d442f886490c9a 0x1cc4d384ef05e6 0x1c2c49d81d11212) (w 0x8d2325cc3112d6 0x2ef41a081d51a9a 0xe341d185511132 0x2abc5dd8ae11246)))) (q (q (q (w 0xa2437f89af0ca2 0x2d442f8848f0522 0x24ec48482f304aa 0x30c44b584ef0e16) (w 0x16fc3258879134e 0x55c04184368513 0x30c424385510a62 0x2afa148c64b10f2)) (q (w 0x239c1c6839d0416 0x202c4e682910dc6 0x1bfc4d786510d3e 0x17c40d881d310aa) (w 0x24ec48482f316a2 0x30c44b584ef0e16 0xa2614485bf134e 0x2264148c1e702ad))) (q (q (w 0x17403883a310aa 0x2d442f8864707fe 0x192c43c890905e6 0x1bfc4d782891326) (w 0x13bc2d487f30f56 0x1c2c49d8c3112d6 0x29ac2984437934e 0x16ac2a8897b087e)) (q (w 0x1e943d48a550fde 0xf3c1fe8b510be2 0x193421b857b0dfa 0x24ec48482f30c92) (w 0x30c44b584ef0e16 0x264c30b899d134e 0x94a21bcb510512 0x4b44ff848796b6))))))) (q (q (q (q (q (q (w 0x22dc4848255051e 0x6c4385893b0382 0x185c3258879086e 0xa265a882891326) (w 0xa261448709130d 0xa22147cc1707fd 0x2a5a144cb510d8a 0x84c3cf44378e7a)) (q (w 0x191e1ac8bd8891f 0x1fea324c02503f9 0xba4132464b8e52 0xa244d5464d841e) (w 0xc9c09887328513 0x12742d546c58a46 0x16aa399c4e708c6 0x1cf6273841d0e9a))) (q (q (w 0x16e23a6c07308c5 0x154c5e2450f8a1e 0xf123cec5a50b52 0x1b6a3cfc11b0242) (w 0xd6c4dd47fb872a 0x21e60e88d0890ab 0x1c9244cc55d162d 0x27c07a48b78882)) (q (w 0x6862ac81a09213 0x44e39087490225 0x33d23a4c9570d85 0x13bc2d1492386c6) (w 0x255e0e98cb69277 0x25ae03081210281 0x132626484bf0d39 0x6b402882d504a5)))) (q (q (q (w 0x25ee0ed8d0307e2 0x25ea4c3cd031101 0xafc11f497b8b2a 0x99215fc26104ca) (w 0x9f411f499380da 0x267634b89a484fb 0x6924d3c2f304c5 0xbdc34f49ab82c2)) (q (w 0xe6410b8334935f 0x29ae5c688b09377 0xc7c1a982051711 0x11ba557c28906ba) (w 0x2aba55fc61f0a1a 0x2abe1ae831f15f2 0x1b6a58bc35d06a5 0x33fc3c04b518726))) (q (q (w 0xd8c1ef835096b7 0x2ef612885ea96cb 0x9925ecc01d1805 0x21fa601c01d0046) (w 0xc7c58b4c1786ba 0x32de30f8c0e9863 0x16a67ac66b0ba9 0x19fc5ca4d09818a)) (q (w 0xd8c0a84b958c2a 0xf7c4648a2c9a23 0xb8c3c04d358512 0x18a42eb42eb85d6) (w 0xe541974d4d8cc2 0xf441e987809b07 0x11fc3b8823e9b0b 0x175211fc43b087e))))) (q (q (q (q (w 0x14412946ed8dda 0x6b426d86fc8ee3 0x34060178d009b0f 0x8141a74d898baa) (w 0x19fc6b34d8b840e 0x19422f4d678b76 0xd8c5b740658882 0x363e09787d09b1b)) (q (w 0x173a535ca6b10e5 0xf626c8c5bb0c2a 0xa2414943d98512 0xf8614483e08527) (w 0x209a53fc28914fd 0xa2439848278512 0xed614483b48e63 0x29c256bc28915ad))) (q (q (w 0xa245614a718512 0xebe14483ae9587 0x28b2166c2890599 0xa245394a2d8512) (w 0x2e261448b8894e7 0x324a9c28912a5 0xa245e1400d8512 0x4e14480129787)) (q (w 0x252a00bc289002d 0xa24256494b8512 0x2f261448bc8895b 0x2c32617c289185d) (w 0xa246474b0d8512 0x34361448d0c991f 0x283a68cc2891a31 0xa246ae4a0f8512)))) (q (q (q (w 0x35861448d609abb 0x2b023efc2890fbd 0xa245494ac18512 0x2a4e096814c8513) (w 0x2f5a150c2a10439 0xb8c34f4bd79586 0x246a6c9c6970cfa 0x344084a6b94d6)) (q (w 0x365e09983549b2b 0x1a7a6cccb8d1101 0xb0c5ad4d9b85e6 0x12dc6ad86729b3b) (w 0x367e0c787010dde 0x367a3e8c0170fa1 0xf626cfc3c30d92 0x4c6ca4da1876e))) (q (q (w 0x8146c64d95802e 0x5c3e44d8d840e 0xe140d64da3801a 0x1b8a067c12b019e) (w 0x186c6694385873a 0x3400987d099a7 0xe3c1cc87848fa3 0x369e0e6883c9b4b)) (q (w 0x1bbc05580ad0ce5 0xfcc69e4673831e 0x7540ee883c9a7b 0x22040f3883e9b53) (w 0x19442e44da99b52 0x28b456b8a188b93 0x6f441d4a1987de 0x2c5e1238b169b57)))))) (q (q (q (q (q (w 0x6741da82fd01d5 0x36b60528187031e 0x50a6d7c0c901d5 0x5841494db180be) (w 0xed40c781890156 0x1a3c2458b909b67 0x335c00b468f9a42 0xfb41f382929723)) (q (w 0xa26516828887cf 0xeae2cb85990755 0x293a58bc31f162d 0x4c6d14db5864e) (w 0x19ee33d869c9b47 0x36de1f38ab70525 0x36e609681e102a1 0x36ee099813112b5))) (q (q (w 0x1894696cd2d0bd5 0x36fe35f891e9b7b 0x28b26e0cadf0d39 0x15ec5c04dc38552) (w 0xcec5398ad29703 0x371e69081aa9b8b 0x2c226e4c6511239 0x4ac4ad4b098446)) (q (w 0x14244674dcb824e 0x2a7c1904dcd89fe 0x165c46743218526 0x374617b88589b9f) (w 0x19d26e9c1ed0819 0x174c6eac5d1095e 0x376656b83409baf 0x20526edc7251aa1)))) (q (q (q (w 0x19dc2f44ddd8f56 0x37863288aec9bbf 0x195a6f1c70b126d 0x49c40846578caa) (w 0x15942b880169bcb 0x37a66ee83fc9bcf 0x130634f84c10d31 0x1bf26f5c75b165d)) (q (w 0x233c2cc8ded8d1a 0x50a6f7c6b715d2 0x280445c4c199832 0x233a6f8c117023e) (w 0x16444674df38d0e 0x16646e74df58b1a 0x37de22480129b9f 0x11426fcc1270fb9))) (q (q (w 0x37ee23a84790996 0x34860d68d210df9 0x1d2a6abc4411aad 0x281c1ff474b8fee) (w 0x2bac09f4dfd8b56 0x380659c84149bff 0x1972701c4d708e1 0x106c640464b8c96)) (q (w 0x13d42d54c818d2e 0xfac55b4e05839e 0x2ade3928d8487d7 0x73403782f7051d) (w 0xfb61f683569c0f 0xd4a704c1b9027d 0x58c0c34e0b8252 0x113e1f8844e9c1b))))) (q (q (q (q (w 0x9ce101820504e5 0xff2707c4f50d39 0x384e0e98e1185ee 0x38563778669119d) (w 0x1a7a70bc0cb01e5 0x28247094e19901e 0x17ba70dc4f503a6 0xbdc6344e1d8eaa)) (q (w 0x387e67c881498d3 0x16a2704c11f1c11 0x2dd2710c69715be 0x1c45624e2389e2) (w 0x389e4078d529c4b 0x2d5255dc1cf1575 0x1db41754b55839e 0x17b215fc2bf04ca))) (q (q (w 0xabc119476d8d02 0x265c30189b09c53 0x38b603f895a9c57 0x38be21682310ba5) (w 0x28ca718cb9f11f9 0x1a242f44e33812a 0x38de22385ec9c6b 0xcd271cc3d9069d)) (q (w 0x111c3b64aeb95d6 0xa4c5608e348edb 0x2a262138a889583 0x233a579c30315e5) (w 0x6240c78163016e 0x38b60458e2c9c6b 0xa4a340c681193d 0x70c4494c9f9a6e)))) (q (q (q (w 0x2bb621c8aec9a6f 0x324a71dc2b90309 0xdac5494b5f96be 0x1b40e68c0a9c7b) (w 0x39063958da49c7f 0x327a5ccc36b1731 0x327e377866b07ce 0x552721c0610285)) (q (w 0x39160f38b611766 0x310e0e880731885 0x3ca57fc1d115fd 0x193c6cd4e4783de) (w 0xfb612783ec9c93 0xa3e03981c3051d 0x3692725c7f51b35 0x2aa45df4e4d85ce))) (q (q (w 0x300e00e8c031553 0x233c19281670715 0x19ac3348293145a 0x23bc10083b50dde) (w 0x1a1c5a241678d92 0xf4c67f8d848717 0x35fe33c8d7e99ff 0x393e1f8812d1a41)) (q (w 0x33fa728c0ad0971 0x2bbc1328399007a 0x1eac3bd83ff07fa 0xf6302821305e6) (w 0x74c504ca0907fd 0x836106832e9ca7 0x256a72ac08b029d 0xb6c70e4e5780ee)))))))) (q (q (q (q (q (q (q (w 0x357a066c0d1019a 0x187c3b64d5f863e 0x295e1b38a568edb 0x1a02246c5990919) (w 0x104447846818c3e 0x123e2f9848e91e3 0x1cc2190cad70641 0x2c3ef47319726)) (q (w 0x110e20884428fbf 0x2862067c00f019d 0x74c6364a1986b6 0x195e321865698db) (w 0x3326bfc6451afd 0x2e4c6e240cd85aa 0x2d7e2f98b5e9b8b 0x8fa540c6031501))) (q (q (w 0x1ac46f7423f8882 0x36b60058dac9bdf 0x33a3efc1f10fbd 0x104411f40cf8916) (w 0x10461f98dee847f 0x36b264fc3b5193d 0x1bc0a24dad83ae 0x2946dd4def839a)) (q (w 0x396635883569c3b 0x2de61f38b791b6d 0x2e3e2cc8687171d 0x59e2dd8ca102cd) (w 0x19f272dc1c3027d 0x58c0d44d7d9afa 0x397e381898a9cbb 0x39860e581d110b9)))) (q (q (q (w 0x37b2554caa904c9 0x53a6f6c59907e6 0x1a1c6294e638106 0x1e1a732c5bb0c2e) (w 0x39a61778e6785ce 0x2e7e5cf8c791c61 0xa2263cc4f919a9 0x5c455428986ce)) (q (w 0x8141048bfa99ab 0x5c006841897f7 0xc945604e318026 0x37960958de49cd7) (w 0x16a2414ca271051 0x37fc1994e6d88b2 0x26fc09f4dff8236 0xff41618a90937f))) (q (q (w 0x369441487a30ee6 0x302c03080690e56 0x2f541798a471bfe 0x24344cb89b10426) (w 0x74437f89a912b2 0x2a4437f89269523 0x20a43d14a918e02 0x2a4437f8e5e9cdf)) (q (w 0x39c637f890c9523 0x2a44739c6ff10f9 0x30ae21c8c2a9523 0xa4c5468521119d) (w 0xacc36482011942 0x2a242148a5b0b9e 0x39d647785bb0c32 0x310c18e853d047d))))) (q (q (q (q (w 0x13bc3bc8bb90e66 0x26c4179861115fe 0x2bec40787f30e02 0x1cc0a287570eb6) (w 0x26a40e88e7512de 0x39d627f85b89887 0x2a4437f8c431cbd 0x16a2548ce731ce2)) (q (w 0x1ec6844c439b82 0x94422581331a13 0x16a44dc813e9b83 0x27f2738c583023e) (w 0x2a465488e778daa 0x26e670489b91a61 0x184c08ac1150289 0xe3c5ef4e7980e6))) (q (q (w 0x9442258d089cf7 0x39f612782929a13 0x39361fc8e4d07f9 0x3b273fc0a5031d) (w 0x3a060b1819d141e 0x164c741c0cb0359 0x16ec30c8a5a9d0b 0x19a421785d49d0f)) (q (w 0x2a4635e8a909d13 0xcc2745ccbf1139 0x1ba46a2893f136e 0x2ba46f946e98dca) (w 0x19be3378dcf0dfa 0x8644cb8e890821 0xa4c15e8da50e56 0x82c1cd889d0cde)))) (q (q (q (w 0xc9437783330662 0xd5c72c86b50d6e 0x24fc47789591352 0x46c09088bb07e2) (w 0x8661248117023e 0x34f4137857b1a4d 0x3964477866f0526 0xd5c19286b70d6a)) (q (w 0x18843138d4a857b 0x31ec4f68439140a 0xe6c44e82bd1176 0x396435a86ef0662) (w 0x1d444e5824906ae 0x74409f875b0fe6 0x14fc5e242bd927e 0x26e463d81950f0e))) (q (q (w 0x26c445d82e70b06 0xe641c7870107e2 0x26a41e78bd31af2 0x1ea43a8876112b2) (w 0x4fc3ad87f30eb2 0x24c6d6441183a2 0x13d4277885912de 0x1a6c0eb8dd08cdf)) (q (w 0x1bf464f86770a3e 0x19bc2d4857b1a7a 0x1c044d886c911de 0xf52337cdbb0c9e) (w 0x19bc74542818502 0x1d6c3f98757101e 0x34e21eac1d1027e 0x189c2398275084a)))))) (q (q (q (q (q (w 0x25bc689820b0126 0x13bc21c833310b2 0x31ec4f684df09ea 0x1bbc4d883d51176) (w 0x104415e86c90e02 0x1d443ad89cb0fe6 0x24fc0e88219027e 0x2a4412486e91a8a)) (q (w 0xaf62b38c1c8433 0x86610c838d0661 0xaf42d2857b0715 0x233a1eac5510dca) (w 0x2fbc681441193b6 0x4fc45d811707aa 0x351449f81d11c12 0x8643ca87590fde))) (q (q (w 0x262a10cca910492 0x86654882191a8a 0x2a4410c8d45124d 0xf563ad8b468433) (w 0x862337c2491a5d 0xfd473b42198e06 0xab413a42198432 0x106420a8a048d37)) (q (w 0x2940ed8e808dcb 0xe441cf87848dd3 0x86635e82189373 0x2a46516832506ad) (w 0x86610c86bd1ce5 0xe6419a829707fd 0x30765ab8962852f 0x104a693c2f104c9)))) (q (q (q (w 0x10bc2488013002e 0x105c2974d2f886a 0x4c0068c2f002e 0x7443a44c2f8922) (w 0x118420e8d569a73 0x11044e04d4b88c6 0x2b745df4d5780c6 0x319256ec0730c22)) (q (w 0x390a632cd1509de 0x4846ab4dad8242 0x36066c082649aaf 0x1d5c3ac8b130f52) (w 0x37ce1798dd18286 0x2b444b6860512c9 0x1484248841495a3 0x112c21584250a46))) (q (q (w 0x11dc23c852b088e 0x81420b4e438c46 0x1acc29185eb144a 0x14ac298802d08ce) (w 0x32f2233c6231c86 0x18443a64a25839a 0x390e3818d3e997b 0x3612739c6bd1139)) (q (w 0xed46614e7785de 0x340c12483789d03 0xb0c7204e8b86a2 0x39ce0868e729c83) (w 0x10c40cf838b185d 0x14c46dd80311386 0x170a0cfc3f11d16 0x17bc4cb86891d02))))) (q (q (q (q (w 0x116c48682491a26 0xf8c52a814315ba 0x1fa43f584390eb6 0x160c63d8b4f0fe6) (w 0x7440cf88bb023e 0x23bc4d8893f09de 0x1adc38286c90d7a 0x106c50f85210d66)) (q (w 0x39cc2bb84530a62 0x34ba0cfc2191c86 0x18446f9438b8d0e 0x1adc50f445b80e6) (w 0x2c7a617c3f106a2 0xed40c7818d032e 0x1be434480b306ae 0x17a42258415119e))) (q (q (w 0x148c2908a051942 0x189c50f86b70d66 0x63647785770492 0x84c0eb8a7510b1) (w 0x265c5ea864f0a3e 0x30d41da8c9f195e 0x36ec215852f0d6e 0x23bc2bb86c9185e)) (q (w 0x65e0c6890d1362 0xf4c6d280610e55 0x1d6c6bc83ff0286 0x2f52502c1d10f56) (w 0x1846e885f102ce 0x27b463d84e511e2 0x47c50287db0fe6 0x243417981971176)))) (q (q (q (w 0x43c2ec818d06f2 0x25644d48577020e 0x7440cf896f1362 0x39cc38286bd127e) (w 0x59e3808e430432 0x6363d5877b1b01 0x1fcc56385350b51 0xbcc22d818d0f82)) (q (w 0x184403984ef03a2 0x67e6208142832f 0x86624084850b35 0x2d120b3c6ff02cd) (w 0x31645dc445b8cee 0x1af4493459b9a2a 0x3b2478c6ff02ce 0x44a502c031005a))) (q (q (w 0x75c6d9411390c2 0x18440128c02985f 0x30d635e887c9807 0xbcc50448f191e2) (w 0x1bfc4784a0989de 0xbcc17b884291e3 0xd9c0948db4993f 0x17bc26d805a9a27)) (q (w 0xd8c0aa4d81889a 0x36ce06280ec82ab 0x3372413c3d9104d 0xe344204db586ee) (w 0x18a46788cac9be7 0x14a2678c6610852 0x4b44ff4e438a42 0x3a0635b834e9ce7))))))) (q (q (q (q (q (q (w 0x3a2e42c806f12dd 0x1fc2746c5210d71 0x4345a647f18d7e 0x2bae57581449d1f) (w 0x1182748c39b021a 0x1cc5974afd95fa 0x171a74ac96f1d27 0x171e3058215083e)) (q (w 0x3a4274bc6bf10ed 0x105a748c1c30426 0x15ec29d44918922 0x3a663e18bde8a77) (w 0x3a6e44b81c510ed 0x349a2adc55b0b55 0x148c6354d2780e2 0x3a7664e852b029e))) (q (q (w 0x14c409581270825 0x33ba74ecc9d1d3a 0x15dc74e4cef8382 0x3a7e35f89369d3b) (w 0xc5a750c3030525 0x24423c4ea38552 0xbcc3078c129d4b 0x156e275855a9d4f)) (q (w 0x15826cfc5771b3d 0x147c65745618f12 0x1a43cf47898aee 0x2f360348bcc9d53) (w 0x2102755c069168d 0x3696577831d1b4a 0x3ab61cf82e907fd 0x18fa757c61908f1)))) (q (q (q (w 0x82c2ea85d70b76 0x1a7c132841b0c9e 0x114c17a807116ea 0x141c27e8da28baf) (w 0x3ac635985d496eb 0x3ace2be85550b49 0x16a42d285551789 0x14c448a81528aab)) (q (w 0x25431784789d6b 0x19144ce4eb78852 0x84211499d8c86 0x1b0a010c46108ba) (w 0x27c0c74c5998b2 0x3ae627e8cea813f 0xf1274ec1d51d39 0x385a75dc10f020e))) (q (q (w 0x10a42394e1789fa 0x18bc52d4ebd8c5e 0x3b0600684169d7f 0x2ba265fc10d197d) (w 0x1342374ae98a42 0x4cc1ab4ec388f2 0x22861cd88a09d8b 0x3b1e27d85050019)) (q (w 0x264a287c1ef0a1d 0x2cb4395499385ea 0x94476242a38546 0x9241ad8d72965b) (w 0x35b61188d6c9ae7 0x324e2fb8e4b1925 0x289c3ba880f1b49 0x1e8c3d287a70f86))))) (q (q (q (q (w 0x28241ff85810afa 0x26126d2c2f309de 0x65c57f49858d7e 0x1afc37f89a09c97) (w 0x1afc4b34ec58d7a 0x3b2e46587e89d93 0x202415e84bb0cf9 0x193c16387870dde)) (q (w 0x33841c6839f0722 0x203c1fe83ff1b36 0x26a43f987ed0f56 0x21f21c8c6c905e6) (w 0x26e41618b8d0faa 0x1eac3bd83fd07fe 0x34f45398a13102a 0x16042be88bb0f86))) (q (q (w 0x16a42ad8c7b0af6 0x25642ec81cb0722 0xbcc27788ef1352 0x21f21cfc6bd0d92) (w 0x31ec45d81d515ba 0x20344098a550fde 0xf0c657864f1b36 0x265c30585771b3e)) (q (w 0x1b2435e898b09de 0x19f41cf889c8cfb 0x182c4c586d513fa 0x26c435e890d132e) (w 0x156c6d2439f8d7a 0x25640e5839b0722 0x13bc30586bd1352 0x93c4ec83ec8723)))) (q (q (q (w 0x4b43c483b50d12 0x1fca33ec6c903aa 0x22ec0e08c7b007a 0x27f41c8889d0cfa) (w 0x13bc1cf88f1124e 0x176436a89b10c82 0x23bc4d4898b1d8a 0x1af44b7890d132e)) (q (w 0x1704132403d8e02 0x13bc1798bbf1b36 0xe464078afb1626 0x35d21cfca0b1081) (w 0xf22e0c1cb0736 0x20c6fc403d8dfe 0x774637815702a2 0x26e638a803c8cfb))) (q (q (w 0x267201ec7030079 0xd52505c9a509de 0x1a62509c9d90df2 0x22c0a94add85e6) (w 0x248462a893898df 0x173c33185789b3f 0x32b429886b30a42 0x16142d34da58852)) (q (w 0x1f1c2ab81129bf3 0x39d2089c8610e4a 0x32942dc4ec58b26 0x18446a94ca58b26) (w 0x170617985c09d9b 0x23b2767c1d30b51 0x181434c4ed18aba 0x1af44984ed38ca2)))))) (q (q (q (q (q (w 0x46408e83c49dab 0x6e441f4ed788fe 0x6dc4234ed9839a 0xd5a0dbced91152) (w 0x28a409e4edb80b2 0x3b7635e88d6827b 0x81473e4edf91de 0x1eca73ec5bb0bde)) (q (w 0x1a8c28a47b380da 0x2ba2770c6fd099e 0x17e46444ae98ad2 0x92c34d86749913) (w 0x1a6e3aa8d63057a 0x2b041c386f70a9d 0x173434d8275055a 0x134214842f11de))) (q (q (w 0x148436786b91752 0x186c12585e91a5e 0x88c735424b8b76 0x186c477824b0ba2) (w 0x14842dd86cf0d72 0x92e21487551a5e 0x4fa13ac3a713d1 0xd5a156c143003a)) (q (w 0x1bba1c3c31f1b76 0x185c2f345cd8d92 0x15142bc469b8b76 0x359a4f4c5310a5a) (w 0x832560cb9500b2 0x1adc522420d874a 0xb941738be89753 0xf3662f83cc85cb)))) (q (q (q (w 0x2f2a2ebc4f30bad 0x185c2e94bcb89d6 0x358e0e68ab298bf 0x1cc60a181170e61) (w 0x1b926b3c39d0661 0x92413b8a570112 0x2462372cd1306ce 0x185c6eb4d138d7a)) (q (w 0xa1436a8c9711be 0x237e47582090406 0x80c103836f0679 0x39ae38388ee9baf) (w 0xfda771c6bf11ad 0xbcc3e44ee5873a 0x10fc2778b4e9dcf 0xddc3128e329dd3))) (q (q (w 0x82410280111b7a 0x237c37f88f29c67 0x3b8c4718e330f92 0x23bc6eb88111cd6) (w 0x2c00a87cd10c6 0x4469648df8022 0x826ebc209040a 0x1d2234ac6510d2a)) (q (w 0xe8c3a44e338382 0x3bae2b7818e9dc7 0x175246fcedd11bd 0x15c46634eed8cd2) (w 0x80c3148a5a998f 0x36344314eef8412 0xdb45c9486391be 0x80c56d4d8d918a))))) (q (q (q (q (w 0x37a46a94adb8412 0x174456d86749bd3 0x1e9c3288e1895b7 0xb7c31683fd0f96) (w 0x2bf402e82711466 0x80c1b48a39022e 0x2c1fa88df040a 0xff2519c0150022)) (q (w 0x7441798ac719be 0x2fc65f8871e9c33 0x37a2778cedd12b5 0x38643e44de99dce) (w 0x17a42f786250872 0x814008800b002a 0x38661fa88df0412 0x542f886251bd1))) (q (q (w 0x237c0e880110016 0x1bfc477462587ea 0x28cc4604de99dba 0x744277843f1c96) (w 0x237c2fc8edd11de 0x1f946f488f307ea 0x28ce00880150016 0x80c5198acb1189)) (q (w 0x375a519cedd11de 0x238c70c86770c4a 0x114c76e88ef1466 0x3e409080048c4b) (w 0x2a5c0bc81971806 0x1fb41ff81450286 0xbcc1c887a70eae 0x185c3e487cb00e6)))) (q (q (q (w 0x235c6eb8dbd0be2 0x44005801511c6 0x114c4668209040a 0x3b7c1fa88df03a2) (w 0xbcc6e885e2832f 0xda408b87c900e6 0x81c00a8d8b06ae 0x237c10280110016)) (q (w 0x237c0e8839d07ea 0x1bfc47985f907ea 0x65c31283cf1dbe 0x23141af8d8a832f) (w 0x18941e78edf032e 0x362c1b28ede832f 0xa1469a81971192 0xa1456d4197832e))) (q (q (w 0x251a104c2090406 0x84c4734625874e 0x23264148ce68f93 0xc62104c62b0411) (w 0x9ce13b82730126 0x9ca18cca2711c1 0xa2c1028203050a 0x7441798c0a84e7)) (q (w 0x81c1b28b6e850b 0x2312103cedf040a 0x80c1c6839d1602 0x18dc1b482728407) (w 0x1f341018bbb1182 0x3b7c10487cb11e6 0x54348819711a6 0x1f340e880110016)))))))))) (q (q (q (q (q (q (w 0x54008800b040e 0x14c20cbc8631bd2 0x1c2446d42038ade 0x1af44ad4197832e) (w 0xbdc0e683fe840f 0x2c0cb8ef08413 0x257a008c011002a 0x104c2964197863e)) (q (w 0x612139c011082e 0x18ac538428b8156 0x1f3630788c88f97 0x2d4a431c20b1595) (w 0x23066ad85d5055e 0x33a153c2a716e5 0x512067c59303c2 0x336a2c9c1430c92))) (q (q (w 0x35b45ee85d30c2a 0x19262dd84350462 0x1b9e19b86e70ba9 0x14bc35785211c29) (w 0x23164788337057a 0xe2639785230711 0x39f43458d2f1189 0x23bc36686cb0526)) (q (w 0x172c34388c48d17 0x256c12885ef0bd6 0x8c42dd868b0dea 0xf9c1c3468b845a) (w 0xbcc610438791de 0x3a544d880730eae 0x17c430c861512de 0x15c51683568d97)))) (q (q (q (w 0x22ec36585eb0d9b 0x8c44ad8251070e 0xc7c2dd88ef0416 0x23163678e8c870f) (w 0x174c2e884af119e 0x4dc2dd8379063e 0x113412585d2895f 0x92e74385bb0cde)) (q (w 0x1c34337c6111361 0x2c8457d898b08be 0x3a5420d80730eae 0x12bc22385d312de) (w 0x25fc2dd824b121a 0x1a62125c93f0872 0x201c0138c290542 0x2af43df845f0ed6))) (q (q (w 0x138c5898afb101e 0x1d5c17984e91382 0x1b2c195807315fa 0xde44b78e951362) (w 0x186c30c8615121a 0x24fc0dc824b0be2 0x17642df89591352 0x10e44bf811f026e)) (q (w 0x29c428384728497 0x25bc42c84290c32 0x50c02e807300da 0x1e9459185bb10fa) (w 0xa864d882f307fe 0x1d9c3b7827d0439 0x8c08d87210e56 0x9940a281430082))))) (q (q (q (q (w 0xbcc30880730f7e 0x8cc0158472843b 0x29c42e782b30952 0x2d0c02a8b6e84fb) (w 0x2c5a02ac31f06b2 0x4bc3f244af825e 0x1dc3f247218252 0x3413947678106)) (q (w 0x346400b876b9892 0x1ec6d9476f8a06 0x1b7c4f8877c900f 0x23361d181c31193) (w 0x234e52288e90a59 0x1e8a46dc1d31565 0x2c5413248e191ce 0x23a62ac85aa91c7))) (q (q (w 0x1cc0cf48ef89ce 0x33240198236833f 0xcc298495f8a62 0x28ce2148ca89383) (w 0x2ace07a84d101d5 0x28cc6564abd83da 0x13c437988da9467 0x2b6e2c18ee88de7)) (q (w 0x2c062c084e1169d 0x50a58ac56b14e1 0x3258bc0630082 0x2d4e2ba8569157a) (w 0x2dce2ba85690019 0xcd2605c0fd0309 0x5ca610c10d074e 0x148c2964cdb8a92)))) (q (q (q (w 0x34d63098d7a99cf 0xe060c38381031d 0xffa24ac4950845 0x317a6dec3a3038e) (w 0x1e5c6b34c5f8b76 0x14aa6f4c8251ba3 0xdac0a84e158ad2 0x3a362b785b89c33)) (q (w 0xd1e2dd83470d35 0x1c0458eaf08a1 0x3abe384898c8d37 0x15e2464cba71191) (w 0x365276fc4810916 0x3b9e2a184cd094e 0x19442778b3113a1 0x10bc65c49d18d66))) (q (q (w 0xb6e16d80d49663 0x32e648c8c9d0079 0x247c778c6bf1231 0x1c2c63689109de7) (w 0x132c76f89f5108a 0x17c4003875509ae 0x1c2448d86230aa2 0x185c48e89290ca2)) (q (w 0x211277ac61d124a 0x24444fa8c6d98da 0xd3437e870b09b2 0x3bde384891b0bde) (w 0x3bdc1a68ee71dc1 0x120476f86870bde 0x31b2770c5510e12 0x68c488819b0eee)))))) (q (q (q (w 0xd3437e870b0432 0x66e384891b0bde 0x129c0cd867713cd 0x3bd47708d95096a) (w 0x14844dc89290ca2 0x14b448c86af0d66 0x24742f88bb31b6a 0x187449284ef0c2e)) (q (w 0x246c3db8623122e 0x279a0cdc5510e12 0x160c4e841a38ca2 0x6641a688a70bde) (w 0x14542a385430dfa 0xc40168431095a 0x1eec4228bb30a4e 0x68c33b88f50ca2))) (q (q (w 0x106c6da89b91252 0x245c27785510336 0x2494384891b0c46 0x17c430b891d0c3a) (w 0xdac0ab40318f6e 0xb40188edf03ce 0x19443dd88451766 0x24644dc892911ea)) (w 0x245c0cd841b1b6a 0x187449287090c46 0xc63db8617123a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(2,19949194611137382822494212),(6,119860593524869),(8,1335409),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,812186592599971416576866459718),(20,7674638256168252850309),(24,616563963184554814006759710772),(30,1139536063473451095),(42,12953493639),(50,99135754523020228232028167),(77,900812294652559497),(78,1080969475564830864),(79,990895282853224461),(81,277323052425788736680382013444),(92,108313439240333),(102,8523413685532506710159),(103,8301967165713808564359),(128,116010960257179),(137,20771337599837721755763337266649415684),(138,4464580457792821952520),(158,18135842793220184280825864),(170,869282699281612936),(173,2150128559605231334346751075393563),(179,76473081297118850762317849),(190,703187724824897537175839735820),(191,9187550532977523703905),(197,66497856896837421320347788),(198,8782540869556344792471200375939080),(203,139103389237429),(205,616563963184545806807504969780),(207,240188780329932554224498057238),(208,12987070831176427241489),(219,864777999537676313),(254,19949194611138482535448580),(255,12148088965),(256,127558852845743),(257,15101100189),(259,1116972980930379863),(260,11806425149670160539665),(262,1387177408263987241),(268,123160269267102),(269,10773348923201055662084),(270,27040902548774077807674811565968422243258903822361),(281,810742502202318980),(282,1026915284316102788),(283,1026919682362613892),(284,1026919682631049348),(287,262470492369517729969126883367),(289,1008912431551160473),(293,41210753672987524732498924792516435993),(297,1035923583082487942),(299,12953493661),(307,1076487317018214562),(308,39881383643390443131807643919503704200),(310,1049442079418499241),(311,69823804902881143901438114),(313,80273342496881),(314,1387177408263856153),(318,343044507402265591544174252189366915236005),(320,3910993502291873857566),(322,2292169806059659504054935750869000),(324,774712055513161878),(325,6936754982421794078865),(327,180758892994059742028555821076),(328,828748653367795848),(329,102266259734690),(331,96725429056282854917668884),(332,114859759342597481028755488),(335,257520848090887012944982867976),(336,23021416407075797106618870350415180893114165624854),(337,8215069157966257656968425051930630),(338,126034501461787381667758092),(339,1031448572636569773),(342,1261025489527685125),(350,1139547059999326328),(351,49183728018801824099406388264465137670),(358,105015844151461),(361,99517547618454),(363,131403989008559),(365,1076473571243581574),(370,17614096561584327188257083269163917359),(373,14610330271413866733609),(374,1248986025796747394734326425294449235749904430),(394,257520848090832965900827885576),(396,1878056573507633157),(397,1080987069898621072),(398,13577312602188096593959),(400,6678505075586893078685),(419,1121527164670107877),(441,833231906056503320),(442,833250051756654632),(448,623988277804270929959900651660),(450,14020088505352482988085),(451,2765606863577655138073394129383542663923703833),(452,1017916332270862483),(453,1076487319904272581),(456,8620303887436636415292257262182408),(463,1445711009750097961),(469,1004414879975858240),(471,869298643609600157),(474,1139514621251829917),(482,1842008532686258180),(483,11806479192864883712025),(484,1135012671898681500),(486,4612172464368527114300),(490,15975119076206586167301),(492,106115691282594),(496,869299742987010207),(497,3416421),(499,105014904504479),(501,8191196629828961018006),(502,1040429382202810518),(509,2535581005434108737882547498123296),(514,11806208974138261053457),(517,106113140965512),(520,1117013667693035640),(521,887298196832829572),(522,896305396087570564),(523,950348591616016516),(524,124804368744580),(528,1787970838340345860),(529,1459221259950268420),(539,279803768724151286813908172808),(545,262474119257666047147497807878),(546,12027736550504854511622),(551,136901144338585),(552,126457663250566),(557,137453852942447),(563,1121523315573915849),(573,12396716470724299653136),(574,13134550210374026240036),(575,15053020595190753755202),(577,923326993851793540),(579,69520023813379008008290457),(580,932334193106534532),(582,932341340871843994),(583,107599010140683813456879657),(584,65894242622850078675615876),(586,1459221260285812740),(591,1711436584052170821),(599,99517144965255),(608,13577312604388730724400),(609,708130115216726802933680914454),(612,13577312602189103489072),(635,1135030266031128732),(640,5111763974927156791759565879345288),(647,8302034753246343700625),(649,72846082459332233862955144),(654,9150490359409638965264),(655,72544293960510362747142301),(669,1540353673946251286),(672,1860038329325281306),(677,1794203),(682,8276094662233603991441753449431069),(685,12987016787980898795549),(687,262472305979671133941301526556),(688,307041169708493860410606764060),(709,262472003637517751443241058334),(713,5679245544697083730338796531679238),(717,36574175444402937182822425),(734,15436906723),(736,34155881083301065054822429),(739,1603336997580382213),(740,107599010140684363212816420),(742,139104060407996),(747,4103783616181501405210665080128691321323200529),(753,19647258394216945212899348),(754,113260906135695),(786,4612194980714175078429),(803,8486371573100229017768),(804,9298199470571309670533),(805,277331515939669825596911108140),(806,89464348029149190027550728),(811,309519165997544756919495245870),(814,13429734148748914294828),(815,12952928342),(823,9150665990448251215913),(824,1135039063399366828),(825,5132068672287477190466749028606097),(826,1135039063399170220),(829,111225344837137533896097839),(830,8855265905133464199280),(832,1085494518957596873),(833,1085495069049110703),(837,344406966077662712247177874311206113574999),(839,326710787595978910934708934924408722735250),(842,54504919637412299927881254596147462193),(845,567039409736288017928881905797),(866,10671595667),(869,337598826436751822682979120714882463555609),(870,7342605876639214878855),(880,309519165960709828213360525348),(882,8560329674634894262425),(883,5091451855366102777275151107399836),(884,557121078272726585324201902213),(885,139101375758517),(886,76473007717346079250292900),(889,240188175608732311526922518545),(890,16779067539),(912,84122774044758),(913,1873533183140954144),(914,1787965337157812228),(915,103669558433004410817028104),(916,1751958533056086060),(917,1823994134176776196),(918,3318039),(919,99516138307731),(920,84631596590082113220583432),(921,871608923411475771952847912968),(922,87421711728787),(923,130856783405215),(924,3514653),(925,11843318661460032880688),(926,881519697280694527320983674912),(927,178283314408939000453610389508),(928,3318025),(929,3350797),(930,3481873),(931,3547409),(932,4464580475937247166496),(933,1896106160080879717),(934,99135754491495030840434713),(935,905331839077220404),(938,113263121064070),(940,3514649),(941,3547417),(942,262470492037476332793191841836),(943,3547421),(944,3383583),(946,3547423),(947,689131017068421206),(948,3252517),(949,8855419053362740609158),(950,1085494517682479270),(951,8855450585157538005193),(952,1035923583082487951),(954,3449129),(956,279796513545776008663348224020),(957,3547433),(958,11806425149670160670752),(959,6247229765882061438275931940732934),(960,1783483730447679532),(961,14499618272979467206722),(962,1819512527466643500),(963,1842030525603495980),(964,76473782543651417588236445),(967,229252201357332),(968,828750302635163671),(971,3547445),(972,1657386792460812336),(973,936859236700397701),(974,8276094665860639745236720700375072),(975,15089828501747556081668),(981,3547457),(982,3187055),(984,3252549),(985,10330361345906179227665),(987,16712007833),(989,4169450589554852831249),(990,37783101241484723941089312),(991,89464347903039054343880729),(993,14942340130748496445506),(994,28455149672),(995,14610298737421724516418),(996,15385071003414905135145),(997,623997044287571273169042481348),(998,4464621028124498665492),(1000,1135026966690889852),(1001,72845418376549429549342860),(1002,89464679944432381115809817),(1006,1080944183911415920),(1007,58337533764408135539343493),(1008,8560027896621925318728),(1009,53199193175658590463164552),(1010,80273342496854),(1015,3514721),(1016,1035908187637710935),(1018,3023205),(1019,3449189),(1020,1391669466240679972),(1021,1711436585125765173),(1023,16174252118),(1024,684627416702812184),(1026,1008886589873487968),(1027,62871558931741709610090631),(1031,3481969),(1032,810728206269186100),(1035,657604719426961424),(1038,3088705),(1039,69520245219349387025907865),(1043,8523265057948509159574),(1044,1878056573507805204),(1046,235299515310100),(1047,864775251229179968),(1052,107598382910851808959569961),(1056,1387164214594281513),(1060,1134992872366907445),(1066,104465752727702),(1072,548888),(1073,16711589925),(1077,138554573168781),(1078,1026930674324283433),(1084,96718677692073663508422681),(1089,1085493419378811016),(1094,8412544059460740776073),(1100,12987070831177568067609),(1104,11806208975238309601309),(1109,711649014467035166),(1115,119989097659022580941733892),(1119,136901949825159),(1120,69219342092158518741434525),(1121,1013422626637562001),(1122,15168397490),(1123,111225787599526599590420497),(1124,3651220003732659028513435479777312),(1125,1878056573977665577),(1126,309519165960660268822827343897),(1127,1117012568181407864),(1128,1130509071935774876),(1129,128107199135909),(1130,4612194975767178092576),(1132,127005942497455),(1133,11806353092076122742801),(1134,262470492037476336092465086468),(1135,12886237208),(1136,1445714860993978404),(1137,257506036793989633953746829320),(1138,8560302670631463428232),(1139,1878060425221546020),(1140,12987070831176628936736),(1142,309519165702428384634585186336),(1143,12987070831176427577376),(1144,1139537711398584407),(1149,8892362091551219843205),(1156,7674638256168252801037),(1162,887298197302730884),(1169,106114013405334),(1174,1116976830361927800),(1181,12987016787982040137801),(1187,4612194980714644938793),(1188,136354877866071),(1189,123710025072775),(1191,16644882519),(1193,828760199515095190),(1195,11806353092076256960529),(1197,1116972980930379896),(1199,990902431021072549),(1205,10330568516986596392967),(1213,69521536464407450164109462),(1218,126458870366295),(1219,6567788573550717419548),(1225,89464680084040120937947153),(1230,1657456611449176144),(1235,89464680084053315413131272),(1237,57430876234641815261855886),(1239,111225344855152482161532945),(1243,626473226892776309469433274421),(1244,9335174022961997086807),(1245,11363649248705133256724),(1246,779213455983091866),(1247,28412966809682178847457300),(1248,14765301893),(1249,15369732229),(1250,12618009843414641926166),(1251,869298094323679385),(1252,869294245831483545),(1253,3383639),(1254,3416445),(1255,37783101264009320020279328),(1257,4612172460519766851616),(1258,4612140935322375135264),(1259,131401304367238),(1260,1071984270166614182),(1261,1802459),(1262,66498963579883554308505740),(1263,2056412),(1264,14094508165),(1265,16845971589),(1266,37783101313563760603562032),(1268,1135030265091489948),(1269,119858781192347),(1270,12618009843414641926169),(1271,7121159369465303056526),(1272,3121473),(1273,16711123008),(1274,7674552683927042113669),(1275,1589822351347335190),(1276,8486403092793753395252),(1277,136347764326464),(1278,8322482240),(1279,101166211129494),(1280,101167016435862),(1281,8707894651363880632489),(1282,7674732831760427630725),(1283,2892097),(1284,279803768797938281253037219872),(1285,13577884560991651110985),(1286,31133418915280303409061913),(1287,1013429776952729733),(1288,14765629641),(1289,8560329682882238136470),(1290,136902688047273),(1291,103366442524819),(1292,860287045972803741),(1293,104465953898643),(1294,716158662683574408),(1295,16980263069),(1296,99136086640974748803276808),(1297,12617973941),(1298,10330505479785952755729),(1299,3416373),(1300,154485410668564),(1301,13758963869),(1302,12819202210),(1303,2398346974700163596320),(1304,14765555891),(1305,8560320685028899356804),(1306,1013396238090027144),(1307,999887088878010510),(1308,12349366422),(1309,72846340961476933524832328),(1310,563003283292266521),(1311,3121509),(1312,16712007861),(1313,37782658519624205663019028),(1314,1720525),(1315,279804976653788186213557207060),(1316,1711436584387575837),(1317,176475643224084),(1318,905310946544763025),(1319,1040432680939102358),(1320,208922041360444),(1321,136901613223960),(1322,3449161),(1323,1044928033289609351),(1324,2629929),(1325,1044961022799585444),(1326,4868332964281059952614886513688712),(1327,14027432132),(1328,136904768299161),(1329,1605725),(1330,5030552625516973389041000359534712),(1331,711652310518341665),(1332,544759510679549847462653173906),(1333,1008859096579031064),(1334,257520848017045989606123896840),(1335,257520848090832965900962103304),(1336,76171182117838041390874820),(1337,1139514621721690274),(1338,279807093712985176152765308945),(1339,13614165527149926465572),(1340,229256563753020),(1341,194072191664188),(1342,4612122918174146920480),(1343,76171182117838041390874757),(1344,309519165702428384634584989728),(1345,229256563884092),(1346,11990861078954968186946),(1347,12349513892),(1348,9335097462319832735945),(1349,101167217918013),(1350,137454121795771),(1351,89464348029142593159110694),(1352,842267699459670166),(1353,828750303037956232),(1354,37782916796576829731733536),(1355,12987016787981905764384),(1356,4612122919274463854624),(1357,101165338525729),(1358,1711436585461653596),(1359,138000387637410),(1360,4612172442925433061408),(1361,4612172442924828983328),(1362,1441249191900184608),(1363,3514697),(1364,2292169806059954773563903186337800),(1365,113260906021007),(1366,96718234826099057001496593),(1367,12147957910),(1368,12987016787982039638033),(1369,7637744768020833730696),(1370,99135754491495030974652441),(1371,2150098845719631791801134055735300),(1372,136904768397465),(1373,10330613552982870114321),(1374,62569032400989367489888392),(1375,8892371098750475092164),(1376,132506655170695),(1377,869298644079460514),(1378,99136086609449551411879944),(1379,99136086609449551411879961),(1380,1031425481885720733),(1381,16711590052),(1382,257520848017045989605989679112),(1383,544997683828957251),(1384,1080989268317118505),(1385,76169411045734638519992476),(1386,15235514564),(1387,851279847053607069),(1388,37782916774043986845630496),(1389,279805582297411222430007156758),(1390,111225344864161882050142249),(1391,3023201),(1392,279807093712985204193264795680),(1393,279803768724151307705702940680),(1394,136904499495012),(1395,16711123056),(1396,14698143901),(1397,18135842811238431282331656),(1398,60148044490977614657822788),(1399,89464680070542517336350758),(1400,13614165527149926465544),(1401,72845455265533977341075592),(1402,2924841),(1403,1044962122512515238),(1404,101167217918125),(1405,3481929),(1406,257515709381291294091886379016),(1407,279803768023161519357078741012),(1408,29319661214948090383171606),(1409,1265547233580154912),(1410,756683907134595081),(1411,136901949825174),(1412,9335097462319832473769),(1413,62871559003799854209179781),(1414,6789217068525882196125),(1415,1121523316177813670),(1416,279805884528888644087987830792),(1417,3481897),(1418,623994323909329235075456016580),(1419,10330505465492771381255),(1420,16711647413),(1421,4612100385331260817440),(1422,130856582103199),(1423,86871620378757),(1424,3579060201952221798408),(1425,3449113),(1426,2629913),(1427,8117414164280642871441),(1428,19647332181193240051105812),(1429,136901613502528),(1430,1040435979473903751),(1431,10330568530181138620424),(1432,15369773261),(1433,103366241099940),(1434,136904567234744),(1435,194067829268500),(1436,109413756452999),(1437,1044961022799282309),(1438,1445673074249875464),(1439,180758892994059742028757147670),(1440,10330505466592283009046),(1441,12953493654),(1442,137454927200415),(1443,10330415389651463372805),(1444,89464237222577360865640456),(1445,8117414157133750182035),(1446,2213847997219260776468),(1447,29319919505397767626555414),(1448,1711436585125814331),(1449,547227834528895546174341185669),(1450,10330613552982870097937),(1451,136904701452472),(1452,1040435979876712623),(1453,32040297616812779986280454),(1454,6789217068524942598277),(1455,34156213174254881670037540),(1456,905324690909896837),(1457,1711436585461653564),(1458,106114818711702),(1459,14093983877),(1460,14765072517),(1461,136904701681848),(1462,75564874335441879278280861),(1463,106115221569702),(1464,8117414171977224282269),(1465,121509860581509),(1466,8043721778971679006760),(1467,1040432680938946695),(1468,549697367230418014353709252753),(1469,130857119236286),(1470,9298023808193663434908),(1471,1031425481885761669),(1472,137451705065567),(1473,1080943079768596521),(1474,1445724207446794300),(1475,70125113858433385780805764),(1476,828761848782536854),(1477,8117414159882596360325),(1478,12148007065),(1479,8523328117690885988497),(1480,68010194866584508416868499),(1481,12349513891),(1482,132506655170758),(1483,8855301925678172479529),(1484,136899936379033),(1485,4464580475937247068192),(1486,9298059818841827450941),(1487,1080973873006977129),(1488,16711753897),(1489,125355601207437),(1490,1585320401457225760),(1491,810733703222796349),(1492,1679539),(1493,15436030038),(1494,1878069771674361916),(1495,1661896989560578108),(1496,309519165813126853029454643217),(1497,810732055700734004),(1498,626473226892253885865344344117),(1499,29319919527907518755242016),(1500,106389641527147772022104089),(1501,37783101282017120587423776),(1502,1044962122311188615),(1503,99136086640987943144554504),(1504,116010826244260),(1505,869296994543485073),(1506,123314603042287727034376258),(1507,1139540462862303411),(1508,539803519761609985081052635269),(1509,111225344864159682825822285),(1510,10330361346456203501573),(1511,12986944727639021322271),(1512,3023129),(1513,19647332235236435579551764),(1514,1117018059497611305),(1515,869294245563105442),(1516,10920940888539839766533),(1517,12953551029),(1518,12617949348),(1519,14905446628855839596585),(1520,119860593524822),(1521,7674777890300112208007),(1522,12987016787981905797152),(1523,16979247168),(1524,2271892346101135253292025345753104),(1525,208924121587772),(1526,869298094524989600),(1527,1802419),(1528,74962256325242260932788414),(1529,208915598762076),(1530,1711436584052072507),(1531,1603340298196131876),(1532,99135754568059523376398344),(1533,132506722295971),(1534,1008928926910234782),(1535,108312969494662),(1536,11806479192865621934111),(1537,34155733401252737667211269),(1538,623997346814183088106639982782),(1539,89464348029139843910148101),(1540,4464580457792821968916),(1541,6936696433976968110220),(1542,17614238560735380151456110419145769004),(1543,1085495069048881318),(1544,1337626270712234020),(1545,4464580475937112850464),(1546,11806208967541325561887),(1547,1135008823070654488),(1548,257515709381282286892631638024),(1549,16846127300),(1550,9187519003378930417736),(1551,309519165813126863475016474677),(1552,11363757328497979400217),(1553,9150670547930928717944),(1554,136905372786872),(1555,125358420066436),(1556,1648378493358686247),(1557,12101960436988187844616),(1558,4612122919272316141597),(1559,76472675441733133778788497),(1560,99516943638678),(1561,257506036793998641153001570312),(1562,136349643104280),(1563,111225787599528250737033264),(1564,1126021966526472382),(1565,8855446076609772716231),(1566,12987070831177568362525),(1567,138001058799780),(1568,1265564827913945120),(1569,279807698175895012607363776544),(1570,1878060425221546052),(1571,564557484106178380711456907418),(1572,1080983771162443888),(1573,1013416031379726472),(1574,8560226109437932347527),(1575,8117490733720645378193),(1576,12986944721041146249247),(1577,1121527164670107874),(1578,1711436585125814325),(1579,122608969900183),(1580,23690420328),(1581,905331838540906661),(1582,6789217058628868055173),(1583,1121523316177797284),(1584,14056855885013754445856),(1585,101167016386695),(1586,4464621025928227135520),(1587,828750302635237509),(1588,111225344855152483302383633),(1589,63778253305456582278062212),(1591,905324690440110213),(1592,101165808427143),(1593,8412544059460740776068),(1594,62870636653085369849487496),(1595,9335178527112722612397),(1596,8302025738900263403679),(1597,12986944724889504325663),(1598,6789122479188201316485),(1599,1121526065091354820),(1600,7464543298107294035887320063410245),(1601,52896666541324006669254792),(1602,1121523316177813639),(1603,12618036868861838041110),(1604,99136086636478846428848196),(1605,104465953898535),(1606,1121527164602982497),(1607,477902286077402023408285507729),(1608,125908847050953),(1609,279807093676109723846278717476),(1610,1126026915805282482),(1611,4612194980714980483113),(1612,12986944727638283100185),(1613,544991084275998761),(1614,14765596805),(1615,756683909819277361),(1616,1044962122311262409),(1617,13909313446075121041416),(1618,68010194853064910488985750),(1619,66525352976425),(1620,70126147096801536703266948),(1621,1040455772629680294),(1622,15369650377),(1623,1139548160517439645),(1624,86441664369572614550757395),(1625,136902687924377),(1626,1121499673456427161),(1627,1085494517279801510),(1628,76472970796813792199090228),(1629,71637304344289428509073540),(1630,99136086532888357612363801),(1631,1387144422915022873),(1632,8892375592454497796232),(1633,1139548157295960173),(1634,15101214877),(1635,8302034745000006516893),(1636,15369732297),(1637,1802387),(1638,8892362091551219982469),(1639,126454306889756),(1640,15369576595),(1641,1040457421158686884),(1642,65894058146376852752597022),(1643,1013430877135978650),(1644,111225344864159680946511889),(1645,995397782834733202),(1646,136904701313193),(1647,2695489),(1648,111225344864159681416273961),(1649,15435751491),(1650,68916188137913343383117974),(1651,1605779),(1652,72845344589573134576918664),(1653,8560329696078257004680),(1654,11806353092076257116189),(1655,12986944727638753157151),(1656,139104396026057),(1657,8892375602350102446216),(1658,9335083949869669654692),(1659,136904567234713),(1660,1950094376806252576),(1661,15975389310328519335968),(1662,36573843402994766131363857),(1663,262474118335261271873208705030),(1664,98967322140813),(1665,97867676246166),(1666,1044961021792952484),(1667,116009618104470),(1668,8523301073000156242055),(1669,16711983273),(1670,72844459150362295791755409),(1671,15436316700),(1672,106113610752150),(1673,12080586804),(1674,206716307120201),(1675,981897982155882520),(1676,1013429776953188487),(1677,1080985420429500528),(1678,716158662683459719),(1679,8449626711987856973988),(1680,619042563678369192688057835670),(1681,138553901154391),(1682,4612122919272651685917),(1683,89464347903048400192700433),(1684,61151627840759837748313717404443615249),(1685,1337628469937086500),(1686,8560329705973391605894),(1687,125908712800453),(1688,12986944727638752878617),(1689,16712007849),(1690,89464975092337560468619289),(1691,8264843959344669401113),(1692,36573843402994766265679897),(1693,131406807842994),(1694,1126026915335233695),(1695,136354475016279),(1696,16644833376),(1697,15033376864),(1698,16711999657),(1699,8781695141205238923414),(1700,1026913079789002789),(1701,29961965646353279914391515904291907012083186728964),(1702,9335137994714801275044),(1703,8892402627796626940069),(1704,119687567288493311217205314),(1705,111225344864159682557190192),(1706,1008926177124515936),(1707,3468379739159299039239),(1708,8154384229017440518280),(1709,1067474069577007261),(1710,9187334327205899813014),(1711,125906229338245),(1712,1126030763625906338),(1713,11806208974137992618001),(1714,8449347462419258081413),(1715,1387177409069359124),(1716,8486358059002610696360),(1717,136904567095465),(1718,1062975421308903557),(1719,12148048025),(1720,1026920232118329476),(1721,127006345175209),(1722,30527775292244086824968224),(1723,20771337592410081520240230993746149422),(1724,11806353092076257017881),(1725,89464347903039054343864345),(1726,33551602663459632861003820),(1727,279808000370424893023302664236),(1728,69823804943402543954854023),(1729,1387177408666705956),(1730,14610298723676822274079),(1731,75566055012632637669105814),(1732,71335072983970160288530573),(1733,12752191651),(1734,106113812078644),(1735,9297848146915528573052),(1736,1085497268072390852),(1737,7464832940408710983637451789680681),(1738,981897982156111924),(1739,855785095411523719),(1740,815237304728928284),(1741,111225344855152482161532969),(1742,32040297639337375192899590),(1743,14020390286112150356075),(1744,869299744128016546),(1745,981897982156013608),(1746,76171219011326188675735708),(1747,5756032705080064180249),(1748,725163654659670032),(1749,5608458752490387791896),(1750,10330568516987066195975),(1751,53199193144132843315757192),(1752,10330320810210796642311),(1753,62870046294216368882516103),(1754,136904701190297),(1755,549697972062271710891632468118),(1756,123707407458457),(1757,1116980128896811128),(1758,11806479192864883712017),(1759,126455917502516),(1760,1040442025512673415),(1761,105016045478050),(1762,58035486826500206619902108),(1763,594283460661206683532781674650),(1764,8412526014271543156788),(1765,9150301217023463555192),(1766,9150598490336890331256),(1767,1117015316825890936),(1768,1950127362490671124),(1769,58337681405931764137042065),(1770,623994323909329235073576566948),(1771,127558852608163),(1772,6789217066326187851933),(1773,2150175607069896720337864199553028),(1774,3023169),(1775,1044962122310926447),(1776,309519165813126856878282293316),(1777,136904633532480),(1778,6641544022998964535348),(1779,1013431426018943123),(1780,1697925783357923348),(1781,15975272216736261414920),(1782,137452846440607),(1783,10330505479785952739345),(1784,72542338380399187759144983),(1785,1387212595857367081),(1786,1117016417612955768),(1787,981896882443313287),(1788,106389051208812818512216095),(1789,8560325188629600206982),(1790,29319845686888028388589600),(1791,26296092093637178211598355),(1792,7342632901535245418628),(1793,7674777890300112265352),(1794,12987016787981905371153),(1795,34154847921514998585786385),(1796,10330568530181138620436),(1797,828760199112368275),(1798,8117553768722198667404),(1799,111225344864159682556985361),(1800,11806425149670294814737),(1801,11806425167262682431505),(1802,14698561693),(1803,62569327548896197049720968),(1804,136899936329878),(1805,4169401061503622692881),(1806,74959267587870612826202232),(1807,1661864000654540832),(1808,279807698323500492044639010848),(1809,99135754568056224505733137),(1810,99136086609449551411879953),(1811,128452537793668148296753200),(1812,851279296895164548),(1813,9150666049822886010953),(1814,9150490368207477612664),(1815,8560320698774204096645),(1816,124809201172684),(1817,36573843402994766265679903),(1818,5030582337589516297595698359279736),(1819,8781695141206782714022),(1820,7121271972651402051746),(1821,8744603462786767626394),(1822,1121484278817038472),(1823,257511174986999933356833144849),(1824,17613609744135224265723279428187897860),(1825,14765744324),(1826,497707513021960159250791596084),(1827,68009751991577410062631048),(1828,111229919670200760267186217),(1829,2292152471877090238220027570757657),(1830,1000352269977598010409617891360),(1831,75566719199019674828529817),(1832,71334740861516989099909265),(1833,29319919473864323226796049),(1834,905311496300576901),(1835,74959046177398833338679416),(1836,138001461330070),(1837,10330469431197724491796),(1838,67103463518288104782012566),(1839,139104864895072),(1840,702645111263600673),(1841,720660063086321797),(1842,136904701681871),(1843,123616834497173789994262572),(1844,15089945617330784911409),(1845,16174571640),(1846,106389051217816168939388937),(1847,1445711009280237588),(1848,29319661219429147404869652),(1849,101166211129497),(1850,8302034753246746378385),(1851,119687825583426245512011807),(1852,4464440851152645595156),(1853,122105418783588687511167017),(1854,8781690636507039613100),(1855,8117414157133615865989),(1856,116011228922022),(1857,67103020796430335752716433),(1858,68009715161141307633746065),(1859,127008962584740),(1860,1139536614974398628),(1861,9150485859658302169097),(1862,1013431975908999325),(1863,2213847997219529236502),(1864,30527775260712291088408584),(1865,84628017435291377369079833),(1866,5679688767732671858479633814249497),(1867,126454038454296),(1868,2150158270771006118245676664365097),(1869,8486204919017993150497),(1870,9334957813893248032921),(1871,126456722808896),(1872,8892168410377017901201),(1873,8855301950424768430248),(1874,8560226109437798195345),(1875,4464621008333759127584),(1876,123615875086324775648419849),(1877,10330415394599735599109),(1878,11806208965891655467037),(1879,138555176222816),(1880,1062975420302393508),(1881,12986944727088997072925),(1882,8117396143834349502596),(1883,1031438677367398553),(1884,8560329695528098078856),(1885,15089733919008555704326),(1886,8449545644995675234440),(1887,1031448572972048548),(1888,65894242622850079749456006),(1889,1044949476249731207),(1890,8302025738897511932049),(1891,1085487370991116421),(1892,126457259679816),(1893,1589826197825953833),(1894,111225344864155832655675433),(1895,12986944728737795022865),(1896,309519165702428374188352077853),(1897,111225787599531549271654441),(1898,12885893184),(1899,2150158270771006118226982751887364),(1900,711647910324084761),(1901,896320791397974151),(1902,1335417),(1903,1135030266232430748),(1905,37783396443433098956505117),(1906,11806479192865823432752),(1907,1004424226965717044),(1908,279805582297442755326731616278),(1909,1013413280990077068),(1910,9335083949870273822884),(1911,132506520723619),(1912,12080439348),(1913,15436513332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30ec26b89f51dbd 0x1eec42280310eaa 0x24644dc89290ca2 0x1c6da88f50e12) (w 0x18744928617123a 0x106c3db8623122e 0xc65d9819b0862 0x229c63d8adf1b35)) (q (w 0x1bf438585991222 0xd3457685ee8333 0x365432886870332 0x246420d84311252) (w 0x32e435786b30a42 0x13bc018852b0a62 0x188c48e8925122e 0x1edc2f886170c3a))) (q (q (w 0x246c6da88f51766 0x380c4fa40318e12 0x35620ccc08b09fa 0xc4779419b88a2) (w 0x12b637f89288347 0x1d343df8b170b25 0x244c433807303a2 0x23d417984ef0c22)) (q (w 0x295440a877b0eb6 0x2bd41314527901a 0x29ec2d145478b86 0x1eee38589268eef) (w 0x73c55d84f51881 0x26e63318d909253 0x39e24e8c5630a55 0x136c16d49e7838a)))) (q (q (q (w 0x18e031872485b7 0x57c2bc44db80d6 0x69e6f281a702d6 0x14546cd8e651b91) (w 0x27e44078707124a 0x7046778a6d0fda 0x2444253855109be 0x245c49384ad0f76)) (q (w 0x69c40849f59236 0x39404180e900ee 0x14b2072c4a71dce 0x27e430e817f0d66) (w 0x249c5668a6d0836 0x133c0e9891b122e 0x137c422831b0a2e 0x1eec48884a70aa2))) (q (q (w 0x27d445340e99236 0x3a404780e511ea 0x249c25686d500ba 0x3a662c85aa81cb) (w 0x69e5ca8ac10ea9 0x246a28bcdc70df9 0x164c3a6461d8b66 0x36422c9c0731b5a)) (q (w 0x19446cd46658cca 0x18ac492891d13eb 0x12b426f85f10d4e 0x344c3dd8911124e) (w 0x29ee383892494db 0x2bb66898707124d 0x15142f583451a75 0x39943e58d9508ca))))) (q (q (q (q (w 0x129c5b58c8d0b76 0x249c25686d50c3a 0x18144fa43459a26 0x2bb44928345123a) (w 0x23d453686bf123e 0x16ac3f6880f1742 0x18740e884df0aa2 0x1eec4888927095a)) (q (w 0x75c51b43459a26 0x145418d84d11dbe 0x45c4538707094e 0x3b9c0398b41165e) (w 0x1fcc3ad859d0daa 0x74426f85510b56 0x244449384ad0c3a 0x119648b8d130f76))) (q (q (w 0x23d41b48cdd1b7d 0x249c1a284650a8b 0xa4418d43459a26 0x17c476f8a5301ca) (w 0x18742ce87b70d4e 0x344c49384ad0daa 0x54a072c34510ce 0x1edc072846d0346)) (q (w 0x249c1a28a5310ce 0x24472240e59a26 0x20cc4078a6c8347 0x1edc50a86df11ea) (w 0x247432881a3174e 0x249428a851b19ee 0x18742ce84a70aa2 0x249c3dd8911095a)))) (q (q (q (w 0x1a9c3db42919a26 0x219c52980e50522 0x3966898927068a 0x32b421486b30f95) (w 0x39607289188523 0x36ca18dc08b18d5 0xfc222434580ee 0x1eea222c45d08c6)) (q (w 0x112475e44658d76 0x3114405446d8102 0x18762bf875c8a37 0x3832353ca1d110d) (w 0x18c3e347cb8ad2 0x2f0c1d7818a80c7 0xf4c6bb418b8602 0x7446008d7907fe))) (q (q (w 0x28762708c5093eb 0x28de2dd861b1611 0x29b637e86b1069d 0x26aa403c507100d) (w 0xf5e0eb8bc307ae 0x377a4d5c6130d85 0x2bb613186990476 0x224257acd890971)) (q (w 0x2464584c871021a 0x2ece61a8870962f 0x30e261dc1cb1a49 0x12e261cc75509a6) (w 0x2ada620c4310152 0xba455bc119023a 0x1eac3ad83ff0286 0x6e44d58749104a)))))) (q (q (q (q (q (w 0x4743924c458c26 0xf443944c598232 0x112c5de472987a6 0xb6616c8356977b) (w 0xc7c2918a9f0d71 0xa1c14680150b76 0x174415b833e98d7 0x8041494c6d845a)) (q (w 0x16ec00a8c6b18da 0x3bbc6eb4c6b863e 0x104a65cc01111d6 0x8c466ec5d31676) (w 0x17a42f38251082a 0x349665c8c6b0b76 0x8c43eec2730fb9 0x28b266eccdd1a77))) (q (q (w 0x17ac02b835718da 0xc7c2dd8cdd04a2 0x349433f8cb918d6 0x184c65189aa98d7) (w 0x444754c6d80e6 0x342198eec8023 0x142472344338462 0x21942eb883a91d7)) (q (w 0x23f43be892e9947 0x2cf659e877c9973 0x2c160a18b051971 0x2ce41a983dd0269) (w 0x32e618f8359069e 0x357c1ae8e0b1c01 0x1b2c45d4d25863e 0x25fc43e890d127e)))) (q (q (q (w 0x2582365c61b0c2e 0x23fc438897f18da 0x21f412588ba98db 0x15c09884148497) (w 0x8c411683e706ae 0x1af44d84d59863e 0x31ac30a86171aef 0x285c6d0834e9b13)) (q (w 0x32e618f83591972 0x31ac30a8d8912f9 0x36861418a2c9b13 0x32e430b86bd0495) (w 0xd3c30a80111a4a 0x36ce18f8c6b0bc2 0x10d432486ed0a61 0x12046d98131082a))) (q (q (w 0xd5c19b80570eaa 0xc7c2dd8da1069e 0x185400885e10c32 0x4c46d946ed98d6) (w 0x1d542408649082a 0xd3c1ab833700ae 0x29cc2f08619063e 0x31ac30a80110dda)) (q (w 0x1b0c40e83f69b43 0xfdc66f845e903b 0x21f4486896f00e6 0x70c77143f7903a) (w 0x24344878865110a 0x175420d83f705e6 0xdfc149822d056e 0x2b5c5398da1079e))))) (q (q (q (q (w 0x17c42dd838d0dda 0x10e430d86170c32 0x185400885e11a4a 0x1b2a1bfcd8918d6) (w 0x349465c820b1ab2 0x31ac30a80110bc2 0xc7c1bf86bd067e 0x1eb4614869886ff)) (q (w 0x12542ea87af0c9e 0x2ad4105802709c6 0x2a9c40787d51af6 0x209441188210ef6) (w 0x31b4179841b0d86 0x23fc438897f12c2 0x16ec2ec85bf06fe 0x186c30b86190be2))) (q (q (w 0x442f08d250872 0x9e6c48c6b0c2a 0x9c1bfced5127d 0x178469286171972) (w 0x9e63586150022 0xf0611683c1067d 0xa4c73e824f05b1 0x31ac30a8011063e)) (q (w 0x70c41e42d9804e 0x20943d583ff0412 0x328c43743f78d86 0x2c4c57d880f07ee) (w 0xf1a1fbcc9f0f8a 0x26d444e87d514b2 0xfdc43e890d12de 0x1af449f43f7993e)))) (q (q (q (w 0x12566bb897c88bf 0x16dc07a837f07ee 0x215a1bfc71f0b66 0xfde485893d1ac6) (w 0x340c11d837f1995 0xaa415a809902de 0xd641ae838d077e 0x8b457c83c1067e)) (q (w 0x1cbc1c4854d05b2 0x185430c85f1063e 0x24635861b0c2e 0xb662dd86f5001e) (w 0x1eac3ad8b0507ed 0x1df45928e9486ff 0x24344d8893f1176 0xdfc41286c312fe))) (q (q (w 0x1af4438437f836e 0xdfe1bf8bb28713 0x2b0c1e0c2d71cf9 0xd645ed8af9075a) (w 0x31ac30a8011063e 0xf0414943ad804e 0x285c57c83c18706 0x31ac30a8011063e)) (q (w 0x16ce2dd86f5004e 0x9c1a5801104dd 0xe0c635861505b2 0x17862d985bb0dea) (w 0x133c0fb85b51721 0x1b9c07780eb085e 0x17841df82a9056a 0x26407e86f50a46))))))) (q (q (q (q (q (q (w 0xd2c2f782db0012 0x3c01385bb0b66 0x4a409883ad06fe 0x185c30d82d9022e) (w 0x31ac2f886190c2a 0xaa6469833e8133 0x1864291831f0132 0xe34154409998d6)) (q (w 0x1864291831f0132 0x1b44137409998d6 0x17bc367838a8553 0x1b9c6b6841304a2) (w 0x8b419f83bf056e 0x1854008831f0b76 0xb6604c802718d6 0x31ac30a80110551))) (q (q (w 0x16ec18f86b9004e 0xe0c69d833e85b7 0xb6c2ef82511cfa 0x9c635861505b2) (w 0x16ec18f86b90132 0x441338e7c85b3 0x99e6358615004e 0xb6457c83c10675)) (q (w 0x4418f85bb0d72 0xb660138c6b0c2a 0x22ba16dc5730ddd 0x3a4c4b6437f8d7a) (w 0x23fa1c1c97d1216 0xe0c179838b8d7a 0x1d6c3d581b907fe 0x1df21e0c6c3104a)))) (q (q (q (w 0x219443d885d0366 0x1b0c41287ab0782 0x82c19f838d0762 0x104e35e89608783) (w 0xe0c1c582f31a6a 0x1b0c412875b0ef6 0x17c418f83c10712 0x31ac30a861b0c32)) (q (w 0xe0e1bf8ed504ce 0xcfc744838d0541 0x22ec08f81b90416 0x21f4486893f0d96) (w 0xc7c2dd838312fe 0x31ac30d86170c2a 0x2c8c10e42a1804e 0x70c1e387a50eea))) (q (q (w 0xe1c19f83b1113a 0xc7c19585d90b7e 0xbcc30c896f12b2 0x185c4d8861b121a) (w 0x3a2210ecc6b0c2a 0x24fc10e89b50d16 0x185c2dd897f10fa 0x99c04c802718d6)) (q (w 0xe0e1708280843b 0xe1e17382ef0501 0x1af447f89a712f9 0xf0436d89408783) (w 0x120421983570476 0xcfc1c6864f0a42 0x8c425b803500ba 0x2734412877b0c36))))) (q (q (q (q (w 0x105c6b686c31036 0xb6404c831f165a 0x10bc2dd86150022 0x3b521e0cc6b0be2) (w 0x8b468f4433875a 0x2cb409782a08b67 0xc7c1288a2d06ae 0x16cc63586150022)) (q (w 0x16d61d685bb085e 0x17864328add10f5 0x1af40a181c31121 0x19dc3ad880f0bc2) (w 0x17bc21988251042 0x17408b834b0d86 0xf9c1d880350782 0xcfc32784b7043a))) (q (q (w 0x8c46b68b7f0542 0x99c2da84171abe 0x17c418f83ad05b2 0x31ac30a80110c36) (w 0x10bc2d98099004e 0x6e4440421d8b76 0x1a1c46280128543 0x87401382510bde)) (q (w 0x2dda013c5bb063e 0xecc13342d9825e 0x35b4324833f0cd6 0x87401387dd0462) (w 0x31ac30a831f0b76 0x2be44a940278132 0x39dc1fc4099863e 0x33d210ec4db07fe)))) (q (q (q (w 0x2e0c5cb422d845a 0x3a2471482da84cf 0xd5c5168a3705b7 0x1b2412880270b76) (w 0xd8c5f643ad8cd2 0xece69785ce8763 0x2a4414943c18cda 0x334c10082230867)) (q (w 0x284c59c45b38c36 0x15c128836b0c2e 0x2434337896e8b6b 0x88c52b45e1973e) (w 0x4a144c61b0512 0x10cc2dd87dd0782 0x15c12880110402 0x12c429743c18fba))) (q (q (w 0x16c42d785ad01da 0x10cc744871e8867 0xc9414982dd013a 0x39641ab86fd0d6e) (w 0x9c2dd8233145a 0x16d4029804d0026 0x15c49180110512 0xf042ee87dd04a2)) (q (w 0x9c2dd82da8867 0x10cc33680110512 0x15c1288e590026 0x10bc57a42db8fba) (w 0xb6c38f85af0b5a 0x9c2dd8e590dfa 0x248c2da80110512 0xf042ee825100ae)))))) (q (q (q (q (q (w 0x1f7400984330cda 0x1e8c5318a7885b7 0xbcc1e0c39d1dca 0x24344d889b5127e) (w 0x1af44c045ad924e 0x16c617983c10b5f 0x26240d98a351135 0x22e41ce8e330e92)) (q (w 0x3ba2d8c5b11366 0x327c1e045dd94be 0x3b542d8890b121e 0x34042d685dd1a26) (w 0x16ec1d685d5054e 0x1784029804d004e 0x112c2da80110512 0x1f7412880571246))) (q (q (w 0xd0c0a942898cda 0xf3c1f8842f0512 0x134009843305b6 0x2bd2144c7dd00ae) (w 0x12d425b84b10956 0xde43368c7e85b7 0xd5c70083df145a 0x440138d2f1752)) (q (w 0x1f7402b801304a2 0x34bc2d942898512 0x94400880570512 0x113465542898fba) (w 0x1484296434384a2 0xecc65d8c5e875b 0xf0630b85bb1a5e 0x2432219c6230f6d)))) (q (q (q (w 0x113643284330716 0x9e4166c3250599 0xd9c04a8a4f06aa 0x36f2255c6270dca) (w 0x157458d44b585e2 0x227442c898b05e2 0x6c40ea81dd03c2 0x1a9c45344b7873a)) (q (w 0x53a2d6c3a3073a 0x1af445d8927096e 0x19922d8c43300fe 0x22c40845b38852) (w 0xe745d385ad0e6a 0x12de25b89268b5b 0x2134178839f1b79 0xe7e48c89751122))) (q (q (w 0x1cd42d68a4d0d7a 0x2e340c8800f19a2 0x111c23a45ad825a 0x53c0ea839e8b6b) (w 0x24641ce808b149a 0x342468e839e8bbb 0xe742ee87e500fe 0x4b45c686bd1232)) (q (w 0x7546d2439f8b5a 0x8cc04588fb1caa 0x173c25982b314e2 0x186474384290a62) (w 0x71c6ba45ad8b76 0xbc44ad8735113a 0x29340a788590116 0x265c25b85b1073a))))) (q (q (q (q (w 0x16b41cf897f124e 0x4b40c886d504aa 0x12aa045cb8d0866 0x4b4045844d0492) (w 0x22e1fa813711be 0x1b8c16084990eb9 0xa645fa83ff07f2 0x2f346d687248533)) (q (w 0xd1e30b8346873f 0x16942d485531819 0x15ac4674433974a 0x5840d5444d8ac6) (w 0x55609681548933 0x42255cbfb0021 0x4225bcedd1cd6 0xa1c3ef45ad9dde))) (q (q (w 0x17760f28e848b63 0xaa20aac1df02a9 0x75c5bc42a98d5a 0x185621d8b008bc3) (w 0x2620c5c1ed0315 0xbc471f40999726 0x19960dd8e708c93 0xb92334c1071bfd)) (q (w 0x74c379427f84fe 0x9fe13f82ec85cb 0x1a52176c60b0721 0x1cc62243918d26) (w 0xa665f982988cd7 0x3522ebc2550bad 0xb3e07a80ed059e 0x19be487860f1365)))) (q (q (q (w 0x1a2e4358d5b0701 0x367a05cc0b90701 0x109c4dc46938c86 0x10161d084048d2b) (w 0x243a35ccedd1459 0x243a365c9990c12 0x2df2371c9710c26 0x14f436e46e58506)) (q (w 0x2dc33384b88dcf 0x1bb61ac8e38816f 0x32ba379c0ad100d 0xa3418b472f876a) (w 0x75472e4735850e 0x10c401a47ad8b2e 0x1f162b78c9c8f5f 0x153e0b185650a9d))) (q (q (w 0x158e29085631921 0x145e36781630a2d 0x363a3efc2110789 0x20760ff88078252) (w 0x27f2319c63314c1 0x187c228483d87ea 0x20f635e883c918b 0x5440ab8c5d100d)) (q (w 0x1b4c2908c9491f7 0x1a0414987d1064a 0x16cc2dd88f30d06 0x243c2fe89a30d2a) (w 0x17c433786cb0dc6 0x3a1c214827c8b67 0x6ec604427d8b76 0x15566a885548bfb)))))))) (q (q (q (q (q (q (q (w 0x26d2337c52113a1 0x263438486818b5e 0x23ec09b8c168d97 0x1b8e21c8caa8da7) (w 0x23ce09b8c170131 0x30944da85b31825 0x129c07782df0e6a 0x27a44a08d6901aa)) (q (w 0x7e456986e50796 0x27040c18edf107a 0x2be45ff838d1746 0x357c19d8981067a) (w 0x201c18f8129025e 0x6c4365859d103a 0x1b4c47981470292 0x112423b4149971a))) (q (q (w 0xe3410586e08797 0x16ce328833b067a 0x512365c02712ed 0x2b62369c13f1d52) (w 0x196e17483a10cb6 0x11fc370cbc511d1 0x1cd63ce85810afa 0x1fbc2d18b810d39)) (q (w 0x1e76410880f1046 0x249a403c2f71b79 0x20f6256881d9a26 0x1574474c7091235) (w 0x146c76948f3910e 0x17b429486770836 0x112c5de82510d66 0x32743118ccb1022)))) (q (q (q (w 0x20f42a886510c0a 0x1a9c02e8bbe8a37 0x31ec29888a70836 0x149c52a87ef0062) (w 0x13bc34f880d1026 0x9542ae851b122e 0xbcc41e86510c0a 0x2cf2018c9190aa2)) (q (w 0xc4474451b823e 0xc66898927123e 0x2322353c709124d 0x3132408c8870396) (w 0x106c2a3444b8896 0x11dc237823b00ba 0x365434384470bda 0x188c51584670ad2))) (q (q (w 0x181426f84ef122e 0x2794493883d0ca2 0xc4353891b1022 0xbcc41e86510c0a) (w 0x1eea018c91f1a26 0xc601889111a26 0xc22a3c41b0b91 0x1aec018446588ca)) (q (w 0x1a9e47988108bdb 0x4dc3538a530345 0x13bc48b8c69108a 0x244441e86511b36) (w 0x1c2448d860508ca 0x2a720d1c5ed124e 0xf8c2e1841b14c6 0x202c4e686050ca2))))) (q (q (q (q (w 0xc20d1c83d0346 0x10ec5fc40319de2 0x18ac018891c88cb 0x10c429845ed924a) (w 0xa1c15a8a688d4f 0xad629889dd0172 0x82c5878c2b18bd 0x1dd41318d7b0476)) (q (w 0x35a2408c07314aa 0xc3475042d785ae 0x5660ac81029027 0x24922f6c6310bd9) (w 0x24440e8870715c6 0x1c2448d86c10f76 0xa8c5ef483d80e6 0x5145fa83c7020a))) (q (q (w 0x1d6c4e68a550b26 0x1fcc3f487eb0f56 0x110422b84550b56 0x74425689131242) (w 0x1eec48887091236 0x246441e80730d82 0x3412151c41b14c6 0x296a22ac52912be)) (q (w 0x115e3598ca90056 0x115407284790a5a 0x17b412a8031123a 0xa8c48b8a7b01cb) (w 0xa8e48c85450836 0x24744fc85f11bc1 0x12b46858d451a66 0x13bc22982a31232)))) (q (q (q (w 0x33e222ac7091236 0x1d346cd87c10dae 0x23d429382f30c22 0x4dc256855d08aa) (w 0x1b043dd891103a2 0x1c2448d84ef0546 0x32f46a288f488ab 0x1fac52a8c89123e)) (q (w 0x24440e88455152e 0xa8c48c86c10f76 0x2494384891b09de 0xc43a780e48547) (w 0xc61518917124a 0x23d41518ba1122d 0x3b42018c7070062 0x36fa072c1cb0746))) (q (q (w 0x37f2151c8f51b6a 0x11560e583a30aba 0xa8a256c03114a5 0x219c38389250346) (w 0xc648e89190062 0x12b40188b6b1b7d 0x27dc67740319232 0x204440641a38b06)) (q (w 0x13bc646867719c2 0x29ba151c61105e6 0x2bf2256c4e10876 0xf1426d8d570b3e) (w 0xc440e45278f3e 0x151634482dc8063 0x2a322f6c55d1931 0x29c23a6c293153e)))))) (q (q (q (q (q (w 0x13842d4474f8966 0x1f0621c81a28f77 0x9f240ec2990b55 0x584647427d8c32) (w 0x1aec365483d830a 0x2b0c01846cb92fe 0xeee1dd8030908b 0x1224fc49d093d)) (q (w 0x9446e486797b2 0x6ec2c1819e910f 0x3841c6809e914f 0x20943d587470412) (w 0xbdc68a81cd00de 0xebc0c58dae80df 0xc2c1f08498813f 0x70c58143e19786))) (q (q (w 0x234401848c99cb6 0x51e0a38c5c91d3 0x153a1a3c67f068d 0x15ac508454f8b1e) (w 0x23ce224846e8b1f 0x25f247ac1051bb5 0x7fc01848fb8d7a 0x15602a803083ff)) (q (w 0xc2488c70b0929 0x12c238435986b2 0x286c3ee405980b2 0x245e35e8baa9227) (w 0xd5248cc447157d 0xc248dc04b0092 0x52443f425784ae 0x247e35e8976923b)))) (q (q (q (w 0x317a490c6bd12e9 0x8cc30b85bb1baa 0x174415b8e3a924b 0x32045df42b7937a) (w 0x5fc33b84ef0c22 0x23fa493c6170b76 0x2ef44b0897d0546 0x31fa4afc6170b76)) (q (w 0x270c53f84350966 0x1f744d3c6170b76 0x342c37a895f1373 0x185c2dd817f0de2) (w 0xd1c4d349d1868e 0x22b4574888e93cb 0x272c51389ed04ea 0x1df415187a10f46))) (q (q (w 0x1dfa151c39d03a2 0x22123bfc331020e 0x2ee4452855d15d2 0x1e544e587ef13da) (w 0x23f447c877f0f1a 0xa8e1ce85bf0546 0x2c8445c854b035d 0xa8c485896d00e6)) (q (w 0x14c02b84390512 0x1f7401b8bbd190a 0x279449286f5052a 0x9c0188d0b13a2) (w 0x5fc37886f90dee 0xd1c73286170b76 0x25c421c8e4a835f 0x16ec5de8c8512be))))) (q (q (q (q (w 0x26cc01380310c2e 0x26e214ac90f068e 0xa54151c5bb0dea 0x5fc3788d0b035e) (w 0x6be1a386170b76 0x5fc14ac6f10545 0x1dfe30b83470b76 0x203420d8a5508b9)) (q (w 0x13bc3088ecd075a 0x321443784390512 0x1dfc0078007177a 0x6bc43d886505e6) (w 0x19dc68587b71cca 0xd1c30b85bb02fe 0x39941e08016835f 0x9c2dd86f50d9e))) (q (q (w 0x1b3c2928c948783 0x8cc07f8d5c8a4b 0x317c3368a2d0e9a 0x149400b842718fe) (w 0x185c2dd8e650402 0x6ba292c327004e 0x2ef414a41af8dfe 0x222214ac6170b76)) (q (w 0x2c844548ae904ea 0xa8c64284390512 0x25044d386f10782 0x342c47b80730062) (w 0x4dc4788295125e 0x185c2dd817f004e 0x203c49342759cca 0x1cc13a879315f6)))) (q (q (q (w 0xa544978d0b11ee 0x24f430b85bb02fe 0x5fe013813711e2 0x21a213ac5971cb9) (w 0x24c430b817f0f6e 0x2daa0bfc347035e 0x5fe0bf81af86ca 0x6e444982751161)) (q (w 0x1e941ff83c70362 0x34bc4b186111022 0x21cc179839d052a 0x263448089891266) (w 0x1bfc73287090df2 0xc40d786170f6e 0x149420a41af804e 0x135402b8755085a))) (q (q (w 0x440d7834b161e 0x269c11941af96d6 0x317c0138c7f0566 0x23c438a89728513) (w 0xa240d78c52852b 0x185c2dd87b7052a 0x245448941af804e 0x5fc0d742898022)) (q (w 0x2c320bfcd0b068e 0x2d2c13941af8022 0x74447642959cfe 0x22dc29342a3873a) (w 0x2d421a3c10f020e 0x2efa1e0c753139a 0x107c08783190f72 0x164a18cc60300d6))))))) (q (q (q (q (q (q (w 0x366c3ab880d14aa 0x74427780e505da 0x1cc32886050002 0x114563441f8656) (w 0x1dcc3dc8b49057e 0x10b610980730c0a 0x149664e8ccb04e5 0x1d72293c57d13a5)) (q (w 0x10ec1d4839705c6 0x2a542938ae1083a 0x15740e28acd1622 0x194403984ef0c0a) (w 0xdac1b28868872f 0x10ee1d087868753 0x194462a8dd1106d 0x146e0dc851a8b27))) (q (q (w 0x226a147c2f3051d 0x24f45ac8ad71876 0x1bfc0a4870b145a 0x4b44be88b90b06) (w 0x21ec58c8af91712 0xc7c1af89890022 0x1d6c5a0896c8b2f 0xe8c36e883716ae)) (q (w 0x37c40d7889b0aba 0x2624385893d03a2 0xd7c18f88d91366 0x242c4c486ff0002) (w 0xf6c5ac41af8b2e 0x165e5ab803c87b7 0x10ca30bc9111279 0x30041ff82e905c2)))) (q (q (q (w 0x1b4a37cc5830382 0x13843e3847f068e 0x16942d48ba50aa6 0x36b43998b471bb6) (w 0x1cc0e88669068f 0x1be445c867d10f6 0x1fbc3d188db10ae 0x1e545138afb0eb2)) (q (w 0x24f41ce832f0f26 0x26cc48589a512aa 0x2d5c4b68ad10e16 0x165c48589950426) (w 0x1c240d780311312 0x19f64be817f1a8a 0x1d4c3dc87e9068d 0x19a430580731196))) (q (q (w 0x37043ee43478426 0xfdc59788b90d8a 0xfde49e87a30ea6 0xfda38ac6b31779) (w 0x242c748889b1196 0x232a1fbc93d073a 0x1b143ee477f873a 0x22e451e8dc11136)) (q (w 0xffc43c82e91b0a 0x1c9442b877f0f46 0xfdc034806100da 0xd1c4b682130cd2) (w 0x242c49e81d1073a 0x390a1fbc955134a 0x141c62485ab0aa2 0x215c3f4844709be))))) (q (q (q (q (w 0x1b43bf847508f2 0xd1c4b6862300ba 0x25544d281d1073a 0x1acc6508d1a8cd3) (w 0x3a4444d89e1193a 0x188c1fb842b0cd2 0x26944aa834712da 0xe744c481d11216)) (q (w 0x25f40b3893d1366 0x19f41b5836510f6 0x5fc4ca81af0062 0x2cf20d7c7091a8a) (w 0x1fbc2d483f78a6a 0x1ea427780731c96 0xe743be896512ea 0x16a2334c1d1192e))) (q (q (w 0xbb447185350fda 0x84c27780731c96 0xbcc4cc898112e2 0x330a334c66903a2) (w 0x14bc34f838d0d5e 0x106c40a85770efa 0x2aa40c68b170f4e 0x13bc039828505da)) (q (w 0x23c44b08d4912ea 0xc417981d10cd2 0xe543e4842c8cd3 0x2504216c9470ca2) (w 0x24e44978b2b02ce 0x35142ec8669126a 0xc41b2836b035e 0x19f60bf8ad106be)))) (q (q (q (w 0x21c464b88f110fd 0x19f43bfc8750752 0xc41b581af02fe 0x11946a5467d86be) (w 0xe745d687b888cb 0x46c083813c8f1b 0x180c0e8878d08ca 0x154c18c839d09de)) (q (w 0x399c39a413d8546 0x203c3f987fb0d3e 0x1d4c3ab875b139a 0x18543e3446583a2) (w 0x4e6083813909b6 0x4fc3cf8b370e69 0xc6618c839d03a2 0x1d4c2328a271375))) (q (q (w 0x154c09e81390632 0xe7432882a3139e 0x180c2778167121e 0x23dc47e88ff03a2) (w 0x241c47c890310ca 0x6bc6a2817f0cfa 0xd7c018836506d6 0x368c5ba8cea8cfb)) (q (w 0x1cfc01b85250ad2 0x17447c84531086 0xf143f787348e7f 0x1cfc104805f0f52) (w 0x41c08688851456 0x74447c8907021e 0x1fec734473f873a 0x1e8c41b873507fe)))))) (q (q (q (q (q (w 0x1e5451387970fde 0x50a3c6c39d03a2 0xf063cf87870782 0x273459787fb0501) (w 0x1cd43f987e90eb6 0x21e417382ef0782 0xf061ce81d107fe 0x1fbc0a1879f0e69)) (q (w 0xf043d287a91646 0x1e346b3810f0e7e 0x7440b3890f0ca2 0x240c43288f711fe) (w 0x35140bf890711f2 0xc41b2836b035e 0xf0633e862306be 0x1e7c1e2806111c5))) (q (q (w 0x154426f84668e7f 0x364a233c5a50b52 0x16ac329847d0fea 0x15f42c08bc508fe) (w 0x202430285d908ce 0x36b47208aee88cf 0x1d6c3bd877d07fa 0x1cfc23387f30f56)) (q (w 0x7441798167135a 0x18141098107021e 0x14aa233c031192e 0x2c5c2bb85250e2a) (w 0xdac64b84671302 0x119e1af80310c46 0x11f66d683c50e69 0x1e943d48b230fde)))) (q (q (q (w 0x59c4cc839d0efa 0xdac233899112ea 0xc4083810f03a2 0x59c4ae446786be) (w 0xc44a68945192e 0x137c33288bc8ca7 0x1f42225c44b1b82 0x14942b485751d72)) (q (w 0x212442d805d0896 0x18145238649050a 0x74431189990426 0xd7c1b5803102ce) (w 0x192636987348897 0x1e943d48b230fde 0x325c1ce89910efa 0x194c0e880310896))) (q (q (w 0x2bba225c36b06be 0xccc3c98b131b3a 0x25e41798e6f07fa 0x7445238399071e) (w 0x25d4302828500c2 0x194c233844b1a92 0x6bc6a2817f0bb2 0x19f41af803106d6)) (q (w 0x16d45b942858782 0x1b1413985250856 0x19240dd88a91b82 0x1fa44b582bf00ba) (w 0x176441487530ee6 0x24ac49c867d0c46 0x251c1d38889072a 0x25043288a75108e))))) (q (q (q (q (w 0x2cac0b381af0c0a 0x5fc49a821306d6 0xd941e0835f0062 0x2f2413942bf850a) (w 0x37043628ae905be 0x6ec09d88a904ca 0x1dcc3f4847d0362 0x41c3e48a2b0ea6)) (q (w 0x222442382bf021e 0x251c32883a714ea 0x84c30281671282 0x24d449c892b1656) (w 0xdac0d7817f050a 0x19f41af803106ca 0x5fc1e0877f0782 0xd7c018836b035e))) (q (q (w 0x23f407288848277 0x259464b897082cf 0x6000803084cb 0x229a142c04519fd) (w 0x1c2c49a42bf823e 0xcac09b86690783 0x5fc6a281af15a2 0x26743fa8bf68897)) (q (w 0x13bc10985d9085a 0x19a422589f3035e 0x35140d7832b026e 0x2502216c17f15a2) (w 0x1c2c498444b8e16 0x10b4385892e88cf 0x6bc6a281370cd2 0x10b60bf8ad10656)))) (q (q (q (w 0x1c2c497803d04c9 0x325c4c0426592c2 0x79c42d447d9262 0x16d602e807102ae) (w 0x14b445e86b7089d 0x2aa43f6841b18f6 0xbcc27785b505da 0x16d42e0889e8b6b)) (q (w 0x16d61098c9710fe 0x15445b38a9b11d9 0x211a311c52b184e 0x6c40df81570106) (w 0x14c41f185468ca7 0x23b42d485510fd2 0x9cc45485830ca6 0x1adc29182d9089e))) (q (q (w 0x20ba2a3c4ef0c46 0x79c70c81570106 0x202c34f82f5108e 0x151c1d388890f92) (w 0x16d443489410ca2 0x2b4410986ff08fa 0x351409d826509de 0x151e21681af02fe)) (q (w 0x2bec45987ed18f5 0x106c35b8463089e 0x9ca227c5310a56 0x55c63881290106) (w 0x16d60f38e1904e7 0x1c41728551089d 0x115444a85b510a2 0xbcc01e8999073a))))))))) (q (q (q (q (q (q (q (q (w 0x151c43a893512ea 0x10b413284ef15a2 0x6bc0bf8d450276 0x9ce139815084cb) (w 0x992216c3dd1b2d 0x99609d8b570e16 0x231a227c59711fd 0x210c64f81d31c3e)) (q (w 0x3941ce88850b6a 0x11922a3c70b11ee 0x154c09c83191376 0xa8c1ce813d139e) (w 0x180c32881d10f1a 0x1c2c47b413989de 0x151c4328139027b 0x23e44838b5711fa))) (q (q (w 0x4ec227890f11fe 0x5fc1328903035e 0x2c340b341399a8a 0x1bfc46c890f16ae) (w 0x4409e8903063e 0xbcc2778454827b 0x24d44b2889502cf 0xc662ae88cc84cb)) (q (w 0xc64447888b083d 0x39442e441f8ca2 0x222220fc41f10de 0x24ac4978939072e) (w 0x996132841f10d2 0x3b7c5fe85df0df9 0x371446889c1069e 0x35bc6b88b8d0f6e)))) (q (q (q (w 0x23645ab8b0d04ca 0x4437f870b063e 0x1d5c3984265827a 0x1cc15f82ed117a) (w 0x2d5c0e8897109de 0x9944cc891d1282 0x99637f870b027a 0x13bc6cd88e71015)) (q (w 0x2d5c56589610416 0x25d44c086050ca2 0x1bfc38582651262 0x4ec09c8031027a) (w 0x6bc3848d4502fe 0x116429d86fc8273 0x97c7698d9b0cee 0x2eb43b987d71016))) (q (q (w 0x2b2c1a7820b0476 0x2be41c68a2d153e 0x4455781171632 0x23644c186510c0a) (w 0x4ee48082f3063e 0x2eb41d18b0d1125 0xc7c3028d7b0ee6 0x4ec439886305e6)) (q (w 0xc7c46c89830022 0x1c2c4998c1d1202 0x165c4c6413b92e6 0x24ca09dc9730276) (w 0xf47578c970e16 0x4ec018890112e6 0x35140d78b571306 0xf609c870902fe))))) (q (q (q (q (w 0x25ca09dccdb0309 0x24cc64b898d11e2 0xdac1af83650062 0x4e44c18901007a) (w 0x5fc6a28709035e 0x2440ee8e3c807b 0x15c42b2800c8273 0x5fe56b818e827b)) (q (w 0x6be4b888f112c1 0xf212fc8cb0ea5 0xbcc769403d8e0e 0x398c03b841684cb) (w 0xe9c59b4365829e 0xe8c0398b3c872f 0x2dcc353441f8386 0xbdc729444f801a))) (q (q (w 0x11962a9877688b3 0x385229dc5751a2d 0x111c5c745478a42 0xd160ee83448b2f) (w 0xc22efc6a501e9 0x14f42b04603996a 0x15dc44846238b52 0xc8456b828a8ca7)) (q (w 0xa2e36781631a7a 0x140c27c8d191d81 0x124600684908a07 0xf1a332c5470025) (w 0x27045e0466985e6 0xe8c448467d8a56 0xaac05d46a59262 0x1daa05dc0f301da)))) (q (q (q (w 0x379c2b282ab8026 0x5c15545658ae2 0x124600984908557 0x24c44be80e512e9) (w 0xaaa2b8c9811122 0x136a2b3c5670ae6 0x332a2b9c143020e 0x70c6d346a78ade)) (q (w 0xaac68c83ca8e2b 0x37ec0038a328797 0xf4296831b1572 0x1cfe66884290c56) (w 0x1dae0eb812d18f9 0x32723b9c42b1bf5 0x15940c7477f8aee 0x3d406480cb1d46))) (q (q (w 0x2940eb802d140a 0x1e3635f88fe8acb 0x29f21dcc3b90061 0x823c9c55d0392) (w 0xc2010c6510caa 0x16646c3433b8676 0x1f462cc8e828f2b 0x5023fac6af0a59)) (q (w 0xa62404c06b021e 0x16cc018480d8dce 0x204626d8b468b67 0x28a23ddc5810f75) (w 0x2c1c0184829873a 0x13ac32a8a94905f 0xc8e19180309087 0x2f0436385cb18e5)))))) (q (q (q (q (q (w 0x14ac35b85310cfa 0x21261b58c628b97 0x2a52428c5531531 0xc2276c65909da) (w 0x13a4231436d86da 0xefc018449f893e 0x8ae1158030877f 0xc210fc21f0061)) (q (w 0xce4018436f86de 0xcf619e80308673 0xc21afc35f0061 0xcfc01843b7876e) (w 0xd061a08030867f 0xc2112c2250061 0xd74018435b86b6 0xc7e18f803086bb))) (q (q (w 0xc2113c2270061 0xcac1bc42318462 0x8ce195823286f3 0x8e211bc32b046d) (w 0xcac1e442398656 0xcde19b80308793 0xc21e1c3c30061 0x2b2c018486395ae)) (q (w 0x22165a1803090cb 0xc2445cb8d0061 0x2b4c018489f95f2 0x229e5398030914b) (w 0xc245bca230061 0x2d7401848d19712 0x23e65bf803091ef 0xc2446c88d0061)))) (q (q (q (w 0x2c3401848fd97ba 0x22fe45f80309203 0xc2481cc470061 0x1bac01849079592) (w 0x242e67280308dd7 0xc2487c32b1951 0x34340184911950e 0x90e12180309227)) (q (w 0xc2323c6470061 0xb4c01849259666 0x249e6af803085a7 0xc242ac8550061) (w 0x272401849339862 0xc861908030927b 0xc24a0cbd70061 0x3664018494d9432))) (q (q (w 0x25766ec803092ab 0xc24afce2f0061 0x9b4018496b938e 0x26466b9803084db) (w 0xc2398c7310061 0xcac47849959516 0xe06195838091e3 0xc2257c4af0061)) (q (w 0x65c018499d942e 0x9e0138030832f 0xc2349c32b0d25 0x337401840998132) (w 0xb6e19582da934b 0x2bd205cc32b0171 0x349401849a78656 0x8b61168030935b))))) (q (q (q (q (w 0xc2345c32b0d15 0x52401846ed8dda 0x26e661f80308293 0x115a13ec32b04f9) (w 0x2f0401844578656 0xad619582b49377 0xc24e3cd6f0061 0x290401846cb8d96)) (q (w 0x247648e80309393 0xc24e8caaf0061 0xcac5194147828e 0x6be19581ae93a7) (w 0xc2145c28b0061 0x172c018432b8cfa 0xc60bf80308b97 0x5fe09981310fc9))) (q (q (w 0x19f62b485750555 0x10da4f2cad50ba9 0x1c444b9443780e6 0x24c3138eb893ef) (w 0x4c0068cd493f3 0x2846384887c940b 0x1c24509c7031369 0xe8c0e187bc942f)) (q (w 0x18bc4868711127e 0x1acc4d8889d14e2 0x32b414885510ade 0x1b5450884291992) (w 0x24323dec58f142e 0x1e8c4034a198efa 0x24fc44e83a3175a 0x11342084a1b90b2)))) (q (q (q (w 0x2eb43d18a1913f2 0x70c1d189970b1e 0x253c4bf4411927e 0x284450d841113f3) (w 0x22743de89971362 0x1e8c1044411942e 0x15bc2878859175a 0x286649f858f1bea)) (q (w 0x19dc3438b5f1341 0x17bc136863a9437 0x137402380510796 0xcfc224820b1436) (w 0x1adc35985030026 0x332c29585250a8e 0xbdc50c838d073a 0x10442b7850f10b2))) (q (q (w 0x37d45088011127e 0x1ef44cb86510b1e 0x9b63888a171362 0x9b21e5ca4b0ef9) (w 0x13e43b7426d8e12 0x13e63a380de8823 0x143e4318b270641 0x2a8a3a3c94d1321)) (q (w 0x5ba3b7c1cd05ee 0x21ac758416f8a92 0x35ea296c0350a5a 0x1c7c136896f1a56) (w 0xbcc1fa88fd0416 0x21f41ce838d0daa 0x265c328890d17aa 0xe4c21d47bd9362))))))) (q (q (q (q (q (q (w 0x210e2ac88428877 0x173a09dc13b031d 0x109e21386630c52 0x25f2435cb610e41) (w 0x20943bd86c10bae 0x20844078823154e 0x194c4c045d78c26 0x1972329c39d0736)) (q (w 0xe7436e8c550942 0x18a476384788943 0x23f65d8884c8cbb 0x25fa508c70912fd) (w 0x148c61346338c66 0x23c0ee8156942f 0xddc50a89609433 0x30046bf4a1592fe))) (q (q (w 0x22bc0e585a70afe 0x21342da8a191122 0x17144638697042e 0x1eac3fb880f0fde) (w 0x20dc4188833106a 0x251460f86df083a 0x19441ce85f506ee 0x24c4319897d09de)) (q (w 0x25cc50a8d0b12ea 0x25fc01e89771422 0x22442da88fc842f 0x18cc4be82170aba) (w 0xddc5088973073a 0x342c4ba85f51262 0x25fc01e8977142a 0x171637f8980842f)))) (q (q (q (w 0xb3a10bc97f042e 0x277424584850a2a 0x24003876b014a 0x1c8404c42cf83ce) (w 0xddc10b81ff0beb 0x85e4bf870b12fe 0x25fa319c5c512fd 0x212404b476b8e16)) (q (w 0x14ac4e18eb50d6e 0x224436e81e70aa2 0x1e8c4e68b351492 0x11f41ce877d12ea) (w 0x28444b981b111ae 0x18cc36a876b1262 0x1dae4bf821711fe 0x1fde04c89270e41))) (q (q (w 0x1fdc4ba831f0b65 0xf44bb85cb0aa2 0x18cc3b5897f042e 0x25f2319c97f06d6) (w 0x18ce4bf86330e0e 0x25fa3b5c6ff12fd 0x25d423e897d0e0e 0x85c3b583f511fe)) (q (w 0x2e6466582b48fef 0x18cc2a885b50a8e 0x213215ac97f06d6 0x224415a82e50b6a) (w 0x25f427782f308aa 0xdac67b870712c2 0x1dac4c0839d0fee 0x23fc508897312fe))))) (q (q (q (q (w 0x23da10bc21707ea 0xc7c4bf836f0c66 0x85c1b785f5042e 0x85e4bf846712fe) (w 0xad610b86c10d95 0x24c21b7c65f1261 0xae401a45f58e1e 0x24c2117c22f0baa)) (q (w 0x8bc6b042b98ca6 0x134c20a86b3045f 0x10a423884d50892 0x16b43578cd10636) (w 0x114402c89ac8893 0x11c423c86190892 0x33442d6831b0852 0xd8c4a789308c67))) (q (q (w 0x340c0fc465f82a6 0xa9c077865f07ea 0x12cc0a785d50466 0x18ac35b85750ad6) (w 0x14c02b80590d36 0x11c423c861908a2 0xb6c2d6831b0852 0x148422484910c66)) (q (w 0x14e75b86b319a2 0x269c33686cd08a1 0x114402c863300a6 0x11c430c84490922) (w 0x1adc2148eb708f2 0x16b418d85210d66 0x129c2bc405399a2 0x14c2818cc900b3)))) (q (q (q (w 0xa9e2d68cd10a42 0x88c61184a90ce9 0x10a475f8cb31406 0xb6e02985210d66) (w 0x308c265827d129d 0xa9c515873f0922 0x334429085ad00a6 0x32153c2db042e)) (q (w 0x9f448b42db8996 0x129c24884fb0996 0xa9c668852100a6 0xa9e171867a84fb) (w 0x3322224c3a70f1d 0x132c248427d84fa 0x18bc50184750952 0xc6c29086b30852))) (q (q (w 0x11c60298cd10b5a 0x11d44878a8905b5 0x159c29842db8d66 0x102e496840a88eb) (w 0x97411d812f00b5 0x26dc46d87a50eea 0x26c417a840b127e 0x216411786af082e)) (q (w 0x82c48b890d1316 0x16e35786b30baa 0x1bf44fe83cf12ad 0xbd434f88150f56) (w 0x24344c589b110b2 0x133402d864f122e 0x11d426784d109fa 0x18ac314861908d2)))))) (q (q (q (q (q (w 0x9f436a82db0be2 0x137c18d86af0852 0x14842d680530a06 0x358202dc47119a2) (w 0x24f438f422d845a 0x133c266822d00b2 0x129c39f849109f6 0x140c238805b1992)) (q (w 0x1adc359852100a6 0x334421485ad0d5e 0x34645f182aa80a7 0x324421485630ad6) (w 0x278466887dd00fe 0x14c656405980a6 0x38c433083b280a7 0x28f4438405b8af2))) (q (q (w 0x32b203fc8911302 0x8be02d822d8a42 0x11bc253850d09f6 0x15e212ec6290852) (w 0x3b7c2288695045a 0x19846c8891684fb 0x14c21486bd00fe 0xb6e2b68d4280ff)) (q (w 0x1fc16d827d04b9 0x2f8448c891680ff 0x32b213ec5630852 0x1af413e42db88ae) (w 0xb6a03fc07f0ad6 0x114213ec429011a 0xe1216dc4810d2a 0x1e5c35588370c9e)))) (q (q (q (w 0x24fc1198c2104d6 0x3b7c26a871d1a9e 0x37ec228846b04fa 0x9742a886290852) (w 0x82c44e805310fa 0x8ba135c07f136a 0x18a41358447089a 0x33c403f825d05b6)) (q (w 0x11443868ede80ff 0x10a403f8e871a9a 0x1c4c76f407f84ba 0x1fc01e84510e32) (w 0x220c2bc407f84ba 0x274c3598081084e 0x1c1d68cad19e2 0x14c4314842900fe))) (q (q (w 0x3304009407f8852 0x243c20b84270102 0x270c66586b30a42 0x18a421485ad0a52) (w 0x105c27d846c845f 0x16b42918491121e 0x23ca12ec6290852 0x32b2135c01309f6)) (q (w 0x8bc2ba856904ba 0x9f432e425d80fe 0x1fc117856904ba 0x122203fc6290852) (w 0x1acc248826b12be 0x16b45158cad0a8e 0x10a403f8ce70c52 0x14a4286805a845f))))) (q (q (q (q (w 0x120c244841708de 0x339c31485ad082a 0x3b0a02dc22f0852 0x2782117c26b0a0a) (w 0x16a12ec95f0d66 0x1fc12e8429045e 0x224202dc22d0c52 0x1484248407f8d7a)) (q (w 0x15c76d422d8a46 0x9762cc8b7a845f 0xc7c323824d0dd9 0x9ae35f897e849b) (w 0x2d5213ec64f13c9 0xbd427a869f17a2 0x5de0bb80e085b7 0x32842e785670e9d))) (q (q (w 0x1afc4d085bb0c32 0x25fc02d8cc90852 0xece1c6877c875b 0x102e3698dad1d75) (w 0xfc1e244278e6a 0x1146115833e807f 0x13c47674457877e 0xffc14e8c5488d3)) (q (w 0x15d4627429d873a 0xf43c6890488d7 0xcc21c5c38b121a 0x13cc037446d871e) (w 0x11be271869680df 0x203213fc27f13e9 0xffa238c4bf073a 0x25fa06dc0db01ba)))) (q (q (q (w 0xe2a06ec96f190e 0x23c44a4437186e2 0x14c448a89d088eb 0x1462241c9c71382) (w 0xd3a242c48b090a 0x1872245c31f129a 0xfa219c433143a 0x76231845d003a)) (q (w 0x2baa01fca9f0f39 0x1d5a22ec10f00d2 0x1de40a285db1c4e 0xbcc2fd807315fe) (w 0xc03a449183a2 0x13cc4d74003824a 0x4960ee8e8280eb 0x273441287ab1039))) (q (q (w 0x12a641187ef1036 0x12ce2ae82571121 0xf6c418874b1281 0x12cc18f89170db2) (w 0x27dc38289810ca2 0x85c46b836f0c02 0x24c41b682b512ea 0xe2a259c3f5056b)) (q (w 0x89c1c5427b84f6 0x244c63a8320844f 0x1ac419d44cb95e6 0x13ee18f896a899f) (w 0xe2a281c6bd0965 0xac3ee45199ad6 0x26ea2b1cc7102ae 0x15b6298852b18b6)))))))) (q (q (q (q (q (q (w 0x172a2bcc3ad132d 0x271445d45ad8aa2 0x1c2c442888b022e 0x16b444e45cb8966) (w 0x272c2e545ad8aba 0x16b41c686dd1056 0xeec0a482430a06 0x10fc1b684fb0772)) (q (w 0x4a42b141498966 0xdb4417871b080e 0xedc6c683d9138e 0x3b7c0cd440789f6) (w 0x316c4f4888d049a 0xeec4b780530ada 0xf644e382430772 0x363442283db076e))) (q (q (w 0x140c18f836d09f6 0x5244d0419b880e 0x363442283db080e 0x140c18f836d09f6) (w 0x140c203898b0336 0xdb40a38c4a8293 0x1c74094812f0fba 0x7d41b681510292)) (q (w 0x1f41c541498292 0x66e18f82d880fb 0x16c407a84d101a9 0x20c0f882830616) (w 0xe9c2ae86de81ab 0x5760ae87c68487 0x2492126c2770715 0x129c0064277843e)))) (q (q (q (w 0x61455e80f50a92 0x2942018409031e 0x15740e28a7c830b 0xdb60e88b3e8617) (w 0xee62fc860d1341 0x362c1a7824110c5 0x22d2201c35b063e 0x3aa203c8771116)) (q (w 0xb5445580a50106 0x207c1a7812f0252 0x1ae446884098806 0x222c18f83bf10c6) (w 0xd7418f833b06ba 0x1022253c88b107e 0x227c04c8863145a 0x20fc25388bb0c06))) (q (q (w 0xc7c445835d12aa 0xac641440991be 0x227c4008321014a 0x20bc1a7813110ca) (w 0xfc418f835f117e 0x299c41d8e611766 0x72c0e081d30812 0x10261fa88df0362)) (q (w 0x129e43b86bf10e1 0x23ac07984ff0cc9 0xb442a68d608967 0x61c4ee894b0506) (w 0x3c07385090062 0x1b3c009400f8ade 0xc5c16884dd1ac2 0x2ac056894b0e1a))))) (q (q (q (q (w 0x3e259800f01da 0x39e02780570092 0xefc0558c0b0275 0x87c19e413b850e) (w 0x144a168c35d063e 0x201424483130bca 0x4a40ff808f0fba 0xb4451688d1069e)) (q (w 0x10241fa88df063e 0x129c257835d1116 0x205c0de88aa85a3 0xc5c09489d0862f) (w 0xb44257888b03fe 0x121c49941ff894e 0xb4e1ae82d185a6 0x4bc0948c671155))) (q (q (w 0x71c0d9883f05a6 0x129c1ae888b0362 0x1afc45742d383fe 0x80a18bc88b080e) (w 0x4a40978019122a 0xd740ab81470033 0xb4c1fa88df080f 0x35a2243c4a70362)) (q (w 0x28b440f834f0fc6 0x2014052813b0106 0x4a42438893109e 0xfd446f831f025e) (w 0xc5c0de835d1116 0x102425381ff05a6 0xd740ff82d10362 0x1dc209dc1b1094e)))) (q (q (q (w 0xfc40d688550192 0x1c5444089870b2a 0x70c0dc81b1063e 0x1aec45d41bd8276) (w 0x22d412983ef105e 0x3baa0ffc31f12f6 0xb4651683bf0156 0x6c40ff82d386ae)) (q (w 0x6f44bd88a31db2 0x7fe09d81b9063e 0xc7c4bd88a305a1 0x12c028800e85a3) (w 0x7fc1688357045e 0xc7c4bd8ed91146 0x4ec0dc81b107ea 0x28e44a6400f837a))) (q (q (w 0x6f4007835b10aa 0xfc44178d40801f 0x6e40e8800f1162 0x26144b9400f8276) (w 0x90413b8320837b 0xd6c2018d8b069e 0x1f720ffc3f1063e 0x1ba404e42778e1a)) (q (w 0xc8448180d105ba 0xcfc115802b0462 0x604762402b8016 0x34416e848d013a) (w 0x2c378802b10c6 0x218c0588eea8057 0x2c0158ded0642 0xae0d8870d07ea)))))) (q (q (q (q (q (w 0x2b5425c89a50ce1 0x2e059800b0862 0x1424252809b0069 0x2e059863f0016) (w 0xcdc00584111d19 0x4f4059818f077e 0xd7c1a5802b001a 0x145c0ff8703063e)) (q (w 0x4cc09882770e1a 0x74400781bd0b2a 0xfc40d8813b026e 0x2ffc0c0852e8017) (w 0x1abc4dc84cf0356 0xb5c6b48b4505aa 0x4c40ff800b069e 0xc7c2ca83f10266))) (q (q (w 0x4ec0e8800f037a 0x164473a400b8362 0x3fc4618cd7140a 0x39c58f88ab01fa) (w 0x904245402b9146 0x15bc015835b1202 0x3b6445183f5063e 0x6e400781bd0016)) (q (w 0x6c409d813703a2 0x2e09d81c31a1e 0xf40e1807f1139 0x2c01e8bb30016) (w 0x2bb433b8b7a801f 0x20cc3bd880f04ca 0x19040398b63106e 0x265c136865112de)))) (q (q (q (w 0x9c17986bd0f7a 0x1c344c8838b007a 0x34f2015c3f10b2a 0x15942b780311836) (w 0xc614580a5141e 0x26e008859510ae 0x1c341f889910056 0xc442d402b87ea)) (q (w 0xaa04ec0110b2a 0x9c01e809b17aa 0xfc44c8809d0716 0xae1fa87030e1a) (w 0x73401580311099 0x443ee800f1766 0x2cb4098870d1322 0xc7c096859507e2))) (q (q (w 0x2c01e81b107ea 0x6e41bf88ba8057 0x2ecc015800b007a 0x2572018c00b007a) (w 0xc41ae88d90ac6 0x2c0d8831f0022 0x26f41a040118e1a 0xd241f78a2d10c6)) (q (w 0x302c5d183408063 0x9c18f88d910c6 0x5a04dc0150e8e 0x1c343208447198e) (w 0x2dec36782a90bd2 0x27600a803d0dfa 0x230c0db8dab10bd 0x2742c68591002e))))) (q (q (q (w 0x240c1df88630d12 0x1d1c018809b0696 0x4400a812901fa 0x9c0d883f5063e) (w 0x217a008c02b0016 0x217200ac1c30366 0x101a00ac0150542 0x4400a81b10366)) (q (w 0x319c41f40318056 0x6c44aa88ab038e 0x12dc018409b802a 0xd7416c81290136) (w 0x2c18f8011002a 0x6e443940118056 0x350200aca671162 0x2c008803d03a2))) (w 0xae005803d1766 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412152194057900466201),(1,46196027622608639522112334557918339078),(2,19949194611137382822494212),(5,126448199696417),(6,119860593524869),(7,702645109116010529),(8,1013392933648760865),(9,119860593524871),(10,1008893188150665249),(11,119860593524883),(12,8301764500431706292252),(14,8296317647994327530687072294838290),(16,6653432572926306143540192479879238),(19,15504023604),(20,7674638256168252850309),(21,684630160850714657),(30,2040039),(31,513177382011240266029320324987008812974128),(41,15369576601),(42,12953116724),(44,1080989819751440537),(45,16175112393),(49,17614096554156082378927485722017472516),(50,99135754523020228232028167),(55,4462526301070741855843290250944529),(58,111225344855152481691770897),(62,84121834545192),(63,10469974044),(69,8523301073000357404737),(76,12349259828),(79,36557684857128993526488914619855372424),(81,277323052425788736680382013444),(91,72845898136035275568423069),(92,5111711973284187454607561636053045),(93,515044717463179285298995593348),(102,8523413685532506710159),(103,8301967165713808564359),(106,477897147035715376582063341701),(109,11806281034482084618249),(110,103372308062897257459728406),(114,37783101282034713646080029),(116,4464580493531446640672),(128,116010960257179),(137,20771337599837721755763337266649415684),(138,4464580457792821952520),(146,67103020796429785594249361),(156,1121506818805407889),(163,6789090952890425581620),(164,12953264180),(170,106113543643272),(172,945853788350210075),(173,2150128559605231334346751075393563),(174,980480550526275350749570637851),(179,37783101264007120459997213),(183,995397782834741403),(187,5517045693220848859899575601864712),(190,703187724824897537175839735820),(191,87421308928086),(194,58337496812375391987630213),(197,544751954487240799467821211788),(198,8782540869556344792471200375939080),(203,139103389237300),(204,62569327638966539927036037),(205,1040432679261102132),(207,240188780329932554224498057238),(208,12987070831176427241489),(209,29319845718415974894657558),(211,1085494519158915272),(215,8523296565550492745781),(222,15436873824),(254,19949194611138482535448580),(256,127558852845743),(257,15101100189),(259,1116972980930379863),(260,11806425149670160539665),(262,1387177408263987241),(267,10268639318),(268,123160269267102),(269,10773348923201055662084),(270,3568273057008499690310134700855043786350411785),(271,95119098552372),(274,92919806599220),(275,125905154768936),(278,14161658060),(279,109414159106183),(281,774711505958502453),(282,1026915284316102788),(283,1026913085091250229),(284,1026915284114505781),(287,262470492369517729969126883367),(289,14020088505352818434077),(293,41210753672987524732498924795067564152),(294,8560118003803140194344),(297,1035923583082487942),(299,12953296948),(302,1071981519777022111),(303,1265567024655278121),(307,1080969473349263401),(308,39881383643390443131807643919503704200),(309,16643981415),(310,1080987619117170808),(311,69823804902881143901438114),(313,828750302635237489),(314,8080529676185585819798),(317,8560118009300698333224),(318,1031445274101579885),(319,1961687838644820449341805604379008460748215830276865253401),(320,3910993502291873857566),(322,262474118556631218402674139167),(324,72542818049827886584610948),(327,279796514173050877211459133460),(328,9298280541413594202313),(329,102266259734690),(330,544750442702763470776028938353),(331,96725429056282854917668884),(332,517282369375186869726752533728843304239136),(334,114859759342582636816474144),(335,257520848090887012944982867976),(337,2535581005434293326926522182180889),(338,126034501461787381667758092),(339,111225344837137533896089641),(341,131956026753228),(342,1261025489527685125),(346,84118411411508),(347,70126147164342885387837594),(348,995401076537008181),(350,1139547059999326328),(351,29319661219451688064376857),(358,105015374389413),(359,39881383678052764526946196796031959173),(361,4563982917652010420515250382184500),(365,279807093712985176152027070481),(370,29319845655362830996938769),(373,14610330271413866733609),(374,1052283189273656539128162230280),(389,4612122911575734722585),(394,257520848090832965900827885576),(396,309519165960682786820964196377),(397,7785431311701242953865),(398,13577312602188096593959),(399,1466420),(400,6420241645857945133108),(401,12013690932),(405,120958628175924),(412,846777896962129972),(413,103366442500148),(414,101167016476724),(415,103366039732276),(416,103366442385460),(417,127008761307271),(418,7674561691126296838279),(419,1393940871415209480194240137420358345258434585),(428,12953526324),(429,12416524340),(430,12416393268),(431,16711622708),(434,63776814450411633946804369),(438,240182432915918712263783161878),(439,7516897344),(440,106115288473640),(441,833231906056503320),(442,833250051756654632),(444,9150449853404493840437),(447,10604191774),(448,623988277804234894565610455093),(449,262462935697620345009482309662),(450,14020088505352482988085),(451,34156065406625514898464798),(452,10201538584),(453,1376296),(456,6653432572926306143524798847303729),(459,1589839391495528468),(463,8052809885368284702762095335383058),(468,136901613322264),(469,1004414879975858240),(470,136354811420792),(471,869298643609600157),(472,869298093987987609),(473,11806767449630455439392),(474,1139514621251829917),(475,106115557072948),(476,1117019159009239113),(477,139101174472756),(480,136904499298368),(481,139100905775156),(482,1842008532686258180),(483,11806479192864883712025),(484,1135012671898484789),(485,34154552751087973879250964),(486,4612172464368527114300),(490,15975119076206586167301),(491,477898356109135971996419629198),(492,106115691282594),(493,1040437629144154287),(496,4503172830366779974592985813885070),(497,3416421),(499,105014904504479),(501,8191196629828961018006),(502,1040429382202810518),(507,18777272484797311280757845317650685960),(509,2535581005434108737882547498123296),(514,11806479192864682352657),(517,1012719580152844824450391343129),(520,1080987620258488521),(521,13422764104),(522,896305396087570564),(523,950348591616016516),(524,124804368744580),(527,309519164669266573278274854934),(528,1787970838340345860),(529,1459221259950268420),(531,3925312291963820732886496538083335138504343577),(534,869295894293635207),(537,3925101313739088668212658934113614508121653279),(539,279803768724151291762180300820),(541,15089999660526313381934),(545,262474119257666047147497807878),(546,6653437518339196800118881595760708),(548,1878069767647240212),(549,138555176222784),(550,1117016417478754424),(551,119860593139845),(552,846774598091448372),(554,4612122911576070422557),(555,801735851964932148),(556,34155733495845923638968337),(557,137453852942447),(558,18135842833758628912242693),(559,136352327458880),(562,4612122919274396909628),(563,16710811712),(564,12986944728737325260817),(565,923341288442667153),(566,1387144423317872660),(567,111225344864161882050256969),(568,63144820480370397701593152072028954656),(570,9335169477575558488117),(573,12396716470724299653136),(574,76169410694408231476174889),(575,15053020595190753755202),(577,120957151944756),(578,1080984321119551632),(582,932341340871843994),(583,107599010140683813456879657),(584,279805582297348167637781389332),(586,16644964464),(588,67102393593621030745907342),(591,940933566386292390880713711624),(592,940944446718664416743829970988),(596,62642404842752793205375061250470805536),(597,15571148963),(598,257520848090864494397089906696),(602,11806479192864413949969),(603,163),(608,13577312604388730724400),(609,708130115216726802933680914454),(612,13577312602189103489072),(613,4888575746503794659020376374313012),(621,14647043593583743614985),(630,309515538777373061912037949457),(635,1135030266031128732),(636,130869171668525777130995720),(640,5111763974927156791759565879345288),(647,544746211536186300568700067892),(652,136904567095336),(653,279800745413419528413704822792),(654,9150490359409638965264),(655,72544293960510362747142301),(658,120959769034865),(659,37782916796576830470152224),(662,76171182104309096405598341),(669,8154442778558623580184),(672,1860038329325281306),(674,8523251542751781896334),(675,1794205),(677,1794203),(679,9224385467181551575197),(682,555406626740450912682315862942615488167965),(685,12987016787980898795549),(687,262472305979671133941301526556),(688,307041169708493860410606764060),(691,139104328851662),(696,623994323761588610808068882505),(697,8052809881137044388154088483897365),(700,136352931709028),(709,262472003637517751443241058334),(711,15101173961),(713,4612194980714980483092),(715,1040445326866243729),(717,36574175444402937182822425),(727,16912449657),(729,455615736268187773978060488756),(730,9187307297360724500593),(734,15436906723),(736,34155881083301065054822429),(738,16711123030),(739,1603336997580382213),(740,107599010140684363212816420),(742,139104060407996),(747,933479333619507373622207782929),(750,8301967182756440096913),(751,72846599112285334096937096),(752,67101729398243836627697809),(753,19647258394216945212899348),(758,12987070831176628543513),(762,16173940800),(766,36573843402976072084668436),(778,3579060206902842753046),(779,16107044928),(785,479138177808791629217637021399581699866652),(786,4612194980714175078429),(804,3925312291963820732886496538083328540830539796),(805,277331515939669825596911108140),(806,89464348029149190027550728),(809,995342801011449909),(811,309519165997544756919495245870),(813,37782658519626953905217568),(820,96718677764131256136867865),(821,20106723552424035064771149813984206852),(823,1843419),(824,1135039063399366828),(825,5132068672287477190466749028606097),(830,131956228079773),(832,16913465468),(833,1085495069049110703),(837,623994324093756124719844925493),(839,326710787595978910934708934924408722735250),(841,1711473419906539573),(850,864776898751414333),(851,15100780691),(866,10671595667),(869,136354810478644),(880,67797767502730360792979213779187810336),(881,1040455772629418055),(882,1135012671898640540),(883,1711436584253612092),(885,139101375758388),(886,7121244947754700259380),(889,61964864567030738534408327),(890,16779067539),(892,3925366737142386083887481578132847604015636511),(912,84122774044758),(913,1873533183140954144),(914,1787965337157812228),(915,103669558433004410817028104),(916,14352044306644888551455),(917,1823994134176776196),(918,3318039),(919,9335178530957926088861),(920,84631596490944097546346504),(921,871608923411475771952847912968),(923,130856783405215),(924,3514653),(925,11843318661460032880688),(926,881519697280694527320983674912),(928,3318025),(929,3350797),(930,3481873),(932,4464580475937247166496),(934,1017928976185000098),(938,113263121064070),(940,3514649),(941,3547417),(942,262470492037476332793191841836),(943,3547421),(944,3383583),(946,3547423),(947,689131017068421206),(948,3252517),(950,1085494517682479270),(951,37783101313542317509124113),(953,8560325188625573658757),(954,3449129),(955,4612122919274464018492),(956,279796513545776008663348224020),(957,3547433),(958,11806425149670160670752),(959,139101711081605),(960,1783483730447679532),(961,14499618272979467206722),(962,1819512527466643500),(963,1842030525603495980),(964,76473782543651417588236445),(967,229252201357332),(968,828750302635163671),(969,4612122911575734722577),(970,9224304386441984860310),(971,3547445),(972,1657386792460812336),(973,936859236700397701),(974,7647087448024468304248801189298224),(975,15089828501747556081668),(981,3547457),(982,8080529675635695755414),(983,923328092960784517),(984,3252549),(985,10330361345906179227665),(987,16712007833),(989,12986944724889437282336),(991,89464347903039054343880729),(992,60147638608557099930869782),(993,14942340130748496445506),(994,123708548292741),(995,14610298737421724516418),(996,15385071003414905135145),(997,986376289995956364),(998,4464621028124498665492),(1000,7637807818416556523665),(1001,72845418376549429549342860),(1002,89464679944432381115809817),(1006,131951194325124),(1007,123615100264526885496700934),(1008,8560027896621925318728),(1010,80273342496854),(1015,3514721),(1016,1035908187637710935),(1018,2056388),(1020,1391669466240679972),(1021,1711436585125765173),(1023,16174252118),(1027,11806479219254303629329),(1028,10330505473188882989061),(1031,3481969),(1032,8052809881137044388154088483864581),(1033,1085469776657268881),(1043,8523265057948509159574),(1044,1265580219130355732),(1046,235299515310100),(1052,107598382910851808959569961),(1054,32071479521656860587655894855100539020),(1056,1387164214594281513),(1057,4612194978516762591264),(1058,869298643609600052),(1060,136901144289415),(1064,4612122919274396745760),(1072,548888),(1073,851275997957562420),(1074,16711450676),(1075,49183545378064469805294304435057606662),(1077,7416419867933875036246),(1078,1026930674324283433),(1084,96718677692073663508422681),(1091,262470492037476336092465086485),(1093,10671562804),(1100,12987070831177568067609),(1103,101167016550452),(1104,11806208975238309601309),(1106,76169411045734638318485556),(1107,1139514621251829812),(1109,711649014467035166),(1115,12617973812),(1119,136901949448244),(1120,69219342092158518741434525),(1122,8892380095504369377414),(1123,111225787599526599590420497),(1124,19647332181191590783664148),(1125,1878056573977665577),(1126,309519165960660268822827343897),(1127,1117012568181407864),(1129,128107199135909),(1130,4612194975767178092576),(1132,127005942497455),(1133,11806353092076122742801),(1134,262470492037476336092465086468),(1136,1445714860993978404),(1137,257506036793989633953746829320),(1138,8560302670631463428232),(1139,1878060425221546020),(1140,1130509071935569972),(1142,309519165702428384634585186336),(1143,12987070831176427577376),(1144,1139537709519003701),(1146,144295842390971137499199812168315419279364),(1147,6789203547829985910836),(1148,1031425481684066356),(1149,16107118704),(1152,6789203555527171481652),(1155,1031425481348718644),(1156,7674638256168252801037),(1157,68916188137911692437930036),(1160,12349374516),(1163,1884281),(1165,104465953792135),(1166,138546787024920),(1167,15436030054),(1168,15301812324),(1169,106114013405334),(1171,125904350126132),(1172,34155733495824480477560849),(1174,1116976830361927800),(1181,12987016787982040137801),(1187,4612194980714644938793),(1188,136354877866071),(1191,16644882519),(1193,828760199515095190),(1195,11806353092076256960529),(1197,1116972980930379896),(1218,126458870366295),(1225,89464680084040120937947153),(1226,101167015632948),(1230,103366442246196),(1237,206716306792489),(1243,626473226892776309469433274421),(1247,28412966809682178847457300),(1249,15369732229),(1251,11007107124),(1252,16712007732),(1253,3383639),(1254,3416445),(1255,37783101264009320020279328),(1256,10268885044),(1258,4612140935322375135264),(1259,131401304367238),(1260,1071984270166614182),(1261,1802459),(1262,66498963579883554308505740),(1263,2056412),(1265,16845971589),(1267,36573585040478146920652820),(1268,1135030265091489948),(1269,119858781192347),(1270,12618009843414641926169),(1271,7121159369465303056526),(1272,3121473),(1273,16711123008),(1274,3568289390562598732611920067987327424508715033),(1275,12952797270),(1276,16644882552),(1277,136347764326464),(1278,8322482240),(1279,101166211129494),(1280,101167016435862),(1283,2892097),(1284,279803768797938281253037219872),(1285,13577884560991651110985),(1286,31133418915280303409061913),(1289,136354542354552),(1291,125357748543620),(1294,12986944720490987782175),(1295,16980263069),(1296,99136086640974748803276808),(1298,10330505479785952755729),(1299,3416373),(1301,13758963869),(1302,12819202210),(1303,2398346974700163596320),(1304,14765555891),(1306,1013396238090027144),(1309,72846340961476933524832328),(1310,563003283292266521),(1311,3121509),(1313,37782658519624205663019028),(1314,1720525),(1320,208922041360444),(1322,3449161),(1324,2629929),(1326,4868332964281059952614886513688712),(1329,1605725),(1330,5030552625516973389041000359534712),(1333,1008859096579031064),(1334,1071978769857052838),(1335,257520848090832965900962103304),(1338,279807093712985176152765308945),(1339,13614165527149926465572),(1340,229256563753020),(1342,4612122918174146920480),(1344,309519165702428384634584989728),(1345,229256563884092),(1346,11990861078954968186946),(1351,89464348029142593159110694),(1353,828750303037956232),(1354,37782916796576829731733536),(1355,12987016787981905764384),(1356,4612122919274463854624),(1359,138000387637410),(1360,4612172442925433061408),(1361,4612172442924828983328),(1362,1441249191900184608),(1363,3514697),(1365,113260906021007),(1366,96718234826099057001496593),(1368,12987016787982039638033),(1369,7637744768020833730696),(1370,99135754491495030974652441),(1371,2150098845719631791801134525636612),(1373,10330613552982870114321),(1376,132506655170695),(1378,99136086609449551411879944),(1379,99136086609449551411879961),(1382,257520848017045989605989679112),(1383,544997683828957251),(1389,279805582297411222430007156758),(1391,3023201),(1392,279807093712985204193264795680),(1394,136904499495012),(1395,16711123056),(1396,14698143901),(1400,13614165527149926465544),(1403,1044962122512515238),(1405,3481929),(1412,702645110525304853),(1413,62871559003799854209179781),(1417,3481897),(1418,623994323909329235075456016580),(1422,130856582103199),(1423,86871620378757),(1424,3579060201952221798408),(1425,3449113),(1426,2629913),(1427,8117414164280642871441),(1428,19647332181193240051105812),(1430,1040435979473903751),(1431,10330568530181138620424),(1432,15369773261),(1434,136904567234744),(1435,194067829268500),(1437,1044961022799282309),(1438,279794096136858633875023380488),(1440,10330505466592283009046),(1442,137454927200415),(1445,8117414157133750182035),(1446,2213847997219260776468),(1447,29319919505397767626555414),(1449,547227834528895546174341185669),(1450,10330613552982870097937),(1453,32040297616812779986280454),(1456,905324690909896837),(1457,1711436585461653564),(1458,106114818711702),(1459,14093983877),(1460,14765072517),(1462,75564874335441879278280861),(1463,106115221569702),(1464,8117414171977224282269),(1465,121509860581509),(1469,130857119236286),(1472,137451705065567),(1474,1445724207446794300),(1475,70125113858433385780805764),(1477,8117414159882596360325),(1482,132506655170758),(1484,136899936379033),(1485,4464580475937247068192),(1486,9298059818841827450941),(1490,1585320401457225760),(1492,1679539),(1493,15436030038),(1494,1878069771674361916),(1495,1661896989560578108),(1497,16644243480),(1498,626473226892253885865344344117),(1499,29319919527907518755242016),(1500,106389641527147772022104089),(1501,37783101282017120587423776),(1502,1044962122311213191),(1503,99136086640987943144554504),(1506,123314603042287727034376258),(1507,1139540462862303411),(1509,111225344864159682825822285),(1510,10330361346456203501573),(1511,12986944727639021322271),(1512,3023129),(1513,19647332235236435579551764),(1514,1117018059497611305),(1516,10920940888539839766533),(1519,14905446628855839596585),(1520,119860593524822),(1522,12987016787981905797152),(1523,16979247168),(1524,2271892346101135253292025345753104),(1525,208924121587772),(1527,1802419),(1528,74962256325242260932788414),(1535,108312969494662),(1536,11806479192865621934111),(1537,34155733401252737667211269),(1538,623997346814183088106639982782),(1539,89464348029139843910148101),(1540,4464580457792821968916),(1543,1085495069048881318),(1544,1337626270712234020),(1545,4464580475937112850464),(1546,11806208967541325561887),(1548,257515709381282286892631638024),(1549,16846127300),(1553,9150670547930928717944),(1558,4612122919272316141597),(1559,76472675441733133778788497),(1561,257506036793998641153001570312),(1562,136349643104280),(1563,111225787599528250737033264),(1564,1126009871361622150),(1565,563003286044024861),(1566,12987070831177568362525),(1568,8707854109071897665669),(1569,279807698175895012607363776544),(1573,1013416031379726472),(1576,12986944721041146249247),(1579,122608969900183),(1580,14647012049144898576388),(1584,14056855885013754445856),(1585,101167016386695),(1586,4464621025928227135520),(1588,111225344855152483302383633),(1591,905324690440110213),(1595,9335178527112722612397),(1596,8302025738900263403679),(1597,12986944724889504325663),(1604,99136086636478846428848196),(1605,104465953898535),(1607,477902286077402023408285507729),(1609,279807093676109723846278717476),(1611,4612194980714980483113),(1613,544991084275998761),(1614,14765596805),(1616,1044962122311262409),(1618,68010194853064910488985750),(1619,66525352976425),(1623,1139548160517439645),(1624,86441664369572614550757395),(1627,1085494517279801510),(1631,1387144422915022873),(1634,15101214877),(1636,15369732297),(1638,8892362091551219982469),(1639,126454306889756),(1644,111225344864159680946511889),(1649,15435751491),(1652,72845344589573134576918664),(1654,11806353092076257116189),(1657,8892375602350102446216),(1661,15975389310328519335968),(1662,36573843402994766131363857),(1665,97867676246166),(1667,116009618104470),(1671,15436316700),(1672,106113610752150),(1674,206716307120201),(1680,619042563678369192688057835670),(1681,138553901154391),(1683,89464347903048400192700433),(1684,61151627840759837748313717404443615249),(1686,8560329705973391605894),(1687,125908712800453),(1688,12986944727638752878617),(1690,89464975092337560468619289),(1691,8264843959344669401113),(1692,36573843402994766265679897),(1694,1126026915335233695),(1695,136354475016279),(1696,16644833376),(1697,15033376864),(1699,8781695141205238923414),(1704,119687567288493311217205314),(1705,111225344864159682557190192),(1706,1008926177124515936),(1707,3468379739159299039239),(1712,1126030763625906338),(1713,11806208974137992618001),(1714,8449347462419258081413),(1715,1387177409069359124),(1722,30527775292244086824968224),(1723,136355548889175),(1724,11806353092076257017881),(1725,89464347903039054343864345),(1726,33551602663459632861003820),(1728,69823804943402543954854023),(1729,1387177408666705956),(1730,14610298723676822274079),(1737,7464832940408710983637451789680681),(1741,111225344855152482161532969),(1748,725163654659670032),(1750,10330568516987066195975),(1751,53199193144132843315757192),(1752,10330320810210796642311),(1755,549697972062271710891632468118),(1756,123707407458457),(1757,1116980128896811128),(1760,1040442025512673415),(1761,105016045478050),(1765,9150301217023463555192),(1766,9150598490336890331256),(1767,1117015316825890936),(1769,58337681405931764137042065),(1774,3023169),(1777,136904633532480),(1780,1697925783357923348),(1781,15975272216736261414920),(1782,137452846440607),(1783,10330505479785952739345),(1785,1387212595857367081),(1786,1117016417612955768),(1787,981896882443313287),(1788,106389051208812818512216095),(1794,12987016787981905371153),(1795,34154847921514998585786385),(1796,10330568530181138620436),(1799,111225344864159682556985361),(1800,11806425149670294814737),(1801,11806425167262682431505),(1803,62569327548896197049720968),(1805,4169401061503622692881),(1806,74959267587870612826202232),(1808,279807698323500492044639010848),(1809,99135754568056224505733137),(1810,99136086609449551411879953),(1813,9150666049822886010953),(1814,9150490368207477612664),(1817,36573843402994766265679903),(1818,5030582337589516297595698359279736),(1819,8781695141206782714022),(1828,111229919670200760267186217),(1829,2292152471877090238220027570757657),(1830,1000352269977598010409617891360),(1831,75566719199019674828529817),(1832,71334740861516989099909265),(1835,74959046177398833338679416),(1836,138001461330070),(1839,139104864895072),(1840,702645111263600673),(1844,15089945617330784911409),(1846,106389051217816168939388937),(1849,101166211129497),(1851,119687825583426245512011807),(1852,4464440851152645595156),(1853,122105418783588687511167017),(1855,8117414157133615865989),(1856,116011228922022),(1859,127008962584740),(1861,9150485859658302169097),(1862,1013431975908999325),(1863,2213847997219529236502),(1865,84628017435291377369079833),(1867,126454038454296),(1868,2150158270771006118245676664365097),(1869,8486204919017993150497),(1870,9334957813893248032921),(1871,126456722808896),(1874,8560226109437798195345),(1875,4464621008333759127584),(1877,10330415394599735599109),(1878,11806208965891655467037),(1881,12986944727088997072925),(1882,8117396143834349502596),(1885,15089733919008555704326),(1892,126457259679816),(1893,1589826197825953833),(1894,111225344864155832655675433),(1897,111225787599531549271654441),(1899,2150158270771006118226982751887364),(1900,711647910324084761),(1903,1135030266232430748),(1908,279805582297442755326731616278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7425b88d91201 0xae005831f0056 0xc60e581c11101 0xc453581b31125) (w 0xac00881371116 0x398469b88728137 0x46008802b0136 0x218c0af84510fb9)) (q (w 0x81438681a91b6e 0x2cb41f68d030b2a 0x22aa015c31f07e2 0x2ac1498e7f02ca) (w 0x218c2b78189031e 0xb4c4518251049e 0xac4518ed9063e 0x2c0dc81b10022))) (q (q (w 0x3c005803d1766 0x1f4429d850e8057 0x9d443981d31076 0x355204dc0150362) (w 0x74442787d108d6 0x814431809b039a 0xfc41f68d0304ea 0xc7c007802b002a)) (q (w 0x274400580110362 0x6e443e400b8022 0x70c43e400f9176 0x1bfc45d4011913a) (w 0x5645e88af0d7a 0x2142015cca71285 0xf43f8409b8dce 0x18d41c5409d8fca)))) (q (q (q (w 0x39e28684108163 0x66a07ec03d1bc5 0x75c37940ff86ba 0x4f60a581468277) (w 0x1bb20a3c05b0521 0xdac2da414b863e 0x6063228d7c82cb 0xa9a0cdc6430c95)) (q (w 0x1c06a41ab8bf6 0x6de01e8c0481ab 0x23720ffc39d1329 0x103c4434205881e) (w 0x8c60eb82948457 0xf82132c0a516a5 0x1604256427583b2 0xa2e01e8bf084ef))) (q (q (w 0x149a148c39d0f1d 0x78c04f42958aa6 0xa860f38364813f 0xe42153c4f508b1) (w 0x75c41e42a98caa 0x92e01e824a85a3 0xe2a169c3770715 0xc1c1c542d7860a)) (q (w 0xc16184838a85b3 0xe2a110c2210715 0xbec1c5421f843e 0xc1e187838a85f7) (w 0xe2a184c3110715 0x18dc1c5430f8c5a 0xc5e30d838a8623 0xe2a19bc6210715))))) (q (q (q (q (w 0xda41c543498c4e 0xd861b0838a86cb 0xe2a189c3130715 0xbf41c542ff85fe) (w 0x23e047838a85fb 0xe2a049c0930715 0x2241c54095812a 0x216042838a8113)) (q (w 0xe2a03cc0790715 0x8941c540818102 0xd9e1b3838a844b 0xe2a1adc35b0715) (w 0x9141c542418482 0x926124838a848b 0xe2a111c2230715 0x2341c542298452))) (q (q (w 0x91e123838a811b 0xe2a138c2710715 0x954129427984f2 0x8d612a823484a7) (w 0x8da119c2550465 0x95431f423784aa 0xdae12a863c86d3 0x25a1bbc2550c75)) (q (w 0x9541bc409784aa 0xde62a98bce84ab 0x173c2e982b30465 0xc2618482788467) (w 0x17aa1c5c2d30d8d 0x14c49743918492 0xd7419d43bf926a 0x10542f343e1863e)))) (q (q (q (w 0x10643ee867f0956 0x9241b083548807 0x1f7419b8402880f 0x1f9404e82068807) (w 0x273437384a8813b 0x1fbc2d584bf1036 0x74460942079046 0x7e00f83328813)) (q (w 0x7e2184c3610611 0x55c5b9812d0626 0x3274637827919e6 0xc26184842b06ce) (w 0x9341a7822107b1 0x21407a433386c2 0x272207c0a705b2 0x1ac422b4411848e))) (q (q (w 0xfcc344828a882b 0xc1417f82928833 0x17342778e4885ff 0x37e2228c98b1362) (w 0x1c3b9445789ca 0x9241b08b6e800f 0x21647458a2088b3 0x314129446b92de)) (q (w 0x11be33c846e890f 0x11e07a804701e1 0x272078c0891895 0x1f1a244c1571236) (w 0x118c39284e909c6 0x41c298841b00ca 0x19640480730282 0x9c2011c0230435)))))) (q (q (q (q (q (w 0x2dcc64e421b8442 0x4bc094809c8917 0xe2e187838a894f 0x14c2254c03d1309) (w 0x1742255c575085e 0x12b6295868b0d66 0x272089c1090225 0x12be35b85231092)) (q (w 0x22943728253069d 0xd7418f83e118c6 0x91c49144b38292 0x8a459d44b9825e) (w 0x2eea25fc3170b76 0x133e1d181c38386 0x25e5b38125012d 0x8e414983250665))) (q (q (w 0x9e412682d705f6 0xd0211cc3490492 0x12bc4694333844a 0x134649389c9138e) (w 0xd94188c3110d8d 0x8ce359823289bb 0xd541a982cd04f1 0xd541208292859b)) (q (w 0x13ee4a98a2d064a 0x28044ff83270821 0x89e11389108823 0x9e2281c4a91a7d) (w 0x2a3a286c249066e 0x143e1718ed3058a 0x2d9206ac0a701a9 0x22410d4513864e)))) (q (q (q (w 0xc9c3a6809d05ae 0x12e412486b50d6e 0x8c210dc37108b2 0x1f7c23f45178cfa) (w 0x149e32b86551b06 0x30e2211c7b10845 0x1ad413785e90692 0xa0c14686890d62)) (q (w 0x86c22c84b90492 0x4a4289421b87be 0x92418b8af68973 0xc7c0ff877c8a27) (w 0x93229dc00b06ba 0x8cc294424d859a 0x52a119c62b0852 0x52e1db88450482))) (q (q (w 0x3400980170139 0x3c425c8488801b 0x4e1b083df03ea 0x3200bc0c9090d) (w 0x22404e40f18b22 0x7d6193807d80fa 0x3932166c1290131 0x25a21dbcab70e56)) (q (w 0x140c4b944879416 0x1536734847e8a07 0x3cc05680c70555 0x13fc1554047808e) (w 0x2ada063c0470a12 0x275a155c2ef00d6 0x32c006412b8256 0xb5c17d803e8ac7))))) (q (q (q (q (w 0x314201fc40d05be 0xbdc707456589ca 0x14fe29f81928adb 0x7743d687d10019) (w 0x16460e58eb28b1b 0xd361a68dc304e1 0x16b645e81bb10fd 0x156a2d8c3071ba5)) (q (w 0xbfc28645b5838a 0xd3c09483e900fa 0x9244ec83671a8e 0xe4217fc67f066e) (w 0x34b21c8c4590d6a 0xf7c1aa839100ae 0x116435a83610492 0x20404684028723))) (q (q (w 0x2ac16c80f48103 0x15642a6408d83ae 0x304c1e8853d0b0a 0x18347198c6501d2) (w 0x2ac2055c1c109de 0x15c12643e98b06 0xc5c57b8d2d009a 0x11fa201c2490b76)) (q (w 0x2d8c01144e389c6 0x36143b4832f0662 0xe740dc829d0e92 0x20943cb87ab0c1a) (w 0x8e68a881b139a 0xfcc06482fd05b9 0x1d221f9c689048a 0x3482286cb9b1cf6)))) (q (q (q (w 0xb5412945cb8af6 0xa5c6c2850c8b9f 0x1eac3cb87250e56 0x209408c811d00d2) (w 0x6ec3618c09022a 0x17465c5833e8a1b 0x41c0c680610e49 0x1eac6bc850d1b0a)) (q (w 0x20943ad81d11d56 0x174e20483990d86 0x1f1a2f2c8ef0865 0x41c39283c50dc2) (w 0x3aac0a18c0900c2 0xde42b288250eb6 0x183c36188230fde 0x179e2ac8be4878b))) (q (q (w 0x15941bc8ed70789 0x179c412875b1d56 0x183c36188230fde 0x15f423243c58376) (w 0xc745ad823f072a 0x8fe220843f09de 0x393c72c80510b9d 0x1b72028c12d035a)) (q (w 0x4b42c64441872a 0x10ce1e884328b1b 0x2d0450e88ef1dad 0x6ec1bc88250eb6) (w 0x1cc1ea88230fde 0x1f721eac1bb104a 0xeda03cc079010a 0x1eac14b8c090232))))))) (q (q (q (q (q (q (w 0xa5e36188250f2e 0x30240a2811d00d6 0x1ae36188250eb6 0xe8c61e855d040d) (w 0x1fd208ec8230fde 0x7b452e42078836 0x179c083806283db 0x17f41bc85650286)) (q (w 0x202441187ef0376 0x18e36188250eb6 0x13e027804914b9 0x4721dbc2291ac9) (w 0x188c074411d8396 0x173e36188230fde 0x162a2f5c7a31549 0x3aac33545fd8992))) (q (q (w 0xff41e9843a8c07 0x11fc3e18bdf1826 0x184c1bc8c01143a 0x1fbc47788250f56) (w 0x55a30cc9ab1046 0x43c62c461b811e 0x1e2c17c8def144a 0xffc14e8d850e52)) (q (w 0xf4c3d5875b139a 0x1b0c3a488251036 0x210217cc1b9073a 0x22a230ec2130ff2) (w 0xc60188889036a 0x3ca310c249181d 0x3ce0eb8ce90ac6 0xdc420643138626)))) (q (q (q (w 0x37742b6437183d2 0xc4c42c45639c26 0xa2a189cc230a3a 0x1e5c65f451d8d0e) (w 0x188e1e8854c8adb 0xee42f9857912dd 0x15cc5e945799342 0x4644088c588ae7)) (q (w 0x1fbc50e87c70ae6 0x21e43d287a91646 0xaa208cc1d1073a 0x361421e846f0f62) (w 0x203c1ff82ef0a9a 0x1fac3f687ab14aa 0x4642d483d10fe6 0xaa62fc84ef073a))) (q (q (w 0x153432b873b13e9 0x4642c283d307a2 0xaa62fc84ef0552 0xf9c149832506a1) (w 0x41c29343e7896e 0x1a7c2648043063a 0x203c56287bf028a 0x289c52a87751646)) (q (w 0x28243d187a50f4e 0xbcc2778b3d0efa 0x744039839d0c22 0x67c7558ab68087) (w 0x1fcc27085850eb6 0xf4c0e884330eba 0x114208cc11907a2 0x16a41c687ed101e))))) (q (q (q (q (w 0x13bc308859d1412 0x31dc149419f9362 0x1b2420c83eb076a 0x202c634431d896e) (w 0x20e40f383e310b2 0x18142df864f0a3e 0x1424006443d9362 0x29404e445189fe)) (q (w 0x1e40f78ab3018e 0x3d4056800c818f 0x1e40f78dcd018e 0x4fc1558144818f) (w 0x1e8c3a983f907fe 0xaae17e8dae83df 0xbf6331850b1ca1 0x39fc0528085013d))) (q (q (w 0x265a042c4b703b2 0x15a4006409f928e 0xe943c043f98aea 0x1f4c467446f872a) (w 0x169423885aa8993 0x1d6c4e687a90fe6 0x25ba238c7530eb2 0x108c1754437886e)) (q (w 0x29545408d7b093e 0xe54196877b139a 0x43c3f987e90fd6 0x10dc54b8acd14fa) (w 0x184427780731352 0x19f40c542eb92de 0x12dc1eb80e30196 0xf6625b83d88317)))) (q (q (q (w 0x2a7a149c4b70525 0x12dc1da4423896e 0x10de25b8862876b 0xeba270c4b71089) (w 0x12dc51643af896e 0x142625b88a689ff 0x105a28fc4b7170d 0x12dc4804417896e)) (q (w 0x153625b8c8e8a4f 0x3582137c4b704dd 0x12dc1904569896e 0x15ce25b85e08643) (w 0x3a722dfc4b7185d 0x12dc41345e1896e 0x189e25b8eb48be7 0xc6a1ebc4b707ad))) (q (q (w 0x12dc3a6431b896e 0x18ae25b88128c53 0xb42316c4b70e5d 0x12dc15042d1896e) (w 0x9d625b82748543 0x132a00cc4b70031 0x12dc24144cb896e 0x86e25b821a8907)) (q (w 0xfa17fc4b705fd 0x12dc1a6403f896e 0x8e625b8238869b 0x13ea0a5c4b70295) (w 0x27c41c244b7896e 0x13ee1968260870b 0x6ac171823d15e1 0x106c04988e48357)))))) (q (q (q (q (q (w 0x18be3858868847b 0x5e1a580170359 0x103416b8b710525 0xd2e1ee8361075e) (w 0x1754460802f0701 0x18ce3ee868b086a 0x29b231ac5350281 0x9241b0834b0d12)) (q (w 0x2ad21a5c1d907be 0x102c3ab8afb0a66 0x11fc45d834b0c22 0x16842c08583113a) (w 0x256427785590aba 0x26c443e897f1352 0x1162299c57b0aa2 0x2ea4467463797de))) (q (q (w 0x1b143ee8343165a 0x22ec2dd89c315d2 0x18dc4a382bf132e 0x25fc277855d113a) (w 0x15444b789b110fa 0x1c444c5463b87be 0x24fc4fe863b0c7b 0x106c0e783148c77)) (q (w 0x16c429488591d16 0xe441b086b70be2 0xc561ef896f08b2 0x7b437b804d0bdd) (w 0xf5c0d687d10d6a 0x3146dd8251165a 0xf7c4d88e7f0462 0xcb416d404d83b2)))) (q (q (q (w 0x22ec026885914ea 0x14cc18a8611057e 0x26c44bf859d09de 0xe342a8887d12de) (w 0x18f41d3889d0dae 0x26844fe893f0c76 0x7b42a9863c83db 0x233a0f6c9fd127e)) (q (w 0xebc343818f0962 0x14c44ef8d3d0dfa 0xb6e0ec8ae907ca 0xd841f983af0b61) (w 0x18d456343d787be 0x227442c83d700e6 0x1ee43f485ed1c0a 0x22ec277878f0ea6))) (q (q (w 0x265a1ebc97f0b06 0x11644ad8947086a 0x2dec35887f50686 0xb6c33e86870dfa) (w 0xf5c086889d0d8a 0x25fc4c585831176 0xf7c43e896f1362 0xf5e4d087110af6)) (q (w 0xd2c53686870cf9 0xd2e1ef824906c2 0x1abc2a68b670309 0x1f4437e87371b76) (w 0xf7c026867d0d0e 0x73c175404d83b2 0x22ec1a5804d10b2 0x26c44bf898b0b06))))) (q (q (q (q (w 0x22741c6857b10fa 0x26841eb8711074e 0x6162778776809b 0xbae4b7863d1362) (w 0x16c433e86e308d5 0xd8418a86b50be2 0xf7c12484590722 0xc564d8896f09de)) (q (w 0x127c0a0823f09f5 0x1cc3088ac70a72 0x273452a880f062a 0x1fac3f6875b0ef6) (w 0x13bc2d187f30fd2 0x26c44bf89a91316 0xe941c6887d12de 0x1c4417583a7113a))) (q (q (w 0x100a026c9a1009a 0x13449f414186c2 0x25fc35f81ed13fa 0x7b65d48d02809b) (w 0x2f542058bd11b25 0x11fc44e88030696 0x15742d0859f0f06 0x26844d489590ab2)) (q (w 0x15ec4d889970ca2 0x160c45d85810afa 0x24c484423f92fe 0x102c0be81e3060e) (w 0x2f143ad875f10b2 0x2a5441b84df09ea 0x4341d381c50486 0x24e4bf89a912b2)))) (q (q (q (w 0x78e2cb8dc10a2d 0x251c53a838d10b2 0x22741a58bd50426 0x160c45d823f0126) (w 0x24fc43e857b0afa 0x1341d689970ca2 0x268447889b51362 0x20411c409392fe)) (q (w 0x3704118408186c2 0x29d41c688590473 0x2045ea8213128e 0x194449f887d0d8a) (w 0x26c402683ad132e 0x26d42ae889d0aa2 0x8fe4bf89a111e2 0x20622c83270101))) (q (q (w 0x1d7403082e311c5 0x139471042e38886 0x2f12171c2e3098e 0x2d3c4df80611d76) (w 0x47c0dd82e31642 0x154c2ac823f1176 0x21f422989a912b2 0x84c5ea80930ca2)) (q (w 0x265c4a383a5072a 0x24fc02683ad0102 0x268447889b51362 0x78c45d409392fe) (w 0x22743f488591a62 0x24c31288e714ea 0x2f541098947071a 0xeb44cb86510102)))))))) (q (q (q (q (q (q (q (w 0x26d4026893f10fa 0x26c44bf89a111e2 0x262c136804c8127 0x1364bf86bf0126) (w 0x185423f8ebb1699 0xfd438f40939aae 0x25fc478859d03c7 0x8fe13589a1009a)) (q (w 0x233a171c47512fd 0x16ec59886330686 0x31c42c42eb8ade 0xc564d882df05ee) (w 0x265c64b86511546 0x1b140ed8ae905d6 0xd2e5a6810d113a 0x6c417183f505d5))) (q (q (w 0x2ba4362823f1316 0x233a1c8c04d0022 0x15cc3438dbb1882 0xb6433884230ad2) (w 0x265c64b83f3018e 0x2ba442c84510722 0x440e6856f0d8a 0x26d402689b110fa)) (q (w 0x8fc4c5859505c6 0x21f44d8834b018f 0xe7411f898b07ea 0xd2e02682e3136a) (w 0x7ba1c8c39d1d1d 0x17a20f7c39d0522 0xf5e2dd8249062e 0x18a2221c0730a35)))) (q (q (q (w 0x1a1c125822d0446 0xc5c1eb8af70402 0x9242dd8b310806 0x136c6f588368403) (w 0x88e2af87c70dbe 0x2a0c60c87a30439 0x194411184e9083a 0x41c10089971c56)) (q (w 0x262c2c3858903de 0xfd40078391047e 0x22ec22189591352 0x26d41ce896f0696) (w 0x21f44d8804d05c6 0x39dc55041ef92fe 0x8044cb86511546 0x355c08781070e4a))) (q (q (w 0x3c22181ef169a 0x26a44ac834b1176 0xfd443e89b112fe 0x26d41ce823f1316) (w 0x25bc4d0804d05c6 0x9546458778801f 0x3143aa851305e6 0x21640f285dd035a)) (q (w 0xfd443e89b11c0e 0x13417189b5073a 0x262c2ca83f112de 0xbaa0f2c0c7047e) (w 0x227436281db15d2 0xfd443e81e5021a 0xb8c11f898b009a 0x2a0c18a872283cb))))) (q (q (q (q (w 0x164c086889d15d2 0x19441248357064e 0x31c0f28997192e 0x45c08f88bb07e2) (w 0x21f44d8897f001e 0x26d41ce823f1316 0x9b44d0804d05c6 0x3e135823f1316)) (q (w 0x3a026c73b07fd 0x1032063c93f0e1e 0x3320f2c1d9075e 0x73c6d841ef8d6a) (w 0x87662b826e8403 0x9241f88b7b0bd1 0x3c33f83370af6 0x8bc3568c388447))) (q (q (w 0xfc460785e913b2 0xcdc117c67f0492 0x1f04607423f801e 0x214404982490ab2) (w 0x8fc45d811f0b06 0x23c419b89b5073a 0x25fc4d4895913f2 0x262c0e8896f001e)) (q (w 0x26d211fc87d018e 0x512125c97f08ea 0x744086855d08e2 0x30e421a87f4862b) (w 0x2e5456083f112b6 0xd1c4cb800f0d8a 0x25fc1ce89a903a2 0x92c18a889d13f2)))) (q (q (q (w 0x262c4b7823f00e6 0xc5e4ac887d018e 0x214427382e90231 0x47c2c182bf06da) (w 0x92c1ce83171176 0x25644c581d1047e 0x25bc063897f1352 0x1c34007411990fa)) (q (w 0x2fa208cc119047f 0x5f42f680db0936 0x1e3c39c87ef0f46 0x15f42c08315105a) (w 0x262a06dc10d0736 0x26d406d823f847e 0x256444e801105c6 0x3c348897f1352))) (q (q (w 0x464229887d018e 0x36e38089b48023 0x1c946a88b370341 0xfac315406780ce) (w 0x19c42c81d714ca 0x4fc08b81210236 0x25643628829028a 0x7441ce857b1352)) (q (w 0x36c0638ae91846 0x160c45d801110fa 0x19e007811912fe 0x68623f855909d9) (w 0x160c45d8223129d 0x3a641ff422392fe 0x289c3d485591b06 0xe743a9875908e2)))))) (q (q (q (q (q (w 0x233c3428b448497 0x11fc50084930d62 0x92c0a1840b022e 0x256411182550426) (w 0x7442bd83f51352 0x22ec57485810afa 0x16c4cb897f0b06 0x21f400880db018e)) (q (w 0x682111c00f0232 0x29e202fc05f1d76 0xffc23f87a30ab2 0x3cc03082df1d76) (w 0x17402f88590626 0x265c61180670446 0x160c45d805b15d2 0x25640e8857d0b02))) (q (q (w 0xe7443e897f1352 0x3c08c801101b6 0x1c344c54011818e 0x46007801100bf) (w 0xb8c4da8b371879 0x434063839b0022 0x19e11f887d113a 0x1f14079c6c50139)) (q (w 0x233c3598a448343 0x19fc124876d0bd2 0x464058897f129e 0x88e0338ae9001e) (w 0x8fe6b18b251575 0xc341f38e1d0701 0x75c3628a650606 0x9540338ae91846)))) (q (q (q (w 0x88c54c855107ea 0xe74008800f0232 0x31c0e882e3136a 0xbc4517406790fa) (w 0x88c109806710b2 0x3c08c805b132e 0x26d443e81d1073a 0x14aa033c0c705c6)) (q (w 0x19fc12485e90d66 0x18844a742238162 0x88c4a7424b8872 0x2c412581a30aa2) (w 0x22ec08f800f0232 0x25fc063887d00ce 0x95646587d68497 0x16a412a84bd13d9))) (q (q (w 0x97c205847f1d96 0x22ec1258a990ab2 0x25640e8885100ce 0x265c008897f1352) (w 0x3c08c887d00b6 0x31c17189b5073a 0x2682007c00f00be 0x24b40a640118436)) (q (w 0x19e1b1800e80bf 0x77c0ab40c7927e 0xbec12285448233 0x79416b8292848b) (w 0xf940ce8161048a 0x34f435680cc833b 0x3c1ba8118819b 0x24fc4bf85831176))))) (q (q (q (q (w 0x57c3c9889c83cb 0x23c09388590352 0x13bc0f2800f00fa 0x77c2bd89b112de) (w 0x25fc2c188bb07ca 0x49e49f89fb001e 0x1a7401086791509 0x2146e540218d3e)) (q (w 0x1bf4346804e83cb 0x306c2978523082e 0x8b42668046809f 0x14bc2908523082e) (w 0xdc41d7804f0432 0x11e007814d03ca 0x13e2008b2707b1 0x216402782cf008d))) (q (q (w 0x227401082df01b2 0x1742a885590aba 0x322423085a30836 0x272c57d880f0fce) (w 0x10fc06e81b10fb2 0x25644d085791dd2 0x1674232800f1352 0x25fc4d8896f09de)) (q (w 0x2cc24688ce8043 0x372c0c48187075e 0x40a023c1df033a 0x57c1d789ef03de) (w 0x53403e85231696 0x3c0ef8ae9008e 0x3c10d8020808f 0xdd44fd893f024e)))) (q (q (q (w 0x13d46304021801e 0x227442c855d0486 0x3c0d881e903e2 0x22ec328858302ae) (w 0x3c1d68119132e 0x26c4010809512fe 0x3c1ba89fb127e 0x3a010c93f0e1e)) (q (w 0x2ce49f804f82aa 0x1adc4f585490a5d 0x1f745b281a9005a 0x2cc25c812d1236) (w 0x77c1f2857b00ce 0x118a059c93f001e 0x1b744188a55040e 0x154433e86870dfa))) (q (q (w 0x25bc30884ef05b6 0x36602e83e51362 0x15ec4fc80b3009e 0x2ce49f89fb0042) (w 0x37206cc0d913f1 0x25fc4b7843f0e4e 0x17cc1de8e348233 0x166408c89a1025a)) (q (w 0x2274027805d01b2 0x2cc0c285510aba 0x26c44b7800f03be 0x24fc4fd802100ce) (w 0x7a40338156809f 0x160c0c2855d113a 0x25fc4d8896f1176 0x2da43ee40b3801e))))))) (q (q (q (q (q (q (w 0x2cc25c83df1236 0x22ec2c181850aa2 0x3c4b78067009e 0x25fc4d889fb127e) (w 0x19e1d6809e809f 0x844fd89b1009e 0x532010c93f0e1e 0x9ac008404f80fa)) (q (w 0x532008c93f001e 0x20c20b409f83d2 0xb4144407780ee 0x7a40a6852f1236) (w 0xf7c2a8855d113a 0x27aa059cb650d6e 0x27bc0d6854316e6 0x20c0168aab0a5e))) (q (q (w 0x252412887dd029a 0x248c25c81df0f2a 0x2d9435b86b107be 0x26c42c18184805b) (w 0xb445d40d992de 0x25fc4fd80b301b2 0x8408b893f001e 0x17fc5374021818e)) (q (w 0x1c3c010402d887e 0x19c4fe4021927e 0x1c3c01080111362 0x15440c44011927e) (w 0xe9c44e81e9071a 0x86007893f0022 0xfac37e812b0931 0x26841fc804680cf)))) (q (q (q (w 0x1f9c4e5879101ba 0x19c2bd85991276 0x2db4194807d0042 0xb5c211829302c2) (w 0xf9420685b105f6 0x22740f4896f071a 0x24fc00889fd074e 0x3ba2010c00f06ea)) (q (w 0x268442c8117037e 0x86c03e85b1013e 0x22ec2c184b907be 0x24fc00783750042) (w 0xe9c44e896f071a 0x25fc4d8801113fa 0x9d407182d08043 0x11e0f483e5081a))) (q (q (w 0x6b455586b10f29 0x11c096835516ca 0x15ec2c188bb07ca 0x22740f4838d12fe) (w 0x24fc00889fd074e 0x14ba023c0c7001e 0x1adc20d87950cfa 0x2cc5b2829f0d62)) (q (w 0x26c427781e9025a 0x13e2033c3df12de 0x310c3f981810592 0x6fc1f48277005a) (w 0x25fc03880671176 0x26c44b7861109de 0x19c139885880cf 0x31c02383b105be))))) (q (q (q (q (w 0xe541c689b10042 0xe9c44e81e9074a 0x3c49f801113fa 0x1222010c93f0e1e) (w 0xd8c25c83df16c2 0x27f41d3889d03d2 0x84008893f001e 0xd4c0fa824c8023)) (q (w 0x861b383370492 0x4b40ea86c5009d 0xb2027c367008f 0x236a016c07109e2) (w 0x395a033c469140e 0x14041fc409f8106 0xc3467484c88167 0x16fa063c7cb0702))) (q (q (w 0x2cc06340d98aee 0x2ce00883f50b3a 0x31e2bb877f0c4d 0x4b43628e2d029d) (w 0x10c428a40dd83aa 0x29c1108ab3006a 0xa4a071c2d9081e 0x6a446780c902da)) (q (w 0x4660ee8125035a 0x26c43808c2d1369 0x49e61d89b4824b 0x9ea092ca090249) (w 0x2d1434783050d42 0xc9c19286b1096e 0x90412483f106a2 0x4ae096836713fe)))) (q (q (q (w 0x4ac6e780b50f5d 0x104425b80890442 0x116a05ac12d06ce 0x203c4da8ecd0d92) (w 0x1df417987a708aa 0x2d12095c1cb09de 0x108c054850b0bbe 0x7740d680c90232)) (q (w 0x2a604183f1025a 0x5c407a86a31639 0x2a4143830d014e 0x7740d480090106) (w 0xaea004c3f1025a 0x2bc33381a7046e 0xa4c31588cf002e 0x5a40b58a011a06))) (q (q (w 0x314004809d064e 0x1f440d681a90192 0x1574172885903ba 0x26c438089b50792) (w 0xfc40ba83f50256 0x3c1cd80b5025a 0x492004c96f0022 0x3c05a80090af6)) (q (w 0x441cd81cb12de 0xee42018e2a8013 0x2fc200bc9b112de 0x33645568677079e) (w 0x88431440a987ea 0x3a0413886b5125a 0x924344834f06aa 0x1afc62189a105be)))))) (q (q (q (q (q (w 0xd9c36486fd0cee 0x160c093896f09de 0x5c0548859011e 0x1eac3f6880f06ce) (w 0x26c42778c7b0fe6 0x72c1cd80091176 0x1674008897f12de 0x10d431c40af801e)) (q (w 0x9c413d80350492 0x23c1b38221014e 0xaf45e3403585b2 0xacc157895b1b02) (w 0xd4c13886b5064e 0x13fc16c8035125a 0x2a442c808f015e 0x203c3f987ab0736))) (q (q (w 0x3944da82490fda 0x9ac4d08403132e 0x72c2778c7b002e 0x3c00488bb06ce) (w 0x16744bf801112de 0xb7c62140359362 0x8842f782710cee 0x24b462b826f00fa)) (q (w 0xd5435a8325064e 0x26841248583069e 0x3c1b3801704d6 0x72c4d8896f09de) (w 0x25fc00880091176 0xd601a86fb006a 0xd4057c2ff129d 0x30ea01ac97f001e)))) (q (q (q (w 0x28244d880db0b06 0x2445d8583006a 0x25bc00881cb0736 0xaac149400992fe) (w 0x31a201ac0e3014a 0x442ce80a9176a 0x17a054c6c91362 0xd9c0f3808f059e)) (q (w 0xa3435a821c80bf 0x18b41a783550506 0x31a4054864f0df6 0x2684124805f10b2) (w 0x1fb43d5880f04d6 0x22ec0e08c7b0fe6 0x442bb86c9009e 0x2444e859d12fe))) (q (q (w 0x5c4b789b109de 0x17a00bc00f06ce 0x231c47688590aa2 0x9ac4d08403132e) (w 0x70463d87ed101e 0x26d41ce80b51176 0x440078367002e 0x2444e859d12fe)) (q (w 0x5e4b789b109de 0x106418e83b50f11 0x22ec0ea812d1c9e 0x15dc2ce857b0b06) (w 0x1294518405f8d92 0x2b416580ed1a06 0x32404f858d04d2 0x36436283f10f2a))))) (q (q (q (q (w 0x70442c88bb025a 0x17c0cf81b103a6 0xfd400785770d92 0x22742ce897f12de) (w 0x1c7c00880170012 0x5e2ce801107ea 0x3c04180a50165 0x1c040e988590362)) (q (w 0x5c00881c11176 0x5a02fc009113a 0x20e4bf800f015e 0x6b43a280bd01bd) (w 0x19c46d857b0f4e 0x23e03884f105e2 0x163404f80ad0165 0x4b4362808f10b2))) (q (q (w 0x25bc00781d507e2 0x5c38089b5073a 0x440418009113a 0x1b6c170819a811f) (w 0x30041ff8841041a 0x1fa43d58797139a 0x128204fc39d0fe6 0x27343fe8841041a)) (q (w 0x1eec3d187c3144e 0x2a642ac809f0df2 0x22ec1ce858310a2 0x1c044da8083011e) (w 0x25bc00889a912b2 0x20e00b869112fe 0x2b41a2805f01e5 0x22ec1f8858d0a16)))) (q (q (q (w 0x5c004889d0382 0x4404181d310b2 0x31bc2084009801e 0x35d200bc12d06ce) (w 0x72c1cd801705e6 0xeb406e8997113a 0x22ec0048011001e 0x17e4d8897f0b06)) (q (w 0xd9c04a8c9d0c4d 0xb6405380ee8107 0x135426b84d30ad2 0x13f40a9892d0f36) (w 0xd9c04a8083057a 0x31c0fc40838d92 0xd9c0ab80170106 0x56c2a04083812a))) (q (q (w 0xf4c3c384eb178a 0x228460084570b4e 0x20ac41a87ab0fde 0x157412188d5106e) (w 0xffc2a88384811f 0x216449682f7193a 0x23c44e81e702a6 0x22ec02f89a912b2)) (q (w 0xd9c0ab81b1002e 0x26d4328839d012a 0x167400883f50106 0xeb44cb89b1001e) (w 0x10f44db40178012 0x70420d8d75071a 0x17842bb88bb0a62 0x26d436485c1113a))))))))) (q (q (q (q (q (q (q (q (w 0x265c00b82f3192e 0x24008800f075a 0x24b40a940179362 0xbfc1b380b1000e) (w 0x3c0048017012a 0x4b40ee814e80bf 0x23e1cd8a428107 0x1e6c76f88c51d49)) (q (w 0x27e2888c9d0856 0x28c41b875f02f5 0x29e0c980c30532 0xc9c053892d02b1) (w 0x48c04f809d0a46 0x4240888725006e 0x169c3e7847b011e 0x22ec2c18d850e52))) (q (q (w 0x33b442c80910106 0x1e8c3b187e9096a 0xe6c2ae865b14f2 0x26a44ac889d0396) (w 0x1a44229897f0b3a 0x265c02f8011001e 0x1c044da8009075a 0x232c4cb4037802e)) (q (w 0x26d41ce805f075a 0x2400880170e02 0x2c2c496814e8107 0xb7c0f380910a22) (w 0x1e8c46d83ff10b2 0x37445d81c10106 0x1c044da8037073a 0x24008800f00be)))) (q (q (q (w 0x1a1c71b4009802e 0x5e1b38db88023 0x54a01bc0091cbd 0x8a4296405f86ce) (w 0x3c02f892d086a 0x265c5d788c680bf 0x216401b89b500be 0x26c41b3815703e6)) (q (w 0x24fc44e839b12de 0x244c5800f0026 0xa1c0b7852a806f 0x4a41938103096e) (w 0xd9c01b807d0a46 0x3c004898b002e 0x55c094807c802f 0x262c00b81eb02a2))) (q (q (w 0x5e00783670012 0xde1b3809502a5 0xdc49685b71939 0x5c04a836702ae) (w 0x1c3400780091316 0x233a00bc0091316 0x6a42a58101012e 0x12144f54037829e)) (q (w 0x373202fc0c5165a 0x329402f80d30a96 0x7840d481ad0b72 0x1b4401b405f825a) (w 0x11342b580cf0f2a 0x1440d680cd00be 0x784096859507e2 0x244c5800f002e))))) (q (q (q (q (w 0xcc408986dc806f 0x8442518703136a 0x1d407080bf0182 0x1c427980df1a4e) (w 0x184400781371352 0x1e8c4e68a2705e6 0x203c3a287a50eea 0x262c0d9877d0f4e)) (q (w 0x1461cd80170012 0x37d202fc9db08a1 0x265c02f85b91662 0x7cc38189b5192e) (w 0xdc45d805110b2 0x24fc4d8896f113a 0x244c5800f0e22 0x1c0c4da8a51002e))) (q (q (w 0x6cc3be87a3139a 0x22741cd80371176 0x1c4449f89b1002e 0x12b201bc0091316) (w 0xda405c89dd0562 0x37d417582a11c9e 0x1a9c29585470032 0x325c4cb89c30956)) (q (w 0x80c38189df136a 0xdc0ba81eb0ade 0x262c0078711127e 0x1c344d880170012) (w 0x265a00cc0091316 0x26d44c58c9700b2 0x6400b89b11cbe 0x24fa007c00f0012)))) (q (q (q (w 0x262c00780178e22 0x244c5870d0012 0x3e35f899e8013 0x661d384ef0615) (w 0x2201bc03d199d 0x644c040518dfe 0x664be821710e2 0x4342ae8397152d)) (q (w 0x1afc01e88771346 0x17c35f8e9a80bf 0xf4007405f807a 0x2402f80758012) (w 0xc3a02fc0510032 0x263c3f987b719f6 0x15740e580e50b56 0xf44d180fd074e))) (q (q (w 0x6402f86bf09de 0x64007800900a2 0x660288009007a 0xde00480371121) (w 0x2401e80191a1d 0x258401e8ec88033 0x25ca00cc0190012 0x64281405f8952)) (q (w 0x241e584dc8033 0x26040e283a708ce 0x85c58486ff10e2 0x1f600c800912fa) (w 0x2662041c21108b9 0x1552047c87f00a6 0x48408d879f0e4a 0x1afc07e40978ab6)))))) (q (q (q (q (q (w 0x21dc029898e814f 0x2b64f980088153 0x9643cc8ce3012d 0x203c3f78335028a) (w 0x1e9c3d48a271646 0x1df42f187a30f4a 0xe6c041810d05e6 0xf40568ae70107)) (q (w 0x23a04bc00909ba 0x1704573408f8dfe 0x137404b89f3011e 0x4e4423408f8012) (w 0x1c5c018c03110d2 0x7140e581c90896 0x1f400c8009011e 0x25e1b98310811f))) (q (q (w 0x1c2c4958939084d 0x137422487530fd2 0x1372056c10d0c2e 0x6c2c080a30106) (w 0x17b40be80d70536 0x1ce41e381450b4a 0x20b43d187530fd2 0xf408680ad0892)) (q (w 0x6e2ae83a708a6 0x19442478a3f0485 0xea404b8b350782 0x2400d861701fa) (w 0x325c35f80a88107 0x3c01e84dd012f 0x2401e801b0106 0x6e047807d0032)))) (q (q (q (w 0x72c0e4870b0061 0x64004801b038a 0x3a7a00cc503006e 0x85c438401b807a) (w 0x25f201bc6bf0063 0x2203ec99f0d7e 0x1d44be40838e12 0x66041801880eb)) (q (w 0x32047c1f30c35 0xf469140a389fa 0x8ca056c5c50153 0x7545cc40af993a) (w 0x14ac64e84ae8163 0x171402880a88167 0x119c00440518012 0x274123842c8153))) (q (q (w 0x1e413240b58d8a 0x1b1405a8307010a 0x2a40538008810b 0x203c04d85fc8153) (w 0x8243d187a7139a 0x104205ac1d105ee 0x154415140bd82fe 0x38c4ba80bf8702)) (q (w 0x1e405e80a5076e 0x1b1405a884d03ae 0x25141fa86d5115e 0xe744e785f912f2) (w 0x25dc4b0836503a2 0x6402880a9007a 0x15fc15440b58012 0x25dc4bc8945016a))))) (q (q (q (q (w 0x25844e78009007a 0x2a40e88051073a 0x1e41bd8034816b 0xd943628281017a) (w 0x21e41ff82c105de 0x1fcc45787ab03ae 0x21442d4884d0552 0x13bc4e780b5054e)) (q (w 0x25144bc897712c2 0xe7400c8009007a 0xd605481d100a2 0x1e943cf8b230401) (w 0x381c104810f1d76 0x1044099809c816b 0x38c05f898e817b 0x1e405e80a5076e))) (q (q (w 0x1b1405a885303ae 0x22d44e7847f06ca 0xf44a8899b12ce 0xfd436a80190012) (w 0x2a40e88051073a 0xd42c185810afa 0x38a05ac0350d7e 0x12dc20881d700f2)) (q (w 0x47c45a83650d8a 0x259c4298093022e 0x2401e89511336 0xa9c42180350032) (w 0xe740e880b510a2 0xd435f80510152 0xf40de800909ba 0x2401e807d0012)))) (q (q (q (w 0x1f63858008806b 0x10c0c688370135 0xe740e882f30922 0x2584039807d1262) (w 0x17ec4bc894500a2 0x10e004803d12ee 0x25d40578575028d 0x24021807d08fa)) (q (w 0x10e02886d50032 0x282203ec0fd0011 0xe740e88e4b07ee 0xf44b3807300fa) (w 0x102a03ec0510012 0x210c3d2847f1646 0x24e1ce81d10efa 0xd402186bf00f9))) (q (q (w 0x160404980fc80fb 0xf44cd89510afa 0x263c2a880ae8127 0x7441798c97176e) (w 0xf404980fd073a 0x24021807d0d7e 0x2402f803500a2 0xb4c023403580ea)) (q (w 0xf443b88b50087 0x21bc1c58964808f 0x21bc02188ac80bf 0xc401e8e968087) (w 0x14645d6898e80eb 0x11c1698c7b0fd2 0x1afc1ce803d10ee 0x1fa41f4404789de))))))) (q (q (q (q (q (q (w 0x17c0b28bad1096 0xe74023886f0086 0xc400c8009014e 0x137401a850300a2) (w 0x6fc01640438012 0x2401a8074805b 0x1c2c05888a8808f 0x594016884680bf)) (q (w 0x1c2c497805f0b06 0xc400c80fd008e 0x2402180350a06 0x160c05888b4805b) (w 0x214a023c03d10ee 0x259c023806702ca 0xdc1ce803d10ee 0x140c01680510062))) (q (q (w 0x640048043006a 0x13d40df8ae0805b 0x211c13385511152 0x59405980b10ca2) (w 0x114c317870b077e 0x10c01680fd0bf6 0x6402880350a06 0x10c02880970012)) (q (w 0xc4004803d005a 0xd4018800f006a 0x3e0418009007a 0x66473832d0dbd) (w 0x260048707001d 0x272007c57d10a1 0x13142b0402d942e 0x2a5c399810d0a7a)))) (q (q (q (w 0xac3098e7918ca 0x2b1c03987ef08a6 0x244d58823154e 0x2408689e6806b) (w 0x11e1f980d88087 0x1274222801d0f69 0x1ac2b281070b9e 0x22444268047115e)) (q (w 0x7442cd8cbf1a52 0x1af448f87051262 0x1e5c2778acf0d92 0x208c3f78aa7104a) (w 0x3454410880f090e 0x76004860d08a6 0x2604028c6bd0011 0x5fc0f6401d803a))) (q (q (w 0x2ba425d844f001a 0x25dc448858b0492 0x18dc444405f8322 0x2b3c35e805e80cf) (w 0x114c410880f090e 0x31944778a3d0c1a 0x208c3f78a970aa6 0x17e00e80091a2a)) (q (w 0x24c408b83df080d 0x25dc457802300c6 0x20844078487159e 0x2430684531a2a) (w 0x1ae1de826e80c7 0x7402f86bd00c5 0xd84042405f8012 0x18e44b893710a6))))) (q (q (q (q (w 0xebc36f86511129 0x1ac401f8d3d071a 0x27340a0845906c2 0x168438f83f11036) (w 0x6c436a86c10af6 0x1d64ef81b6807f 0x113c04e8ba91659 0x18dc03a83ab0b32)) (q (w 0x154403386c515d2 0xfc4031803f1276 0x1fbc277860d08a6 0x28f436a8d151046) (w 0x73c0e88009003a 0x15c035403f80be 0xc9419385b1026a 0xd8420382490d6a))) (q (q (w 0x220441f83df08b2 0x73c01f88a9116a 0x28f402f81d10376 0x7600488fb003a) (w 0xfe00486bd17cd 0x15e34387f51689 0x15f429a80650cfa 0x20943ad802b0af6)) (q (w 0x114c410880f090e 0x184c5df841b158a 0x26ac4118aa700e6 0x298c49d405f8012) (w 0xfc4c085ad00be 0xd40e8891f00fe 0x203c24387ef0086 0x2efc20d84531042)))) (q (q (q (w 0x208c55380730c26 0xd6004801d1356 0x14c433e859900ad 0x1af44bb8891115e) (w 0x2efc20d803507aa 0x2a9c02180730056 0x208440784871046 0x7430984531356)) (q (w 0x1444be401d8012 0x2435d801d006b 0x241c480091a86 0xfe120834e803b) (w 0x260202bcbe71301 0x1c44498405f8e06 0x20943cb8d6700c7 0x74004805f1a2a))) (q (q (w 0xe04052817e80cb 0x1b1403c808d0ae6 0x24c4037884d08a2 0x76c2ca86d50e22) (w 0x19e0048ae90ade 0x175431983431a5d 0x25d469a85bb0416 0x24c423e868b05e6)) (q (w 0x2ba403386c50e22 0x19458481db0ade 0x1b5468a88250ef6 0x19600e800900be) (w 0x244bc802300c5 0x39e40dc80628047 0x19e00488af0046 0x19aa035c7110039)))))) (q (q (q (q (q (w 0x8c0358931073a 0x1944578067021e 0x25e400e897700be 0x2435d8009128a) (w 0x664e68018803b 0xd400486bd0039 0x741c48008803b 0x2435e87ff003b)) (q (w 0xd62fa801c8047 0x25dc19b8453045d 0x181c1eb897480cb 0x25e44a282f90cfe) (w 0x19445780090d22 0x45c3e8406592ee 0x22445a081a703ae 0x232c02181d112ea))) (q (q (w 0x213438683f112e6 0x1d6c4bb8453115e 0x206c1ce87ab1ac6 0x7403289ab104a) (w 0x10e0048023006a 0x1a4c02181b90c05 0x209440d875b139a 0xe74032802b1356)) (q (w 0x74229803507ea 0x50a00ec0230012 0x27b42c181bb1cda 0x1af400e4023823e) (w 0x21c400486bb0012 0x45200ec0090d7a 0x20943ad813f0076 0x45400180358d86)))) (q (q (q (w 0x1b0c412875b027e 0x21346e081a08007 0x2584457889112e6 0x21341f985be8077) (w 0x25ca021cd290aee 0x384c00140658e06 0x1b0c41287ab0502 0x7443c2872d0e82)) (q (w 0x7e00f829680cf 0x74408a803500ce 0x1b0c412879708da 0x384400140678012) (w 0x1b0c41287ab0502 0x7c3c2872d0e82 0x1e5c2368115006a 0xe00486c3104a))) (q (q (w 0x1b0c412856d0075 0xc00481b9039a 0x1692001c97700ce 0x2f2c3e1857f0a7e) (w 0x50c01c8cc912ea 0x1e040c0872b18b2 0x34e200fc5650f0a 0x22bc00f838f07a2)) (q (w 0x744694884d008e 0x22442bb870312e6 0x43c08386c912c2 0x25dc4c0856d0006) (w 0x1fbc41287650eb6 0x1b0c410880f1046 0x194c37740038012 0x1a641248e590c9e))))) (q (q (q (q (w 0xf3c163838d022e 0x7446bc8409027e 0x203c412875b0f56 0xb9c00486c31042) (w 0x305200fc98100ca 0x10c4b940358372 0x43436487031122 0x260401a88af003e)) (q (w 0x15c00182e712ee 0x20843d587ef101e 0x7436188251046 0x1c044be40038012) (w 0x25e4001801f9302 0x2ef437a809c8007 0x18044ba85bb097e 0x1b242f8870112fa))) (q (q (w 0x25dc4b08981006b 0x7400489450006 0x3324650867c8007 0xe61a4805b0b76) (w 0xee650868704b9 0x9243b683f90445 0x2435e80028087 0x11e10587e08007)) (q (w 0xbbc004840900c9 0x1c04498897d0732 0xc47880350e0a 0x2448f801d035e) (w 0x28a001c0090b5e 0x82c74340358a0e 0x224411c884c80af 0xe6c15c88af00da)))) (q (q (q (w 0x3a9c2868115071a 0x244bc89450c1e 0x264c426406783a2 0xcb458488af0472) (w 0x19c2e9838d0572 0x25e44a281d11d4e 0x1b0c412877b05e6 0x25f403280090c1e)) (q (w 0x23c43828be70e02 0x2448f81af0006 0xe00485af003a 0x385c0d281630019) (w 0x4cc03d80c50316 0xf7434882310276 0x1aec001406583b2 0x2d8c02340038012))) (q (q (w 0x20943cb83951b06 0x202023c81b139a 0x25844bb89310072 0xc51e8891003a) (w 0x34e4023838680cf 0x25d430086c30812 0x2244021803912fa 0x19c001839d147a)) (q (w 0x25e44bb89610692 0x8aa023c009003a 0xa443f7809b0aca 0xf3440d8823139a) (w 0x210c32886010d86 0x10c01c897d12ea 0x19c1ce81d1008e 0x25dc4bc89611122)))))))) (q (q (q (q (q (w 0x240018a3d003a 0xec574800c8073 0x2435e80388087 0x24c201cc0090d76) (w 0x153c006404793ee 0x163c63c89df045a 0xe44fb40678ade 0x1ae00486bd1262)) (q (w 0x22bc58481db00cd 0xf3411e884c80cf 0x2432886010ede 0x10a458a406f873a) (w 0x1bc4ba85bb1992 0x1ac00186d50692 0x258401c897312fa 0x1c3448b8051003a))) (q (q (w 0x2401c805112e6 0x1544105827c8073 0x1e5c2208d830ff6 0x1ae40d89cd104a) (w 0x19e00e806712c1 0x2402d8c9b12e9 0xc4be836f073a 0x1be00e89610072)) (q (w 0x243078de90d85 0x16740018067008e 0x1df2033c03900de 0x1eac031839d0372) (w 0x183c03386c3104a 0x2401c800300de 0x102414e838280c7 0x1eac1ce81d110f2)))) (q (q (q (w 0x1e5c6c1881b139a 0x2430486c3104a 0x16c4ba836f0426 0x19e4b0897d12f2) (w 0x1f1c5f48c591575 0x19642d285ab0b0a 0xde446587c90dae 0x208c3ad87ef1d56)) (q (w 0x182436188251036 0x25144bc805b12ea 0x6ec004897d12c2 0x1274210405b80ce) (w 0x17242378019021e 0x84c28786510f9a 0xf8c412877b128e 0x1b0c410880f1036))) (q (q (w 0x3a9a00cc0090c1e 0x19e004839d03a2 0x2448b8057065d 0x183c36188250f2e) (w 0x9d401440578012 0x1f44065859902fe 0x2ba401a80650cfa 0x76434883df109a)) (q (w 0x25845aa8029915e 0x183c36188250eb6 0x1961c680091262 0x19419689930051) (w 0x644ba8057071a 0xf1451e889112c2 0x24c43bd894512f2 0x183c361882500ce))))) (q (q (q (q (w 0x18c4b9800900b6 0x1af401c8003003a 0x272001c8710012 0xe745d640198856) (w 0x2435e8002803b 0x1c8451d83088007 0x114c04a824d12fa 0x25d2014c24906ce)) (q (w 0xe600489610c0e 0x25dc2f880030052 0x4bc666875480af 0x140c4be80210e42) (w 0xc1eb851309aa 0x25d2010c05712ee 0x258202bc0090c02 0x15c001850300b2))) (q (q (w 0x2401086910c1a 0x140c386897c8043 0x2244403884c80af 0x106c1018367011e) (w 0x741ce87a3079a 0x25d402f80030ca2 0x4c49840598a06 0x84001850300b2)) (q (w 0xd9c201401380ae 0xc4bb80530043 0xbfc00140138026 0x2435e801280af) (w 0x16604588ae8027 0xa413c801d0bd5 0x7044ba83670492 0xd2404a839d00b2)))) (q (q (q (w 0x159c64e401d8006 0x15c12680110e42 0x744c083670492 0x4600180950692) (w 0x15c4055804f115d 0x4dc43086d5073a 0x244be83f50006 0x22843118c12803b)) (q (w 0x15fc39e85610736 0x70450e85a90b56 0x218400e8e73115e 0xc1b38975026e) (w 0x15c4be84ef0492 0x206c1f188250f56 0x2436188230fde 0x25e400889610072))) (w 0x14c01080028023 0x176400980030022 0x8c0090d7a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8412152194057900466201),(1,1245237),(2,19949194611137382822494212),(3,1044961570877145221),(4,983093),(5,4362502177),(6,14631420108),(7,4612122917624860868640),(8,126997955518504),(10,10604216350),(11,136354542321728),(12,110514140233862),(13,136902083272768),(15,8322416726),(17,871613161145098342598279684121),(19,15504023604),(21,109959283499049),(22,125357748437124),(24,8053768216),(26,119860794826897),(27,8053907480),(29,8560329695528098447519),(30,2040039),(31,855785096216961064),(33,70126220852255383599964317),(35,6443155520),(38,279807093712908628154850344992),(40,712757),(41,15369576601),(42,12953116724),(47,15100510294),(53,13909876463652198375477),(59,950343643813781641),(63,10469974044),(68,84121834528808),(76,12349259828),(78,9798992004),(79,5111763974926418692309737966452869),(83,16710819904),(86,16913473660),(91,72845898136035275568423069),(92,5111711973284187454607561636053045),(93,515044717463179285298995593348),(106,7121222422059109458053),(109,136355616096376),(115,123709689569481),(116,4464580493531446640672),(120,123710025187532),(127,127003861770292),(142,13909408034861166895133),(158,689133765310586932),(164,12953264180),(165,106115556081704),(174,980480550526275350749570637851),(179,37783101264007120459997213),(187,5517045693220848859899575601864712),(203,139103389237300),(204,62569327638966539927036037),(209,29319845718415974894657558),(213,34155991790795351010910216),(219,76171551048213166906933438),(225,309519165702284251852175548441),(241,1135043461647171649),(254,19949194611138482535448580),(255,828760196360183869),(257,15101100189),(258,32039854985043498058162180),(262,1387177408263987241),(268,123160269267102),(269,127006546272296),(271,95118829191208),(274,90718635196456),(275,125906429837352),(278,14161658060),(282,1026915284114505769),(287,29318849472622859036835857),(291,11208286248),(292,15503515688),(297,1035923583015108649),(299,12953296948),(306,66800272769640569601327237),(310,1080987619117170808),(315,31435650370187261385113608),(319,1961687838644820449341805604379008460748215830276865253401),(320,3910993502291873857566),(322,262474118556631218402674139167),(325,72544330867511510353576126),(327,279796514173050877211459133460),(330,4612172460519565484064),(336,7785233148369635000465),(338,126034501461787381667758092),(339,4169401061503622676497),(342,1261025489527685125),(346,84118411411508),(347,70126147164342885387837594),(351,29319661219451688064376857),(358,101165338615860),(359,39881383678052764526946196796031959173),(374,1052283189273656539128162230280),(382,72846230231471797868667025),(396,309519165960682786820964196377),(397,950370032562618505),(399,1466420),(400,783720903834050612),(401,12013690932),(405,120958628175924),(409,846777893941313576),(412,846777896962129972),(413,103366442500148),(414,101167016476724),(415,103366039732276),(416,103366442385460),(417,127008761307271),(422,57733181584610906826932264),(428,12953526324),(429,12415565864),(430,12416393268),(431,16711622708),(436,9150666052579047833641),(437,8855486620552901754921),(439,7516897344),(443,9150666052579048063017),(444,12987070831177366765599),(447,10604191774),(452,10201538584),(463,8052809885368284702762095335383058),(473,11806767449630455439392),(477,139101174472756),(481,139100905775156),(493,1040437629144154287),(496,12617719860),(497,3416421),(502,1040429382202810518),(508,14832746653),(509,2535581005434108737882547498123296),(514,11806479192864682352657),(521,13422764104),(522,1130498624762978356),(527,309519164669266573278274854934),(529,16845750444),(537,32154429962150614369998101988517061029858499624991),(539,103915527053364),(541,15089999660526313381934),(551,119860593139845),(554,4612122911576070422557),(559,136352327458880),(563,16710811712),(574,76169410694408231476174889),(575,15053020595190753755202),(577,14765203508),(581,113263187828869),(586,16644964464),(595,10268893316),(601,9298194926836084277289),(602,11806479192864413949969),(604,12953264275),(608,13577312604388730724400),(609,708130115216726802933680914454),(613,596749968981847515467665702964),(615,37783101282017119312257049),(616,1121522214719660084),(624,106115557081140),(625,1010193228122389529720080900162),(635,1135030266031128732),(639,1564844),(641,1835104),(644,139100905914420),(654,72544072581568180509999294),(655,8560194557849107497092),(658,120959769034865),(659,828760199649271860),(669,96719710835868969290072105),(675,1794205),(677,1794203),(689,34156213156237182209867793),(690,12987016787981033013279),(691,139104328851662),(710,7527127353424409206929),(711,15101173961),(712,12986944727088997343261),(715,1040445326866243729),(729,455615736268187773978060488756),(730,12987016787980898770969),(734,15436906723),(738,16711123030),(739,1603336997580382213),(741,619042563678225061007240380511),(742,139104060407996),(744,66497856856305024539598900),(747,933479333619507373622207782929),(750,8301967182756440096913),(754,479138343962291096286975437379767795712031),(755,12987070839973862809632),(779,16107044928),(780,20771641868173959839391464044267569183),(782,3837377668281373466665),(790,1139548160517324957),(804,3925312291963820732886496538083328540830539796),(806,89464348029149190027550728),(820,96718677764131256136867865),(823,1843419),(825,5132068672287477190466749028606097),(832,16913465468),(833,1085495069049110703),(850,864776898751414333),(851,15100780691),(866,10671595667),(869,136354810478644),(882,1135012671898640540),(885,139101375758388),(890,16779067539),(912,84122774044758),(920,84631596490944097546346504),(921,871608923411475771952847912968),(929,3350797),(930,3481873),(932,4464580475937247166496),(940,3514649),(941,3547417),(942,262470492037476332793191841836),(944,3383583),(946,3547423),(947,689131017068421206),(954,3449129),(957,3547433),(958,11806425149670160670752),(959,139101711081605),(971,3547445),(973,936859236700397701),(974,7647087448024468304248801189298224),(975,15089828501747556081668),(981,3547457),(985,10330361345906179227665),(987,16712007833),(1000,7637807818416556523665),(1002,89464679944432381115809817),(1010,80273342496854),(1015,3514721),(1018,2056388),(1027,11806479219254303629329),(1031,3481969),(1072,548888),(1074,16711450676),(1075,49183545378064469805294304435057606662),(1077,7416419867933875036246),(1078,1026930674324283433),(1093,10671562804),(1100,12987070831177568067609),(1103,101167016550452),(1106,76169411045734638318485556),(1115,12617973812),(1119,136901949448244),(1124,19647332181191590783664148),(1125,1878056573977665577),(1126,309519165960660268822827343897),(1129,128107199135909),(1132,127005942497455),(1133,11806353092076122742801),(1136,1445714860993978404),(1137,257506036793989633953746829320),(1140,1130509071935569972),(1143,12987070831176427577376),(1146,144295842390971137499199812168315419279364),(1147,6789203547829985910836),(1148,1031425481684066356),(1155,1031425481348718644),(1157,68916188137911692437930036),(1163,1884281),(1166,138546787024920),(1167,15436030054),(1168,15301812324),(1172,34155733495824480477560849),(1187,4612194980714644938793),(1191,16644882519),(1195,11806353092076256960529),(1230,103366442246196),(1237,206716306792489),(1251,11007107124),(1252,16712007732),(1253,3383639),(1254,3416445),(1258,4612140935322375135264),(1265,16845971589),(1268,1135030265091489948),(1270,12618009843414641926169),(1274,3568289390562598732611920067987327424508715033),(1275,12952797270),(1280,101167016435862),(1286,31133418915280303409061913),(1289,136354542354552),(1295,16980263069),(1299,3416373),(1301,13758963869),(1303,2398346974700163596320),(1306,1013396238090027144),(1324,2629929),(1326,4868332964281059952614886513688712),(1339,13614165527149926465572),(1342,4612122918174146920480),(1353,828750303037956232),(1356,4612122919274463854624),(1361,4612172442924828983328),(1363,3514697),(1373,10330613552982870114321),(1389,279805582297411222430007156758),(1391,3023201),(1394,136904499495012),(1396,14698143901),(1417,3481897),(1422,130856582103199),(1423,86871620378757),(1424,3579060201952221798408),(1425,3449113),(1428,19647332181193240051105812),(1430,1040435979473903751),(1431,10330568530181138620424),(1432,15369773261),(1434,136904567234744),(1442,137454927200415),(1447,29319919505397767626555414),(1450,10330613552982870097937),(1453,32040297616812779986280454),(1456,905324690909896837),(1469,130857119236286),(1472,137451705065567),(1474,1445724207446794300),(1486,9298059818841827450941),(1490,1585320401457225760),(1493,15436030038),(1494,1878069771674361916),(1495,1661896989560578108),(1497,16644243480),(1500,106389641527147772022104089),(1506,123314603042287727034376258),(1510,10330361346456203501573),(1514,1117018059497611305),(1516,10920940888539839766533),(1520,119860593524822),(1523,16979247168),(1524,2271892346101135253292025345753104),(1525,208924121587772),(1535,108312969494662),(1536,11806479192865621934111),(1537,34155733401252737667211269),(1539,89464348029139843910148101),(1544,1337626270712234020),(1545,4464580475937112850464),(1561,257506036793998641153001570312),(1562,136349643104280),(1563,111225787599528250737033264),(1565,563003286044024861),(1597,12986944724889504325663),(1609,279807093676109723846278717476),(1614,14765596805),(1623,1139548160517439645),(1624,86441664369572614550757395),(1627,1085494517279801510),(1634,15101214877),(1662,36573843402994766131363857),(1665,97867676246166),(1667,116009618104470),(1672,106113610752150),(1674,206716307120201),(1683,89464347903048400192700433),(1684,61151627840759837748313717404443615249),(1687,125908712800453),(1696,16644833376),(1697,15033376864),(1705,111225344864159682557190192),(1723,136355548889175),(1724,11806353092076257017881),(1741,111225344855152482161532969),(1748,725163654659670032),(1750,10330568516987066195975),(1782,137452846440607),(1785,1387212595857367081),(1787,981896882443313287),(1796,10330568530181138620436),(1805,4169401061503622692881),(1809,99135754568056224505733137),(1810,99136086609449551411879953),(1852,4464440851152645595156),(1862,1013431975908999325),(1865,84628017435291377369079833),(1875,4464621008333759127584),(1878,11806208965891655467037),(1897,111225787599531549271654441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xc028821b1261 0x4600489170022 0x22009c265059d 0xb2c683401d86fe) (w 0x1d9c2178a5d0a5e 0x1b142c687d10192 0x1df40e0801d025a 0x1734316838d07de)) (q (w 0x25842778d9b0c9e 0x1eac2bb869100a6 0x34a442681e7104a 0x1fbc3648821101e) (w 0x26045f386c31046 0xc28180090022 0x24846f98672803b 0x34a442681e7003a))) (q (q (w 0x20843cb87ef101e 0x15dc36188251046 0x1a44001850300fe 0x244c08be70d92) (w 0x248200ec01f0022 0xe6c753402180a6 0x7c5f3801d0396 0x260400480110a06)) (q (w 0xbc467e401d80be 0x741ce80090022 0x218430c8960803f 0x240088003026e) (w 0x122a014c1c112f2 0x53c390842b0332 0xbf201cc1e70122 0x2ba42c683f91a5e)))) (q (q (q (w 0x4b40f383f10fa2 0x213401c8029115e 0x74448897d003e 0x232c4ba401f8006) (w 0x44361881b003e 0x7e00e839d0012 0x7a41b1886b1a21 0x140c00f836e8053)) (q (w 0x2436081e2803f 0x7c348801d0daa 0x1544211879c8073 0x4c16782df0602) (w 0x534096872101aa 0x1a4425c83df0ece 0x2436181e906c6 0x140c014896109de))) (q (q (w 0x1ac5ad40138006 0x176c4ba82c5008a 0x30dc6a982630836 0xbd40388e231c4a) (w 0x203c1068013109a 0x20843bd8797154e 0x1b0c27788251046 0xe4498802912c2)) (q (w 0x744bc80090022 0x7c00185031122 0xe7430e80108027 0x5cc1b482b6803f) (w 0x12c1438d030686 0x1f941508a350172 0x1c8435b86b3045a 0x1c3429586a70a8e))))) (q (q (q (q (w 0x25d40298b31086a 0x80c2b7841b003e 0x1b5400880090d82 0x24c444881eb003a) (w 0xc009859d13ee 0x218408e86c28027 0x740048003026e 0x2cc45f0401f8026)) (q (w 0x7c38685028053 0x5dc36e403992fa 0x289c4e687450662 0x13cc03887a30f4e) (w 0x4c1d384b5038e 0x11600882f3003a 0x14ac0a7852300ed 0x1b7421a85510e42))) (q (q (w 0x82c32789cd0baa 0xffc5178aa30f46 0x152c014404b8006 0xfc42ca85dd0352) (w 0x12c0d988af025a 0x21340f989170b76 0x25d40298961008a 0x140c01c847d05e6)) (q (w 0xc00483f5003e 0x4c1d386d50022 0x2a4c457401f803a 0x12e40d881b50ece) (w 0x13bc2eb80e9109a 0x25d402989610d86 0x15741b78691128e 0x7c498836313ee)))) (q (q (q (w 0xe9c00480110006 0x2435e801d0026 0xc01084128027 0x2400986090c26) (w 0xf0c65740038022 0x1af436540098006 0x14c26840118d82 0xd6c11340138006)) (q (w 0x1adc19f401d8006 0x7e00183c3143e 0x2682008c0030021 0x444bf86bf004e) (w 0x1bfc05680118006 0x70456d40218022 0xc191833c804f 0xe600188668053))) (q (q (w 0x1922022c1c10c31 0x16d45e68dad11ea 0x42025c1c51132 0x59c42e404f8e0e) (w 0x2cd4008405190f6 0x15e45f809c80a7 0x241c46984ff0a46 0xd7c18f88f910ca)) (q (w 0x16600180111392 0x1644be81671121 0x13c02989610042 0xc008835f003a) (w 0x16c233801080b7 0x2c8c3f7804a80b7 0x223c3be87a50f52 0x250c4b68969173a)))))) (q (q (q (q (q (w 0x15a025c6d510de 0xc7c1f88a010262 0x22e202bc00306be 0x2202031c99f141a) (w 0xbcc27782bf08aa 0x12c028805700c6 0xc7c47c803d00b2 0x13c029805b003a)) (q (w 0x2c008801306be 0x42009c0030042 0x4e02d8013014e 0x4400987090a05) (w 0xc15a88708023 0xc0eb84ca8027 0x1ec043809c803b 0x12e00183388043))) (q (q (w 0xcea027c0030679 0xc1ac40518006 0x15e001833e80a7 0xc7a02cc0030681) (w 0xc1dd405b8006 0x196001843680c7 0x222a033c00309c1 0xc44f406b8006)) (q (w 0x1c600188a480df 0x22da03ac0030a11 0xc47b40778006 0x1ee00188e880f3) (w 0x7f2002c0030009 0xc000407d8006 0x1fe00185268003 0x1baa040c003117d)))) (q (q (q (w 0xc48540838006 0x21e0018864810b 0x1cc2045c0030641 0xc4ce408d8006) (w 0x1560018054811f 0x262048c003032d 0xc2d940938006 0x25e00189c6812b)) (q (w 0x247204cc0031391 0xc09e409b8006 0x29600182568147 0xd7a053c00306b9) (w 0xc19540a98006 0x2b600181488157 0x892057c00301fd 0xc00540b18006))) (q (q (w 0x2ce00184828017 0x87a05ac00306b5 0xc1f040b98006 0x2fe0018332817b) (w 0xb32060c0030a75 0xc25940c38006 0x31e001814a818b 0x1742064c0030829)) (q (w 0x1c244b740038006 0x33637282528197 0x272058c0b1009d 0x2aa047c08f017e) (w 0x8d2055cb610306 0x24844cb40cf80de 0xac411a40d38022 0x440c7800300ae))))) (q (q (q (q (w 0x44067804e8007 0x193452c8eac809f 0x24fc056887c819f 0xd3c066805081ab) (w 0x2a402d803d0102 0x23e063808e8103 0x31e29884250459 0x1ee04e807b0de9)) (q (w 0x2d402d83ef007d 0x2e41a68058807f 0xd4c1a7804909fe 0x2c403f807b048e) (w 0xfe01f80b500b6 0x129c044834d017d 0x1241a64059816a 0x16c014804b013a))) (q (q (w 0x2e402c8b1f016a 0xd4c1a784ff07e2 0x37b41fc40298492 0xa2024c7f50a62) (w 0x23a014c0b500b6 0xa42de803f00aa 0x25b2014c011016a 0x20c04f403f8e0e)) (q (w 0x2d8464e818303f2 0xcc097897d12c2 0x2f404b8093009e 0x16c05680a700d6) (w 0x1af4019c8710052 0x2ac04f81f88097 0x26c44b7870100f2 0x24c027812f0096)))) (q (q (q (w 0x2b4053806b017a 0x72025c02900b6 0x30d200ec5110042 0x13a019c0330096) (w 0x12e05e80c50156 0x1b1c01f863110f6 0xcc01e80a90dfe 0x3a32019c02900b6)) (q (w 0x19bc2c780e701e2 0x16dc03c403f83d6 0x16c05380b3009e 0x2eca019c0290066) (w 0xce019887b0e0e 0x262202ac6bd0001 0x2da02cc98b0e0e 0x22c1fc84250a0a))) (q (q (w 0x187c1f6803b0086 0xca021c3f100b6 0x350c008802900aa 0x1e638380da80ab) (w 0x1e44d886ff1365 0x11cc128801880f3 0x130a00cc61f196e 0x154c3ed8be90eca)) (q (w 0x10e40d189ed169e 0x3ec4a789d50032 0x1402e851101ee 0x382459782ad10b2) (w 0x1e40e88dad0f66 0x1c1c4ac89971352 0xcc0008583023e 0x9fa00cc0110052))))))) (q (q (q (q (q (q (w 0x31ec1bc8ba5097a 0x1ea43f989ed1802 0x1d443ac875b1396 0x40e885830032) (w 0x25644d480790066 0x6600880290e0e 0x268412d85f71821 0x10c10a80250476)) (q (w 0x2d5408b807d1a06 0x265c02d8dad1576 0x2164036817512b2 0xa438386c5003a) (w 0xb0c12d40258022 0xe4c02b82810416 0x255c46d8405071a 0x1d5c3ac8b130f52))) (q (q (w 0x216403682f1004a 0x6445d86c5003a 0x40e8805b02ea 0x1e438389a90066) (w 0x2a6200cc0110052 0x124c5f4401d8b06 0x2c7401d823f001a 0x19fc30f85810a6e)) (q (w 0x15744a78c3b14fa 0x74400083a3001e 0x22ec1f880110052 0x22742ae83a3003a) (w 0x1c1c4d489590032 0x1e4019800103a2 0x2c7a007c0110052 0x13c049842b0092)))) (q (q (q (w 0x66014805b00fe 0xe8c1f8801d1171 0x6444d80810aba 0x400789b10152) (w 0xcc09b83f503a2 0xa402a80790daa 0x1c3c49f400f8022 0x9630b801d8e0e)) (q (w 0x154012800f00b1 0x154383896e801f 0x1c34007c00f12da 0x3e0078709092a) (w 0x25ba012c6bd06dd 0xee38480338826 0xb5441f8da901d5 0x304c1a7804505be))) (q (q (w 0x13fc051802f17d6 0x13c03f81ff1a4e 0x2f410582af0126 0x16c04b80a700d6) (w 0x1dec229886d0016 0x26ac40d89cd104a 0xe24008802902ea 0x140c43087010136)) (q (w 0x23bc2198880805f 0x1c0404d8beb023a 0x304c3a482e905c2 0x218403580bd071a) (w 0x2734229886d0016 0x26ac41187ef1036 0xbc1c480290022 0x19444e402f8a06))))) (q (q (q (q (w 0x2a644d0855d11b2 0x26c01885830d7e 0x22ec1c687010a06 0x29c03580bd0e0e) (w 0x21f2018c00b00b6 0x3c01780310e0e 0x22cc2e38004805f 0xac00080231b5a)) (q (w 0x272c40d83e308a6 0x3e441187ef1032 0x26ac412875b0286 0x2c0078e7900e6) (w 0x22c2018c0110052 0x20943ad89731d26 0xc2021c0291356 0x40118015023a))) (q (q (w 0x1d6c229802b0086 0x1fbc40c89cb104a 0xbc00789ab1046 0x11fa011c0290022) (w 0x36b43cf80390b22 0xac00082770e66 0x3e441187ef154e 0x2f64039875b0286)) (q (w 0x39e44d588250ef6 0x44014845310da 0x15c1c68beb1a86 0x340c11d82610416) (w 0x50c08b80230e02 0x206c3ad877b139a 0x114c43689ab104a 0x16c017800f00e6)))) (q (q (q (w 0x8e00880290016 0xde42f282e113e9 0x1ea43f9864d1802 0x1d643ad84e71626) (w 0x2cbc15f82770eae 0x256445d89b50c16 0x403989a9132e 0x202015c0110052)) (q (w 0x1c1c015403180e2 0x1c1c4c5402b8016 0xae380802b0073 0x34412786a905b9) (w 0x2dec06484230d06 0xb42278599168a 0x16c596867f15d2 0x30ea016c01107e2))) (q (q (w 0x13dc35781b70af6 0x19fc0168b1d113a 0xfd422989b5129e 0x401583f10e02) (w 0xe438380110052 0x3e007802f0046 0x3e00780250039 0x763db803d06d5)) (q (w 0x1afc4cf803d1aed 0x1c34007c00f12fa 0x8c38484948047 0x744b7400f801e) (w 0x76014801110de 0x18142fd803d131d 0x8e008802917aa 0x1e04280070a3d)))))) (q (q (q (q (q (w 0x29c05e88d900e9 0x26c48f86bd10e2 0x7fc5c2402580b6 0x25d4015c0c1014e) (w 0xa402d800f10e2 0x94016c6bd0022 0x29c00340258d76 0x21f41bb86f50636)) (q (w 0x16c37f86c90122 0x1e01480110b7a 0xa402d80a70095 0x15741d183fa805f) (w 0x64040885d079e 0x21d4439887d0152 0x1a44003809b005e 0xa400582f307ea))) (q (q (w 0x8640db40078022 0x278c27f807513d2 0x1bc46c8bff0156 0x30c05e80af009e) (w 0x21f404b80a700d6 0x9400e8007007a 0xfd4007869100b6 0xb404d40078052)) (q (w 0x26a00ec0070e06 0x7401b40258e06 0x21642cb88ba805b 0x1e8c3be88070366) (w 0x268400683a3175a 0x163c01f8997113a 0x44014866f0e12 0x21f401e8876805f)))) (q (q (q (w 0x32c012802d005e 0x1e003800f003a 0x4400ec00112e5 0xbe35e802d8052) (w 0x640184037800e 0x26d402d80318152 0x1c01b813707ea 0x37dc04e40398052)) (q (w 0x11dc23c842b084a 0x1bd42908021006a 0x1b242de83770122 0x8600880290dfe) (w 0x1dfc00482b30469 0x260088029003e 0x6542b28ba502b9 0x1d8459187ef073e))) (q (q (w 0x1e843d287a9020a 0x160c1798d791192 0x14aa00fc029023e 0x2c8201ac567018e) (w 0x47c0678c33050a 0x136405d403f8052 0x1a1c27e879b0516 0x17401a8481088e)) (q (w 0x7dc00f83cf007e 0x24a442c80210bb2 0x1a440c88583023e 0x4dc17983f50046) (w 0x265c4d4898b0016 0x1b24004889d12b2 0x7e00880290dfe 0x8c2b18b811c35))))) (q (q (q (q (w 0xa9c08b85ca807f 0xfc140837d047e 0x1b427a80cf0356 0x1764010885903f6) (w 0x4dc1fa80230d22 0x265c4d4898b0016 0xfc43648009113a 0x4401486ff1176)) (q (w 0xd42cc851c8013 0x22ec1f880091342 0x1bfc1fa8691003e 0x1ea41d980568013) (w 0x50c47187590416 0x7e01482f30046 0xb401b80090071 0x25c2004c007001e))) (q (q (w 0xdc004896f0dfe 0x143b08cb08013 0xbcc6bc8b290f42 0x408f8583001e) (w 0xa92010c0290022 0x10ec3d1820f0142 0x2f144fa875d0e86 0xc6417984e509d6)) (q (w 0x31ea01ac0290ca2 0xf4401a8c3715be 0x184034802107a6 0x160c08f8929003e) (w 0xc6402d82f30046 0x1944000800b052a 0x860088029001e 0x13042f382050b85)))) (q (q (q (w 0x1dd440787ef180e 0x1e943d387a907c6 0x414a80230f46 0x44014800f0ca2) (w 0xb0c53b8ed28003 0x15c140820b058e 0xff41c6837d0742 0x256401080010efa)) (q (w 0xbcc01189a9132e 0x16c0078009006e 0x4401480070016 0x1c09b83f50062) (w 0xa402d80090daa 0x6426788928043 0x844c1898b0152 0x2401b8007026e))) (q (q (w 0x660088029001e 0xe3402d80a900a1 0x25bc0e880010efa 0x644b2896912c6) (w 0x3c17980370012 0x60088029000e 0x9b400086bd00bd 0x1c00081370d22)) (q (w 0x43848033001e 0x341a18baa8013 0x151c51585250d66 0x70a006c56f198a) (w 0x25d400688910d4a 0x4401483f512fe 0x3435e826c801b 0x400381370d22)))))))) (q (q (q (q (q (w 0x4384800f0012 0x25d2000c0010076 0xe3405e40078022 0xa400588711d4e) (w 0x9c4d0400992fe 0x22ec03a811711b2 0x29c03580bd0126 0x140c00486bd186a)) (q (w 0x4007809b0dfe 0x2564002400d80b6 0x1af408d8c0302f2 0x36b40a181451772) (w 0x1e9c3ab87ed0efa 0x1cc00782f305da 0x3504002c0290002 0x5200cc02d01a6))) (q (q (w 0xbb415f8757011a 0xa4039800b09de 0x5437f898c802b 0x6405485c515ca) (w 0x4007800b001a 0x7fc5d7400d8022 0x21f44cb80a7186e 0x13bc02d80090d7a)) (q (w 0x417980230a06 0xa4008800f001a 0x324c10580868013 0x21cc43b865109de) (w 0xf41b587b710ea 0x422986910012 0x44014800f001a 0x265c0e880048013)))) (q (q (q (w 0xbc008802d1316 0xdac04c40058012 0x3c3488005007a 0x44014800108a6) (w 0x30410588e0800b 0x19440118871012e 0x14012800f000e 0xac4cb40098052)) (q (w 0x9400486bd10fa 0xa402d8005001e 0x10403e40098022 0x7c33487d5180e) (w 0x39e441287ab0ef6 0xbcc0118d15128a 0x1c039800b00b6 0x4002800900be))) (q (q (w 0x1e4bf8029001e 0x1a006c6bd1425 0xb5403240158d7a 0x76c68181ad0006) (w 0x47c45d83f10b2a 0x16c2b7801f022e 0x138a001c0290016 0x1342ab84970f3e)) (q (w 0x233420f828f0216 0x1944001889d0746 0x544d4899712b2 0x240398007001a) (w 0x3c17980230016 0x4401480050002 0x438480048003 0x35435e80128003))))) (q (q (q (w 0xa4008801d0002 0x1a0403180508007 0x16c001845f00a6 0x1af400140058002) (w 0x2541ed89a08007 0x227403b855d00ce 0x262c4cb8053014a 0x1402d8003127e)) (q (w 0xe0088001001e 0xc2ce8001008d 0x400180170d7a 0x1c2c00089308007) (w 0x400d40058006 0xc38580050006 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h59 h64 h74 h91 h106 h107 h108 h122 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R u1 Z842 1) 21),(R u128 Z1636 128),Z2658⟩,⟨⟨Z177,Z3940,Z177,Z177⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1889 101),Z2838⟩,⟨⟨(R u65 Z450 65),Z4025,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1216,Z2047,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z707,(R Z4131 u107 107),Z707,Z707⟩,(R u85 Z1481 85),Z2387,Z3521⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,Z921,(R Z1734 u42 42),Z2680⟩,⟨⟨(R Z269 u5 5),Z3961,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u21 Z1083 21),(R u37 Z1913 37),(R u128 Z2890 128)⟩,⟨⟨Z521,Z4044,Z521,Z521⟩,(R u121 Z1268 121),(R u121 (R u106 Z2096 106) 121),Z3317⟩,⟨⟨Z767,Z4151,Z767,Z767⟩,Z1515,Z2439,Z3614⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3899,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u91 Z967 91),Z1774,Z2699⟩,⟨⟨Z309,Z3982,Z309,Z309⟩,(R u21 Z1131 21),(R u37 Z1961 37),Z3052⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4077,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R Z1340 u74 74) u122 122),(R (R Z2299 u41 41) u61 61),Z3357⟩,⟨Z787,Z1544,Z2560,Z3660⟩⟩,⟨⟨⟨Z149,Z3920,Z149,Z149⟩,(R Z1013 u28 28),(R Z1843 u44 44),Z2790⟩,⟨⟨Z379,Z4003,Z379,Z379⟩,Z1187,Z2016,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z647,(R Z4104 u107 107),Z647,Z647⟩,(R u91 Z1425 91),(R Z2354 u42 42),Z3460⟩,⟨Z810,Z1587,Z2630,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z875 65) 85),(R u128 Z1650 128),Z2662⟩,⟨⟨Z181,Z3946,Z181,Z181⟩,(R u85 Z1064 85),(R u101 Z1894 101),(R u127 Z2850 127)⟩,⟨⟨Z465,Z4029,Z465,Z465⟩,Z1221,Z2052,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R Z720 u74 74),Z4137,(R Z720 u74 74),(R Z720 u74 74)⟩,(R u85 Z1493 85),Z2400,Z3528⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,Z925,(R u106 Z1752 106),Z2685⟩,⟨⟨Z286,Z3966,Z286,Z286⟩,(R u85 Z1104 85),(R u101 Z1934 101),(R u128 Z2903 128)⟩,⟨⟨(R u91 Z541 91),Z4048,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u121 Z1280 121),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3323⟩,⟨⟨Z773,Z4156,Z773,Z773⟩,Z1520,(R (R Z2460 u44 44) u64 64),Z3618⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3905,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z971 91),Z1798,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z334,Z3988,Z334,Z334⟩,(R u21 Z1145 21),(R u37 Z1972 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z597,Z4085,Z597,Z597⟩,(R u91 Z1373 91),(R u101 Z2311 101),Z3412⟩,⟨Z792,Z1549,(R Z2567 u58 58),Z3666⟩⟩,⟨⟨⟨Z155,Z3925,Z155,Z155⟩,Z1023,Z1850,Z2796⟩,⟨⟨Z397,Z4009,Z397,Z397⟩,Z1193,Z2023,(R u128 Z3198 128)⟩,⟨⟨Z656,Z4108,Z656,Z656⟩,(R u91 Z1429 91),(R u106 Z2362 106),Z3491⟩,⟨Z815,(R u127 (R u91 Z1592 91) 127),(R Z2642 u123 123),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,(R u37 (R u1 Z1672 1) 37),Z2666⟩,⟨⟨Z185,(R Z3951 u107 107),Z185,Z185⟩,(R u85 Z1073 85),(R u101 (R Z1904 u69 69) 101),Z2859⟩,⟨⟨Z476,Z4035,Z476,Z476⟩,Z1226,Z2056,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z724,Z4142,Z724,Z724⟩,Z1503,(R u127 Z2416 127),Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,Z929,(R u106 Z1756 106),Z2690⟩,⟨⟨Z290,Z3972,Z290,Z290⟩,(R u85 Z1108 85),(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨⟨(R u91 Z550 91),(R Z4069 u107 107),(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3328⟩,⟨⟨Z777,Z4162,Z777,Z777⟩,Z1532,(R u128 Z2471 128),Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3910,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z982 91),(R Z1817 u107 107),Z2764⟩,⟨⟨Z346,Z3993,Z346,Z346⟩,(R u85 Z1159 85),(R u101 Z1988 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4089,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,(R (R u91 Z1390 91) u123 123),Z2329,Z3432⟩,⟨Z796,Z1556,(R Z2589 u122 122),Z3694⟩⟩,⟨⟨⟨Z160,(R Z3930 u107 107),Z160,Z160⟩,Z1036,(R Z1866 u108 108),Z2801⟩,⟨⟨Z403,Z4013,Z403,Z403⟩,Z1199,Z2029,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R Z669 u69 69),Z4112,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1437,Z2370,Z3506⟩,⟨Z820,(R u127 (R u91 Z1598 91) 127),Z2647,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3858,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z903,(R u101 (R u65 Z1704 65) 101),Z2676⟩,⟨⟨Z191,Z3956,Z191,Z191⟩,(R u21 Z1078 21),(R u37 Z1908 37),(R Z2881 u64 64)⟩,⟨⟨Z513,(R Z4040 u107 107),Z513,Z513⟩,Z1232,Z2060,(R u128 Z3307 128)⟩,⟨⟨Z756,Z4146,Z756,Z756⟩,Z1511,(R u127 Z2428 127),Z3598⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,Z934,Z1765,Z2694⟩,⟨⟨(R Z296 u69 69),Z3977,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1112 85),Z1957,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z567,Z4073,Z567,Z567⟩,(R Z1336 u122 122),(R u59 Z2190 59),Z3337⟩,⟨Z783,Z1538,(R Z2483 u108 108),Z3653⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3915,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1005,Z1825,Z2770⟩,⟨⟨Z370,Z3999,Z370,Z370⟩,(R u85 Z1170 85),(R u101 Z1999 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z618,Z4097,Z618,Z618⟩,(R u91 Z1421 91),Z2343,Z3437⟩,⟨Z806,(R u127 Z1583 127),Z2594,Z3721⟩⟩,⟨⟨⟨Z173,Z3935,Z173,Z173⟩,Z1040,(R Z1870 u108 108),Z2812⟩,⟨⟨(R u1 Z408 1),Z4020,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1205,Z2042,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z690,(R Z4127 u107 107),Z690,Z690⟩,Z1446,Z2379,Z3514⟩,⟨Z827,(R (R Z1629 u28 28) u64 64),Z2653,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3820,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 (R u65 Z862 65) 85),(R u128 Z1645 128),Z2659⟩,⟨⟨Z178,Z3942,Z178,Z178⟩,(R u85 Z1060 85),(R u101 Z1890 101),Z2839⟩,⟨⟨(R Z455 u74 74),Z4026,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1218,Z2048,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z713,Z4133,Z713,Z713⟩,(R u85 Z1482 85),Z2389,Z3522⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,Z922,(R Z1737 u42 42),Z2681⟩,⟨⟨(R Z270 u5 5),Z3962,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1085 21),(R u37 Z1915 37),(R u128 Z2893 128)⟩,⟨⟨Z530,Z4045,Z530,Z530⟩,(R u121 Z1271 121),(R u121 (R u106 Z2100 106) 121),Z3318⟩,⟨⟨Z768,Z4152,Z768,Z768⟩,Z1516,(R (R Z2456 u44 44) u64 64),Z3615⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3900,(R u1 Z103 1),(R u1 Z103 1)⟩,Z968,Z1788,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z318,Z3983,Z318,Z318⟩,(R u21 Z1140 21),(R u37 Z1962 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4079,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u91 Z1368 91),(R u101 Z2304 101),Z3380⟩,⟨Z789,Z1545,(R (R Z2562 u49 49) u58 58),Z3661⟩⟩,⟨⟨⟨Z150,Z3921,Z150,Z150⟩,(R Z1014 u28 28),(R Z1844 u44 44),Z2791⟩,⟨⟨Z382,Z4004,Z382,Z382⟩,Z1189,Z2017,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z648,Z4105,Z648,Z648⟩,(R u91 Z1426 91),(R u106 Z2356 106),Z3462⟩,⟨Z811,(R u127 Z1588 127),Z2636,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,Z883,(R u128 Z1651 128),Z2663⟩,⟨⟨Z182,Z3947,Z182,Z182⟩,(R u85 Z1065 85),(R u101 Z1895 101),Z2851⟩,⟨⟨Z470,Z4030,Z470,Z470⟩,Z1222,Z2053,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z721,Z4138,Z721,Z721⟩,Z1496,(R Z2408 u63 63),Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,(R u106 Z1753 106),Z2687⟩,⟨⟨Z287,Z3968,Z287,Z287⟩,(R u85 Z1105 85),(R u101 Z1935 101),Z2908⟩,⟨⟨Z543,Z4065,Z543,Z543⟩,Z1288,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3325⟩,⟨⟨Z774,Z4157,Z774,Z774⟩,Z1525,(R (R Z2461 u44 44) u64 64),Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3906,(R u65 Z117 65),(R u65 Z117 65)⟩,Z972,Z1801,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z335,Z3990,Z335,Z335⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R u121 Z3137 121)⟩,⟨⟨Z599,Z4086,Z599,Z599⟩,(R u91 Z1375 91),(R u101 Z2320 101),Z3417⟩,⟨Z793,Z1550,Z2583,Z3668⟩⟩,⟨⟨⟨Z156,Z3926,Z156,Z156⟩,Z1027,Z1851,Z2797⟩,⟨⟨Z400,Z4010,Z400,Z400⟩,Z1195,Z2025,(R u128 Z3200 128)⟩,⟨⟨Z657,Z4109,Z657,Z657⟩,(R u91 Z1430 91),(R u106 Z2366 106),Z3495⟩,⟨Z816,(R u127 Z1595 127),(R Z2644 u123 123),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,Z898,(R u101 (R u65 Z1692 65) 101),Z2667⟩,⟨⟨Z186,Z3952,Z186,Z186⟩,(R u85 (R Z1075 u69 69) 85),Z1905,Z2872⟩,⟨⟨(R Z481 u42 42),Z4036,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1227,Z2057,(R u128 Z3301 128)⟩,⟨⟨Z746,Z4143,Z746,Z746⟩,Z1504,Z2417,Z3568⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,Z930,Z1757,Z2691⟩,⟨⟨Z291,Z3973,Z291,Z291⟩,(R u85 Z1109 85),(R u101 Z1939 101),(R u121 Z2942 121)⟩,⟨⟨(R u91 Z555 91),Z4070,(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u59 Z2187 59),Z3331⟩,⟨⟨Z780,Z4163,Z780,Z780⟩,Z1533,(R u128 Z2475 128),Z3645⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3911,(R u65 Z127 65),(R u65 Z127 65)⟩,Z985,Z1818,Z2765⟩,⟨⟨(R Z349 u69 69),Z3994,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1166 85),(R u101 Z1995 101),(R u121 Z3150 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4090,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,(R (R u91 Z1391 91) u123 123),Z2332,Z3433⟩,⟨Z797,Z1561,(R Z2591 u122 122),Z3696⟩⟩,⟨⟨⟨Z161,Z3931,Z161,Z161⟩,Z1037,Z1867,Z2802⟩,⟨⟨Z404,Z4014,Z404,Z404⟩,Z1200,Z2030,(R u128 (R u127 Z3240 127) 128)⟩,⟨⟨(R Z670 u69 69),(R Z4124 u107 107),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1438,(R u106 Z2372 106),Z3509⟩,⟨Z821,(R u127 Z1599 127),Z2648,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,Z906,Z1712,Z2677⟩,⟨⟨Z192,Z3957,Z192,Z192⟩,(R u21 Z1079 21),(R u37 Z1909 37),(R Z2883 u64 64)⟩,⟨⟨Z516,Z4041,Z516,Z516⟩,Z1233,Z2061,(R u128 Z3308 128)⟩,⟨⟨Z757,Z4148,Z757,Z757⟩,Z1512,(R Z2430 u107 107),Z3608⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3895,(R u1 Z90 1),(R u1 Z90 1)⟩,Z936,Z1770,Z2695⟩,⟨⟨(R Z298 u69 69),Z3978,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1128,Z1958,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z576,Z4074,Z576,Z576⟩,(R (R Z1337 u74 74) u122 122),(R (R Z2192 u41 41) u44 44),Z3339⟩,⟨Z784,Z1539,(R u121 Z2516 121),Z3654⟩⟩,⟨⟨⟨Z139,Z3916,Z139,Z139⟩,(R Z1010 u28 28),Z1828,Z2771⟩,⟨⟨Z371,Z4000,Z371,Z371⟩,(R u85 Z1171 85),(R u101 Z2000 101),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z621,Z4098,Z621,Z621⟩,(R u91 Z1422 91),Z2344,Z3439⟩,⟨Z807,(R u91 Z1584 91),Z2613,Z3724⟩⟩,⟨⟨⟨Z174,Z3936,Z174,Z174⟩,Z1041,(R u37 Z1875 37),Z2813⟩,⟨⟨(R u1 Z411 1),Z4021,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1213,Z2043,(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨Z695,(R Z4128 u107 107),Z695,Z695⟩,Z1447,Z2382,Z3515⟩,⟨Z829,(R Z1630 u64 64),Z2654,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3823,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z868 65) 85),Z1646,Z2660⟩,⟨⟨Z179,Z3943,Z179,Z179⟩,(R u85 Z1061 85),(R u101 Z1891 101),(R u127 Z2840 127)⟩,⟨⟨Z460,Z4027,Z460,Z460⟩,Z1219,Z2049,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨(R Z718 u74 74),Z4134,(R Z718 u74 74),(R Z718 u74 74)⟩,(R u85 Z1487 85),Z2391,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,Z923,(R u106 Z1749 106),Z2682⟩,⟨⟨Z284,Z3963,Z284,Z284⟩,Z1102,(R u101 Z1932 101),(R u128 Z2894 128)⟩,⟨⟨(R Z538 u27 27),Z4046,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u121 (R u91 Z1274 91) 121),(R u121 Z2109 121),Z3321⟩,⟨⟨Z771,Z4154,Z771,Z771⟩,Z1518,(R (R Z2458 u44 44) u64 64),Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3901,(R u1 Z104 1),(R u1 Z104 1)⟩,Z969,Z1791,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z331,Z3984,Z331,Z331⟩,(R u21 Z1142 21),(R u37 Z1969 37),(R u128 Z3096 128)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4083 u107 107),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u91 Z1369 91),(R u101 Z2307 101),Z3395⟩,⟨Z790,Z1546,(R (R Z2563 u49 49) u58 58),Z3663⟩⟩,⟨⟨⟨Z151,Z3922,Z151,Z151⟩,(R Z1015 u28 28),Z1845,Z2792⟩,⟨⟨Z386,Z4006,Z386,Z386⟩,Z1190,Z2019,(R u128 Z3187 128)⟩,⟨⟨Z650,Z4106,Z650,Z650⟩,(R u91 Z1427 91),Z2359,Z3467⟩,⟨Z812,(R u127 Z1589 127),Z2639,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,Z894,Z1653,Z2664⟩,⟨⟨Z183,Z3948,Z183,Z183⟩,(R u85 Z1066 85),(R u101 Z1898 101),(R u127 Z2852 127)⟩,⟨⟨Z471,Z4031,Z471,Z471⟩,Z1224,Z2054,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R Z722 u74 74),Z4139,(R Z722 u74 74),(R Z722 u74 74)⟩,Z1500,(R u127 Z2411 127),Z3563⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,Z927,Z1754,Z2688⟩,⟨⟨Z288,Z3969,Z288,Z288⟩,(R u85 Z1106 85),(R u101 Z1936 101),(R u121 Z2939 121)⟩,⟨⟨(R u91 Z544 91),Z4066,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1305,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3326⟩,⟨⟨Z775,Z4158,Z775,Z775⟩,Z1527,(R u128 Z2464 128),Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3908 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z979 91),Z1810,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z343,Z3991,Z343,Z343⟩,(R u85 Z1157 85),(R u101 Z1986 101),(R u121 Z3138 121)⟩,⟨⟨(R Z612 u74 74),Z4087,(R Z612 u74 74),(R Z612 u74 74)⟩,(R u91 Z1384 91),(R u101 Z2322 101),Z3418⟩,⟨Z794,Z1552,Z2586,Z3670⟩⟩,⟨⟨⟨Z158,Z3927,Z158,Z158⟩,Z1030,Z1863,Z2798⟩,⟨⟨Z401,Z4011,Z401,Z401⟩,Z1196,Z2026,Z3204⟩,⟨⟨Z660,Z4110,Z660,Z660⟩,Z1432,(R u106 Z2367 106),Z3501⟩,⟨Z817,(R u91 Z1596 91),(R Z2645 u123 123),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3832,(R u65 Z31 65),(R u65 Z31 65)⟩,Z899,(R u101 (R u65 Z1698 65) 101),Z2674⟩,⟨⟨Z187,Z3953,Z187,Z187⟩,Z1076,(R u37 Z1906 37),Z2875⟩,⟨⟨(R Z484 u42 42),Z4037,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1228,Z2058,(R u128 Z3302 128)⟩,⟨⟨Z747,Z4144,Z747,Z747⟩,Z1507,(R u127 Z2418 127),Z3569⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3878,(R Z87 u74 74),(R Z87 u74 74)⟩,Z932,(R u106 Z1758 106),Z2692⟩,⟨⟨Z292,Z3974,Z292,Z292⟩,(R u85 Z1110 85),(R u101 Z1940 101),(R u121 Z2943 121)⟩,⟨⟨(R Z560 u107 107),Z4071,(R Z560 u107 107),(R Z560 u107 107)⟩,(R (R Z1314 u28 28) u58 58),Z2188,Z3333⟩,⟨⟨Z781,Z4165,Z781,Z781⟩,Z1536,Z2476,Z3651⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3913,(R u65 Z128 65),(R u65 Z128 65)⟩,Z989,Z1819,Z2767⟩,⟨⟨(R Z352 u69 69),(R Z3997 u107 107),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1167 85),(R u101 Z1996 101),Z3158⟩,⟨⟨(R Z616 u108 108),Z4095,(R Z616 u108 108),(R Z616 u108 108)⟩,(R (R u91 Z1392 91) u123 123),Z2333,Z3434⟩,⟨Z804,(R (R Z1579 u27 27) u63 63),(R Z2592 u122 122),Z3716⟩⟩,⟨⟨⟨Z164,Z3932,Z164,Z164⟩,Z1038,(R Z1868 u108 108),Z2803⟩,⟨⟨Z405,Z4017,Z405,Z405⟩,Z1201,Z2031,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨Z671,(R Z4125 u107 107),Z671,Z671⟩,Z1439,(R u106 Z2373 106),Z3510⟩,⟨Z822,Z1606,Z2650,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3860,(R u1 Z37 1),(R u1 Z37 1)⟩,Z908,Z1724,Z2678⟩,⟨⟨Z193,Z3958,Z193,Z193⟩,(R u21 Z1080 21),(R u37 Z1910 37),(R Z2884 u64 64)⟩,⟨⟨Z517,Z4042,Z517,Z517⟩,Z1234,Z2062,(R u128 Z3310 128)⟩,⟨⟨Z761,Z4149,Z761,Z761⟩,Z1513,Z2435,Z3610⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3896,(R u1 Z91 1),(R u1 Z91 1)⟩,Z943,Z1771,Z2696⟩,⟨⟨Z300,Z3979,Z300,Z300⟩,Z1129,(R u37 Z1959 37),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R Z586 u28 28),Z4075,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R Z1338 u74 74) u122 122),(R u37 Z2278 37),Z3341⟩,⟨Z785,Z1540,Z2537,Z3656⟩⟩,⟨⟨⟨Z141,Z3918,Z141,Z141⟩,(R Z1011 u28 28),(R Z1839 u44 44),Z2776⟩,⟨⟨Z372,Z4001,Z372,Z372⟩,Z1180,Z2009,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z622,Z4099,Z622,Z622⟩,(R u91 Z1423 91),Z2345,Z3456⟩,⟨Z808,(R u91 Z1585 91),Z2626,Z3733⟩⟩,⟨⟨⟨Z175,Z3937,Z175,Z175⟩,(R u21 Z1044 21),(R u37 Z1879 37),(R Z2832 u63 63)⟩,⟨⟨(R u65 Z443 65),Z4022,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1214,Z2044,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z697,(R Z4129 u107 107),Z697,Z697⟩,(R u21 Z1449 21),Z2383,Z3517⟩,⟨Z830,(R (R Z1631 u28 28) u64 64),Z2656,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z873 65) 85),(R u128 Z1648 128),Z2661⟩,⟨⟨Z180,Z3944,Z180,Z180⟩,(R u85 Z1062 85),(R u101 Z1892 101),(R u127 Z2849 127)⟩,⟨⟨Z462,Z4028,Z462,Z462⟩,Z1220,Z2050,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R Z719 u74 74),Z4136,(R Z719 u74 74),(R Z719 u74 74)⟩,(R u85 Z1490 85),Z2395,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,Z924,Z1750,Z2683⟩,⟨⟨Z285,Z3964,Z285,Z285⟩,(R u85 Z1103 85),(R u101 Z1933 101),(R u128 Z2902 128)⟩,⟨⟨Z539,Z4047,Z539,Z539⟩,(R u121 (R u91 Z1277 91) 121),(R u106 Z2148 106),Z3322⟩,⟨⟨Z772,Z4155,Z772,Z772⟩,Z1519,(R Z2459 u64 64),Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3903,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z970 91),Z1797,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z333,Z3987,Z333,Z333⟩,(R u21 Z1144 21),(R u37 Z1970 37),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z596,(R Z4084 u107 107),Z596,Z596⟩,(R u91 Z1372 91),(R u101 Z2310 101),Z3399⟩,⟨Z791,Z1548,(R (R Z2565 u49 49) u58 58),Z3665⟩⟩,⟨⟨⟨Z152,Z3923,Z152,Z152⟩,Z1018,Z1848,Z2795⟩,⟨⟨Z395,Z4008,Z395,Z395⟩,Z1191,Z2022,Z3193⟩,⟨⟨Z654,Z4107,Z654,Z654⟩,(R u91 Z1428 91),(R u106 Z2361 106),Z3488⟩,⟨Z814,(R u91 Z1591 91),(R Z2641 u123 123),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,Z896,(R u37 (R u1 Z1666 1) 37),Z2665⟩,⟨⟨Z184,Z3949,Z184,Z184⟩,(R u85 Z1068 85),(R u101 Z1901 101),Z2855⟩,⟨⟨Z473,Z4032,Z473,Z473⟩,Z1225,Z2055,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R Z723 u74 74),Z4141,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1501,Z2412,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,Z928,(R u106 Z1755 106),Z2689⟩,⟨⟨Z289,(R Z3971 u107 107),Z289,Z289⟩,(R u85 Z1107 85),(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨⟨(R u91 Z546 91),Z4067,(R u91 Z546 91),(R u91 Z546 91)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3327⟩,⟨⟨Z776,Z4159,Z776,Z776⟩,Z1529,(R u128 Z2469 128),Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3909,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z980 91),(R Z1813 u107 107),Z2753⟩,⟨⟨Z344,Z3992,Z344,Z344⟩,(R u85 Z1158 85),(R u101 Z1987 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4088,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,(R (R u91 Z1389 91) u123 123),Z2325,Z3428⟩,⟨Z795,Z1553,(R Z2588 u122 122),Z3689⟩⟩,⟨⟨⟨Z159,Z3928,Z159,Z159⟩,Z1031,(R Z1865 u108 108),Z2799⟩,⟨⟨Z402,Z4012,Z402,Z402⟩,Z1197,Z2028,(R Z3209 u122 122)⟩,⟨⟨(R Z668 u69 69),Z4111,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1436,(R u106 Z2368 106),Z3505⟩,⟨Z818,(R u127 (R u91 Z1597 91) 127),(R Z2646 u123 123),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,Z901,(R u101 (R u65 Z1703 65) 101),Z2675⟩,⟨⟨Z190,Z3954,Z190,Z190⟩,(R u21 Z1077 21),(R u37 Z1907 37),(R Z2880 u64 64)⟩,⟨⟨Z512,Z4038,Z512,Z512⟩,Z1230,Z2059,(R u128 Z3303 128)⟩,⟨⟨Z751,Z4145,Z751,Z751⟩,Z1510,(R u127 Z2424 127),Z3570⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,Z933,Z1761,Z2693⟩,⟨⟨Z293,Z3976,Z293,Z293⟩,(R u85 Z1111 85),(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨⟨Z565,Z4072,Z565,Z565⟩,Z1325,(R u59 Z2189 59),Z3335⟩,⟨Z782,Z1537,(R u128 Z2477 128),Z3652⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3914,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1001,Z1821,Z2768⟩,⟨⟨Z365,(R Z3998 u107 107),Z365,Z365⟩,(R u85 Z1168 85),(R u101 Z1997 101),Z3178⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4096,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,(R (R u91 Z1393 91) u123 123),Z2339,Z3436⟩,⟨Z805,Z1582,(R Z2593 u122 122),Z3718⟩⟩,⟨⟨⟨Z172,Z3933,Z172,Z172⟩,Z1039,(R Z1869 u108 108),Z2806⟩,⟨⟨Z406,Z4019,Z406,Z406⟩,Z1202,Z2034,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨Z689,(R Z4126 u107 107),Z689,Z689⟩,Z1440,(R u106 Z2374 106),Z3512⟩,⟨Z826,(R (R Z1628 u28 28) u64 64),Z2651,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,Z920,Z1728,Z2679⟩,⟨⟨Z247,Z3959,Z247,Z247⟩,(R u21 Z1081 21),(R u37 Z1911 37),(R Z2885 u64 64)⟩,⟨⟨Z519,Z4043,Z519,Z519⟩,(R u121 (R u91 Z1265 91) 121),Z2063,(R u128 Z3316 128)⟩,⟨⟨Z763,Z4150,Z763,Z763⟩,Z1514,Z2437,Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3897,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z962 u27 27),Z1773,Z2698⟩,⟨⟨Z305,Z3981,Z305,Z305⟩,(R u21 Z1130 21),(R u37 Z1960 37),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4076,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R Z1339 u74 74) u122 122),(R u37 Z2285 37),Z3351⟩,⟨Z786,Z1543,Z2541,Z3658⟩⟩,⟨⟨⟨Z146,Z3919,Z146,Z146⟩,Z1012,(R Z1842 u44 44),Z2777⟩,⟨⟨Z378,Z4002,Z378,Z378⟩,Z1182,Z2011,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z645,Z4100,Z645,Z645⟩,(R u91 Z1424 91),(R Z2351 u42 42),Z3458⟩,⟨Z809,(R u127 (R u91 Z1586 91) 127),Z2627,Z3742⟩⟩,⟨⟨⟨Z176,Z3938,Z176,Z176⟩,(R u21 Z1052 21),(R u37 (R Z1888 u5 5) 37),(R u127 Z2837 127)⟩,⟨⟨(R u65 Z447 65),(R Z4024 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1215,Z2046,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z701,(R Z4130 u107 107),Z701,Z701⟩,(R u85 Z1475 85),Z2386,Z3519⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1632 u28 28) u64 64),Z2657,Z3817⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

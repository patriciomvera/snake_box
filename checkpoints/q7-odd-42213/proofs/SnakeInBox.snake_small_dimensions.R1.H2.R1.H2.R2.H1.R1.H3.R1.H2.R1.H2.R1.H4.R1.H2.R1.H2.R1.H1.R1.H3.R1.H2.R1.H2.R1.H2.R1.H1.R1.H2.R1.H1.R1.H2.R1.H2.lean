import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2569906 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033172003) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 417811) (lf 14564384981) (lf 2056315)) (node (node (lf 7674638256168252850316) (lf 131955757547606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 581699) (lf 69825498701911) (lf 3457297)) (node (lf 8117414155484147122316) (lf 8560226109437932765320) (lf 129757943185572) (lf 3342667)) (node (lf 7046750217) (lf 132505178595473) (lf 69826438291503) (lf 3506557))) (node (node (node (lf 10000343173) (lf 14227767348) (lf 10000343173) (lf 10000343173)) (lf 12819341499) (lf 14832853147) (lf 114852675792889672658419804)) (node (node (lf 5704425491) (lf 16912449643) (lf 5704425491) (lf 5704425491)) (lf 117111478853765) (lf 123710025162959) (lf 3211553)) (node (lf 8191210140627843104910) (lf 5436448837) (lf 8781695141208057757862) (lf 3178845)) (node (lf 1532067) (lf 5839167571) (lf 9372022478413690945710) (lf 117657408552976))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (lf 11658900734477227884572) (lf 68725987057741) (lf 14093889002893577404510)) (node (lf 2214764553) (lf 127007486189767) (lf 1843297) (lf 3375413)) (node (lf 15100813471) (lf 6376005711) (lf 16175145161) (lf 3408231)) (node (lf 15906218125) (lf 12544308434414017740820) (lf 958563) (lf 126454307012636))) (node (node (node (lf 86321394720901) (lf 15772221512) (lf 86321394720901) (lf 86321394720901)) (lf 17114325179) (lf 123709890928797) (lf 70926889525345)) (node (lf 981886983952629915) (lf 12101532530700077023300) (lf 123709890961617) (lf 3178821)) (node (lf 3557072901) (lf 8781650092566125265038) (lf 16175177901) (lf 3482023)) (node (lf 7583703087) (lf 188022797295686) (lf 1859795) (lf 10604077086)))) (node (node (node (node (lf 1597573) (lf 1925155) (lf 1597573) (lf 1597573)) (lf 11363716799950764785700) (lf 123709622493385) (lf 8523833435)) (node (node (lf 1812111379) (lf 15033262176) (lf 1812111379) (lf 1812111379)) (lf 1630403) (lf 69825498701855) (lf 3375385)) (node (lf 52231030431771) (lf 12175328519692063703106) (lf 1892455) (lf 3424597)) (node (lf 1333122666856742920) (lf 132506252353741) (lf 132507192058063) (lf 3408255))) (node (node (node (lf 13221601413) (lf 876596) (lf 13221601413) (lf 13221601413)) (lf 12819325083) (lf 14698569883) (lf 114852565098911132447113276)) (node (node (lf 3556941829) (lf 138554572243056) (lf 3556941829) (lf 3556941829)) (lf 7822338331541218279556) (lf 123710025097375) (lf 3408169)) (node (lf 2214846493) (lf 7315497029) (lf 1908841) (lf 3318163)) (node (lf 3288703013) (lf 5839151123) (lf 111225898279995991999184944) (lf 138548129792016))) (node (node (node (lf 73735) (lf 1597547) (lf 73735) (lf 73735)) (lf 12684992669) (lf 68725718556701) (lf 14093884496544365527102)) (node (lf 18790744072) (lf 127008023109831) (lf 70925010329633) (lf 3506485)) (node (lf 15100813457) (lf 7449731087) (lf 1007723) (lf 3539303)) (node (lf 7449468967) (lf 121510599237829) (lf 1007699) (lf 138548935098396))) (node (node (node (lf 918828891648401540) (lf 117661971955796) (lf 918828891648401540) (lf 918828891648401540)) (lf 140200551866527) (lf 139103053717709) (lf 3195139)) (node (lf 33537319477275) (lf 12101532530700077023240) (lf 1013431976714764448) (lf 3342663)) (node (lf 1368103) (lf 62128917192783) (lf 16980484301) (lf 3391859)) (node (lf 11879702673) (lf 122610110881943) (lf 8389566517) (lf 139648580960286)))) (node (node (node (node (lf 1335443) (lf 16107462768) (lf 1335443) (lf 1335443)) (lf 170428463464486) (lf 1008925627905638600) (lf 16980598971)) (node (node (lf 12013707411) (lf 139653010145376) (lf 12013707411) (lf 12013707411)) (lf 46734412161093) (lf 69825364418591) (lf 3490073)) (node (lf 88521357615255) (lf 1925325) (lf 13208364209916567142438) (lf 3359063)) (node (lf 10994736881380318609442) (lf 123709085524113) (lf 132507191861423) (lf 3539327))) (node (node (node (lf 1105927) (lf 17046683700) (lf 1105927) (lf 1105927)) (lf 1548349) (lf 53332555817045) (lf 139105000063196)) (node (lf 117108525670547) (lf 43435608825863) (lf 140202699612319) (lf 3522857)) (node (lf 2214830097) (lf 14027432077) (lf 7584161865) (lf 3473761)) (node (lf 7315234853) (lf 14698602707) (lf 132507192107217) (lf 10940022812))) (node (node (node (lf 139273) (lf 16913031292) (lf 139273) (lf 139273)) (lf 1564735) (lf 123709890978005) (lf 1148555360443678910)) (node (lf 10404369013426501156891) (lf 7896134315035445444742) (lf 12986944728738600452128) (lf 3424567)) (node (lf 417827) (lf 16040730831) (lf 2056427) (lf 3211631)) (node (lf 11879702671) (lf 972894631594852500) (lf 679987) (lf 10603626526))) (node (node (node (lf 96217938911367) (lf 15772319828) (lf 96217938911367) (lf 96217938911367)) (lf 1564849) (lf 9298167940976811344076) (lf 3326211)) (node (lf 103914386186389) (lf 110514274869385) (lf 1859683) (lf 3457353)) (node (lf 843815) (lf 62128917192777) (lf 9298240007368015970476) (lf 3449251)) (node (lf 16174686381) (lf 9076798002144061571270) (lf 2023639) (lf 1335363)))) (node (node (node (node (lf 2483101701) (lf 17046986878) (lf 2483101701) (lf 2483101701)) (lf 170428463464486) (lf 104576584825608357357961242) (lf 9372081034554964132026)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 117111747322053) (lf 105785658223678075989245982) (lf 3391773)) (node (lf 105014032031887) (lf 1794243) (lf 127008828350631) (lf 3490135)) (node (lf 1925293) (lf 8265082710607389065360) (lf 140203773255855) (lf 9664102416))) (node (node (node (lf 13355786375) (lf 14228676692) (lf 13355786375) (lf 13355786375)) (lf 68723570810925) (lf 68725718605853) (lf 139104060407996)) (node (lf 118208171532435) (lf 56630687948871) (lf 140202699514015) (lf 3309867)) (node (lf 88521357631633) (lf 15906611405) (lf 15638257865) (lf 3228003)) (node (lf 12684992677) (lf 1744981) (lf 1085498367919390896) (lf 109961632350236))) (node (node (node (lf 110510650499207) (lf 117661166649416) (lf 110510650499207) (lf 110510650499207)) (lf 8523341871) (lf 121510733455517) (lf 9408965512754617893054)) (node (lf 120407194837147) (lf 1646665) (lf 12987084341976316379168) (lf 3178813)) (node (lf 1466531) (lf 13893165199) (lf 13429734148749316948012) (lf 3375473)) (node (lf 16040452263) (lf 52232641470535) (lf 2023635) (lf 116558836432926))) (node (node (node (lf 44531361898505) (lf 123159664394326) (lf 44531361898505) (lf 44531361898505)) (lf 1450145) (lf 53332690034775) (lf 3482023)) (node (lf 121506840682637) (lf 128107132035269) (lf 15906709669) (lf 3195211)) (node (lf 127005338427527) (lf 123709085573321) (lf 62129856897071) (lf 3391869)) (node (lf 434227) (lf 9076798002144061472918) (lf 2023657) (lf 14227767331))))) (node (node (node (node (node (lf 1106053) (lf 15033720928) (lf 1106053) (lf 1106053)) (lf 102266595197074) (lf 123709622509769) (lf 8523849851)) (node (node (lf 7674638256168252850312) (lf 138552827412566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 680003) (lf 53332690001951) (lf 3358995)) (node (lf 8117414157133615890572) (lf 8560262138234951729288) (lf 127558517031076) (lf 3359055)) (node (lf 3288637449) (lf 123709085556937) (lf 110620845065368920025317422) (lf 3539325))) (node (node (node (lf 11074084997) (lf 14362001460) (lf 11074084997) (lf 11074084997)) (lf 12685107379) (lf 14967070931) (lf 114852675792889672658419772)) (node (node (lf 1946329093) (lf 16913358972) (lf 1946329093) (lf 1946329093)) (lf 14295867589) (lf 140202833862871) (lf 3227941)) (node (lf 8191210140627843072142) (lf 6241787981) (lf 9076843046387410583718) (lf 3244381)) (node (lf 1925307) (lf 6107603027) (lf 1974385) (lf 123154966773776))) (node (node (node (lf 13355901063) (lf 15435874371) (lf 13355901063) (lf 13355901063)) (lf 12685107357) (lf 53332555702301) (lf 14093889002893577404478)) (node (lf 153933775536136) (lf 127008023060679) (lf 53332690051153) (lf 3391797)) (node (lf 10805813393) (lf 6375989319) (lf 893035) (lf 3424615)) (node (lf 8707709976289488437388) (lf 102762974726246480931749908) (lf 958547) (lf 10469859356))) (node (node (node (lf 95118293082253) (lf 131954818023496) (lf 95118293082253) (lf 95118293082253)) (lf 12819226783) (lf 139103322218701) (lf 1729453183866994800)) (node (lf 981886983818403986) (lf 12101424440460528091144) (lf 123709890961569) (lf 3227973)) (node (lf 10773132750418740527108) (lf 1712209) (lf 139104396091597) (lf 3506545)) (node (lf 7583703085) (lf 1540282755446358086) (lf 1859763) (lf 15771877406)))) (node (node (node (node (lf 1204359) (lf 1335403) (lf 1204359) (lf 1204359)) (lf 11363716799950764785684) (lf 15101272277) (lf 8523833403)) (node (node (lf 10109185075051814354963) (lf 15772418144) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 1728707) (lf 69825364451415) (lf 3408153)) (node (lf 10551960966121102983182) (lf 1695949) (lf 13208364209916567371846) (lf 3473749)) (node (lf 1333122667527847944) (lf 123709085556881) (lf 132507192058031) (lf 3441023))) (node (node (node (lf 11074183301) (lf 1925172) (lf 11074183301) (lf 11074183301)) (lf 12550824091) (lf 16846119067) (lf 114852675792886373586534460)) (node (node (lf 5704425477) (lf 139654083887216) (lf 5704425477) (lf 5704425477)) (lf 1630279) (lf 140202833862815) (lf 3424553)) (node (lf 2214846481) (lf 14027432133) (lf 62129454243913) (lf 3375457)) (node (lf 4094042157) (lf 14430150867) (lf 111225344864161882050265136) (lf 139647641436176))) (node (node (node (lf 4899020807) (lf 16107044931) (lf 4899020807) (lf 4899020807)) (lf 16980091053) (lf 68725718491165) (lf 140204578824415)) (node (lf 153933775536136) (lf 118211393151111) (lf 70925010313297) (lf 3522869)) (node (lf 1335331) (lf 100949364644900102929432590) (lf 1941739) (lf 3178861)) (node (lf 7449600047) (lf 119311307415701) (lf 1007667) (lf 139648446742556))) (node (node (node (lf 87420906365063) (lf 123159530176596) (lf 87420906365063) (lf 87420906365063)) (lf 140200551768223) (lf 121510330736797) (lf 3227907)) (node (lf 33537051025429) (lf 12101532530700077006856) (lf 1013431976714698912) (lf 3375433)) (node (lf 385063) (lf 53331750395977) (lf 16980484269) (lf 3506547)) (node (lf 16174686383) (lf 119311441649815) (lf 7852433461) (lf 426019)))) (node (node (node (node (lf 1597587) (lf 16912449571) (lf 1597587) (lf 1597587)) (lf 20804255794) (lf 6376104027) (lf 17114816731)) (node (node (lf 10403111059) (lf 15435915366) (lf 10403111059) (lf 10403111059)) (lf 46734143692805) (lf 69825364353055) (lf 3522841)) (node (lf 105014166282395) (lf 1695939) (lf 13208364209366475784230) (lf 3408215)) (node (lf 1433773) (lf 132505178546321) (lf 140203773452495) (lf 3342721))) (node (node (node (lf 4764803079) (lf 13422362691) (lf 4764803079) (lf 4764803079)) (lf 33539064504349) (lf 68725987057755) (lf 139105000063164)) (node (lf 117108525670533) (lf 56630687899719) (lf 140202699579599) (lf 3162411)) (node (lf 6509830173) (lf 14832738501) (lf 16175145191) (lf 3490145)) (node (lf 7315365933) (lf 14430134419) (lf 132507192107185) (lf 10469408796))) (node (node (node (lf 4899086345) (lf 17046683715) (lf 4899086345) (lf 4899086345)) (lf 4228341791) (lf 139103322218715) (lf 1148555360443547838)) (node (lf 10404369013426366930962) (lf 8486430125394151096454) (lf 12987084341976450695200) (lf 3473719)) (node (lf 811043) (lf 14027448463) (lf 1941613) (lf 3244399)) (node (lf 16040468655) (lf 990909030104334484) (lf 13651140117477859147826) (lf 10603749406))) (node (node (node (lf 113811198828687) (lf 131955623329876) (lf 113811198828687) (lf 113811198828687)) (lf 1564833) (lf 8265136760400524181660) (lf 3350935)) (node (lf 121506572230797) (lf 119311039013063) (lf 13060772241828601151522) (lf 3490121)) (node (lf 6912532487) (lf 53331750363153) (lf 1957999) (lf 3187075)) (node (lf 132503030833297) (lf 8191327264458147414166) (lf 17114783975) (lf 1597603)))) (node (node (node (node (lf 4630585349) (lf 548916) (lf 4630585349) (lf 4630585349)) (lf 4228358203) (lf 14967087323) (lf 2072701)) (node (node (lf 1220629) (lf 139653412798566) (lf 1220629) (lf 1220629)) (lf 13758963909) (lf 123710025195735) (lf 3440925)) (node (lf 7010483411371519295630) (lf 1925339) (lf 131407143297191) (lf 3539287)) (node (lf 1433763) (lf 8855446076609906933904) (lf 9372026984762366017710) (lf 9664225296))) (node (node (node (lf 10134610055) (lf 14362001475) (lf 10134610055) (lf 10134610055)) (lf 68723570810909) (lf 53332555767885) (lf 2089087)) (node (lf 118208171532423) (lf 56630687883271) (lf 9371954918371161194702) (lf 3326251)) (node (lf 10805829789) (lf 15906480269) (lf 1974505) (lf 3309923)) (node (lf 11611185293) (lf 12544308438262509879364) (lf 1085498367650955440) (lf 116558702215196))) (node (node (node (lf 110510650499205) (lf 123158724870216) (lf 110510650499205) (lf 110510650499205)) (lf 8523341855) (lf 139103053766813) (lf 70927023841393)) (node (lf 120407060603027) (lf 44535120453701) (lf 123710025212121) (lf 3277117)) (node (lf 1859747) (lf 16040845519) (lf 13429788191944845393964) (lf 3408241)) (node (lf 16040583343) (lf 1540282755446358086) (lf 2023603) (lf 117658348077086))) (node (node (node (lf 82209907429036952849055752) (lf 126458199326806) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 104466222547104) (lf 69825498701915) (lf 3514795)) (node (lf 6936696433977169445004) (lf 119310502109321) (lf 15637979301) (lf 3244363)) (node (lf 95668720124038) (lf 132505178595529) (lf 69826572574799) (lf 3416479)) (node (lf 3959857203) (lf 9076798001593970114710) (lf 2023641) (lf 14228414548))))) (node (node (node (node (node (lf 1204357) (lf 15435874339) (lf 1204357) (lf 1204357)) (lf 33538661720085) (lf 15101272279) (lf 8389615707)) (node (node (lf 7674638256168252833928) (lf 139652339056726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 811075) (lf 69825498701903) (lf 3391763)) (node (lf 1302559) (lf 8560262142083443769480) (lf 129757540286628) (lf 3375445)) (node (lf 1333091880531165192) (lf 132505178579145) (lf 110621361574202983892762670) (lf 3359103))) (node (node (node (lf 13221568645) (lf 15033172020) (lf 13221568645) (lf 13221568645)) (lf 12685107355) (lf 16846151899) (lf 114852675792889672658288700)) (node (node (lf 3557007381) (lf 17046683755) (lf 3557007381) (lf 3557007381)) (lf 13758931077) (lf 123710025162911) (lf 3309861)) (node (lf 8191210140077751713934) (lf 7315529805) (lf 9076870068535266164902) (lf 3277149)) (node (lf 1053944579064430754) (lf 5704933395) (lf 62129722499121) (lf 126453501706256))) (node (node (node (lf 13356032135) (lf 15436636262) (lf 13356032135) (lf 13356032135)) (lf 16980091067) (lf 68725987057693) (lf 14093889002893577273406)) (node (lf 18790744084) (lf 118210990497927) (lf 53332690051105) (lf 3424565)) (node (lf 123705863938193) (lf 7449731143) (lf 909419) (lf 3457383)) (node (lf 1433647) (lf 12544308438262509764628) (lf 958515) (lf 15771861020))) (node (node (node (lf 112710479126669) (lf 138551887888456) (lf 112710479126669) (lf 112710479126669)) (lf 17114325167) (lf 123709890863261) (lf 3162371)) (node (lf 981886983952621714) (lf 99135754491495030974873608) (lf 1013431976714764496) (lf 3342661)) (node (lf 11611185285) (lf 53331750412361) (lf 139104396091565) (lf 3539313)) (node (lf 7583703057) (lf 119311441748167) (lf 1126035161941164210) (lf 131951999451166)))) (node (node (node (node (lf 1335431) (lf 1925283) (lf 1335431) (lf 1335431)) (lf 11363716796102272647188) (lf 14564368585) (lf 17114833147)) (node (node (lf 10134659219) (lf 131956428636256) (lf 10134659219) (lf 10134659219)) (lf 1859779) (lf 52232909938719) (lf 3424537)) (node (lf 10551960982613844549658) (lf 1679555) (lf 13208364209916567371814) (lf 3490133)) (node (lf 1333122667527831560) (lf 132505178579089) (lf 140203907735759) (lf 3473791))) (node (node (node (lf 13221666949) (lf 16107044916) (lf 13221666949) (lf 13221666949)) (lf 16845856923) (lf 9224371956933029675162) (lf 139105067180253)) (node (node (lf 5704687637) (lf 139654889193596) (lf 5704687637) (lf 5704687637)) (lf 47834058006599) (lf 140202699612375) (lf 3457321)) (node (lf 6509830175) (lf 14832771277) (lf 7584161895) (lf 3408225)) (node (lf 7315267629) (lf 14698586323) (lf 111225898279995991730552880) (lf 86871887822876))) (node (node (node (lf 73733) (lf 16107724912) (lf 73733) (lf 73733)) (lf 16980091037) (lf 105180088500219139439820828) (lf 140203773386943)) (node (lf 1269787) (lf 127007486173319) (lf 70925010313249) (lf 3359031)) (node (lf 303139) (lf 14027448519) (lf 1958123) (lf 3309933)) (node (lf 7449468943) (lf 990910679573217476) (lf 811091) (lf 10603487262))) (node (node (node (lf 96217938927759) (lf 126458065109076) (lf 96217938927759) (lf 96217938927759)) (lf 1144019321196232862) (lf 139103053717661) (lf 3252619)) (node (lf 85837127663781805736280084) (lf 119310502125765) (lf 1013431976446263456) (lf 3408201)) (node (lf 6912598055) (lf 62127843418185) (lf 15906480301) (lf 3539315)) (node (lf 132503030849681) (lf 118211661586583) (lf 2089207) (lf 1335348)))) (node (node (node (node (lf 873787397950718084) (lf 16912769148) (lf 873787397950718084) (lf 873787397950718084)) (lf 20804157478) (lf 6376087635) (lf 17114816699)) (node (node (lf 12013723795) (lf 15772467302) (lf 12013723795) (lf 12013723795)) (lf 11953832472922519257092) (lf 105784551419033653416149022) (lf 3244315)) (node (lf 105014032031895) (lf 1794255) (lf 131407277777095) (lf 3424599)) (node (lf 1417379) (lf 132506252353681) (lf 140203773452463) (lf 85771570872336))) (node (node (node (lf 10134560903) (lf 13423370312) (lf 10134560903) (lf 10134560903)) (lf 68723570860085) (lf 53332555816989) (lf 139104999932092)) (node (lf 85771907383428) (lf 47833655336967) (lf 122609976598687) (lf 3244331)) (node (lf 6509830161) (lf 15906480325) (lf 1908967) (lf 3514795)) (node (lf 11879686309) (lf 14698569875) (lf 1085498367919587536) (lf 10469531676))) (node (node (node (lf 4899086345) (lf 17047249022) (lf 4899086345) (lf 4899086345)) (lf 8523341883) (lf 123709890977949) (lf 1148555359906676926)) (node (lf 87421711769747) (lf 8486466154191170060422) (lf 106390194929471084095471648) (lf 3506487)) (node (lf 1351843) (lf 14966972615) (lf 68727060930637) (lf 3285391)) (node (lf 12819226791) (lf 990910679573102740) (lf 2056439) (lf 13087522846))) (node (node (node (lf 927837190414786694) (lf 138552693194836) (lf 927837190414786694) (lf 927837190414786694)) (lf 1548465) (lf 9298167940976811278492) (lf 3416479)) (node (lf 121508719730843) (lf 119310502125705) (lf 1892579) (lf 3539273)) (node (lf 6912598055) (lf 62127843385361) (lf 69826572574823) (lf 3219847)) (node (lf 16174686353) (lf 9076798002144061571222) (lf 17114783959) (lf 13422362659)))) (node (node (node (node (lf 4630814725) (lf 1597492) (lf 4630814725) (lf 4630814725)) (lf 4094124083) (lf 14832853203) (lf 68727732019261)) (node (node (lf 1946329107) (lf 16107044971) (lf 1946329107) (lf 1946329107)) (lf 112713432342661) (lf 140202833862875) (lf 3490079)) (node (lf 8191075032088930599054) (lf 1053962173398220994) (lf 9076870068535266394310) (lf 3391835)) (node (lf 1532079) (lf 8855446076609772716176) (lf 8855513644349823500462) (lf 109960827043856))) (node (node (node (lf 11208351879) (lf 14362894422) (lf 11208351879) (lf 11208351879)) (lf 68723570745373) (lf 68725987057749) (lf 69827243532351)) (node (lf 86871553228934) (lf 98531217785703672605851654) (lf 8265145767599913156766) (lf 3178801)) (node (lf 123705863954589) (lf 1695823) (lf 16175145161) (lf 3342691)) (node (lf 15906218149) (lf 12544200348022960848916) (lf 1085497268139327664) (lf 117658213859356))) (node (node (node (lf 109960357789828) (lf 126457259802696) (lf 109960357789828) (lf 109960357789828)) (lf 11732696719070832476190) (lf 123709890928845) (lf 70927023841377)) (node (lf 120407194820755) (lf 40136939708425) (lf 123710025179345) (lf 3277119)) (node (lf 1351717) (lf 14966972559) (lf 16980517101) (lf 3441009)) (node (lf 16040452239) (lf 188022797295698) (lf 2056419) (lf 123155906297886))) (node (node (node (lf 6493974569610265067656) (lf 14362173526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1597507) (lf 53332690034719) (lf 3547567)) (node (lf 8117414157133615939732) (lf 8560262142083443769540) (lf 15906414757) (lf 3260747)) (node (lf 2617548809) (lf 132506252353743) (lf 69826572574767) (lf 3441021)) (node (lf 3557187603) (lf 123709622509781) (lf 1908953) (lf 14362001443))))) (node (node (node (node (node (lf 1335429) (lf 15436374118) (lf 1335429) (lf 1335429)) (lf 11363464594523139899412) (lf 14564384969) (lf 8389615675)) (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (lf 1614019) (lf 53332689936415) (lf 3490067)) (node (lf 52231030448159) (lf 8560262142083443753096) (lf 129757942939812) (lf 3391829)) (node (lf 1333122667527847972) (lf 114912724066449) (lf 140203907735783) (lf 3383707))) (node (node (node (lf 11074117765) (lf 15435874356) (lf 11074117765) (lf 11074117765)) (lf 12819325107) (lf 14967070875) (lf 114852675792889672121417788)) (node (node (lf 5704491029) (lf 17047576702) (lf 5704491029) (lf 5704491029)) (lf 14295801989) (lf 140202833862863) (lf 3375401)) (node (lf 1318945) (lf 6241755205) (lf 9076870067985174806694) (lf 3211615)) (node (lf 1417261) (lf 6107619411) (lf 111225898279995991999184976) (lf 131951059927056))) (node (node (node (lf 1122313) (lf 1925187) (lf 1122313) (lf 1122313)) (lf 139100906021021) (lf 68725718556749) (lf 14093889002892771967038)) (node (lf 18790645768) (lf 127007083520135) (lf 53332689952801) (lf 3473717)) (node (lf 15100813469) (lf 5302181903) (lf 876643) (lf 3506535)) (node (lf 4228243495) (lf 119311307530437) (lf 1007715) (lf 131951865233436))) (node (node (node (lf 112711552966797) (lf 139651399532616) (lf 112711552966797) (lf 112711552966797)) (lf 17114325151) (lf 139103322218653) (lf 3187075)) (node (lf 1286173) (lf 12101532526851584983048) (lf 8302034753247350751392) (lf 3227975)) (node (lf 94569074278532) (lf 62127843434569) (lf 132507057627309) (lf 3359091)) (node (lf 11216124826914795126800) (lf 122610110881991) (lf 8389566549) (lf 138549069316126)))) (node (node (node (node (lf 1597575) (lf 16107044899) (lf 1597575) (lf 1597575)) (lf 11363716799950764670996) (lf 15101272265) (lf 16980599003)) (node (node (lf 10403094675) (lf 138553498501216) (lf 10403094675) (lf 10403094675)) (lf 1613893) (lf 69825364418639) (lf 3473689)) (node (lf 10551960982613777399822) (lf 1794253) (lf 13208337187768711561254) (lf 3539285)) (node (lf 483375) (lf 132506252353737) (lf 140203907735727) (lf 3506559))) (node (node (node (lf 13221798021) (lf 16912449588) (lf 13221798021) (lf 13221798021)) (lf 9224227824150620029082) (lf 1810525) (lf 139104127525053)) (node (lf 46732801187861) (lf 56630151028807) (lf 122610245099679) (lf 3506473)) (node (lf 53328528793617) (lf 15906513101) (lf 7047274569) (lf 3440993)) (node (lf 4094009381) (lf 14295916691) (lf 111225898279994892218925104) (lf 10469269532))) (node (node (node (lf 4899020805) (lf 16912449603) (lf 4899020805) (lf 4899020805)) (lf 139100905906333) (lf 105181121517887267174711324) (lf 1148555360443678942)) (node (lf 10404224882845128286226) (lf 127008023044231) (lf 12987084341976450695248) (lf 3408183)) (node (lf 319523) (lf 14966989007) (lf 1925347) (lf 3342701)) (node (lf 11879702695) (lf 990910679573217428) (lf 811059) (lf 10940039198))) (node (node (node (lf 113810124972175) (lf 14227955796) (lf 113810124972175) (lf 113810124972175)) (lf 1564861) (lf 139103053652125) (lf 3293443)) (node (lf 121506840682651) (lf 128106595147973) (lf 1013430876934635680) (lf 3424585)) (node (lf 319495) (lf 62128917192781) (lf 139104127393965) (lf 3252619)) (node (lf 11879686289) (lf 122609976533143) (lf 2023655) (lf 1597475)))) (node (node (node (node (lf 1409359877) (lf 17046683683) (lf 1409359877) (lf 1409359877)) (lf 20804255782) (lf 6376087579) (lf 16846119099)) (node (node (lf 12013756563) (lf 131956831289446) (lf 12013756563) (lf 12013756563)) (lf 11953868503918561476612) (lf 105785658228184424664121374) (lf 3293467)) (node (lf 122606218076311) (lf 1925327) (lf 128108608413863) (lf 3473751)) (node (lf 1532077) (lf 8855446076609906966728) (lf 131407143362735) (lf 9663963152))) (node (node (node (lf 11208302727) (lf 14227767363) (lf 11208302727) (lf 11208302727)) (lf 33538661785629) (lf 68725718605909) (lf 1139548160517701820)) (node (lf 116558232961156) (lf 56629748359175) (lf 140202699579551) (lf 3260715)) (node (lf 10625756950164884652048) (lf 13758931085) (lf 16175145191) (lf 3539297)) (node (lf 15906250925) (lf 8043744303020015894674) (lf 1085498367919587504) (lf 13087506460))) (node (node (node (lf 598025) (lf 116561655005256) (lf 598025) (lf 598025)) (lf 4228243487) (lf 139103053766869) (lf 1148553160883421374)) (node (lf 102815008792731) (lf 8486466157489704943750) (lf 12987084341976450596896) (lf 3522871)) (node (lf 1368227) (lf 16040714439) (lf 68727060930605) (lf 3342703)) (node (lf 11745419407) (lf 1761367) (lf 2023651) (lf 109961766567966))) (node (node (node (lf 927837191354310790) (lf 139652204838996) (lf 927837191354310790) (lf 927837191354310790)) (lf 1548449) (lf 1826911) (lf 3449251)) (node (lf 88521223348365) (lf 119311039013061) (lf 15906709701) (lf 3162443)) (node (lf 6912532487) (lf 62128917192721) (lf 62129856897103) (lf 3375485)) (node (lf 1080961229026328720) (lf 9076770979996205891734) (lf 16577781975) (lf 13423108168)))) (node (node (node (node (lf 9463472261) (lf 13422362676) (lf 9463472261) (lf 9463472261)) (lf 4228341787) (lf 16846135515) (lf 68726792364093)) (node (node (lf 3556941843) (lf 16108052592) (lf 3556941843) (lf 3556941843)) (lf 14295834821) (lf 123710025195679) (lf 3522847)) (node (lf 8191210140627843104918) (lf 1679437) (lf 9076870068535266394278) (lf 3440987)) (node (lf 1925295) (lf 1728595) (lf 9372026984762365821102) (lf 116557896908816))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (lf 11658617006051033448476) (lf 53332555767837) (lf 69826438225983)) (node (lf 117657878806662) (lf 118211393167559) (lf 9371954918371161129118) (lf 3211569)) (node (lf 10805829777) (lf 5436465223) (lf 1908937) (lf 3359079)) (node (lf 15906349229) (lf 12544308438262509879316) (lf 1007733) (lf 123155772080156))) (node (node (node (lf 1155085) (lf 13422649416) (lf 1155085) (lf 1155085)) (lf 12819325087) (lf 139103322218709) (lf 70927023743073)) (node (lf 981871590655615122) (lf 44535120453641) (lf 123710025179297) (lf 3547567)) (node (lf 3557138469) (lf 16040714383) (lf 16175177933) (lf 3457393)) (node (lf 1450033) (lf 188022327492678) (lf 2056403) (lf 126454441230366))) (node (node (node (lf 7674638247921714299016) (lf 15772336214) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 565315) (lf 53332690001999) (lf 3383707)) (node (lf 8117414157133615939724) (lf 7969930299079227113608) (lf 129757943185604) (lf 3293515)) (node (lf 7046750245) (lf 123709085573265) (lf 69826438291535) (lf 3473789)) (node (lf 483379) (lf 119311441764553) (lf 16510681304) (lf 14362632278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cba457c2b307b5 0x134c346c68d0ee2 0x2b421e80c51163 0x22d630186449167) (w 0xe841ee48b784b6 0x6e40dd80fa9173 0x18842e483ba9177 0x98413281a4917b)) (q (w 0x23062e48644917f 0x1a2433f871107c1 0x120c462c0c91187 0x232619b8068918f) (w 0x82a465c48307c1 0x7e42f588cd815a 0x17d425983f0919f 0x234e3c3871091a3))) (q (q (w 0x235e1f088d58dd6 0x1b5428785cf0429 0x1c6433c867b0e8a 0x14bc0b883e10e2e) (w 0x1e1c36648d98566 0x84c46ec68911b7 0x23860fc80c511bf 0x197445b48e3815a)) (q (w 0x1dec3bc48e58912 0x1884474c72d11cf 0x9640b5821091d7 0x19ac33686b50322) (w 0x77403a48ed8002 0x23be2ba864280eb 0x23c62ec85df0c9d 0xf74479c8d30d11)))) (q (q (q (w 0x84a47ac0530192 0x1b5447bc6450b96 0x1c6433b867b0f16 0x127c18e48f98e2a) (w 0x17441ee48fb8952 0x18c42ef83ce91fb 0x24060fc821291ff 0xefa481c60d0c61)) (q (w 0x17d41fa49058742 0x24263c38784920f 0xfce1f985d907f1 0x1d6a1fcc4a1057e) (w 0x169c310890b91ce 0x243e052820a921b 0x244641789031061 0x244e416855d105d))) (q (q (w 0x2456439855d10e9 0x245e12f82630349 0x246640f840d1041 0x18d234cc77b0d31) (w 0x1e1c382491b8c1a 0x1dc434d491d8e22 0x1dd437c469b8d8a 0x24863c3872a923f)) (q (w 0x249626b89238f0a 0x174a493c91d0781 0x16aa3b3c67f0ece 0x9ac0d249298aa6) (w 0x17bc29c85fe9257 0x24be443885b125b 0x1c5a498c7710d89 0x1b02499c7450ec2))))) (q (q (q (q (w 0x1dec383493591b6 0xc0a49cc72d126f 0x2484388493b853e 0x1cce39a87329243) (w 0x24f633a86c30419 0xfd249fc7710e11 0x17243204941894a 0xf324a2c3db1287)) (q (w 0x183431949478532 0x83c2e282069293 0x17b42f88884840f 0x252e3c38758841f) (w 0x157431c494d8e7e 0x1ae439486fe929f 0x25124a8c1910612 0xf121a3c3470692))) (q (q (w 0x1aea1a4c3bd0b86 0x6921dec1910ce6 0x11b41e746bb8c22 0xc0c1958304928b) (w 0x25563bd86c292a7 0x255e23785630c71 0x1c344acc7350d91 0x25761e0820d12b7)) (q (w 0x257e1e2893909b1 0x25724b0c7350e19 0x1e1c39f495d8bd6 0x1826304864492c7) (w 0xf024b2c45b0639 0x1ae40c849678ba2 0x1e164a587848d73 0xd5420d83330639)))) (q (q (q (w 0x10b24a5c4ed09de 0xf7206dc3b501b6 0x1f5400a43b59182 0x67410147d58f9e) (w 0x1df24b4c15702f6 0x1894105896b9262 0x17a405284450476 0x25be4b5862492db)) (q (w 0x1aa24b8c4450c49 0x12ea4b9c6c30ef6 0x48c08d8355084e 0x25d614f85028977) (w 0x82a4bbc40d0bfd 0x17bc2ff49798ba2 0xc2448f875092f7 0x1dc438a497d8b06))) (q (q (w 0xf6c4bfc78b0e2b 0x260e3b886ee9303 0x135c17489858e5e 0x2626306864e930f) (w 0x1b463c587710da1 0x19aa4c5c6450422 0x435a898d8ede 0x140c0de8570931f)) (q (w 0x1dc4355499189fe 0x61c4c9c75d0d57 0x44c686fa932b 0x23ac267498d8612) (w 0x265e2aa844111d7 0x266633a87790c49 0x13644cdc8e90c49 0x267e3b786fa933b)))))) (q (q (q (q (q (w 0x1bb24d0c48107b5 0x13fa4d1c7070ef6 0x15a428049a58ad2 0x26a60fc8210934f) (w 0x91e123824f0349 0x1baa127c46f12c9 0x19cc338496591b6 0x179421586188ce3)) (q (w 0x48c04983ed12d2 0x133a1f6c0450242 0x1224339c78f0e66 0x1cb426949ab91ca) (w 0x1cd438c49ad8cea 0x17924d8c6d5135f 0x15bc0d249b38c1e 0x18d43078611063a))) (q (q (w 0x93e12782470c72 0x262a2b7c13b07d9 0x180c32e848904b6 0x26d60e7817a9317) (w 0x19444dbc1d502f5 0x26ee4db86569373 0x5ea4dec5ff07ce 0x270602289bf82ae)) (q (w 0x18344dc49c383aa 0x198409a89ac9373 0x83444087a10d86 0x10f42f385d10742) (w 0x7e410649ad815a 0x1c3433d86c9138b 0x73c03f89ad077e 0xcec2af817b03ae)))) (q (q (q (w 0x55c28184ff02ba 0x26b6056843d0bce 0x49c4e3c23104f5 0x1cac3bb84d30c4a) (w 0x19841ed87110cfe 0x179c411882d0742 0x5ec0e785bb087a 0xbd417682f3135a)) (q (w 0xc742ff83e70822 0x19442a886010c26 0xa2423b83551386 0x55c26085ef0556) (w 0x146428d8517008a 0xdc426c49ad8772 0x17bc4d689ba9387 0x26b628d804502ae))) (q (q (w 0x16d24e4c99b09a5 0x134a4e5c5bb036e 0x273609688cb1242 0x103416883551375) (w 0x55c14488690bfe 0xf9c32749cf808a 0x195c1f385fe93a3 0x55c4de89ce93a7)) (q (w 0x10042ff49cf808a 0x1140ab89bc93ab 0x275e1338656937b 0x11414482d106aa) (w 0x275a4ecc9cf07ae 0x19ec38c83e108ee 0x275e0b482170daa 0x1b5410a81f91041))))) (q (q (q (q (w 0x11dc1f087190cf6 0x5a44eb82510cae 0xaac2ff89d9081a 0x17bc28b851b139e) (w 0x27664d883e093af 0x19441aa86130979 0xf5c4eb89b70cae 0x55c26085ef139e)) (q (w 0x26de28d8517008a 0x103417985bb10e5 0x26b64d689b6939f 0x14024dbc6150349) (w 0x19ec357818902ba 0x14c41b882e90de6 0x16ec440857100ae 0xd344df8193039e))) (q (q (w 0x103416888590616 0xaac144886910fe 0x146428d804502d2 0x145c2f785ff0c36) (w 0x14c446b82e893af 0x276e155837100ae 0xf844eec9b10429 0x278624089df83f2)) (q (w 0x19f437a49e38556 0x15c29886d705d2 0x7e4433821506e2 0xaac4f18877081a) (w 0x20c424089da93c7 0x20b24edc9e31232 0xd342dd88ab13c2 0x73c4ed89cf05a2)))) (q (q (q (w 0x55c155828902f6 0x1a2a4f1c04502d2 0x1cd437949e591ce 0x278a4f4c6af13cf) (w 0x145c2f785ff0a36 0x19f434949d793ae 0x1e0c4f1c0cb0d27 0x1f642b787ba93d7)) (q (w 0x7540fc898b12da 0x5ec410819d03ae 0x21c443b865d0c06 0x17fc4eb89d507ce) (w 0x1140b481570bde 0x26b430d85190a2e 0x275e05387b28adf 0xd244f6c93f0ef9))) (q (q (w 0x140c2a9828f0c42 0xefa4f7c5e70a02 0x1df438686250b92 0x1b1436486770cf6) (w 0x19b4335800093e3 0x19b62f389f08cd7 0xefa4f8c15d13dd 0x1df42e886770e12)) (q (w 0x179c33686250416 0x154c14784fe8e13 0x1df43868621078a 0x1b1436486770cf6) (w 0x179c0fc89f1041a 0x25a42f249f3815a 0x104400283e513eb 0x17fc17683350552))))))) (q (q (q (q (q (q (w 0x8340ae85010a06 0xefc386867b0d92 0xa242e485cb0c02 0xb8a4fbc3b9008a) (w 0x32a4fcc3491346 0x1f433a81270d16 0x9c10680230d86 0xa3c281815d02ce)) (q (w 0xe64433805713f2 0x157c1b182f3069a 0x75c0e785b70b76 0xaac2ff817b0326) (w 0x17bc056804502ae 0x7e428c851b0a2e 0x27dc4f986611156 0x146428b84c10bde))) (q (q (w 0x2b44d6843d0bce 0x57428349f38ade 0x27ee2a984fe93ef 0x19dc36289f10419) (w 0x27ec362c6210efa 0x180c32e843d0bce 0xefc48e89a093f7 0xa3c4fd49fd8742)) (q (w 0x1b2433d870d078a 0x145c0fc89f1041a 0x197430185e70a32 0x17441df43c5887a) (w 0x1c363618707041a 0x27c60ea81cf04f5 0x15bc05683c513e5 0x22c645880ca878b)))) (q (q (q (w 0x16ec3e883631355 0xc3c2158991024a 0xbc4b485e50c32 0x7540e78167000a) (w 0x64c0ce819f03ae 0x197430d815702f6 0x18842a9850112d3 0x1de4418865d0c06)) (q (w 0x16ea4d5c43d0bce 0xcd4171857106c6 0x73c2808503051e 0x5ec4b48193033e) (w 0x186c02281570556 0x27ce06b811e92d3 0x10f402b89691061 0xfac4d586750dda))) (q (q (w 0x17fc20883e507ce 0xf1416c84c10772 0x146c28c89ad0ade 0x25a62f780450a2e) (w 0x27c44d5c2310c49 0x19fc09d877702f6 0x29c38887d10f66 0x12044fe89a1139a)) (q (w 0x207c16188230742 0x179c02281570556 0x25a4301865d087a 0xf14418856f078a) (w 0x14406443c5935a 0x25a619486208adf 0x1b5a358c67d0d61 0x14c417449ad8cfa))))) (q (q (q (q (w 0x27ee02b89cd86e2 0x6924e2c0ad1389 0x47c3d981d701ae 0x55c09381330246) (w 0x19f633e86ca93fb 0x1c32365c98f0321 0xa3c281470d815a 0x1c1c386834902ba)) (q (w 0x19b4105470d815a 0x6424c7c5e70cdb 0x173c10846b58d6a 0x18844f683be93ff) (w 0xefc2e486209403 0x280e2f387050eee 0x189237dc6fb0611 0x1c1c3bc83bb0b92))) (q (q (w 0x1d843af47798cea 0x17fa502c7310ebf 0x21944e8c60d13a2 0x9344f84a0790ce) (w 0x49c09987cb049e 0x22b2127c8a702ae 0x146c28b85ef137a 0x183c00289f4937b)) (q (w 0x140c2b4831d0552 0x229c02282890a02 0x1b0c3bd868a9413 0x2714505c0cb0d87) (w 0x57441885eb015a 0xf9412780571412 0x26f450385ff13a2 0x146c28b85ef0512)))) (q (q (q (w 0xb2416183b90a32 0x17ac056820c849f 0x274612d88e2937b 0x1a3c503c7610de1) (w 0x275e05689d69413 0x32a506c0970405 0x4b44e84a0f9412 0xdc41bb879c9423)) (q (w 0x19d438383489427 0x4b44fe87d08e0f 0x1f440a1812293fb 0x135c065848913ae) (w 0x62c0f2879913fa 0x19ec397868f0d5e 0x1bc437986770cf2 0x14c402b89cd0dde))) (q (q (w 0x19de1b8865f02d2 0x2b402b8a0f1399 0x48c12687ac8cf3 0x49c099812d13e2) (w 0x75c0ea86770cf2 0xfac0bd8193033e 0x17bc15585ff07ce 0x93c28b804502ae)) (q (w 0x48c3eb4677878a 0x136233cc127025a 0x10fc357c0cb0d1a 0x1e743dc805106ee) (w 0x1f5c091813f0276 0x75c0ea867913a2 0xfac40f817b015a 0x1140ab85ff07ce)))))) (q (q (q (q (q (w 0x15ac28046f18cbe 0x28563bd870c93fb 0x145c2f786770de1 0x19de1e2824f0586) (w 0x28344e881250fad 0xc7430785e5103e 0x73c33c85b70ac6 0x5ec0ce81d703aa)) (q (w 0xfac1f2886102ae 0xa2443185ff07ce 0x146c28b80450bde 0x19e616482c30a32) (w 0x1bc633f86cd0429 0x28660658a178d12 0x1f9250dc1f9015a 0x286c093812d0246))) (q (q (w 0x27e250dc057105a 0x15742db49f9814e 0x5a41f383eb1436 0x73c0ea81d70a36) (w 0x19e4022815702f6 0x145c1e2824f0cee 0x19de28b85ef0bfe 0x233cc9370d15)) (q (w 0xfb2332c6670cca 0x28443f343ed827e 0x16ec2af839907da 0x75c0ea81cf0b6e) (w 0xf9c0bd882f033a 0x55c26085ef0bfe 0x146428d8517008a 0x93c31d82c90586)))) (q (q (q (w 0x47a0e7c8a91146 0x96c10b424f81aa 0x7e437886ea87db 0x20bc333c057139a) (w 0xb0c43281690556 0x73e1e28677039e 0x1ab233bc43f077d 0x286e34786ad8ec2)) (q (w 0x31450ec8f307bd 0x1c4a510c3a1143f 0x28841ef84c5142a 0x145c0b482ab13be) (w 0x73c44183a10a32 0x285641780ad0bd6 0x7e4511c9dd07bd 0x26da513c3a1144b))) (q (q (w 0x19e406249b78aa2 0x5444de4a29877e 0xa3c1dd4a2b829a 0x28561e28a14945b) (w 0x1c32463c12d118d 0x36418e470d8bd6 0x28c63068650945f 0x26824dac1571369)) (q (w 0x28c44184a338742 0x19ec36a821704a2 0xe8451283df0e32 0x28d44dc8884946b) (w 0x27c24dcc16902ae 0x1eca51ac24d0276 0x1f4451a89d70cee 0x23e410a825b0b8a))))) (q (q (q (q (w 0x19ec32f87050daa 0x1c4438c882d0cfe 0xe84519848113be 0x1a2c062467782d2) (w 0x10fc099870d0cea 0x49c4e84675815a 0x93451a89f10fb6 0x19dc41186750f7a)) (q (w 0x26d42dd815702f6 0x17fc20882f31372 0xaac1dc81cf142a 0x145c02284c10bde) (w 0xb420e7c5190a36 0x1b0c1064519881a 0x273c1a682d08ceb 0x19de14485a30b76))) (q (q (w 0x277c4c484811155 0x273c41682d106aa 0xf5c33b82ab0512 0x1034434467b8bfe) (w 0x19dc440467f8586 0x216233bc5ff0cf6 0x85233dc8230cce 0x276c33d470d83f2)) (q (w 0xaac200840d0cee 0x16da33bca310bfe 0x215c3338873122a 0x208443b89e10cfe) (w 0x5ec0ea8a310cee 0x17bc15585ff136a 0x145c022816902ae 0x199e30d81cf0a36)))) (q (q (q (w 0x19de04d842f079d 0x21d233dc2a70a05 0x73e33381cf078a 0x3f233fc9e11105) (w 0x18c040471181aa 0x82c2e586248e33 0x1a444ac820a922b 0xf8449084d692b3)) (q (w 0x273e50480c89373 0x22b24edc2a707a9 0x55c0b4867f1376 0xd5416483c5105e) (w 0x146c02282ab0bde 0x275428c43c58cce 0x1cda28cc2890bfe 0xf1428c466793c6))) (q (q (w 0x17bc0228517039e 0x1e043648914839f 0x1e1c37543c58bd2 0x1f419883968a33) (w 0x1e1c353467f8106 0x3f2366c6cd122b 0x2bc33649bb81b2 0x1792336c5e90476)) (q (w 0x188a4f0c22d0456 0x133a50ac5570472 0x247c3934a339242 0x126624c891f8612) (w 0x78432087850b51 0x277c4124a358afa 0x17fc168840f10f2 0x274c32b847706aa)))))))) (q (q (q (q (q (q (q (w 0x55c0b4817b03aa 0x5ee02282890556 0x5ea0eac9350415 0x73c28d85170bde) (w 0x2214513887682f7 0xaac4bd84050816 0x5ec0b488911062 0x28ba0bdc517039e)) (q (w 0x23ec091811f06b2 0xcd428045178512 0x62a4e9c5030a37 0xeac1e84a279326) (w 0x19b6224866c945f 0x28de2dd832f0b6d 0x62c50dca1b0195 0x104251cc0570a62))) (q (q (w 0x62a51dc2c90582 0x142a51ec53100ae 0x29061ef8a3f8b9a 0x290e05384491209) (w 0x1902522c06d0105 0x11241df4a478aea 0x19043c285ac9493 0x1dc43c54a4b8cb6)) (q (w 0x14d427a8522949b 0x18c0814a4f8bde 0x294e4d182ea94a3 0x29561d8849b07e1) (w 0x247645c891d077d 0x295e02b80510f39 0x1d1a521c5e71485 0x9240d24a598e6a)))) (q (q (q (w 0x12ac32942438486 0x144449983de94b7 0x1bce52c86f294bb 0x167a52cca0f05d1) (w 0x16044a84a5f86ae 0x1dc43ae4a618afe 0x29963ac85ac94c7 0x862533c491116d)) (q (w 0x1e2c36986490b96 0x1d0c3a287710ec2 0x173c36b821894d3 0x1e4428682198dbe) (w 0x96c2488a6714d2 0x118c1c184ee8daf 0x2936526874294d3 0x1f42525c6031495))) (q (q (w 0x23ee40e882b11f6 0x13b23a2c7610e89 0x11542744a6b894a 0x245439f4a6d8936) (w 0x29be2e58648922b 0x1bba538c95b0785 0xaac29146ef94c6 0x25fc45c4a6382d2)) (q (w 0x29ce06b80fc92ff 0x21b253ac55d0c65 0x218a53bc8730aea 0x299a53cc8810566) (w 0x148a4bfc49112fe 0x17743284a678072 0x29f614782ea94f7 0x13ba53fc37505d5))))) (q (q (q (q (w 0x19c40004a81865e 0x14cc2fb85228ce3 0x196c36b4a8389ea 0x1ac04146d78aea) (w 0x2a1e2ba85a8950b 0x297226ec4dd0c9d 0x194252ec5750566 0x7944544a89936e)) (q (w 0x7943d24a8b8f52 0x7944394a8d912e 0x7943ce4a8f8f3e 0x14641734a9190c6) (w 0xb741e045198e7e 0x1d0e3b887428e7f 0x6923b8c45f079d 0x2922549c24b048a))) (q (q (w 0x147254ac5eb015e 0xe8448e4a9789ea 0x57402f81c2923b 0x1b7c34f405f8aa6) (w 0x1a7e27b86308387 0x195c329858f136d 0x84c12886528dbf 0x1b8a54cc5cb0c02)) (q (w 0x267e14a8309133e 0x24ac36f4a9b8aaa 0x2a762ee85049257 0x9a43294a9f8c62) (w 0x195a550c9b7034a 0x1d232ac6550baa 0xa4464407586be 0x80e0ac82028caf)))) (q (q (q (w 0x168230cc5510c31 0xa2416b45a18a9a 0x16762a6859c85af 0xb4a2cdc54d0b35) (w 0xa2416842d38512 0xede14583b685a3 0xfe2154c2870551 0xa2416a43f98806)) (q (w 0x167e2a6859e85ab 0x59a2b8c54b0ae1 0x17c44ea416782aa 0x8ae1158a0c9193) (w 0x156a4eac54d14bd 0x150c2ac455b8a86 0xa5e13f82968ab3 0xaf214ac27f0529))) (q (q (w 0x15142c242bd8502 0x160e2a285828b0b 0x58a279c54709e5 0x17ac4e24163829a) (w 0x28362f38a48938b 0x145a4a5c2871295 0x123c1a34517827a 0x28062f38a00868f)) (q (w 0x2972524c5431535 0x15145304a5d8a56 0x23b60a688ec94bf 0x2337c66f0001) (w 0x1a0c04540018cd2 0x1a0e342808a8cd3 0x642045c6870115 0x1adc0c846858d66)))))) (q (q (q (q (q (w 0x1a1e37b83088323 0xc22359c6f90611 0x1bfc18446b78dfa 0xc2638083088def) (w 0x10621a5c7030695 0x1c7c20c46f98e3a 0x1bf639c84f28833 0x13ca37fc73d09e5)) (q (w 0x1da42e944f38e76 0x1c0e3b685d28e03 0x19a22e9c76b0ba5 0x1e1c1a546698f0e) (w 0x1a0e3bd86828697 0x1c0237cc77b0df1 0x1d8434047018ef6 0x1a4639a86908d03))) (q (q (w 0x22a34ec7350d39 0x1dcc342408b8e6a 0x1a1e3b986868d0b 0x1aca000c7750001) (w 0x1dbc35146b38eea 0x1b8e3b786e28d47 0x1bf2373c76f0dcd 0x1d540c846fd8ede)) (q (w 0x1ade3aa86b68323 0x19ba34bc7290d2d 0x1ca437b466f8e52 0xc4e18980148def) (w 0x52145c28b0029 0x1fbc00a4287850e 0x1c7e42480148e3b 0x5213ec27d0029)))) (q (q (q (w 0xa3400a42898512 0xc361868014851b 0x5218cc3190029 0x20e400a4729906a) (w 0x1ce642880148e6b 0x5239dc8550029 0x20f400a473d909a 0x1d8642280148eab)) (q (w 0x523b4c8410029 0x1edc00a476b903a 0x4e009831c802b 0xc723b6c7f30639) (w 0x3c18e40098012 0xc76406876c801f 0x1c72115c1590455 0x202c38f471d8296))) (q (q (w 0x9f63f8827c8e3f 0x1bfa146c15b0519 0x54c27946ff82a6 0x1bf60a986fc89e7) (w 0x1cd2394c7f70e51 0x205439c47358ff6 0x1cee40c873a8e73 0x1d5239ec8110e79)) (q (w 0x201c3b047558ffe 0x1da640187688ec3 0x523b5c7ed0ed5 0x9fc52440158f62) (w 0x7f40fd86ca8edb 0x14f414f83068edf 0x26b41094773871e 0x3a3bdc7910eeb))))) (q (q (q (q (w 0x209a3c3c49d094e 0x19aa3dbc81f0566 0xf741f083a9056a 0x20b42ba88268fdf) (w 0x203647c88b88fe7 0xddc0c689930b5d 0x263240ec1e500a2 0xbaa41ac3a50746)) (q (w 0x29c4af483986e2 0x19e41a4483d887e 0x29c422c0cb1083 0x259c1054849887e) (w 0x1aea426c955126e 0x1aee31c8635036e 0x1c2638485cb131d 0x1b2e0b681730d95))) (q (q (w 0x692428c60d0ca5 0x182242ac1ef03d2 0xdbc184460988f6 0x177c1fb495f86d2) (w 0x263605180ca92cf 0x1d924c7c47d09a5 0x1d342ad49938d26 0x804109455b8dee)) (q (w 0x298621883ba9493 0x214254dc47b09a5 0x10c44c74aa38bea 0x2a9605080c4931f) (w 0xefc553c5d10425 0x1a2c344893711b6 0x99c5514aa9818a 0x10d454d4aa3896e)))) (q (q (q (w 0x2aae0b8850e9537 0x2ab612d84890c8d 0x16aa557c3390c69 0x5bc10a4ab19326) (w 0x24007873a9567 0x16c0424ab5914e 0x1645424ab780c2 0x2ae62a985a6950b)) (q (w 0x1f255dc26704f5 0xdbc26c4abd80c6 0x2b0602480c8957f 0x432561c0570191) (w 0x242447b4ac58386 0x23de39b872b135a 0x8fa563c43d09b1 0x64436e423f8db2))) (q (q (w 0x9ea12ec21b04ba 0x152431046d984a2 0x2b2630386248dbb 0x2b2e141827f0775) (w 0x9ea55dc13b1575 0x1a1435e4acd922e 0x150c36e46bd83ce 0x13405580ca8dbb)) (q (w 0x1fa409f8acc959f 0x2b3640c88a70f56 0x113a568c0570311 0x19ac39280a1013a) (w 0x245a04ec6fb0d6e 0x1514320444f8aca 0x15c17446b78a92 0x2b4e1b282e88e4b))))))) (q (q (q (q (q (q (w 0x32a56ac02f050d 0xdcc1754ad780ae 0x2b6e0be821495b3 0x2b5256ec6ad0315) (w 0x1d4c2c14ad582aa 0x2b86242864495bf 0x11d2305c60b0c85 0x202571c3d10666)) (q (w 0xa22572c06f0702 0x7c413d4ae78026 0x2ba6133813b0dbe 0x1d3637b874d0ab1) (w 0x16f23abc7570b05 0x1d52227c27b089e 0x21fc0098009001e 0x2bb64c282ea95d7))) (q (q (w 0x191a0b9c1730a1d 0x273c1754aef949a 0x2bce45f86de95e3 0x2a2248ac9150315) (w 0x2a260f881eb117e 0x62257ac2670ca9 0x4fc13d4af782e2 0x4fc2274af983ea)) (q (w 0x1342227c1f50726 0x96435c4afb885e 0x2bfe2b9864095fb 0x2c0606488dd07d9) (w 0xfb4581c6d111c9 0x2c1e3088632960b 0x2c261f880430179 0x2b045528acf0cd5)))) (q (q (q (w 0x2b3e14782e6954b 0x147a56ac00f15a9 0x14dc2c3864f0bba 0x193c2ee851c9617) (w 0x14dc5858587039e 0x2c364d687489617 0x1bda587c26b0dbd 0x85a588c48508f6)) (q (w 0x1bea589c0c911ba 0x298258ac48508f6 0x4c55a4a618746 0x12dc3ec4ab5914e) (w 0x10041e74b1790ee 0x12dc3e94b198756 0x1a440614b1b90a6 0xd341cb4b1d8daa))) (q (q (w 0x2c8621e84d2963f 0x2c8e0f881eb0349 0x15342a8864f114d 0x27ae4f58624964b) (w 0x32c593c68d09ad 0x2bb657684ce9653 0xb1615f82c515cd 0x227c009800f0e79)) (q (w 0x2cae4af84d895cf 0xa761c3829d060d 0xfc2596c0d901f5 0xc72597c2bf096a) (w 0xa3414481591366 0x14740ec89be9663 0x16c14e4b338a46 0x134c49c83be80b7))))) (q (q (q (q (w 0x2cd60ed859c853b 0x241a557caaf1291 0xecc1454b099612 0x134c4918640966f) (w 0x2cee30186409673 0x240a59ec4c50c41 0x20259fc56308d2 0x19420f6c1ed00da)) (q (w 0x18825a0c58f04d6 0x17b42ff4b4393ca 0x2d1e1a8859e968b 0xfc256cc05315b1) (w 0xb844194b498556 0x2025a5c28104fe 0x135a00fc083003e 0x12b41f84b4d890e))) (q (q (w 0x14740bd851e969f 0x2d462f6863b02f7 0x14545a9c35705a5 0xd541f782d096ab) (w 0x24c07243ef8086 0x19540e9827a96af 0x18542a888bf034a 0x4d41b984d696b3)) (q (w 0x2d761bc84ec96b7 0x180c4864b5f8952 0xb5a5b0c65b0aea 0xedc2f242d786aa) (w 0x2d9622f83d496c7 0x16b25b3c55d0c61 0x161c5444b698ebe 0x2d543274b6b8be6)))) (q (q (q (w 0x299e01b8a6696db 0xf725b7c55f0b79 0x24841ee4b718b92 0x14542ce492189a6) (w 0xddc2d7451586ae 0xfd41aa82d296e7 0x17c41d983f716eb 0x15dc157850a96ef)) (q (w 0x2dee2ba864696f3 0x2df62d68a0509b1 0x2dfe33286e10529 0x73e28e81cf0a3d) (w 0xf725c0c4f50a01 0x13d427f4b8391a6 0x2e1e2a98b858a6a 0x246a5c4c3ab07ed))) (q (q (w 0x73a5c5c24d08da 0x2e362f7853509ea 0xd2a5c7c7ef0df5 0x234c2bd82ad068e) (w 0x24cc28543479212 0x143a5c8c3e10697 0x1e142d34b939266 0xf323c2c575148e)) (q (w 0x17b44284b958756 0x2e6614f83cc972f 0x14c53f4b9b8812 0x234c4b18a4094ff) (w 0x2e7637582e89483 0x16f25cfc45f0c71 0xe8452e4ba1871e 0x2e8e1d3892094bb)))))) (q (q (q (q (q (w 0xefa5d2c38f09d9 0x179220ac413082a 0x15c4244ba789ea 0x1004419883f106e) (w 0xfd40948407080a 0x37404987b50fa6 0x10a4215827f01b6 0x36e2f88421084e)) (q (w 0xb9c29784f51085 0x2b41e0870b140e 0x20dc2f280570bd6 0xa0420384011066) (w 0x2ea62f8827f0506 0x31409984e9107d 0xa0c1e0870f0d26 0x2eae2f580a504fe))) (q (q (w 0x2eb61e6802d079d 0x3643da8bab106e 0x2ea41fa80bd0222 0x10ac11580db04fa) (w 0x17c421084270852 0x4cc42440db9036 0x210642080c49093 0x1e440e1825b0219)) (q (w 0x13625d5c8e50912 0x179c5654baf8266 0x233c40d4bb1887a 0x2940624bb38462) (w 0x206c3da8133176b 0x10842158635049a 0xa0c1ef871b0d26 0x194c4294bb78502)))) (q (q (q (w 0x84c38082510c06 0x10ac14281f90bd2 0x1c6c4d68713084e 0x206c140828307be) (w 0x2ede41d8bb7109e 0x2b441b840b079d 0x17ac1e04bb98136 0x49c274840b106e)) (q (w 0x20fc40d8bb9018a 0x1c4c3498937176e 0xa0c14083df0e36 0x1084213842904fe) (w 0x10fc1a444279076 0x2aac4214bb7814e 0xb841b8884b0a6e 0xa1413f82810a52))) (q (q (w 0x2e32170c745140e 0x36c2134bb98ae6 0xa0c14083de884f 0x2ef60fc881a9777) (w 0x17ec5d64bbf8426 0x96c3e980dd04fa 0xf7c38d89ad177e 0x108421482830502)) (q (w 0x206a06ec5ed10a6 0x29c1e084218bd6 0x2efa5e0c27f0506 0x1ed406c87d304b6) (w 0x1c4c4d689371782 0x2b2a5dfcbbb0e36 0x20da565c5e70892 0x17b442980dd177e))))) (q (q (q (q (w 0x36e06d883b084e 0x48a06ec95b0415 0x1392213c65503ba 0x20ea4adc38f0806) (w 0xa841ea4bbf87be 0x17d454c4bc18166 0x1c6a5e1c60310a6 0xa0c14083e3158a)) (q (w 0x4c004827c958b 0x59a5e3c37d178b 0x93431c4bc9837a 0xa141408aaa9797) (w 0x2f3612686349557 0xf425e3c389178d 0x12e432a4bcf853e 0x92c3194bd18b1a))) (q (q (w 0x9441094bd38c1a 0x2f4e2b58bd297ab 0x2f5e04780b304f9 0x223bac7750e35) (w 0x8945508aaf0972 0x38c06f8197033a 0x18342f688470fe2 0x2f5c1538b6497b3)) (q (w 0x177c31a822501c6 0x9f4205845f175a 0x2b162418ac497b7 0x2419685690c6d) (w 0x14fc1838303069a 0x2d2c1b8884a8607 0x281c29f853b1066 0x9fc14183bb0e16)))) (q (q (q (w 0x1d9a31bc5290bd6 0x2f7614282830c02 0x2b45ee87050781 0x7e413f82830bd6) (w 0x40c01483d297bb 0x2f7441b4bdf97ae 0x39409d8bdf17c3 0x9f431a85df0c22)) (q (w 0x27ec4194bdf849a 0x17fc4258be3880e 0x2eec41d85f10aba 0x1c2c31988d3140e) (w 0x18dc1e08bdd0e0a 0x20fc41b85eb015a 0x2f7c217846708da 0xa0c140824d1036))) (q (q (w 0x13b231bc0db04fe 0x10140fb8bdf86fe 0x234c5dd883b0aba 0x504254870504f6) (w 0x17ac05784730786 0x1ed413f82830772 0xf420fbc339085e 0x14fc01085ff0bb2)) (q (w 0x270a181c2a70606 0xc0c41989fb130a 0xa042ae884b0cbe 0x18d42178633108e) (w 0xf0e47980c48607 0xc0c2008a1f1075 0xa0c1408133014a 0x7dc41b8bdb107e))))))))) (q (q (q (q (q (q (q (q (w 0x18cc40d83390012 0x8b411488530c6a 0x2f640cb819d044a 0x18dc3da80e301be) (w 0x37e06d884704fa 0x7de1fa835507ed 0xc0e2f8840107e9 0xa0c1408133143d)) (q (w 0x2eec383871288e7 0x11cc41f845f106e 0x18de217827f014a 0x20dc09680ad1441) (w 0x119c23687d3107e 0xa0431b87b501aa 0x17c45d481f68c6f 0x4c40d86371076))) (q (q (w 0x211c31a86330672 0x25e04b80930132 0x2d1231bc1270205 0x1a6c07647078a82) (w 0xf0c1f1469b8416 0xa0440d8133014a 0x287e24083c38506 0x2f825d4c40b17c1)) (q (w 0x287c41f8ba90ee2 0x287e40d860d10a6 0x2c624a0c4051281 0x2f7441b8ba988d2) (w 0x211c1fa84b50026 0x10045f04bd98baa 0x38450f883b17b2 0x206c04980990f6a)))) (q (q (q (w 0x2c6250fc08f0c22 0x17ac41b8bd988da 0xa0c48086cf0e02 0x24025edc1f9050a) (w 0x2f761f1871b135a 0x96c5ed883b0922 0x206c50f80d50fa6 0x25c300860d10a6)) (q (w 0x25e04782830502 0x17ac0578a710415 0x2eda50fc27f0506 0x102c3b84a71926e) (w 0x17ac426871297b7 0x20fc5ed88371776 0x11ce052827f08e6 0x4a426c43f143d))) (q (q (w 0x20dc1818ba9096a 0x17c44a0883f109a 0x206c0fc84731076 0x89412687b501c2) (w 0x26404980970462 0x36c42380df011e 0x8ec052869a812f 0xf4206fc1f90bd2)) (q (w 0xf3a112c3cf0666 0x37c40d447395c6 0x213c22280cd01bf 0x1a6e3da883f0266) (w 0x194c426c35b0ca1 0x180c109885304a2 0x1c6c3898701135a 0x206c1ef81f90bd2))))) (q (q (q (q (w 0xeac235883b0012 0xf441ea85d90bbe 0xa1414188470502 0x9f45eb884f054e) (w 0x250606d80970d36 0x5c4571ca4f1085 0x194c328835b05a2 0x180430188530bda)) (q (w 0x84c380816904a2 0xa140fc85e9144a 0xf7c38d89ad0e26 0x206c41d82810506) (w 0x25045d4c401081a 0xc0a4a0c097109e 0x213454c4be18966 0x9444d687010c02))) (q (q (w 0xf7c562871b0e26 0x214c2f68be11076 0xa0c140812d1756 0x3342f481f9050a) (w 0x4c40d80990126 0x3543e98ba9044a 0x1a6c5eb89410132 0x25c42780db108e)) (q (w 0x14bc555469b907e 0x210c3828963109b 0x101c1648bb11066 0x17c4259890707f6) (w 0x2a665de87669283 0xa0c562cbb10e0a 0x2ea630185e7050a 0x2f24a0c94110a6)))) (q (q (q (w 0x24c2f88407165e 0x45c47287d2965f 0x45e46883f110a6 0xa1414186031531) (w 0x210c295850a9533 0x15cc2c685931096 0x45454c88530caa 0xa1414083e9017a)) (q (w 0x1c144b180930bce 0x250459788331762 0x20dc04b884f107e 0x45432a43e98d36) (w 0x2c2604985f11612 0xd5c5848a9910a5 0x24241f4811707de 0x25045978bb10e0a))) (q (q (w 0x1a6c41b85e7107e 0x45e2f88097109e 0x3921f4c6031589 0x12cc329822904ce) (w 0xfbe1d985df0be2 0x214a4a0cbbd0e01 0xa0c08b83ef07d2 0x179c41f80db050a)) (q (w 0x25c427869b106e 0x2a6442741179076 0x19844e143e98e0a 0x4cc54cc84b07df) (w 0x101c16988331616 0x35448383fb0f6a 0x194a562c5f10132 0x38c584c22d0452)))))) (q (q (q (q (q (w 0x101c29f805a965f 0xdc41bb88330f36 0x2eae2f885fe80b7 0x1c2c503828117c6) (w 0x14a429f8b4a97af 0x1c2c503805b17ae 0x6925ebc84f1762 0x141c2ee81651682)) (q (w 0xa942af853b09fe 0x24aa152c8470fe2 0x212a495c8470fe2 0x2cbc06b8bd7054a) (w 0x2441b883f0be2 0x10f44238ac504fa 0x20fc5d889370e5a 0x9ea562c837109e))) (q (q (w 0x4d43cd824910aa 0x212c330805b09b2 0x213c42387f1054a 0x26ac5ac405b8be2) (w 0x1fc433086530c02 0x212a152c5f1109e 0x38c02d82a51256 0x35c597405b8be2)) (q (w 0x45413e800900b6 0x214c56280930222 0x179c21e884707d2 0x24dc396883b0be2) (w 0x20fc5d889610f02 0x2c2202dc837109e 0x2c2c54c41118be2 0x101c41982d3025a)))) (q (q (q (w 0x2d5c04c890707f6 0x2394429811101ca 0x17c421e805b0fa6 0x1cb438289091076) (w 0x213c41f8bb1126e 0x2ecc13d405b906e 0x1e6c03c80c881cb 0x42c12880e50286)) (q (w 0x212c59180cd021a 0x4b426984d10cc2 0x10f442387f101c2 0x1c3c33e81c30d26) (w 0x1f4c5d889370e5a 0x3860b8851280f3 0x198442585871086 0x19442b9812d09a6))) (q (q (w 0x12fc03c822d0452 0x10f414282810fa6 0x1cb438289630be2 0x213c41f8bb1126e) (w 0xfa458d407988ee 0x2ec402d8079020a 0x213c41b85e7107e 0x1a6c06d81171076)) (q (w 0x234c5dd405b812e 0x16c5d8870500f3 0x213c41f869b106e 0x211c5e3405b812e) (w 0x42e4d785d281cb 0x4462f389410e25 0x4562f785370bfd 0x3bc21780df0f69))))) (q (q (q (q (w 0x33427684e5024e 0x20dc08883de81bf 0xa04202840b1076 0x213c30182850506) (w 0x44629a897a81df 0x1c043a08aab1086 0xa0c40d81f90bd2 0x45e4278603050a)) (q (w 0x3be04b805b01de 0xa0c1408405177d 0xa0c14083e28387 0x8b612d89008453) (w 0x8a441d84a50fa6 0x174c38189af135a 0xa1414181f90bd2 0x206c13ec4770c06))) (q (q (w 0xf8e0a384ea854b 0xa0c0fc85e90ba5 0x37a1f4c603050a 0xfa440d40df81ca) (w 0xf52289c9af097f 0x25ec421469b88ba 0x70c06f884b0a5a 0x3bc29482a50a26)) (q (w 0x16c04b884f01b6 0x36c5a2885281b7 0x2eec056892681bf 0x1014205883b106e) (w 0x210a077c27f0506 0x15cc28581c38a6a 0x84c30082510ca2 0x1c5c4d687010e8a)))) (q (q (q (w 0xa0c140871b0e26 0xf7c29485ed050a 0x1c02152c2830502 0x1d243a089ad1786) (w 0x14a414282831556 0x17a4152883b0946 0x210c40d81f9109e 0x17a407780df0a6a)) (q (w 0x214c04b884f1036 0xfd202dc05b01b6 0x70a04bc3f10086 0xb9c37589631556) (w 0xa0429f883300ae 0x22da06dc52904fe 0xb2c1f940df8cb6 0x2ef410a45138176))) (q (q (w 0x2aac3a489ad02e2 0x100404b48e58a52 0x2132493c5f10756 0x20cc02b852f0a32) (w 0x9fc14085ff080e 0x1a7436a492b8be2 0x24ae06d892a9283 0x14740bc835b0b3d)) (q (w 0x255c15449ab8a46 0x1ed40bc84ff048e 0x212454184f50aba 0x1fc4298884b00ae) (w 0xb3c001827f108e 0x101441f88c9106e 0x17c42ff84071066 0x2a0e20385fe92af))))))) (q (q (q (q (q (q (w 0x17c442585311066 0xd3c1d8800e9533 0xc144a983f707e6 0xdc02085f1080e) (w 0x214c5d4883e806f 0x17fc2c38837080a 0x17c427a851d1192 0x2a644ab884f059e)) (q (w 0x17c420285fe92a7 0x213c2ae850092af 0x24dc0c48bb102ba 0xb9c37a86ed0d62) (w 0x2eac200883700ae 0x148c0b4827f0502 0xaa42814a998be2 0x57442789a7934e))) (q (q (w 0x1ac449b81891762 0x20dc37a86ed00ae 0x17fc41984011696 0x20fc54c884b06e2) (w 0x5a401b883312ae 0xb3c4a984f50a46 0x211c06d892b1086 0x16e2f8805b0006)) (q (w 0x148c06dc04107ed 0x254e0a384e89257 0x59a54cc5350bfd 0x4f42744aab8ada) (w 0x2c262608410958b 0x108441f80ef1035 0x212a077c8371612 0x27ec236824d129e)))) (q (q (q (w 0xfa442783c30f6a 0x1c5c4d78a071036 0x102c41f84811342 0xa0c140883301de) (w 0x2b41e040ef9076 0xf0e13f82830bd6 0x108649b83e99036 0x20dc5dd8b098e26)) (q (w 0x2c6e41d80ef081a 0x281c2c389fb1095 0xa0414183df0e2e 0x19442ee8b50965f) (w 0x20cc41f82e1165e 0x94441b840d0816 0x26b449b82130786 0xf7c38d87130e2e))) (q (q (w 0x2c6c429881b03f2 0x17bc41d82830502 0x17fa58dc05b0222 0x23fc5b285d909ee) (w 0x2cbe02980c891ff 0x2cd63278b350ca5 0x15d40704b418bda 0x206c0b88a2481c3)) (q (w 0x20ec512c2830502 0x16e58d884300b6 0x82a584cb0907bd 0x16cc13d4b1b8136) (w 0x2d6609684d296af 0x2d962ea85df012d 0x250608689410425 0x1c02540ca810c71))))) (q (q (q (q (w 0xe0c2734ba983f2 0xfa61f488369763 0xf52072c00f01c9 0xebc1e74bb3853e) (w 0x2efe0078bc4977b 0x392583c55d160d 0x2efa072c37d108e 0x7042b84847908e)) (q (w 0x126c2508846977f 0x1274309842c9787 0xd3c1a88654978b 0x1ed411d8a1e978f) (w 0x10bc2318465109e 0x2f5e2ef8630943f 0x2f8e195832f079a 0x2c7648080511639))) (q (q (w 0x96c42982771235 0x1f4c3da80a5163a 0x5240a081470f36 0x2c7623184ef024e) (w 0x128c41d82a50bfd 0x7e413e88530bda 0x20da13ec84f0bd2 0x1392152c45d143e)) (q (w 0x7e458e82a504fa 0x20cc426884284fb 0x206a152c5410a6e 0x384421427d84fa) (w 0xa042f685ef10a6 0x287e2ff80e1850a 0x26b458ec1710429 0x210c0fc8a1f0e92)))) (q (q (q (w 0x85250fc81b12f6 0x239450f4be5935a 0x2f9e0fc8b1c91cb 0x23940e14be9935a) (w 0x96c5ee48e5943e 0x127c50fc8530fa6 0x11dc1418281093a 0x12a42538a1e97bb)) (q (w 0xa0c1408bdd108e 0x206c5e1883b08ee 0x2940288a18943f 0x5c40a487b50f36) (w 0x206c0fc8127028e 0x4544218a1f09da 0x9f613e88e51096 0x1ed2472c1bf0ae1))) (q (q (w 0x114422a883713f2 0x27e613f8281085e 0xb8c210c4210dd9 0xa0413f827d06c6) (w 0x12fc4294a1980ae 0x286441b83ad178a 0x9fc14082e313ce 0xd8c02b89f900b6)) (q (w 0xec404b42e384fa 0xb8e1718832897f 0xb8c4fcc53f0bfd 0x21340b48ae285c7) (w 0x1bac35889630316 0x79402a82e50dea 0x20cc3cd85311433 0xde41bf834d1096)))))) (q (q (q (q (q (w 0x9fc140884701ca 0x9f41718a1f86c6 0x212c296811685c7 0x24dc5654117871e) (w 0x45c419884d0e82 0x114422a88370f6a 0x17bc21688531086 0x16c2ea85d90bda)) (q (w 0x287c171861b04fa 0x28643cd411784fa 0xdfc1a6884b1066 0xb8e42380e506f2) (w 0xd8c13f828108a6 0xb8a3a0c5ff0a52 0xb8e1b1827f0502 0x183c50cc2770c69))) (q (q (w 0x14a43a084e905c6 0x45c427827d0bfe 0x21344a685aa85c7 0x1e6c29881e50aea) (w 0xde41bf884b1066 0x10b42a9884701ca 0x16e1b1805b0c62 0x79442680551229)) (q (w 0x212c419879b0a62 0x211c072837906fe 0x210c0b8805b08a6 0x17642f685ef10a6) (w 0x45c42782e30baa 0x2f7440d405b84fa 0x2f0c1a7883b108e 0x210a02dc27d00b6)))) (q (q (q (w 0x1bac4b1884d170a 0xa04298805505ca 0xcbc195836304fe 0xe2442583831066) (w 0x9f402d838b0f36 0x20ec584883680ab 0xa0402a84050816 0x279c4fd40558506)) (q (w 0xa04426805b8e8e 0x15441f853f1066 0x10341f440e58386 0x39407085ff022f) (w 0x1c4c38b89370e8a 0x1e437540e19776 0x20cc1b885311696 0x1e602a883f01c2))) (q (q (w 0x20cc140842113f5 0x20dc02a883f080e 0x20ec2f888c90bfe 0x2d2a03cc0e500f2) (w 0xdc4457852b11aa 0x148a070c2831066 0xb0c2f88b33006e 0x1bcc28540378a72)) (q (w 0xa042ba852b1696 0xda072c833050a 0x15042ff41c389ea 0x101c2f880791096) (w 0x28942f7884284fb 0x9f441d85410bfe 0x24dc08b80791096 0x9f441d8bbb0e26))))) (q (q (q (q (w 0x161c0778852822f 0x210c2f78b8d0bfe 0x1c5c3a282e1109a 0x1e442583d71776) (w 0x15441f81171066 0xf0c33c80c680ab 0x161c5c640ef815a 0x20dc077881a84fb)) (q (w 0x15c02a883b1192 0xa9202ac1171066 0x15c02a85290a32 0x1e4425827f0502) (w 0x16ea02ac1171066 0x11dc26b407986f6 0x45e14f82fc81df 0xfc2152c48309a5))) (q (q (w 0xa7c5ca42e185a6 0xb961d883f485c7 0xf0e2818bc909fd 0xe3c18343e98bc2) (w 0x146622f83cc8843 0x59a2d5c4a30c9d 0x2b406247418376 0x1e6e47e82148e8f)) (q (w 0x3c00480130e69 0xb3c59b484790e2 0x21362fb83f307ea 0x147246ac1d30b3d) (w 0x9644a849158be6 0x102c2ff494d84aa 0x289632e8b20943f 0x6e4565c02f02cd)))) (q (q (q (w 0x17742808ae389fe 0x2c262ae894f0c62 0x2ce259bc65f1385 0x2de25a5c43d0c06) (w 0xe0c0074b798a56 0x23f41094b9586f2 0x6925ddc8d311b6 0x18d431881bf0442)) (q (w 0x1f1c23688728443 0x2b9a5e1c0a5015a 0x80a573c89f0012 0x4a45da4bc58122) (w 0x1dbe3b7820a9793 0x2d3e2fa83b1169d 0x25c6301823b12e1 0x18ca5eec2390c49))) (q (q (w 0x251a5f5c5dd049a 0x2acc337494788ba 0x6c43154bed8d72 0x7741af859c97df) (w 0x8e45f7820897e3 0x231a5f7c8e712aa 0x1fa5f9c0570566 0x143a07bc08301ee)) (q (w 0x2fd60a9814f0566 0xf725fbc5750a19 0x14406549439286 0x2fee3a2850c97f3) (w 0x4c38e4bfd8da6 0x2f3a38ec009001e 0x2a0a5ffc5ff0bb2 0xffc5e74a838be2)))))))) (q (q (q (q (q (q (q (w 0x53c10a4c018756 0x17844ba4c0382a2 0x301e2e183dc980b 0x161c604c5f31461) (w 0x2bbe577850c9817 0x30362b984770ca9 0xaa2607c6d10c85 0x11dc5234c11866a)) (q (w 0x180c24086409827 0x305e21e8904982b 0x32a60cc5f30ca5 0xd5c1684c1b8262) (w 0x1c7260fc51f183b 0x1c76404846b08b2 0x2b42610c40d179d 0x1fd4568c14d029e))) (q (q (w 0x85436986ad1842 0x2942611c151029e 0x1e5c2c489170e3a 0x4b409a8b8d0f9a) (w 0x17bc13d8a1f1002 0x201440781df024e 0x14bc29881850192 0x20240a5814f00ae)) (q (w 0x1fd20a5c529029a 0x1a44611814b1842 0x1b4c36a87af0d5a 0x85404d80a50462) (w 0x1c041cf820d0412 0x54c0a68151029e 0x25543fc87eb0bd2 0x54e09682a48297)))) (q (q (q (w 0x2d1203cc58d00f1 0x180c40b82a5881a 0x9f4407471d8a52 0x20042978531100a) (w 0x1fd42f68529143e 0x9f630188170e3a 0x1b4c3fa86ad15a1 0x5440a782150a7e)) (q (w 0x1a9a3cbc27d0e3b 0x1fd456887cd8de2 0x5440a78797054a 0x52c13e8603102e) (w 0x1b3c601414b8ff2 0xcbc27f414b8296 0x9f62c38b50829f 0x27143cbc9351805))) (q (q (w 0x52c404c7eb029a 0x24d620785fe8297 0x1faa528c43b157d 0x119c31a4a2b9456) (w 0x26c3cb82069843 0x176431a83cf0462 0x102c22f8a1f0baa 0x20243fc87eb029a)) (q (w 0x1eba611c14b1026 0x29431a87af88da 0x170c104820d0462 0x17b440b848107ba) (w 0x1fac0a681510baa 0x52c40988090ff2 0x2943d78b08829b 0x15c29880c7101e))))) (q (q (q (q (w 0x17fc20687f515a2 0x1ab434889af029a 0x1b3c36986d512aa 0x20243fc87eb1806) (w 0x52c4098c231002 0x5361e48b848297 0x1aa20a8c5df07a5 0x26b460146a9927a)) (q (w 0x20143fa8bf50e92 0x52c29485350a7e 0x1ebe2c78a928297 0x9f23f5c34f09dd) (w 0x14ec464427d8a6e 0x2324294871c8feb 0x23220a5c14b0ffa 0x10f4384471d8a7e))) (q (q (w 0x52c51587f88ffb 0xd442d0414b8f2e 0xaa23cbc5b70b7a 0x118c54047f9805e) (w 0x36430c85e49003 0x1b02402c9e10456 0xa1427946f18de2 0x1bf614286fc89e7)) (q (w 0x2efa142c2850dfd 0xeac18146ff8676 0xb8e1ff82e28607 0x2c2a1ffc4090ee5) (w 0x17bc0e747738be6 0x20261d58be0839f 0x194a407c32d17c5 0x17bc5d348138bda)))) (q (q (q (w 0x28ae0058b76902f 0x25c2540c60d155d 0x197460a49718bd2 0x1de62f38778955f) (w 0x20f22adc5430ab5 0x123c1a3483d8266 0xe74185839a868f 0x14842eb85248737)) (q (w 0x148632e8970873b 0xd1a292c53b1611 0x10ec184434786ce 0x4c56a49718862) (w 0x2b560fc8be495a3 0x1bf2585c1f90f99 0x72c10d86b514be 0x188445a86410366))) (q (q (w 0x1c0437c878f0dba 0x22e438989af11ce 0x179c02a82010112 0x2bf2044c14b0742) (w 0x188445a81b30436 0x26bc473878f0dba 0x33a37cc14b0e26 0x15ec37b841901d6)) (q (w 0x964342874b0ab2 0x22d432081b30436 0x1e3c34b86dd0c42 0x26bc38a86f911ce) (w 0x15404488b90e26 0xa444bf83a10bce 0xa143b340898296 0x189404483be819f)))))) (q (q (q (q (q (w 0x179c5c187770e0a 0x2e0c38240898742 0xe842f380890776 0x3ae52983ba8113) (w 0x18e220cc14b16fd 0x234c3cd46f9866a 0x2874063497f91b6 0x1fe250ec0570566)) (q (w 0x2dde2808afd8666 0x23ce06288f31171 0x174431289ed1419 0x8424f6c5e70b96) (w 0x143210ec21b043a 0xacc28549ff93fe 0x2e0e3068c1896ff 0x125e3598727092d))) (q (q (w 0xeea359c2b307bd 0x19c420c8309086e 0x80410a47278296 0x58e0d48162977f) (w 0x2f8624484831109 0x2f843ed84810fd1 0x124412d83b497c3 0xddc1b9886297c7)) (q (w 0x1fae3f584e897eb 0x300e1c4846509d5 0x296a60ac3fd0a31 0x6b42ad4a5b84ce) (w 0x291a60cc5a70b5a 0x12341ee4925924a 0x1ba637482bc891b 0x22611c1fb1199)))) (q (q (q (w 0xf4a612c38b06fe 0xc8c2694c278bc2 0x52c52f432389ae 0x1b2e0a586ca94bf) (w 0x2332c14b0cc9 0x52c41a40018296 0x19c60a58670906b 0x19ba335c14b0cd5)) (q (w 0x52c35c466f8296 0xef60a583bc8d73 0x1a1235ac14b0d69 0x52c0c846858296) (w 0x1fbe0a587ee8323 0x1af24a8c14b12a1 0x52c55246bd8296 0x2760a5809c954b))) (q (q (w 0x2e3a12ec14b04b9 0x52c4a64b8f8296 0x1dbe0a5876e929b 0x12f20a5c14b17d9) (w 0xd8c2de4bed8836 0x30ae1b289509853 0x1a92616c2b70a1d 0x17b44c446a58cde)) (q (w 0x30c61b885ac985f 0x30ce2f685ef1135 0x1da261ac0a711e5 0x222c0098009001e) (w 0x30e63388308986f 0x143261dc14304f5 0x26b44b182150b9e 0x303e60789a8987b))))) (q (q (q (q (w 0x16060ba858104b2 0x28c237cc3330df1 0x2943dd47af8f5e 0x6fc0814c3f815a) (w 0x1c842264c418382 0x6dc13d4c438d0e 0xa4461c41bf837e 0xf5401082fe988b)) (q (w 0x178c11742ff8542 0x154431945e38bba 0x1fe42804c478a96 0x312e0b4851e9893) (w 0x1472626c5330a3d 0x1534627c51f008a 0x1b9c15e4c518a9e 0x99c25e42bd8df6))) (q (q (w 0xc6c18b88a7164a 0x314e0b889a88dcf 0x23ba62ac171042d 0x14fc28048ef8c06) (w 0x61c51e815d10c2 0x140262bc54f0a96 0x14ec62cc4ff1596 0x316e2a7854b0332)) (q (w 0x31a62ec12b0191 0x1a4c0634c5f815a 0x249c1d582e098c3 0x155c4a842e18be2) (w 0x7e43e68c5698c7 0x77c296882b02e2 0x2dfa62bcc5b113e 0x17b43284c5b8b9e)))) (q (q (q (w 0x319e0b8818a98cb 0x2f22499c933115d 0x197c61b4c698d22 0x315c29a889498d7) (w 0x31be0a484ee98db 0x31b428f8c511369 0x22542f7854f0a9a 0x15c53e4c5198ae)) (q (w 0x1ba633886e894fb 0x315e2a585510c61 0x153c2a5819918b1 0x1bf637e870098db) (w 0x26fa638c2ab1399 0x23c1444c738082 0x2a9c1ef408f805a 0x101420782d0954f))) (q (q (w 0x30561d58c1498eb 0x31de22f83ab1759 0x15342a885f50b55 0x315e62b88a28b57) (w 0x315a63cc66b1629 0xe5a62bc42f087a 0xbe618b831105f2 0x36a63dc0570319)) (q (w 0x10bc08140db808a 0x15e44a84c7d824e 0x32060ae820698ff 0x2972641c12d1625) (w 0x17345bf4a5d82e2 0x1e2c38a8743115e 0x2492642c481155e 0x133a492c489025a))))))) (q (q (q (q (q (q (w 0x32261b88c878902 0x1dea520ca410d11 0x323647c8c8b91fa 0x2dfa4c0c981148d) (w 0x26043c585cd0e86 0x2dfe1598575148e 0x227e636853b113d 0xbe404182ef00b9)) (q (w 0xf4403b83f700d2 0x2c04a847301f6 0x8ac1018bc5000a 0x22cc43883ab0bca) (w 0x66444586e7025a 0xc5c18881a3033e 0x17f4628854f0636 0x227c2d18b2508ee))) (q (q (w 0x99c3f1882b04e6 0x19441378c471146 0x154463685f9114e 0x236443040698a9a) (w 0x21fc29a853f112a 0x11dc03481998b56 0x31b42fc88a7164a 0x29433389c280d3)) (q (w 0x93421787c50266 0x152c2a88c470c62 0x218402b882b113e 0x23ba0cfcc6d0a7e) (w 0x28aa17ccc530da2 0x1c22188c203012a 0x21c462b80ad0462 0x9ec18885e50756)))) (q (q (q (w 0x1f1409d82f904a2 0x2c144b6887f0fc6 0x67c4518603190a 0x31442a781a30aa2) (w 0x7e42fc85fd0a52 0x15d429f88611056 0x22540b88069113e 0x2c720cfcc6d0a6a)) (q (w 0x233c36081a391b6 0x18c4118845f10e2 0x7e42a58551188e 0x2c3428843119056) (w 0x1c2218dc2b3042a 0x13a4438842f015a 0xc6c43f84a505c2 0x1f8c0a0827b0462))) (q (q (w 0x228c17c825104b6 0x5c40cf888b0622 0x14fc44a88610aea 0xc5c41581f90a6a) (w 0x31b42fe852918a2 0xb4a034c89f00d2 0x14d4636419f807e 0x19840cc888a85f3)) (q (w 0x11dc1378c471146 0x15444538b250ca2 0x1a463685f90a9a 0xc4444a4199913e) (w 0x196c44588a305f2 0x227c03481990cbe 0x666015816680d3 0xf8217cc2310415))))) (q (q (q (q (w 0x27c61c43118902 0xc6e0fd8208862f 0x152e242857f0c81 0x118425283fd09cd) (w 0x1536342874a89cf 0x19aa2a7c05705d5 0x257a2a8c6b502de 0x15fe26984d70866)) (q (w 0x16ae30382350c45 0x169a373c603148d 0x2f2a0d6c5ad035a 0x2cc4ed474b88ce) (w 0x1f8e2e3850c8f8b 0x1432415c575148e 0xaa2430c1c70396 0x10f43124871804a))) (q (q (w 0x222e1b884ce90ff 0x63244ac049018d 0x99c5c1489f80a2 0x229e30086409147) (w 0x1f724e1c5a71139 0x62a4edc13b028e 0x267a0b1c18902c6 0x31c1a1801b05ba)) (q (w 0x35c08d42dd87be 0x22e420a82dc933f 0xe841df83c1064e 0x9040c886da85bb) (w 0x2ba412486de8323 0x157429e85bc8483 0x15242a387668db7 0x7e40af88ec95d3)))) (q (q (q (w 0x161c27a891491db 0x1bdc27949158a66 0x78c0f086b4964b 0xc6e11a831a9707) (w 0xefc1e083270831 0x311e3178504978b 0x253c1188c81153d 0x9c3a04c518aba)) (q (w 0x57c11b82068e83 0x5c431e80ce98af 0x3132067c2150426 0x18f62f984f50b0e) (w 0x13fa626c1710a21 0x15ac0b34c6d8a66 0x31b627a8c6c9903 0x32164138913105a))) (q (q (w 0x69245fc069117d 0x1a44a541a580d2 0x245e03489169297 0x2642123c069048d) (w 0x1a4121499180d2 0x145e03485168487 0x2a82549c0691525 0x1a40044aa180d2)) (q (w 0x1aee03486ba8013 0x3a42ac06910a9 0x1a4009400f80d2 0x1e1e03487868027) (w 0x2a22227c069089d 0x1a45794a8980d2 0x2c8e0348b2295e7 0xb125b5c06916d5)))))) (q (q (q (q (q (w 0x1a411042c580d2 0xde03480368443 0x2e520e1c0690385 0x1a46124b9580d2) (w 0x2b460348ad0984b 0x1d9a034c0690f5d 0x228c413476783fe 0x1d9a3d7c7d11062)) (q (w 0x243b547678c0e 0x8fe342823e9147 0x25344a88253092d 0x1a160098738892f) (w 0x24009800f0ec1 0x324609d87c6991f 0x1e52649c5dd0c9d 0x16ea3cac13f0276))) (q (q (w 0x5043d64c958ae6 0x22fa64bc9db0f7e 0x3c4514c998ac2 0x9ac0d24c9b8026) (w 0x327e05687d0993b 0x1a12650c5cb0411 0x2092342c009001e 0x32843124ca3815a)) (q (w 0x19545f881229943 0x2a840d285f304d2 0x109e1358426994b 0x3292653c0ad1059) (w 0x35c0d24427884e 0x91c08180fd00c6 0x28c41ad84bc994b 0x163c2dd4ca990a2)))) (q (q (q (w 0x4c00780149957 0x6e431c4cad8012 0x32c621f87ca995f 0x48a659c5790b59) (w 0xa4c6224cb584a2 0x2840558670988b 0x32e62be8642996f 0x32ee24f84a91935)) (q (w 0x9ea0d8c1b10411 0x307c2914cbd9646 0x32fe4ea851e983f 0x482660c9af1171) (w 0x1e3c4154cc397e2 0x331638b89af0e8a 0x19045dccbb9104d 0x162c28f4cc7948e))) (q (q (w 0x2e4e5c983de9993 0x20322dcc5910b71 0x26bc16e4ccb8922 0x1b3c36a89370d22) (w 0xd1c1568b9c999b 0x333e2b581a4973b 0x1c6a668c1d30739 0xb46084c6198c2)) (q (w 0x26e2016c5030a02 0x26e623f83690572 0x30462f3843d1451 0x318a669c12d1241) (w 0x11940094c638aaa 0x99c4094cd588aa 0x334a66cc7d119af 0x9343d94cd38906))))) (q (q (q (q (w 0x33760e4864299b7 0x2a8266fc2a91321 0x17cc4c44b0f961e 0x196c4314ce18b26) (w 0x196c4464ce390ca 0x120c66c4ce5911e 0x1e1c4514cd988ee 0x1e1e232845519aa)) (q (w 0x84a086c0cd0219 0x1c5c4d6874518b6 0x9442b986b30e36 0x228e2f68b971312) (w 0x316e22984631935 0x1d72673c5730739 0x258416e49319262 0x1b0436488d30d22))) (q (q (w 0x140a674c8cf05bb 0x1b0c0624ceb8bae 0x33be0b4821499db 0x16b2678c94d0c85) (w 0x2542679c36303be 0x97267ac447086e 0x240410a8cf7838e 0x15362a6855899f3)) (q (w 0x28ce1b88a33115d 0x169c67dc28f170d 0xd2e2e3834a99fb 0x33fe09a837709b1) (w 0x27ca680ca4f110d 0x24e426749f384d2 0xe242774939877e 0x341611888ce9a07)))) (q (q (q (w 0x2e92683c3850b79 0x278c3874ba5881e 0x12ae2558ac493c7 0x2b1605685eb19d1) (w 0x30e2614c5531851 0x339a61cc2bb0572 0x1dd445c4ce78556 0x33a616885268eeb)) (q (w 0x17cc2ca826b1461 0x342612889c684d7 0x86c0c8c1af0321 0x10fc0998a289a17) (w 0x34e069810e9a1b 0x169a087c9d51719 0xd2c1ed4d0f8eb2 0xd2e2ba82b31302))) (q (q (w 0x2d8a4c0c6890189 0x135a5b1c22b01aa 0x229a502c5a7140a 0x8c40d7863514be) (w 0x19f43c788cf138a 0x10c421d871b135e 0xf742668255085e 0x12044798775123a)) (q (w 0x7e405685eb0742 0x18d433e8d04914f 0x24741ee842f0e36 0x297e05685eb0742) (w 0x2bfe3c78aff039d 0xf72476c16111d9 0x93461049dd93ba 0x165c4f8851e9a0b)))))))))) (q (q (w 0x5a41558a229a23 0x13aa689c51f0a3a 0x345e1aa8d15869a 0x59c5b1802701f5) (w 0x13fc281862d0ad6 0x2f4c45f4b6388b6 0x246a68dc6531a33 0x16543284d1d849a)) (q (w 0x1f043d88a93117e 0x347e306824b049a 0x1834328835b10a1 0x11dc4998c4c9a43) (w 0x183432888510ae6 0x96c66549338566 0x307660e8b329997 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,7674638256168252850309),(22,8560307180278673342613),(27,127008761372873),(42,67),(45,1616854395143135302),(47,6936768500364279586829),(52,77078356160951919157158050),(58,131401304367238),(60,9408924972659309617328),(68,2596462903820825592755167729197129),(69,15827675737901775355923),(71,7342691439533838475398),(75,9076798002144061571207),(78,20605184100368234123130393486312914948),(103,1022661794320878145873145118770),(105,47525620721578902731620967330032533518),(109,9076770979996205637767),(110,12581201908815595192340),(111,14093884498193834295327),(112,60450460408816211336028227),(114,7379269648765816537155),(117,2353017033360195295243216618029064),(119,12987512200983682351136),(123,62870636581021727692275848),(133,12655015937497543360562),(134,10552235719785313468447),(135,9372026980361970237537),(136,1892568),(138,16175128792),(139,8560262144832692625606),(165,6287809440369762403201131292540932),(166,1062976520485282005),(167,1044959372391325892),(168,1130524467044843668),(169,12987084341976316436511),(177,89471284018424556405456900),(179,11544076420),(185,13208337187768711561223),(189,9076870068535266394238),(200,37480611392548597034950684),(204,11544076437),(207,1035941177416278159),(209,27716804658),(210,102266259734690),(214,111225898279995991730552877),(216,93091568245876895357747245),(223,130304879992992),(225,15503909065),(231,1071984270166999137),(234,11474397264393022095380),(246,72845455265533977341075596),(251,9076770979996205965462),(257,12483715218),(259,1387141674136010772),(263,16576921686),(268,238050911698982),(270,170428396429350),(272,9335178522162974015650),(274,972894631594926228),(276,188022797295683),(277,1466523),(278,170432825565215),(287,32038784983802034472189980),(288,631423777865780787002555490461),(289,103915527094429),(291,1139514621251829917),(295,67102393472023290916814995),(302,38085074311364760144543774),(309,1148557008703971487),(318,140203907670242),(322,27381252195),(323,887298196832829572),(324,896305396087570564),(325,950348591616016516),(326,124804368744580),(330,1459208065542299652),(331,1459212463857246212),(334,2596435660676447550407540109213716),(338,140203303542985),(340,954875284611965060),(350,2150187984958800258232302042628102),(354,65894390187793823386845316),(360,963883583378350214),(361,1035941177416278150),(362,1035945575462789254),(363,1035950524204638342),(366,93393799687284599323901972),(368,69521425955105635894411464),(369,120960709206217),(370,9076798003793396162710),(380,11364045593509888409620),(383,66498890031625530464845957),(385,122060220833942),(388,15053020595190753755202),(390,923326993851793540),(392,1540300898059345990),(393,932334193106534532),(395,2150158270771006118239077111218180),(396,986377388634980484),(397,11363757363134139375652),(398,119860593524899),(401,12987084341976450572320),(419,124826313813712612855767113),(420,1531274456545656852),(421,2596462900193384091658122819158089),(461,1080987069898621072),(462,1071984270166769830),(474,115465033922674081118478398),(475,981902380739747986),(478,1842030525603495980),(481,127558517031044),(482,129359785628248726321930260),(497,1013431976714698909),(500,127557510398084),(502,170432825442335),(503,106390084321065885143474208),(505,999917878962077846),(508,1013428127551529110),(511,1085491219550249096),(522,12544308439912179998740),(524,22972247214609227875139588),(528,72846340934460285912645768),(531,631421963775849894883164938390),(551,626470506219228777598032273553),(569,623989487689483388551901184148),(582,1540281106178916383),(587,17614218290707897049534109230584676396),(588,2555846082063747991168796903096350),(597,9408852908468805558429),(605,5152286701149998147341654684778638),(607,9076798003793396162695),(622,77078245480485829981446353),(627,68010010412655666762342557),(633,27112816739),(649,8191327264457945768071),(650,1080995317846433966),(651,68009604521225754697244822),(652,9335065929974743187652),(653,1044959372122824868),(656,14020097521897922011165),(658,16980517084),(677,115457138711704185628008527),(678,33853944816841031409844268),(679,1477237857751474244),(680,262463237744553761985037221892),(684,1639371844329504812),(685,37480722203628425615786028),(695,18790744081),(696,1135039063399170220),(703,67797767510161628064445292594118279200),(704,4722938507099443208239),(705,13503521126143398363182),(706,13503584176538181550126),(717,1144046262788341934),(718,1080995317645164718),(719,1144046262788145326),(720,1144045712428351662),(725,114852675792886373586264117),(732,8892393607403165581487),(745,15790962430028167135282),(753,1022421581635739802),(772,14093889002891899527230),(773,14093889002892771704891),(780,1144052860663316666),(795,8117414155483744403489),(798,140203907670182),(810,140203706269886),(811,108313439240333),(818,1751936540138848260),(819,194065949949960),(820,15237379927543069704211),(821,1787965337157812228),(822,4722929479555867885597),(823,1823994134176776196),(824,1842008532686258180),(825,14130782474546442895440),(826,10367592616121956859924),(827,972894631594008597),(828,2793753),(829,1044959372659425413),(830,3547445),(831,4868332964281059952614886513688712),(832,3481873),(833,15384953880132746117139),(834,1135026966690889852),(835,14352044320389790793794),(838,2892057),(840,3514649),(841,3547417),(843,3318043),(844,3416349),(845,8302007727800557535380),(846,3514655),(847,1139548160316375237),(849,3252517),(850,1319590975911280644),(852,10957888426480662511636),(853,3449129),(854,3481897),(855,38689205310393581574455304),(856,3547433),(857,1540287703248683081),(858,1783483730447679532),(859,1720445434923409502),(860,1819512527466643500),(861,9335043396581027332258),(862,33853833920188962826453008),(865,2531609),(866,2587194079559432348640657054848943765288534036),(869,262474420603587145679784525828),(870,2548009),(872,3137847),(875,314474553079782138636379930655),(876,103365905481791),(877,1139543210836172976),(878,14020102025498824892508),(879,77078097884006443725979810),(881,3252549),(883,115457138711705835566587998),(884,252563344724350999821138575364),(887,3023177),(888,20737048614),(889,2941257),(891,14942340130748496445506),(892,139101979844796),(893,14610298737421724516418),(894,126045163959122549906489394),(895,138554573168781),(896,15385134060406556999730),(897,15938536382617843548210),(899,140203907547337),(900,38690238328064459967733780),(902,20804182054),(904,66497856775239681491239059),(906,3449175),(908,62870636653085369849487502),(910,14430150857),(911,80273342496875),(914,1477237857751474246),(915,31058303747765227422242107913627348262702691696644),(916,900800198816596040),(921,3514721),(922,954843394345042004),(924,1134987379439861884),(925,1143994578694602878),(926,1080944183911415920),(927,841834288699143239014478413833),(928,1351821),(929,3449191),(930,3481959),(931,153937332576288),(933,139104060448925),(934,277331515939624790701357154348),(938,963850593599782998),(939,15053047628335000698926),(943,3481969),(944,1035908187637710950),(947,15237573618615762698299),(948,1008886589873487968),(949,80273342496820),(950,309519165997544756919897989124),(951,419247152002633912475140212974032112369668),(952,9335065929974743187604),(953,1148550411634589793),(954,423386199433396274),(956,126035239624308497769332796),(957,25703202866),(962,2596462902913799249707862003007568),(963,77077323039690005949947956),(970,88521356574736),(971,76775681939149551442460846),(973,1540401503171960870),(983,9335052369690387447838),(987,1035937871297044532),(994,990910679572783237),(998,19931742246),(1002,711649014467035166),(1009,13208422760010325221414),(1013,1013430876934627488),(1015,119998505593084561551015940),(1017,1080990362929848372),(1018,16174997717),(1020,954875284611965093),(1022,38690238350582458104586260),(1024,9335065929974206136480),(1026,628949711360424914527039234203),(1028,1148536116775346326),(1030,4722938491705206939710),(1031,1139529467276435661),(1033,140204511576254),(1035,137454457340082),(1038,38689795678274732819775505),(1045,7748766872353378643851472991404070),(1050,262468981064678267941168398340),(1052,99136086640987943144554504),(1054,38689906309189132674957341),(1056,414377899525931028),(1058,3394583752916426981384),(1059,981901280825409620),(1060,436895897662758920),(1062,69823657410009289765077124),(1064,1148557009710989502),(1066,102266460979345),(1072,13208337187768711503919),(1080,954875284611965065),(1087,940873120095352198417036779580),(1093,106390195001530327535157321),(1098,18790645767),(1103,1333122667527831569),(1105,631425892784457365212828942409),(1107,626436047073641359757736951861),(1111,12618036868861838114889),(1112,38689205319407377898962952),(1113,38690238350587407584632864),(1114,14093889002893778599998),(1115,14093889002893778599967),(1116,188022797295701),(1117,6383316631413488566420),(1118,7708157487304587255850384449249348),(1119,140200551743650),(1120,14093889002891698135102),(1121,154487692648518),(1122,423386198426517512),(1123,436896997308620808),(1124,15571017941),(1125,1540284404713701407),(1126,11363716813695129919538),(1127,169330495422517),(1128,9408812373322977894598),(1129,3383639),(1130,1144046262788145329),(1131,180875971715142),(1132,56631157776457),(1133,3383607),(1134,2547993),(1135,18858098738),(1136,34088417493012),(1137,46733405364256),(1138,1135039063399170237),(1139,3416445),(1140,3121505),(1141,2596457951153752788647355769126992),(1142,6287861445940965769256792995545094),(1143,115457138711705835566587966),(1144,140203706269907),(1145,423386199433150484),(1146,3468379744109852885009),(1147,1589841045729558590),(1148,1544805049455853630),(1149,1013432525395492894),(1150,188022797295667),(1151,76472860116369144171618452),(1152,20804255797),(1153,140204713017564),(1154,12544308438262644121620),(1155,9408839395470833500310),(1156,3383679),(1157,3121521),(1158,21270183535851543029125133690326450256),(1159,11363716799950764785693),(1160,1062970466795225140),(1161,130300450308148),(1162,140203907670214),(1163,105014904504479),(1164,119302649348148),(1165,140204712886460),(1166,4280068014048962846740),(1167,12950091770787864870978),(1168,38689205319407381590458400),(1169,3137889),(1170,316951037953344632224855228447),(1171,122060220833927),(1172,111229919670204060412805168),(1173,4990047236500344324700459673108615),(1174,15503917257),(1175,1008925070632681544),(1176,3023157),(1177,5172640920947002498004343843340361),(1178,135255501316297),(1179,3416405),(1180,2596435660676447550407540109606932),(1181,8560262144832222838920),(1182,15385107004170954899476),(1183,3449173),(1184,3468267136524231106586),(1185,115465033922674082192277591),(1186,9335025395928627650708),(1187,8302007727800893153481),(1188,140204713017532),(1189,8302007725051375820960),(1190,314468809833471633322033012780),(1191,139104395952316),(1192,262470492037476332793191841836),(1193,1013431976714764445),(1194,3416373),(1195,15571099863),(1196,10367592619970448998420),(1197,8892344075504718635209),(1198,25692699239112873404039188),(1199,123314603042287727034376258),(1200,3514709),(1201,3383655),(1202,2695479),(1203,9261373529272213880982),(1204,940873120095352198416701169733),(1205,3121461),(1206,38690238463179045388828701),(1207,93394242494730004807254076),(1208,123314344747336099095494722),(1209,2531625),(1210,1044959372659728548),(1211,135255501217993),(1212,11363716812595618291732),(1213,15571149016),(1214,2271904730338006202848682145497134),(1215,227055460081702),(1216,27649114132),(1217,3449161),(1218,2892105),(1219,2596405950115504647231149126713352),(1220,1148557009711120606),(1221,4686035998005317124127),(1222,1261025489796005893),(1223,106390194929469434357874719),(1224,9298240004618700030148),(1225,3023129),(1226,1661885440325894180),(1227,2596457951153752811165353905881165),(1228,126035239624324992524320828),(1229,106692426510490925729022012),(1230,2596457951153752739105010149195808),(1231,57430876234641815261855886),(1232,12618144956902162448454),(1233,2793801),(1234,1139538264241840324),(1235,76473118397805573973508228),(1236,170428463489062),(1237,5152341178370962201361577613508743),(1238,3547447),(1239,3514711),(1240,2810167),(1241,9335160511064878760114),(1242,11879637126),(1243,1148555905367113890),(1244,38689795655752885721489440),(1245,66499000599473590939918484),(1246,1387155418031472676),(1247,11678310534),(1248,13356089511),(1249,911196409186078698285703168080),(1250,169330495365156),(1251,104465417109565),(1252,2596457951153752739106110466129952),(1253,1085498367650955437),(1254,12101573072442572193800),(1255,22079078408),(1256,572003885477265439),(1257,127558517104804),(1258,1144046262788087982),(1259,10469679125),(1260,170980367065158),(1261,88521222914078),(1262,423386199231971366),(1263,423386198426689574),(1264,1108009767241474203),(1265,187468880183304),(1266,3121433),(1267,3514697),(1268,2695465),(1269,2596457951153752716569416604745736),(1270,316950432383504056055540981780),(1271,4706078626515626063939712315990036),(1272,103365838430368),(1273,77077212197062438848536726),(1274,75566940541927564233556102),(1275,129757942939685),(1276,16510550217),(1277,1477242806694649926),(1278,1139538264241578148),(1279,108210298332288151586324518),(1280,316950433490412300864011780116),(1281,124524082349799007863873556),(1282,2596428236965737314757292803620896),(1283,3481929),(1284,2695449),(1285,169876694138888),(1286,12544348966810663755796),(1287,180871810416648),(1288,572010484694687775),(1289,900799097895395409),(1290,940873120095352198418110259245),(1291,18858000422),(1292,139104999932065),(1293,163279624372232),(1294,463918595878494228),(1295,135255501316309),(1296,391859901523296276),(1297,391858252256002086),(1298,106390158162085375644442656),(1299,1661885440325894152),(1300,4280059003001081430036),(1301,8486475169636828758163),(1302,12544673243026936209490),(1303,972895731307806868),(1304,1148557009711120574),(1305,2596428234849711257023324615229513),(1306,316951037953344634974104174639),(1307,1085498367650930864),(1308,4169292949821986177044),(1309,8523404687681584226503),(1310,1333127617007976486),(1311,13208364209916567248966),(1312,10367565622565296332870),(1313,1531292598621872157),(1314,62870636662092569238446216),(1315,115457138711704186299146334),(1316,20804255763),(1317,314474553079809160784370073648),(1318,3137895),(1319,15503769766),(1320,106390195001530326931054624),(1321,12581147876616525348872),(1322,9076811514592278274246),(1323,13422952457),(1324,31435023117833409923285000),(1325,1148555360443572383),(1326,4685981958110806974537),(1327,9335178452886761414709),(1328,12544308441011691626564),(1329,9076843046387409543207),(1330,124524082295756912652320816),(1331,9076843046387410083975),(1332,9335065929974206242976),(1333,8302007728900270194847),(1334,8302021240249377882269),(1335,14093884489946221756467),(1336,1878054376632254493),(1337,66497856896837421320347796),(1338,139105000104124),(1339,8855473099851636269140),(1340,8855401035659521876039),(1341,1148553160883462334),(1342,1477288986652835913),(1343,12101573076290862874641),(1344,140204712763580),(1345,15571017929),(1346,62871559003799854343397511),(1347,911162559226249511320073068592),(1348,9408947495607328972962),(1349,1135039057157390385),(1350,1080990364070625329),(1351,1080980468465827889),(1352,1080973871395962929),(1353,139100905914530),(1354,12544348966810663952413),(1355,1108016365787996358),(1356,16510673112),(1357,106390195064580722116526109),(1358,138004548583588),(1359,1139540462862368932),(1360,77078097798411661318832287),(1361,140204712845471),(1362,1788082989398769696),(1363,1540401502702059582),(1364,4280059002999739252756),(1365,130305886560388),(1366,14093889002892771991583),(1367,14093884498193632993367),(1368,84931208287543697500405808),(1369,20804157447),(1370,1144034165945630846),(1371,62871559003799854209179781),(1372,111229919737759704493654096),(1373,1148521270884950173),(1374,53199119357155448965939336),(1375,106390195001530327400816672),(1376,18790744071),(1377,18791079968),(1378,3911101603527680032821),(1379,106390195055573522459525152),(1380,114852675792886372512530491),(1381,13221855397),(1382,76773726314028768258408464),(1383,12101951378659562012680),(1384,981897982156251301),(1385,99135754568059523376398344),(1386,29058572326),(1387,153936527097876),(1388,12101532540045925842961),(1389,170427658051593),(1390,1914087019458641928),(1391,14610325770565971460142),(1392,115457138711704185225207870),(1393,1062977070576410789),(1394,72845418376549429549342860),(1395,1080983771162443888),(1396,1860050424959746098),(1397,981902380337037398),(1398,2596405950115504701278193147478024),(1399,2596462899286689726949350430982182),(1400,3837283095438514454536),(1401,9408947495606255190178),(1402,140203706269855),(1403,1333122671218819080),(1404,1085471976418697361),(1405,12987503176741796053024),(1406,995412079304810661),(1407,8681445784364947945493707780530270),(1408,571978045544718344),(1409,1400689311489990687),(1410,572025878662660127),(1411,139104395690171),(1412,139104396050652),(1413,19931766822),(1414,2941239),(1415,77078097884006442517938335),(1416,122408425186410819356295234),(1417,34087410860040),(1418,119688342092277903713206338),(1419,8228216247351033626654),(1420,120960709206164),(1421,11363865449525263376434),(1422,20804591666),(1423,8855446076609772716231),(1424,106390195055573523063545888),(1425,132503634845858),(1426,32040297801484556246286402),(1427,10367646683509694267424),(1428,38689205319400780829196296),(1429,67797767510158001028691496528966598688),(1430,66195625320336024197562508),(1431,153936527097873),(1432,5132058759699407531524040141357188),(1433,9076843046387410583686),(1434,77078245480486929828659406),(1435,106390158108042179981680672),(1436,316951037953331118127237005344),(1437,14093889002893778731102),(1438,7707632599821125209438413417865249),(1439,1148557009375371469),(1440,9408965509455546138830),(1441,84931761757427600584441948),(1442,17114661080),(1443,1144046262788169902),(1444,9076798002144061571143),(1445,316951038064011582569494257696),(1446,106390194929463386641268767),(1447,1148538315999994054),(1448,1148548762434330850),(1449,1076486768202145926),(1450,1076488417469587590),(1451,8892407134143825543328),(1452,12987084341976450695199),(1453,12987084341976450539537),(1454,8302034751047723458720),(1455,8302007724501753921695),(1456,2576175539736601708340871393149008),(1457,23112737947773913337196418102228645709849799401620),(1458,1130525566757953671),(1459,139105000104156),(1460,128453091209504457470115888),(1461,1148550411634221218),(1462,631424986976117399559463297158),(1463,1085495067505434800),(1464,188024743510103),(1465,911162558709718157058575302673),(1466,4990042280206309504225034221305990),(1467,71335183664448348588933317),(1468,13208377720165357969481),(1469,115457138711699237825658942),(1470,2596428236965589709276756016758816),(1471,2596462902913799231692913133674569),(1472,129757943226532),(1473,1783487581959700529),(1474,15839584452),(1475,15503753325),(1476,9076770979996407218326),(1477,140204712829085),(1478,15973802081),(1479,56826646987983072070380302455825514500),(1480,33249297426094277889024070),(1481,31435871780660140451610662),(1482,1013429776953188487),(1483,140204712902846),(1484,990910679573217481),(1485,1013430876733325513),(1486,2596462900193384019592831662891016),(1487,1139540463198052540),(1488,8892393620598513279152),(1489,38689205319407381858934816),(1490,1085491220154228896),(1491,1126035162276708530),(1492,15385134060406556999733),(1493,15571026135),(1494,990910679573217413),(1495,12987084341976316379165),(1496,68010268698602297154412704),(1497,990910679573143700),(1498,153935184920605),(1499,1531277205324726301),(1500,61029741240372),(1501,227055460081726),(1502,990910679572709523),(1503,20804059155),(1504,8117540287063193264261),(1505,9335133486711153532949),(1506,56494542790847540506626119759902588932),(1507,140201759989950),(1508,153935184912413),(1509,139104060407965),(1510,139104999932061),(1511,972894631594893460),(1512,1148550410023714975),(1513,17114833069),(1514,20805312562),(1515,139104060408019),(1516,1139528917520195732),(1517,1139534415078768788),(1518,940873120095352198416700973101),(1519,8302034751047723122833),(1520,1144031963700273247),(1521,14094852773763925860383),(1522,29058547750),(1523,20804591669),(1524,29058981941),(1525,139104060465309),(1526,8265145769249180598430),(1527,1032480683002443303964715139117),(1528,131957436235919),(1529,463924093772177439),(1530,1080973868241920017),(1531,108203546837467972772839462),(1532,153933775536145),(1533,15680227915793647288358),(1534,11474370266987869519910),(1535,1044953875101589652),(1536,118211795820692),(1537,8892344075503711551645),(1538,1044952225699930276),(1539,188024340856919),(1540,1148557009174192318),(1541,1148557009375518910),(1542,140200484135007),(1543,38690312250162487656620070),(1544,4612122914325990211604),(1545,115460643597584540124455015),(1546,1139534415213011140),(1547,102763306875732796166021140),(1548,500916914270852575423036879101699709042754),(1549,1261023839924658184),(1550,609138741206458775317889220742),(1551,609136625549358436973267959942),(1552,1139548159779242141),(1553,11363716813695129968693),(1554,1013429776952729733),(1555,1022438075987951764),(1556,1085495065357164625),(1557,17614238560735380151456110419145769004),(1558,108202698242201285311119367),(1559,140204713033950),(1560,911162558709727164257830248496),(1561,16576921702),(1562,423386199433150493),(1563,1008926177124515936),(1564,2150190460839210870385628521054212),(1565,855787295105851537),(1566,15976740414958695407654),(1567,116558701961237),(1568,8744747577974843482260),(1569,2150173130585465956269840052797468),(1570,2150158272886700121074969509773318),(1571,9335070436322008604836),(1572,71335183664443400249737413),(1573,9076870068535266394151),(1574,1612349146718330950),(1575,9076870068535266394247),(1576,93096623248316213114609684),(1577,170431215026229),(1578,20804591678),(1579,1387137825308385300),(1580,129757943185580),(1581,1139534415615606836),(1582,153933708402696),(1583,153937332576264),(1584,23018504200),(1585,2535581007852476998544656895000622),(1586,140204511707326),(1587,1333122671218917384),(1588,235848801181725),(1589,67707889606689053230489713),(1590,132506990731460),(1591,1013430876934635665),(1592,12101960390808229715976),(1593,11678310551),(1594,1013429226996031622),(1595,9335065929974877429893),(1596,2576128492272046993798198600974340),(1597,1333122669205651492),(1598,6936682918229545033761),(1599,18777597050402363529304283675741339692),(1600,139104127066244),(1601,436883251265789960),(1602,882773704202567732),(1603,106390195064580722184085584),(1604,871548477969117336475181703241),(1605,1725066680080195646),(1606,14130782491039117271102),(1607,1035947774888738918),(1608,1080952431926181916),(1609,1148553160883462366),(1610,1085495067505197167),(1611,88517128732700),(1612,1148550412036989090),(1613,119860593524788),(1614,9408699767386824523935),(1615,86867123093525),(1616,7708078259142072991503992664530980),(1617,123151745458197),(1618,5131994375935408803559223275454609),(1619,131948912222229),(1620,631425893670441575936614187166),(1621,9408924972659376521391),(1622,981897982155915292),(1623,1139540462862180517),(1624,9371648620262064889941),(1625,911162558709700142109169156143),(1626,8191075032088662097983),(1627,1842018981268070406),(1628,115457138711704186298810415),(1629,1013432525396369460),(1630,8892186430823780860064),(1631,5152341178370962201361576002699430),(1632,235851553103957),(1633,594283460661206683532781674650),(1634,849265557261980495376026419238),(1635,945824880326280694162204114996),(1636,74357830281905344559308966),(1637,576530577130954783),(1638,93998262597091913911255060),(1639,1139541010336301218),(1640,8560329690578685386918),(1641,4722803382616874172447),(1642,1013431426018943123),(1643,140204511576223),(1644,9408965430831403950132),(1645,139100904914972),(1646,115457138711704182876135463),(1647,623994323909315716578583052420),(1648,1148557008704356559),(1649,9298239987020003795016),(1650,9298240000214143328352),(1651,1044962118283944007),(1652,4990062091780815740251610734182534),(1653,135805256892580),(1654,20736901140),(1655,20805115954),(1656,519972726879294641108721792209863859257388),(1657,111228886940776205038501992),(1658,2535563671855448907461402672087084),(1659,38085074311364760010285086),(1660,767560909431238123600568746014),(1661,15503040581),(1662,911193689102998077268252295237),(1663,12987084350772745043985),(1664,1008915179323048032),(1665,8892344074404938490016),(1666,139104999973021),(1667,8892393620597171101872),(1668,96767761178685),(1669,37480611401557445557133340),(1670,4280081520999218257940),(1671,124524082295756912920952912),(1672,609136625549358433124172030112),(1673,609138438975003871652071751730),(1674,8302034753246746697888),(1675,1013430876330582176),(1676,140204712648866),(1677,9408979025753060130978),(1678,140204712886429),(1679,9408979023550210687004),(1680,1148557009710866622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569906,get4 s2569906 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569906 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120447984cd1239 0x15ba266c0ad0bd6 0x29bc109456f826a 0x162c549827b04a2) (w 0x7d41c985bb0ae6 0x1a4c3c7856f0f32 0x22e438d89af135a 0x29be29c84810fda)) (q (w 0x177430089af15fd 0x2bfe2408a5f1172 0x16f2691c12d11e5 0x140417b8acb03e2) (w 0x349e27a8d2589fe 0x2bfa694c5390aba 0x14e45378d2b899a 0x29bc695882c94df))) (q (q (w 0x197c57f4a6f8a72 0x275446a8a4495ff 0x293c51d82f305ea 0x331c2e589dd02d2) (w 0x1e3c2b78799171a 0x1f4438d89af0d26 0x197c57f8ccb1172 0xe841dc8a6f0b46)) (q (w 0x17fc24084c10c76 0x15bc3cc42f38a72 0x1c6c0a1869305eb 0x49c61a88b90f66) (w 0x29be05688f2948b 0x12041798127148a 0x197c266882c85e7 0x31c0be89c495ff)))) (q (q (q (w 0x277438d86930cfa 0xe840fc8d2b9172 0x104454c4d2d815a 0x13041eb83b905e6) (w 0x93442a827a85e7 0x9443e087a5100e 0x49c09a88a70c22 0x15452f880d1a1a)) (q (w 0x12041d084cd11e6 0x2fe2266c0ad0bd6 0xe4c2de48a7826a 0x9ea52fc5ff0822) (w 0xbcc2664a99922e 0x7d41c98c9497f3 0x15bc2a087990a1a 0x236434485cf103e))) (q (q (w 0x1d140b8897f13ba 0xe8441388b90e2e 0x173c5fd8716992b 0x1fcc0b889dd1172) (w 0x120464a83a1104e 0xbce1798bf90e2f 0x2b42f58ccd1201 0x1a4c0be80c697f3)) (q (w 0xb744ee871b138a 0x17ac1d081f91172 0x318445c4c95815a 0x31c067868898c3) (w 0x27140af817d077a 0xb7412a8259042a 0xe840fc8bf9199a 0x24d2067c0ad0bd6))))) (q (q (q (q (w 0x33c64a49358a72 0x3182686c055019f 0x9fc6224d2f8922 0x34c620789f8988b) (w 0x9ea699cd0d104a 0x27c428f81d303b6 0x1d2c308856b034a 0x275c1268c21028e)) (q (w 0x34d629a84f50fda 0x10401e8cb5042d 0xaac5278b3302d2 0x50446d88d307be) (w 0x31c3e884770d12 0x14d427a8d2f18c2 0x34d41d0881f00ae 0x2974489874a996b))) (q (q (w 0x186c413881f13ae 0x209c50e881e94bb 0x209465a8a1d94ba 0xbcc68683a11a66) (w 0x14041258aca85e7 0x133252eca7509fe 0x2772266c2f30bde 0xe840b8891d0b8a)) (q (w 0xbcc2f787169a5f 0x4a447944cd899a 0x49c27647178922 0x34bc514837908ee) (w 0x30842178c5b13ae 0x308620783a10c6a 0x32ec5af8c5b09d1 0x32ee0a0840f14d2)))) (q (q (q (w 0x275c3d987170fa2 0x1dd2610cc21049a 0x17143bac49104b6 0x209c65d8c210fa2) (w 0x30841d08a1c9843 0xbcc2f785d5104a 0x348a179cd0d099a 0x57c12e44cd8906)) (q (w 0x84c56289c502d6 0x133466682dd042a 0x2b42f581f900aa 0x20c250ec2f3099b) (w 0x9344eb4c218c1a 0x116c6908c9a9a47 0x20c43f689d7117e 0x18d431983390ad6))) (q (q (w 0x326a691cd231842 0x22fc4288d210836 0x1fb4540891b17a6 0x33644794d2f9062) (w 0x1ecc4188c210266 0xbcc6918d2f049a 0x13344184a1d943a 0x28761798a1d0bda)) (q (w 0x293c08382ab1441 0x5c40b5889b04ba 0x854428815f02d2 0xb746668477138a) (w 0x2fe41288ac5192a 0x17ac17981f900aa 0x11dc61a425d815a 0x1f443d988510252)))))) (q (q (q (q (q (w 0x1fb452d8d05117e 0x20c45e9860d104a 0x97450e82f31443 0x7e4666821484bb) (w 0x20c4562c5eb14b7 0x5c468287cb014e 0x17b461988531122 0x2874179825d0baa)) (q (w 0xbce0568ac484bb 0x1b3c0638adb1389 0x2ba438086890d82 0x17ac2a3854903f2) (w 0x287641483a1015a 0x17ac5d4425d84ba 0x28ec46a4ac59052 0x2ea6476820c95b7))) (q (q (w 0x2d8a5e9c4811a59 0x16fc31a842f145a 0x332c6638c9f0c02 0x13d4694882d15fe) (w 0xee42ff84110742 0x24dc52284c107ae 0x22e44d7878f0e26 0x275c126809b0902)) (q (w 0x20b42278c9e945b 0x209c0b8852d07da 0x1fb44eb824d145a 0x1a4c2b78799135a) (w 0x104424088b90e36 0x13041eb83b90bfe 0x17145e24a2d8a52 0x60402689dd177e)))) (q (q (q (w 0x24dc5168c61112a 0x1c6c38989ad0d26 0xe842408bd31172 0x17fc20882d900aa) (w 0x14a426083d70772 0x159445f418184ba 0x13360c084cc945b 0x23cc0998d1f1a5d)) (q (w 0x20c43068cd91a46 0x244c0fa8a5e91e7 0x1e64479852d105a 0x22e438d86930ade) (w 0x1334418860d19b2 0x186c1eb83b90302 0x606260825d0a52 0x2094413840f1969))) (q (q (w 0x14a40c085ff1a1a 0x103c40f44cd84ba 0x15429780cf104a 0x14a40c085ff099a) (w 0x5fc4e244cd84ba 0x2b42f582f305ba 0x288412e805502ff 0x209a0c0c4cd0302)) (q (w 0x1542f78c33019e 0x20b44898a5c819f 0x14a430d852d02fe 0x33c02a85d70baa) (w 0x59a067c18104ba 0x2874067417f8372 0x6065168948819f 0x140a12ec1f90ee9))))) (q (q (q (q (w 0x16da16ec4ff1902 0x2dac2c38c0b145a 0x1336020852285e7 0x16f2479c5730b6d) (w 0x2c8c14d8ad106f6 0x177428084ff0c1e 0x28762ae8a75160e 0x20aa510c5951811)) (q (w 0x148a516c9631212 0x27c46684a45997e 0x92c45f8a2094bf 0x14f450e4a219526) (w 0x17045fe8214943b 0xe3c36d45c58b8a 0x2bfe48b8cbc8db7 0x4c004800f0e51))) (q (q (w 0x2c1e5838b2296c7 0x18d24d2c29b1349 0xc740d24bc588b6 0x18440e7858b0b12) (w 0x158c2b285dd0c1e 0x161c2c48ab48ac7 0x2ddc29d8d2697a7 0x14ec27a8b8512f6)) (q (w 0x17542eb8a5c96ef 0x349252ec53b0aba 0xc0b34bf98a76 0x31640da850097fb) (w 0x302e0b48ce69813 0x1fe2610c2691939 0x177427f85010df2 0x1fe629d855d14ea)))) (q (q (q (w 0x28c25c0c5331701 0x17bc49a4c358b3a 0x31863088cce926b 0x32562b4846f0c61) (w 0x327662986d116f5 0x323a64fc0031839 0x318431c4cb58962 0x30d2630c2470c6a)) (q (w 0x5544d34c359a42 0xaa416e49a7800e 0x27f265fc003197b 0x1412657c56b195e) (w 0x105c0684ccb8372 0xd1c2bd8a64882f 0xa3c16e4a6586ce 0x27a64f48838999f))) (q (q (w 0x692668c46718c1 0x15dc63f49f393e6 0x339e0af820898ff 0x26604c8429076d) (w 0x1cc03881dd19d1 0x1ce1fe8c7680e3 0x139a214c65b0dcd 0xa0c41a44e7827a)) (q (w 0x20d62f48bdc8dcf 0x1062246c3a70919 0x17ac611441984fe 0xb8620082e097bb) (w 0x3212611c65f1911 0xa043744c778c36 0x28562f48a148dd3 0x158a53fc53114fd))))))) (q (q (q (q (q (q (w 0x17a45f745638a6e 0x27b622489ec97df 0x318a15ec2810579 0xa0461c4c638a86) (w 0x30e62a28c7e8503 0x2d2a038c1d700e1 0x180c04441d78cba 0x249632f89248113)) (q (w 0x2dfa120c2670481 0x14ac1a54b4b8a56 0x2dfe1b38b9c8697 0x1c9a5cec65f198d) (w 0x196c47747278dce 0x1c5e053871691df 0x31a393c5e70e4d 0xcfc3744c7f80ae))) (q (q (w 0x32262ea85fe990b 0x2dec57782190f21 0x14bc44b42198aea 0x14fc4334aef8a62) (w 0x33a61288c52998f 0x143a686c16f0dd1 0x5841064b0d961a 0x348e2538b5c9a3f)) (q (w 0x2e4e5c985cf1445 0x13d429a859316a1 0x2ad42cb817a96a3 0x349e3068d049a4b) (w 0x13a2694c75f0da5 0x2e02697c453093e 0x18d2571c4f515c6 0x12745734d338bba)))) (q (q (q (w 0x215c50f885a9a6b 0x230e46180c49a6f 0x223269cc93510d5 0x2fe269dc873143e) (w 0x2fe627a81150aba 0x1574292814d0821 0x287c5bb414d822a 0x17bc2ae8525029a)) (q (w 0xaac567414d8a6a 0x2c41d78944959f 0x120424187ae96ef 0x25dc69c47af88ee) (w 0x31269ec5ef0a72 0x11b45e54d3f8d1a 0x3506510891a9797 0x2ca602b83711651))) (q (q (w 0x19ec6a1c02b07a9 0x7a435d467b854e 0x15c33346bb84f6 0x1ec423687349a8b) (w 0x351e0088007001a 0x35c07988550101 0x1bc267811b06c6 0x1e7c43b88470902)) (q (w 0x11b46a3846f08b6 0x40a079c0cf085e 0x211a030c0610166 0x20a6a3c45308c6) (w 0xd3e0378123069e 0x18d2498c9310b4d 0x11a465645638ac6 0x119c3dd4cad88ae))))) (q (q (q (q (w 0x8dc35c4d4988be 0x7ec1054d4b8466 0x25fc60589429a9b 0x2c43884c0b8622) (w 0x353e2f78a1e8e23 0x12ea6a8c37f108d 0x302a6a9c043007e 0x302e24088d31212)) (q (w 0x35564d687910c89 0xf742e183a91751 0x5bc02a848104aa 0x4425d4c1f9042a) (w 0x170c17c4d578816 0xd5c46a83df04f6 0x534527851f0556 0x1f640a084f50a6a))) (q (q (w 0xf5c31d8be31aae 0x255449a85ef019e 0x94448488d30d16 0x236c10a81691202) (w 0x351a6acc1f90d12 0x1fec43b8d411a42 0x24041288d591aae 0x17bc067868911b6)) (q (w 0x31fc29a8d369ab3 0x13042f780cf1ab2 0xc6674d37926a 0xd5c168853105ce) (w 0x293c69d851f0556 0x17bc27a8535029a 0x1adc5d44ccf85b2 0x31c44554d598902)))) (q (q (q (w 0x31c616c814d149e 0xf846adc2ab149d 0x35646388b9708ee 0x8541288169199e) (w 0x234c4848a071202 0x1a24347895511b6 0xf5c63f80570d16 0x25da638c1f9019e)) (q (w 0x34f442d4d5d8a72 0x357e2f78d5c9a7b 0x245c03581c100f9 0x1aec03082710e52) (w 0x9342368bcb0e22 0x1fdc52b87b90fae 0x293a388c0471abe 0x9440b4827b15b6))) (q (q (w 0x2b6e0fc8901042a 0x26b44d787911285 0x2e342b98adb0daa 0x14e4126897b089e) (w 0x215c3ec879f0f76 0x4cc09687110ff6 0x31c0628051024e 0x113e240863b019e)) (q (w 0x234c4848d591775 0x1a2c344895511b6 0x211a227c481089e 0x99c237845b1a42) (w 0x21dc3ec87bb1a82 0x4cc09687110ff6 0x17bc06380c5024e 0x115c2348b628e23)))))) (q (q (q (q (q (w 0x1fdc4338d411a42 0x211a56dc5ef1abe 0x13d44d28d598836 0x14e46a08d21172e) (w 0x2b6c3fd885710ee 0x1a2446d890104a2 0x31c469e844f0e22 0x113e69b85ef019e)) (q (w 0x13bc3f5880f1935 0x2f8c3e881411a5e 0x102c22f8d411062 0x1c463f680cf1042) (w 0x25fc1f081691ab5 0x242438888250f5e 0x207c63f868911a6 0x33c22788211abe))) (q (q (w 0x10245d9444f8a12 0x3c00982868e23 0x1ebe15382a3063a 0x250c3f7834515bd) (w 0xad44624adf87c2 0xdb453e4bb38096 0xe7c1d386fb07a6 0xa5a1b6c3dd0fde)) (q (w 0x72c4604a7d8dc2 0x2b7e56f894307ba 0xa220a5c15f0295 0xa641d783ad063a) (w 0xf3c16082c70542 0x14e42068305060e 0x299c0ab828a8543 0xbc42f083af0a46)))) (q (q (q (w 0xa841e783d5004a 0x962f78539081a 0x310448b86bb0cad 0x200c3ee8c970206) (w 0xdb2150c7bf049a 0x96c5dd88f90dd6 0x177c1e982a10922 0x2dfc1268bcb0c6a)) (q (w 0x2a404d80570a62 0x1efc236888900aa 0x223469e844f014a 0x632163cd57019e) (w 0x26b412a88ed1706 0xdb4335871b11f2 0x14d4605418d856a 0x1bac0c689fa85e3))) (q (q (w 0x2dfc24080550d4e 0x1f0c17880570a62 0xc1e178872a831b 0x6360c6842f1846) (w 0x135c06085311071 0xa3c17886eb0e56 0x93431a85df07a6 0x26c1b8818d08da)) (q (w 0x120404f80a9014a 0x234c4848ade831b 0x310448b87e486db 0x1e9c093812d0d76) (w 0xdb4344856f0192 0x2f0c1268bcb00ae 0x14240c688110f8e 0x15405480a50136))))) (q (q (q (q (w 0x3434188418d8902 0x195e24088d312fe 0x245c13681db1719 0x1e740a186bb1882) (w 0xcf432b86890ade 0x183c1e986f916c6 0x2f2c31a85df0c22 0x1fdc3dc846d049a)) (q (w 0x1424163818d1abe 0x2a4052863b0136 0x5320c6c44f013e 0x2f2a0a6c115081a) (w 0x9b6236824d0ac6 0x5361eb814d0319 0x33442b48d11108d 0x51c699860f0a6a))) (q (q (w 0x35241268d050e96 0x1eec3fd85ef10d6 0x534067844f014a 0xb642088110831b) (w 0x3182163c4c107ae 0x34cc35d81cf03b6 0x245a2b1c143049a 0x195e0a182710e32)) (q (w 0x3cc52f8c73149d 0x28ec037865704f6 0x54c42383630fb2 0x10bc237845b099e) (w 0x15bc3cf81430ac6 0x25ec60586890e56 0x93416388570a72 0x18ec0c684c10902)))) (q (q (q (w 0x33c0a687bb0ff6 0x211a079c44f014a 0x17245ce414d978a 0x1cac48488d307ba) (w 0x636240837109ae 0x326a163c5310a9d 0xeb414c81cf06a2 0xf5429c80250bc2)) (q (w 0x209448c881f128a 0x96410846d1aae 0x93465282630d75 0x4b409a87d10f32) (w 0x11b4012818d024e 0x355c41287ed0f66 0x9604d80cf1042 0x12041b8830709ad))) (q (q (w 0x6346ae881e831b 0x20942f780250266 0x9606788211aae 0x20b46ab826d1049) (w 0x3cc410844f004a 0xd9404e418d819e 0x135c26983231536 0x4cc6058bb30e56)) (q (w 0x24640c687b30146 0x9441681150a6e 0x120440d88290c36 0x33c4108d57104a) (w 0x52a012c0f3089e 0x272051c05503f2 0x135c1918033067e 0x232c24681530192)))))))) (q (q (q (q (q (q (q (w 0x214c5f087e9025a 0x318204ec3d7114a 0x183c19d85351a4a 0x2f2c31a8d330206) (w 0x20642f7824d0276 0x2943e5809b08da 0x272079c025089e 0x27634889af0e66)) (q (w 0x19ac5c185310b5d 0x2f2c1b88bb30aa6 0x2404128825315b6 0x4b404e86d50ec6) (w 0x22ac0798be10fd2 0x229442987cb04da 0x9430d83d71122 0x355c04f80a9014a))) (q (q (w 0x2c9c064409d889e 0x4b4241805706e2 0x3ce3e387ad0f72 0x52e2c984b9185d) (w 0x2943d88cad1a81 0xbca0a9c14b1716 0x1ec43df80f30a6e 0xc2c18784bc81e7)) (q (w 0x54c5c580f2831b 0x2946ab809d1abe 0x2a040a6409d889e 0x1fec135814b048e) (w 0x116c6a040f38c1a 0xf5c48082511952 0x32120a5c0cf0ff6 0x232c26b803305be)))) (q (q (q (w 0x1a444d787330192 0x4b4241814b0daa 0x3cc3ec8d2710d6 0x33c04e88770f76) (w 0x2a405280250a12 0xce2f7844f013e 0x27622b84691935 0x326a079c7ed1a81)) (q (w 0x3cc22b846916a2 0x33c41080251062 0xe9c1ee40258066 0xf720a5c48b01e7) (w 0x5ac4d4414d8752 0x110c4a8415384b2 0xb7e0f287a284d7 0xbce1958351001d))) (q (q (w 0x2bfa183c3bd0ead 0x18d431c86110aca 0x20b432f8830867f 0x158e1d683cc889f) (w 0x5c44bf474b88ae 0x5c450b80c48eaf 0x8dc105494583f2 0x95c12985c3077a)) (q (w 0x25544698bbb07ba 0x7e45e4868b0d12 0x29d252fc483014a 0x301c1054adb8c1a) (w 0x1a2c344895511a6 0x7e409980a5018a 0x23f42e1820a95bf 0x1a244aa88d307ba))))) (q (q (q (q (w 0xcfa2e1c0c50d16 0x1b5219fc46d0276 0x251247ec90118d2 0x4cc4a24aff814a) (w 0x27644804945814a 0x1a4c2b749d984b6 0x794558856e9767 0x22fc0344ab186ee)) (q (w 0xeb42f240698496 0x5640ad831d1793 0x22fc25e86de97c3 0x252448d856508ae) (w 0x17b43068be100d2 0x297c3d84565967e 0x60236fc80b0f9e 0x1fb20c0c5ed00d2))) (q (q (w 0x159469081810dbe 0x186c5c586630f26 0x17b431d84c107ae 0x14fc15245658b46) (w 0x1b7e56f87c08cc7 0x1b7c46c8adf0f71 0x350448d82310cc6 0x11dc0c6845717c2)) (q (w 0xf5c5cb8ca91a42 0x17b45c5860d0982 0x1f3c47e87b0831b 0x6345c582511a32) (w 0x1b7e34684d0831b 0x14ac5c885cd1265 0x209c331881f0f6e 0x32a42b984571a82)))) (q (q (q (w 0x336426083d718ca 0x17b441687ed0c1a 0x9cc0424793831a 0x13443cc804706c6) (w 0x1a24395856f0192 0x9443068cd91776 0x2a4c4a481c1036e 0x10bc3f688bf04ca)) (q (w 0x4b43c982650442 0x18340c687ed0fa2 0x1a456d418d8aca 0x2e5c5e884b1063a) (w 0x70659f85ed04ce 0x632134c2690405 0x2d41e941c18382 0x4c004800f0516))) (q (q (w 0x15962b487af063a 0x34845c587939206 0x99c5cb84b10bda 0xdc46a284d08f6f) (w 0xa2c1e8840d16c6 0x29409980b5050e 0xc740098009001e 0x10bc2348cad15ce)) (q (w 0x17b46908b8b0f6e 0x99c5cb84b108ee 0x326c23487928f6f 0x2e5c69084b10f6e) (w 0x7042f682671716 0x96c47e418d831a 0x1e4e2e889a08383 0x2eea3dbc54112ed)))))) (q (q (q (q (q (w 0x255446d88d31752 0x22499c68b0d12 0x59c2de85b706a2 0x177453a824b04ea) (w 0x17fc1e484ff0a0e 0x14ec52e845708d2 0x17fa125c5250aba 0x2fcc43349a194ba)) (q (w 0x11b45e64a5f8fd2 0x26064bf898095b7 0x2d9a4e7c9cf05d1 0x16241e487af0c1e) (w 0x4542ae8b8d170a 0x8542e68b0c9723 0x331c4bb4a239446 0x2b6c15985d510ce))) (q (q (w 0x25140b887cb1446 0x148a586c1f90a5a 0xaac46d8ba999de 0x4cc63f89cf0d12) (w 0x2f3602b81f9014a 0x2b6c2b4860f1a49 0x1f2c2368bcb18c2 0xdc427a8535179a)) (q (w 0x30cc6af88670a62 0x92c4558b0d1136 0x3222586c18d1032 0x218c56d840d0a7e) (w 0x2f364a288d90f8e 0x24ce240893318fd 0x15a42cb860f15cd 0x1f1c62c8c6115b6)))) (q (q (q (w 0x24cc5e180a5195e 0x14d45c684f510c6 0x12045e688971abe 0x2c3432f8811113a) (w 0x634125844f0496 0x11dc2e888a2831b 0x5c446c852f1446 0x9f4403424b8566)) (q (w 0x174451148a382b6 0x4c05a4a239726 0x6641e94b0d8012 0x2c8c2dc4b938a0a) (w 0x2f422dcc2451526 0x12444ec4bcd84ce 0x2f460b88a2293b3 0x288a071c09301c5))) (q (q (w 0x2f861eb817114f2 0x2f8e204837909c9 0x24025f9c08d0169 0x19d463f41d583aa) (w 0x5c466788868ceb 0x236c503821502d2 0x33c1eb86890d1e 0x3402603c82503f2)) (q (w 0x12444ec88d90556 0x27c42ef83d30542 0x2f2c56d8c611122 0x49c3df8b8b049a) (w 0x31fc064809b014a 0x209402b8803180e 0x31fa150c18d10b6 0x1efc0528057180e))))) (q (q (q (q (w 0x216c41282a108da 0x8c458d418d831a 0x3202150c635079e 0x33ac27f8bcf0056) (w 0x14fc4bb85d70bb2 0x6360c6840d053e 0x287a4f8c5df0a31 0x14ec5b38b1b8baa)) (q (w 0x23fc5ed4c0788be 0x219a47fc40b08be 0x225a620cc3311b2 0x25541504be197c2) (w 0x15d410a85c50d9e 0x1f7a150c1f902e2 0x2f8415087c10382 0x2d142ec85d51882))) (q (q (w 0x9dc27484771a0a 0x102c50f85d50c6a 0x236441341c188be 0x11dc24f81c1103e) (w 0x2d427487eb0026 0x341433d82770ad2 0x17542eb86350c62 0x301c088845f143e)) (q (w 0x1d2a0e0c40b11fe 0x27c2150c60f0d3e 0x117c5cf863509ee 0x1fac4078b0c8cf7) (w 0x19ec126827709de 0x102c22f81c10542 0x2f5c28c41c191fe 0xa8622f87af0aca)))) (q (q (q (w 0x3254007831d0515 0x14645bb87c50bbe 0xa8622f87af0542 0x2c6a0e0c1c10319) (w 0x102c22f86350cf6 0x218c296885c8acb 0x17545b3867b95de 0x7042948d4f143e)) (q (w 0x1a220e0c18d08be 0x1764698469f92fe 0x63422f81c11736 0x7061598bd0831b) (w 0x104408a474b90da 0x203e2088b448f8b 0x350246cc4a719c1 0x92c43688d91a8e))) (q (q (w 0x2a9a125c0cf0ff6 0xe7446d88d30556 0x2c4c06481690d12 0x27c629781c0873b) (w 0x215c1eb87c510da 0x1d2a3e2c18d019e 0x14c443b880f0a6a 0xf5c3e288730cbe)) (q (w 0x33c0c6885710d6 0x351c1be85b88e97 0x1fec2ae85250ff2 0x1d2c12588568b73) (w 0x702125c0cf031a 0x16e443987c58a62 0x63406788570e96 0xb7418582a8901f))))))) (q (q (q (q (q (q (w 0x2ccc0ec80030b3e 0x14d42f78a4f0a3a 0xfc0914aef89ea 0x211c63a849f0086) (w 0x2c342548d14961b 0x2c366578c590ad2 0x48c1cf89e101c5 0xd5c1ac8d130242)) (q (w 0x114c2338d4709b6 0x14d42f7874b161a 0x20840fc811109ea 0xaa2071c0cf031a) (w 0x27f42318b8502ca 0x38c48b8caf0ad6 0xaac4ec87d90282 0x14d427a882115de))) (q (q (w 0x16e43fd880f10da 0x33c12588770e96 0x251441040e3831a 0x1fec50e824d0f76) (w 0x92e07180cf031a 0x277436985cd17f5 0x11dc0fc8171042a 0x28c45cb88210ae6)) (q (w 0x14b443b85ed1a32 0x1fec12588730cbe 0x2e5a125c0cf031a 0x34645a88d411ab2) (w 0x2fe4439865f10ee 0x92c43684f5134a 0x21ac07187fb0a7e 0x2a4a125c18d019e)))) (q (q (q (w 0x1fec50e86db03d6 0x92c07180cf031a 0x4a45af87d889b7 0xc1402380c3024e) (w 0xaac31a8d4706f2 0x1a4410585110462 0x1b4c36a89550e8a 0x171405282150d9e)) (q (w 0x208453b87bb03f2 0x5c429688771a0a 0x103c4368b450baa 0x38c69c853f1a62) (w 0x136c439824b0982 0x3032071c18d019e 0x12e465a418d84a2 0xcfe126833e8497))) (q (q (w 0x136226dc1330f81 0x322c1da45b98886 0x3121dac25b11f2 0x33a432a46db8266) (w 0x2d2c2e4834a8e97 0x1b660ef86d88697 0x16e2407c1711459 0x1344c645b986de)) (q (w 0x1ade35b88a491f3 0x135c269843512bd 0x150c2a289c2931b 0x27f61558ba89387) (w 0x28b6054809f0ce1 0xcbe197832b09fd 0x241454b0d872e 0x2d2e6658b929637))))) (q (q (q (q (w 0x227a5c9c4a71a69 0x11dc409489f83ca 0x2f5e4f8881e9753 0xed2012c0e30049) (w 0xdc44e143b58922 0x162454b49c3913a 0x41e08380c4952f 0x27224bcc979077d)) (q (w 0x121c26a4be18476 0x15460b5855097f7 0x1402606c5311861 0x61c286815d09e2) (w 0x21920c3c6ad0e8a 0xffe447887507fe 0x8522acc3290ab1 0x27c0548c418aa2))) (q (q (w 0x270428e4c6983f2 0x25ac31449c18a3e 0x17a405784490416 0x37454a4c718476) (w 0x264206ec5e7015e 0x114c50c4a958bae 0x286622984e90c1e 0x18d4639c27709d1)) (q (w 0x5640ad85e49903 0x2084067882282b3 0x28e60f28a38990b 0xfc217fc35505fd) (w 0x2d43b84c89857e 0x322e1d583fd00e6 0x51c37c87eb0639 0x3054645845f049a)))) (q (q (q (w 0x443ff87fb07fa 0x322e2b48638982b 0x329628081bb18b1 0x322625084031911) (w 0x32a63dc81290fad 0x211a656c05118b9 0xb4a65acaeb019e 0x2f7a665c34d001e)) (q (w 0x126c50c4bdf8942 0xfdc25280bc999f 0x18c42ea896699a3 0x259e23185690c63) (w 0x18aa670c0030179 0xd222dfc6270b7e 0x1a4c05580cb0036 0x6e39689370e6e))) (q (q (w 0x5e06480170189 0xaee0bb82bb1445 0x7ce1c981f30109 0x189e2fa84a310a1) (w 0x17bc27a85350a39 0x2454022863c9447 0x33a622e83cc8c7b 0x34065b18cef8f5e)) (q (w 0xfc2673c23919cd 0x1bd2682c2890516 0x197c1a54d0d8cfa 0x14d42814d118902) (w 0x181c3028c629a27 0x349661c85a69a2b 0x349e3cf81430f75 0x28a20eac1f903a9)))))) (q (q (q (q (q (w 0x31269ac4490742 0x12b464d4d37825a 0x14ec1e14d398966 0x55c0878a4e8787) (w 0x17b461a410f8336 0x34f62ae8b80986b 0x307a6a4c3ab02b1 0x307e0ad8157001a)) (q (w 0x12526a4c60d1a91 0x17d46a44495923e 0x35261d8831c923f 0x14425d8c4651761) (w 0x25426a7c177056e 0x1fc42e683a310c2 0x14f44ba48619016 0xfc26acc15b02aa))) (q (q (w 0x356e15584cf08ee 0xb4a5a4c4771691 0x99c3e74d5d869a 0x358623b848710a2) (w 0x274a6b1c5291899 0x15c44e9c15b02aa 0x35245984d658a02 0x1d542fb85270592)) (q (w 0x20642ba8481100e 0x1c0088573185e 0x11dc0ad8157001a 0x352615683e09663) (w 0x43c5278b5105a1 0x1d826b3c157001a 0x442d18d670f8a 0xf5c16c800d000e)))) (q (q (q (w 0x5540ca8d648f8b 0xf5c6b34d6582b6 0x14d458e87609acf 0x1c00885a31aca) (w 0x30d26b4c1f9001a 0x203c629881904a2 0x27ec1558a4f0ec2 0x3400380110b46)) (q (w 0x260c6b4819b02ae 0x1cdc395872f135a 0x1cbe3f68371099e 0x154c30087850ec1) (w 0x18e431a8819021e 0x1c00885a31236 0x26b46b44d6b801a 0xf3414788390dea))) (q (q (w 0x1cd420083ab00ae 0xdc46b58815087a 0x4400387c50eaa 0x35a621787ed001a) (w 0xa3c1058d0d1071 0x2c6402b83cd0136 0x17a439a84010756 0x1f143aa8815087a)) (q (w 0x7e40068011000e 0x1cd2686c42f0fda 0x5405a843f1632 0x35a41188d0d049a) (w 0x1c3e28755085e 0x1cbe397800d0022 0x274c28188c90551 0x56c0aa80070a52))))) (q (q (q (q (w 0xbe448d4d0d85b2 0x28a4345842f12aa 0x2b41cf812d018a 0x1fec0ac87d50bd6) (w 0x205448f860d1546 0x1cbc32f86611032 0x1f143aa85f11a1a 0x7e40068011000e)) (q (w 0x93437c42f98fda 0x2f45aa8af48e5f 0x44181840107e2 0x2bd62fa83ab001a) (w 0x3400380110eaa 0x359417c847705b2 0x7043b04d698b46 0x446b48d6b8a6a))) (q (q (w 0x3594294800d000e 0xc5430c4d698b46 0x6842f882e102b2 0x43c16c8d6d8756) (w 0x35a440c84810eaa 0x3400380110b46 0x43a6b4c2f908ee 0x16c6b1410f8b46)) (q (w 0x100446483f10556 0x43c3b085750be2 0x206424087550756 0x11dc00680070022) (w 0x99c61a405b85f2 0x1ffc2418d670f9e 0x182a087c19b123e 0x43c02d460b84aa)))) (q (q (q (w 0xbe416c85a31ad2 0x43e3af8c1880b7 0x247e2428d611031 0x11f440c8aa30f9d) (w 0x155445e47cf88f6 0x32dc06348bd8522 0x1d6434989631a9e 0x15a459885a70eca)) (q (w 0x56c0aa85050aa6 0x16c3fd83710fe2 0x1f143aa8d0d00ae 0xbe40068011000e) (w 0x1bb453880149ac3 0xa3c15488390e5e 0x15c02d87fb05b2 0x1c3e287551a1a))) (q (q (w 0xbaa00ac00d0022 0x1d7418489830522 0x202c3f885a71ac2 0x15c02d87fb06e2) (w 0x17c448f87cf1a1a 0x2cc42a987c50eaa 0x1d8417c85050ad2 0x55400a85030a6a)) (q (w 0x34003801102b6 0x2e5c1288b128e5f 0x1cbc32f84c91032 0x140c29a876102e2) (w 0x11dc0ad8155002a 0x44003805705f2 0x2f41fd4015801a 0xb4c32a88f104ce))))))))) (q (q (q (q (q (q (q (q (w 0x2d8418588190b3a 0x6542d185530ae2 0x1d8440a85f10336 0x65600680070022) (w 0x28f40d5821d10c1 0x1de44b18b790422 0x17442e689ad0d62 0xc7c37a86ed0dd6)) (q (w 0xa3c154883901d6 0x1d840b881950a0a 0x19842f3843d0a6a 0x343400a88151aca) (w 0x1fec02b87c50eaa 0x168c17c847700b6 0x55400680070022 0x561b882d902b6))) (q (q (w 0x359202dc0ad0fd9 0x1fdc30d80eb8a7e 0x1d520cac5a3002a 0x25d43fd80cf1506) (w 0x3400380110a7e 0x1fdc0aac15b02aa 0x560ca8815002a 0x3aa0cac691018d)) (q (w 0x118405a40eb82aa 0x18620cdc3cd07a2 0x5640d08d6d0936 0x2bd20acc5f10756) (w 0x30520d0c8c90946 0x1d540d08159199e 0x4443b0852b0382 0x5440183b90816)))) (q (q (q (w 0x1c2d180eb0e52 0xc720acc011001a 0x128405e82d312ce 0x333c0068011094a) (w 0x6ae0a08a6a8343 0xfd41f880bd1aba 0x8765f2870e8423 0xe7c640842f077e)) (q (w 0x5c40d082110bbe 0x7e42f585fd0bf2 0x16c3b589a70eaa 0x54401815b019e) (w 0x1c2d180eb0ec2 0x5643fd8011001a 0x7e40b8821c80b7 0x10bc4a987b082b7))) (q (q (w 0xe7c0ad83bf141a 0x20542f380eb0422 0x10142f885a300b6 0x54401876b015a) (w 0x443b081590ff6 0x32720acc00d000e 0x20643ea865b04b6 0x56423b84a3094a)) (q (w 0x1d8400a88030ed6 0x34003805b102a 0x7043ff405b8022 0x1ca43b0852b00b6) (w 0x3400385a301d6 0xb2463a405b8022 0x14d45278111183e 0x168c075805b0bde))))) (q (q (q (q (w 0x544018157001a 0x16e19684e8802b 0xb42075c45109d1 0x10141f841579a2e) (w 0x12dc05e41598be2 0x6864c78b2a82b7 0x58a108c4471179 0x7642cf42f982de)) (q (w 0x14d40ecc5230a3a 0xc4c31d85f107f7 0x168c14680150512 0x148e20083d08a0b) (w 0xa240ac840519a1 0x14b4407472f8516 0x14140d187608ef3 0x20aa0d1c76b03f2))) (q (q (w 0x1b4c4d687450f22 0x1f1602b8c5e8f63 0x101c20087290e6a 0x31ac3d847cf9a0a) (w 0x1c343e78477094a 0x68c344852d02e2 0x1d842f8825b0faa 0xc64189876b0a0a)) (q (w 0x1cba0d1c015061a 0x149a282c5f1002a 0x1d842b9860113ea 0xa345bd86470c8a) (w 0x191600a828b0512 0x26b410981f90ed5 0x17c40d186450f22 0xc4c2828c370cbe)))) (q (q (q (w 0x191600a8319061a 0x31c1d2804b1889 0x24dc34883bf0692 0x238c36786d5098a) (w 0x1dac2f580ad1202 0x101c20087290e6a 0x11dc23d84851a0a 0x17c42828c370c8a)) (q (w 0xc3418c83130e3e 0x1d1a0d1c1a3002a 0x17f41fb4505825a 0x12dc2ce80bd1666) (w 0x674130865318ca 0x168c2f285f50406 0xc4c1458289051a 0x68c39d85f5002a))) (q (q (w 0x34140ad83f684c3 0x17d414582890802 0x1f5409688b282b7 0x2642322c477096e) (w 0x1dac32283f10bfa 0xa24143828d0b46 0x56c39a85f50516 0x1ce43308015061a)) (q (w 0x68c39d82610c1a 0x986251815882b7 0xa24130815b186d 0xc3418c83130516) (w 0x56e0d1873b002a 0x66e39a840b0335 0x168c0d1c53f1321 0x541868287051a)))))) (q (q (q (q (q (w 0x32d40d146458c36 0xa342d1840d0c8f 0xc34189815b050e 0x191a38fc0150632) (w 0x56c143828d0b46 0x5418c830d0626 0x1ce423680b48c8f 0x191c1e883cd0c8a)) (q (w 0x5414582870e3e 0xc34189831916c6 0x10341e64645802a 0x1c7e34987c48c8f) (w 0x14d43b086b30e36 0xa1c14685a31322 0x33c322876b0742 0xc34189815b15d6))) (q (q (w 0x1f12359c0150632 0x1acc0cd472f8d16 0x66e00a82870516 0x34443b085ef07f5) (w 0xa2414685a30e76 0x66c61b815b15d6 0x5418c830d0626 0x35ac4c843fb8c8a)) (q (w 0xa1c14685a30c36 0x19140ad8aeb0a62 0x5418c8313061a 0x30d40ce8202861b) (w 0x14d45a084bd04d2 0x1ce430682dd0bca 0x66c1fd85ed061a 0xa2c143828d0b46)))) (q (q (q (w 0x5418c831302b6 0x66e250809682b7 0xf7a134c49b012d 0x184c5e4428b8b92) (w 0xc061c38300861b 0x53e17e814f1321 0x1d9a17ec39518dd 0x27c0004319874e)) (q (w 0x2b9c004815a870f 0xe0c5ca8013072b 0x1fac277849d07f7 0x30ca25ec40f09d2) (w 0x32820e0c20f0382 0x372322c95511ce 0x14dc2dd40dd8476 0x1ce621e88ac8d67))) (q (q (w 0xdac39dc44109b1 0x6d40de87968f9f 0x13ec1e847d58326 0x83c4f88c328fe3) (w 0x27c429a889a9017 0x287c3f883ab110a 0x1aa2415c80b0816 0x5c445681890bd2)) (q (w 0x13e40dc889b173e 0x26c01581670a6a 0x202c50f882b0a52 0x13e602b815d03f2) (w 0x14fc14f83e91735 0x226a354c7110056 0x24d446d882b97ce 0x29411d82070d82))))) (q (q (q (q (w 0x118422f87cb115a 0x57427c88670d52 0x1aa66af882a89f3 0x83404d8cc717fd) (w 0x1aa436781f912aa 0x1aa616c815d0bd2 0x357c3e589451135 0x224435488ad08da)) (q (w 0x356c4e646a989f2 0x27c4088889a9057 0x27a40c4486190ce 0x2a41e88551051e) (w 0x83411a809b013e 0x15c4aa864517de 0x62629885e903f2 0x624376872d1055))) (q (q (w 0x6261d5805706e2 0x1aba322c53b0bfd 0x11b43e580a50266 0x214c4528189115a) (w 0x6261b88057085e 0x2d45f985351455 0x22b43f8846d0056 0x22ac0c486610bfe)) (q (w 0x218444283ab0c8a 0x57435488671016 0x17fa0c4c4f91122 0x1aa61d583cd09f6) (w 0x18da33ac1f90ce9 0x2b2c57881b90376 0x2941ea87cb051e 0x22b42f486750136)))) (q (q (q (w 0x22144f8889b004a 0x15c0c4815d0d52 0x224429881c106e2 0xbc6a141c189f2) (w 0x14fc14f83e88c6f 0x1f52354c6371732 0x704455853b12f6 0x18dc0b386a910ce)) (q (w 0x27c444d41898312 0x59c0de8b850383 0x1004442802b0796 0x1f231bc40d10ce) (w 0xd4e0a1808506a6 0x22b43eac0250381 0x1a2c4aa82070476 0x15c05281330196))) (q (q (w 0x13d45e989908fe3 0x7060e08b8d0a6a 0x1f2c236845908d6 0x22440ae83c90fe2) (w 0x219c200888509f2 0xeb40e0480b881a 0x2214206886707a6 0xe642de41c18802)) (q (w 0xaac29888ab152e 0x231c44d8c3315e2 0x1eac3f48a5f06e6 0x40c09381430276) (w 0x13f40da81b90376 0x7041478acb09f6 0x15c20088851122 0x13fa0dac40d10ce))))))) (q (q (q (q (q (q (w 0x90a0ddc53b0abe 0x50c030808503d2 0x9c2a9881d0f56 0xfa427f8b0d0046) (w 0x14c4448815d1032 0x19842fe88671156 0xf4c61381bb1156 0x22440da830b0546)) (q (w 0x1fc43e588ad081a 0x219c27c889102ba 0x18dc2008885081a 0x219c44287d51016) (w 0x8e0c4840d0802 0x322013c4af05c9 0x1860258177142e 0x148a0bbc3ab0a45))) (q (q (w 0x6261d5802f0056 0x8e43b80231061 0x332a0dac02b05b9 0x13a4276845108ba) (w 0x106c1aa87ae8383 0x17dc1d5884d07ee 0x14741ad83f08733 0x15c57b43d38bee)) (q (w 0x13362668b3289f3 0x13ee23584590011 0x3ea27ec45d1a05 0x1542049c08d0126) (w 0xd0c15e4523846a 0x8f42ab85be857b 0x18de2418cf6847b 0xa823eac321052d)))) (q (q (q (w 0x117c0a38ccf0fd6 0xeac3b8807317e6 0x202e24d82e48fe3 0x344a1bec37d09c9) (w 0x12bc3d7481d89ea 0x214e29d89a09057 0x218605386910189 0x2eaa45eca1d0ff1)) (q (w 0x247e20388c78a82 0x5ee27a8c3302f5 0x11d22b3c5671a0d 0x45a23ac30b062a) (w 0xafc00441178a7e 0xcb464d42bf858a 0x25163468ac2858b 0x298c1f0496789ae))) (q (q (w 0x153a4c8c8d312fe 0x2644375875919fa 0xdc429a84f50bde 0x1a6a4d3cb8d0ae6) (w 0xdfc64d469b8546 0xa7c0d149e98716 0x251e2ec85d7128e 0x27d60c58171104d)) (q (w 0xf32293cc930a4d 0x12b43d78c9b08d2 0x20bc2f68b971a42 0x1fb468c83ab0802) (w 0x24645cc4a2b905e 0x326c4f88423103e 0x15a468c8b971a42 0x17b431d87ed1222))))) (q (q (q (q (w 0x208c01288270772 0x3482515c82f1456 0x28ac04e8a5f9a32 0x27641785ed0fda) (w 0x2d12515c0571091 0x29c62038a638a7e 0x34dc23b83710dbd 0x275c3e88b97105a)) (q (w 0x1fb45518d1900d2 0x29c440f88210bda 0x39c2178949190a 0x20bc04e863b1222) (w 0x166461746df8266 0x91c22d8c9b0966 0x252436f87b3192a 0x183431d87ed1222))) (q (q (w 0x91e417809d190a 0x15a469c8d19172d 0x20bc04e8c850fda 0x34643134247848e) (w 0x32143f68247104a 0x13b204ec82f013a 0x27e2123c27306a2 0x1b7e20386278be2)) (q (w 0x207c41783b9190a 0x29c636f881e9223 0x14b466287b10f35 0x214c4164a8382e2) (w 0x32ec41284811506 0x209c48c809d1062 0x207c48888211abe 0x29c4411882f01c6)))) (q (q (q (w 0x24441da87d09223 0x20bc538882301c6 0x2312488c09d1062 0x11b43d980570266) (w 0x3444159882d0a4a 0x321404e88310902 0x2316488882f07ae 0x20bc4628025104d)) (q (w 0x28dc1c08c9a918b 0xe340f643818b76 0x4e42c88c9b00ca 0x2e468243818702) (w 0x31da2c8c84d0176 0x20bc4f18bb7051e 0x2136099891100ae 0x278e488805713c5))) (q (q (w 0x57434786ad09f1 0xa3c29d85070196 0x14bc48989e3176e 0x244402b85a3109a) (w 0x21363d989d70266 0x20b4333c667166d 0x20c44eb843f109a 0x4cc4888057013a)) (q (w 0xaac4e7484d8f66 0xeac20085f107e2 0x244c23b89669227 0x20b4227853106e2) (w 0x208c4888057013a 0x2bec1e649e3918a 0x2bc4349828f0e6e 0x2d2538c0571586)))))) (q (q (q (q (q (w 0x146704acb8006 0x100442989e295e3 0x20bc099884d1042 0x21363d988c51046) (w 0x336c16c826d0ff1 0x2444417884d01ce 0x31643b18ab884db 0x27544e6819313ce)) (q (w 0x14d44648aef0556 0xdc45c6857309ea 0x9b4416844f0a62 0x208c16c809d00ae) (w 0x9b64178911118a 0x203c0b186a31629 0xa44414881b02e2 0x1ac44c1854f0526))) (q (q (w 0x169c3b287590eba 0x15c413852f0aa6 0x20c43f9844f1042 0x20b41b8826d013a) (w 0x20bc426824d117a 0x319a407c9110fda 0x27fa429c27b03be 0x5c44e6c9ad0e86)) (q (w 0x94432187910f16 0x1ac43b28c0c93c7 0x278c13d885303be 0x180449287d10276) (w 0x1fcc1b8880f0c66 0x1fb445e882d089e 0x209c297809d1062 0x15c426824d04da)))) (q (q (q (w 0x2f2a136c911105e 0xf34227c8c909ee 0x9b420083ab08da 0x21344628823105e) (w 0x50458087d084db 0x11dc6394633824e 0x301c2b2882d0696 0x3214071840b08be)) (q (w 0x244404e88311046 0xd2e1368825105e 0xeac15087f103ed 0x4a458047f1999e) (w 0x20042528cdb0fa2 0x333c62d8c9b09d2 0x244402b81710c66 0x20941a58405105e))) (q (q (w 0x203e04e883104da 0x1ecc4eb81311471 0x1fac5ef84670f32 0x20c40b88633101e) (w 0x244402b853b105a 0x10142ff87f11042 0x9b4412834b0be2 0x44204ec82f013a)) (q (w 0x94411834b880a 0x9b4412809d104e 0x17c4322409d905e 0x119e08887f284db) (w 0x1d94358811113e9 0x18ce04e865b0b5a 0x9a40ac811105a5 0x2f7c27689e90762))))) (q (q (q (q (w 0x18cc0f287990292 0x14c402b85f105b2 0x13b40a487988c67 0x18ca3f8c36306ea) (w 0x119e41687f108ce 0x27c4319c111104d 0xb12407c8230fe3 0x9cc27684e9069a)) (q (w 0x193c478861302b2 0x254a162c4a30caa 0x1e1c277464f88c2 0x86412d87d08f0f) (w 0x5c42338477094a 0x27432d8d31103e 0x14b42d184050be2 0x2d541304219904e))) (q (q (w 0x128c20285df16ca 0x2cd4123865284c3 0x17c46988b4504c2 0x3152123c4a3080a) (w 0x14ec5a2426184a2 0xb14088824708cf 0x20b2123c4050be2 0x866202821904da)) (q (w 0x864411853f17ad 0x272c0cc42c5904e 0x20842b98975179e 0x26bc3c888b90c92) (w 0x12441f686d5135a 0xa6c0dd419984b6 0x1f440a08ba511f6 0x274301838f0332)))) (q (q (q (w 0x34c42ec85d7081e 0x154c0f281868333 0xeec5b087990e16 0xa3c21783630722) (w 0x11dc0a784e909da 0xe8454182ab0282 0x17144108bd10fa2 0x251c296865b0dae)) (q (w 0x175c0cc882d0fe6 0x5c404e861b1a62 0xb144f8881f081e 0x61e10c8823104e) (w 0x6662da81eb0b41 0x86639589091739 0x1974301843d099e 0x308a162c371013a))) (q (q (w 0x1b5e04e86030432 0x14bc4fd86f30a21 0x27430182188a23 0x12042f3891c8433) (w 0x133c1b181168de7 0x213604e865d0432 0x10f4429c99b099d 0xddc59348bd8bce)) (q (w 0x209a462c1350ade 0x198429889f1134e 0x198c40f48fb813a 0x1d9247dc82111f6) (w 0x7bc61887991766 0x90c550827b03be 0x14c44f888270b2a 0x19542b98663103e)))))))) (q (q (q (q (q (q (w 0x120c3e882670276 0x1fb441088fb08ee 0x27433088230bda 0x27c420886329223) (w 0xee4260882305b2 0x1d6423b89908c67 0x154c0db85a91542 0x90c13d81df1812)) (q (w 0x5ec27a85730b2a 0x4ec13385ed0c76 0x29ec0e7499b8a12 0x90c13d49a78bda) (w 0x1fb429c899a9397 0x198421e8cd30fa2 0x207c41183a1013a 0x1dda4cdc9110c66))) (q (q (w 0x18924f1c783187a 0x90c0e2862b1a2a 0x14fc604462b8462 0x194c55085dd036e) (w 0x9ec0e9859d0972 0x206c2b989e30c56 0x179c2d185ed0fda 0x334c3e8813b04ce)) (q (w 0xe8404e8661087a 0x5c44888633103e 0x266c4138bd10572 0x1c1439349e99046) (w 0x25fc18f82010156 0x12e464d89dd123a 0x194432a861308ee 0xaec0b882b913d2)))) (q (q (q (w 0x206c4cd882717a2 0x99c2f385ed1052 0x198421e8cd30fa2 0x18cc41183a1013a) (w 0xce407f46339222 0x6dc0d2857101ae 0x90c13d8c090dfe 0x209c4d384f50b2a)) (q (w 0x4ec31985290a5a 0x10f466987d104ce 0x1fb433089110742 0x168c411809d0c36) (w 0x1c9e698881e8c67 0x326c01684550205 0x244637f856d037a 0xaa4232832b09d5))) (q (q (w 0x24442808b8502ca 0x27430d88bf0c9a 0x2d442f68d31028e 0x44420584f50a6a) (w 0x5963f685950486 0x119407f809913c1 0x1bfc0db81a50ae2 0x90c0b2827b1812)) (q (w 0x13d4205817b0b2a 0x27c441381110a6a 0x186c3f68d31103e 0x208c2f6863b013a) (w 0x168c3198825028e 0x7fe0ff855082cb 0x2e941c784a70f0d 0x13743594633881e))))) (q (q (q (q (w 0x161c5b581150bba 0x207c4f8882704fa 0x17b43f681470c66 0x13760b2882d1046) (w 0x1a7a319c4f504f9 0x1e64309856f19b2 0xdec1c983851936 0x7d42c789ca86f7)) (q (w 0x15bc13087990ca2 0x25fc38d8689135a 0x17b43f68cd91172 0xa944108171104a) (w 0x209c4f8881f0a82 0x59441684dd0c66 0x159c4db464d9046 0x1e42dd8c9b0b1e))) (q (q (w 0x1fb430a86131646 0x50c34482f48acf 0x159c66c864d12fe 0x5c440f854106f6) (w 0x2094319882713e2 0x208c0b2882d09ba 0xbd625b824082cb 0x34e21bdc4070e0d)) (q (w 0x1dcc5b58537146e 0x91c41287ed0b0e 0xadc00e866e89bb 0x1af428786b915b2) (w 0x62c2e782010352 0x1ab4503821509f2 0x94c12b88db12c6 0x14bc58986890d1e)))) (q (q (q (w 0xdec40f80571586 0x168c414881b02e2 0x1f4409684dd104e 0x91c41287ed05ea) (w 0x1e620d4c5ed02ca 0x185423b8855118a 0x17b43f686510caa 0x20940d4882d0cc2)) (q (w 0xdee04e8165048e 0x241c04b80930179 0x14c421e8b7c8127 0x101c200881f1042) (w 0xfc2287c09d0cc2 0x194c2ef85ff0a2a 0x11dc46245158bda 0x4d41bb850f0a2a))) (q (q (w 0x15cc04e882d0cc2 0x208429c88c88a1f 0x1ccc5618b21103e 0x2743b287630d26) (w 0x30340e1881e8a2b 0x1f442ce812d0a2a 0x194c23b84b70966 0x143c3cc88550c2a)) (q (w 0x1fb41bd857303a6 0x6a441686610bda 0x2740b28247104a 0x1a342b7437b83be) (w 0xdee138837a8a1f 0x143e096850f158d 0x1ec44f805f0b5d 0x79434086ad0ebe)))))) (q (q (q (q (w 0x357c40f405f80a2 0x1a3c1308ac3104e 0x2324294805f0da6 0x19841bb850f1042) (w 0xdec04e81a9105a 0x5941238825025a 0x17e3f688bf0492 0x2b0c03dc53f103d)) (q (w 0x101c2f685ff025a 0x20940968ac3103e 0x2342287c165048e 0xb0c01b80770bc2) (w 0x20440f8059080e 0xde1b18371010a 0x14a440f847714e1 0xeac4648d5f0126))) (q (q (w 0xdc56388210802 0x236c39b8261104e 0x18c28786890d26 0x92402f87990286) (w 0x17b43f688bf04ca 0x2740d4882d0cc2 0x2094096810506f6 0x208201bc165048e)) (q (w 0x11dc39b8913158e 0x15c56189670d26 0x16604e86610a62 0x2b1c02fc71d1041) (w 0x27433086930e6e 0x20b40968059103e 0x59412388250352 0x1ccc4c740598a1e)))) (q (q (w 0x2a9431586fb0f02 0x4b433085e7087a 0x17e02f881e80ef 0x10f403b89e50c55) (w 0x50c13d805f0bce 0xda41b783770f32 0x206c01b805906e2 0x20b433087ed1052)) (w 0x59412388250352 0x1bc37b013a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1335409),(11,18790744069),(13,1589821251701178373),(15,7674638256168252850309),(17,139649050722388),(18,16980435031),(19,9076784491345179041942),(22,8560307180278673342613),(25,1139537707908390965),(27,140198269059103),(42,67),(45,8302034751047857709216),(48,463910897149280263),(52,9408979023553701060770),(56,609136323133382041685091147919),(57,1139534415213011077),(58,131401304367238),(60,9408924972659309617328),(61,15636955188),(68,316951038063939522226207498313),(69,15827675737901775355923),(71,7342691439533838475398),(75,9076798002144061571207),(76,117661972979867),(78,1015860),(81,767554863031216586732395970564),(103,16979255381),(105,47525620721578902731620967330032533518),(109,9076770979996205637767),(110,4612068869479248314397),(111,14093884498193834295327),(112,60450460408816211336028227),(113,16979599447),(114,7379269648765816537155),(117,8302034752697594978464),(119,12987512200983682351136),(121,188022797328471),(123,62870636581021727692275848),(131,1261060126694170644),(133,12655015937497543360562),(134,10552235719785313468447),(135,578501293928826545092686289596142861254722),(136,1892568),(138,16175128792),(139,972894631460675782),(165,188025011920983),(166,188022797295635),(167,623994323909315718777404965060),(168,1130524467044843668),(169,170432825565231),(170,16980189347),(171,68010194884595608055971974),(172,1013431976379171014),(173,80273342496881),(177,89471284018424556405456900),(178,140202095124532),(179,11544076420),(185,13208337187768711561223),(187,118211795779732),(189,1071984270166179942),(191,12684927108),(192,1148557009375191202),(195,126458937729076),(196,118211795525765),(198,140195182403647),(200,37480611392548597034950684),(202,28789866504),(204,628946386445513125418786996401),(205,74357239914028594649227399),(207,1035941177416278159),(208,555399311443214344427040739562545597382687),(209,9298240001318688727236),(210,102266259734690),(212,140203907063860),(213,1013428677844271263),(214,111225898279995991730552877),(216,93091568245876895357747245),(218,9335097460668551700629),(221,132506319429828),(223,130304879992992),(224,569520428339955512702639071392),(225,15503909065),(231,1071984270166999137),(234,522451645662404628),(235,38388006954232195318456352),(236,628947897750361596845895565510),(246,72845455265533977341075596),(249,72845197002109745213046920),(251,9076770979996205965462),(255,32038969419713175659626500),(257,12483715218),(259,1387141674136010772),(263,16576921686),(264,7708157487304587255853132758491209),(268,13023973335320536793140),(270,22884532262),(272,9335178522162974015650),(274,972894631594926228),(276,188022797295683),(277,1466523),(278,170432825565215),(286,114852675792884723244965917),(287,32038784983802034472189980),(288,77078097884006441846825117),(289,103915527094429),(291,140202833797172),(293,9408875428115404546150),(295,67102393472023290916814995),(302,572004987136548895),(308,74357239927539943622721671),(309,17614238568165740544017971682778382365),(310,16175005911),(318,140203907670242),(320,262474421489161483201370275844),(322,27381252195),(323,887298196832829572),(324,896305396087570564),(325,188024743452742),(326,124804368744580),(330,1459208065542299652),(331,1459212463857246212),(334,2596435660676447550407540109213716),(336,9335065931074456166606),(338,140203303542985),(340,954875284611965060),(349,57181517570055),(350,262474119442187531080121769990),(351,8043748802220925706402),(354,38387564173825981261881396),(355,1477242805553799236),(360,963883583378350214),(361,1035941177416278150),(362,1035945575462789254),(363,1035950524204638342),(366,1139538264241766532),(367,1008885488952279089),(368,8486502191235465855176),(369,120960709206217),(370,9076798003793396162710),(376,15238051006775280017495),(377,1076480171736342663),(378,77078097884002593556127901),(380,89471284018424554392182788),(382,1085491220020134033),(383,552187756411311228135876927621),(384,70125261608051102956265608),(385,122060220833942),(387,277332120402588641210264829996),(388,15053020595190753755202),(390,9408947487359716991154),(392,1540300898059345990),(393,932334193106534532),(395,2150158270771006118239077111218180),(396,124826203083700328628674619),(397,11363757363134139375652),(398,119860593524899),(401,12987084341976450572320),(407,127558517137613),(415,9335137985916090704029),(419,124826313813712612855767113),(420,1531274456545656852),(421,15503990999),(423,512564606734553706001419346056),(425,7637744766371566289032),(438,68623991745296173017468281411783376900),(445,140199612096564),(446,8892344075504718643407),(448,4888635184551232199747433038749748),(451,14499438108649581494276),(458,8855419053362740609158),(460,4685783853230827324530024399421572),(461,1080987069898621072),(462,71939646596699983966371848),(474,70377267716127),(475,981902380739747986),(478,1842030525603495980),(481,132506319356036),(482,129359785628248726321930260),(489,574474002033400409435856822470),(497,1013431976714698909),(500,127557510398084),(502,170432825442335),(503,106390084321065885143474208),(505,999917878962077846),(508,1013428127551529110),(509,8855450585157538005193),(511,76171218578922891496816712),(522,12544308439912179998740),(523,10404391531424638009371),(524,2804229396311381688324),(528,72846340934460285912645768),(531,631421963775849894883164938390),(532,14093884498193834369118),(551,1139528917520523421),(563,17114734808),(569,623989487689483388551901184148),(570,1135030266232430748),(582,188022595969055),(586,2150173131189928875084353894891550),(587,17614218290707897049534109230584676396),(588,2555846082063747991168796903096350),(597,9408852908468805558429),(605,5152286701149998147341654684778638),(606,9408920465212263964832),(607,9076798003793396162695),(614,9076843046387410583703),(621,1035913683048079393),(622,1148550411634532404),(627,8302003224201131188381),(633,27112816739),(636,1333122671219122212),(637,995412629462950021),(638,8892344072205713907872),(642,1261061227682373663),(648,34156213151733583119433766),(649,8191327264457945768071),(651,68009604521225754697244822),(652,9335065929974743187652),(653,1044959372122824868),(656,14020097521897922011165),(657,2535563663694314068745031096877060),(658,16980517084),(659,77078097870500594793889958),(677,115457138711704185628008527),(678,33853944816841031409844268),(679,1477237857751474244),(680,32038969451238373051219972),(684,1639371844329447468),(685,37480722203628425615786028),(689,990912329042010308),(690,139103322153148),(695,18791276561),(696,1135039063399170220),(703,67797767510161628064445292594118279200),(704,4722938507099443208239),(705,13503521126143398363182),(706,13503584176538181550126),(712,609136322985817104540134269060),(717,1144046262788341934),(719,1144046262788145326),(720,1144045712428351662),(725,114852675792886373586264117),(732,106390195001530326393815069),(735,14020102025498287898684),(737,3468379732013882802196),(738,526981636522041382),(745,15790962430028167135282),(753,1022421581635739802),(772,14093889002891899527230),(773,1720445434923434043),(780,1144052860663316666),(787,14497276105),(792,76473265944738765915865238),(795,2555846082668395372912200869314599),(798,140203907670151),(802,16510755032),(803,990909030104375492),(807,1013431976446304413),(810,140203706269886),(811,62871190005867435479146638),(817,17114505417),(818,1751936540138848260),(819,314470925711973424698256162824),(820,15237379927543069704211),(821,1787965337157812228),(822,4722929479555867885597),(823,1823994134176776196),(824,1842008532686258180),(825,14130782474546442895440),(826,522457692506456084),(827,972894631594008597),(828,2793753),(829,131956832010345),(830,3547445),(831,4868332964281059952614886513688712),(833,15384953880132746117139),(834,1135026966690889852),(835,14352044320389790793794),(838,2892057),(840,3514649),(841,3547417),(843,3318043),(844,3416349),(845,1013428677710028948),(846,3514655),(849,3252517),(850,1319590975911280644),(852,990910679573143717),(853,3449129),(854,3481897),(855,38689205310393581574455304),(856,3547433),(858,1783483730447679532),(859,1720514704223068254),(860,1819512527466643500),(861,76472675513805021669228689),(862,33853833920188962826453008),(865,2531609),(866,2587194079559432348640657054848943765288534036),(869,262474420603587145679784525828),(870,2548009),(872,3137847),(875,314470925711982442346562789428),(876,103364830945329),(877,153938137686036),(878,14020102025498824892508),(879,1761481),(881,3252549),(883,32039670540121858879045636),(884,30830486416546749686530052),(887,3023177),(888,20737048614),(889,38388006895682650913808404),(891,14942340130748496445506),(892,139101979844796),(893,14610298737421724516418),(894,126045163959122549906489394),(895,138554573168781),(896,15385134060406556999730),(897,15938536382617843548210),(899,140203907547337),(900,38690238328064459967733780),(902,20804182054),(904,1013430876733251732),(906,3449175),(907,572004987136368669),(908,62870636653085369849487502),(911,238049972265013),(914,1477237857751474246),(915,135255030300724),(916,900800198816596040),(919,228704123428917),(921,3514721),(922,954843394345042004),(924,9372080965826292457557),(925,106390195055573522123956256),(926,1080944183911415920),(927,841834288699143239014478413833),(928,1351821),(929,3449191),(930,3481959),(931,153937332576288),(933,11438129874461684195381),(934,277331515939624790701357154348),(938,963850593599782998),(939,227056064118871),(943,3481969),(944,1035908187637710950),(947,15237573618615762698299),(948,1008886589873487968),(949,80273342496820),(950,309519165997544756919897989124),(951,419247152002633912475140212974032112369668),(952,9335065929974743187604),(954,572004987136524319),(956,15237587135462965567582),(957,25703202866),(962,2596462902913799249707862003007568),(969,12618144956902162350131),(970,88521356574736),(971,76775681939149551442460846),(973,1540401503171960870),(983,119861063303365),(984,770037394747716157782482468902),(987,135256105197769),(994,153937332740149),(998,19931742246),(999,106390195055573521922596896),(1002,1459212464192790532),(1009,13208422760010325221414),(1013,1013430876934627488),(1015,119998505593084561551015940),(1016,118753094869044),(1017,1080990362929848372),(1018,16174997717),(1020,1139543211104600252),(1022,38690238350582458104586260),(1024,9335065929974206136480),(1026,628949711360424914527039234203),(1028,1148536116775346326),(1029,9076811514592278274198),(1030,4722938491705206939710),(1031,118761617694772),(1033,140204511576254),(1035,137454457340082),(1038,15503753380),(1045,8228216247906159075487),(1050,114852675792889671047356461),(1052,99136086640987943144554504),(1054,38689906309189132674957341),(1056,414377899525931028),(1058,3394583752916426981384),(1059,981901280825409620),(1060,436895897662758920),(1062,35893476537150048680978840858431029300),(1064,1148557009710989502),(1065,2596457951153752739106110466293820),(1066,102266460979345),(1072,235850948673565),(1080,954875284611965065),(1087,940873120095352198417036779580),(1093,106390195001530327535157321),(1098,18790645767),(1105,140203907113062),(1107,153938137612305),(1111,12618036868861838114889),(1112,38689205319407377898962952),(1113,38690238350587407584632864),(1114,14093889002893778599998),(1115,14093889002893778599967),(1116,188022797295701),(1117,6383316631413488566420),(1118,316950433490362762367622316092),(1119,140200551743650),(1120,14093889002891698135102),(1121,423386198426517524),(1122,576522881220722705),(1123,132505648423113),(1124,15571017941),(1125,1540284404713701407),(1126,11363716813695129919538),(1127,169330495422517),(1128,9408812373322977894598),(1129,3383639),(1130,1144046262788145329),(1131,180875971715142),(1132,1148557008704381135),(1133,3383607),(1134,2547993),(1135,18858098738),(1136,34088417493012),(1137,46733405364256),(1138,1135039063399170237),(1139,3416445),(1140,3121505),(1141,2596457951153752788647355769126992),(1142,6287861445940965769256792995545094),(1143,14093884498193834369086),(1144,140203706269907),(1145,1085497268139065455),(1146,3468379744109852885009),(1147,1589841045729558590),(1148,153933775609861),(1149,77073190401494114986786868),(1150,34088417484829),(1151,139103322153108),(1152,20804255797),(1153,140204713017564),(1154,12544308438262644121620),(1156,3383679),(1157,3121521),(1158,21270183535851543029125133690326450256),(1159,11363716799950764785693),(1162,140203907670214),(1163,105014904504479),(1164,119302649348148),(1165,140204712886460),(1166,4280068014048962846740),(1167,16174997705),(1168,38689205319407381590458400),(1169,3137889),(1170,38387896287281850679427103),(1171,122060220833927),(1172,111229919670204060412805168),(1173,4990047236500344324700459673108615),(1174,15503917257),(1175,1008925070632681544),(1176,93394242440680211672268880),(1177,38387305919405100231991316),(1178,15503990985),(1179,3416405),(1180,2596435660676447550407540109606932),(1181,8560262144832222838920),(1182,15385107004170954899476),(1183,3449173),(1184,3468267136524231106586),(1185,115465033922674082192277591),(1186,23690027040),(1187,76171440408281670649290953),(1188,140204713017532),(1189,8302007725051375820960),(1190,314468809833471633322033012780),(1191,139104395952316),(1192,262470492037476332793191841836),(1193,1013431976714764445),(1194,3416373),(1195,15571099863),(1196,10367592619970448998420),(1197,8892344075504718635209),(1198,25692699239112873404039188),(1199,123314603042287727034376258),(1200,3514709),(1201,3383655),(1202,2695479),(1203,4722803383715915964448),(1204,940873120095352198416701169733),(1205,3121461),(1206,38690238463179045388828701),(1207,93394242494730004807254076),(1208,123314344747336099095494722),(1209,2531625),(1210,1044959372659728548),(1211,135255501217993),(1212,841892318282227916377462054932),(1213,15571149016),(1214,2271904730338006202848682145497134),(1215,227055460081702),(1216,423386196279033876),(1217,3449161),(1218,2892105),(1219,2596405950115504647231149126713352),(1220,1148557009711120606),(1221,4686035998005317124127),(1222,67797767510158001028691497626867335197),(1224,124830667718256849698144343),(1225,3023129),(1226,1661885440325894180),(1227,2596457951153752811165353905881165),(1228,126035239624324992524320828),(1230,2596457951153752739105010149195808),(1231,57430876234641815261855886),(1232,139104396050648),(1233,2793801),(1234,1139538264241840329),(1235,9408911461862038028385),(1236,170428463489062),(1237,5152341178370962201361577613508743),(1238,3547447),(1239,3514711),(1240,2810167),(1241,9335160511064878760114),(1242,11879637126),(1243,1148555905367113890),(1244,38689795655752885721489440),(1245,66499000599473590939918484),(1246,1387155418031472676),(1247,11678310534),(1248,9076870068535266394286),(1249,111230030418220847813369929),(1250,169330495365156),(1251,104465417109565),(1252,2596457951153752739106110466129952),(1253,7010555477212431384733),(1254,130881752627246812132524070),(1255,3837283095438648672264),(1256,572003885477265439),(1257,15570935971),(1258,1144046262788087982),(1259,10469679125),(1260,572004986129915935),(1261,88521222914078),(1262,423386199231971366),(1263,423386198426689574),(1264,1108009767241474203),(1265,1715931938147852326),(1267,3514697),(1269,2596457951153752716569416604745736),(1270,38690238296525518076616724),(1271,4706078626515626063939712315990036),(1272,6912925769),(1273,5172564146903238229817440710402198),(1275,129757942939685),(1276,16510550217),(1277,1477242806694649926),(1278,93700827863180148449271858),(1280,316950433490412300864011780116),(1281,124524082349799007863873556),(1282,2596428236965737314757292803620896),(1283,3481929),(1284,2695449),(1285,169876694138888),(1286,12544348966810663755796),(1287,180871810416648),(1288,572010484694687775),(1289,900799097895395409),(1290,114852675792889672456642605),(1291,18858000422),(1292,1139534415682822360),(1293,163279624372232),(1294,1139543210366304418),(1295,135255501316309),(1296,1148557008704086178),(1297,15973802182),(1298,106390158162085375644442656),(1299,1661885440325894152),(1300,4280059003001081430036),(1301,436895897998622749),(1302,1842008535035191302),(1303,972895731307806868),(1304,1148557009711120574),(1305,2596428234849711257023324615229513),(1306,316951037953344634974104174639),(1307,1085498367650930864),(1308,4169292944324025286673),(1309,8523404687681584226503),(1310,1333127617007976486),(1311,13208364209916567248966),(1312,10367565622565296332870),(1313,1531292598621872157),(1314,628947897750361596845895303334),(1315,115457138711704186299146334),(1316,20804255763),(1317,314474553079809160784370073648),(1318,3137895),(1319,15503769766),(1320,106390195001530326931054624),(1321,12581147876616525348872),(1322,9076811514592278274246),(1323,13422952457),(1324,31435023117833409923285000),(1325,287234128858544322530955804692),(1326,16980566257),(1327,1148557009710866594),(1328,12544308441011691626564),(1329,17114529993),(1330,316951037621262697704135925808),(1331,9076843046387410083975),(1332,9335065929974206242976),(1333,8302007728900270194847),(1334,8302021240249377882269),(1335,423386199433322528),(1337,66497856896837421320347796),(1338,139105000104124),(1339,8855473099851636269140),(1340,8855401035659521876039),(1342,1747442840008957956),(1343,1477242805083996177),(1344,140204712763580),(1345,4722938502151641219159),(1346,62871559003799854343397511),(1347,911162559226249511320073068592),(1348,9408947495607328972962),(1349,1135039057157390385),(1350,1080990364070625329),(1351,1080980468465827889),(1352,1080973871395962929),(1353,139100905914530),(1354,9298271534214540787908),(1355,9076883579334148350150),(1356,6936768499818081550495),(1357,106390195064580722116526109),(1358,138004548583588),(1359,1139540462862368932),(1360,77078097798411661318832287),(1361,140204712845471),(1363,1540401502702059582),(1364,4280059002999739252756),(1365,130305886560388),(1366,14093889002892771991583),(1367,14093884498193632993367),(1368,4169459615997977436177),(1369,20804157447),(1370,1144034165945630846),(1371,62871559003799854209179781),(1373,1148521270884950173),(1374,53199119357155448965939336),(1375,106390195001530327400816672),(1376,18790744071),(1377,18791079968),(1378,15385134055458754699346),(1379,106390195055573522459525152),(1380,114852675792886372512530491),(1381,85771907383431),(1382,76773726314028768258408464),(1383,12101960436988187844616),(1384,981897982156251301),(1385,99135754568059523376398344),(1386,29058572326),(1387,153936527097876),(1388,12101532540045925842961),(1389,139104999874717),(1390,1914087019458641928),(1391,3579091736497408614429),(1392,115457138711704185225207870),(1393,1085497268139516093),(1394,72845418376549429549342860),(1395,1080983771162443888),(1396,1860050424959746098),(1397,981902380337037398),(1398,2596405950115504701278193147478024),(1400,10604437637),(1401,9408947495606255190178),(1404,1085471976418697361),(1406,995412079304810661),(1407,56628405862429),(1409,1400689311489990687),(1410,572025878662660127),(1411,1139543209493799074),(1412,139104396050652),(1413,19931766822),(1414,72544109484064626829803720),(1415,77078097884006442517938335),(1416,122408425186410819356295234),(1417,34087410860040),(1418,119688342092277903713206338),(1419,8228216247351033626654),(1420,120960709206164),(1421,65894242622850079749456006),(1422,20804591666),(1423,8855446076609772716231),(1424,106390195055573523063545888),(1425,132503634845858),(1426,32040297801484556246286402),(1428,38689795628729637749915668),(1430,66195625320336024197562508),(1431,153936527097873),(1433,9076843046387410583686),(1434,77078245480486929828659406),(1435,106390158108042179981680672),(1436,316951037953331118127237005344),(1437,14093889002893778731102),(1438,7707632599821125209438413417865249),(1439,1148557009375371469),(1440,9408965509455546138830),(1441,84931761757427600584441948),(1442,17114661080),(1443,1144046262788169902),(1444,9076770979996205047879),(1445,71334962276493468129329341),(1446,106390194929463386641268767),(1447,1148538315999994054),(1448,17114652879),(1449,1076486768202145926),(1451,8892407134143825543328),(1452,12987084341976450695199),(1453,12987084341976450539537),(1454,8302034751047723458720),(1455,8302007724501753921695),(1456,2576175539736601708340871393149008),(1457,981897982156275784),(1458,1130525566757953671),(1459,139105000104156),(1460,128453091209504457470115888),(1462,631424986976117399559463297158),(1463,1085495067505434800),(1464,188024743510103),(1465,911162558709718157058575302673),(1466,4990042280206309504225034221305990),(1467,1139529467276009619),(1471,316951037621262697704135925768),(1472,132506990731428),(1473,1783487581959700529),(1474,15839584452),(1475,15503753325),(1476,9076770979996407218326),(1477,140204712829085),(1478,15973802081),(1479,56826646987983072070380302455825514500),(1480,1139543212379775073),(1481,9408920465212465315952),(1482,1013429776953188487),(1483,140204712902846),(1484,990910679573217481),(1485,1013430876733325513),(1486,115457101795693091867050036),(1488,8892393620598513279152),(1489,38689205319407381858934816),(1490,1085491220154228896),(1491,1126035162276708530),(1492,140204511314015),(1494,990910679573217413),(1495,12987084341976316379165),(1496,68010268680581851062206621),(1498,153935184920605),(1499,1531277205324726301),(1500,61029741240372),(1501,227055460081726),(1502,990910679572709523),(1503,20804059155),(1504,8117540287063193264261),(1505,9335133486711153532949),(1506,1139548159376588957),(1507,140201759989950),(1510,140203907473567),(1511,972894631594893460),(1512,57181517570118),(1513,8892407130847169839230),(1514,20805312562),(1516,1139528917520195732),(1517,1139534415078768788),(1518,1387155418501308469),(1519,8302007728900203085969),(1520,21270183535851542438757256938066804765),(1521,8302034753247149416649),(1523,20804591669),(1524,29058981941),(1525,139104060465309),(1526,8265145769249180598430),(1527,126035239624308495621701677),(1528,131957436235919),(1529,85772041625732),(1530,1080973868241920017),(1531,108203546837467972772839462),(1532,139104396042441),(1533,871548476862218107113712123935),(1534,11544076423),(1536,118211795820692),(1537,8892344075503711551645),(1538,1044952225699930276),(1539,139104395993301),(1540,129757943185585),(1541,124830151204862554710745175),(1542,111225898279995991260733488),(1543,38690312250162487656620070),(1544,4612122914325990211604),(1545,115460643597584540124455015),(1547,102763306875732796166021140),(1548,500916914270852575423036879101699709042754),(1549,1261023839924658184),(1550,609138741206458775317889220742),(1551,9076843046386605293731),(1552,1148522919883980959),(1553,106390158108042179981795401),(1554,1013429776952729733),(1555,1022438075987951764),(1556,1085495065357164625),(1557,17614238560735380151456110419145769004),(1558,108202698242201285311119367),(1559,140204713033950),(1561,16576921702),(1563,1008926177124515936),(1564,279808000370424893023302664236),(1565,855787295105851537),(1567,116558701961237),(1568,767554863326387012109378666500),(1569,2150173130585465956269840052797468),(1570,262470492295739760873408970758),(1571,9335070436322008604836),(1572,71335183664443400249737413),(1573,9076870068535266394151),(1574,1612349146718330950),(1575,9076870068535266394247),(1576,93096623248316213114609684),(1577,170431215026229),(1579,1387137825308385300),(1580,129757943185580),(1582,153933708402696),(1584,1139531663682060445),(1585,309519165997544756919495245870),(1586,140204511707326),(1588,93695662027146852265459733),(1590,132506990731460),(1592,37783433354946639397535773),(1594,1013429226996031622),(1596,2576128492272046993798198600974340),(1597,1333122669205651492),(1598,6936682918229545033761),(1599,18791079956),(1601,436883251265789960),(1603,106390195064580722184085584),(1604,9076811512392852299977),(1605,139102986543292),(1606,14130782491039117271102),(1607,1035947774888738918),(1608,1080952431926181916),(1610,139104999809181),(1611,88517128732700),(1612,1148550412036989090),(1613,119860593524788),(1615,609138741206458775317889220741),(1617,123151745458197),(1618,129757943185549),(1619,131948912222229),(1620,900806797362266145),(1621,9408924972659376521391),(1622,18790735889),(1623,1139538264241963181),(1624,9371648620262064889941),(1625,911162558709700142109169156143),(1626,9335034403677772824780),(1627,1842018981268070406),(1628,115457138711704186298810415),(1630,76473118397805574242238596),(1631,76473118397805574242238599),(1632,235851553103957),(1633,594283460661206683532781674650),(1635,139653614125128),(1636,74357830281905344559308966),(1637,8486484173537817460935),(1638,93998262597091913911255060),(1639,1139534415481471191),(1641,4722803382616874172447),(1642,1013431426018943123),(1643,140204511576223),(1644,9408965430831403950132),(1646,115457138711704182876135463),(1647,623994323909315716578583052420),(1649,9298239987020003795016),(1650,9298240000214143328352),(1651,11363757363133736697901),(1652,8302007727800893153476),(1653,135805256892580),(1654,20736901140),(1655,68010121106633660036661453),(1656,519972726879294641108721792209863859257388),(1657,111228886940776205038501992),(1658,2535563671855448907461402672087084),(1659,38085074311364760010285086),(1660,767560909431238123600568746014),(1661,15503040581),(1662,911193689102998077268252295237),(1663,12987084350772745043985),(1664,557138912105542943020330582088),(1668,96767761178685),(1669,37480611401557445557133340),(1671,124524082295756912920952912),(1672,4685981958111478079561),(1674,37783470270965980770877486),(1676,140204712648866),(1677,9408979025753060130978),(1678,140204712886429),(1679,11363716796102272516101),(1680,1148557009710866622),(1681,9408852906269178667168),(1682,4103511359879034376757657827126801516070387756),(1683,954851637325955088),(1684,3023159),(1685,28412966877263662927986708),(1686,51682885673013),(1687,9335065931624211546271),(1688,16510623945),(1689,139103456428220),(1690,37783211899442161298677780),(1692,1148540514956050484),(1693,9076879075726534115412),(1694,139104396042404),(1695,23689691156),(1696,1148557008704340130),(1698,194068701511700),(1699,9335065932723455115348),(1700,1540282755446333513),(1701,14905446626656480772125),(1702,11363716799951167463444),(1703,13208364209916567166983),(1704,68010121088617062100770900),(1705,628941247698974383220416831623),(1706,11474451344426820943934),(1707,15503990997),(1708,132505446981795),(1710,1035942826683719814),(1711,15503892681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569906 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c644f1887f1041 0x3d429681710b8a 0x1654090882701e2 0x15cc118824303ba) (w 0x194c32a827b0c02 0x1f4413384b70276 0x19842f687ed006e 0x91c41281a9105a)) (q (w 0xde1bd809d02ca 0x2edc1f78a510831 0x24fc39988f91582 0x1df43c083a50d26) (w 0x11143108a010f06 0x1662f386610266 0x20f45638d450529 0x1b9c33883690dca))) (q (q (w 0xe942f386610266 0x2b040b78a1680bf 0xda424c40778ba2 0x17c00d8ac71642) (w 0x4cc22283a300ee 0x1642aa8c110cc2 0x99c25b86530c02 0x18ec414881b0fa2)) (q (w 0x1ecc09983d70bda 0x209401b89d7013a 0xef40d0401b848e 0x1a4c4738737047a) (w 0x31412982570d16 0x179c4eb801b1552 0x4cc22288291036 0x209433080370f66)))) (q (q (q (w 0x1ea00dc09d048e 0x232404e805987de 0xbbc5b6405f9a7e 0x34e45a78613097e) (w 0x186c112817708e6 0xeac20085ed013a 0x26c02f407b9192 0x111400d882100f6)) (q (w 0xdc3d98133013a 0x20b200dc247104a 0x1a9202fc01b08ce 0x28340b183a500ee) (w 0x1a2c34789370d5a 0x14bc4eb80cb0526 0x207c41080571456 0x5c402f84070802))) (q (q (w 0x6c41684dd104e 0x206c12388250266 0x6e01b87b3013a 0x290c387869318fd) (w 0x1ecc04e805f93ae 0x208400d8823006e 0x4cc69a407b903e 0x1ec207882513ae)) (q (w 0x1ecc04e88210bce 0x1ee00d8823006e 0xee448c894507dd 0x2094099809d088a) (w 0x1ec01b87b30816 0xe7412889a6810b 0x15c4f888270b0e 0x246400d88230bfa))))) (q (q (q (q (w 0x102c41281330772 0x20b403d80370f66 0x1c1c40f407b810a 0x1ec08a882713e2) (w 0x28a2042c01b1046 0x20842f383a113ae 0x6c40740939046 0x3c62f6872700f6)) (q (w 0x207a07ac5ed1a61 0x3c441241638fe2 0x1a4c39b805881e3 0x184c239809b0db6) (w 0x23ec2ff8cd90bbe 0x111409980930772 0x21441680f10982 0x1ecc00d882300f6))) (q (q (w 0x27430d85ed006e 0x26b438a879a8037 0x15cc55787910f16 0x1e640fa83930b76) (w 0x20b434485410ade 0x209c0b88a8312fe 0x120404e865d125a 0x2e7201bc01b1062)) (q (w 0x27430189af0f1e 0xdc0b140598902 0x95412c823e806f 0x5c42ab821700f7) (w 0x26b441386210c4a 0x1e443c481c311ce 0x20b41628b9d103e 0x20a42f380a70c8a)))) (q (q (q (w 0x20c404e865d0c06 0xdc41185f10036 0xdc42988aec810b 0x191440f882d00ae) (w 0x5dc14785f11802 0x197404d80851042 0x208c00d8831013a 0x6642de4085806e)) (q (w 0x21341df88208127 0x143415585c10b9a 0x1fcc0b8852d189a 0x1d0c40f81c3104e) (w 0x1e243c58371126e 0x20b410c8b9d099e 0x197430180850c8a 0x17c400d8831013a))) (q (q (w 0x3132042c0371046 0x12d441540a78556 0x5c458287d101e3 0x209c1678a4e82c7) (w 0x1dac06d892702c6 0x2c641e68bad0162 0x111441087b30756 0x17c404e842f087a)) (q (w 0x624153881c81b7 0x64c2a98c5882c7 0x167c1b88531121a 0x207c599857306ae) (w 0x14d427a8b8d105a 0x179c00186450386 0x11dc2c881631042 0x1fb42f884890fa2)))))) (q (q (q (q (q (w 0xdc41180db010a 0x6c41886030cba 0x27343c54163813a 0x16a20b2c6430f22) (w 0x1dfc4a6875f03c6 0x17145b0862106de 0x59412a825918c6 0x191441687f30a5a)) (q (w 0x12140b1882702e2 0x17c406d808508f6 0x20a440d80371046 0x6c418865d0c06) (w 0x323445a4037813a 0x36e2c58b8c810b 0x94413d81638486 0x1e643d981f5010a))) (q (q (w 0x2b0c2b781270266 0x27c44138c0b0d12 0x100441184810bfa 0x6c418865d0fda) (w 0x1eca0bbc037013a 0x49c099827b0486 0x1fb42b9858b03ae 0x2e3400d8831013a)) (q (w 0x1ea0c4c1771042 0x22f44b381b30266 0x179c32e860311d6 0x5c44f1407b887a) (w 0x209c2b986250a5e 0x2be40c485bb0462 0xd8c1b9879903ea 0x20a412d87d100f6)))) (q (q (q (w 0x10f42f3865d0c06 0x17f404e81771042 0x1ee00d8831006e 0x49c31281f5138d) (w 0x2d6c51288e70f32 0x1ec45a88f70f12 0x10f42f3865d0c06 0x20c404e81771042)) (q (w 0x364090407b8036 0x2be4121838100da 0x6263f681f5027e 0x1ecc0c481350f31) (w 0x251426c41998266 0x275c4f541a186e6 0x1e6457c81890462 0x12243e881990342))) (q (q (w 0x1974301807b08ee 0xdc2fe843d0bce 0x5dc410801b1062 0x23ca03dc057013a) (w 0x242431086430aa6 0x180c345868911ce 0x195c1c68c9a8313 0x18c572811901b2)) (q (w 0x9cc13887ed122e 0x3ec04d80c68233 0x4cc3d980630232 0x9cc13780571586) (w 0x1fb424487d1122e 0x1ec12882710312 0x19742f3843d0bfa 0xdc0bb8821013a))))) (q (q (q (q (w 0x68208cc01b1062 0x197408c8799026a 0x208400d8831087a 0x133a08cc09d02ee) (w 0x239c39986211852 0x46445a87890f1e 0x17f403d825104e2 0x6c418865d0c06)) (q (w 0x208421e85e7006e 0x2be203dc09d02ee 0x1e043cc86250462 0x24846608251026a) (w 0xe8466987d1101a 0x179c21e88230902 0x1ec40f8919080e 0x6c418865d0c06))) (q (q (w 0x22e203dc037013a 0x101c411848100b2 0x190a02cc81f1232 0x197430188ef1772) (w 0xbe46224119813a 0x260c524854f0526 0x1e443c589ad0d62 0x2c544a686a30232)) (q (w 0x206c31085550aae 0xdc432e86031052 0x10f42f380570a62 0xb14242847b013a) (w 0x18fc631890c82ef 0x242408c825504b2 0x11ec24281770eee 0x206c2f3843d058a)))) (q (q (q (w 0xdc404e865d0c06 0x78c2d741198a62 0x25343ac8c6302ef 0x214605825504b2) (w 0x2dfc2208433104e 0x208c24086d71a22 0x15c08c88210802 0x17f402c83710a62)) (q (w 0x20c432e88291036 0x20b401b809d0036 0x14c40bb403780f6 0x1ee240808480b3) (w 0x6c4188935030d 0x207a08cc037104a 0x20c404e81190112 0x1140ab40898036))) (q (q (w 0x14d427a8a230a3e 0x26d208cc5ef1a62 0x11628e851f008a 0x1e3c59d85730231) (w 0x1ecc0a388b9135e 0x274044842f0892 0xf5c01b8825030e 0x2082044c01b1062)) (q (w 0x61c04481579aae 0x6c4188037104a 0x5de5ea827a8113 0x84c10b81a703fd) (w 0x18a20c4c251122e 0x162c2a98119085e 0x9ec118824315c6 0x31fc05080ab0312))))))) (q (q (q (q (q (q (w 0x103c40f8a430f66 0x1a4c49b88e7022a 0x22e438d8713135a 0x180c3f688291036) (w 0x287c41085e707ae 0x22432d882d0a6e 0x20c40c385ef013a 0x66601b88250036)) (q (w 0x5a42b984f50a3d 0x1e3c12d83ed0c92 0x22e438d89af135a 0x208430181990fa2) (w 0x196c4168537143e 0x61c2f7809d0112 0xdc412801b1062 0x11542c48c9a8333))) (q (q (w 0x178c07e804508ca 0x275c12f80d70486 0x32b406387d10136 0x208445c871b0d26) (w 0x61c2f78537143e 0x1443f68b2303d6 0xdc41281f50f32 0x22432d882d0332)) (q (w 0x3f600d8831013a 0x5043d987170fa1 0x287c41080fd028e 0x22432d882d0a6e) (w 0x20940c385ef013a 0x22600d8831006e 0xdc412834b030d 0x201207ec01b1062)))) (q (q (q (w 0x27544e041998132 0x47c09084cd00e2 0xd7c266811c8343 0x98c4e0859f13aa) (w 0x10ac30c411d8342 0x26411589e10bca 0xee429a84f5023a 0x1f440a084770c36)) (q (w 0x3f441180890922 0x20940c385ef013a 0xb6400d8831006e 0xdc412818702ae) (w 0x207a08ec01b1062 0x20c40c3811d126a 0x47601b88250036 0x241202fc05f0f65))) (q (q (w 0x13320abcc7f0cf2 0x6241ef811f0556 0x1c3c38289ad11a6 0x245c05f85168313) (w 0xc445d80051666 0xa3c622881d0786 0x28405581890776 0xe8429b81570136)) (q (w 0x50460185ef09ea 0x90c65280fe8063 0x464275858b0b62 0x17c0cc8031085e) (w 0x207c41085e709ea 0x47429b8ba5143e 0x122c24787d10282 0x208c04484770922))))) (q (q (q (q (w 0x20940c385ef01fa 0x186c00d8831006e 0x1fb4414881b013a 0xc61c28b6e8037) (w 0xde0f58a93160d 0x2441fa84250bc9 0x2542f2405f811a 0xf3c1e8841f0732)) (q (w 0x13d42fb83ab00be 0x2d3c25f82d280bf 0x245431e82d08113 0x2561d28c408123) (w 0x330c32c40a18ba2 0xadc1578c4481fb 0xd3447888d081ff 0xeac1f8411d86a2))) (q (q (w 0x68a0c3c5f10802 0x10345e7829f0bc2 0xc540c384708313 0x6661968397163e) (w 0x68618a849b05c1 0x346a0d3c5f514bd 0xaac28541a98bea 0x6ce1cf85cd07e2)) (q (w 0x133a0ebc1f51875 0xeea0ffc48506ca 0x2542109c0ab0dce 0x234144421988fa) (w 0x8f60c389270606 0x2b2a11fc48916b1 0x23c21642478016 0x4d4597408f879a)))) (q (q (q (w 0x9863098b348493 0x194c11081db1311 0x8f458c42218c1a 0x9961d58401175a) (w 0x2f82144c3651699 0x180c222865d0bd2 0xb0e0ed859e852b 0xa601483370551)) (q (w 0x267a162c0a9070d 0x97e09c885504be 0x22a2177c0a50f79 0xc9c20c42f987fe) (w 0x1cf21bdc3c1077e 0x54408438182b6 0xe161d889b2802b 0xc362c9830d001d))) (q (q (w 0x2be33680af13d9 0x3721c3c7af09fd 0x1f1c44083978742 0x20721ccc8731152) (w 0x13d43d783871556 0xcdc5c243878a6a 0x5245ef43378676 0xe760528c1a8677)) (q (w 0x15746368afd1a79 0x5ee29a817a8777 0x134c26b84331855 0x84c1a443ed8646) (w 0x22d40e58b3a8427 0xfbe06b81208397 0x521ffc8a30029 0x117c6a3441f9ab2)))))) (q (q (q (q (q (w 0x5ee284817a884b 0x2a5a215c5e90b55 0xec413444718a66 0xc629e803084d3) (w 0x47208bc40d022d 0x38c019411d8966 0x11ce2f48ce68067 0xf4a247c40d0d51)) (q (w 0x8ec05743d38592 0xc1e2a28306815f 0x251a213c015084d 0x14bc27c4499881a) (w 0x8a611487ee897f 0x2b12050c2830141 0x20ba141c5490a8e 0x2c9438044dd815a))) (q (q (w 0x104c31244eb95d2 0x32dc06244138c0a 0x12e064804b09f3 0x142e0fc85e90415) (w 0x143e2f4823b121d 0x14562ae8a9d14e9 0x6ec00782cd08e1 0x12aa0ddc5ef09ea)) (q (w 0x2ef2166c4610816 0x14ec4ab44718162 0xd0c0e384968957 0xf7c480821507ba) (w 0x125e0fc88db11a6 0x111c21b81710579 0x2acc10a83df07ba 0x24dc46d88d3077e)))) (q (q (q (w 0x179c1d0868b0d12 0x217228bc0ad03f2 0x5a40b882ab149e 0x236c469821507be) (w 0x2efa299c1f90742 0x27141bd817d199a 0x13429986c10e0a 0x2b428b8895018e)) (q (w 0x179c1d0883310be 0xf721bdc0cf10ca 0x31a15ec3df057a 0x207a055c04d0156) (w 0x16c535453386f6 0xe0c169405b894a 0xc2c2728b6507e2 0xb9a29ec5df0baa))) (q (q (w 0x3aa2b3c2e90faa 0x15044ab40eb893e 0x22640b88a3c8b23 0x12ac08888a91516) (w 0x474276459d880a 0x16ae2f88d308b53 0xcb6274832d09d9 0xf7a2d8c6790f89)) (q (w 0x85a2f0c8d313fa 0x1a1210bca3d0d9a 0x6841d587af19d2 0x1f142ce88750676) (w 0x1b4c36a86ad0d22 0x101441781f9042a 0x142416c89f11106 0x16ac43241a182e2))))) (q (q (q (q (w 0x34c4432459d8342 0x7e404e45f78342 0x333230cc171042a 0x12642e2887509ba) (w 0x22842d185750a5a 0x6844328171109e 0x17b4456859d1106 0x21d22e2c6190bee)) (q (w 0x18ae04d84dd179e 0x2f3c14f80210785 0x22a4432887505f2 0x842f58ccc8043) (w 0x186441785c50c56 0x220c2fb85d70bb2 0x130442788a10b3a 0x860d08865081e))) (q (q (w 0x68601089351131 0xbe601081111131 0x1a2429a84f50bc1 0x2b42f587c5199a) (w 0x17bc42788a103f2 0x21d404e859d8742 0xbe4202840b1106 0x8444c81a110ca)) (q (w 0x2762968a868043 0x6861d684511735 0x1f9a17cc1350f51 0x18c0f945c5825a) (w 0x15b414d8b8483e7 0x20544db86130d0a 0x1b044e2456d96a2 0x20740ae882f1322)))) (q (q (q (w 0x11dc25886850536 0x13d45a885ed19ae 0x2e342ca88650ada 0x296a2b6c021111e) (w 0x13742f0c5eb02e2 0xb4402184ba8bef 0x27541ab807103b6 0xc2c0018cde83b7)) (q (w 0x12ee27a81d91666 0xe8424084dd1a55 0x20bc0fc8021111e 0x18ae1688b328c33) (w 0x1f9c29a859d0ad9 0x34b4010888f0906 0x20bc44c8619115a 0x20bc42788a10bee))) (q (q (w 0x120432f8a828adb 0xc0614d83008b3b 0x36630980d901f9 0x269a07ec5eb1451) (w 0x12c432945f78b0e 0x344443246198c26 0xcc434246339132 0x1f409180830962)) (q (w 0x311203ec267069e 0xd241df83a3074a 0xd3e02b88b08663 0x11e4184895f0e75) (w 0x72a2bfc57f08fe 0x5b428641cb8902 0xab456945798af2 0x236c4698aa68c7b)))))))) (q (q (q (q (q (q (q (w 0x19361c584ee8c7f 0x5745278acf1039 0x1aac0c58c7b02d2 0x3012328c0571306) (w 0x2662247c647091e 0x2d4404846578b92 0x26411585e48123 0x8ae328875c8133)) (q (w 0x19461b282ad130d 0xa0232cc445175d 0xc943104017802e 0x5a192c441099e) (w 0x120c09688cb029a 0x7d41c98a84802f 0x1662ab80588cf3 0x982175c04f05d5))) (q (q (w 0xd640cf4261862a 0xafe18e82be833f 0x2baa0a8c15115b5 0x25a218ec45308c6) (w 0x129c5754359864e 0x66c00744a7893a 0x184c329419b84d2 0x120c4b345f38be6)) (q (w 0x10fc43a4681825a 0x1a8e22c89ba8d3f 0xd240e4835912a1 0x25843c1864315c2) (w 0x1b04364867d1212 0xfba0e4c6030cba 0xfbe42a81ef122e 0x1a96441856d10e9)))) (q (q (q (w 0x842ec829f0a31 0x17842878d3110e6 0x5c410a86cf12aa 0x294207884b113a) (w 0xcc1cc451983f2 0x7e428c88971abe 0x6c1ccc7c707ae 0x1154573451990c6)) (q (w 0x11dc5af84e91762 0x7e43ba8d2d0fca 0xe0c0d08ae68d53 0x21cc23084ef0fd6) (w 0x103c00d85190d52 0x2d74573451990c6 0xe6423284551726 0x6c28c88ab097a))) (q (q (w 0x220228cc863081e 0x146643185190b56 0x225a354c4ad04c1 0x6d40a746ab925a) (w 0x21cc14f8bcf12ea 0x120418888b90556 0x175c2ec85ed1156 0x1b544d7853f13f2)) (q (w 0x1aac0fc8171042a 0x8520a7c6271102 0x233c23986f30c6e 0x19f40fc8d2d1202) (w 0x10f41df870f135a 0x2b4067856d0742 0x103444088730bd6 0x223444e814f080e))))) (q (q (q (q (w 0x6d621e83be829f 0x189e05980b10701 0x6c4318519029d 0x146605687fc829f) (w 0xf74574810719ed 0x240411c86f3042a 0xe8421e81f90a16 0x1c3c33e8693135a)) (q (w 0x2b460b870511a6 0x32642de41078bd6 0x18de0fa839304f6 0x177445f8b5718c9) (w 0xa3c28385030ac2 0x1e8409a8051108a 0x18de3ff85410c6e 0x24dc50185590691))) (q (q (w 0x1d3c10a86cf11b6 0x21ec0b88581077a 0x180c32e89ef09ea 0x8d40ae8637110a) (w 0x142c4e284730462 0x21f421e80ad0a82 0x8c40bb455983f2 0xe4c2de85530c52)) (q (w 0xefc3d085c903ea 0x1a444b08783114e 0x1b04364867d11b6 0x10f408381f90ab2) (w 0x5de05685eb0a82 0x1a45188b571291 0x1ffc50e45598302 0x1a443a34637819e)))) (q (q (q (w 0x82c3de86c90266 0x7e431b8231049a 0x2b40bb86a5019e 0x5c443641778bd6) (w 0x18de240897f1816 0x188c19284730a99 0x18dc3bb86c10e56 0x180c32e808504aa)) (q (w 0x90c35281c50bd2 0x8c456f87bb049a 0x12040fc87fb10de 0x15bc3cf46ab90d2) (w 0x9443ec868915f2 0x197404283b50c6e 0x287435243b58902 0x21a43fd86ab076a))) (q (q (w 0x15662f685588c6f 0x1aae10a88dd0add 0x21b40fa81710f3e 0x1e7a359c5f704f6) (w 0x15bc04d80fb00c6 0x1a4406287bb019a 0x4b424188fd1282 0x99c48087d90daa)) (q (w 0x15043598251117e 0x32aa066c1f90ff6 0x1eec3cf82430726 0x2554348850f0ade) (w 0x5c410a86cf0daa 0x9d413785f710da 0x21dc2ac86a5019a 0x1fec43481f90c6e)))))) (q (q (q (q (q (w 0x25d2066c54102ee 0xf0a0bbc3b90046 0xa7c5e789750056 0x176431bc40d0a82) (w 0x334359c7b70bae 0x335a066c01b029e 0x247c06646cd896e 0x15843cb40cd829e)) (q (w 0x1b5e138891704c6 0x12044bf86890add 0x10f45a188a68dcb 0x21644648857015a) (w 0x178c60485530dca 0x2be4591879d01ae 0x1ee42f487f704f6 0x7e4301865d12da))) (q (q (w 0x35e29d8b050fae 0x188c23983250e99 0x1b0439582b9074e 0x25fc4ef89dd0eee) (w 0x215c46488590902 0x7e442f88330a32 0x5c432e86030bd2 0x8c436b80d68bc7)) (q (w 0x2c143eb853b0bc6 0x53c3fb885d02e2 0x178e31d80cd0036 0x90c06b8251181d) (w 0x1fdc5c685730b16 0x180c32e896d0f72 0x242430440d783f2 0x8e411a86c10392)))) (q (q (q (w 0x2b428c843d138a 0x21620e4c65d0bd2 0x72442b88c900f6 0x72632e885f1066) (w 0x23b22d9c5b31811 0x239c2a98a490856 0x1e443c48b81135a 0x9440e4864302ba)) (q (w 0x162c12185b304f6 0x5bc5c684f50ae6 0x1ee42f1853701ae 0x1fdc301865d12da) (w 0x53c0fc885f1066 0x5ea06bc0cd0036 0x184c5b141c98b0e 0x158445f8c65178e))) (q (q (w 0x2a242db85bb146e 0x178e29d85ed0fee 0x143c36486910db5 0x1fdc12187b9014a) (w 0x1b0c1ce460983f2 0x1aac3ce439d8a1e 0x190e0fc827b03ea 0xe34081845916c5)) (q (w 0x295c3dc809b00c6 0x2c4c28780c510ae 0x16f44aa869111c6 0x158436786d5025a) (w 0x99c45f8c530fae 0x1824321825104e2 0x5c42f1858f0b1a 0x1fdc29d81c910ba))))) (q (q (q (q (w 0x53c06b886703f2 0x2d8a06bc01b019a 0x11a42db85bd06a2 0x2c2401b855d08ae) (w 0x1fdc1bd88570a76 0x1b240998860806f 0x8c412688cf0f72 0x216446488570ff2)) (q (w 0x219429d8351806e 0x53c00d80cd01ae 0x11cc4b58834819b 0xb5c01c842081af) (w 0x178201cc38f1296 0x21dc45282d7815a 0x34c45a28c33041e 0x22422c7c54100aa))) (q (q (w 0x1e8a2c7c58f08ce 0x1f74095804703e6 0x9045798747018e 0x37423b85170f7e) (w 0x2b41d08d2d111e 0x21ac43c85ed0ab2 0x101c40188891122 0x7ce0fc858f081e)) (q (w 0x10142acc53310b1 0x216c43385ed0c8a 0x119a0f9c1f310ae 0x7cc42d88670816) (w 0x163e00d814f019a 0x1edc15285d702ed 0x3340f9858f0a82 0x45a0bbc01b029e)))) (q (q (q (w 0xe3c2a08d5f0072 0x247201ccba5081e 0x4341174117815a 0x17542ed869d0256) (w 0x2c8c69886d50f3e 0x8b413881f504ea 0xd6c3ec85bb04b6 0x45c3fd884716be)) (q (w 0x11dc2a080210bd2 0xe3c277841b085e 0xe44d08ba5081e 0x143a086c40f0a82) (w 0xe743dd41f39416 0x11c0fa81170f3e 0x8421085bd0bd2 0x117423283330672))) (q (q (w 0x7e42a0810d14d2 0x13bc2178ba508ee 0x24a086c40f071e 0x15041858339022a) (w 0x45e207838f09de 0x1e84348812b0185 0x8b40fa80470daa 0x1f6c2dd8305015a)) (q (w 0x2d7c1ad835510d2 0x43408b8aeb0072 0x13bc20d85410c76 0x12ac5d2840f071e) (w 0x43616b886a8073 0x19142eb85d90c6e 0x45444341179112 0x1544638879022e))))))) (q (q (q (q (q (q (w 0x1da40438000822f 0xe4c33c8ab70d42 0x1443d1813703ea 0x2ac3a38895018e) (w 0x223c06e85170f7e 0x2b406783a10fba 0x103443c886b04ba 0xe44448117080e)) (q (w 0x53c066805503f2 0x215a01cc1770036 0x21e20584050ab2 0x30c24f812b0fad) (w 0x1e7452b8d010136 0x254c17e87eb079e 0x1a4428787b908c2 0x85436786d512aa))) (q (q (w 0x176442e886502e2 0x215c50f8115006e 0x21c29d81f90a66 0x53c066803910b6) (w 0x255c42c40878036 0x216c0a7853b010e 0x8b201cc0cd0072 0x3363eb80879606)) (q (w 0x1ee452b80a503e5 0x7e409381470292 0x294676850e822f 0x2c7442e414983f2) (w 0x236c11688670392 0x50c3ce856f0d12 0x7e409381490f72 0x1e7452b839c829f)))) (q (q (q (w 0x1f5c09d813f0f72 0x7e408b885b029e 0xd4442d414f8072 0x14ec01b885912ae) (w 0x287201bc14f10ca 0x349a0a7c15504ee 0x260434880a50ade 0x1f6410a84830daa)) (q (w 0x211c436861902e2 0x7e443b80790392 0x9dc0938107076a 0x1edc13c803104e6) (w 0x145c3a340318a82 0x49c018886b1112 0x252018cd310f6e 0x11cc1df823502c2))) (q (q (w 0x24dc46d850b138a 0x17a4345868912aa 0x1e605681f910fa 0x21e4056843d018a) (w 0x101c352803110d2 0x49c3db8d310bfe 0x1e52018c0550a82 0x1e433687db114e)) (q (w 0x7e421e865d1316 0x154c6384079815a 0x21e40a38ba10f7a 0x7e4301817100f2) (w 0x1504434820f10f6 0x1e62f785f100aa 0x31434582830a2d 0x49c04ac0ad0742))))) (q (q (q (q (w 0x8ec12d81d482ab 0x5043dd87d9014a 0x5544358877028e 0xed443b41558bd2) (w 0x150403c8155020e 0x17c431b86a50bda 0x9dc01885d70bb2 0xe401b814f04f2)) (q (w 0x1a2c2e8893c8063 0xde05687471822 0xe62018c0310035 0xcc44b4079828e) (w 0x143c10a88a902e2 0x1a2c344895511b6 0x53e00d81f9176a 0x21cc3ab8d5f112d))) (q (q (w 0x120c2b78a6f0d12 0x32440a187e50f4e 0x1e4446814f0f8e 0xe4431801b024e) (w 0x1b7c44040398062 0xe601888630072 0x1e611686d1116d 0x55608f835d0235)) (q (w 0x256a0bbcc3f0035 0x90c53941f38936 0x7ae09d81eb1646 0x8be21e84450f75) (w 0xb4212ec00b18e9 0x13fc599835705da 0x64c0de800b1382 0x17bc0158167016e)))) (q (q (q (w 0x15c2015c53509ea 0x13d440e85010546 0x1c6205bc1670a6a 0x64c5a3859f06be) (w 0x9e6167892a84eb 0x1492141c2030709 0x1142dd42cf8776 0xbf62b88c5885af)) (q (w 0x64c0bc82d10616 0x13d44e0851f0a3a 0xb46054831682f3 0x19f438a87930411) (w 0x17a455787910f16 0xc5e4d18348860b 0xc2c19585bd0b3d 0x316401781930552))) (q (q (w 0x20e21a8c4ff1812 0x15cc1b8853119fa 0xd5629a84f5039e 0xd5219cc3391709) (w 0x333a1aeca070ebe 0x84447435f880a 0xe6620e88168727 0x1ef21ceca3512a1)) (q (w 0x273a1dac7bb019e 0x107602b89671692 0x21943f3812d1585 0x147e09387468843) (w 0x14ce32f86611159 0x150642d8407125d 0x211a2acc2d90071 0x21622c7c45b08de)))))) (q (q (q (q (q (w 0x2eb22dbc865004a 0x41c2b644fb89f6 0x80437445db819e 0x2ac1ef834313fa) (w 0x1a4c4698991112a 0x33341e0870f0e0a 0x179c1d080550a12 0x125a055c0cf0ada)) (q (w 0x1a240af8447086e 0x1543e2867502ae 0x33c2b685e70742 0xe442764157815a) (w 0x31c09380510f56 0x219c28b8095081e 0x34b4448847702ae 0x15b445280ad0bb6))) (q (q (w 0x14600d8885019e 0x25615483c319bd 0x31f41a442018006 0x1bb434989370196) (w 0x2ccc15582e70dea 0xa419a80950006 0x2074280802d051e 0x143c118815d0f96)) (q (w 0x2b402b88cf138a 0x7e443383b90bde 0x125e29a84f50c36 0x2784422812701f5) (w 0x22441d881a5087a 0x12ac2c58bd30ac2 0x22ac1478029066a 0x14c440e8501005a)))) (q (q (q (w 0x125c118815d0f96 0x15c46789c50a1e 0xee440c85ef015a 0x13d40fc886700a2) (w 0x219a07dc17b0a6a 0x3ec36486910f8a 0xa0e002828281f7 0x31642b48cbd156a)) (q (w 0x13d40c9819d0b2e 0x2ccc1858cbe8763 0x125e27a89d50b3e 0x14d40bd83b1059e) (w 0x22b402883b90bde 0x1440e1801b01f6 0x1446af887680a3 0x3ce23c80f281f7))) (q (q (w 0x70e0288d5710ed 0x154c2d386ef058d 0x14d40bd85010ae6 0x144011853309ea) (w 0x3ec43383710a62 0x22ac0e18891004a 0x1a245614025851e 0x11dc13d8991024e)) (q (w 0x179421682270446 0x36c0d2861713c2 0x2f4c2d985370bde 0x5ec28082a30ac2) (w 0x25ec44883c709ea 0x17bc0128537143e 0x14443b80231032 0x442012c0fb10ce))))) (q (q (q (q (w 0x14443b80fb8802 0x442012c025110a 0x14443b80250792 0xeac20083cc804b) (w 0x8c012881c8387 0x1ccc1e2402380a2 0x26442b98d0e804b 0x2e3a028c5ef039e)) (q (w 0x44c08041cf9a92 0x19e23580670206 0x214a089c3330671 0x49219cc4330c0a) (w 0x89c5cb43b18132 0x1121c2c4ad070a 0x462022c4f50b66 0x13d42f782d709c2))) (q (q (w 0x270216bc1110a6a 0x8e429143c58b3e 0x1386104842d80aa 0xc36186830f070d) (w 0x61a28bc1970406 0x125a291c2c9096a 0x14d42f78b510b2e 0x60c49485008bc7)) (q (w 0x1d7c106883902ba 0x1c3c385867d140e 0x17ac29883710692 0x18160db8c088bcb) (w 0x20228dc51b1039 0x182646a859f03ba 0xe0c1bc8b951635 0x16243d781ba8707)))) (q (q (q (w 0x31fc504854e8377 0xe5600783948c2f 0xe5231bc477030d 0x190e2328cd508aa) (w 0x19321cac0130729 0x2f7c1ca464d828a 0x19b60a2864d14da 0x13d40bc8c9f19bd)) (q (w 0x14d427a851a8cf3 0x1aae5fa87a68a37 0x11fc15688d70c79 0xaac23b85268c7b) (w 0x1a240b4863f1776 0x149e02b8ac31626 0x2e8a03dc65d00f5 0x220231fc479086a))) (q (q (w 0x2192372c863080e 0x2162374c6a5080e 0x217a377c40d0802 0x13e2379c87d080e) (w 0x21a227cc0551582 0x1c163778857080e 0x1ba6374840d10c9 0x6a420d8a810729)) (q (w 0x14241ff8d411442 0x2aa20d4c5a30c1a 0x17cc1da82510266 0x2a041ca845b0836) (w 0x6a46a08a21085e 0x2b43778b8d0b26 0x6c01987050bd6 0x168c011850907fe))))))))) (q (q (q (q (q (q (q (q (w 0x18d420d83948353 0xe22c9c60d1502 0x103c43c41a98352 0x6c019861b0b6e) (w 0x17cc20285408be7 0xc20d4c5090352 0xa0c65e45418b46 0x31642b48b630507)) (q (w 0x125c2f18193033a 0x17bc27a8535171a 0x18ec00d80330dde 0x101c42d81a90a82) (w 0x1416e4497880a 0x167c176819d0406 0x6a431d85ef03b2 0x2bac211860f102e))) (q (q (w 0xcc2f98b8d06b6 0x16dc29c84f5134a 0x2d9c00d861b092e 0xd6c575860f0836) (w 0x26942f98b8d0066 0x125c2db853909ea 0x48216ec01b0c36 0x1a4411687db0a3e)) (q (w 0x271436086c911b6 0xbb40ee881d02ba 0x2640ec859f0586 0x1bbc2f78aeb0c1e) (w 0x6a431d80330e0a 0x13d44d285f3171a 0x16dc5fc82dd0a72 0x77600d861b092e)))) (q (q (q (w 0x33c216ec1f90de1 0xd241e0843b0b92 0x26b449b879114c2 0x2074147870d0d9e) (w 0x233c4de81af02ba 0xb04527816905ba 0x1b9432f81dd067a 0x1545c6857317f2)) (q (w 0x17ac05686f303f2 0x17cc01981a90e0a 0x6c30d84970b6e 0x8842b484a68353) (w 0x80a0d7c7ff1206 0x205c0ec822304ba 0x183c2118b670c6a 0x137c08c835b196a))) (q (q (w 0x10440d7853509ea 0x6c01981a905b2 0x8b43ed41dd8bde 0x1b04161812511b6) (w 0x233c0218c4f007e 0x18d40ec823118ea 0x32d43078b670132 0x8c434853509ea)) (q (w 0x6a416c8411035e 0x7742f7801b0066 0xd5c625870c807f 0x293c0b4870c8087) (w 0x233c36088db0086 0x13d42f786350462 0x6c01988690a6a 0x27440a087da824b))))) (q (q (q (q (w 0x6942cb8119024e 0x1ffc01f81250c22 0x14d427a8caf10d2 0xb6420881af0046) (w 0x17bc00d80330352 0xfc2b48c58807f 0xfe29a84f5195e 0x14d427a8c491709)) (q (w 0x4962f1851c8233 0x271436088db0086 0x14d427a85ef02ba 0x10e00d803310d2) (w 0x80c11381550fb5 0x2fc4d68817045a 0x14001870f076e 0x207414782a90692))) (q (q (w 0x46431680990086 0xeec18e88d90046 0x10bc229846309c6 0x21a420880ad007e) (w 0xb6400d80330bde 0x26fa01fc4f50352 0xd5c2cb8a4f17fa 0x2074575856b0087)) (q (w 0xf2422b8469170a 0xfc2058879171a 0x18aa08cc01b0066 0x2e9a0aac4f50006) (w 0x59a0d2c3ad0c1e 0x17bc657804302aa 0x6a416c853509ea 0xfc2058879171a)))) (q (q (q (w 0x10e08c801b0066 0x1c343698a07058d 0x2e341ab8a4f02d2 0x6a45c8888106e2) (w 0x6c019840b10f2 0xfc021881d051e 0x80c1228634835f 0xb642f7862b0016)) (q (w 0x183c0d2853509ea 0x10c28d81af15d6 0xcc2f7803f0232 0xe52019c1a90036) (w 0xb3a01fc45b08de 0xcc20081a905b2 0x46614183948087 0xccc0c989030789))) (q (q (w 0x4642b48b8518b2 0x10040d482d90bde 0x10c29a84f50066 0x167c1c283948233) (w 0x17bc62c89c10ad2 0x6740cb853509ea 0x46602180330232 0x10c08c8a3b0249)) (q (w 0xb642f784f50a6a 0xcc20084050352 0x10e0ca86d48067 0x46622b84690729) (w 0x4963c889ad0459 0x1f12019c0330221 0x69610a819591ba 0x6a60fc80550aa2)))))) (q (q (q (q (q (w 0x6be36486910f89 0x8b202dc14100b5 0xc9c15e4195832a 0x1054444895d077e) (w 0x34b408383a11566 0x236c05685e903f2 0x1b244b086c111a6 0x33ec31041d9938a)) (q (w 0x19f44b087830692 0x27bc0ae820d0d92 0x10f42f4853903f2 0xe433084f5015a) (w 0x21e400d840d10d2 0x24b43748407081e 0xbf20eec2d90066 0x50c28d8501037e))) (q (q (w 0x229c4e287a102ba 0x236c349867d17aa 0x18740da8a030e1e 0x198428c81dd0b92) (w 0x2b427a80390b46 0x21e443487bd087a 0x1034207853903f2 0x24b437485e9080e)) (q (w 0x6fe00d82d90066 0x207427a828f0155 0x764083815d1112 0x6c2f78509015a) (w 0x24b4374840f0a72 0x2ae0df82d90066 0x4b4041825f0fb1 0x15bc062879f024e)))) (q (q (q (w 0xf410a86d50d22 0x293c59984cd02d2 0x17bc17b82ed05f6 0x1fec29c801b03f2) (w 0x13d43dd840f10d6 0x88e496840d0156 0x31414584c91679 0x264434887830556)) (q (w 0x1b2433e8b3311a6 0x59c10680030d82 0x20742a981bd02ba 0x7e42f78223170a) (w 0xcc37485e90a72 0x21ac0df801b05b2 0x103405584f5081e 0x16544f94223925a))) (q (q (w 0x1f6423b80230272 0x6fc46583e10622 0x21ac5c687bb0ff6 0x24b420680ab081e) (w 0x19f42708214844f 0x9162f481f9135a 0x165461089b70761 0x1f6423b802300ea)) (q (w 0x232c1f08311044e 0xc05f8b330556 0x14e42f78167000a 0x21ac5c687fb080e) (w 0x91438d84f5081e 0x88c04f80a902ba 0x6fc20680ab10de 0xb64019892d0dd2))))) (q (q (q (q (w 0xe6408040758036 0x184c00580990406 0xa6c1768ad11666 0x6e40118b8516a2) (w 0x1d45578197037a 0x5743a082450f22 0x1ba420385390bde 0x21bc0df82d90066)) (q (w 0x2e342b984f50f76 0x1034055840f10d6 0x2a404f809b125a 0x1fa03ac01b0446) (w 0x72417e86ff0c0a 0x15bc557879f0046 0x1b544d686910f22 0x2ccc0b4803d042a))) (q (q (w 0xbdc17682fb149e 0x1d440e851b0a02 0x21ac5c684f50ae6 0x7e42f781bf0156) (w 0x103420785390036 0xb64019892d0dd2 0x21ac0be81d880eb 0x142436d8215018e)) (q (w 0x236c052840d081e 0x143c36486910d82 0x24b437481f900ea 0x26600d82d90066) (w 0x21a40ee85c90369 0x1b244b0809910f2 0x17a403a80a50a1e 0x103c20684070dd2)))) (q (q (q (w 0x6c0fc82d9125a 0x52400d40758066 0x1a4456b40998266 0x2ae019807510ca) (w 0xcc03a805710c9 0x5f6147881c8203 0x27140ae81011092 0x26443a80ab0d92)) (q (w 0x6c05280330266 0x1a4405280c68157 0xe4c080c50f0d92 0x6c0fc80330156) (w 0xa3c5c38c708373 0x112406e83490b92 0x143c3648961014a 0x215a06ec01b03f2))) (q (q (w 0x1d40dc80dd00ae 0x2ae01980ab0726 0x21e206ec57b1299 0x2ac088840b0802) (w 0xcc04c88828373 0x2ae05580fb0372 0x13ec0fb85230179 0x10042f780050006)) (q (w 0x201408f41b98756 0xf941f583e70586 0x47e27a84bb1476 0x90c0dfc60504f5) (w 0x165425b82671542 0x1d42f7813b023e 0x14d427a8033102a 0x5f60ae817c823f))))))) (q (q (q (q (q (q (w 0x255450389c5058e 0x4b4062868b0d1e 0x168c1b8811f0fce 0x2b403a88650982) (w 0x44400d803310ea 0x2e0208fcb8d01f6 0x9ec48b856106a2 0x28442d987e70276)) (q (w 0x9f42c580230486 0x205400d811f1152 0xcc07d887500ea 0x1f245c6853509ea) (w 0x34fc563411f8066 0x776586860883b3 0x17c238846b0025 0xe940af81a880bf))) (q (q (w 0x2aa4514803704a6 0x10f405685e9025a 0x6d411a80a08447 0x24dc46d88cf08e6) (w 0x1f14345868912aa 0x28605685e903f2 0x6d6453868d19fd 0x99c12181bf136d)) (q (w 0x14d427a85950d9a 0xd4428041bf8276 0x89e29a84f500ea 0x1584121891703ad) (w 0xb240ee41d78b16 0x17bc0eb84bb0dfe 0x14d427a80750066 0x75e0df82270276)))) (q (q (q (w 0x2a3c298822b0b4d 0x90c54c41dd90e6 0x774022858b0ac2 0x154c0eb879f06e6) (w 0x6fc011865d044e 0x14d426085ef0276 0x75e3fd8b8d0ae6 0x1d7c439866106a9)) (q (w 0x8c34781c9140e 0x1f6409680871586 0x47c00d87bb03ae 0x21020ebc05701f6) (w 0x227409682230526 0x77621e80ad0fca 0x5742a989310419 0x1794147881d170a))) (q (q (w 0x7e433083710a62 0x15cc29a84f50bd2 0x10f400d80ad171a 0x19742a986c48457) (w 0x7e401182270c06 0x2e3429a84f50bd2 0x91621e801b015a 0x9f43e381bf03b9)) (q (w 0x75c115824507fe 0x3ec08f801b0a12 0x215a0ebcb8d09ea 0x1b9a0eec075048a) (w 0x1dc243836f02c2 0x3f445981d9006e 0x7740df87d7025a 0xe4056843d0cc2))))) (q (q (q (q (w 0x215c42f87f70f72 0x17a407d8b8d03ae 0x2ac03a801b023e 0x1d41a5885a806f) (w 0x27140be82e681f7 0x1a2c3478955140e 0x6bc07d40fd8036 0x4ec596411f8036)) (q (w 0x3f4298888c82fb 0x6543e280230392 0xb2461b817d0fba 0x2540018b330556) (w 0xb440e851b0052 0x2714467815d0462 0x17bc3df8057023e 0x3ec1dc80750066))) (q (q (w 0xd2c29a84f50036 0xf4c02f87688053 0x10041d581b904f2 0xd2c401886b0f7e) (w 0xa42f784f50a6a 0xb632d80788053 0xa605580370051 0xac001817f0205)) (q (w 0x119428d8337183a 0x1d4019867902f2 0x2ac01487bd028e 0x44429a84f51aae) (w 0x157c100402b8bde 0xde16b8227183a 0x13d429a802b0122 0xcc2f781471aae)))) (q (q (q (w 0x2ac01487bd00ea 0x2b0c1ae868e8057 0x8c048888100ae 0x220c00d87db010e) (w 0x216401588790066 0x2baa02fc02900ea 0x18642088003070e 0x2d441338111183a)) (q (w 0x14d427a80750bde 0xa40158879171a 0x5a46a98a4e812b 0x236c480821504a2) (w 0x17bc60e8ac30d12 0x1d442c801b03f2 0x21e45c6853509ea 0x2ac3de813b0056))) (q (q (w 0x17e02f80950052 0x90c1e586a30375 0x19142c583c30822 0x49c05587bd0ffe) (w 0x4b43ed8c1d0006 0xac43c8b8d0a6a 0x17bc27a802900ea 0x2dc1f7827481f7)) (q (w 0x3ec0ed84bb1356 0x25460e800300d6 0x4b409a87db0f42 0x1d401985ef024e) (w 0x13d405587bd0ffe 0xac43c8b8d0a6a 0x24401140958052 0x17c330865d1102)))))) (q (q (q (q (q (w 0xcc4418075012a 0xa6014802b10f2 0x17a4311896b0a15 0x29141ab830c8057) (w 0x65c1018193149e 0x2c0198003016e 0xf5c03a8535183a 0x17e2f784f50052)) (q (w 0x15bc3ce81431579 0xf410a86d50d22 0x2dc302805f02d2 0x1ee460e800314ce) (w 0x355c42d8099171a 0x7e42f7837b10ae 0xa41eb80330036 0x1d429a84f50b46))) (q (q (w 0x314361850a812b 0x19a408484168157 0x58405182290752 0x1ae463486970cea) (w 0x240446980550d6a 0x7e446d821502d6 0xe846ab886e8147 0x7e44e18ae91112)) (q (w 0x113207dc0290036 0x1c8c279857f0632 0x27c335866f0ce2 0x2ac0b086250aaa) (w 0xc6c3038bdd0856 0x2acc07d80a3046a 0x1d7c39b850f08e6 0x1a4c4aa88e711b6)))) (q (q (q (w 0x32434586890d1e 0x142404a80570a62 0x168c01481f900aa 0x310a07dc01b0bd2) (w 0x159c1d38839055a 0x13cc3708767052e 0x155404f866f0cca 0x10ac28581610c4a)) (q (w 0x8d418d860717ba 0x281c2398ab30146 0x1a3c4aa88e711b6 0x7e402a868b0d12) (w 0x3f629880570bd2 0x29fc2d78329052d 0xdd42988a070ebe 0x1554226410383ca))) (q (q (w 0x40c3bf842b0c4a 0x181c11a85e9026e 0x11042aa890c8207 0xdc431e85850df6) (w 0x1b843b383a70206 0x1a843a8872309e6 0xb14335866f0cca 0x2404559825504a6)) (q (w 0x17a40fc805511b6 0x27c3e2853100ae 0x63c07e8c7f0152 0x1a1c53e41038c0e) (w 0x42631e84331072 0x19bc1ee84f30215 0x113415a83a70826 0x189437087210ace))))) (q (q (q (q (w 0x1c942d2818a8217 0x42c33282b502de 0x10ac31285550212 0x40c3bb86a70dd6) (w 0x7e402a82350c0e 0x1f1429880570bd2 0x3f463f80a9013e 0x19ac15a85668207)) (q (w 0x1bac0c58b830dc6 0x15405185510d4e 0x31ea084c53100ae 0x78c0af847312e6) (w 0x27c084410b8a62 0x40c63f80a90f8a 0x40408585e901fa 0x243207ec1f900ae))) (q (q (w 0xa41b88051098a 0x14607d801b0bd2 0x146c056815d0ce9 0x22246ab867910de) (w 0x151427a853500a2 0x14c407e85430a92 0x1d401985ef0a12 0x17a42d1802907ae)) (q (w 0xaa028c0fb0036 0x12741ca402b8476 0x3f632684e90fd6 0x2af2015c0a50055) (w 0x1ac02080b704be 0x307402f800314ce 0x2e343dc87d70f3a 0x216c099812d026a)))) (q (q (q (w 0x215c27a85351aae 0xcc00d85ef06f6 0x5401483d700ea 0x14407d81270b46) (w 0x14d4089867880a3 0xf5c03a80330bde 0x1ae6ab85a30052 0x192c1f181770ce9)) (q (w 0x2e1410182f3102e 0x59c0de83b7032e 0x146c005800302ba 0x2d4433c862b061e) (w 0x1ac27a853502f6 0xf5c03a80330bde 0x6c2f485a30052 0x254028865b0046))) (q (q (w 0x4a4055406b9aae 0x5dc3dd87d90476 0x2dc005851681f7 0x40e5a881550c56) (w 0x21ac27a853502f6 0x254035888902ae 0x144330865b0046 0x1d4019801b0bde)) (q (w 0x1462d1802907ae 0x2a2c299813f00f9 0x1a4451e83550842 0x18143568a070ebe) (w 0x85405b86d30daa 0x10401e800314ce 0x15c02f8c1d02d2 0x168c00d81f90bde)))))))) (q (q (q (q (w 0xf5c352807510ca 0x2e3429a84f50052 0x10601980510726 0x149a028c13b04f5) (w 0x17dc12882670b8a 0xe4c01485ef0b0e 0x22a429b807510ca 0x8b202fc0330082)) (q (w 0x1ae3f3842111ba 0x1f624084f51321 0x19c0318ae50d09 0x90c57c86a3122e) (w 0x15bc3d481f501b6 0x1ac09d807d0d12 0x24cc04d80a50f92 0x22a429b805f0046))) (q (q (w 0x205443288a10d4a 0xcc00d85ef0726 0x10401483d700ea 0x58c022827a80bf) (w 0xf5c2f78075183e 0x26c4114406b8052 0x2a402a86b518d2 0x1f0c29b806a80fb)) (q (w 0xe463f807d113a 0x6c02f80990082 0x15bc23987950052 0x6c0fc86890d82) (w 0x1974178805f0132 0x96412a82510902 0x1ae02f802900f6 0x17a411c81b10c45)))) (q (q (w 0x31c39f83de812b 0x174c349871312c2 0x2b41d087030e02 0x222429b8a1f10de) (w 0x7e42f78547113a 0x6c02f85e90082 0x13d401b40998052 0xa41eb80750066)) (q (w 0x5dc09e85ef143e 0xde2f78a1f18fe 0x143c2f484730145 0x240412a80a383f2) (w 0x1a2c344895511b6 0x1ac04c801b006e 0xa402f80230c06 0x6f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1966243),(11,6937277362911205783909408464011295),(13,52),(15,7674638256168252850309),(16,16913277052),(17,17047543934),(18,106692426510474429296189460),(19,9076784491345179041942),(20,1892438),(21,4722929499900524011549),(22,4686036006804363059231),(24,16174153800),(25,2072807),(27,76775681921134602841481289),(28,917576),(31,1139542661952815261),(32,1892465),(33,20871020552),(34,1108018015055438001),(37,15090697706924220629024),(40,855787295105867933),(42,67),(44,111225898334040834915770413),(45,1013428677844246687),(47,1892476),(48,463910897149280263),(51,527424421231330254857652379796),(52,9408979023553701060770),(53,127004264357985),(56,609136323133382041685091147919),(57,1139534415213011077),(58,1892553),(59,5570297863),(60,4722938508748106670111),(61,572025878663061566),(62,2150168177011292778920954349060117),(66,4722938508748106948670),(67,572025878662783007),(68,5172623584951930333818784113606856),(69,15827675737901775355923),(71,340319257460493890709275695937201821098118),(72,1148550411634524360),(73,76775681939149551442723022),(74,940927521867928835266619785261),(75,9076798002144061571207),(76,1040398591313313865),(78,111225898343048036049805360),(80,37782843009596686133010436),(81,1022631564349997881334673391669),(83,1612398075388428391),(85,562982942327177236),(87,576529477484847133),(102,60452120723884629616558133),(103,16979255381),(105,47525620721578902731620967330032533518),(107,38690238463176296609759277),(108,42374132432687432042684275709155991709),(110,2576145827664243249198766473338924),(111,14093884498193834295327),(112,60450460408816211336028227),(113,16979599447),(114,7379269648765816537155),(117,8302021240249243664543),(119,12987512200983682351136),(120,1004420928699408543),(121,188022998655063),(122,17114603721),(123,62870636581021727692275848),(125,7822131141764270686261),(126,631421963886746561794349965457),(127,262474421489152474352848510994),(128,562979093835128840),(129,347129889931291503541684528005845322735816),(131,563003285574426677),(134,554661214579463605671508328501),(135,578501293928826545092686289596142861254722),(138,16175128792),(139,8301935641613847560245),(140,1139542661952872654),(142,1148536666665394383),(146,210564999979039),(164,68723033767965),(165,188025011920983),(166,188022797295635),(167,1080925489058807837),(168,9335043410326197608596),(169,170432825565231),(171,3911142137025113169973),(172,1013431976379171014),(173,80273342496881),(178,316951037953331121976131436582),(185,13208337187768711561223),(191,12684927108),(192,1148557009375191202),(195,122060220833990),(196,9298239994171863146644),(198,140195182403647),(200,37480611392548597034950684),(202,572003886819614751),(204,623994323614149801949261340872),(205,74357239914028594649202823),(207,126457260597391),(208,123709756711113),(209,9298240001318688727236),(210,382846104058085414),(211,1148557007630491810),(212,262468980695653301828569939972),(213,1013428677844271263),(214,111225898279995991730552877),(217,7261711771709979369254528056352851),(218,4722875442960026206225),(224,569520428339955512702639071392),(225,120960709206212),(229,115457138711705834492715055),(231,6936846556150277352340245801615364),(234,522451645662404628),(245,72845897996400045136781460),(246,72845455265533977341075596),(249,8892344074405139898569),(251,9076770979996205965462),(255,106390195064580722184020041),(259,1387141674136010772),(263,16576921686),(264,7708157487304587255853132758491209),(265,6896306499370610955911932102082566),(267,508946894228422694),(268,17614238573113873849913672600012554271),(270,22884532262),(272,9408979023552426246306),(273,309517049934616052801621712900),(274,972894631594926228),(276,14648255077280830267396),(278,170432825565215),(279,954848891298914397),(286,8191322759755786788996),(287,12987084358469326438431),(288,77078097884006441846825117),(289,103915527094429),(291,10470203527),(292,153938138046481),(293,9408875428115404546150),(295,67102393472023290916814995),(304,9408947495057036656859),(306,999920077985456290),(308,9076811514592278274183),(309,17614238568165740544017971682778382365),(310,16175005911),(320,262474421489161483201370275844),(322,27381252195),(323,887298196832829572),(324,106390194929462836482801695),(325,188024743452742),(326,124804368744580),(330,38388006895683748143300637),(331,1459212463857246212),(334,2596435660676447550407540109213716),(336,9335065931074456166606),(338,140203303542985),(340,954875284611965060),(349,57181517570055),(351,8043748803320638677191),(358,1148541614333091997),(360,262470492037476332792856092678),(361,1035941177416278150),(362,1035945575462789254),(363,8892402627248012312736),(366,20737073190),(367,1008885488952279089),(368,8486502191235465855176),(369,120960709206217),(370,9076798003793396162710),(373,12101532530700077006853),(375,963856087936049173),(378,77078097884002593556127901),(380,1134986279256858657),(383,552187756411311228135876927621),(384,8560212598639050236040),(385,122060220833942),(386,2576175537922622588514282166984740),(387,33854018585804027250196524),(388,15053020595190753755202),(393,932334193106534532),(395,1481734860644581396),(397,11363757363134139375652),(398,9335065932723589333078),(401,12987084341976450572320),(402,7708187197865530132002978174582861),(406,1013431976446238880),(407,127558517137613),(408,6896306499370610955911931900362758),(412,316950433269001833483510349884),(413,1013428677844263057),(415,9335137985916090704029),(419,124826313813712612855767113),(420,1531274456545656852),(423,38689205319407380650524692),(425,7637744766371566289032),(428,114852675792889672658165829),(431,139103322202327),(438,68623991745296173017468281411783376900),(445,900767759934750773),(446,8892344075504718643407),(448,131951194325124),(449,68010121084113462272213138),(457,16912449632),(458,131956026753228),(459,4612077878327770497053),(461,1080987069898621072),(462,95792573333863650376254342798710879578379436767526956),(474,1139528367697264668),(478,1842030525603495980),(481,132506319356036),(500,127557510398084),(502,3925105400284590803149657326618661757854777376),(503,549698878387692532640177594510),(505,999917878962077846),(508,1013428127551529110),(509,8855450585157538005193),(524,2804229396311381688324),(526,40878142403238242073681836510768865312),(527,14295834787),(528,10331311698345213263969),(530,1139534415615606868),(531,77077876437481676487254166),(532,14093884498193834369118),(534,37782842847449505079640068),(551,1139528917520523421),(563,17114734808),(569,1387177408264028205),(570,1135030266232430748),(582,188022595969055),(583,1044956074124845252),(586,2150173131189928875084353894891550),(588,9298271534214071099593),(597,16175079639),(606,9408920465212263964832),(607,162734633721892),(614,9076843046387410583703),(621,1035913683048079393),(622,138546787295253),(627,8302003224201131188381),(629,567659611894148957904394687625384776187954),(636,224868919058464),(638,8892344072205713907872),(642,1261061227682373663),(645,1387177408733814804),(647,1387177408264028189),(648,34156213151733583119433766),(649,8191327264457945768071),(650,1139543210030760100),(652,4722929486155085217845),(656,14020097521897922011165),(658,16980517084),(665,1144052852475175009),(670,621515421257923492424256774349),(677,115457138711704185628008527),(678,33853944816841031409844268),(679,1477237857751474244),(680,32038969451238373051219972),(684,1646704),(685,37480722203628425615786028),(689,990912329042010308),(690,139103322153148),(694,138546787311701),(695,18791276561),(696,1135039063399170220),(700,13208377720715449483311),(703,67797767510161628064445292593648517152),(704,4722938507099443208239),(705,13503521126143398363182),(711,9335047913376740253780),(712,132506252402889),(713,9408979020253958357180),(717,1144046262788341934),(718,572019281996030039),(720,1144045712428351662),(724,77077323035183658147897504),(725,15101255881),(728,187472437387317),(732,106390195001530326393815069),(735,14020102025498287898684),(737,3468379732013882802196),(738,1134993975838253089),(749,53332153114677),(752,32040334640926758552379412),(773,1720445434923434043),(779,468418346611146772),(780,1148553159608090783),(787,1080981019094589574),(792,76473265944738765915865238),(793,623991300413729154540505931863),(795,118211795796063),(798,3837359664329499680776),(799,4722803382067117948957),(801,1080987620459790493),(803,990909030104375492),(807,1013431976446304413),(808,2596405950115504678759645254516744),(810,140203706269886),(811,126035239624321692378751036),(812,12987084357369814712349),(817,17114505417),(819,314470925711973424698256162824),(821,1787965337157812228),(822,72543851202621599487598737),(823,1823994134176776196),(825,14130782474546442895440),(827,972894631594008597),(829,131956832010345),(830,3547445),(831,4868332964281059952614886513688712),(832,4722803379867625267231),(833,15384953880132746117139),(840,3514649),(841,3547417),(843,3318043),(844,3416349),(845,1013428677710028948),(846,3514655),(847,9298113844446847803421),(849,66196547783641049131622548),(852,9408947495057036632279),(853,8855337954478413062225),(854,3481897),(855,38689205310393581574455304),(856,3547433),(857,16174981321),(858,1783483730447679532),(859,1720514704223068254),(860,1819512527466643500),(861,76472675513805021669228689),(862,33853833920188962826453008),(869,262474420603587145679784525828),(870,140204511518879),(872,3137847),(875,76775681921134050803990687),(876,103364830945329),(878,14020102025498824892508),(879,1761481),(881,3252549),(883,32039670540121858879045636),(884,138553028739144),(888,20737048614),(891,14942340130748496445506),(892,139101979844796),(893,14610298737421724516418),(894,126045163959122549906489394),(897,15938536382617843548210),(898,119302783664200),(900,38690238328064459967733780),(902,20804182054),(904,1013430876733251732),(911,238049972265013),(914,1477237857751474246),(916,900800198816596040),(919,228704123428917),(921,3514721),(922,954843394345042004),(924,9372080965826292457557),(929,3449191),(930,3481959),(931,153937332576288),(933,11438129874461684195381),(934,277331515939624790701357154348),(938,963850593599782998),(943,3481969),(944,1035908187637710950),(948,1008886589873487968),(950,309519165997544756919897989124),(951,419247152002633912475140212974032112369668),(952,9335065929974743187604),(954,572004987136524319),(956,15237587135462965567582),(957,25703202866),(962,2596462902913799249707862003007568),(983,119861063303365),(984,770037394747716157782482468902),(994,153937332740149),(998,19931742246),(999,106390195055573521922596896),(1009,13208422760010325221414),(1013,1013430876934627488),(1018,16174997717),(1020,1139543211104600252),(1024,9335065929974206136480),(1026,628949711360424914527039234203),(1028,1148536116775346326),(1029,9076811514592278274198),(1033,140204511576254),(1038,15503753380),(1052,99136086640987943144554504),(1058,3394583752916426981384),(1059,981901280825409620),(1064,1148557009710989502),(1066,102266460979345),(1080,954875284611965065),(1093,106390195001530327535157321),(1098,18790645767),(1107,153938137612305),(1111,12618036868861838114889),(1113,38690238350587407584632864),(1114,14093889002893778599998),(1120,14093889002891698135102),(1121,423386198426517524),(1122,576522881220722705),(1124,15571017941),(1126,11363716813695129919538),(1127,169330495422517),(1128,9408812373322977894598),(1129,3383639),(1133,3383607),(1134,2547993),(1135,18858098738),(1136,34088417493012),(1138,1135039063399170237),(1139,3416445),(1140,3121505),(1143,14093884498193834369086),(1146,3468379744109852885009),(1151,139103322153108),(1152,20804255797),(1153,140204713017564),(1156,3383679),(1157,3121521),(1158,21270183535851543029125133690326450256),(1163,105014904504479),(1165,140204712886460),(1169,3137889),(1170,38387896287281850679427103),(1171,122060220833927),(1177,38387305919405100231991316),(1179,3416405),(1180,2596435660676447550407540109606932),(1181,8560262144832222838920),(1185,115465033922674082192277591),(1186,23690027040),(1188,140204713017532),(1190,314468809833471633322033012780),(1191,139104395952316),(1192,262470492037476332793191841836),(1193,1013431976714764445),(1194,3416373),(1195,15571099863),(1196,10367592619970448998420),(1199,123314603042287727034376258),(1201,3383655),(1202,2695479),(1203,4722803383715915964448),(1206,38690238463179045388828701),(1207,93394242494730004807254076),(1208,123314344747336099095494722),(1209,2531625),(1211,135255501217993),(1212,841892318282227916377462054932),(1214,2271904730338006202848682145497134),(1215,227055460081702),(1216,423386196279033876),(1217,3449161),(1218,2892105),(1220,1148557009711120606),(1222,67797767510158001028691497626867335197),(1225,3023129),(1226,1661885440325894180),(1227,2596457951153752811165353905881165),(1230,2596457951153752739105010149195808),(1234,1139538264241840329),(1236,170428463489062),(1238,3547447),(1239,3514711),(1244,38689795655752885721489440),(1248,9076870068535266394286),(1249,111230030418220847813369929),(1250,169330495365156),(1252,2596457951153752739106110466129952),(1253,7010555477212431384733),(1255,3837283095438648672264),(1257,15570935971),(1260,572004986129915935),(1261,88521222914078),(1262,423386199231971366),(1265,1715931938147852326),(1267,3514697),(1272,6912925769),(1275,129757942939685),(1276,16510550217),(1277,1477242806694649926),(1282,2596428236965737314757292803620896),(1283,3481929),(1284,2695449),(1285,169876694138888),(1287,180871810416648),(1288,572010484694687775),(1289,900799097895395409),(1290,114852675792889672456642605),(1292,1139534415682822360),(1293,163279624372232),(1295,135255501316309),(1297,15973802182),(1299,1661885440325894152),(1302,1842008535035191302),(1303,972895731307806868),(1304,1148557009711120574),(1305,2596428234849711257023324615229513),(1306,316951037953344634974104174639),(1308,4169292944324025286673),(1310,1333127617007976486),(1311,13208364209916567248966),(1312,10367565622565296332870),(1315,115457138711704186299146334),(1317,314474553079809160784370073648),(1318,3137895),(1319,15503769766),(1321,12581147876616525348872),(1322,9076811514592278274246),(1323,13422952457),(1324,31435023117833409923285000),(1326,16980566257),(1329,17114529993),(1330,316951037621262697704135925808),(1333,8302007728900270194847),(1334,8302021240249377882269),(1338,139105000104124),(1339,8855473099851636269140),(1340,8855401035659521876039),(1344,140204712763580),(1350,1080990364070625329),(1351,1080980468465827889),(1352,1080973871395962929),(1353,139100905914530),(1354,9298271534214540787908),(1357,106390195064580722116526109),(1359,1139540462862368932),(1360,77078097798411661318832287),(1361,140204712845471),(1366,14093889002892771991583),(1368,4169459615997977436177),(1369,20804157447),(1373,1148521270884950173),(1375,106390195001530327400816672),(1376,18790744071),(1377,18791079968),(1380,114852675792886372512530491),(1382,76773726314028768258408464),(1386,29058572326),(1388,12101532540045925842961),(1389,139104999874717),(1390,1914087019458641928),(1391,3579091736497408614429),(1398,2596405950115504701278193147478024),(1400,10604437637),(1404,1085471976418697361),(1407,56628405862429),(1412,139104396050652),(1413,19931766822),(1415,77078097884006442517938335),(1416,122408425186410819356295234),(1417,34087410860040),(1418,119688342092277903713206338),(1419,8228216247351033626654),(1420,120960709206164),(1428,38689795628729637749915668),(1433,9076843046387410583686),(1435,106390158108042179981680672),(1436,316951037953331118127237005344),(1437,14093889002893778731102),(1439,1148557009375371469),(1440,9408965509455546138830),(1445,71334962276493468129329341),(1449,1076486768202145926),(1455,8302007724501753921695),(1456,2576175539736601708340871393149008),(1458,1130525566757953671),(1459,139105000104156),(1460,128453091209504457470115888),(1464,188024743510103),(1465,911162558709718157058575302673),(1466,4990042280206309504225034221305990),(1467,1139529467276009619),(1471,316951037621262697704135925768),(1472,132506990731428),(1473,1783487581959700529),(1476,9076770979996407218326),(1477,140204712829085),(1478,15973802081),(1479,56826646987983072070380302455825514500),(1483,140204712902846),(1484,990910679573217481),(1485,1013430876733325513),(1492,140204511314015),(1494,990910679573217413),(1498,153935184920605),(1501,227055460081726),(1504,8117540287063193264261),(1505,9335133486711153532949),(1506,1139548159376588957),(1510,140203907473567),(1512,57181517570118),(1516,1139528917520195732),(1517,1139534415078768788),(1521,8302034753247149416649),(1523,20804591669),(1524,29058981941),(1525,139104060465309),(1526,8265145769249180598430),(1527,126035239624308495621701677),(1528,131957436235919),(1529,85772041625732),(1531,108203546837467972772839462),(1533,871548476862218107113712123935),(1539,139104395993301),(1541,124830151204862554710745175),(1542,111225898279995991260733488),(1545,115460643597584540124455015),(1548,500916914270852575423036879101699709042754),(1551,9076843046386605293731),(1553,106390158108042179981795401),(1554,1013429776952729733),(1555,1022438075987951764),(1558,108202698242201285311119367),(1559,140204713033950),(1561,16576921702),(1563,1008926177124515936),(1564,279808000370424893023302664236),(1567,116558701961237),(1571,9335070436322008604836),(1574,1612349146718330950),(1576,93096623248316213114609684),(1577,170431215026229),(1579,1387137825308385300),(1582,153933708402696),(1584,1139531663682060445),(1585,309519165997544756919495245870),(1596,2576128492272046993798198600974340),(1597,1333122669205651492),(1599,18791079956),(1601,436883251265789960),(1603,106390195064580722184085584),(1604,9076811512392852299977),(1605,139102986543292),(1607,1035947774888738918),(1608,1080952431926181916),(1610,139104999809181),(1611,88517128732700),(1617,123151745458197),(1619,131948912222229),(1620,900806797362266145),(1624,9371648620262064889941),(1625,911162558709700142109169156143),(1628,115457138711704186298810415),(1635,139653614125128),(1636,74357830281905344559308966),(1637,8486484173537817460935),(1639,1139534415481471191),(1643,140204511576223),(1646,115457138711704182876135463),(1649,9298239987020003795016),(1650,9298240000214143328352),(1653,135805256892580),(1655,68010121106633660036661453),(1657,111228886940776205038501992),(1658,2535563671855448907461402672087084),(1660,767560909431238123600568746014),(1668,96767761178685),(1669,37480611401557445557133340),(1672,4685981958111478079561),(1674,37783470270965980770877486),(1676,140204712648866),(1678,140204712886429),(1679,11363716796102272516101),(1680,1148557009710866622),(1681,9408852906269178667168),(1682,4103511359879034376757657827126801516070387756),(1684,3023159),(1686,51682885673013),(1687,9335065931624211546271),(1688,16510623945),(1689,139103456428220),(1693,9076879075726534115412),(1695,23689691156),(1701,14905446626656480772125),(1702,11363716799951167463444),(1703,13208364209916567166983),(1704,68010121088617062100770900),(1706,11474451344426820943934),(1710,1035942826683719814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569906 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26400d81570051 0x90a05bc05f0c06 0x201413d812100e2 0x2e042b083c7122e) (w 0x57440e84f5008a 0x17a401981f90412 0x45460f801b00be 0xa41eb85ef00ea)) (q (w 0x30dc2c489c080e3 0x9ec48b806704c6 0x1a8c0c281df09ea 0x15c1188205085a) (w 0x19e054809f0136 0x1334599803d0235 0xaac4028917149e 0x13d41f083c70ac2))) (q (q (w 0x57423b881d1702 0x31c033820900e2 0x25543568691135e 0xcc36786d30daa) (w 0x1d42f78c1f0bd2 0x2dc435811507ae 0x15c0808c970f7e 0x180c04c803703f2)) (q (w 0x41400d802900be 0x272a01ec02300d6 0x5a427a80451992 0xf4480821504a2) (w 0x15c08087bf192e 0x41400d81f9006e 0x307c02f802300d6 0xa41eb80750bde)))) (q (q (q (w 0x55c50f8872806f 0xa400d85ef007b 0x223402f86030132 0x8c03580370082) (w 0xde02080390a6a 0x1163eb877510ad 0x1e44324857305ad 0x96c2488147135a)) (q (w 0xf5c3ec80fb045a 0xdc2f78a1f0c06 0x6c014805f0046 0x287c022809902ae) (w 0x1d40fc85ef0982 0x8c301801b0052 0x24ca022c03700be 0x1ddc360809500fa))) (q (q (w 0x302c3f0825504b2 0x1974240808700f6 0x288a033c60303f2 0xaac3c886490ae6) (w 0x96c24889d9135a 0x6c03387dd045a 0x17c01186030052 0x10401c8045006e)) (q (w 0x19c3ba8d3a808b 0x17bc02288630fca 0xa403a801b03f2 0xdc011805f0082) (w 0x40c5c640238a6a 0xcc2f7887309ea 0x14d402083d700ea 0x8c02f801b020e))))) (q (q (q (q (w 0xf5c03a80910052 0x242019c0290046 0xa401183d700ea 0x227401e888c8047) (w 0x17bc29a80330046 0xe400d80410052 0x348c32140238082 0x1252014c40f097a)) (q (w 0x11442b140338686 0xecc05c83f4806f 0x26b43c888ee807b 0x2952020c22d04b6) (w 0x11b45e040458be2 0x166c05f842680bf 0xd8400f81d303de 0x16001800500de))) (q (q (w 0x61a00fc7af0799 0x19e20280230382 0x1ae2f883ab1911 0x982038c49101bd) (w 0x1d601185ed093a 0x23d203ec1290291 0x10a2048c12b073e 0x12a04ac65f0ce6)) (q (w 0x70a025c7650d26 0x494556409988d6 0x4643d781c2816f 0x37e69f84d881b7) (w 0x262207dc5c91671 0x17d425988d106ae 0x12dc05c824e8207 0x22a083c13b04ce)))) (q (q (q (w 0x2a4063408b813e 0x12dc587404f809e 0xc5425680888213 0x42e1c58d508113) (w 0x19ba088c02310d9 0x169435c82e90562 0x18942df86071a2a 0x4560af82068227)) (q (w 0xe9420c85c906b1 0x1ef208dc3bf0692 0x233c434411f8a1e 0x348448182310232) (w 0x11ac1ca41259292 0x17f4281413788b2 0x26c1ea8c2702ba 0x233c434850b0412))) (q (q (w 0x220a09ec5e903f2 0x47e234846b023e 0x216444280570ccd 0x14ec29f81251102) (w 0x10bc62385070bae 0x21e4103815d0c5e 0x8c4467886908be 0x2b6410f86bc824b)) (q (w 0x3b44d4818b1072 0x1a6446d86ad140e 0x32c34586890d1e 0xa7c42c852f00ae) (w 0x21e40998125051e 0x233c0e2886908be 0x21f4118826f1526 0x8c43d81710ffe)))))) (q (q (q (q (q (w 0xbbc3de8c57085e 0xf242ff40ed8036 0x4963fc853b14ba 0x4fe0998a0f1071) (w 0x1e842548c250009 0x4a409882d50fb6 0xaa44228003024e 0xc7422f845310d2)) (q (w 0x494440813f10f2 0x21ec16c852f00ae 0x1be4147842f0046 0x7e410e8348800b) (w 0x496011887b02e2 0x21a2094c5cd0a19 0x1442c829f024a 0xbbc3de842f051e))) (q (q (w 0x1a0a002c0ed0036 0x2e0c33580c301d2 0x216402b8a3d1a9e 0x173427885030a7e) (w 0x220429685750a1a 0x21f40ae81610a2a 0x21ec0b881f91076 0x1b3c00d82330046)) (q (w 0x1a4436987450d5a 0x14b45fb40c38daa 0x12fc10680390b82 0x8c43d81710186) (w 0x1d14356801b03f2 0x164c32940c38da6 0x183468c8d2114ea 0x3a63ff8885041e)))) (q (q (q (w 0x29d42ae85dd09fd 0x30c38641258a76 0x3a4011887b02e2 0x2b543a440c38036) (w 0x30c10585c10a1a 0x494440852d0aea 0xbbc076800501d2 0x5c400d81f90f7a)) (q (w 0xefa002c02310f6 0x24dc3a280ed8252 0x15d438686cf0da6 0x145407488810a5a) (w 0x17ac05689c502ba 0x6c217846d10d2 0x934011887b02e2 0x21e423b89528253))) (q (q (w 0x86c2fe865f0c92 0x5740c885030c16 0x14342e0820b041a 0x1b4c4d687450f22) (w 0x186c0b881f910fa 0x18d43008d3301ce 0x14b43ff8c61038a 0x6c09288810aea)) (q (w 0x246c442802310f6 0x5444344125849a 0x1c34092809b015a 0x21ec0b8801b0252) (w 0x259441c41258046 0x19ec02b88810e1a 0x21e420687050a4a 0x2b6c2ef8bdb079e))))) (q (q (q (q (w 0x2b4177886908da 0x21ec0b8801b0136 0x21e2094c28f0046 0x1c142b280571072) (w 0x17042e683c110d2 0x17fc29685750a1a 0x149427b85d51102 0x8c43d86390c6a)) (q (w 0x281c3678937051e 0x21a2098c6d30e8a 0x4c4217846d0692 0x21ec0b8824d01d2) (w 0x24dc094828f0046 0x4c4074413f8d9e 0x4a409f800502e2 0x1b3c4aa802310f6))) (q (q (w 0x22141078a308263 0x170428685730aea 0x4c4118826f0416 0x1429288810a5a) (w 0x1b4c09f89550e8a 0x7e409481710d9e 0x854011887b0036 0x21ec0b8801b03f2)) (q (w 0x1c3400d41298046 0x4c6011887b02e2 0x15cc2e0852d0a19 0x1a4518820b1102) (w 0x3a468c82ef0462 0x1b4c4aa8745024a 0x221410781310d9e 0x5c400d81f90ffe)))) (q (q (q (w 0x3a6094802310f6 0x170410582310185 0x220429685750a1a 0x1ef4177800518a2) (w 0x1b4c4aa8745024a 0x5c400d81f90d9e 0x3a4094802310f6 0x5c400d81f9042a)) (q (w 0x6a002c02310f6 0x8c43d817105ba 0x132c50f88788187 0x233c311862910d2) (w 0x245c2e3827b0462 0x15cc2a985610a1a 0x1ffc1b185bb0b7a 0xe429785e902e2))) (q (q (w 0x1ef409d802310f6 0x1444180c30a1e 0x220429d801b03f2 0x1b4c3a286cf11ce) (w 0x9ec55d86d681d3 0x1af43ed81c50486 0x3241248127025a 0x1ffc43e8a1f10f2)) (q (w 0x14ec28787bd08e6 0x1ab40c581df1102 0x21a429780570da6 0x85436a86910f8a) (w 0x220c061817103f2 0x6c011887b000a 0x19dc31441258072 0x31a094c5e90416))))))) (q (q (q (q (q (q (w 0x180c2a98129040a 0x17642fd820f0a02 0x239c440853b0bae 0x1ab425f815d0d9e) (w 0x1f1443480570da6 0x7e410a86d50d22 0x1444180c302e2 0xe400d802310f6)) (q (w 0x415b87248253 0x79c3ed86bf01d2 0x324124809f025a 0x49443c818f018e) (w 0x77c4348129143e 0x12fc0c587c502c2 0x1b543568a070d22 0x15c29d82150da6))) (q (q (w 0x20ec44080390a5e 0x11cc011887b02e2 0x1444181f90186 0x10bc09e40018036) (w 0x8140f0828f0226 0x281c25f818b1072 0x1b3c36988e70d5a 0x17a40b8883b10fa)) (q (w 0x21ec29681f908e6 0x2a433080570046 0x5c410a80e9813e 0x7e400288830186) (w 0x8c43d80010036 0x10e02182148227 0x102c02b88790226 0x8c43d81710e0a)))) (q (q (q (w 0x44e1dc801b03f2 0x1b5434880e9018d 0x21ec0b881f9042a 0x2212074c0570046) (w 0x254c07e84770852 0x50c074887908c2 0x1ef451e81e50f42 0x1444180c30a1e)) (q (w 0x1ab408980010b46 0x8544d687910da6 0x21ec0b8801b03f2 0x13c428640e98046) (w 0x221408f85750346 0x14fc14f82a5091e 0x1b4c3a280e910b2 0x5c400d81f9042a))) (q (q (w 0x14b42d180c3000a 0x3a6011887b0002 0x5c4089c1f90349 0x1a4444a811a823f) (w 0x1b3c36a893711ce 0x21e4330843d042a 0x58408f88591a62 0x3a443480ad138a)) (q (w 0x17a4011887b02e2 0x7e400288830186 0x347a08dc0010036 0x3a443441258152) (w 0x3a6061801b138a 0x1f6c0db825100a1 0xcd4472857102ca 0x180c32d80410aea))))) (q (q (q (q (w 0x17e41078ceb0a02 0x3a40ae811b0bae 0x1ef400085a30a5a 0x1444180c30a1e) (w 0x21ec00d81f902e2 0x180c4b640018046 0x444067887a800b 0x30e1bc83fa80a3)) (q (w 0x3a61fe83ab003d 0x46e14c83ab0c8d 0xfcc008808f0025 0x2eb45f980b507f2) (w 0x46c1d584030baa 0x202c15f83f6811f 0x100c644819b017a 0x126c04782e4817b))) (q (q (w 0x2c04683f90026 0x2d2005c11b0806 0xeac201800b175a 0xe041c784e68017) (w 0x2c42f8819b017a 0xeac201800b1782 0xe52005cb190236 0x2c22e845100d6)) (q (w 0x2374561400b8b22 0x7e4096806b842a 0x5c4255801b10d6 0x8c43685a30062) (w 0x21dc58b82408063 0x15b2046c7d90ff6 0x128c2d4408f819e 0x2f615783308163)))) (q (q (q (w 0x25e208dc9590189 0x4a62f58955126e 0x1b4c0b287450fc5 0x1dba098c17118a6) (w 0x57c0b085cf0af2 0x32ca09ec2070416 0x10d4135413f83c2 0x1632e800482a3)) (q (w 0x250a0a4c1330291 0x28b20aac8d31212 0x5a0b1c0c51582 0x28fc1ed4017891a) (w 0x15dc15c88d312c6 0xef44c6416588fe 0x234c240894282cf 0x15d40aa41699212))) (q (q (w 0x40c06d41558902 0x40e2f6822081b7 0x172c11888cd0035 0x169a0b7c6410c72) (w 0x9a4169417786ce 0x1162f88405008a 0xfc4272853d1995 0xc5402241798bbe)) (q (w 0x304c0d940458046 0x123a0bdc5750b92 0x21dc22f8cc7053e 0x1b7c16c8885019e) (w 0x616067800082fb 0x211a07ac0f502f9 0x26940a08d2f16be 0x14fc12d85d70fb2)))))) (q (q (q (q (q (w 0x29dc29681311a62 0x3d407180cf0222 0xe42d1840f0046 0x6c2d5800105b2) (w 0x10240d082a081eb 0x2b6c17f80b482fb 0x177c1d7838317c6 0x2e6c0d0871102fa)) (q (w 0x3d422f8409083e 0x1fac13b8564816b 0x215a07ac40b08be 0x2d400080cf13e2) (w 0x1f3451e417d81ea 0x5c40fc8873151e 0xe7c2d883be8323 0x13a41a6842f02b2))) (q (q (w 0x101425081410356 0x6420acc0ad0bd6 0x101419d81f9034a 0x2c2c0c5419182e2) (w 0x295c0b881911522 0x1014255833b0cf6 0x5f428480f5016a 0x6540ac87de82fb)) (q (w 0x201c42e81a71136 0x33c05a802310f6 0x3d607a817d0222 0x19ea0acc52912ad) (w 0x21620bec023180e 0x5f442b80cf02b2 0x8c6474159816a 0x2d4011867a82fb)))) (q (q (q (w 0x118c229817c8323 0x6442948b090a5e 0x4420acc0f502b2 0x65e42b819193e2) (w 0x1ebc5a5419b819e 0x2d9c2ee85df0c1e 0x10940cd855d129e 0x3d405a8001019e)) (q (w 0x102c150419b8956 0x32a20d0c0f5061e 0xa3c1b185c30c2e 0xdc07584ef08ee) (w 0x102c50c809b04ee 0x2b6c31a823111fe 0x40d083950c1e 0x66c0ac80f5016a))) (q (q (w 0x333c150403788be 0xde07a803707fa 0x56623182771915 0x2d40ac80450729) (w 0x18c20acc19b01ea 0x5fc0018af105a6 0x15a4277832b153e 0xd7c1ca84631002)) (q (w 0x3d405a8023080a 0xe52001c1590336 0xc202835f00b6 0x614001c19b01ea) (w 0x16c0cb886880b7 0x6c05a80370006 0x16e0bd83be8007 0x26a205ac2531201))))) (q (q (q (q (w 0x96446d890919ba 0x56633b862481eb 0x5ee1f682890431 0x58409e86cb1859) (w 0x81c2e781fb03fa 0x1f2209ec52f0416 0x1f1a0b0c22f0d3e 0x22120bfc873087e)) (q (w 0x12fa067c877019e 0x2dca0c2c0571436 0x65e0f288a71326 0x1aaa07dc0fb0539) (w 0x10fc3dc41a19426 0x120c3ec41a390ae 0x293462641a590d6 0x6be2ba852d0852))) (q (q (w 0x255447381590a15 0x33bc0be41598bd2 0x12d42578c3682fb 0x15542208b608363) (w 0x6de6aa89008367 0x6e625684b30729 0xaa20ddc46d0b1d 0x23243aa41bd8ab2)) (q (w 0x1d841c0853b13e2 0xa1c20f87290046 0xe0429d89d3037a 0x30a0adc28702b6) (w 0x38c00040c3871e 0x6fe25a8512837b 0xb820d8c4a50361 0x17d435441c18046)))) (q (q (q (w 0x75e2f4831a8393 0x2d02044c5f50111 0x1acc24c41d98046 0x626359818883b7) (w 0x19a0eec52d0af1 0x17d4084400b8016 0x4262a1854c80cf 0x25f209fc52d027d)) (q (w 0x150c3a641e78a8a 0x80609d83ee83fb 0x3f2101c47f0ca1 0x197c0aa40fd828a) (w 0x5562f38210828b 0x15fa06cc4b101b1 0x17540bc42078cc2 0x56c1e1838082f3))) (q (q (w 0x64106415b851a 0x2f1200cc0a9018e 0x2fea104c60f049a 0x240ad420f86d2) (w 0x141a004c013001e 0x5da007c55f0546 0x11ac00f40138aee 0x5de1d584b3186e)) (q (w 0xb7a108c0b30479 0x1740b882170106 0x1954128827304e2 0x221c23382a7111a) (w 0x7041ab819f10b6 0x17b41d580971aba 0x8445178023030e 0x8c044880302ee)))))))) (q (q (q (q (q (q (q (w 0x36e1d580da812f 0xb4a0bbcb751711 0x8461858225048e 0x258c3bc80331899) (w 0x14b42ba8889107e 0x169c1a087b08067 0x233c67a861f0e1a 0x1ddc3608759142a)) (q (w 0x20fc22384370066 0x160402081711112 0x15d409882550c06 0xaac0d740338a5a) (w 0x249c05d847707ee 0x28ba0d7c3ab0be2 0xaac31b4219854e 0x6c415180988437))) (q (q (w 0x10428787dd0f7e 0x266011888703f2 0x2c6210ec7910cfa 0x20c03f80f701f2) (w 0x2ddc059815a80ff 0xeac0bb408397b2 0x3de11a8d4c8167 0x14fc14f83e90c8d)) (q (w 0x5de2fa806881f3 0x108210fc5f505e9 0x1f9c10a88dd020a 0x21d426e8184820b) (w 0x27c444c41859132 0x1e940298c5c844b 0x28a029c85d0fbe 0x4945c740b5816a)))) (q (q (q (w 0x89e45785d1074e 0x3ae07584a90011 0x177c5b28b5307e1 0x8ae2fa86530caa) (w 0x3492117c267096e 0x90621984410c3e 0x69c0e48c950011 0x22122c0150c1a)) (q (w 0x540d381c91502 0x4b41918016802b 0x21ac43787d9034a 0x6961c48008802f) (w 0x69e55182450f59 0x2c619680b10011 0x2afa0bdc7cf02f5 0xc9414041c98882))) (q (q (w 0x58e0b18206848b 0x2b22103c1f908e5 0x1d7c1204249846a 0x93e22b80088483) (w 0x44003800d02b5 0xec01a867e800f 0x466588876801b 0x218c54881a10b59)) (q (w 0xee2398108806b 0x4262be81e11819 0x6861058d0b0419 0x5ba072c0e51085) (w 0x1cac2a9867d1212 0xda426b8a050e6e 0x220b7c575090a 0xb8c0594253865e))))) (q (q (q (q (w 0x6e2123cbf3048e 0x2eb4123425d88ce 0x8c1d584011632 0x7cc02242478be2) (w 0x5e40ec41a5834a 0x128c27280c3023a 0x16842da411d80ea 0xe34032855f03da)) (q (w 0xe2c00441798272 0x8c08e41d986fe 0xdf40d2411d880a 0x1014251811d09ca) (w 0x6962178524823b 0x1e7c1b1813512cd 0x242af81790126 0x21c3ec84af096a))) (q (q (w 0x11dc31d80230a76 0xe443a865d02c2 0x6120f6c4010b46 0x24c17c832b13ee) (w 0x12d4004855f02f2 0x14ec50887e7095e 0x8c0b081ed087a 0x168c01c84010c76)) (q (w 0x27144b984be82f3 0x24c195850702ba 0x1f740d884b50abe 0x221c435853b032a) (w 0xe431d802302f2 0x9b420081a50b46 0x5e60b882dc8127 0x254438686d10a95)))) (q (q (q (w 0x16040b885e901ee 0x616103865d0c06 0x1e44311854b03f9 0x1c3436789ad11ce) (w 0x26c0f5827b0462 0x1b5c0bc8207030a 0x21c0b887d90276 0x168c31d80230a76)) (q (w 0x180c2f4883710de 0x110421980070cba 0x21d4088886b02c2 0x77c56e41b1885e) (w 0x77e386827b0da6 0x1f9c118813b0dae 0x5e410580570a5e 0x22640fc8a1102e2))) (q (q (w 0x18ec0b0843d09ba 0x77a0f5c0070bd6 0x276c46786d70462 0x6540bc87bf0fba) (w 0x15c297844902e2 0x14ec0f588870726 0x168c01c863b0046 0x9940d281b1000e)) (q (w 0x24e003842f0126 0x6560e1844f048d 0x4b459441a5885e 0x9640d041b18912) (w 0x7ae0fc81790262 0x5bc4b8804b1831 0x10ec218861b085e 0x12e29583710aea)))))) (q (q (q (q (q (w 0x1aec2a98ab10f3d 0x93409d863902df 0x315c4a641ed800e 0x1eec61f8443086a) (w 0x1f6412882af03da 0x5e405b81310a22 0x10bc4fc885702e2 0x197c41b886f0be2)) (q (w 0x98c0b741ed8a5a 0x934630813b0c72 0x1a3a0b7c0070a5a 0x2ca40658485021e) (w 0x30fc22184350266 0xdc432f88370f76 0x180449241f380ae 0x9340b786350fb2))) (q (q (w 0x7b4382837103e6 0x4444398a770a5a 0x186c011842f07ae 0x5c413181de82df) (w 0x324402b824d18c2 0x1c01c88970f8e 0x1074262878483bf 0x65c50987a50f3a)) (q (w 0x177c30085530d76 0x4ec31a863904c6 0x8c217824d18c2 0x17c42ff852913f2) (w 0x7aa0cbc0070cbe 0x7ae3e087c30aea 0x10bc0ef865f032e 0x17fc294861b0046)))) (q (q (q (w 0x28443f241978be2 0x7ce50887d683db 0x5e409881c50341 0x1eb42ba8c6103f2) (w 0x7cc0d887df0fc2 0x14a40cb81ed0cbe 0x8c21785ff13f2 0x10fc2f5861b0be2)) (q (w 0x77a0cbc007015a 0xfac1b041c58046 0x74c1cd84b50246 0x9ec35d800903a2) (w 0x4ec31c82630ad2 0x1c126820918c2 0x71432f81eb03a3 0x101c33d861b085e))) (q (q (w 0x131402541c58046 0x6c43ef87e10f0a 0x7cc02a865f06e2 0x18d431c86010aa6) (w 0x17ac011842f049a 0x6c43d6404b815a 0x7b432f804b0346 0x65c203867b038a)) (q (w 0x5bc2f5843f015a 0x12e04981a50046 0x2720b7ca110fbd 0x25340f1815f132a) (w 0x15d429681710262 0x1b7c089885a813b 0x8c443886b02e2 0x12e0d2804b0227))))) (q (q (q (q (w 0x21e45480870fc9 0x110421981790309 0x2ca40d885c50fc2 0x21920c2c65f00aa) (w 0x6143ef40cd819a 0x21c32f80cd0362 0x11dc21782e301e2 0x5c43d88be6810f)) (q (w 0x70c0118086830b 0x10bc58c809b04ca 0x21e049804b000e 0xe4c446821d0851) (w 0x12c0118087110e 0x10bc049826508ee 0x10f44394087800e 0x10f443641979152))) (q (q (w 0x21bc04e41a39132 0x95421e844118c6 0x14b432f813104b2 0x2b40d0409d8aea) (w 0x69643a88a10bd6 0x616296865f0309 0x69421d810f0d8d 0x130c242809d10ea)) (q (w 0x4c412c818508f6 0x584073805503f2 0x68c29685750cbe 0x8e44a8409d8046) (w 0x43e2f4850b01ee 0x45204ec09d032d 0xf5c01941158472 0x22346728023110e)))) (q (q (q (w 0x21c04e886b0726 0x5fa019c0930096 0x10bc4558d1d048e 0x40c2b481b88097) (w 0x1c43b80879206 0x21e00380868127 0x1aec56682511905 0x9343d5814310aa)) (q (w 0x4d451c409d800e 0x226a04ec057013a 0x64c0ce809d02e2 0x21c008886718c2) (w 0x1c011842f0dbe 0x12c0ca8093015a 0x2ca2008c42f0a4a 0x22ac433812d0a66))) (q (q (w 0xa8c078825d0fd2 0x99423b840105c6 0x1c58c809b0386 0x21e21787f50097) (w 0x232049c73910ed 0x412046c5f10062 0x5c410f808d087a 0x168c01c82d903f2)) (q (w 0x24c01181a302c2 0x4b44b3408d800e 0xb4204ec477162e 0x1d2a081c2af056e) (w 0x144437a8573135a 0x10c04e810313f6 0x10cc330805706e2 0x21d443788570882))))))) (q (q (q (q (q (q (w 0x5c40fc81970126 0x15c02140938346 0x2b421e88650207 0x68c0b881f90126) (w 0x21c04680550dbe 0x90434740878046 0x198405580c5046a 0xcc0088086811b)) (q (w 0x91c53180968023 0x40c42d40878802 0x221c0fc81710dbe 0x44a049c0ad0046) (w 0xcc0088891010e 0x7414b4011885e 0x2cec06e88b48067 0x1cac4738909142a))) (q (q (w 0x832043c6030e5a 0xce14b80330152 0x238411a825712a1 0x3161848a2d0156) (w 0x31451682390155 0x128407440ab8612 0x32e408740c58936 0x1b3c4d689550f22)) (q (w 0x1e4116825b0926 0xbaa03cc65b0c06 0xabc05540dd8526 0x7e4095806114b2) (w 0x4c51a8cf48157 0x45407b813d0c3e 0x1e3433e87430ebe 0x17a452387910f16)))) (q (q (q (w 0x4e296865b0c06 0x3a63d684490fb1 0x21dc088804110e5 0x1f2c3e18078820b) (w 0x112421b84470f8e 0x3a402a8c3f020a 0x1014274814100f3 0xc0108247023a)) (q (w 0x1e2074c011085e 0x47412380e9094a 0x4421780030042 0x29dc5478a4a80f3) (w 0x4a074c87710e6 0x1fa43ef87d70fc2 0x1e9a009c7e50fa6 0xe444b889d0156))) (q (q (w 0x10dc33d8055005a 0x2ac3d5402d815a 0xb444d88a510ce 0x10dc33d80ad0026) (w 0x295c0e180e900aa 0x30c195831f0cf6 0x11dc252800906c6 0x19b43f584ef14da)) (q (w 0x8403c814712a6 0x47420280230006 0x442558011085e 0x2940998d3e8023) (w 0x24240d088c08027 0x1cdc39580f50cfa 0x17ac49c84cf0b92 0xe8c07f402183f2))))) (q (q (q (q (w 0x25bc285402d874a 0x2c4445940798bd2 0x1ad2055c65d0d72 0x2c5207ac2350472) (w 0x3d44e4899d06d6 0x17a42c080610cd6 0x186301865d03f2 0x136400e83210dcd)) (q (w 0x1cdc4e283bf0692 0x1a2c3498955126e 0xefa00ec0ad0bd6 0x1a2c00e893700ee) (w 0x1364242895f09f2 0x17ac0098a9b09a6 0x1d1a009c133015a 0x4cc05681290d16))) (q (q (w 0x1db41b480de803b 0x17241d181250c42 0x239c1df83490ba2 0x2b42f58955126e) (w 0x1f3c0fe4077825a 0x239c39b81150c42 0x1214345869312aa 0x15c1a780cb08f6)) (q (w 0x62a06fc6030bd2 0x239c35682490d7a 0x160429786cf0da6 0x35c2f4817117ce) (w 0x8fa07fc60303f2 0x2c4a087c12d128a 0x9240bd855104ae 0x1a4c4738bef0e6e)))) (q (q (q (w 0x2a40fc8ac30d16 0x17a40968057013e 0x294505850a8223 0xc5c06e41158476) (w 0xe940d440dd8526 0x255449b8125077e 0x1f140fc80ad0d16 0x1c2411c82350bd2)) (q (w 0x1c48b411d815a 0x4ae00382428253 0x215209ec0071541 0x1c1894143800e) (w 0x5ee0038d1882c3 0x1a20bfc0070301 0x1c35d4069800e 0x616003833e8303))) (q (q (w 0x8820c9c0070479 0x1c1324197800e 0x68e00386d6833b 0x19a0d2c0070401) (w 0x1c0bb4067800e 0x5c45138c0c800f 0x5de32f85310aea 0x7dc0138119003d)) (q (w 0x34a4084401f8756 0x7fa013c65f02a6 0x318a084c54b1246 0x83c09f84d508fa) (w 0x4bc0f2837716e6 0x5544a8412f8a5a 0x17ac49b88e70492 0x6a611a8c6282ab)))))) (q (q (q (q (q (w 0x3ee244812d01f5 0x160411a82390155 0x2ae32e860300f2 0x30fc3dd81330ccd) (w 0x5dc36c81308373 0x2fa439b4177849a 0x49c0bb41c5966e 0x29dc436867b038a)) (q (w 0x197c42b80570046 0x5b4513417790e6 0x153a0b6c13f03c2 0x1df433e89830066) (w 0x318c12481fb0f06 0x11ec58a86e302da 0x2540d98b610212 0x5dc43a85e90c06))) (q (q (w 0x15c32f83710372 0x20dc437887310ae 0xce011867b10da 0x7e40bc81a10261) (w 0x1f0c2ba816d02ef 0x15c1b8802309b6 0x6e630d81330cbe 0x2fac1a9887109fd)) (q (w 0x9ec094856b00c6 0x11bc25a806f034a 0x9340e885fd007e 0x100401187df0f4a) (w 0x11ec2ad4063880a 0x133c0d685a70522 0x1cb43ad854f03fe 0x4a61b8865f0dda)))) (q (q (q (w 0x42460c871f0ec9 0xefc14885c90746 0x15d409489370692 0x19ec30d81b900c6) (w 0x8c1b880e50bd6 0x49c32f81b50362 0xcc05680570cce 0x47444c40638802)) (q (w 0x5da094c0231126 0x199c09985eb1142 0x2b4094816d0aea 0x5de02b83710cbe) (w 0x1c24084847b0351 0x5dc301809516c2 0x15c031812902da 0xcc2f5867b015a))) (q (q (w 0xdc4072865f0802 0x1bc0d240638046 0x20cc00987b880df 0x4e32f803310be) (w 0xfc13d84b500dd 0x93409881d104a2 0x8c42e867b080a 0x6d43ce80130272)) (q (w 0x17ac05680fb0fae 0xcc42e85750cbe 0x4e03180230802 0x13449b876d0425) (w 0x4fc0b6875b0092 0x2d84242847b12a2 0xfe32f80950366 0x2b442f88330155))))) (q (q (q (q (w 0x7744a8404990ba 0xefc2e683a3009b 0x1e243c589370e86 0xdbc02484c70852) (w 0x8d411c803f06d2 0x2b400988650a32 0x18c419885f10ba 0x17ac011867b0cbe)) (q (w 0x31e2009c4010066 0x1c9426883a5056e 0x24dc5038737077e 0xa44345868f0d26) (w 0x37402b88450196 0x7e40b8804280c7 0x225c04ac05700df 0x39643180ab8046))) (q (q (w 0xefc19885cd02e5 0x1a241b2893712c6 0x32c03182db0d16 0x392031c057108a) (w 0x10040198013194e 0x39652983488027 0x4c20284010225 0xefc01687248027)) (q (w 0x1a2c3478937140e 0x1c92016c05701ca 0x2fa437a870f017a 0xdc42f5802d112a) (w 0x22ac4338877015a 0x4c44d8891114a 0x100401180110cf6 0x1b343ec4013880a)))) (q (q (q (w 0x34842c9402d825a 0x46c128823110a2 0x1aa05ec1f911c2 0x21b401681f902e2) (w 0x7e4118811a805b 0x2a8c3ef8015025a 0x1a2446d8be6802b 0x4b409981a680d7)) (q (w 0x2b400a806b0196 0x8c02b802d0bd6 0xb620080158c1a 0x13fc280802f0e69) (w 0x243409185530176 0x180432a857317e2 0x41c09d85fd0bba 0x4443ec86cd04ce))) (q (q (w 0x5c404e8043187e 0xdc433085e903f2 0x21b4437887310ea 0x15431d84010046) (w 0x374050402f80ae 0x224c44b889906e2 0x2b4037409d815a 0x8c08f809c8143)) (q (w 0xb4011867b005e 0x1f5c09680bc805b 0x2b42f585f11546 0x2aec30a8142805f) (w 0x1a2c282409d8d9a 0x27403bc7d700ee 0x6d43dc82310f3a 0x219433080af0a32))))))))) (q (q (q (q (q (q (q (q (w 0x215c43180ad005e 0x221a016c401005a 0x328c04ec02300de 0x216c4358057015f) (w 0x10042028013005a 0x2ec00f40138022 0x2f0c58c401f8106 0x17c400f402d8136)) (q (w 0x27ec10d84ce803f 0x1a3c3498a070e6e 0x6fc0b0408386e2 0x1eb408c80f1007a) (w 0x8641e88bd91632 0x4cc04180c70136 0x15c2f8841d025a 0x10a05dc3ab06e2))) (q (q (w 0x5c423687cb014a 0x197c44d819503f2 0x15c011867b0176 0xcc446f88948177) (w 0x12144aa89370342 0x7e401085eb0e5e 0x224c44d886d004e 0xdc402b86af0266)) (q (w 0x8630d8023012a 0x226a013c03310ed 0x2b4010865f012a 0x8601180bb004e) (w 0x8404480db0029 0xb405540158046 0x21cc05680aa8043 0x133a00ac0150042)))) (q (q (q (w 0xaac23b89fb130a 0xdc42f88b890606 0xb65f387de8043 0x26b4493815b0172) (w 0x153c57686f508ee 0x26c10c83d1051e 0x10740968021018e 0x17c401185330106)) (q (w 0x861d5837100ae 0xce02b8083018d 0xcc330806f1131 0xb2019c0570046) (w 0x26b43498ac3025a 0xb2c0b086f50172 0x1ebc2a788d11012 0x26c10c83d1051e))) (q (q (w 0xeac01080890066 0x861b880230cf6 0x1b2c61c82af0a21 0x239c36e80f702aa) (w 0x8340af83a50746 0x255449b83bf0ba2 0x22b2016c5eb015a 0x4a40b6802d02ee)) (q (w 0x374072827f0522 0x14cc013872f015a 0x5402b80230cf6 0x2843ef402786e2) (w 0xb602b812d0fb2 0x198446d8be71131 0xb406586af0d12 0x442016c37100ae))))) (q (q (q (q (w 0x21d443787d90cc2 0x8bc02a802d015a 0x8400a8023004e 0x15c07f4021802a) (w 0x225c06f8027826a 0x197444e884b0046 0x249c01e8160805b 0x1f1c3f280f1026e)) (q (w 0x43c10c83d11632 0x1974016809b014a 0x1f92016c3ab0be2 0xce011812d045e) (w 0x225c02b806b0195 0x2b0a037c0330046 0x234415582e71412 0x26c1e8828f0f5e))) (q (q (w 0x22ac044803300de 0x15c011867b005a 0x9a016c3ab1152 0x1bc45580630cba) (w 0x17a40168873015a 0x225c425889d1152 0x8c33d80150042 0x70c2358210802b)) (q (w 0x2e2440487af0012 0x8c04483ab0be2 0x11d4138807e8043 0x664115819f00ba) (w 0x6740c389270382 0x8c11740278046 0x4c0088014805b 0x1d140538186802b)))) (q (q (q (w 0x2f9c08c86d3096a 0x2dc3eb801f048e 0x21742ba867b0026 0x54431865f0046) (w 0x1d243c8805a803f 0x17ac0568be90e1e 0x4432f801f10ae 0x218c42e80130be2)) (q (w 0x7e011867b002a 0x22406d802f10ad 0x4c011801f10ce 0x864394401f802a) (w 0x1ee405986270172 0x7e40668005035e 0x218c011885d0be2 0x1e42002c86710ca))) (q (q (w 0x124263842917d2 0x8d411c803f06de 0x219c00288570a32 0x19ec42e885f1066) (w 0x17a443186610046 0x974013400590ca 0x1ee4097846b0f3a 0x1d7c399850f0492)) (q (w 0x1b4c36a895511ce 0x2bc40fc8be70d9e 0x20cc260802d0fae 0x218c330802310ba) (w 0x18ec02588650bd2 0x1da010c0050042 0x140108857005a 0x218c00f88650cc2)))))) (q (q (q (q (q (w 0x160098011002a 0x26c0528bd90f7d 0x3140c94015813a 0x543b8807308be) (w 0x189c10c40158756 0x249c3df803d0ed2 0x10404c850f0fba 0x221c2f881f902f2)) (q (w 0xe4c448888d0046 0x45200fc057002a 0x193c00587c1024e 0xeac011817d0942) (w 0x49c08a8c968043 0x117400440278016 0x1f2a016c4a1018a 0x49c08a87c70082))) (q (q (w 0x118401080270016 0x11402b802d033a 0x4c00a8393003e 0x3b200ac057000a) (w 0x2fa40b8870f0e92 0x15d4651801f8bd6 0x221c446889110d6 0xc010c0230cf6)) (q (w 0x9e0088005002a 0x226c436865b0239 0x2da4369402f9126 0xd8c0858be7151e) (w 0x15d43ec814114d6 0xcc056801e8067 0x19ec2ba865b0082 0x7c0508876803f)))) (q (q (q (w 0x11402b8023005e 0x225c08f8872803f 0x840138393003e 0x8c00280130022) (w 0x45c0054015802a 0x1140018865005a 0x33cc13d400b90b6 0x1f5c12882310356)) (q (w 0x45c02081310c4a 0x338c3b287830c06 0x19ec0018be910ca 0x8c42e88630aea) (w 0x219c00588570bd6 0x4c008801510b6 0x2bc435400b800a 0x1efc052809c802b))) (q (q (w 0x4c0058057012e 0x1402b8015000a 0x8ac13980b0802b 0x7e01180890946) (w 0x2c00f801510b5 0x1636f8013000a 0x12005c0310fb1 0x743e040138a76)) (q (w 0x21b43fc8231049a 0x2be43d240158046 0x37c38481350462 0x68c00a88990cba) (w 0x226c436816f015a 0x1542d180390046 0xe40fc8102802b 0x232400a81710b46))))) (q (q (q (q (w 0x7e12687f8803b 0x18432e813501fd 0x21bc43b801f10ea 0x2b40548c3f013e) (w 0xe402b8015003a 0x4c02a88c90b46 0x252009c0050022 0x12ac443886b1946)) (q (w 0x23242d180390046 0x4e00280130a76 0x1fe200ac7f50009 0x94c2de4007800e) (w 0x7c42b085dd0c26 0x14ec0338bcd0d9a 0x88c1498844803b 0x2b444c87df025a))) (q (q (w 0x7e02b889310da 0x168c01c811f0015 0x1c00e801f003a 0x542d180390046) (w 0x1e00280130022 0x7420080930015 0x1400384670956 0x142d185590026)) (q (w 0x155c1a3894c800b 0x143c01581d50d82 0x17a405284390896 0x8ec0fc86030cb6) (w 0x10cc220839c800f 0x2e301865b0902 0x78412c816b042d 0x1c4c37e80f48023)))) (q (q (q (w 0x7e40db814b04b2 0xe9c24586030bd2 0x560fc8cf88027 0x1a444d78019039d) (w 0x6636786d512aa 0x110400c86810029 0x8e40fc85e906e2 0x31c1028c7a802b)) (q (w 0x7602b86930d62 0x1cdc395867d0145 0x232010c235003f 0x13142618309145a) (w 0xaec220843308fe 0xae11a8c38804f 0x34a016c8db0169 0x1d4c2c1818f039a))) (q (q (w 0x53432482290d2a 0x26bc3c8804f091a 0x1b544d686890d3a 0x96c11682ad1776) (w 0x124430189d900fa 0x1484474888a805f 0x16640064031888a 0x234c5b88624801b)) (q (w 0x222c396872b11ce 0x285448580588067 0x29940c18304807b 0x25342bd82ad16fe) (w 0xcc19c8441007a 0x17a42408603010a 0xea01fc53106e2 0x1b043958623064a))))))) (q (q (q (q (q (q (w 0x35a01dc5e90eee 0xd140f383070882 0x234c0b480f307c2 0x21412c82550076) (w 0x1cb201dc1f90c06 0xdc42678a330cae 0x2e30f800a8083 0x1160e586d102a5)) (q (w 0x7e4038825b0ef5 0x13bc24e81d88093 0x11144ce404b89d2 0x1ee2027c5e90476) (w 0x1f1c3e087cb1a22 0x1e8c688879c80b3 0x1e843d387a50f56 0x216432f803080b7))) (q (q (w 0xc644088850f7a 0x22ac43385330081 0x8ec22282951136 0x8c002803100b2) (w 0xdc402740418bd2 0x180c44087bd10b2 0x220c018865f0902 0x22a2018c881110a)) (q (w 0x8c24080410c66 0x22b2020c0050062 0xc402c80410292 0x2ed2020c023000a) (w 0xdc426b87370d26 0x140008481037a 0x29e405288c2809f 0x1204011804f112e)))) (q (q (q (w 0x16409980050002 0x13e01180050002 0x4cc0a286891769 0x164027885d10c6) (w 0x13e01180050002 0x13c44d89f110cd 0x13e00280010046 0x221a02eca411769)) (q (w 0x13c42d806193e2 0x13e01180050002 0xc63de81330061 0x164099804f0081) (w 0x13c01180050062 0x29400380788063 0xe4c67286030476 0x20fc44488790f7e))) (q (q (w 0xc4446885b1122 0x204a003c005009e 0x1a4c128873701de 0x18345da80a511c2) (w 0x9445d4403186e2 0x29e405288e11186 0x40118031112e 0x1c002860d037a)) (q (w 0x27c43e040318266 0x401180310083 0x352c56f4031800a 0x2e5c0ba86f708ee) (w 0x1cdc12882150b72 0x18fc4dc88e111b6 0x7e45da86890d26 0x218c3dc8133014a))))) (q (q (q (q (w 0xc4419885f10ba 0x400381bd0046 0x8c0304031800a 0xc402cc85b009f) (w 0x92018c0050002 0xdc432c823b088a 0x220417788830cc2 0x52444c4025800a)) (q (w 0x230c0c688e080c3 0x14ac15980a500ba 0x1c099802300c2 0x22a2003c031004a) (w 0x1e01880070292 0x143de80230081 0x5243dc4007800e 0x1e003803110ca))) (q (q (w 0x1c42d804f10f1 0x140004007800a 0x8c57f889a804b 0x1adc0b340318902) (w 0x1a4c0e389090e6e 0x8dc4c088e10d12 0x29456f8bb50466 0x25dc2ec8b988083)) (q (w 0xc402a8040809f 0x1c16c8039004a 0x38c29988a88063 0x10409980308083) (w 0x5c444c4031804a 0x94446d8b97042a 0x7e45da88e10d12 0x10623b80a50046)))) (q (q (q (w 0xda448d88a102a1 0x1cdc26984d7085e 0x26044708693038e 0x2ed41188233046e) (w 0x15402080a515be 0x1ba44fc4041829e 0x1762f682d901c6 0xc402e81330081)) (q (w 0xc60a48025000e 0x1f042ce86630f95 0x1062ed87bb0046 0x1f1a02ec73302c5) (w 0x143de80070082 0x1ac44340318062 0x14fc49d40418046 0x10342968bd10556))) (q (q (w 0x8c443808f10d6 0x18c0bc850e80c7 0x7e402080c7008e 0x1efc0118887014a) (w 0x1c018888d10f2 0xc1c94007800a 0xc600380038982 0x1a445f38c7f10b9)) (q (w 0x142c36086c911b6 0x8ec01180a50083 0x76c4fc40638062 0x1ae30d8067881e) (w 0x7e40b886f10a15 0x21b40fc839680df 0x8c11d80a500de 0x1c031802500d6)))))) (q (q (q (q (q (w 0xdc1da40318062 0x27c403387b8806f 0x1782031c0230f82 0xdc03187bb187e) (w 0x8c3e080050f7a 0x1c01887c30f6a 0x2264236804e800f 0x16a018c40d0046)) (q (w 0x6dc46282510302 0x226c3ef84810276 0x2b6c5c586810c02 0xdc40de824d08da) (w 0x8c443885d1132 0xde0028001000e 0x27c442d859d10cd 0x894432404f9716))) (q (q (w 0x140008007009e 0xc201bc0370046 0x3e2018c0070a7e 0x1034003846d00be) (w 0xe4c2ce88ac809f 0xc4206804f14c6 0xc60028001006e 0xde011859d00a1)) (q (w 0x34740dd817b1a41 0x21ac01b80cf0bda 0x23c003803110ea 0xe2018c0050002) (w 0x8c018889713e2 0x3e2000c0050002 0xc00040319782 0x13ac39b81c88003)))) (q (q (q (w 0xf6434586890d26 0x18044e780c903f2 0x11e4240889b19ae 0x1f7c42185e908ee) (w 0x80c01183710d02 0x19844b380570cc2 0x34095400386e2 0x48c55d80d5017e)) (q (w 0x18545f881430242 0x226c1338cd70caa 0x8c09d84770902 0x210c330803e801b) (w 0x265a01bc0231126 0x7c611403f8cc2 0xf401b82350016 0x210c330860316fe))) (q (q (w 0x15c1b880231126 0x1bec559866a8017 0x1104054809f0032 0x17a419c80330082) (w 0xdc444988430cc2 0x5200cc1f910ba 0x64010888b0866 0x1e94006800b0c7a)) (q (w 0x1c0028003026a 0x15c44988430cf6 0x21741b886810fbe 0xe01180010cc2) (w 0x924631828b0c41 0x19842f48163098a 0x89a005c05508f2 0x2c070888b0882))))) (q (q (q (q (w 0x5943b187311386 0x1a4c33e88e711a6 0x1bb437589e7140e 0x15c4fd816d0dea) (w 0x19842f482b306e2 0x2aea005c0230cf6 0xd431281430462 0x1b4c50a875f004e)) (q (w 0x15cc0b88be713c6 0x99c30086150caa 0x19ec33085e919ae 0x11dc419885f0046) (w 0x120443384830fae 0xe9c122400d8016 0x27c3bb872b0b92 0x1bc4bf89dd0152))) (q (q (w 0x19842f481f902e2 0x8c33d8bd110be 0x13200ac00d0016 0x17341d38745064a) (w 0x1b4c3bb872b0b92 0x5c45f3897f13ba 0x19842f482b903f2 0x34005883310be)) (q (w 0x2f4400a8239046a 0x1c00180230cf6 0x27e2001c0250002 0x1204005cc33081a) (w 0x26c3018078801b 0x11ac15281891136 0x8c018853f085e 0x321a00ac40d0c36)))) (q (q (q (w 0x257c217803f010e 0x1141de80130062 0x8d411c800b0c06 0x103433085e9002a) (w 0x3401188931086 0x36348805c8017 0x2c00686d517cd 0x344045401380aa)) (q (w 0x4fc35c86970cde 0x2fbc3af81250492 0x1b4c36a895511ce 0xaec5f383d90d9e) (w 0x14b42f481f917a2 0x39c23c84c7098a 0x4c096800b0cc2 0x4e0038001004a))) (q (q (w 0x143450a83250055 0x1ddc395874502b2 0x17241cf85cd074e 0x27744bf86cf0da6) (w 0x17a40fc817117ce 0x1034009852d0cc2 0x401280030016 0x16744524013800e)) (q (w 0x2c02a80130cc6 0x1c00080250006 0x11ac54a89f88007 0x103414f80310a7e) (w 0xc43c80590c36 0xe0008007000a 0x8c44b867b17a1 0x2204011889714f2)))))))) (q (q (q (q (q (w 0xc2ac80050017 0x118420589528007 0x102009c0070006 0x2a3404d8703003a) (w 0x76434d8285073e 0x127c07583bd02fa 0x6dc01e87df04aa 0x196c30180110092)) (q (w 0x11dc0fc867b0bd2 0x94449885d0026 0x13bc1b187eb0002 0x1c2308023028e) (w 0x1e92008c0030816 0x3f40be87df0122 0x4444d8075059a 0x8c42e81470fd6))) (q (q (w 0x4c23b800708c2 0x46001840b004a 0x3f452b8a910315 0x1ab43c8842910ce) (w 0x2f9c4f886d3135a 0x11dc012801102e2 0x118420580010026 0x8c33d8003000e)) (q (w 0xc20584610062 0x140058003800e 0x21b2001c0030ab2 0x2e01188870bb6) (w 0x4643b85db1121 0x27c442d85db10ad 0x2e00180250016 0x1104262814d0501)))) (q (q (q (w 0x2425c813c8027 0x2aec18081e903de 0x1bc0218231008e 0x1ae200ac17103f2) (w 0x304337895f02da 0x92400a809f145a 0x1e7c13380d90026 0x15bc00b80f3024e)) (q (w 0x1ccc0068207024a 0x25544738691135e 0x1b54155853f0bda 0x2f4415d80110d9e) (w 0x17a40fc859d17ce 0x14b441b886f0cc2 0x1c2ed802310da 0x9400580030002))) (q (q (w 0x20fc444810c8017 0x8c012800b110e 0x176c440400b8006 0xc4468873000a) (w 0xe44074400b8016 0x13a4277847706c6 0x1f62006c40f0046 0x343218b5f020a)) (q (w 0x14b442b840f0052 0x21a443681470322 0x40038023000a 0x2172000c00b0006) (w 0x8c260889302ae 0x344f8837a801b 0x360058001004a 0x13a427684550185))))) (q (q (w 0x103c0a38d2d08ee 0x2c0068001000e 0x212c2f04001804a 0x2b40118897113a) (w 0x4440800310e6 0x16341274001800a 0x2cfc2f68c2f032e 0x2a41b686888007)) (q (w 0x8c44989331586 0x120402a80010b46 0x6f4003c9f1004a 0x940118005044a) (w 0x2c32e80068017 0x6143ef4007804a 0x4b44f8805109b6 0x17))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1966133),(1,1148557009375445205),(2,1761333),(3,572010483889381408),(4,14631420108),(5,626470506145500298065536950305),(7,1085495067840979108),(13,52),(17,231),(18,704565),(22,1022631564349997881334673350687),(23,314474553042879634492673663007),(28,917576),(29,174245675893532108689176367026672855646261),(37,9408852908468805566609),(41,10331212619153411276902),(42,67),(48,9298194897145512239133),(52,1148557009711145149),(61,572025878663061566),(81,1022631564349997881334673391669),(117,68010305574074396729147551),(128,562979093835128840),(149,12685000861),(171,3911142137025113169973),(191,140204713058495),(205,139104395993141),(235,1387177408666705956),(274,1135033558256771145),(293,9408875428115404546150),(358,1148541614333091997),(638,8892344072205713907872),(695,18791276561),(749,53332153114677),(780,1148553159608090783),(807,1013431976446304413),(1133,3383607),(1152,20804255797),(1165,140204712886460),(1194,3416373),(1272,6912925769),(1373,1148521270884950173),(1377,18791079968),(1439,1148557009375371469),(1510,140203907473567),(1526,8265145769249180598430),(1561,16576921702),(1611,88517128732700),(1668,96767761178685),(1680,1148557009710866622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569906 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x1ec01d81f51a11 0x120402a85a30f4a 0x89432e8135024e 0x1400080070016) (w 0x944f88023004a 0x1e00085a30072 0x4011819b110d 0x193a005c02513e2)) (q (w 0x1f0420584fd01d6 0x4044368c970fbe 0x221c0fc8157005e 0x15c00085a31126) (w 0x94003800b044a 0xe401289f10046 0x246a003c0010b46 0x1a4690824b17da))) (q (q (w 0x8c0bf8b3f0006 0x14ec00780088007 0x9445e6861902ba 0x28c48087df03ae) (w 0x1a244aa88db005a 0x226c44980010d16 0x8c00380251866 0x1941c68080801b)) (q (w 0x1864095800900da 0x1f7c55d8bcd04ce 0x1e94093812d03ea 0x1f04006856f1586) (w 0x21b4001822500c2 0x1444d8c330bb6 0x9400380010046 0xe01289f10982)))) (q (q (w 0x51c166804b00a5 0x1f04006840b08c2 0x7e40ab810110da 0x1c449889b110e) (w 0x2c112805705b2 0x27c401180250006 0x42d18039004a 0x36)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h20 h27 h44 h59 h92 h96 h114 h122 h124 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569906 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3999,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 (R u27 Z1251 27) 57),(R u124 Z2252 124),Z3105⟩,⟨⟨Z403,Z4129,Z403,Z403⟩,(R u37 (R u1 Z1672 1) 37),Z2388,Z3395⟩,⟨Z722,Z1867,(R (R u114 Z2589 114) u122 122),Z3670⟩,⟨(R u20 Z999 20),Z2047,Z2824,Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4039 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1475 85),(R u101 Z2311 101),Z3179⟩,⟨⟨(R u12 Z463 12),Z4158,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1753,Z2413,Z3470⟩,⟨Z774,(R u37 Z1906 37),Z2643,Z3742⟩,⟨(R u85 Z1069 85),(R u57 Z2067 57),Z2858,Z3908⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4086,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1524 u32 32),Z2343,(R Z3232 u59 59)⟩,⟨(R u12 Z576 12),Z1797,Z2435,Z3563⟩,⟨(R u96 Z813 96),(R u37 Z1960 37),(R u124 Z2690 124),Z3786⟩,⟨(R u85 Z1112 85),(R Z2141 u44 44),(R u57 Z2916 57),Z3954⟩⟩,⟨⟨⟨Z284,Z4109,Z284,Z284⟩,(R u96 Z1583 96),Z2368,Z3278⟩,⟨(R Z668 u69 69),(R Z1839 u44 44),Z2472,Z3632⟩,⟨(R u20 Z897 20),Z2009,(R u114 Z2792 114),Z3830⟩,⟨(R u20 Z1189 20),(R (R (R Z2195 u11 11) u44 44) u59 59),(R u121 Z2942 121),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1310 u28 28),Z2260,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z411 1),Z4135,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u101 (R u65 Z1698 65) 101),Z2392,Z3432⟩,⟨Z740,(R u37 (R Z1888 u5 5) 37),Z2594,Z3710⟩,⟨(R (R u20 Z1013 20) u28 28),Z2051,Z2838,Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4044 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1487 85),(R u101 Z2320 101),Z3183⟩,⟨⟨(R u12 Z473 12),Z4163,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1760,Z2417,Z3509⟩,⟨(R u12 Z778 12),(R u37 Z1911 37),Z2647,Z3756⟩,⟨(R u21 Z1077 21),(R u57 Z2080 57),Z2881,Z3916⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z4093,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,(R u96 Z1540 96),Z2348,(R Z3237 u59 59)⟩,⟨(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),Z1808,Z2445,Z3569⟩,⟨(R u96 Z823 96),(R u37 Z1974 37),(R u37 (R u21 Z2720 21) 37),Z3792⟩,⟨(R u21 Z1142 21),Z2154,(R u57 Z2924 57),Z3959⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4114,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1595,Z2372,Z3319⟩,⟨Z674,(R Z1843 u44 44),(R Z2484 u128 128),Z3651⟩,⟨Z936,Z2019,(R u114 Z2796 114),Z3835⟩,⟨(R u96 Z1216 96),Z2203,(R u57 Z2953 57),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2271 u76 76),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z440 65),Z4140,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1723,Z2401,Z3437⟩,⟨Z751,(R u101 Z1892 101),(R Z2619 u59 59),Z3716⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2055,Z2842,Z3886⟩⟩,⟨⟨⟨Z88,(R Z4049 u90 90),Z88,Z88⟩,Z1500,Z2330,(R (R Z3205 u122 122) u128 128)⟩,⟨Z492,Z1772,Z2424,Z3515⟩,⟨(R u12 Z788 12),(R u101 Z1935 101),(R u20 Z2666 20),Z3761⟩,⟨(R u21 Z1083 21),(R u121 Z2102 121),Z2888,Z3942⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4100,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,Z1553,Z2356,(R Z3259 u128 128)⟩,⟨(R Z642 u5 5),Z1813,(R Z2457 u44 44),Z3575⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1987 101),(R u101 (R u85 Z2746 85) 101),Z3820⟩,⟨(R u85 Z1158 85),(R Z2167 u122 122),(R u57 Z2928 57),(R Z3964 u90 90)⟩⟩,⟨⟨⟨Z343,Z4119,Z343,Z343⟩,(R u96 (R u92 Z1637 92) 96),Z2376,Z3327⟩,⟨Z703,Z1848,Z2488,Z3656⟩,⟨(R u27 (R u20 Z945 20) 27),Z2028,Z2803,Z3861⟩,⟨(R u96 Z1223 96),Z2217,(R u124 (R u121 Z3028 121) 124),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4016,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2299,Z3155⟩,⟨⟨(R u65 Z450 65),Z4152,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1749,Z2408,Z3452⟩,⟨Z764,(R u101 Z1898 101),Z2636,Z3722⟩,⟨(R u85 Z1064 85),Z2059,Z2852,(R Z3901 u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4082,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1518,Z2339,(R (R Z3210 u122 122) u128 128)⟩,⟨Z551,Z1782,Z2428,Z3524⟩,⟨Z805,(R u101 Z1939 101),(R u124 Z2681 124),Z3769⟩,⟨(R u85 Z1107 85),Z2117,(R Z2909 u128 128),Z3949⟩⟩,⟨⟨⟨Z174,Z4104,Z174,Z174⟩,(R u27 Z1571 27),Z2362,Z3263⟩,⟨Z648,Z1818,(R Z2461 u44 44),Z3598⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1997 101),(R Z2776 u50 50),Z3826⟩,⟨(R u85 Z1168 85),Z2181,(R u121 Z2937 121),Z3970⟩⟩,⟨⟨⟨Z360,Z4124,Z360,Z360⟩,(R u96 (R u92 Z1649 92) 96),Z2383,Z3335⟩,⟨Z712,Z1856,(R u114 Z2580 114),Z3663⟩,⟨Z981,Z2042,Z2813,Z3874⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2221,(R u124 (R u92 Z3087 92) 124),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4000,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1282 u90 90) u91 91),Z2254,(R u57 Z3106 57)⟩,⟨⟨Z404,Z4131,Z404,Z404⟩,(R u37 (R u1 Z1677 1) 37),Z2389,Z3401⟩,⟨Z723,Z1868,(R (R u114 Z2591 114) u122 122),Z3680⟩,⟨(R u20 Z1001 20),Z2048,Z2829,Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4040 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1478 85),(R u101 Z2313 101),Z3180⟩,⟨⟨(R u12 Z470 12),Z4159,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u114 Z1755 114),Z2414,Z3491⟩,⟨Z775,(R u37 Z1907 37),Z2644,Z3745⟩,⟨(R u85 Z1073 85),(R u57 Z2070 57),Z2859,Z3909⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4089,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1529 96),Z2344,(R Z3233 u59 59)⟩,⟨(R (R u12 (R Z586 u11 11) 12) u28 28),Z1799,Z2437,Z3564⟩,⟨(R u96 Z817 96),(R u37 Z1969 37),(R u37 (R u21 Z2710 21) 37),Z3787⟩,⟨Z1128,Z2142,(R u57 Z2917 57),Z3955⟩⟩,⟨⟨⟨Z287,Z4110,Z287,Z287⟩,(R u96 Z1587 96),Z2369,(R (R Z3286 u32 32) u60 60)⟩,⟨(R Z669 u69 69),(R Z1840 u44 44),Z2474,Z3635⟩,⟨(R Z908 u50 50),Z2011,Z2793,Z3831⟩,⟨(R u20 Z1195 20),(R (R Z2196 u11 11) u59 59),(R u121 Z2943 121),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4007,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1311 u28 28),(R u124 Z2261 124),(R u57 Z3118 57)⟩,⟨⟨(R Z429 u11 11),Z4136,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u101 (R u65 Z1703 65) 101),Z2394,Z3433⟩,⟨(R Z746 u11 11),(R u101 Z1889 101),(R Z2615 u59 59),Z3712⟩,⟨(R (R u20 Z1014 20) u28 28),Z2052,Z2839,Z3883⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4045 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1490 85),(R u101 Z2322 101),Z3184⟩,⟨⟨(R u12 Z474 12),Z4164,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1765,Z2418,Z3510⟩,⟨(R u12 Z782 12),(R u101 Z1932 101),Z2653,Z3758⟩,⟨(R u21 Z1078 21),(R u121 Z2093 121),Z2882,Z3917⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4095,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u96 Z1541 96),Z2349,Z3251⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z1809,Z2449,Z3570⟩,⟨Z830,Z1983,(R u101 (R u85 Z2736 85) 101),Z3810⟩,⟨(R u21 Z1144 21),Z2158,(R u57 Z2925 57),Z3960⟩⟩,⟨⟨⟨Z331,Z4115,Z331,Z331⟩,Z1599,Z2373,Z3321⟩,⟨Z677,(R Z1844 u44 44),(R Z2485 u128 128),Z3652⟩,⟨(R u27 (R u20 Z941 20) 27),Z2022,(R u114 Z2797 114),Z3840⟩,⟨(R u96 Z1217 96),Z2205,(R u57 Z2956 57),(R Z3983 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4013,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z443 65),Z4148,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1727,Z2402,Z3439⟩,⟨Z753,(R u101 Z1894 101),(R Z2620 u59 59),Z3718⟩,⟨(R u85 Z1060 85),Z2056,Z2849,Z3892⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4079,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1506,Z2332,(R (R Z3206 u122 122) u128 128)⟩,⟨Z503,Z1773,Z2425,Z3517⟩,⟨(R u12 Z790 12),(R u101 Z1936 101),(R u114 Z2674 114),Z3762⟩,⟨(R u21 Z1085 21),(R u121 Z2106 121),Z2889,(R Z3944 u90 90)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4101,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u27 Z1565 27),Z2358,(R Z3260 u128 128)⟩,⟨(R Z643 u5 5),Z1814,(R Z2458 u44 44),Z3577⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1988 101),Z2753,Z3821⟩,⟨(R u85 Z1159 85),(R Z2168 u122 122),(R (R u57 Z2929 57) u59 59),Z3967⟩⟩,⟨⟨⟨Z346,Z4120,Z346,Z346⟩,(R u96 (R u92 Z1638 92) 96),Z2377,Z3328⟩,⟨Z706,Z1849,(R Z2511 u50 50),Z3658⟩,⟨(R u20 Z946 20),Z2029,Z2806,Z3866⟩,⟨Z1224,Z2218,(R u121 Z3036 121),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4036 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1449 21),(R u101 Z2304 101),Z3158⟩,⟨⟨Z459,Z4153,Z459,Z459⟩,(R u114 Z1750 114),Z2409,Z3454⟩,⟨Z771,(R u101 Z1901 101),Z2639,Z3724⟩,⟨(R u85 Z1065 85),Z2062,Z2854,Z3904⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4083,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1519,Z2340,Z3211⟩,⟨Z556,Z1785,Z2429,Z3525⟩,⟨(R u96 Z806 96),(R u101 Z1941 101),(R u124 (R u114 Z2684 114) 124),Z3773⟩,⟨(R u85 Z1108 85),(R Z2138 u44 44),(R Z2910 u128 128),Z3950⟩⟩,⟨⟨⟨Z180,Z4105,Z180,Z180⟩,(R u27 Z1572 27),Z2365,Z3266⟩,⟨Z651,Z1819,Z2462,Z3602⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1998 101),(R Z2778 u50 50),Z3827⟩,⟨(R u85 Z1170 85),(R (R Z2191 u44 44) u59 59),(R u121 Z2938 121),Z3971⟩⟩,⟨⟨⟨Z379,Z4126,Z379,Z379⟩,(R (R u96 Z1656 96) u128 128),Z2385,Z3337⟩,⟨Z718,Z1859,(R u114 Z2583 114),Z3665⟩,⟨(R (R Z983 u84 84) u91 91),Z2043,Z2814,Z3875⟩,⟨(R u57 Z1242 57),Z2222,(R u124 (R u92 Z3088 92) 124),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4003,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1305,(R u124 Z2255 124),(R u57 Z3111 57)⟩,⟨⟨Z405,Z4132,Z405,Z405⟩,(R u37 (R u1 Z1678 1) 37),Z2390,Z3403⟩,⟨Z724,Z1869,(R (R u114 Z2592 114) u122 122),Z3707⟩,⟨(R (R u20 Z1010 20) u28 28),Z2049,Z2832,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4041 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1481 85),(R u101 Z2316 101),Z3181⟩,⟨⟨(R u12 Z471 12),Z4160,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u114 Z1757 114),Z2415,Z3495⟩,⟨Z776,(R u37 Z1908 37),Z2645,Z3746⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2074 57),Z2875,Z3911⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4090,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1530 96),Z2345,(R Z3234 u59 59)⟩,⟨(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44),Z1800,Z2439,Z3566⟩,⟨Z818,(R u37 Z1970 37),(R u37 (R u21 Z2716 21) 37),Z3789⟩,⟨Z1129,(R Z2143 u44 44),(R u57 Z2918 57),Z3956⟩⟩,⟨⟨⟨Z288,Z4112,Z288,Z288⟩,(R u96 Z1588 96),Z2370,Z3317⟩,⟨(R Z670 u69 69),Z1841,(R Z2482 u128 128),Z3641⟩,⟨(R u114 Z928 114),Z2016,Z2794,Z3832⟩,⟨(R u20 Z1201 20),Z2198,(R (R u121 Z2945 121) u122 122),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4008,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1312 u28 28),(R u124 Z2263 124),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z434 65),Z4137,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u101 (R u65 Z1704 65) 101),Z2395,Z3434⟩,⟨(R Z747 u11 11),(R u101 Z1890 101),(R Z2616 u59 59),Z3713⟩,⟨(R (R u20 Z1015 20) u28 28),Z2053,Z2840,Z3884⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4046 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1493 85),Z2325,Z3192⟩,⟨⟨(R u12 Z475 12),Z4167,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1770,Z2420,Z3512⟩,⟨(R u12 Z784 12),(R u101 Z1933 101),(R u20 Z2654 20),Z3759⟩,⟨(R u21 Z1080 21),(R u121 Z2096 121),Z2884,Z3940⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4096,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,(R u96 Z1542 96),Z2351,Z3257⟩,⟨Z618,Z1810,Z2451,Z3572⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1985 101),(R u101 (R u85 Z2742 85) 101),Z3816⟩,⟨(R u21 Z1145 21),(R Z2164 u122 122),(R u57 Z2926 57),Z3961⟩⟩,⟨⟨⟨Z334,Z4117,Z334,Z334⟩,(R Z1605 u91 91),Z2374,Z3322⟩,⟨Z694,Z1846,(R Z2486 u128 128),Z3653⟩,⟨(R u20 Z943 20),Z2023,(R u114 Z2798 114),Z3841⟩,⟨Z1218,Z2211,(R u124 (R u121 Z3026 121) 124),(R Z3984 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4014,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R u37 Z2287 37),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z446 65),Z4149,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1735 u50 50),Z2404,Z3445⟩,⟨Z762,(R u101 Z1895 101),Z2626,Z3719⟩,⟨(R u85 Z1061 85),Z2057,Z2850,Z3896⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4080,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1507,Z2333,(R (R Z3207 u122 122) u128 128)⟩,⟨(R (R Z506 u76 76) u90 90),Z1774,Z2426,Z3521⟩,⟨(R u12 Z795 12),(R u101 Z1937 101),(R u124 (R u114 Z2675 114) 124),Z3763⟩,⟨(R u85 Z1103 85),(R u121 Z2109 121),(R Z2906 u128 128),Z3947⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4102,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u27 Z1566 27),Z2359,(R Z3261 u128 128)⟩,⟨Z645,Z1815,Z2459,Z3578⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1995 101),Z2767,Z3823⟩,⟨(R u85 Z1166 85),(R Z2169 u122 122),(R u121 Z2935 121),Z3968⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4122,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 (R u92 Z1643 92) 96),Z2379,Z3331⟩,⟨Z707,Z1853,(R u121 (R u114 Z2516 114) 121),Z3660⟩,⟨(R u27 Z954 27),Z2030,Z2811,Z3868⟩,⟨(R u96 Z1228 96),Z2219,(R u121 Z3037 121),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4037 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1452 21),(R u101 Z2307 101),Z3167⟩,⟨⟨(R u12 Z460 12),Z4154,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1751,Z2411,Z3465⟩,⟨Z772,(R u101 (R Z1904 u69 69) 101),Z2641,Z3735⟩,⟨(R u85 Z1066 85),Z2063,Z2855,Z3906⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1520,Z2341,Z3227⟩,⟨(R (R Z559 u76 76) u91 91),Z1788,Z2430,Z3545⟩,⟨Z807,Z1958,(R u114 Z2685 114),Z3774⟩,⟨(R u85 Z1109 85),(R Z2139 u44 44),(R Z2911 u128 128),Z3951⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4107,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R Z1577 u32 32),Z2366,Z3267⟩,⟨Z657,Z1822,Z2466,Z3610⟩,⟨Z883,(R u101 Z1999 101),(R u114 Z2790 114),Z3828⟩,⟨(R u85 Z1171 85),(R (R (R Z2193 u11 11) u44 44) u59 59),(R u121 Z2939 121),Z3972⟩⟩,⟨⟨⟨Z400,Z4127,Z400,Z400⟩,Z1659,Z2386,Z3339⟩,⟨Z720,Z1865,(R u114 Z2586 114),Z3666⟩,⟨(R u20 Z992 20),Z2045,Z2815,Z3876⟩,⟨(R u57 Z1245 57),Z2250,(R u124 (R u92 Z3098 92) 124),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4004,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1309 u28 28),(R u124 Z2257 124),(R u57 Z3112 57)⟩,⟨⟨Z406,Z4134,Z406,Z406⟩,(R u101 (R u65 Z1692 65) 101),Z2391,Z3408⟩,⟨Z734,Z1870,(R (R u114 Z2593 114) u122 122),Z3708⟩,⟨(R (R u20 Z1011 20) u28 28),Z2050,Z2837,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4043 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1484 85),(R u101 Z2317 101),Z3182⟩,⟨⟨(R u12 Z472 12),Z4161,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u114 Z1758 114),Z2416,Z3508⟩,⟨Z777,(R u37 Z1910 37),Z2646,Z3752⟩,⟨Z1076,(R u57 Z2076 57),Z2880,Z3914⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,Z1536,Z2346,(R Z3236 u59 59)⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z1801,Z2444,Z3568⟩,⟨(R u96 Z819 96),(R u37 Z1971 37),(R u37 (R u21 Z2719 21) 37),Z3791⟩,⟨(R u21 Z1140 21),Z2145,(R u57 Z2923 57),Z3957⟩⟩,⟨⟨⟨Z293,Z4113,Z293,Z293⟩,(R u96 Z1589 96),Z2371,Z3318⟩,⟨Z671,(R Z1842 u44 44),Z2483,Z3645⟩,⟨(R (R Z930 u84 84) u90 90),Z2017,Z2795,Z3833⟩,⟨(R Z1206 u32 32),Z2201,(R u57 Z2952 57),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4009,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1314 u28 28),(R u124 Z2266 124),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z437 65),Z4139,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1712,Z2399,Z3436⟩,⟨(R Z750 u11 11),(R u101 Z1891 101),(R Z2618 u59 59),Z3715⟩,⟨(R u21 Z1050 21),Z2054,Z2841,Z3885⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4048 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1496,Z2329,Z3204⟩,⟨Z478,Z1771,Z2421,Z3514⟩,⟨Z786,(R u101 Z1934 101),(R u20 Z2657 20),Z3760⟩,⟨(R u21 Z1081 21),(R u121 Z2100 121),Z2885,Z3941⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4099,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1546,Z2354,(R Z3258 u128 128)⟩,⟨(R Z639 u5 5),Z1811,(R Z2456 u44 44),Z3574⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1986 101),(R u101 (R u85 Z2745 85) 101),Z3817⟩,⟨(R u85 Z1156 85),(R Z2166 u122 122),(R u57 Z2927 57),Z3962⟩⟩,⟨⟨⟨Z335,Z4118,Z335,Z335⟩,(R u96 (R u92 Z1633 92) 96),Z2375,Z3325⟩,⟨Z701,Z1847,(R Z2487 u128 128),Z3654⟩,⟨(R u27 (R u20 Z944 20) 27),Z2025,Z2799,Z3854⟩,⟨(R u96 Z1222 96),Z2214,(R u124 (R u121 Z3027 121) 124),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4015,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R u37 Z2291 37),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z449 65),Z4150,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1737 u50 50),Z2406,Z3447⟩,⟨Z763,(R u101 Z1896 101),Z2630,Z3721⟩,⟨(R u85 Z1062 85),Z2058,Z2851,Z3898⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4081,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1517,Z2335,(R Z3209 u122 122)⟩,⟨(R (R Z509 u76 76) u90 90),Z1775,Z2427,Z3522⟩,⟨(R Z801 u32 32),(R u101 Z1938 101),(R u124 Z2678 124),Z3764⟩,⟨(R u85 Z1106 85),Z2112,(R Z2907 u128 128),Z3948⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4103,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,(R u27 Z1570 27),Z2361,(R Z3262 u128 128)⟩,⟨Z647,Z1817,(R Z2460 u44 44),Z3579⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1996 101),Z2768,Z3825⟩,⟨(R u85 Z1167 85),Z2170,(R u121 Z2936 121),Z3969⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4123,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 (R u92 Z1644 92) 96),Z2382,Z3333⟩,⟨Z708,Z1855,(R u114 Z2579 114),Z3661⟩,⟨(R u27 Z956 27),Z2031,Z2812,Z3873⟩,⟨(R Z1231 u84 84),Z2220,(R u121 Z3039 121),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4038 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1461 21),(R u101 Z2310 101),Z3178⟩,⟨⟨(R u12 Z462 12),Z4155,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u114 Z1752 114),Z2412,Z3467⟩,⟨Z773,Z1905,Z2642,Z3737⟩,⟨(R u85 Z1068 85),Z2064,Z2856,Z3907⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4085,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1521 u32 32),Z2342,Z3231⟩,⟨(R (R Z562 u76 76) u91 91),Z1796,Z2432,Z3546⟩,⟨(R u96 Z811 96),(R u37 Z1959 37),(R u124 (R u114 Z2687 114) 124),Z3784⟩,⟨(R u85 Z1111 85),(R Z2140 u44 44),(R u57 Z2915 57),Z3952⟩⟩,⟨⟨⟨Z247,Z4108,Z247,Z247⟩,(R u96 Z1582 96),Z2367,Z3272⟩,⟨(R Z666 u69 69),Z1825,Z2468,Z3620⟩,⟨(R u20 Z894 20),(R u101 Z2000 101),(R u114 Z2791 114),Z3829⟩,⟨Z1182,(R (R (R Z2194 u11 11) u44 44) u59 59),(R u121 Z2940 121),Z3974⟩⟩,⟨⟨⟨Z402,Z4128,Z402,Z402⟩,(R u37 (R u1 Z1666 1) 37),Z2387,Z3341⟩,⟨Z721,Z1866,(R (R u114 Z2588 114) u122 122),Z3668⟩,⟨(R u20 Z993 20),Z2046,Z2823,Z3877⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2251,(R (R u124 (R Z3099 u122 122) 124) u128 128),Z3998⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

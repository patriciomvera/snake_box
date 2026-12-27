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
private def s2569906 : Store4 := (node (node (node (node (node (node (lf 141841429446660) (lf 17046986878) (lf 141841429446660) (lf 141841429446660)) (lf 94905178124558541550665754) (lf 53332555702301) (lf 114852675792889672658419772)) (node (node (lf 14161191059) (lf 15772418144) (lf 14161191059) (lf 14161191059)) (lf 117111747322053) (lf 1013431976714764448) (lf 3227941)) (node (lf 123705863954577) (lf 1053962173398220994) (lf 1007723) (lf 3440993)) (node (lf 15906250925) (lf 14430150867) (lf 111225898279995991730552880) (lf 123154966773776))) (node (node (node (lf 2483200005) (lf 14227767363) (lf 2483200005) (lf 2483200005)) (lf 11658900734477227884572) (lf 139103053717709) (lf 14093889002893577404510)) (node (node (lf 85771907383428) (lf 16108052592) (lf 85771907383428) (lf 85771907383428)) (lf 1468229558850871362) (lf 107598678076773038304034852) (lf 3375413)) (node (lf 3557138469) (lf 15906480269) (lf 132507057823949) (lf 3457383)) (node (lf 11879702695) (lf 121510599237829) (lf 1007667) (lf 125354795368476))) (node (node (node (lf 13356032135) (lf 17046683715) (lf 13356032135) (lf 13356032135)) (lf 17114325167) (lf 140202833862871) (lf 3162371)) (node (lf 85837127537679366701088780) (lf 44535120437257) (lf 127008828350631) (lf 3277117)) (node (lf 127005338427527) (lf 16040714383) (lf 69826572574799) (lf 3359091)) (node (lf 7583703057) (lf 123709622509781) (lf 8389566517) (lf 15302115428))) (node (node (node (lf 87420906365063) (lf 14227955796) (lf 87420906365063) (lf 87420906365063)) (lf 811075) (lf 53332690051153) (lf 3244301)) (node (lf 855771900802187406) (lf 8560262138234951729288) (lf 7584161893) (lf 3539273)) (node (lf 1925293) (lf 123709085573265) (lf 131407143362735) (lf 3359103)) (node (lf 11363464594523139899412) (lf 14967070931) (lf 8389615675) (lf 1753123)))) (node (node (node (node (lf 1597573) (lf 14227767348) (lf 1597573) (lf 1597573)) (lf 12819325107) (lf 123709890978005) (lf 114852675792886373586534460)) (node (node (lf 1220629) (lf 126459138850916) (lf 1220629) (lf 1220629)) (lf 117111478853765) (lf 1859683) (lf 3424553)) (node (lf 15100813469) (lf 5436448781) (lf 2056427) (lf 3539297)) (node (lf 15906349229) (lf 14430134419) (lf 132507192074417) (lf 138548129792016))) (node (node (node (lf 10000343173) (lf 15033172035) (lf 10000343173) (lf 10000343173)) (lf 12684992669) (lf 9298167940976811344076) (lf 14093884496544365527102)) (node (node (lf 153933775536136) (lf 17047576702) (lf 153933775536136) (lf 153933775536136)) (lf 118210990497927) (lf 1062977070778040516) (lf 3506485)) (node (lf 6778298373) (lf 6375989319) (lf 139104127590605) (lf 3244397)) (node (lf 12819226791) (lf 990910679573217428) (lf 13651140117477859147826) (lf 131951865233436))) (node (node (node (lf 4899020805) (lf 123158724870216) (lf 4899020805) (lf 4899020805)) (lf 1144019321196232862) (lf 140202833862815) (lf 3252619)) (node (lf 121506840682651) (lf 12101532526851584983048) (lf 8781695141208057757862) (lf 3178821)) (node (lf 3288637449) (lf 62127843434569) (lf 69826438094895) (lf 3539315)) (node (lf 132503030849681) (lf 15101272279) (lf 2089207) (lf 16107421808))) (node (node (node (lf 113811198828687) (lf 139652204838996) (lf 113811198828687) (lf 113811198828687)) (lf 1859779) (lf 53332555735073) (lf 3424537)) (node (lf 999903581619609742) (lf 745551) (lf 15638257893) (lf 3293515)) (node (lf 1532067) (lf 132506252353741) (lf 9372026984762365821102) (lf 3473791)) (node (lf 93091568025196665124454420) (lf 16846119067) (lf 17114833147) (lf 15301640227)))) (node (node (node (node (lf 1335443) (lf 15435874356) (lf 1335443) (lf 1335443)) (lf 9224227824150620029082) (lf 121510733455517) (lf 139105000063196)) (node (node (lf 3556941829) (lf 138553766936676) (lf 3556941829) (lf 3556941829)) (lf 125908377182341) (lf 8634112179769926238370) (lf 3162411)) (node (lf 319523) (lf 7315496973) (lf 68727060930637) (lf 3391845)) (node (lf 3288719399) (lf 12544308438262509879364) (lf 1085498367650955440) (lf 10940022812))) (node (node (node (lf 13221601413) (lf 15435874371) (lf 13221601413) (lf 13221601413)) (lf 1135011022429847708) (lf 69825498701915) (lf 1148555360443547838)) (node (lf 87421711769747) (lf 127008023044231) (lf 1062977070777794724) (lf 3424567)) (node (lf 125905692565637) (lf 14966989007) (lf 9298240007368016167084) (lf 3342703)) (node (lf 16040583343) (lf 119311441748167) (lf 2023603) (lf 1335454))) (node (node (node (lf 598025) (lf 15772221512) (lf 598025) (lf 598025)) (lf 1548465) (lf 140202699579599) (lf 3350935)) (node (lf 8117414157133615939732) (lf 128106595147973) (lf 1908841) (lf 3227975)) (node (lf 1333122667527847944) (lf 62128917192781) (lf 140203907735783) (lf 3219847)) (node (lf 1080961229026328720) (lf 14564368585) (lf 17114783959) (lf 1335348))) (node (node (node (lf 6493974569610265067656) (lf 1753195) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 55531042054213) (lf 12987084341976450596896) (lf 3244315)) (node (lf 6509830173) (lf 1679555) (lf 132506789388489) (lf 3424597)) (node (lf 3288703013) (lf 123709085524113) (lf 62129856946225) (lf 10604380176)) (node (lf 170428463464486) (lf 68725987057755) (lf 17114816699) (lf 1925155)))) (node (node (node (node (lf 872488965) (lf 16912449588) (lf 872488965) (lf 872488965)) (lf 33538661785629) (lf 123709890928797) (lf 139104060407996)) (node (node (lf 46732801187861) (lf 131956831289446) (lf 46732801187861) (lf 46732801187861)) (lf 8412670172895966150788) (lf 107598678076773038304280644) (lf 3309867)) (node (lf 1368227) (lf 14832738501) (lf 110016382146554406048989228) (lf 3539301)) (node (lf 3154436111) (lf 102762974726246480931749908) (lf 958547) (lf 109961632350236))) (node (node (node (lf 11208302727) (lf 16107044931) (lf 11208302727) (lf 11208302727)) (lf 1432213954964701230) (lf 123710025195735) (lf 70927023841393)) (node (lf 981886983952629915) (lf 8486466157489704943750) (lf 13208337187768711561254) (lf 3391803)) (node (lf 385063) (lf 16040714439) (lf 1957999) (lf 3457393)) (node (lf 3288719377) (lf 1108007568621101266) (lf 1859763) (lf 13423067208))) (node (node (node (lf 9887797121270329483268) (lf 14363033684) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1597507) (lf 9371954918371161194702) (lf 3514795)) (node (lf 122606352326811) (lf 128106595147913) (lf 62129454243913) (lf 3408201)) (node (lf 10994736881380318609442) (lf 62128917192721) (lf 140203907735727) (lf 3441021)) (node (lf 483379) (lf 6241869851) (lf 1908953) (lf 13422362659))) (node (node (node (lf 7674638256168252850312) (lf 17047404670) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 55531042021381) (lf 123710025179297) (lf 3440925)) (node (lf 88521357631633) (lf 1794255) (lf 1925227) (lf 3211615)) (node (lf 7315234853) (lf 8265082710607389065360) (lf 111225898279995991999184976) (lf 13087408144)) (node (lf 8254890043) (lf 53332555767885) (lf 68727732019261) (lf 16107462768))))) (node (node (node (node (node (lf 1106053) (lf 548916) (lf 1106053) (lf 1106053)) (lf 12819341499) (lf 68725987057693) (lf 114852675792889672658288700)) (node (node (lf 12013756563) (lf 131956428636256) (lf 12013756563) (lf 12013756563)) (lf 125907840344261) (lf 1013431976714698912) (lf 3309861)) (node (lf 15100813471) (lf 1679437) (lf 1941739) (lf 3473761)) (node (lf 12684992677) (lf 14698586323) (lf 111225898279994892218925104) (lf 125353990062096))) (node (node (node (lf 4630683653) (lf 14228676692) (lf 4630683653) (lf 4630683653)) (lf 12685107357) (lf 121510330736797) (lf 14093889002893577404478)) (node (node (lf 116558232961156) (lf 16912449643) (lf 116558232961156) (lf 116558232961156)) (lf 118211393167559) (lf 130307766132933) (lf 3391797)) (node (lf 6778363941) (lf 8707854109071898083468) (lf 132507057823917) (lf 3506535)) (node (lf 12819243183) (lf 119311307415701) (lf 811091) (lf 126454307012636))) (node (node (node (lf 1122313) (lf 17047249022) (lf 1122313) (lf 1122313)) (lf 17114325151) (lf 123710025162911) (lf 3187075)) (node (lf 85837127663781805736280084) (lf 12101532530700077023300) (lf 131407143297191) (lf 3211583)) (node (lf 95668720124038) (lf 8781650092566125265038) (lf 69826572574767) (lf 3391859)) (node (lf 11216124826914795126800) (lf 119311441764553) (lf 7852564565) (lf 15436333158))) (node (node (node (lf 96217938927759) (lf 15772319828) (lf 96217938927759) (lf 96217938927759)) (lf 1614019) (lf 53332690051105) (lf 3490065)) (node (lf 999887088878043278) (lf 8560262142083443769480) (lf 7047258185) (lf 3162443)) (node (lf 1433763) (lf 132505178595473) (lf 140203773255855) (lf 3383707)) (node (lf 11363716799950764785700) (lf 16846151899) (lf 8523833435) (lf 1753251)))) (node (node (node (node (lf 1204359) (lf 1753140) (lf 1204359) (lf 1204359)) (lf 12819325083) (lf 139103322218715) (lf 139105067180253)) (node (node (lf 1946329093) (lf 15301697636) (lf 1946329093) (lf 1946329093)) (lf 125908377247941) (lf 6913040483) (lf 3457321)) (node (lf 15100813457) (lf 6241755205) (lf 1941613) (lf 3228003)) (node (lf 15906218125) (lf 8043744303020015894674) (lf 1085498367919587536) (lf 139647641436176))) (node (node (node (lf 11074084997) (lf 15033983072) (lf 11074084997) (lf 11074084997)) (lf 16980091053) (lf 8265136760400524181660) (lf 140204578824415)) (node (node (lf 1269787) (lf 138554572243056) (lf 1269787) (lf 1269787)) (lf 127008023109831) (lf 1062977070778040484) (lf 3522869)) (node (lf 55528894341157) (lf 7449731143) (lf 139104127590573) (lf 3309933)) (node (lf 11745419407) (lf 972894631594852500) (lf 2056439) (lf 138548935098396))) (node (node (node (lf 139273) (lf 125357748158536) (lf 139273) (lf 139273)) (lf 1564861) (lf 140202699612375) (lf 3260675)) (node (lf 121508719730843) (lf 12101532530700077023240) (lf 9076843046387410583718) (lf 3227973)) (node (lf 1333091880531165192) (lf 62128917192783) (lf 110620845065368920025317422) (lf 3252619)) (node (lf 11879686289) (lf 14564384969) (lf 2023655) (lf 16912728188))) (node (node (node (lf 927837190414786694) (lf 15034138720) (lf 927837190414786694) (lf 927837190414786694)) (lf 1613893) (lf 12987084341976450695248) (lf 3473689)) (node (lf 999903581552459918) (lf 876623) (lf 16175145191) (lf 3342667)) (node (lf 1925307) (lf 123709085556881) (lf 9372022478413690945710) (lf 3506559)) (node (lf 11363716799950764670996) (lf 9224371956933029675162) (lf 16980599003) (lf 15302156388)))) (node (node (node (node (lf 1597587) (lf 876596) (lf 1597587) (lf 1597587)) (lf 1548349) (lf 139103053766813) (lf 139105000063164)) (node (node (lf 5704425477) (lf 139653278580836) (lf 5704425477) (lf 5704425477)) (lf 7822338331541218279556) (lf 1876069) (lf 3195179)) (node (lf 417827) (lf 14027432133) (lf 68727060930605) (lf 3424613)) (node (lf 4228259887) (lf 12544200348022960848916) (lf 1085497268139327664) (lf 10469408796))) (node (node (node (lf 11074183301) (lf 15436636262) (lf 11074183301) (lf 11074183301)) (lf 1564735) (lf 69825498701903) (lf 1148555359906676926)) (node (lf 102815008792731) (lf 7896134315035445444742) (lf 1892455) (lf 3473719)) (node (lf 94569074278532) (lf 16040730831) (lf 8855504637150434525356) (lf 3375473)) (node (lf 16040452239) (lf 122610110881991) (lf 2056419) (lf 1294388))) (node (node (node (lf 110510650499207) (lf 131954818023496) (lf 110510650499207) (lf 110510650499207)) (lf 1548449) (lf 122609976598687) (lf 3416479)) (node (lf 8117414157133615939724) (lf 119311039013063) (lf 62129454243941) (lf 3293511)) (node (lf 1333122667527831560) (lf 62128917192777) (lf 132507192058063) (lf 3375485)) (node (lf 1466419) (lf 15101272265) (lf 16577781975) (lf 1597475))) (node (node (node (lf 7674566190327676371080) (lf 1925334) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 46734143692805) (lf 12987084341976316379168) (lf 3277083)) (node (lf 53328528777233) (lf 1794253) (lf 15638241481) (lf 3473749)) (node (lf 4094042157) (lf 132505178546321) (lf 70926084202545) (lf 10939924496)) (node (lf 1531963) (lf 53332555816989) (lf 16846119099) (lf 1335403)))) (node (node (node (node (lf 1409359877) (lf 17046683700) (lf 1409359877) (lf 1409359877)) (lf 68723570810925) (lf 139103322218701) (lf 2089087)) (node (node (lf 46732801122309) (lf 138553901154406) (lf 46732801122309) (lf 46732801122309)) (lf 1630279) (lf 107598678076773038304280612) (lf 3326251)) (node (lf 1466531) (lf 15906480325) (lf 110016824881924623630434348) (lf 3359079)) (node (lf 7449468967) (lf 12544308438262509764628) (lf 958515) (lf 116558702215196))) (node (node (node (lf 13355786375) (lf 16107724912) (lf 13355786375) (lf 13355786375)) (lf 12819325087) (lf 140202833862875) (lf 70927023841377)) (node (lf 981886983818403986) (lf 1646665) (lf 13208364209916567142438) (lf 3440955)) (node (lf 6912598055) (lf 13893165199) (lf 69826572574823) (lf 3482023)) (node (lf 7583703087) (lf 1108004270019068102) (lf 1126035161941164210) (lf 14228373588))) (node (node (node (lf 86321394720901) (lf 123159530176596) (lf 86321394720901) (lf 86321394720901)) (lf 565315) (lf 8265145767599913156766) (lf 3547567)) (node (lf 122606352326799) (lf 119311039013061) (lf 7584161895) (lf 3424585)) (node (lf 1433773) (lf 123709085573321) (lf 132507191861423) (lf 3473789)) (node (lf 12550824083) (lf 6376087579) (lf 16510681304) (lf 13423108168))) (node (node (node (lf 7674638256168252833928) (lf 125359358771296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97926090784102505085681668) (lf 123709890961617) (lf 3490077)) (node (lf 10805829789) (lf 1925327) (lf 893035) (lf 3318163)) (node (lf 7315365933) (lf 8855378520966094717072) (lf 111225898279995991999184944) (lf 109960827043856)) (node (lf 4228341787) (lf 68725987057749) (lf 70926889492541) (lf 16912449571))))) (node (node (node (node (node (lf 1204357) (lf 1597492) (lf 1204357) (lf 1204357)) (lf 12685107379) (lf 68725718556749) (lf 114852675792889672121417788)) (node (node (lf 14161240211) (lf 138553498501216) (lf 14161240211) (lf 14161240211)) (lf 112713432342661) (lf 1013431976446263456) (lf 3375401)) (node (lf 10805813393) (lf 5436448837) (lf 1958123) (lf 3490145)) (node (lf 11611185293) (lf 14295916691) (lf 132507192107241) (lf 126453501706256))) (node (node (node (lf 4630814725) (lf 1753155) (lf 4630814725) (lf 4630814725)) (lf 16980091067) (lf 139103053717661) (lf 14093889002893577273406)) (node (node (lf 270357) (lf 16913358972) (lf 270357) (lf 270357)) (lf 127007486189767) (lf 130307766132901) (lf 3424565)) (node (lf 3557072901) (lf 1695823) (lf 139104396091597) (lf 3539303)) (node (lf 11879702671) (lf 121510330671253) (lf 811059) (lf 10469859356))) (node (node (node (lf 73733) (lf 116561655005256) (lf 73733) (lf 73733)) (lf 140200551866527) (lf 140202833862863) (lf 3195139)) (node (lf 85837127663780156267462668) (lf 12101424440460528091144) (lf 9076870068535266394310) (lf 3277119)) (node (lf 3288653861) (lf 1712209) (lf 69826438291535) (lf 3473779)) (node (lf 11879702673) (lf 14564384981) (lf 7852564533) (lf 1294443))) (node (node (node (lf 113810124972175) (lf 131955623329876) (lf 113810124972175) (lf 113810124972175)) (lf 1630403) (lf 53332689952801) (lf 3375385)) (node (lf 999903581619609754) (lf 8560262142083443753096) (lf 7584161865) (lf 3195211)) (node (lf 1532079) (lf 123709085556937) (lf 9372026984762366017710) (lf 3408255)) (node (lf 11363716799950764785684) (lf 14967070875) (lf 8523833403) (lf 15033172003)))) (node (node (node (node (lf 1335431) (lf 15033172020) (lf 1335431) (lf 1335431)) (lf 12550824091) (lf 123709890977949) (lf 139105067049149)) (node (node (lf 3557007381) (lf 15772450916) (lf 3557007381) (lf 3557007381)) (lf 117111747289221) (lf 106993846205060452603936802) (lf 3506473)) (node (lf 1335331) (lf 7315497029) (lf 68727060930661) (lf 3342691)) (node (lf 8707709976289488437388) (lf 1744981) (lf 1085498367919587504) (lf 10604478492))) (node (node (node (lf 13221568645) (lf 15301640259) (lf 13221568645) (lf 13221568645)) (lf 16980091037) (lf 9298167940976811278492) (lf 1148555360443678942)) (node (node (lf 155037179543579) (lf 139654083887216) (lf 155037179543579) (lf 155037179543579)) (lf 118211393151111) (lf 1044961022799544484) (lf 3359031)) (node (lf 55528894275589) (lf 7449862223) (lf 130307497500845) (lf 3244399)) (node (lf 16040452263) (lf 990909030104334484) (lf 2023651) (lf 139648446742556))) (node (node (node (lf 4899086345) (lf 126457259802696) (lf 4899086345) (lf 4899086345)) (lf 1564849) (lf 122610245099679) (lf 3293443)) (node (lf 121508719730837) (lf 12101532530700077006856) (lf 9076870068535266164902) (lf 3342661)) (node (lf 1333122667527847972) (lf 53331750412305) (lf 110621361578709332567638062) (lf 3449251)) (node (lf 16174686381) (lf 123709622493385) (lf 2023639) (lf 17046945918))) (node (node (node (lf 44531361882121) (lf 15302574180) (lf 44531361882121) (lf 44531361882121)) (lf 46734412161093) (lf 12986944728738600452128) (lf 3490073)) (node (lf 1318945) (lf 12175328519692063703106) (lf 15638257865) (lf 3375445)) (node (lf 1053944579064430754) (lf 132505178579089) (lf 1974385) (lf 3539327)) (node (lf 516147) (lf 1810525) (lf 16980598971) (lf 15435874339)))) (node (node (node (node (lf 873787397950718084) (lf 1925172) (lf 873787397950718084) (lf 873787397950718084)) (lf 33539064504349) (lf 123709890928845) (lf 139104999932092)) (node (node (lf 5704687637) (lf 15435915366) (lf 5704687637) (lf 5704687637)) (lf 8412634141899923931268) (lf 59930430971973) (lf 3244331)) (node (lf 811043) (lf 14832771277) (lf 68726792429645) (lf 3457381)) (node (lf 7449485359) (lf 12544308438262509879316) (lf 1007733) (lf 10469531676))) (node (node (node (lf 13221666949) (lf 1925187) (lf 13221666949) (lf 13221666949)) (lf 8523341883) (lf 1576312652513886286) (lf 1148553160883421374)) (node (lf 120407194837147) (lf 8486430125394151096454) (lf 13208364209916567371846) (lf 3506487)) (node (lf 125355399856260) (lf 14027448463) (lf 9298240007368015970476) (lf 3408241)) (node (lf 8781505959783715618958) (lf 9076798002144061571270) (lf 2056403) (lf 1294403))) (node (node (node (lf 110510650499205) (lf 138551887888456) (lf 110510650499205) (lf 110510650499205)) (lf 1450145) (lf 140202699579551) (lf 3449251)) (node (lf 8117414155484147122316) (lf 128107132035271) (lf 57731273498697) (lf 3342663)) (node (lf 483373) (lf 53331750363153) (lf 132507192058031) (lf 3391869)) (node (lf 434227) (lf 1008925627905638600) (lf 2023657) (lf 1335363))) (node (node (node (lf 7674638247921714299016) (lf 16107880560) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 55530236715013) (lf 123710025212121) (lf 3375389)) (node (lf 6509830161) (lf 1925325) (lf 16175145161) (lf 3490133)) (node (lf 7315267629) (lf 132506252353681) (lf 70926084186161) (lf 9664102416)) (node (lf 4228358203) (lf 68725718605909) (lf 9372081034554964132026) (lf 1925283)))) (node (node (node (node (lf 2483101701) (lf 13422362691) (lf 2483101701) (lf 2483101701)) (lf 68723570810909) (lf 123709890863261) (lf 70927023824991)) (node (node (lf 117108525670547) (lf 139653412798566) (lf 117108525670547) (lf 117108525670547)) (lf 56630151028807) (lf 107598678058756990325784612) (lf 3178801)) (node (lf 1859747) (lf 13758931085) (lf 110016824868412175078228012) (lf 3408231)) (node (lf 4228243471) (lf 119311307530437) (lf 1007715) (lf 14362574876))) (node (node (node (lf 11208351879) (lf 16912449603) (lf 11208351879) (lf 11208351879)) (lf 17114325179) (lf 123710025195679) (lf 70927023743073)) (node (lf 981886983952621714) (lf 44535120453701) (lf 131407277777095) (lf 3178813)) (node (lf 843815) (lf 16040845519) (lf 62129856897103) (lf 3506545)) (node (lf 3288702993) (lf 1108007568621101254) (lf 8389566565) (lf 1753246))) (node (node (node (lf 95118293082253) (lf 125358553464916) (lf 95118293082253) (lf 95118293082253)) (lf 581699) (lf 9371954918371161129118) (lf 3383707)) (node (lf 105014032031887) (lf 8560262142083443769540) (lf 7047274569) (lf 3457353)) (node (lf 1417379) (lf 132505178595529) (lf 140203773452495) (lf 3506557)) (node (lf 102266595197074) (lf 8255135771) (lf 2056315) (lf 14227767331))) (node (node (node (lf 10403094675) (lf 126458870415456) (lf 10403094675) (lf 10403094675)) (lf 97926681079912863791333380) (lf 123709890961569) (lf 3522845)) (node (lf 123705863954589) (lf 1794243) (lf 909419) (lf 3375457)) (node (lf 7315234829) (lf 1728595) (lf 111225344864161882050265136) (lf 116557896908816)) (node (lf 8254906427) (lf 53332555767837) (lf 68726792364093) (lf 16912769148))))) (node (node (node (node (node (lf 1335429) (lf 13422362676) (lf 1335429) (lf 1335429)) (lf 12685107355) (lf 68725718556701) (lf 114852565098911132447113276)) (node (node (lf 945853788618653843) (lf 139653010145376) (lf 945853788618653843) (lf 945853788618653843)) (lf 125908377215173) (lf 1013430876934635680) (lf 3408169)) (node (lf 123705863938193) (lf 7315529805) (lf 1925347) (lf 3514795)) (node (lf 15906218149) (lf 14698602707) (lf 132507192107185) (lf 131951059927056))) (node (node (node (lf 9463472261) (lf 1753283) (lf 9463472261) (lf 9463472261)) (lf 139100906021021) (lf 139103053652125) (lf 14093889002892771967038)) (node (node (lf 172041) (lf 17046683755) (lf 172041) (lf 172041)) (lf 127008023060679) (lf 128108474179749) (lf 3473717)) (node (lf 6778429477) (lf 6376005711) (lf 139104396091565) (lf 3178861)) (node (lf 16040468655) (lf 990910679573217476) (lf 679987) (lf 15771861020))) (node (node (node (lf 4899020805) (lf 14362935368) (lf 4899020805) (lf 4899020805)) (lf 140200551768223) (lf 123710025097375) (lf 3227907)) (node (lf 85837127663781805736230924) (lf 99135754491495030974873608) (lf 9076870068535266394278) (lf 3547567)) (node (lf 7046750245) (lf 53331750412361) (lf 69826438291503) (lf 3506547)) (node (lf 16174686383) (lf 123709622509769) (lf 7852433461) (lf 1925278))) (node (node (node (lf 96217938911367) (lf 138552693194836) (lf 96217938911367) (lf 96217938911367)) (lf 1728707) (lf 70925010313297) (lf 3408153)) (node (lf 8191210140627843104910) (lf 745549) (lf 132506789404901) (lf 3244363)) (node (lf 1925295) (lf 114912724066449) (lf 8855513644349823500462) (lf 3441023)) (node (lf 11363716796102272647188) (lf 14698569883) (lf 8255135803) (lf 15033720928)))) (node (node (node (node (lf 1597575) (lf 15301640244) (lf 1597575) (lf 1597575)) (lf 16845856923) (lf 139103053766869) (lf 139104127525053)) (node (node (lf 5704491029) (lf 131956697071716) (lf 5704491029) (lf 5704491029)) (lf 125907840311429) (lf 15504023779) (lf 3522857)) (node (lf 303139) (lf 5167947789) (lf 62129722662957) (lf 3375461)) (node (lf 1433647) (lf 51132995510293) (lf 1085498367919390896) (lf 10469269532))) (node (node (node (lf 11074117765) (lf 15302418532) (lf 11074117765) (lf 11074117765)) (lf 139100905906333) (lf 1826911) (lf 1148555360443678910)) (node (node (lf 155037179789339) (lf 139654889193596) (lf 155037179789339) (lf 155037179789339)) (lf 127007486173319) (lf 1062975421309026468) (lf 3408183)) (node (lf 88255274414894044026257412) (lf 14027448519) (lf 139104127393965) (lf 3285391)) (node (lf 12819226767) (lf 990910679573102740) (lf 2023635) (lf 1294371))) (node (node (node (lf 4899086345) (lf 13422649416) (lf 4899086345) (lf 4899086345)) (lf 1564833) (lf 140202699612319) (lf 3326211)) (node (lf 6936696433977169445004) (lf 119310502125765) (lf 9076870067985174806694) (lf 3211591)) (node (lf 1333122666856742920) (lf 53331750395977) (lf 110621361574202983892762670) (lf 3187075)) (node (lf 16174686353) (lf 15101272277) (lf 17114783975) (lf 426019))) (node (node (node (lf 82209907429036952849072136) (lf 15436791910) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 55530505183301) (lf 12987084341976450695200) (lf 3522841)) (node (lf 2214830097) (lf 1695949) (lf 16175145189) (lf 3391829)) (node (lf 1417261) (lf 132506252353737) (lf 70926084202605) (lf 85771570872336)) (node (lf 516135) (lf 53332555817045) (lf 17114816731) (lf 15436374118)))) (node (node (node (node (lf 1089541) (lf 16107044916) (lf 1089541) (lf 1089541)) (lf 68723570860085) (lf 139103322218709) (lf 1139548160517701820)) (node (node (lf 29139004465157) (lf 15772467302) (lf 29139004465157) (lf 29139004465157)) (lf 8412670170696942895236) (lf 59930162274341) (lf 3260715)) (node (lf 1351843) (lf 15906513101) (lf 68726792429613) (lf 3506533)) (node (lf 4228243495) (lf 12544308434414017740820) (lf 958563) (lf 13087506460))) (node (node (node (lf 13221798021) (lf 1597547) (lf 13221798021) (lf 13221798021)) (lf 8523341871) (lf 1576329145188302926) (lf 9408965512754617893054)) (node (lf 981871590655615122) (lf 8486466154191170060422) (lf 13208364209916567371814) (lf 3522871)) (node (lf 1368103) (lf 14966972615) (lf 9298226494919463764140) (lf 3441009)) (node (lf 1450033) (lf 999917878962176198) (lf 1859795) (lf 1597598))) (node (node (node (lf 109960357789828) (lf 139651399532616) (lf 109960357789828) (lf 109960357789828)) (lf 104466222547104) (lf 140202699514015) (lf 3482023)) (node (lf 8117414157133615890572) (lf 119310502125705) (lf 7047274597) (lf 3375433)) (node (lf 876589) (lf 62127843385361) (lf 140203907735759) (lf 3416479)) (node (lf 3959857203) (lf 1794139) (lf 2023641) (lf 1597603))) (node (node (node (lf 7674638256168252850316) (lf 16913186940) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 55531042086981) (lf 123710025212065) (lf 3391773)) (node (lf 1297089471455658000) (lf 1695939) (lf 1080992019110461640) (lf 3539285)) (node (lf 4094009381) (lf 8855446076609906966728) (lf 62129722499121) (lf 9664225296)) (node (lf 4094124083) (lf 68725718605853) (lf 2072701) (lf 16107044899)))) (node (node (node (node (lf 4630585349) (lf 13423370312) (lf 4630585349) (lf 4630585349)) (lf 11658617006051033448476) (lf 139103322218653) (lf 69826438225983)) (node (node (lf 117108525670533) (lf 16107044971) (lf 117108525670533) (lf 117108525670533)) (lf 1468216364308684866) (lf 107598678076771388835266596) (lf 3309873)) (node (lf 1351717) (lf 15906611405) (lf 139104396091621) (lf 3424615)) (node (lf 7449600047) (lf 121510330785989) (lf 1007699) (lf 123155772080156))) (node (node (node (lf 13355835527) (lf 16913031292) (lf 13355835527) (lf 13355835527)) (lf 12819226783) (lf 123710025162959) (lf 70926889525345)) (node (lf 1286173) (lf 40136939708425) (lf 128108608413863) (lf 3244349)) (node (lf 6912598055) (lf 14966972559) (lf 62129856897071) (lf 3539313)) (node (lf 7583703085) (lf 1108007568553951430) (lf 8389566549) (lf 15033679968))) (node (node (node (lf 112710479126669) (lf 126458065109076) (lf 112710479126669) (lf 112710479126669)) (lf 680003) (lf 1843297) (lf 3178765)) (node (lf 122608365592731) (lf 7969930299079227113608) (lf 62129454227529) (lf 3490121)) (node (lf 1532077) (lf 132506252353743) (lf 140203773452463) (lf 3539325)) (node (lf 33538661720085) (lf 14967087323) (lf 8523849851) (lf 14228414548))) (node (node (node (lf 12013707411) (lf 15033262176) (lf 12013707411) (lf 12013707411)) (lf 97926681115943859833552900) (lf 1013431976714764496) (lf 3244321)) (node (lf 10805829777) (lf 1925339) (lf 876643) (lf 3408225)) (node (lf 11879686309) (lf 6107603027) (lf 111225898279995991998988336) (lf 14362476560)) (node (lf 8254873627) (lf 68725987057741) (lf 114852675792889672658419804) (lf 17046683683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22c6334874d0e01 0x177c31248b388de 0x17fc2cf8390916b 0x195c3ac86f3116f) (w 0x128438987150caa 0x22e6286827109be 0x8f611e824102d9 0x1c42120c59f0c49)) (q (w 0x2540f248bb8eae 0x22fe0ea85c7117b 0x23062e884510769 0x1d52461c7630d59) (w 0x231e37f88c58eae 0x232e23788c98bfe 0x56411b813903e1 0x432386490d2a))) (q (q (w 0x233e0d9806a919b 0x18b2468c53b0c45 0xa52469c5af0b6a 0xe9c1d4851f006a) (w 0x23561c185eb0c22 0x235e30885b50751 0xee246cc5e90c21 0x1d8c3b048db8ba2)) (q (w 0xef246fc75311bb 0xa8c1dbc3b70b5e 0xa241d548e1887e 0x2396462873491c7) (w 0x792473c5790bfe 0x147c40748e9811a 0x2172475c8171032 0x23b643288670a3e)))) (q (q (q (w 0x23be44281030f95 0x23c611d823f02d9 0x23ce40383d11011 0x185233bc7570ced) (w 0x1d3433c48f58bd2 0x1d4437248f78d4a 0x1d843b186fc91f3 0x16a247ec47111f7)) (q (w 0x12023a0c65d0e82 0x15f247fc1030892 0x13b42ed49018a16 0x21f442489038b96) (w 0x241e3a686a4920b 0x206c1c0845511b5 0x242640587b31012 0x1272485c8c30d41))) (q (q (w 0x1d5c377490d8b46 0x7a2488c6ff121f 0x1c12489c0c711ee 0x7fc05747058e0e) (w 0x1a8c0f341ff87ba 0x1d3437843dd8ca6 0x31c1cc8679122b 0x246622183b8922f)) (q (w 0x184a48dc281074d 0xaa41de491d8bd2 0xeda1dec5d108aa 0xf64236491f8552) (w 0xf64056492187b6 0x6740cc81f087b3 0x67635681f08333 0x7860f5859b03c1))))) (q (q (q (q (w 0x7ae2e485cd10f1 0x1c6c2cdc7630e65 0x249628f86189247 0x1ba233dc6590cf5) (w 0x56417686990df6 0xe4c2cc839a924f 0x564328869a8727 0x1a6e2d2849c8b33)) (q (w 0xea2494c5ed02d9 0xc4c171492b884a 0x1d5c351492d85c2 0x109c2928618925f) (w 0x1bd438386a89263 0x24d61cb81e71267 0x24de38a873b0de5 0x11ca49cc49d072e))) (q (q (w 0xaa41dd493b9222 0x24ee49d839a927b 0x24d249fc7070de9 0x142c30c49418b8e) (w 0x25163b1871a9287 0x178c31249478e1e 0x252e4a384b89293 0xe5a4a6c4130601)) (q (w 0x1a640ac494f8b4e 0x166e2cd87608d33 0xcdc1ef83190601 0x523b0c485090e) (w 0x31a3dbc7b10f6e 0x5940ee49518806 0x1d624a9c1190286 0x180c0f28955920e)))) (q (q (q (w 0x17040468403043a 0x25663a6875892af 0x7844adc9550c05 0x257e201860292bb) (w 0x258635187570d0d 0xcdc4b1c3e508b1 0x12b24b2c0e901c2 0xf442ed4967850e)) (q (w 0x25ae2d381e492d3 0x1b6a4b6c5cb0bb5 0x25c6380896f8e9a 0x25d623889738596) (w 0x1ac24bbc5e90c59 0x7c4358c7670e9a 0x1d2c32349798c4a 0x25f6000869512f7))) (q (q (w 0x12a425681870a69 0x1a263a6868892ff 0x260e0a689818e6e 0xbb4000897b0dcd) (w 0x2326464846a92f7 0x11cc4c2c8c70c05 0x26260ea81e2930f 0x126a4c5c74b0dcd)) (q (w 0x1d5c36c498d8b3a 0x104c1f5498f8dde 0x14a42544991816a 0x265629484aa9327) (w 0x3a24cbc1d503e1 0x8bc0b6499981da 0x109c4a64227844e 0x2536093849c845f)))))) (q (q (q (q (q (w 0x193a4cdc8c30dad 0x168c24c464f8ca2 0x1bbc38883910ca3 0x1c14235499d8ca6) (w 0x1bfc237499f8ed6 0x49c0a649a18ca6 0x26962f585ba9347 0x171c1fe80990729)) (q (w 0xc04297816c934f 0x186430a85eb0bda 0x3a24d4c22f044e 0x138c24e49ab81f6) (w 0x6840a149ad824e 0x50a4d8c58d135f 0x26d631789b38352 0xecc4dbc9b30c69))) (q (q (w 0x4640a149b98bb6 0x6a44dec0411377 0x26d62f489b4937f 0x1a8c31f80f51341) (w 0x169c0f388750efe 0x268604a83fb0b7e 0x1aa44e0c1d503cd 0x26841ca86f50cb2)) (q (w 0x50c0d581a100ea 0x12a408f83210a42 0xfec2df8119095a 0x3ec3ce49c3812a) (w 0x4640a181a104ae 0x7540f28213043a 0xe5437a86590d52 0x1e24e2c0950b7e)))) (q (q (q (w 0x49c2c889a101fe 0x21b40a181ab0342 0xfec08c89c3138a 0x270e10982569343) (w 0xb4c22d89a11015 0xecc1ea82d7059e 0x14242f783010bb6 0x10bc19b89bf0c5e)) (q (w 0x10422f85cb04ca 0xe3426084c3097e 0x116e1a9847285af 0x4642e582d7136d) (w 0x11ba16bc4c30082 0xcdc4db49a1930a 0x21642ed83d10566 0x26de020811904ca))) (q (q (w 0x176a4dfc3b30c59 0x26da4e2c6350766 0x26de02081191372 0x26e24e3c3c50bb5) (w 0x26da4e4c0410232 0x26de26184bf0b96 0xf44169859110c9 0xb5e16b89b69397)) (q (w 0x202a4dbc5f102d9 0x47c255886d024e 0x1b7c32c868d029e 0x14427283530596) (w 0x6842c888750a6a 0xbbc19789bb02b6 0x21cc1e882b3108e 0x4dc14d826510b2))))) (q (q (q (q (w 0x17dc26084c30082 0x273625f85cb0bb6 0x1b7a4e7c8c50ccd 0x274e34689d18e0e) (w 0x196c33749d58596 0x1d7c4ebc0a90cdf 0x1eec4d5879a93b3 0x6ac0d481d512ae)) (q (w 0x18ec2ef81431012 0x27344e383b310d2 0x10408c85cb0bb6 0x142c2c649ab897e) (w 0xb5c4d549cd836e 0x276e1ac84709357 0x275627189d5029d 0x142c286858d102d))) (q (q (w 0x277e138839093bb 0x1d624f0c08f0f25 0x17fc1c989e3922a 0x12b4285826b13cb) (w 0xe524f3c5bf0956 0x1d6437a86030b3e 0x1a9435486550cb2 0x1924323800093d3)) (q (w 0x67632e819c8c8f 0x224a324c5bf13d1 0x27a608f812713ce 0x169c32a86f10729) (w 0x192430181e50eb2 0x12a444946f18b7e 0x21e4153885704e2 0x17fc1cd850b04d6)))) (q (q (q (w 0x195432c87590dea 0x27a40f386a50d52 0x27a604a85bf03aa 0xec44f5c9530b75) (w 0xc6c14983d5000a 0x12ac25685db059e 0x79c08f81271126 0xe5437a86590d52)) (q (w 0x9942cf85a10bba 0xb124f6c38d0082 0x2a24f7c393131e 0x194c07689f18cce) (w 0x79c01586a300e2 0x12b408f8133005e 0x215c02889ef04d6 0xd14169832f06f2))) (q (q (w 0x6842c685910a42 0x176c0a1815b0356 0x25402081190536 0x215c153887893e7) (w 0x196437a839b04e2 0x224c09381e70d52 0x130c25f85cb13e6 0x22b40ea80950982)) (q (w 0x172c4f689e90c7e 0x16fc26084bf08be 0x26ac04a82d707f6 0x10408c89b093d3) (w 0x1434254886c9363 0x279c43649ed8a16 0x79c4f9c11f024e 0x17fc3ac86550d4a))))))) (q (q (q (q (q (q (w 0x18ec1fd85bf13da 0x9ac4d888750bbe 0x1bd42ff839b0a16 0x1aa432a86590eb2) (w 0x7544f981e70d4a 0x130426184bf054e 0xfec31d85df0b7e 0x17fc07689d88d4b)) (q (w 0x6842c6850b04ae 0x26cc12b46f58352 0x79c2d383949363 0x26c24d9c6a30dde) (w 0x2a40a580ed036e 0x95a4d8c1370232 0x50c4f6c1a90342 0x1443cc877b020a))) (q (q (w 0x199c34389b10096 0x10408c89b30ca6 0x1bc410e82130b7e 0x1a941fd863b0bbe) (w 0x26c64d5809513d2 0x223a459c8b30151 0x9ac28583530962 0x1c041cd85ff08e6)) (q (w 0x194c32a86ef0eaa 0x1bd405486670cd2 0x3b41fd85bf00a2 0x279c425814313da) (w 0x1a944d8811f024e 0x10408c86f10426 0xfec26084c3097e 0x177c31d89ab012a)))) (q (q (q (w 0x3ac3d9439b93d2 0x254c2dd85f507d2 0x6ac0d48133000a 0x50c0ad816502ce) (w 0x14da32ac5f70232 0x14de2c68591062e 0x1262334c4e30591 0x5442d181b713ba)) (q (w 0x1bbc388868d0722 0x1b6436f86530cb2 0x9c402884e30592 0xfec2df8137101e) (w 0x142c32a84aa8d4b 0x206c31d85df0bfe 0x1bd61fd85bf0eaa 0x14d4388c3450b21))) (q (q (w 0x12b4135831b058a 0x56c0b381a10956 0x46414d81430caa 0x39232ac5f70082) (w 0x14432a49538166 0xecc37a86530db2 0xe342ed83d50762 0xaec14d86a508be)) (q (w 0x130416b89ab0736 0x172c02084bf0986 0x201c153880a85af 0x212c28688528cab) (w 0xe6c16b86548d4b 0xe6e028866885af 0x19564038271101d 0x1a3a334c30d0bfd))))) (q (q (q (q (w 0x196c35b468f8cb6 0x1bd611986228d6f 0x26ae1a984e50595 0x2544e049b180a2) (w 0x6ac059816c9383 0x3c407480e50f26 0x1aaa4eec11901da 0x9cc425465b8cb6)) (q (w 0x25f40ac49e984f2 0x27ce04a89b292fb 0xe4c08f826b0959 0x27ce04a86ef13e6) (w 0x16fc4fac64903c9 0x27e61a982c293ef 0x7c234ac69502b1 0x278c1ca49fb8b4a))) (q (q (w 0x17fa4ffc5ff13fb 0x1bb43a983950b3e 0x138c4474a018b7e 0x1b9e37382ec9407) (w 0x1d541c8859f0c05 0x1ce2377c6530dde 0x1d5638187398e76 0x281613884df0585)) (q (w 0x26fe2f489bf0bb5 0x1642503c85710aa 0x206a504c119135e 0x8b44f64a0b812a) (w 0x3b407887ad1352 0x2a24d4c8a90232 0x1b7432b866b1416 0x26a402884e30592)))) (q (q (q (w 0x994457889304e2 0x172c50389b90536 0x130c25f80410232 0x22ba4dcc2ab054e) (w 0x130c25f85cb1392 0x17ac00289ea9393 0x12b429483010526 0x22a402082650956)) (q (w 0x1a8c3ab866693d7 0x2704506c0a91417 0x47c40d85c7012a 0xec44d4805113d6) (w 0x272450385db137e 0x12fc2e582651372 0xa9c1c684c10986 0x22ec36c49a98556))) (q (q (w 0x26fe45d86869373 0x27262e3809503cd 0x19ac4f5c73b0db9 0x278604a89e0940f) (w 0x2a2507c08303b9 0xd643bd4a07940e 0x27743d94a1186a6 0x284e08280e893bb)) (q (w 0x277405489e10f66 0x1a340a881c10eea 0x1b7c32b86590cd6 0x139402889ab0dba) (w 0x281c4d54657826e 0x1e3236ec09500a2 0x3c44f680e9045a 0x6a432b86dd01da)))))) (q (q (q (q (q (w 0x50c0ad81670356 0x172c14d85db0766 0x195e25f80410232 0x1b7607680e90f71) (w 0x277605488b108e5 0x1e64025835907fa 0x3a407f80fb0ef6 0x6ac0d486dd0f72)) (q (w 0xecc4038143012a 0x18f402081190bb6 0x285629584aa8dbb 0x12fc2e586570db9) (w 0x195e16b89a9054e 0x16ec50780eb0f71 0x163429283010bd6 0x5940d581a90342))) (q (q (w 0xec442881190286 0x99442985db0766 0x130c25f80410b96 0x1b7615582a70982) (w 0x48450bc1251199 0x1ea44e481e5042a 0x194c07d86ad0d46 0x199433380e90cba)) (q (w 0x227c41c80a90f92 0x75404a85c70fee 0x3b407487c89433 0x286602888171432) (w 0x1444f782710f81 0x3ac1f6822f13c2 0xa6c1328a0f07d6 0x6a40d5816702ca)))) (q (q (q (w 0x17ac02081190286 0x286e04789ee845f 0xc042f5822f0b75 0x16341a285250a3e) (w 0x9941d98a191412 0x59c15584c30b96 0x50c0d081a90356 0x195c36e80410232)) (q (w 0x12fc26082d71352 0x8be25f85cb0bb6 0x172c11783b10bb5 0x243c333422f897e) (w 0x190c32080008caf 0x1f2c07f80e88c83 0x164429b852106f2 0x6ac0d481a10b1a))) (q (q (w 0x176c1d9814302b6 0x10408c845f0b96 0xaac15384c3097e 0x285a0d0c8ab114a) (w 0x22fc4e0823502ee 0x194c35686a303e2 0x75436b86d90cba 0x206402889ab0b8e)) (q (w 0xa9c42a81370536 0x68441e87fb1146 0x68616b822f1352 0x19ac117c73b0d15) (w 0x190e0d0887686f3 0x26da345c65b1391 0x44c4e446a38a12 0xb5c32146dd821e))))) (q (q (q (q (w 0x26a6093886c8c87 0x2542e389f31366 0x26de2f4862e9367 0x21e24d7c119135d) (w 0x27b24dac119136a 0x1dfa4f6c22d01f6 0x12c21780e901fe 0x199c37f80a908de)) (q (w 0x3c44d986530f7a 0x1ef2329c09507fa 0x18f4329879d13da 0x6ac0d488751016) (w 0x26bc2c881190286 0x176c1ea82d3136a 0x172c1c681a10c86 0x130c25f804108be))) (q (q (w 0xf4415941a18982 0x272c19782b285a7 0x1306132856d0b22 0x190e15383d110b1) (w 0x13062ed84c110e9 0x53c11a81bf142d 0x1ab434681f102a2 0x1b5c36f865d0cb2)) (q (w 0x75402884e51356 0x202c42388790ca7 0x130441287e110e2 0x176c14d83c507a2) (w 0x49c4ea44c1936e 0x28242c6834511da 0x2114028865310ca 0x218440488690c86)))) (q (q (q (w 0x26dc26087dd1042 0x176c4d781430352 0x4dc08c85cb0536 0x68426184bf0082) (w 0xfb41d444c18bee 0x24405446438112 0x68416b88668ca7 0x138c0a741a18982)) (q (w 0x17403b4659824e 0x26ce14883ae8cbb 0x21da4dac0510cb1 0xb5e26082ab05ae) (w 0x9942ed89c705a5 0x13064eb870885a7 0x12fc0d082d705a5 0x1b5a0d0c5cb0082))) (q (q (w 0x1d8c34242d38ec6 0x342356c6ad05af 0x2644fa4763816a 0x17fa4e5c5c1043a) (w 0xe041dc49d58a1a 0x83c10685ba93e7 0x144c10d860093eb 0xbb447c86f89413)) (q (w 0x15ea21bc4370df3 0x6ec47cc6210b36 0xf4c4354a178a86 0xcdc2ed82b31433) (w 0x50c0d489c50c6a 0x172c02082650232 0x50e0d084c3097e 0x221c4b683c910f1)))))))) (q (q (q (q (q (q (q (w 0x50e25f81a10286 0x12b40d4c31b0955 0x130e13583ae897f 0x5324e2c98102a1) (w 0xe041d54a1d8d1e 0x272e20389ca943f 0x1bc2510c50b0319 0x126a511c21d080e)) (q (w 0x289e0f38a258b4a 0x1b1c3a686ab0e26 0x79a355c75f0eb2 0x126c25085a5071e) (w 0x1d4c350870f0bfe 0x143427081270b82 0x164418b858c871f 0xde61bc80a89453))) (q (q (w 0x28ae02884e502a2 0x28b615582a507a9 0x28be272805102a1 0x1882518c5a30969) (w 0x101c1ca4a338a76 0x18842cd8580946b 0x1d343b34a378c72 0x13a424784ca9473)) (q (w 0x263c1664a3b8b96 0x25664ac8712947b 0xed251fc43f0769 0xeea520c3870872) (w 0x12c3bd4a438712 0x1c1c3914a4580a2 0x88c114816c948f 0x29262e183968447)))) (q (q (q (w 0x1b7a4fec9fd0c05 0xce42b446df948e 0x26e64dc82c8948f 0x292e2a28547124d) (w 0x15ec526c74d0e6d 0x12d2527c4b70e3e 0xd942434a518b3a 0x1c4a52ac41b14a7)) (q (w 0x13d445047138e9a 0x24dc24c4a5790a2 0x296e285861294b3 0x28da51cca390e3d) (w 0x1cec3904a378bbe 0x297622184848e43 0x297e1af843f0909 0x298621c840d0901))) (q (q (w 0x180216bc2d70e35 0xa6c2674a638a1a 0x299e499839894cb 0xeba38ac73b0e29) (w 0x293436d473b87da 0x13c1ab82cd0b06 0x293605982108db7 0x3424f9c3c113e5)) (q (w 0x147c3094a698166 0x219429d885e94d7 0x29be21780e894db 0x29c62ff88e50b05) (w 0x121a539c5b30c5d 0x193c0004a75862e 0x177c31c8a708c9f 0x29de22083b694e3))))) (q (q (q (q (w 0x123c27385d30995 0x22b40e0878a94f3 0x29f638e84b694f7 0x12da53fc4070c05) (w 0x110446d4a818916 0x2a1629d857a9507 0x22aa543c6a30c5d 0x2192544c7890382)) (q (w 0x1dea545c77d0382 0xb22546c8530382 0x1c7a169c71b05a6 0x105c1d4471b8e9a) (w 0x8ac112816c8e3f 0x171c04c8a348e9b 0x2a4624784c4951f 0x1a8a549c4a30c21))) (q (q (w 0x2a5631a86310ab2 0x9f4176898b0d95 0x12ba4c5c50d0a22 0x2a663088a978b66) (w 0x1a8c0b682450c61 0x18cc2d586349537 0x215413888908c67 0x233e1a088ce8c6b)) (q (w 0x17d20eec11b03b9 0x14142b545f58a12 0xae613282b88ad7 0x15922b3c5050acd) (w 0x99415a45658a0a 0x12461348490856b 0xe2a159c2650565 0x98c14c438b84ce)))) (q (q (q (w 0xa4e13182928533 0xa5a14ac2630529 0xf1c470429784c6 0xade13282b691c3) (w 0x14ca2b4c5050ad1 0x140c29a45338a06 0x14c628185308a6b 0x4d2099c1170265)) (q (w 0x17344e34135822e 0x8361068a0e938f 0x1472507c505148d 0x13ec28d451d89f6) (w 0x146627d85188a37 0x9f213fc25b04fd 0x97414f427d84b6 0xa8612e82a0853f))) (q (q (w 0x9ea2a6c4fd0a99 0x13f42a7427b84b6 0x152e27e854a8a9f 0x4ba246c4ff0919) (w 0x171c4e0412f821e 0x26b62e289ac9383 0x1d8251ac5bf1469 0x264511476184c6)) (q (w 0x1aae2e286aa9447 0x22e246ac2fd11a9 0x16fc4ff48b98b7a 0x1b6e0e086da93ff) (w 0x292a4c5c4fb1315 0x43c4664a4789fa 0x19363268000919b 0x2322c6450001)))))) (q (q (q (q (q (w 0x1a440ac40018c96 0x1a4634981588c97 0x8020acc69702b1 0x1aec10046938d72) (w 0x1a5e37182ec8403 0xbb235cc6e505d9 0x1bac17646bb8dd2 0x1b8e385848c85db)) (q (w 0x16a2246c70d0919 0x1d242d446e58e86 0x1bae3a385a88dd3 0x1a4a2d4c7450b51) (w 0x1d5c37246938eae 0x198e38386628dcb 0x19f2336c7070cd9 0x1d3c325467d8d8e))) (q (q (w 0x1a5e3a786968c97 0x1a42322c7510c89 0x1d4435c46918ea2 0x1a063a586808d73) (w 0x1b42363c74b0d95 0x1d2c37146cb8e96 0x639780008da3 0x1b4a0acc72f02b1)) (q (w 0x1bec32646d38df6 0x1aee37d86ba8c9b 0x5217bc2f70029 0x98c00a426784ce) (w 0x1b8e3e9801484c7 0x5237dc8370029 0x99400a425984b2 0x9a6134801484cb)))) (q (q (q (w 0x52178c2f10029 0x20bc00a42fd85fa 0x1c2e40f80148e0f 0x52386c8230029) (w 0x210c00a472f907e 0x1d1641d80148e87 0x523a3c8270029 0x20ac00a47499066)) (q (w 0x1d3e40280148e97 0x523a8c7790029 0x4c18040158f2e 0x1d5e3eb83008027) (w 0xc02004c0090601 0x1fd43ab400f801e 0x124608e84908603 0x1b8a106c11b0419))) (q (q (w 0x1fcc37d46e3821a 0x9663ea82588df7 0x1232134c11d04d1 0x454368448d822a) (w 0x1c1e3f587068da3 0x1c32385c7db0e15 0x1ff4397470d8fbe 0x1d0e40087428e5f)) (q (w 0x1d1a3a2c7f90e89 0x1fbc3a447478fc6 0x1d2e3f3874a8e93 0x1d423a7c7d10e9d) (w 0x1e4400a47518ee6 0x1d5e17988d4802b 0x262a36dc4e50db5 0x49c513477384b6))))) (q (q (q (q (w 0x1e5e09384a08ef3 0x1a6e093869b03c5 0xebc1c2828904cd 0x25f23e9c4170752) (w 0x22ec34d47d783ae 0x78a34dc5c5125e 0x1d6432d8713144a 0x138428686010ebe)) (q (w 0x298a402c5c1024e 0x62430a481f8b7a 0x14ec40848238a66 0x9c442b4827902e) (w 0x208c308482b9126 0x20be4c085829047 0x704025835902a6 0x20de38a849a9067))) (q (q (w 0x20fe2ce883b8d4e 0x1714270880503c6 0x20142d0850d024e 0x133c29c8622900b) (w 0x9ea421c5b30bba 0x16742ff48d58d92 0x16f445d88c50936 0x25ee1bf897a9317)) (q (w 0xb32513c08f0725 0x23c49d4a4b86a6 0x195c1c9493b87fa 0xff404786578152) (w 0x243c4a781e494c7 0x604494494f925e 0x27da494c6190c2a 0x25f2378c6f10b42)))) (q (q (q (w 0x17a431849f78276 0x72c0e2816c953b 0x14ec09e84b6953f 0x10c44a44aa18916) (w 0x2a8e2da83ba9293 0x2a02045c08b0151 0x7bc0a84aa5827a 0x444087814c954f)) (q (w 0x11341c389909553 0x19bc39f49918bd6 0x21e1c480869557 0x1472553c68f154d) (w 0xe42556c6bb0e56 0x115454e4aaf87de 0x174454e4ab18ba2 0x237412083949567))) (q (q (w 0x11bc37f86fd121e 0x11541218ab2956b 0x2ae609e84b8956f 0x230255dc31f0c29) (w 0x108448d4abd8546 0x2afe2d081f09237 0x2b0602882710599 0x22a4004800f0e85)) (q (w 0x2b1628585789587 0x12d2563c24304ad 0x11ca564c48b0a76 0x126c3f44acb86a2) (w 0x1dc2566c10f022a 0x1262567c10501f6 0x984416883d0a1a 0xfec2394ad184b6))))))) (q (q (q (q (q (q (w 0x87e35e821e95a7 0x7d411c81590d89 0x1b1611982568d7b 0x180a56ac5010bfd) (w 0x174431b4ad78bc2 0x97c12d839095b3 0x2b1e07d8ac695b7 0x146e34b87270a35)) (q (w 0xc1e27d8175060e 0x95a28dc4fb0a35 0x192c34e469791e2 0xf0c1dc469d8386) (w 0x96c1cd4add8702 0x13ec56a4adf84ba 0x444087814e95ab 0x6540c88a8095c3))) (q (q (w 0x11404980a895c7 0xe4c13b897a95cb 0x1f2a573cadb072a 0x1a5a574c8af08aa) (w 0x22a43c587cd01fe 0x8cc0f846979002 0x2bb6245849895d7 0x23c2577c051029d)) (q (w 0x13f43104af18a4e 0x154431945018a02 0x2bd602882ca95e7 0x2bde28b81730c01) (w 0x2a257cc03704c5 0xd541664afb80a2 0x145c4c68af695fb 0x86010814e931b)))) (q (q (q (w 0x24009800f0e0d 0x2c06117815095ff 0x2c0e2e885510999 0x2be2582c0fb0179) (w 0x10bc1db4af9822e 0x125c2ff4b078536 0x2c2e21986249613 0x1da586c5e50c45)) (q (w 0xd0a587c06506c6 0x1941b185530556 0x4c1324b1188a6 0x2a540e682569627) (w 0x146258ac24301f6 0x152a395c6bb0e56 0x2bc42c9454b8e62 0x3c3a34af184ae))) (q (q (w 0x2c5e43980130012 0x11ca58cc9710599 0xb5c0a8497392e6 0x126c2ce86069637) (w 0x71c11e8a86963b 0x26fc0a74a87839a 0x2c7e245813d093a 0x1262590c13d029d)) (q (w 0x3fc12b4b2392b2 0x3fc5784b25839e 0x12e2578c1cf06e6 0x122c26b8aa50656) (w 0x14e43104b27827a 0x13140d6816c9653 0x149c2d985ed0996 0xa52595c6190c2a))))) (q (q (q (q (w 0x2cb61d483ab0632 0xd8c21680f900e5 0x184a216c2f900ca 0x12542ff4b2f8bda) (w 0x125648788c50722 0xb22598c32708dd 0x3c57c4b3384d6 0x2cd6004829495f3)) (q (w 0x2cde1d483ab0632 0x154431685b3098d 0x16cc2624b3989d6 0x2ce42a881a10c5a) (w 0x91c54a4b3989d6 0x10cc21886ba9677 0x10cc21886e68d77 0xff40478ab4967b))) (q (q (w 0x2abe1bf8aae956b 0x12720cec19d0d09 0x43c08a8ae1137e 0x22a40098ac2967f) (w 0x21a422a87ba9587 0xe041e283a89683 0x2d1614d83ba9687 0x2d1e42b84550f71)) (q (w 0x2d2642084550f69 0x122c09e8b1b0971 0x13945014b4b89ae 0x2d361fd846e9407) (w 0x2d3e0e681c702d9 0xefa4ecc9d90c05 0x22c42384b518536 0x16dc2654b538152)))) (q (q (q (w 0x2c642354b55877e 0xfec286899c9633 0xaa45894b578b86 0x3c3a24b138546) (w 0xb925acc8a10026 0x33a142c367050a 0xa9c1db4b5b816a 0xa8c22983b496bb)) (q (w 0x46c4d2830096bf 0x26ea5b0c26904ca 0x2d8e26584c5035a 0xe4a142c0550509) (w 0x7045a54b659222 0x2d9e28384909697 0x2da6171802d05b9 0xe525b5c29905b9))) (q (q (w 0x159a5b6c46f1222 0x2acc4bb8b6f8362 0x2aee55d891c9567 0x15ea52dc21314b5) (w 0x1ce424d8a81028a 0x2dce1c4826696e3 0x35a5bac5df0c41 0x108446c4b7780be)) (q (w 0x18c03b4b798a4a 0x91c31741c98392 0x273c2ff4b7b8ab2 0x2df62e485da939f) (w 0x22e25bfc3330ad1 0x13457e48b987f6 0x2e0614d83b495fb 0x11ca5c1c31b0529)))))) (q (q (q (q (q (w 0xb0c40e4b319662 0x1da5c2c25d04b6 0xed2013c079004e 0x24c1c94b878896) (w 0x14e425b4b8984f2 0x50e0a184c69717 0x2e362e4861b098a 0x2e3e07a835508e1)) (q (w 0x111c5c8c35b0909 0x14ec2ef88e69727 0x6bc0354b958c72 0x23e2035c0e501c6) (w 0x6be29d86390bbe 0xeba15cc3370571 0x147c30848f9882e 0x2e662518822972f))) (q (q (w 0x2a1a5cdc59f0c0d 0x159a5cec5cf0aa2 0x160a5cfc339097a 0xcdc15a4ba186b2) (w 0xe241dd8ba38772 0xa7425a4ba58b9a 0x14ec3134ba78a7a 0x16043aa84729753)) (q (w 0x1904364827c9757 0x13140d084c6975b 0x277e2e189de975f 0x12a25d8c48f0955) (w 0x142c5d9c4e9091e 0x2ede1c083ba976b 0x23d2513c271144d 0x2eba5dcc22d084a)))) (q (q (q (w 0x2eee2e584e9091e 0xb725dec5410c41 0x15e25dfc3cb054e 0x14ec519859b8b36) (w 0x2f0e1c083a69783 0xe9a5e2c5c91539 0x18625e3c3cd050e 0xdbc2c94bc9882e)) (q (w 0x2f3651c86229797 0xe4a328c651072d 0x134c24d4bcf84e2 0xdbc2424bd18916) (w 0x7c25eac3c717a7 0x16ea5ebc1110226 0x123c4184bd9891e 0xb2456f84dd105a))) (q (q (w 0x2541cb86f313d6 0x20842dd80510b8e 0x9741e583c5103a 0x2f6e2e6825b04be) (w 0x2f761d380350751 0xfa41068bdb0771 0x200c2e683e507ce 0x298e0788a6297bf)) (q (w 0x2f861fd85bf15b5 0x185410988bf1005 0x23c1fe839297c7 0x13ac55c883097cb) (w 0x134416183531072 0x27ac130825b04ba 0x14e45dd4be78e42 0x2fae0ea880297d3))))) (q (q (q (q (w 0x2b6e2df840715b5 0x7925efcbdf1049 0x6cc0744bed9266 0xa241d74bef8c66) (w 0x90c3da4bf1813e 0x177c42085d10c62 0x2fd603480e897e7 0x9625fbc2911669)) (q (w 0xd7c5fcc0130012 0x121419a80e897f7 0x2ffe04c81e497fb 0x4ca600c5d30775) (w 0x8b430c4c03830e 0x98412e8ab8980b 0x30261168614980f 0xeaa5fdc36917f5))) (q (q (w 0x111c5fa4c0b850e 0x155c22b863297eb 0x2dae5b48b6a981b 0x14ac2f4822b0c25) (w 0x1f404f8258981f 0x2aec22b80089823 0x57c0b282071536 0x20d43ea80bb016e)) (q (w 0x2fda609c5e90b92 0x1f4c47c8447062e 0x3f46088481090e 0x184410380bd0176) (w 0x105c5ee85b50c2a 0x96441a87d5079e 0xc54294861681fb 0xb94170832f0012)))) (q (q (q (w 0x13b441842e189e6 0x98412d894c8c2f 0x2e141a988388fa7 0x20b427984ef103a) (w 0x1bcc4f587150fa6 0x171c12d825f0722 0x287438c48f989a2 0x97c2ee8740929b)) (q (w 0x1bb41cb4a1d84c2 0x97c2e38095143a 0xeb250ec1d504b6 0x2fde60880d70062) (w 0x2fdc60aca1d1041 0x16d42f680bd01f6 0x2fde11682590c2a 0x305e1e589b11039))) (q (q (w 0x173428f85db1072 0x27240938825105a 0x1bcc309865b13d6 0x23e41cb8a1d0dee) (w 0x20a441085c7012a 0x2fdc1f6841f084a 0x974116880303aa 0x2fde5ef825b04be)) (q (w 0x74460cc3610909 0x20b4412851f0792 0x95c32d81e7024e 0xe6408184470dee) (w 0xe342e380990856 0xfb43ca825b04be 0x1c620e8c1d5063e 0x30760f38c1b8cb6))))))))) (q (q (q (q (q (q (q (q (w 0x98412d8127093e 0x176c2d783aa893f 0xa4417084f30052 0x26c44b8845a85c3) (w 0x20e431e82e1103a 0x184c41a825d0a3e 0x127a170c61507da 0x142c170882d0b8a)) (q (w 0xf1441242e18c26 0x3c404682e1093f 0x208407e882903aa 0x200c18f800903a2) (w 0x82c42086150c26 0x57c0b28207041e 0x1e5405d80b71826 0x2f7c41a825917ee))) (q (q (w 0xee419b83ba816f 0x7461e283b881fb 0x2f6c07e42e18b9a 0x4c40188250b9a) (w 0x20d430a8613063e 0x2df2041c083010a 0x23dc0614bdb89ea 0xf2448c4bf783ca)) (q (w 0x304e2108b429233 0x114c0098a1d1042 0x307e2d588350772 0x209460f83c51829) (w 0x17b440180850172 0x10945a14c1580fa 0x308605887b4983f 0x792041c083182a)))) (q (q (q (w 0x97c2e3809914ce 0x1a1c0a94a6784b6 0x308e4878be4982b 0x299a612c3cf0e3d) (w 0x114c0094a6787fa 0x299c41082e11826 0x20942e689191052 0x1e5405c880303aa)) (q (w 0x20c1098207045a 0x20d405b807d010a 0x2345fb408397be 0x2de0ea85c1043a) (w 0x2e61d483190755 0x2ac05bc0b71005 0x20a4078883d0806 0x2f9c2d442078f2a))) (q (q (w 0xeac1c088248b53 0x1b6445d87d294cf 0x138c5fbc39b1006 0x20b42de825b04ba) (w 0x299c1488289103a 0x81c12c8c11107a 0xb82144c49f0106 0x308414442e188a2)) (q (w 0x301a103c083040e 0x1bb44a2828989ba 0xaac5f0881d1062 0x114446d83bf0796) (w 0x2fac3a0449f8b9a 0x2fae5f086ed14cf 0x177c2df826104be 0x127e24f88411823))))) (q (q (q (q (w 0x98412f85df14cd 0x208424f882894cf 0x127e041883d040e 0x2f25f5c5df17d5) (w 0x18c41058c138486 0xe242da85cd08a2 0x30845f588409843 0x2f7c130825f093e)) (q (w 0x81c41085bf1052 0x127e4128083107a 0x299e3768a671079 0x20e45f5c63f08b5) (w 0xad440e8b3901e2 0x236c1df87950796 0x236e2e680850162 0x82e107820b0c61))) (q (q (w 0x13cc5684c218176 0x1ddc1e5828509a2 0xa161a98359103a 0x207441883cb16b9) (w 0x20b45688a0509a6 0x2d7641e85bf04ba 0x305c613c5cd0bb5 0x305e37989eb04ba)) (q (w 0x305c26884f31709 0x27ac2df828516ba 0x20f45f086f30e2a 0x4c45bd816c850b) (w 0x13bc25484b10b66 0x20d43ea828f0a42 0x20b426b8c068263 0x20e459c88310262)))) (q (q (q (w 0x173461080b3050a 0x20a45f086ed128a 0x9640048821107a 0x1bfc1fd883511b6) (w 0x20f44148be1121e 0x16fc53388411042 0x20f44148be1104a 0x2d22098c7b51042)) (q (w 0x20a45f0813114ce 0x209441e88210b7e 0x20c1038bdf093e 0x81e41a8bfa8263) (w 0xa1641685bd15a1 0x200c0ea85c10dc9 0x177c130825f0e3a 0xf24412428f980e))) (q (q (w 0x172c27585db093f 0x176a147c28f1062 0x1e5246dc5cb09d6 0x3b406483ed016e) (w 0x2de055848508fe 0x20c4064c4e912d9 0x1c743878c0715a2 0x7542e086e50e82)) (q (w 0x177c130825f1006 0x20e424f8a67907a 0x20f4098828f851e 0x110c3da4b5d8106) (w 0x1baa5fdc82516f7 0x98412f81d50b82 0x81c05b46eb8bbe 0x305e3758802816f)))))) (q (q (q (q (q (w 0x20e426d896d1061 0x13445fd849f016e 0x20c41e8bdf16ba 0x2df442040b78262) (w 0x251c6034b5d816e 0x17745f94ad195a2 0x97c603871d0dca 0x209422084d104c2)) (q (w 0x200c0ea883d0b82 0x1e5420c8b4297bf 0x22404a808d1042 0x13a45ef883097e7) (w 0x2fee32d81e697bf 0x30763e981271839 0x20945f98bdf105a 0x170424f8b5d09a2))) (q (q (w 0x20c41e880303aa 0x20e09880b71082 0x18c205bc1010909 0x82c2da83871826) (w 0x20c00584411506 0xa3a080c3c90b9a 0x404420883d09a2 0x2f845f386f28203)) (q (w 0xf141e58821103a 0xfec47c88028263 0xa3e2e6893c8417 0x13ac27482851071) (w 0x22ec4a28c071062 0x14416486d90dae 0x20841c0828f103a 0x40441481310416)))) (q (q (q (w 0x1344041825b04ba 0x17742d44101907a 0x20a40ea85c50b76 0x2f42218803041a) (w 0x97c416849113ea 0xee41f2800b04c2 0xe04147881d0b9a 0x4c641a8083078a)) (q (w 0x27444d88b7b1051 0x13bc41c8c070e46 0x134412e88310262 0xa3c40e85cd0772) (w 0x4c604183c50702 0x4c4105c2b10775 0x17340418381078a 0xa3e3e988028263))) (q (q (w 0x170c12d825d17ed 0x20b4276881d09a2 0x1246098882109d2 0x200c0ea80951839) (w 0xa3a2d4c82d0b86 0xa3e268882d0b86 0x23e612d825d13f1 0x106c00782ad076d)) (q (w 0x11fc1a28b84855b 0xee41c38835055a 0x207447c88290792 0xa3c27784f31072) (w 0x200a147c4d10b9a 0x3c2138be3143a 0x1e5441a87b508a6 0x2dec414825b17ca))))) (q (q (q (q (w 0x22ec4e8828f07ca 0x1c74391865b121e 0x20c42688c070e4a 0x40409888210922) (w 0xe040e841018106 0xb4c14441318b9a 0xf2c40e805109ba 0x173412d825d0bb6)) (q (w 0x24c414941d18202 0x1e540a084a9044e 0x298c53c848f0a3e 0x20e42718051105a) (w 0x96c41a87d509ca 0x271c41082b10006 0xf2c40e83c91052 0x176a147c5cd0bb6))) (q (q (w 0x139440e82ad8796 0x3a1f2c5cd1072 0xeec1db8331070e 0x17341e582e3125a) (w 0x304441440398072 0x154441083c91082 0x123c26289c70bb6 0xe440e84e3105a)) (q (w 0x20f415885cd106a 0xefa248c3e5051e 0x1d9431088f9885e 0x97c1fd863b092a) (w 0x176a24ac5df0b7a 0xeea496c5cd0792 0x20824fcc5cd078a 0x24b441489f9092a)))) (q (q (q (w 0x16dc41685391082 0x132c51d84cd1606 0xa3c41e83e50922 0x2082147c2b10b9a) (w 0x17342ed83c50b52 0x147c25543e5891e 0x2f8408f883d0923 0x1b64347890f029e)) (q (w 0x16a402882c90dc2 0x97461383c51042 0x1734265813704b6 0x265414984ac892b) (w 0x2f8408f883d132b 0x144347890f029e 0x208437086d90b52 0x176c40e83c5170a))) (q (q (w 0x20a424a883906a6 0x4dc01c881d125a 0xac414783e50996 0x20d408081d11062) (w 0x20e2e680830006 0x4ca080c1090901 0x20c41241d18a5a 0x171c04a83968107)) (q (w 0x200c147c25b04be 0x2dbc31843e5921e 0x14b62e484958c5a 0x20b441c85bd15a1) (w 0x20f426884f309ea 0xe041e1891a8b53 0x27e62c382569237 0xee250ec34508d5))))))) (q (q (q (q (q (q (w 0x2a0e2d58a798b6a 0x81a53aca750c31 0xa1c1d74207801e 0x2c0e1c283a895a3) (w 0x2cba5aec00f17f1 0x20d41034b2f8a3e 0x20d45ae420786be 0x2dbe0c5853496bb)) (q (w 0xe5a5bdca6b1059 0x2f7e12d825f17da 0x2f8621c843f16b9 0x2f8e21d85ef07d5) (w 0x2f9e19883330c65 0xe9c5f9c5b50c21 0x20c25fbc313062e 0x13d4275881d0512))) (q (q (w 0x2de22480b697f3 0x1ed40818a5d1049 0x20b44d688029823 0x2f865f088249827) (w 0x1e5260ec1890a69 0x102420688211436 0x286e12d825d07da 0xb141f2c3e50db1)) (q (w 0x97412d8c11068a 0x305c4204c2180a2 0x3084410838317c6 0x96c12e82c513a2) (w 0xd140288a1b0106 0xe1c1dc4a1b9822 0x286e50d881c97c7 0x286c2ed85a90c2d)))) (q (q (q (w 0x28ec14245a98bee 0x54414481371062 0x1b5c34788bb128a 0x13c16386e10db2) (w 0x20743bb84e50382 0xd6c1b0832f1072 0x96c12e8b5d040e 0x16a430bc5f7068a)) (q (w 0x136c53345a99822 0x2b6a50dc36f1072 0x2074144871d121e 0x103441087951436) (w 0xfac42088310812 0x16ac2d785c90b96 0x16a42fb8c110106 0x20b22d4cc110c2e))) (q (q (w 0x4dc4188a3b13be 0x243c4a281510512 0x1b8436c86d70d1e 0x1ddc0e0804f058e) (w 0xd841978839103a 0x20845ae820706b6 0x9741f684170816 0x13441a2825b04be)) (q (w 0x16cc41146178bb6 0x4dc4188a3b099e 0x1a3c4a281510512 0x13c16386e10dae) (w 0x20e440e87770382 0xd6c1b08333065e 0x96c12e8b5d040e 0x94c30a4a1b868a))))) (q (q (q (q (w 0x120450d85eb14cf 0x30442ed84d10c2e 0x15f230bc5a9107a 0x70429d82891246) (w 0x20e440e877709ca 0x2d74103835b06c2 0x20c30883eb0a16 0x13c58d4083868a)) (q (w 0x1ddc27281c10512 0xd6c1b08839103a 0x20c2058b5d040e 0x172c4208831027a) (w 0x185c2d585af0b92 0x2f8460885a9107a 0x96c54c8c128107 0xc5c189831504c2))) (q (q (w 0x81c142883c840f 0xa2408f88311766 0x1a3c45d894502a6 0xb1c37086d90dae) (w 0x974272804f0382 0xc5c189834504b6 0xda441c8365103a 0x3044041836b0eee)) (q (w 0x20e1298618809f 0x1f4a027c49f009d 0x1c7445d88030b8a 0x13cc418882d180e) (w 0x26c2103c4d109da 0xa24391828593a2 0x20a4103881d04ba 0xa1438b42c7809e)))) (q (q (q (w 0x20c4274882d135a 0x96c12e8803058e 0x20a4103881d04c2 0xf944d84207809e) (w 0x20a41e5881d04ba 0x271c2ed8821009e 0x81e10388250b9a 0x17345b180390995)) (q (w 0x12d201cc4ed054e 0x14ec26c8b850dbe 0xb1e40e826104ba 0xe21f2c8fd0c4d) (w 0x13d42ed449f891e 0x173410388390b53 0x1ea30bc8250796 0x2dec41e471780be))) (q (q (w 0x27ac37585dd15be 0x1bcc49f82130e82 0x171c1478bdf0dda 0x98412f81d5012a) (w 0x208410388391006 0x185c40e8825138e 0xa2459c88308dd7 0xa3c37689451692)) (q (w 0x208437588411006 0x20a41038839138e 0x207441285cd009e 0xb4c5fc404f8c2e) (w 0x974028804f09a2 0x2074103883904b6 0xa1c16e404f8c2e 0x97608f84b0840f)))))) (q (q (q (q (q (w 0x12a2144c2871785 0x16dc147c4ad1806 0x185e1b782e485a7 0x4ca375c417074d) (w 0xc6c14c4185830a 0x1c323bbc2dd16d2 0x218c00780090026 0xee41588b728fa7)) (q (w 0x15a241ec5d3076e 0xe9414c48fd834e 0x173c26249ad806a 0x8d411b89269437) (w 0x2b7e1e785da95b7 0x18ec1fd85df1195 0x18f44ed4b1b8b7e 0x2d2631d8b4c93b7))) (q (q (w 0x60c5aec0370265 0x18442d984ab0952 0x116a5b4c51f124a 0x13645d34b738c7a) (w 0xd6c1b2800e96f7 0x624101816c970b 0x2d62101c6150c22 0x7925acc8a10012)) (q (w 0xe1c5c347d78fae 0x8744af4b878ba2 0x86c301495f8bbe 0x16cc1168612974f) (w 0x5e60bc86089787 0x2f7e0d983410acd 0x24bc10d817903c5 0x274c1664179918a)))) (q (q (q (w 0x2fe616b84b697c3 0x126a4b9c35312e5 0x25642ff4c038a1a 0x25663f4850d159a) (w 0x1272603c53b096d 0x4540878c1184e2 0x305e2ef87fe9827 0x1b8a610c04b0151)) (q (w 0x1b8e004800f0026 0x302a156c5cd0559 0x2ac2614c3810786 0x1ebe5eb87af0466) (w 0x1602558c5cf136d 0x30b65178c2b9302 0xa4a617c6b10c45 0x16d41df4c318636))) (q (q (w 0x16f44ac4c338c6e 0x2fe457049598fd2 0x13a43f680510a76 0x2b8626881150222) (w 0x22e261ac42f1465 0x3bc05448b98c7e 0x30e619c82b2986f 0x10443714c3b898e)) (q (w 0x2bba371c7f10846 0x2df2577c10f0222 0x8bc5774c3d87a2 0x31062a88b8c987f) (w 0x2f5a621c3d30bb5 0x84c4a14bd78466 0xc840c585329287 0x2b2e1fc8aca988b))))) (q (q (q (q (w 0x185236ec6dd0f9d 0x16d41d64c47883e 0x312e32d87249893 0x1d32626c3dd0d0d) (w 0xcc42434c4f8ab2 0x1b962f186e498a3 0x314e1b783cd090d 0x304a620c4eb1881)) (q (w 0x30fc3534c1389c6 0x88c5eb8256987f 0x1fb43c78bbb0aaa 0x137407680f1036e) (w 0x2bbc3f480a90296 0x1f943ec8c1300a2 0x43408883c90796 0x2542e387e10fe2))) (q (q (w 0x1c5411786a11186 0x2704354866d0d4e 0x17342ed87cf021e 0x1344577410d8fc2) (w 0x1f6460987190d1e 0x43427787e909ea 0xeaa086c7cf0b8e 0x2cfc0f3826b0112)) (q (w 0x1f6402885c5187e 0x134427784f50fd2 0x1f741c083c5138e 0x1f3c0878113021a) (w 0x2f84577410d8fc2 0x25620a5c35300a2 0x1f642798abd182e 0x1fec3f2863f0296)))) (q (q (q (w 0xfb421286e30832 0xeac1d4878f04d6 0x1fdc3e78089011a 0x1f841e28381021a) (w 0x230c3d7414b89a2 0x2bbc57086850ffe 0x1fa43fd84f30fb2 0x52c0f385c50b82)) (q (w 0x43c08989c709a2 0x1f3c08687f70fc2 0x2f442b88aa48227 0x13b43f487ed0b8a) (w 0x1f3c08789c709e6 0x1f6408687f70fc2 0x1a844a28aa915de 0x44c3538715045e))) (q (q (w 0x1f6424f87ec8227 0x138427284db0fd2 0x1fdc3f087f10226 0xfec3784113821a) (w 0x1f642728aee8297 0x4343fb87e10796 0x1f82371c6a7045e 0x12da371c6e3184e)) (q (w 0x13b456687ed0ae2 0x2bbc0a687d909e6 0x1fdc08a810f0222 0x44c3ee85c7021a) (w 0x8bc35089450f9e 0x1b8c26886a70e2a 0x44c36e87dc821b 0xccc2b5410d821a)))))))) (q (q (q (q (q (q (q (w 0xa4a087c58d0b26 0x106c53a4111806e 0x196c10981e28227 0x1b761168930822b) (w 0x83405a85f50b75 0x98436846e393ea 0x986130848c8da3 0x26b2246c32116dd)) (q (w 0xf0c144478f8632 0x1ebe2e78b388513 0xb823e7c5cb175d 0xc545fb42e18702) (w 0x1f762e689188fb3 0x2f623f0c5c90c61 0x103c3ab47e58b96 0x1fa626d8aa08eaf))) (q (q (w 0x1e5a3f6c4d31591 0x15dc18347978b8a 0x1fc62de8af6860f 0x2aea3fbc00b1749) (w 0x17044af47fb8bd2 0x24662e3894e8fff 0x1bba4a7c4e31581 0x13ec55646ef8b7e)) (q (w 0x257e2e1899c92b3 0x1de24cec5d11565 0x3c449d47798b8a 0x210e2d588429277) (w 0x26324d6c4d7163d 0xbbc216498d82e2 0x29d60788ab4885b 0x132626485ad0999)))) (q (q (q (w 0x1ffa266c4d71549 0x13bc5b447ff8c76 0x26362de898c9543 0x2a961f783f905d9) (w 0x122c09385c50939 0x2ab60098af89553 0x2ace30c8c4501ad 0x78c0c981f512f9)) (q (w 0x1a3c32d8997029a 0x43409e81d50d6e 0x5340b981e2956b 0x754347865b156a) (w 0x6740a64ab5827a 0x4f426b8ae3033e 0x8c326419d899a 0x24bc45d81e7093a))) (q (q (w 0x13c0ea85c50d0e 0x43426b81270916 0x2ad400d81e68047 0x2ad602781d50cb6) (w 0x1c6424e801f0c99 0x1a64011814f156a 0x4f426b804f0b8a 0x49c0ea819d0916)) (q (w 0x2aee08684cd09fa 0x178413d897b0dd1 0xc34373851b0d8e 0xdfc46a427b821a) (w 0x9ec2f386e90c82 0xc342b881751576 0x1c6424e849b057e 0x2c9c02785c5156a))))) (q (q (q (q (w 0x53c0a684cd09fa 0x122c09e84d70972 0x4b40f3427b821a 0x15c651e8390857f) (w 0x7822f3c10d1759 0xc6c30c48d59266 0x2af618c8110956b 0x17140f38c1b0939)) (q (w 0x180c4f18a349583 0x2b262df85a10b4e 0x7de0fa81f703e1 0x64c4fdc9fb096d) (w 0x129c14a4acd832a 0x2bfa05cc0b9006e 0x262c37f4ae1911a 0x4ba571c50d08b6))) (q (q (w 0x3144240412f82e2 0x2bbe2cf8bbc82e3 0x1de257bc3c10dd5 0x5d44ac4af99176) (w 0xeda57fc5790b02 0xa9c5204b1f8076 0xd840044a418ba6 0x16dc1d64b3986d6)) (q (w 0x291e0868a46967f 0x19024fbc10d13ed 0x4340004641821a 0x191608686448003) (w 0x193a4bdc10d12f5 0x434323464f821a 0x1936086864c8c8f 0x166234cc10d0d31)))) (q (q (q (w 0x43434a4599821a 0x192e086864a8d2b 0x562348c10d0d21 0x4345734159821a) (w 0x249e086892695cf 0x1af234ec10d0d39 0x4344be46bd821a 0x2b6e0868ada92fb)) (q (w 0x164a086c10d0fad 0x193434147d7868a 0x2dbe2e489768d07 0x22725d2c3530b01) (w 0x1d2a5d6c5c90b96 0x22040098009001e 0xbb632782ec975f 0x265a5dec10504ad))) (q (q (w 0x151c11b8bd7985e 0x36406b4be1827e 0xc6455a40d981aa 0x2fde09381e6956b) (w 0x1e6a609cc4f136d 0x35a60bc095011a 0x12620c5c18b0312 0xf9c05d49b99372)) (q (w 0x60412b4c2f810a 0x9b417641898312 0x22e609388b8987f 0x8462d985b90421) (w 0x184a2dcc13714c9 0x12aa532c5030a12 0x16e45174c4f8222 0x16e6283850515ea)))))) (q (q (q (q (q (w 0x131a628c137098d 0x49c0a94c5589ce 0x131c02084c498af 0x316e283850518b3) (w 0x188a62ec13d132d 0x177c4684c5f948e 0x318627984aa91a3 0x534517811f10a2)) (q (w 0x12aa631c5070a06 0x13bc632c4a916ba 0x319e283850302c2 0xd44634c513124d) (w 0x15ec11a83290862 0x317425d86210b02 0x230c4a288dd0e7e 0x2f8463186850d1e))) (q (q (w 0x13e40db8815027a 0x177c29d84db106a 0x223463388a10c72 0x12ec583862098d7) (w 0x318c342894511ba 0x14ec26d83c9027a 0x18e4635888110e6 0x319c45081b70bbe)) (q (w 0x9445324c63911a 0x18ba631cc63114a 0x318c4548c678b92 0x318e12685050a12) (w 0x1a62635c13d02a1 0x8c0ce817b042e 0x22ec4a281e30936 0x5343438685125e)))) (q (q (q (w 0x75445285c5024e 0x9445328815027a 0x135c24584f9036e 0x5ec55d402398c6) (w 0x75462e81e3046a 0x1a144a288c3125e 0x49c34388bb0936 0x126a0cec4d70916)) (q (w 0x6740a6494d929a 0x31b631e8bae98c7 0x31be0118903112d 0xfb404484c310c5) (w 0x262c3bc89c10942 0x54c343892f1176 0x170409386390a1a 0x9445328815114a))) (q (q (w 0x93463388a9036e 0x16e2261c5090a0a 0x1cfc39b868f12de 0x134426145b98b06) (w 0x13a457084eb1142 0x14417d82f505fe 0xbd64288023112e 0x7540a9896103c5)) (q (w 0xbd217dc5c5024e 0x316c4d742f58bb2 0x141c28282f5098e 0xbd601188970b96) (w 0x1f3c44083d318dd 0x141c28282f509da 0x1842011c023112e 0x12a217ac5030a12))))) (q (q (q (q (w 0x58463242ff96ba 0x9920b0c5070a06 0xaca261c03500fa 0x2bda637c3c907a6) (w 0xe045ee4af78702 0x5ec24d4c71882e 0xbd44524c7382ee 0x49c2e28c6285eb)) (q (w 0x2cf2631c4d7027a 0xfec17a4c758c8e 0x1440a942f587da 0x31e62cc873098ef) (w 0x31ee07683ed01ad 0x2a0263ec53f124d 0x18ba16bc9a305ae 0x299428285c90496))) (q (q (w 0x316c4dd4c7f8a12 0x225c62dc5cb098e 0x78435089450fd2 0x1e9c446808d024e) (w 0x59c116881502c2 0x8c2c688a10a0e 0x299410985030a0a 0x31fe4528c7f1152)) (q (w 0x49c5e889471575 0x59c2828c5a928f 0x85c4a34c5b8a0e 0x170428688050436) (w 0x1c3c4a284cc928f 0x251c5e8894d0ae6 0x2234093850d0916 0x225c09e84db02c2)))) (q (q (q (w 0x31fc40a85c118b6 0x1414011858d1142 0xfc452341618a06 0x291e08f81e08ae7) (w 0x2dc25e8c29b1361 0x1d643ad89450e26 0x12ea5b8c48b0ea6 0x28da62dc13d168a)) (q (w 0x14342dc4c7f8382 0x15b4268849309ee 0x278c4ef45b990a2 0x9ac39d49e38bfe) (w 0x79c3cb898b0112 0x24bc2e081270a1a 0x90c3e3473b9176 0x5842ea88a90c5e))) (q (q (w 0x78a282c5050a12 0x1962454c1270b8a 0x20542e2813d033a 0x13bc44b888d00a2) (w 0x5844508a5709d6 0x1c1422d48a18a0a 0x1e9c0f180f10d52 0x1844116821307da)) (q (w 0x2284281850914ca 0x20542e2812703aa 0x15e419582a094af 0x1b4c36c87350596) (w 0x218c0dd86990e76 0x14342dc82170436 0x295c45288051172 0x13b4428805106a6))))))) (q (q (q (q (q (q (w 0x176426884f9112e 0x75445081610baa 0x45453242cb902a 0x251c3f488a50e4a) (w 0x171409381d50a0a 0x24fc5134115902a 0x1e9c0f188630d52 0x8b410983ed082e)) (q (w 0x140c2848a650c22 0x20542e2812703aa 0x1cec1c788628b73 0x176426886af1186) (w 0x177c40a81d502c2 0x5c41e438f8a0a 0x21cc34c84430c9a 0x9241c789970272))) (q (q (w 0x1e9c08482570466 0x84c10b821b043a 0x21442dc88a5100a 0x225c16584ed1102) (w 0x5ac0b387f5022a 0x1764011883509f2 0x1414450861b02c2 0x130422d4115902a)) (q (w 0xfb43d380f1011a 0x14245328611045a 0x14440a88a10a06 0x45444684f310a2) (w 0x1ac4468416782c2 0x1fdc0ee424998ba 0x25410986f08597 0x16ec1c0886305ea)))) (q (q (q (w 0x92411982570596 0x21cc3e387a701f6 0x59c45285df12ae 0x8c283816b0a12) (w 0x20540ea85d50bb2 0x225c28288a109e6 0x58408a888d09d2 0x316c1be839482cf)) (q (w 0x1aa44398945127e 0x2342e388bf0d42 0xfb420b87a710c6 0x2994308822d0426) (w 0x176426885030a12 0x14ec40a81610baa 0xfb404a86f082d7 0x110c098848110c6))) (q (q (w 0x40c12b821310e6 0x229412482330f8e 0x225c0b3888102d6 0x205408a888d09d2) (w 0x14140b085d90046 0xfc15a40239142 0x122c0938c02822b 0x16e442841678b82)) (q (w 0x58427484ed111a 0x18e4452863d1102 0x58601188a10a0a 0x22940b0816b112d) (w 0x141431e86391102 0x78a011c8a10046 0x1514310416183ae 0x192c393416b8866))))) (q (q (q (q (w 0x4a413c849c8493 0xb2e02882cc8253 0xbd62f082170c01 0x28ca1c7c34b124d) (w 0x5d42bc445b8bbe 0x27c4d9449d8b02 0x140e2ce84b689f3 0x12da282c53b1466)) (q (w 0xa4a0cbc197033e 0x9c44864507805a 0x16e602581528a13 0x227a11cc6c30471) (w 0x4243df46c38af2 0x4bc0a846d381f6 0x2cc070412f829e 0x8840ac86c08e4f))) (q (q (w 0x2c541148a9482b3 0x1cee0a28a808d83 0x2a920fcc1f90e81 0x6c01047a78c9e) (w 0x6e60dc86948043 0x23323e3c17502a5 0x286a3fac1d50242 0x20562738551091e)) (q (w 0x20d60df81bb0d29 0x5820dcc1bd0371 0x183c2574161842e 0x1f2c20f878c837b) (w 0x84c5238a9890a3 0x612431c51f124a 0x8640f04185805e 0x154462a48738242)))) (q (q (q (w 0x12ea440c5cf091e 0x139c254488d827a 0x22862958132912f 0x205c44bc48f112d) (w 0x2296407881111d6 0x5b211ec0230479 0x8c3b0416d8046 0x22e601188f08ec3)) (q (w 0x89a29bc0230a6d 0x8c4bf42278046 0x88e011822291e3 0x2a6a3a6c0230e99) (w 0x8c004490d8046 0x249601189288013 0x3a494c023153d 0x8c009400f8046))) (q (q (w 0x25fe0118af08027 0x2a1a4d9c0231655 0x8c59b4a1b8046 0x295e0118b34948f) (w 0x2e72532c023169d 0x8c5894a818046 0x80e0118202950f 0x127a01cc0230071)) (q (w 0x8c5c2449f8046 0x2a6e0118b38952b 0x304a54fc0231559 0x7640fc40238046) (w 0x153c0dd858283f3 0x243a74aad8af2 0x87e325821e95e3 0x2a5400480130e5d)))))) (q (q (q (q (q (w 0x1ea2325c36506b6 0x3ec3b74b1381f6 0x40c3c6476f81fe 0x8f258ac6d30f3e) (w 0x3c5784b2b8a46 0x122c24d4af18026 0x2cde2d081e2966b 0x180a59cc0951019)) (q (w 0x2f7c0744b4f966e 0x173c1228b858c66 0x2fba2e7c90d02da 0x25440b4b9d848e) (w 0x300e04a880e97df 0x12822e7cb9d0b9d 0x3c00a4c138a1a 0x186262ac0090026))) (q (q (w 0xff43d64c5b8306 0x320e29f85809903 0x30fa642c50b0935 0x24c3274c3f84e6) (w 0x32262a18622990f 0x2bc2372c2610dc9 0x1b92645c43d088e 0x9cc1388c3f0c9e)) (q (w 0x323653282568dcb 0x131a61dcc3b0995 0x2fa44084c8f941e 0x3246519862117d3) (w 0x2942649c555098d 0x14ac0b64a518a76 0x1fec299891c992b 0x12ac01a8c30992f)))) (q (q (q (w 0x2b6c62f4035895a 0x317e2888c689863 0x31a6206841d0025 0x1f8252cca590721) (w 0x8b43c94c998486 0x32760cd86229937 0x23c231bc5630c6d 0x2cec48648f18526)) (q (w 0x10ae1ef842a9677 0x327e42a863910a5 0x328644286391105 0x2bc252cc27114b1) (w 0x1cda651c40b0836 0x16b42564ca5920e 0x281636c8a04994f 0x1602654cadb0c45))) (q (q (w 0x249a655c345036e 0x1462656c40507ea 0x9ac5da42498492 0x11ca657c579176b) (w 0x254a658c0f506b2 0x24442354245848a 0xda42434911872a 0x2f4e1e98bd292a7)) (q (w 0x1f5a4ebc9d70ded 0x1a2c37b47d78a16 0x32ce15984ce8d17 0x5624e1c2331385) (w 0x32de0fa8cb582ee 0x98265cca0f1775 0x1d5423842618c9e 0x2ca43e747558af2))))) (q (q (q (q (w 0x32ee4a2827a9653 0x79c56086a104f2 0x171c093848b033a 0x4943fa4cbd83aa) (w 0x311e1168c468feb 0x1bb435b81f90fe9 0x79c09282610dee 0x75437b865b03ca)) (q (w 0xcdc197848283f3 0x1c3c3478cba8907 0x122c093849b0e32 0x303c11e470f83aa) (w 0x23d265dc631181f 0x162450d4cbf845a 0x330621385328b13 0x17a4317833d1539))) (q (q (w 0x30e661c8b628c5f 0xb6c5ae81cd0b25 0x308216dc4a90956 0x22e412b4c2181ea) (w 0x33162768c429987 0x2aca61fc25b187d 0x8ac5ae4cc78212 0x2d7653584a90956)) (q (w 0x322c5c98ca30901 0x1ecc08183d314aa 0x196c38a87789917 0x1f3a664c6f70de6) (w 0x250c3bc4ccb8a72 0x13cc621477983c2 0x333608184809887 0x333e32d87f503cd)))) (q (q (q (w 0x4ca668c5270479 0x334448e4cd38306 0x335609a818c99a3 0x228625488a10959) (w 0x164a66bc5390b19 0x29941418a9f06ba 0x16cc25584a90bd6 0xd7628f8a6b165e)) (q (w 0x11aa54fc55f1561 0x23742824ab18dfe 0x323c2654cd9928a 0x8ac11e8a9e991f) (w 0xcc09a4a9f8e9a 0xd76278835c99b7 0x1c2a278c8b91919 0x33760098009001e))) (q (q (w 0x29925fec44717f9 0xa0c4c94b2f965e 0x337e29285929327 0x5b2670c4130c29) (w 0x1f3c2aa85530602 0x149c2d985eb0bda 0x154c5614ce38a4a 0x149c0b64ce58aa2)) (q (w 0x2cd626b8b3499cf 0x147c2d585ad16b9 0x13bc16d4b5d89de 0x33a6001813285b7) (w 0x33ae632817f0955 0x12a42558ab50221 0x13bc28f8a6b0b66 0x2ec62738bb08223)))))))))) (w 0x2ca62d985dd1651 0x26da65ec4d71979 0x172c6624ced8ace 0x32562f68c9499df))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26911195140),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(16,1333122666856620037),(17,77078356160951919157158050),(19,7674638256168252850309),(26,70126147164364328548991125),(28,127008761372873),(39,67),(53,67102983767833649421090950),(65,139104060407969),(67,968371786755506323),(69,1261025489796005893),(91,9408852906269245431953),(92,576945348160505239364827390100),(100,15504023768),(108,67405731857672160349945996),(126,1108004270019068111),(128,1013431976714764445),(134,51177630859696522518938014279056654340),(135,76775681939149551442460846),(136,9335137994715539505340),(137,9335065929974206136480),(138,1035941177416278159),(148,107598678058756990325923845),(151,732948758679150146554211401732),(152,14899929301),(153,11544076420),(154,15302172804),(161,74357719601440902302195838),(165,38690238350582458104586260),(172,37480611392548597035008028),(176,11363757363134139375652),(179,107599010140684363347304501),(181,115457138711704185628008527),(182,102266259734690),(184,1013430876934627488),(188,1032480683002443303964715139117),(194,1351821),(196,130304879992992),(197,8744747577974843482260),(203,13208337187768711503919),(204,170427658133519),(206,10957938000714737164341),(208,127006949040225),(212,8560320698774472663204),(215,314474553079800153585719427120),(220,1783483730447704081),(222,76473007717346079250292900),(228,72845455265533977341075596),(232,1067479019526856836),(238,12483715218),(240,1387141674136010772),(245,2023550),(251,170428396429350),(252,56660919473585832256682824778981482516),(255,18925707291),(256,126941712344346214680379418),(257,9335178522162974015650),(259,70126147119328882568274118),(261,9076838534540707905671),(262,1466523),(264,1022421581635739802),(271,32038784983802034472189980),(273,103915527094429),(275,1139514621251829917),(279,3481897),(284,1765480327390117934),(286,140200551743650),(288,14093889002891698135102),(290,9408839379524223492253),(292,277331515939669825596911108140),(300,80273342496835),(302,1062977070777794597),(304,459422144217497604),(305,887298196832829572),(306,896305396087570564),(307,950348591616016516),(308,124804368744580),(317,886454532439467931273647128580),(318,11953940561512800755716),(319,11953940565911115702276),(322,1932106369059070022),(324,1031445275377049801),(327,1044961022799544452),(329,954875284611965060),(330,1026932878649892996),(331,1026937276696404100),(332,1026937276964839556),(335,179225630408775),(336,179227241070663),(342,15571017929),(345,963883583378350214),(346,1035941177416278150),(347,1035945575462789254),(348,1035950524204638342),(351,93091568209844249846513669),(355,7379269648765816537155),(357,1477237857751474244),(361,1044961021792911492),(363,33249297426095924404682790),(365,8892393618949313077449),(368,140202162692303),(374,3911115110478942584836),(376,923326993851793540),(378,114852675792886373586264117),(379,932334193106534532),(381,3837377663882857152520),(382,986377388634980484),(383,8707908163813707710629),(384,119860593524899),(387,37480722203630075017445425),(430,9335137994714801209506),(444,163279624372232),(453,981902380739747986),(455,18777495616067495222851165422361100332),(457,1531274456545656852),(461,1477236208014245956),(475,122060287959238),(478,9408812373322373521543),(492,155037380870171),(494,15385107004170954899476),(498,316951037510550711912844738592),(533,8265145769249046364316),(534,5111763974927156791759565879345288),(539,38085074455495893286748226),(557,115457138711705835566587998),(577,1013430876330582176),(582,138554573168781),(584,9335137996365948010660),(586,77078245480486929828659406),(590,111225898279995991730552877),(591,127008962699465),(607,1044961022799618212),(608,194065949949960),(609,7342691439533838475398),(612,1071984270166769830),(614,196819964190821),(632,72844717445317222131302559),(636,8449599696438547423365),(640,1720445434923409502),(641,13208422760010325221414),(642,7748766872353378643851472991404070),(643,954875284611965065),(644,881448370657337257603008897060),(652,13429734148748914294828),(653,307042983687519092713074475052),(654,13429788191944442740780),(662,9408965509455546138830),(664,1135039063399366828),(665,1080994217999302828),(666,1135039063399170220),(667,76171219038349435975631020),(677,15053047628335000698926),(678,13503584177088541343790),(679,13503584176538181550126),(690,1144046262788341934),(691,1080995317645164718),(692,1144046262788145326),(693,1144045712428351662),(696,2353017033360195295243216618029064),(697,21104030009139818081447655068085469228),(708,9408947495606993428642),(716,1842030525603495980),(717,115759370103550851404333136),(724,135256105222345),(732,1333122667527831569),(743,77077876437481676621480095),(755,3689691127900640133124),(762,1144052860663316666),(779,72846340934460285912645768),(791,1148557009710866622),(793,140203706269886),(794,9298185943824139460677),(795,77078245480477032680243375),(800,26105888772),(801,972894631594008597),(802,26374324228),(803,26642759684),(804,93394242494713510052200468),(805,9298172442926567202940),(806,27179630596),(807,27448066052),(808,7221379653189542463486212480466964),(809,1261037034869424133),(810,1026930671908069428),(811,3394583752916426981384),(812,10920927395334150471688),(813,3547445),(814,62870636653085369849487502),(817,3514641),(820,940873120095352198416701169733),(822,3514649),(823,3547417),(827,3416349),(829,3514653),(830,3547421),(832,3252517),(833,19663437828),(836,3449129),(837,1535774205734699044),(839,3547433),(840,1769972931565568044),(841,126035017979635242799349786),(842,1783483730447679532),(843,9371792762942964875280),(844,1819512527466643500),(845,15385052987364913676341),(846,33853833920188962826453008),(849,1148555905367113890),(850,8855464086055177527368),(853,115154169283443240294711316),(854,2548009),(856,3137847),(859,3547447),(860,14499618272979467206722),(861,122408425186410819356295234),(862,4649056922774018572332),(864,631423777865780787002555490461),(865,911196409186078698285703168080),(866,103365905481791),(867,3252549),(869,3252551),(872,218259904036963),(873,10805813344),(877,4722875449006065483793),(878,139104395829405),(879,2941257),(881,628949711360424914527039234203),(882,4649878256611986888614364601819635440440328242),(883,14610298737421724516418),(884,15938536382617843548210),(885,9335065929974743187652),(887,126035239624308497769332796),(888,38690238328064459967733780),(890,14094172730220193202286),(892,12950091770787864870978),(893,80273342496875),(898,3514721),(899,1026900988382969956),(901,900800198816596040),(902,954843394345042004),(903,35062833733975160203419652),(904,1085498367650693201),(905,3449189),(906,3481957),(907,62871706577752443885592712),(909,3449191),(911,9335065929974743187604),(912,3481959),(915,7010605009111549714574),(917,2271899778577775274351287710793772),(919,1134987379439861884),(924,3481969),(925,108202919607636520111317029),(928,15237560107816880586802),(929,1143994578694602878),(930,1080944183911415920),(931,117657543164036),(932,1035908187637710950),(933,1008886589873487968),(934,139100905914530),(935,80273342496820),(936,657604719426961424),(938,2596428236965737314757292803620896),(939,9335137989218249908424),(944,8302007725051375820960),(945,66499000599473590939918484),(951,88521356574736),(953,309519165997544756919897989124),(955,586853704731496090487578239174),(956,7221300466436869591622176962019348),(967,125359158239381),(971,13134568226422339960885),(979,32040113307019472607395844),(983,1148550411634589793),(987,86871217586308),(995,10920963441173062778888),(999,1071984270166999137),(1001,981901280825409620),(1003,1085495065357164625),(1004,1139529467276435661),(1006,123709488251039),(1008,140204511576254),(1010,1126026915805282482),(1012,1612358493171146853),(1014,13208440776058035019846),(1016,114852675792889671651303469),(1018,93696436970546331543576613),(1019,1035946675981058195),(1021,140204712763580),(1023,14020097521897922011165),(1026,4722929494952251981877),(1034,1148550411634647238),(1039,114852675792889672457035836),(1041,9335178533160573698252),(1043,1080990362929848372),(1045,9371972920119111884869),(1047,89767464981835224367890480),(1049,38689795678274732819775505),(1050,1783487581959700529),(1051,128452648465125391567962148),(1053,93393799696301145501483044),(1054,8523395679932774629508),(1055,93394057986749173678776356),(1057,945862058632498914051732004926),(1064,1013431422797447196),(1073,762647537650246963435265237012),(1081,1387137825308385300),(1088,1148550411634647206),(1094,1612349146718330950),(1099,1085497268072390852),(1104,9335097462319832662148),(1106,7231682184827435253812),(1108,1387164214594281522),(1112,2892057),(1113,38689205319407377898962952),(1114,14093889002893778599998),(1115,7708157487304587255850384449249348),(1116,105014904504479),(1117,3416421),(1118,11363716813695129919538),(1119,169330495422517),(1120,9408812373322977894598),(1121,3383607),(1122,3416445),(1123,3121505),(1124,2596457951153752788647355769126992),(1125,2596457951153752788647355769126944),(1126,6287861445940965769255144198021124),(1127,131401304367238),(1128,115457138711705835566587966),(1129,140203706269907),(1130,1535760461839237140),(1131,9335115471769868869780),(1132,140204713017564),(1133,16175128792),(1134,3383679),(1135,3137917),(1136,123709488226505),(1137,7969952822025367224453),(1138,3121521),(1139,21270183535851543029125133690326450256),(1140,11363716799950764785693),(1141,1067421288924741684),(1142,8744711522236567945300),(1143,138549270642784),(1144,5111761501465225093730987721425028),(1145,119302649348148),(1146,140204712886460),(1147,2531613),(1148,1108003719927611487),(1149,3137889),(1150,1144046262788145329),(1151,1148541614803320991),(1152,111229919670204060412805168),(1153,15503917257),(1154,1008925070632681544),(1155,3449141),(1156,118755712204852),(1157,2548021),(1158,77078097798411661318832287),(1159,3416405),(1160,2596435660676447550407540109606932),(1161,19275672069133640936976286897315938316),(1162,3449173),(1163,19275672131039408277628379748389519372),(1164,15384967400829514850324),(1165,1139528917520589001),(1166,140204713017532),(1167,999917878962102407),(1168,12986944727088527310875),(1169,3023207),(1170,9335043396581027332258),(1171,262470492037476332793191841836),(1172,102266460979345),(1173,9335025395928627650708),(1174,15571099863),(1175,3416373),(1176,1139543210634739869),(1177,2793781),(1178,287227781813447336650000859156),(1179,2924885),(1180,2353017036080758018233946767392788),(1181,38689906309189132674957341),(1182,9076770979996205916295),(1183,3514709),(1184,25692699239112873404039188),(1185,139102985756733),(1186,3383655),(1187,4722929494952386535477),(1188,14093889002891899527230),(1189,13171443699621292458022),(1190,287234733948715503537556340772),(1191,1477236208819634249),(1192,703187724824897537175839735820),(1193,8892344074404938490016),(1194,3121461),(1195,38690238463179045388828701),(1196,307042076661112988414421516332),(1197,93394242494730004807254076),(1198,2596457951153752716569418014162964),(1199,126034501659974905484714052),(1200,2531625),(1201,9371954918370892693659),(1202,628941247698974383220416831630),(1203,8560320698775009566884),(1204,135255501217993),(1205,11363716812595618291732),(1206,15571149016),(1207,3449161),(1208,2892105),(1209,2596428235151942702909336152440840),(1210,2596405950115504647231149126713352),(1211,1148557009711120606),(1212,38690312250153691563573286),(1213,32039670540121858879537156),(1214,3911007013090755969028),(1215,626470506219228777598032273553),(1216,3023145),(1217,1661885440325894180),(1218,106692426510490925729022012),(1219,2596457951153752739105010149195808),(1220,1387172460931489828),(1221,1032480683002407281767987511332),(1222,940942028977764200924332826669),(1223,2793801),(1224,1139531116677685405),(1225,9335097462319832735945),(1226,626467786025566783427505848452),(1227,170428463489062),(1228,999903581552361505),(1229,2695479),(1230,77078356133924276226678990),(1231,14130782474546442895440),(1232,2596457951153752739106110466129952),(1233,10920940921526195453990),(1234,9335160511064878760114),(1235,12544222866021097578525),(1236,125358687297573),(1237,12101573072442572193800),(1238,4280108551392136036360),(1239,11879637126),(1240,1477242806694649926),(1241,5132058769069541985837987443212450),(1242,1333121019938250790),(1243,1148557009711120574),(1244,2353026940507877404993407586697224),(1245,11678310534),(1246,13356089511),(1247,2924841),(1248,169330495365156),(1249,96767761178685),(1250,1661885440325894152),(1251,15571017941),(1252,1387155418031472676),(1253,4722929479555867885597),(1254,1085498367650144305),(1255,84931761757427600584441948),(1256,3514697),(1257,2695465),(1258,940873120095352198418110652508),(1259,187468880183304),(1260,2596457951153752716569416604745736),(1261,106390158108042180115562513),(1262,38689205310393581574455304),(1263,12544240884268099321929),(1264,10469679125),(1265,21270183535851542844617151759216427081),(1266,2596457951153752788644606385881108),(1267,38552257109160264985263072618692124692),(1268,1026930671908069381),(1269,3481929),(1270,1139506924200648861),(1271,227806659853984634505198206984),(1272,228700566224904),(1273,1108009218291196117),(1274,1108009767241474203),(1275,32040334546336321494114308),(1276,8892407134143825543328),(1277,108210298332288151586324518),(1278,2596457951153752716583163855863828),(1279,316950433490412300864011780116),(1280,124524082349799007863873556),(1281,131956697014345),(1282,125732454658992389506015302),(1283,180871810416648),(1284,940873120095352198418110259245),(1285,2531609),(1286,169876694138888),(1287,1144046262788087982),(1288,900799097895395409),(1289,8191210140077952999566),(1290,9335097462319832473764),(1291,316951037953344634974104174639),(1292,119311374557280),(1293,9408947495607328972962),(1294,12987449150588899278940),(1295,972895731307806868),(1296,6936768500367971418221),(1297,4722929499898980507677),(1298,107598678076773038303895588),(1299,12544240884268099248157),(1300,1085498367650930864),(1301,4169292949821986177044),(1302,8523404687681584226503),(1303,1333127617007976486),(1304,13208364209916567248966),(1305,115457138711704186299146334),(1306,12544348966810663755796),(1307,314474553079809160784370073648),(1308,3137895),(1309,127008962560166),(1310,12581147876616525348872),(1311,74357239914028594649227462),(1312,8523409192380991725769),(1313,1108004270018969747),(1314,13422952457),(1315,564566552341255224669725327508),(1316,12544240880419607183380),(1317,99136086640987943144554504),(1318,75564874335441879278280861),(1319,2596428236965737314760591606677542),(1320,108203546882508916916019270),(1321,8302025743848334500000),(1322,9335065929974206242976),(1323,8412697195593711812805),(1324,2353026940507877405003853953908809),(1325,139104999022653),(1326,8302007728900270194847),(1327,8892344072205848141984),(1328,8302021240249377882269),(1329,436895897662758920),(1330,132503634845858),(1331,139104999932065),(1332,66497856896837421320347796),(1333,1139548160853319868),(1334,8855473099851636269140),(1335,855771900802089055),(1336,2576175539736601708340870654853168),(1337,1148553160883462334),(1338,316951037731911640797694902301),(1339,1148541614534877382),(1340,1130538761300148439),(1341,1144046256412147761),(1342,15348186522466875359270),(1343,940873120095352198416231268381),(1344,1148550411634221218),(1345,138003609223383),(1346,911162559226249511320073068592),(1347,65894390187793823386845316),(1348,1135039057157390385),(1349,1080980468465827889),(1350,1080973871395962929),(1351,12544348966810663952413),(1352,9076870068535266418886),(1353,9335178529312350109893),(1354,1013429776953188487),(1355,1130533264211607716),(1356,9335115476717939490980),(1357,1013429776952729733),(1358,1148557009710989502),(1359,1148557008704086178),(1360,139104396026076),(1361,1130538760897487046),(1362,123314344747336099095494722),(1363,1950115817484320776),(1364,13134550211474074665013),(1365,3023129),(1366,61151911484971802054776107259610660942),(1367,12544308441011691626564),(1368,15348267583411273302096),(1369,626470203840285489743847989396),(1370,139101979844796),(1371,140204712845471),(1372,1612345848116297798),(1373,13208332683066888069164),(1374,995412079304810661),(1375,170432557203494),(1376,257522057164172478927826354196),(1377,1144034165945630846),(1378,111229919737759704493654096),(1379,1148521270884950173),(1380,316950432383504056055540981780),(1381,106390195001530326931054624),(1382,108210298305266000442286118),(1383,10805813264),(1384,8449599696438547783828),(1385,106390195055573522459525152),(1386,14020102025498824892508),(1387,114852675792886372512530491),(1388,9408965508355497582782),(1389,314468809833471633322033012780),(1390,1108007568553976009),(1391,135255501316309),(1392,1026940575633997924),(1393,21270183513564995101749031492259184672),(1394,153937332404229),(1395,6896306499370943028834304690126852),(1396,1135029716073300092),(1397,170437120507942),(1398,107598678076773038438522948),(1399,115457138711699237221589071),(1400,119860593524788),(1401,1148550411634589886),(1402,1477237857751474246),(1403,1139534415213011140),(1404,126041880375620437686001684),(1405,153936527097876),(1406,12101532540045925842961),(1407,4103511361706824297865518482581042586588905538),(1408,1914087019458641928),(1409,990910679572709523),(1410,8043618174189278814354),(1411,118761684983879),(1412,7707632599821125209434564791410725),(1413,115457138711704185225207870),(1414,14093889002892771704891),(1415,72845418376549429549342860),(1416,8892371093253319286929),(1417,1080952431926181916),(1418,10805313564),(1419,119861130412236),(1420,2596405950115504701278193147478024),(1421,38388006945224996063715360),(1422,63145550647122476612680803369643114532),(1423,999917878961578119),(1424,1333122671218819080),(1425,115154464449364470646194244),(1426,1085471976418697361),(1427,196819494412367),(1428,945862058669541000096066052190),(1429,9408924975409564999842),(1430,68916741670855888258367620),(1431,9335137994713928704162),(1432,12987084341976316370976),(1433,12101951378659562012680),(1434,13134604257418516668452),(1435,11363748355934951743524),(1436,123151745458197),(1437,77078097884006442517938335),(1438,119688342092277903713206338),(1439,1022438075987951764),(1440,1004420928631717972),(1441,120960709206164),(1442,1108004270019067975),(1443,1004420927826411592),(1444,106390158162085375644442656),(1445,4169428086950012788744),(1446,106390195055573523063545888),(1447,7708078259142072991503992664530980),(1448,1108007568553951303),(1449,38689205319400780829196296),(1450,74357498236003469619675302),(1451,1032479775865302696979031826500),(1452,1080983771162443888),(1453,66195625320336024197562508),(1454,139104798777573),(1455,74356907868128919269482655),(1456,5132058759699407531524040141357188),(1457,9076843046387410583686),(1458,1589821251701473300),(1459,15436906723),(1460,1139543212447015132),(1461,574473094970082798742581878982),(1462,2596435660676447550407540109213716),(1463,140204713033950),(1464,7727915006704361717314520959737957),(1465,106390158108042179981680672),(1466,14093889002893778731102),(1467,66498484090639526938181777),(1468,1148557009375371469),(1469,13208377720165357969481),(1470,17114661080),(1471,1144046262788169902),(1472,9076798002144061571143),(1473,1067478469435760772),(1474,77077876473537963310186655),(1475,1148538315999994054),(1476,1531279404817883141),(1477,13208945174268498165798),(1478,1148548762434330850),(1479,12987084341976450539537),(1480,8302034751047723458720),(1481,8302007724501753921695),(1482,2576175539736601708340871393149008),(1483,1139548160853319900),(1484,626473226597632970022517833925),(1485,114852565071885135562563644),(1486,1148539962515521695),(1487,1080995317846433966),(1488,911162558709718157058575302673),(1489,609136020532996765652469997702),(1490,911162558709727164257830248496),(1491,940873120095352198416700973101),(1492,115457138711699237825658942),(1493,2596428236965589709276756016758816),(1494,16576921702),(1495,1008926177124515936),(1496,1085497268072390820),(1497,129757876101316),(1498,127008961830981),(1499,1108004270019092678),(1500,140204712829085),(1501,130857387728993),(1502,855787295105851537),(1503,8560329699926614810820),(1504,2596462902913799249707862003007568),(1505,139104060465309),(1506,140204712902846),(1507,8449622216635707965641),(1508,1139540463198052540),(1509,8892393620598513279152),(1510,13245338775502938030142),(1511,12544240884268099248148),(1512,1477290086768582729),(1513,1085491220154228896),(1514,8892344075504382976160),(1515,38690312250162487656620070),(1516,9224480049372071608498),(1517,140203907547337),(1518,990910679573217413),(1519,131957436235919),(1520,4722938507099443208239),(1521,1108007568822436055),(1522,1531277205324726301),(1523,140201759989950),(1524,1031385344409083956),(1525,106390084321065885143474208),(1526,12581201908815595192340),(1527,131948912222229),(1528,8117540287063193264261),(1529,139104060408019),(1530,8301967182757513920671),(1531,11363716822490753155092),(1532,10957861432924002074662),(1533,15975402814529660551188),(1534,8302007724501015724191),(1535,93091568137790504300855325),(1536,1040450275608510662),(1537,125351037149205),(1538,139104060407965),(1539,108203546837467972772839462),(1540,139104999932061),(1541,8449581680390569533588),(1542,1148550410023714975),(1543,1148557008569884834),(1544,881448370657337264749968695332),(1545,881451091183207301929778053156),(1546,1873554622812291080),(1547,116558701961237),(1548,8302034751047723122833),(1549,2924853),(1550,1135039063399170237),(1551,1139528917520195732),(1552,153938137612305),(1553,1878054376632254493),(1554,1139534415078768788),(1555,15571026135),(1556,1031442526463664276),(1557,89767464981836323879518256),(1558,316946806270213578211073589286),(1559,116010960257179),(1560,4259616578595181690058221913135451563962613804),(1561,77078097870495646521802942),(1562,115460643597584540124455015),(1563,1261023839924658184),(1564,609138741206458775317889220742),(1565,609136625549358436973267959942),(1566,140203303542985),(1567,3911115114327367557189),(1568,140203907670242),(1569,135255299989705),(1570,131957302001805),(1571,139104999973021),(1572,1130524467044843668),(1573,2941237),(1574,10957888426480662511636),(1575,584377824689863854081204355269),(1576,9076870068535266394151),(1577,8892344074404737130656),(1578,981897982155915292),(1579,10920940921526195453960),(1580,9076870068535266394247),(1581,1139540462862180517),(1582,170431215026229),(1583,2535581007852476998544656895000622),(1584,1062975421309067428),(1585,572013784303312944),(1586,1062977070778040492),(1587,140204511707326),(1588,1013431426018943123),(1589,1333122671218917384),(1590,67707889606689053230489713),(1591,1013429226996031622),(1592,9335065929974877429893),(1593,107598678058756990325727277),(1594,38387305919409498479935492),(1595,1333122669205651492),(1596,1652879341253935148),(1597,6936682918229545033761),(1598,18777597050402363529304283675741339692),(1599,314474553079809160784370073617),(1600,9371648620262064889941),(1601,911162558709700142109169156143),(1602,107603142224867673034735652),(1603,224855832674325),(1604,115457138711704186298810415),(1605,139103322054708),(1606,8892186430823780860064),(1607,628947897750361596845895303334),(1608,7748447483823243056277893063360564),(1609,74357830281905344559308966),(1610,9335183035111000359074),(1611,9408979020254293754028),(1612,140204511576223),(1613,139100904914972),(1614,115457138711704182876135463),(1615,9298239987020003795016),(1616,9298240000214143328352),(1617,1139534415615606836),(1618,3023157),(1619,1112516666678870180),(1620,519972726879294641108721792209863859257388),(1621,111228886940776205038501992),(1622,2535563671855448907461402672087084),(1623,7464498731657690610087219778158661),(1624,12987084350772745043985),(1625,4990062091780815740251610734182534),(1626,37480611392548597034950684),(1627,37480611401557445557133340),(1628,76775645023141754538672225),(1629,77078356178969069063225506),(1630,4685936921014887161876),(1631,140204712886429),(1632,76473413595259146729783453),(1633,6936768499818081550495),(1634,135255434207433),(1635,626470203840308025336049934484),(1636,12581165904211053289492),(1637,1044962122310475873),(1638,1013431976714764447),(1639,71950753133307536377012407947242127380),(1640,9408979020801566539938),(1641,12684927108),(1642,71335035919334231443079300),(1643,1085497268139065455),(1644,1022577162761933733861903810598),(1645,15302172821),(1646,981897982156275784),(1647,9335137996364538552496),(1648,1139548159376588957),(1649,76473819441648115390406753),(1650,8892407130847169839230),(1651,9335137999111840972962),(1652,11544076423),(1653,1062977070778040497),(1654,631425893670513640127185010862),(1655,15503990985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569906,get4 s2569906 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569906 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33c629484270c21 0x208a679c0031871 0x325430c4cf5862e 0x33b264ac2270c2a) (w 0x33d43084ced8c5e 0x5b4297861899eb 0x45c4ca4cf7844e 0xa4c4504995800e)) (q (w 0x285267dc00319f3 0x292a62dc52b18b6 0x14f463e49d393a6 0x33f609081e298fb) (w 0x21604283e70715 0x1a403381b31965 0xf9e1e38a4080cf 0x2aa2520c3c118e1))) (q (q (w 0x18e422d4aa989ae 0x97e12f897a88b7 0xafa4bdc5c1174d 0x96c2f342bf8b8a) (w 0x2d562e98b548bcf 0x4a2452c5f71149 0x170450441298b86 0x59e26981669413)) (q (w 0x27525d3c5bd1825 0x13ac67149d58b7a 0x5e62e081789827 0x317a564c4071591) (w 0x13f463e4c5f89f6 0x19e0d5806698e3 0x24e209fc13f1599 0x135c16b41ab8b86)))) (q (q (q (w 0x1b0612186c085af 0x2b9a387c4d70e1d 0x49c13d49398b86 0x2b3626f8ae284f7) (w 0x3242571c4db16e1 0x96c3724ae78c7a 0x234631c88d08dcb 0x1c3a0cec5c50339)) (q (w 0x18fc566470f8b8a 0x29261388a48959b 0x2262372c6e5072d 0x339a5b8c4e509ba) (w 0x31f630a86190bda 0x13cc4494227844e 0x242c62e4c9190ae 0x2514117827a9217))) (q (q (w 0x31e663c854e9967 0x18da671c12503cd 0x2e32123c457048e 0x18de24784e90aba) (w 0x3c009800904d1 0x33fe2d9861499cf 0x1de2680c4e3101d 0x1de6093892f1176)) (q (w 0x208a57cc92f15f1 0x147c16d48238bd6 0x2cca16dc48f11b6 0xe144954b338536) (w 0x1de44f84385813a 0x27c62128c049257 0x2d4a681ca9f11e9 0x2492682c05106a6))))) (q (q (q (q (w 0x13020e2c257038a 0x71c12b492580a2 0x3a2683c22d044e 0x106c3e94d0980ca) (w 0xcc403c4d0b8816 0x15e2686c06501d2 0x304c30a4ca5994a 0x105c20f879a9827)) (q (w 0x344618982949a1f 0x2fda689c1d703c9 0x13b44b44bf78b8a 0x73c2c84d158b96) (w 0xf361e68ad09a2f 0xc04007801304c5 0xeb2148c2910516 0x2452b801304ce))) (q (q (w 0x1c3252bc301001e 0x34406b805b0162 0x3466077877495a3 0x280c42984e11095) (w 0x8b460989f09407 0x20cc3be4c13884a 0x1864559850b020a 0x93432e88b89a37)) (q (w 0x13941654d1d820a 0x210e14d88429a3f 0x348611b8139132d 0x152a691c06100e5) (w 0x149c278454b8b32 0x13c630a86190bda 0x22a2692c2950dd5 0x24bc5fb4d2783aa)))) (q (q (q (w 0x34ae285870e9a53 0x34b611986b718b9 0x206a697c9451575 0xafa698c8170c7a) (w 0x15bc4a64097812e 0x122c09385c505ae 0x103c1c183a68adf 0x34ce3368c20929b)) (q (w 0x13c621280fb09e1 0x34d63c283551099 0x3434070896301d1 0x8f4011496380c6) (w 0x172466880238456 0x34360028b8299a3 0x3c13380a10759 0xa4418080130012))) (q (q (w 0x845fb4d378a52 0x2cd438c868f0cb6 0x171426b81270e1e 0x25a2010c13d03aa) (w 0x296c454470f89ea 0x176a454c1d50042 0x1094604496996ba 0xa442f58b9694b7)) (q (w 0x2eec5d985530742 0x15ba59ac8db0a3e 0x15be09e80210aea 0x15d608e8c410fdd) (w 0x1e5a604c0130141 0x246044d3984d6 0x5c43ab836914ae 0x8b41298c53090e)))))) (q (q (q (q (q (w 0x16d41d34c09882e 0x34ee60d81e098a7 0x303263ec74d18f9 0x2f746924d3d8486) (w 0x2c1406a4d25882e 0x14942da8d24960b 0x105c6048bc90c2a 0x34fe12984869813)) (q (w 0x2ad267ac61519ea 0x34941d387d91a7e 0x105c6048cf50b6a 0x30262da86ea8fb3) (w 0x253269fc5ab15bd 0x30224a6c5eb1526 0x105c5e486150946 0x34dc5f986ea9527))) (q (q (w 0x99a5f9c4170522 0x16d4678800f0602 0x2fcc375838509f2 0x34fa375c4170522) (w 0xf3c20b86151526 0x214c26d884c9527 0x12c60a4b7196e2 0xbbc1494bf38382)) (q (w 0x6b400185691142 0x172c51d84c516c6 0x15ba604c48f09d2 0x8b4278456f89c2) (w 0x305607887a289e3 0x14ca69bc0f10f21 0x314c30a4d3f8312 0x1b160db86c498a7)))) (q (q (q (w 0x292a66cc13d19b1 0x22a024c04904ea 0x13f4361408b808a 0xc4c25446c389f6) (w 0xdde1bb8d41862e 0x4ca6a1c08917ed 0xec16e402f805e 0x7042dc42e585ca)) (q (w 0x227401088928b73 0x179411a86249a8b 0x137c1388b569a8f 0x227c1a986c296af) (w 0x2b042d381aa8d87 0x352609384e304e2 0x2bb26a5c3c916f9 0x154c5484937926e))) (q (q (w 0x35364b583949523 0x2e926a7c13912f9 0xc4402c4ba589ca 0xc3618685188623) (w 0xee41dd84530569 0x354604886468a33 0x191c38a8275174d 0x1a546a88bf70d4e)) (q (w 0x3484402821b042e 0x18e426f81d5024e 0x131c4de84c49aa7 0x7944aa8606937b) (w 0x8742e08099080e 0x2645f68a8e9aab 0x9cc49a4a8f8b7e 0x102c5334935824a))))) (q (q (q (q (w 0x2fb620584810bd6 0x355e30a82530901 0x194632a8651101d 0x46e08d811d0b75) (w 0x149c6acc22b0c31 0x35760e08a2a9ab7 0x1c7a6afc2a30769 0xe041e08a410142)) (q (w 0x2ad40b883008e3f 0x1c7c20b822d0212 0x1f8c3ef83c115ee 0x6440a9471f8022) (w 0x64609380510cb2 0x186454c822b005d 0xd9414185290646 0x29062948618805f))) (q (q (w 0x2fda576c27115d9 0x1f405e483b9076 0xf1c6af407d81a6 0x106c01740bd887e) (w 0xf1c21f8b90805f 0x357e2e889769723 0x3586197800f0569 0x4c180826315ed)) (q (w 0xdac54d87d3001e 0x306621f8c1895ef 0xeea5f6c43917d9 0xf1c5f68a870b9a) (w 0x359647083009ac7 0xb7c17184f30531 0x2a54007843f163e 0x2a1c6b1838104ce)))) (q (q (q (w 0xa661e38bed1aca 0x13d41dd85b519e9 0xf1c20d802f0b9a 0x16ac551402f8552) (w 0x1dda171c61105bf 0xb8c48d8529005e 0xaa41b283c70836 0xa6452a81030f6e)) (q (w 0xbe0098009078e 0xa6630285950c11 0x10cc31e85410c4d 0x2a400f83928c0b) (w 0x243c384866f0126 0x2e2449c46098dfe 0x1e608580788c4f 0x172c24784e90989))) (q (q (w 0x1c6c39d849a8eef 0x6bc3b287671176 0x16f4245845b0a76 0x10444041af8a1a) (w 0x86c67e473b902a 0xe5400f825e9103 0x1b82551c0a90726 0x13a42564b1f8cb6)) (q (w 0x201c68082ca99eb 0x292267ec8090caa 0x132a6b1cd490b46 0xa9c6b2c119023a) (w 0x2bc26b3c7e30ba6 0xa3a6b4c4510896 0x32e451d4d6b89de 0x33b265cc1630232))))))) (q (q (q (q (q (q (w 0x147c5d84ced8b92 0x35be1c0811a9adb 0x47408c800d1875 0x35be2f48d6e9877) (w 0x357a21ac6f90869 0x17446b746f98882 0x35c61c383009adf 0x174419d83411865)) (q (w 0x65c4934c3381d2 0x1fcc3ea85a306fe 0x11ac21783b49ae7 0x10bc5c04d758536) (w 0x155c15a83be9703 0x174431886330b6a 0x294e20a8a529aef 0x251a6bcc639128d))) (q (q (w 0x135c0d74d7b8ade 0x2a7412187b09afb 0x45c25f4a9d885e 0x12ac29a84bf823a) (w 0xaac6b88b609aff 0x1fbc3a385d3099e 0x14e45b788010a76 0x46400680070022)) (q (w 0x35fa267c42f023a 0x2d8608e811702ba 0x2ac26b8c21d1009 0x2d0a558c3fb16ae) (w 0x57411880a10c1a 0x18360b480070022 0x8b43fe85c10c05 0xe0408d85dd0c1a)))) (q (q (q (w 0x4410988bf0e1a 0x18362e6800d000e 0x70412b80ff0ea1 0x8cc51787b1036e) (w 0x13a43a48c5d027a 0x1c008856d16c2 0x8cc6764d7f801a 0x1d2466c8c5d1002)) (q (w 0x15b44d8829b1476 0x46400680070022 0x25bc3068d7f02c6 0x1c0435b868f0cb6) (w 0xd4c23587090dfa 0x3400880070e8e 0x2f043a4460d8fa2 0x200465c850b0bba))) (q (q (w 0x15b447a86190c2a 0x32e600680070022 0x1b8435b868f1afd 0x1441d3826b1496) (w 0xfec38683c50702 0x1d1c1a98cb90ffa 0x1f440068011000e 0x2c7c5254cb987da)) (q (w 0xe9c044826b03ca 0xf141c08b4300a2 0x1ff41fd85c10e1a 0x3400880070e8e) (w 0x35fe1f687d103aa 0x2841fe8b430e19 0x84c6bf822d002a 0x1c3a383ed1972))))) (q (q (q (q (w 0x183265cc00d0022 0xd4c65c846b118e 0x12b44e382928c1b 0x45c00384d1097e) (w 0x1eda463c2bb023a 0x20043fe8cb9956e 0x18346bfc63d0c7e 0x440038747118e)) (q (w 0x35fc3a3460d801a 0x35fe00680070022 0x22fc3fe83fb0c91 0x360604a8213045a) (w 0x11aa558c3531561 0x3ec3db4b6596ca 0x1ff45b283ed1566 0x24ec3c88d811562))) (q (q (w 0x1f7c0518271012a 0x1c1c2e283530ada 0x3400380110c1a 0x2ad25b2cd7f0fa2) (w 0x2c7c1654d81845a 0x2d0c135808917ee 0x1c0088707074e 0x2c7e1c083c5001a)) (q (w 0x109414a80a10755 0x23144ea87fd0842 0x2c7c1f6846b0dfe 0xf141c0811b0bba) (w 0x17341a982bb16ca 0x137c3e881d50e8e 0x1c008860d0e0e 0x1d1a306cd7f001a)))) (q (q (q (w 0x3400380110262 0x2c3258fc60d085e 0x2546b14b0d846a 0x1b643a7890f16cb) (w 0x1c0088707129e 0x2c7c1a987df001a 0x35fe39c8afe9ac7 0x2a762198a9d1001)) (q (w 0x10c44008ab70f61 0x9b428888b68f63 0x25bc61f82cc916f 0x14a426785790e6e) (w 0x47408b84af0a16 0x2c7c3ef83530fe6 0x1ec46b188c700a2 0x1c3a385cd153a))) (q (q (w 0x133e306800d0022 0x360436c8c230029 0xaec13582931496 0x231c0288b1f0fbe) (w 0x4400387471ac6 0x2002267c4cf001a 0x1d1c267863d1972 0x133e0068011000e)) (q (w 0x159c15a88d3077d 0x14d45ca82ef1002 0x58c0ae856d0a16 0x443a487fd0b9a) (w 0x35ca3d8c00d000e 0x7c4517817303ee 0x1a3c377894516f6 0x1b5c2d385a30d6e)))))) (q (q (q (q (q (w 0x15c418186e10db2 0x12bc13582931496 0x13a43a4813d0f62 0x2d8431f85bf07f6) (w 0x1d1c46384cf0ffa 0x2c7c3ef8d6300a2 0x442b6860d085e 0x47408b800d000e)) (q (w 0x1f420b9c3530576 0xa7c25a41f1812a 0x183604887d0899f 0x1d1a377c4f316c1) (w 0x85c55d87ef0072 0x2be4402871d0436 0x1bbc383863f023a 0x15b40b987db0bee))) (q (q (w 0x1f44008800d000e 0x167441b460d8c1a 0x22ec51282be8f63 0x20de09685c5125e) (w 0x1d1c01c87e90e91 0x34dc1168c971002 0x199c38e80450ca6 0x5742b68493106e)) (q (w 0x47400680070022 0x18343fe81730fb6 0xab43a3415d8122 0x5743f584f30c1b) (w 0x1f6c00680070022 0x31820aec7d102e6 0x1c1a08bc11d022e 0x15b43fe86ef0a1a)))) (q (q (q (w 0x1f6c00680070022 0x359c3f7465382e6 0x1a9c117814f027a 0x4b404881d5057e) (w 0x25840a748c7808a 0x75409e82bf144b 0x11446384ed0e92 0x24408b8707025a)) (q (w 0x440ae850b0e9e 0x5cc3ed800d000e 0x1a8465986a6822f 0x27c43c8415d83aa) (w 0x27040f3870d011a 0x75400680070022 0x231e2768d66857f 0x1714093815d057d))) (q (q (w 0x443064a9d9a56 0x1836279800d000e 0x231c3a48a9d0fd6 0x3400380110e9e) (w 0x8446387ee953b 0x1bbc32987070e9e 0x1c008856d153a 0x45c0b987db001a)) (q (w 0x18342708706822f 0x440b987db022e 0x53a08bc00d000e 0x2df40228801033a) (w 0x251c09e87fd153a 0x13846b387490ade 0x1f9c3a7812707a6 0x440068007022e))))) (q (q (q (q (w 0xafc0228a2482e7 0x4f43fe850b153a 0x1d242b789470042 0x49c2e2817309da) (w 0x3400384e10e9e 0x24cc4e041738022 0x25f215fc12716ca 0x220410b86538122)) (q (w 0x196c0c8898917ee 0x49c3f987d50d1e 0xeba377c1d50b8a 0x87404487910832) (w 0x1714093898917ee 0x11044f947ef83aa 0x1f546a988010e8e 0x1c3408b87e70fe6))) (q (q (w 0x340088007057e 0x9ac3f786a11186 0x143437787190f2e 0x1f9c2ec87d90ffa) (w 0xafc38684df022e 0x1c1c0b9870b0e9e 0x2b7c0068011000e 0xafc38681170fce)) (q (w 0x1c1c0b9870b0e9e 0x1bbe0068011000e 0x1ff44008d790e91 0x1bbc3ec85c90b96) (w 0x1d3c15f870d079e 0x4438381730e16 0x45c3f3800d000e 0x4c421c85f482e7)))) (q (q (q (w 0x17341c0811b02d2 0x5a622081308237 0x5a408d8bed0e3d 0x1f9c1c683cf0e8e) (w 0x440068007022e 0x14a420d86108237 0x10fc15a830105be 0x29720b4cbed001a)) (q (w 0x4fc4be45f58206 0x21cc377c1f5027f 0x251462e8a2f117e 0x1bb435b868f0cb6) (w 0x541f683950dee 0xdf46238d57126a 0x4f40b483b90b6a 0x7542e385d90baa))) (q (q (w 0x7c43a789950e8e 0x1f9c3f987d5023a 0x1c2c3a484d9022e 0x3400381730c1a) (w 0x5608d87df0022 0x28bc45f88810ddd 0x1a3c32d894518ba 0x1f5437b86ed0d6e)) (q (w 0x4f42df84d90fe6 0x4043c8411d83aa 0x4741ca8a3507da 0x1c2c1dc837d126a) (w 0x543fe85bf0c1a 0x2540ea83c90b9a 0x5cc08b87e70e9e 0x443a4811b0fbe)))))))) (q (q (q (q (q (q (q (w 0x1eda00ac00d000e 0x45c3f380150886 0x1f8c008800d000e 0x30ec1558c6e802b) (w 0x172c2748a3b0192 0x340b9860d002a 0x5608b87e70232 0x120208bc3150901)) (q (w 0x46e21c81198812 0xed208ec4830565 0x22da0b4c5cd0792 0x2dec4934173880a) (w 0x120e62f85fe83e3 0x132c26281ad0ad1 0xeac4978d42835b 0x19643868687078a))) (q (q (w 0xe43858051057e 0xeaa377c1d504d2 0x7bc3774719878a 0x13a4383826704c6) (w 0x9a42e68265035a 0x15b400a82f70c36 0xf241dd46ef8e9e 0x336238fc26704ca)) (q (w 0x2ebc31e879189b6 0x1bbc3a4842f0886 0x5417882fd05ee 0x99c13283bf0f6e) (w 0x14123cbc0150b9a 0x1acc35b87210eda 0xf144e4870c8a0b 0x96437d83bb0fea)))) (q (q (q (w 0x9941df425983aa 0x31b428247d584ce 0x9643ea842f0886 0x1e5c35084db027a) (w 0x99c13282350f6e 0x1d3c37787490b9a 0x5417882fd05ee 0x173400a871e84b3)) (q (w 0x99c13283ba8ddf 0x1b9238fc0150b9a 0x23745d482410c0a 0x18f437f86fd121e) (w 0x1cbc06f81c48dcb 0x1d441f683fb01a2 0x84c3728b8f08d6 0xd4c37d865b117e))) (q (q (w 0x315407d809503aa 0xbc431e85c714ea 0x34600a82f705fa 0x29240d684e915c1) (w 0x1db45d482410e92 0x28c04a80d10dee 0xf14385870d0e9e 0x15b422e871f0796)) (q (w 0x96430d826504d2 0x1bbc5d7863d0b9a 0x5417e82f105ee 0x17341338265077e) (w 0x9942e688f9002a 0x1eda068c01504ce 0x542e887d508aa 0x5a2068c0d10e86))))) (q (q (q (q (w 0x34458b40df8882 0x5417e82f105ee 0x96620c83a681a3 0xe544ff87b10de5) (w 0x86c0958b3684cb 0xe9a095c5c51412 0x16fc4f1426787a2 0xd4c5ab8a0485e3)) (q (w 0x16742ca8a5885ef 0x23942bf42fd8b3e 0x1f3a22ec50d13aa 0x24068457f8b6e) (w 0x2a54009859596b2 0x14c691436586ca 0x16842d389fc80a7 0x7a62df864903d2))) (q (q (w 0x192649788c5169d 0x22ba372c21d151d 0x2e642ed46ef87f6 0x235c2d785b50636) (w 0xe4237dc3a9075e 0x170c48788bb0a12 0xd3c1ff84728a13 0x5fc0c3810e8e3f)) (q (w 0x2e41d5417f82b6 0x2e41c088788173 0x7ac15d83cf15be 0x53c2e08c4c8e87) (w 0x22745e4813d115e 0x4cc27484a50306 0x13440448033026a 0x7540f58adf0e86)))) (q (q (q (w 0x4d20c1c051023e 0x4d2252c037094e 0xf361d783cd006e 0x13cc14382d3178d) (w 0xf3c1e68033026a 0x1f340818b9285a7 0xb4c20a84091586 0x60e1e7818310ae)) (q (w 0x1c3c6488d7b1159 0x227443c81eb138e 0x1f32169c2bb1a2a 0x21e40f5838116be) (w 0x22bc20784211586 0x35d44d542d385a6 0x9ac4e9814e879b 0x22404883ab1a9e))) (q (q (w 0x19240bc81e7042e 0x17040ea8051125e 0x1bfc1e6417989ca 0x1441a981790db2) (w 0x13bc66d41798702 0x27721e6c5db0172 0x10943d6808d01e2 0x21044538179115e)) (q (w 0x5e61a9805107da 0x4d405084e90fed 0x22bc05c84250066 0x22b40bc863f0bb6) (w 0x7ac43c8381079a 0x221c08f82d310ae 0x12942ed40b98306 0x2e443c8381074e)))))) (q (q (q (q (q (w 0xcd403840b983d6 0x12a2038c10500f6 0x21e20bcc4ef0a42 0x2e605c8183878a) (w 0x1c62169c44d17c5 0x2e440d43358702 0x10546b040b990d2 0xf3624084850812)) (q (w 0xeec1ef83370521 0xcde2e98381107a 0x174c262833d0769 0x129e0288b20894b) (w 0x192621184110011 0x1c662e982ab147d 0x36e03a80db00f5 0x254a3a1c48b1581))) (q (q (w 0x8740f04751882a 0x85c6a74797811a 0x1d0e09387428f63 0x11fa3dbc43917c5) (w 0x123c67a47d586be 0x22de22682908fdf 0x252a463c4110751 0x135c2458aa9027a)) (q (w 0x2396277896891af 0xe4c028830f0bcd 0x24fc04580a9018e 0x23e6047866d0cf6) (w 0x309a4a5c35d0221 0x26561e5896989ea 0x123c5d681430eed 0x274e4f086568287)))) (q (q (q (w 0x81e40784f3040d 0x278e54382a30011 0x27f626882ad1015 0x2bc2502c31515e1) (w 0x1332512c36b06c2 0x4f44084a35979a 0x303c3174a3f82a2 0x29660288a629493)) (q (w 0x1eca53ac41315e1 0x2a1e40c880b156e 0x2a3e12783330909 0x1ae459e85e31465) (w 0x28d22f1c6cf0d96 0x1c9435b813d157e 0x143c52746b9899a 0x122c323897d106a))) (q (q (w 0x1ae411b8235027a 0x133438e88bb0252 0x203c40888270916 0x34c42ed84f309da) (w 0x2a1c40d88131006 0x205c4fe83cb0b9a 0x1ae6403880b132a 0x1ae44068c8b1031)) (q (w 0x278c1dd46b9900e 0xe0448d8add089a 0x20643e885cd0f66 0x1ae44798809100e) (w 0xd8c57846b99016 0x7221b1c5911452 0x156c578805f06da 0x337a1b1c36301f2))))) (q (q (q (q (w 0x24dc513455b86da 0x23ac32a85c309aa 0xaec40c850b0a3e 0x9ac45244d5902e) (w 0x275c1fe8be5144e 0x3c435c80511032 0x1ae402889d6914b 0x19ac11784a691d7)) (q (w 0x13bc25880a9023e 0x23ac5f2826b0caa 0x15b445284dd09aa 0x3c435c80510576) (w 0x13563c983fd13c2 0x205c260c4c116e5 0x206c4f083fd09aa 0x3c435c8051150e))) (q (q (w 0x2d144ba44d58f26 0x13941a98131085e 0x14454388171a62 0x17341e283810d72) (w 0xc05048a59016 0x1fdc15a8a4711d7 0xf142e683bb01fa 0x236c47287570702)) (q (w 0x135440483c5114a 0x1ae415d881901e2 0x54226ac7931016 0x6dc09b8499137e) (w 0x1644264850b0912 0x1fde275858b0f9e 0x1554113842714e9 0x33f2452c7d10aa6)))) (q (q (q (w 0xa6c36c87f7068a 0x142c1f689b912be 0x170c2448bc319fe 0x203c68086550f9e) (w 0x13ac08888a51012 0x2fc64d82bb1826 0x1ae440c805109aa 0x2240828ab28fef)) (q (w 0x257c328877507da 0x205c27282bb0db6 0x194645d890f101e 0xfb45b980a5179d) (w 0x194436dc50b0c32 0x34c405f8c9b1036 0x243c5dd880f150e 0x292c4f587030db2))) (q (q (w 0x206402884d509ca 0x22963fb88170d72 0xe9c5ee8b8313e1 0x23961e28381084a) (w 0x239440485c31149 0x1ae415d880b09aa 0x19545dd880f1032 0x20645dd88e51012)) (q (w 0x135440586b90576 0x194438186da914b 0x170c36c89eb121e 0x23944048cfd0caa) (w 0x326c15d881b101e 0x202c40c84d5017e 0x205c1a98a871a62 0x2b12328c6b90fee))))))) (q (q (q (q (q (q (w 0x56c4e88c650e7a 0x302414d8a0f1356 0x194424784e9138e 0x13941a988a50a72) (w 0x1443fb88171a62 0x1ae440582bb150e 0x1a0459e46519032 0x200c09e8cd9025e)) (q (w 0xb2c139826d1026 0x1ccc39b868f12de 0x137428585790e7e 0x202402884931022) (w 0x2a1c40d88271a62 0x252c40b83530ca2 0x1f4440c84d5045a 0x6dc63546818d72))) (q (q (w 0x1c6c4fd46db84ae 0x1d9c09e873d8d6e 0x1fde11986230eda 0x6dc347873f1749) (w 0x3ec3fb82570db6 0x1a0430985dd0f66 0x252c40b8d31104e 0x1374543881b0fa2)) (q (w 0x135411686511022 0x1a0635c881900a2 0xe9c4e384a313e1 0x1a041e28381084a) (w 0x1a0626a880b1032 0x194427b8c271015 0x1b6e34086b90576 0x253c36b89450fd1)))) (q (q (q (w 0xd4c36d83c51012 0x202c543881b102e 0x203c32888110d72 0x27340a846db8d02) (w 0x1b8436c868f12be 0x229668b87748fef 0x195467e8afd068a 0x2bb2479c2bb1012)) (q (w 0x22ec1f783f90a36 0x14e447986d90fee 0x137440184cd164e 0x26b4091813d0ada) (w 0x170c15d865500a2 0xc1a28dc80f1012 0x2abc5768cfd068e 0x243c45d89d102a2))) (q (q (w 0x1c9438e87230d1e 0x200c2ec813d0a36 0x1b6c328881109ba 0x20242e182bb0caa) (w 0x144340880f078a 0xb8a183c6b91016 0x114c57884270a4a 0xe6a28dc991076e)) (q (w 0x122c26e84b90dbe 0xa6c28d87b28fef 0x202432a813d0fee 0x203c36d830711ca) (w 0x135432888110d02 0x1ae415d88191016 0x328c4a98af0860f 0x1eca26acbed14be))))) (q (q (q (q (w 0xda4578451b8206 0x146c26a465186be 0x12cc2e685db09ee 0xf2424986b90576) (w 0x2064183880d1016 0xfb420f89d289ab 0x1b6e1e487d88d03 0x2fb41c080fd0dd5)) (q (w 0x23ce22187b28dd7 0x146c65189378902 0x203440583c91032 0x3bc6ae494b860e) (w 0x107c3ba879313c2 0x146c4a581711832 0x1ae42778817027a 0xf242ed86eb1012))) (q (q (w 0x1354407880b0b9a 0x135640c8307101a 0x328c3c98c191a31 0x3b449b80ed083e) (w 0x1a0428d8936883f 0x1b6c4048655083e 0xf2402882bb0192 0x1354408880b0d72)) (q (w 0xc1e40c8307101a 0x120424384391449 0x306420e8af0883f 0x1356083841f081a) (w 0x1edc32885f50f65 0x1f743d9451b8b9a 0x1e4c20388090702 0x23cc0804651860e)))) (q (q (q (w 0x30b2328c3ed0ca2 0x3244088827027a 0x15c440d86550c72 0x16fc1da837d11a6) (w 0xdec4048333065e 0x1214080841d0832 0x1dd41ab81c111e6 0x1734183810909aa)) (q (w 0x194440b80510576 0x1a3c0648a3e89ab 0x160422e873f101e 0x117618386390bbe) (w 0x42c24287b71449 0x173422e81c10eea 0x1dd222ec4e500a2 0xd141ab84850216))) (q (q (w 0x12142048a248ae3 0x289c0858809083e 0x1d640e089150eea 0x16f428689d514e2) (w 0x117441380c9101e 0x1e4c18385df0c72 0x205c2b884e509aa 0x12041978a04883f)) (q (w 0x17bc0b4824f090a 0x1104319862d11a6 0x1734662880682d3 0xfb466687b288bb) (w 0x6bc571842f13aa 0x136c1e485bd0a1a 0x135618386390bbe 0x107e32888f3083d)))))) (q (q (q (q (q (w 0x13544078c43100e 0x15b41e485cd104e 0xf2454144d59022 0x2a3c31845718882) (w 0xf242e68571092a 0xc541bd45818882 0x12042428b87144a 0x13dc127855d097a)) (q (w 0x2df42b8851b0c62 0xf242e681690882 0x12f612187b286f7 0x1e43ba804b1695) (w 0xa6c16c82d5034e 0x16d405e80df0ace 0x2f7c40884bd0fc2 0x2df45ed8cef102e))) (q (q (w 0x5a4220880f06f6 0x2df203cc3c90b9a 0x3242c080df89de 0xf242e6816900f2) (w 0x135428d881680f3 0x15aa0b4c80b0792 0x2b9a16cc58b038e 0x11ac40786fd11ba)) (q (w 0x18ec2ef83fb1562 0x203a1bdc353060e 0x231446e89d515ce 0x12ea25ec6ff0dfa) (w 0x12ee26e89b10dbe 0xc1c31d85df0979 0xd144ea8206897b 0x18ec2ef84bd08d6)))) (q (q (q (w 0x1fb44084207860e 0x11aa26ac29b054e 0x146e2df83fb130a 0x15c62e48a730f9d) (w 0x1b022c0c08513e9 0xf2c5ed462d88aa 0x13ac5148d688ca3 0x1f442a887af1502)) (q (w 0x1eca340c079101a 0x172440587d10c5a 0x1b6e22a87b28d73 0x2eaa36fc80b0c66) (w 0x201c40484e507f6 0xc1c31f83cb078a 0x176c5cf83b48dd7 0x1f862e486310b6a))) (q (q (w 0x3d41ac86eb0db6 0x18c21acc539102e 0x1dd449485f10db6 0x1f4436f81a706b2) (w 0x1e440686b90b92 0xd6612681b71016 0x88a35cc11f1441 0x115407d8257173a)) (q (w 0x202c3e887b30486 0x167c5b6435986b2 0x1e4c20189e11196 0xd4421b46db8b7e) (w 0x27fc473837f0696 0x18c431985dd0a72 0x1b6c21787b30486 0x204c40184e10a1a))))) (q (q (q (q (w 0x3c420185c90c36 0xc1c2df863f0f26 0x1e4406835913c2 0x2fac56585e68db7) (w 0x2454382808b17ca 0x1d7c3ac875d0cde 0x18fc07884030bfe 0x249413e408b8b7e)) (q (w 0xd2c366893b15a6 0x18fc078825f0c9e 0xd2c21b427d8b7e 0x9f43048ad3169a) (w 0x18fc078840306fe 0xf2c5f5880684fb 0xe5448783b90dfe 0x1774045851104fa))) (q (q (w 0x90c22a86310b6a 0x186c40988030f66 0x1e4c07884030b92 0xd644f083070b7e) (w 0x22e36d8079101a 0x22c40483c51211 0xe34484408b8c36 0x195452c427d8c36)) (q (w 0x19445be880709de 0xd643c9827d1012 0x22c40b8079101a 0x8bc341812e84fb) (w 0x2a413882730cd6 0x14452c84dd13c2 0xf2c1e288071012 0x1a04408813d04fa)))) (q (q (q (w 0x2034078808b102e 0xd643c9880300f2 0x22e17e82f080f3 0x87a03cc0791015) (w 0x1894097c235046e 0x268437e851711ba 0x18ec2ef8b491636 0x206c40980a50b7e)) (q (w 0x87e047830700f2 0x2d3213ec4ef0bb5 0x9f440b84bd014a 0xc1c31d821f101e) (w 0x202c2e680791036 0xd4c2728b18843f 0x9f4403881700a2 0xcd413585cd1852))) (q (q (w 0x1264244803885e3 0x20441a98713100e 0x27540d788c90eb2 0x18ec2ef84e10a1a) (w 0x1eca17ec3070b7a 0x236c59680030a32 0x203c17e88170e1e 0xe0419a826b05e2)) (q (w 0x18ec044821f1012 0x173403c881b060e 0x7b4312421f9016 0xe6437688dd0e82) (w 0xeec1be83811012 0x4f424587f70536 0x1e440d863b0bbe 0x16f410f880b0b9a))))))))) (q (q (q (q (q (q (q (q (w 0x2c2425341ed860e 0x1c9438e868f118a 0x122c0f682bd0972 0x177c46d8811027a) (w 0x16f403c881b0c76 0x7b62498d01060e 0x23740a781ef0c49 0x1c2437e84970d1e)) (q (w 0x7b42358b191192 0x18ec2ef80511a02 0x16f424980791036 0xb642c941ed860e) (w 0x7b42d4880685b3 0xb720f6c80b0b9a 0x251440384d509da 0x9ac408834506a6))) (q (q (w 0xbf40d788c90ea6 0x205c270850d13aa 0x18ec2ef85bd03da 0x202c03c881b060e) (w 0x81c1ca8808835f 0x12dc14d85970b46 0x209c09e84db111a 0x1c6c403849f1022)) (q (w 0x1d9c1a9890f118a 0x12f4573846b0eca 0x6bc407827d102e 0xc1c31d85df043e) (w 0x202c2e680791036 0xa6c3fb880e835f 0x113440383bb0522 0x4f43d9893d08a6)))) (q (q (q (w 0x20420f6c26b0702 0x1d3c09881ed0416 0x2d0c1d38bdd013a 0x100c40487930702) (w 0x173418383ed07f6 0x275446d881683db 0x10bc0984207860e 0x56c2858c64843f)) (q (w 0x15a41a984e511ce 0x201c5b185390672 0x13a42478bbb102e 0x16fc001827d093e) (w 0x10bc41e821f1012 0x7b40d787d10b9a 0x206c2ef863b1016 0xe6a178c30700f2))) (q (q (w 0xa6c15388070caa 0xe440342fd901e 0xed41be85b713be 0x1d6448a896f05fa) (w 0x2024178880f040e 0x6bc2e6842f043e 0x177c31d880b03da 0xe618380791036)) (q (w 0x145c28a81f71861 0x23143b485ff0c06 0x1c9438e87210d6e 0xeda103c5bd0bbe) (w 0x122c10384b90536 0x18ec409880309ae 0xe4408813d060e 0x6bc21784310866))))) (q (q (q (q (w 0x1e440d880b03da 0x1db439e8766840f 0x4c4404421f8c46 0x15ea178c3070b7e) (w 0x1d6c56d8739037e 0xbc45ca85ff06a2 0x87c11a823718be 0x9f440b882709b6)) (q (w 0x204409e8207101e 0x10bc21884330072 0x202c2e681ed035e 0x18ec2ef88131006) (w 0xe618380791036 0x6be044826b0669 0x23740f6c5e3099d 0x155429b4207928a))) (q (q (w 0x202a178c2230452 0xd6601c82fd878a 0x2e3c1098b250ee9 0x1dac46287050c06) (w 0x206c31d85df0eca 0x20241fd85bf00f2 0x4ba1ccc30706b2 0x2c6c5a9817b011e)) (q (w 0x2c943ba80f506aa 0xd6440488130426 0x1ecc1cc862500a2 0x206c183863b0bbe) (w 0xd54452408f80f2 0x14e4047851b068a 0x177c3d9839916ea 0xd6440483070c76)))) (q (q (q (w 0x1e440d80390bb2 0x4be5728646811f 0xe661a78465167a 0xd8c03180b501cd) (w 0x73c07f8b250446 0x3d43ba43638fa2 0xe6e078879306c6 0x2bf416284dd0541)) (q (w 0x2a46438c3f0daa 0x1c24380866f12de 0xb16028835508e6 0xd8c10989e113b1) (w 0xe6c1628775164a 0x10bc21884330f66 0x177c4098803011e 0x17641fd85bf0c76))) (q (q (w 0x202403c881b0072 0x23e028830706b2 0x17fc311850b19ad 0x199c33288c511ba) (w 0x2d457843638bbe 0x1741818b0f019e 0x191c04489e1167a 0x204c40180a915ca)) (q (w 0x2bc21cdc7b300a2 0x37405a8d1d06da 0x1f4445c805d161e 0x279a06ec24f049a) (w 0x2d5467e85b702fe 0x1bcc14d89eb077e 0x1841c989ef1376 0x33c04480e3187e)))))) (q (q (q (q (q (w 0x3c43c9805d01ba 0xf542eb85df0736 0x92c02882bb08be 0x10cc218842f049e) (w 0x1f443d988b9047e 0x8cc12683630732 0x16fc1fd85d9011e 0xd6440483070c76)) (q (w 0x204c03c881b0072 0x3d416240dd9006 0x10c421980dd0eea 0xfec31d88131006) (w 0xd6440480791036 0x1f5c23540dd860e 0x1dac46287050bfe 0x93406e88b50eca))) (q (q (w 0x177c2ec808f0466 0xe403c881b0c76 0xd6440483fb0b7e 0xf2c405408f860e) (w 0xe404780dd900e 0x23445f48622811f 0xb16183863b0bbe 0x1d9c4b78c3f0595)) (q (w 0x14442898adb058a 0x200c4ea85ff101e 0xd4c31d85df1026 0xc1c1fd85bf09ca) (w 0xd661bd84330862 0x8dc30f8c5f11cd 0x25bc67e82c5046a 0xd643a9875911ba)))) (q (q (q (w 0xfec1bd84310866 0x177c401838d0b7e 0xd4c15d83070c76 0x6fc2c142c589ca) (w 0xb1417e880886b3 0xe403c881b01ba 0xd6201cc08f102e 0x168c591408f89ca)) (q (w 0x131c020811c81bb 0x310c274848f0eee 0x1044d7411d8b96 0x236a020c4c5098e) (w 0xe440681690792 0x1172162c0791036 0x5a41e482c5083e 0x1e440d8039101a))) (q (q (w 0x1e604286e28073 0x2cba01cc0391015 0x16ea0b4c1c70e9a 0xb1603f83b907c6) (w 0xb141d483370755 0xbf624785d30702 0xeda19bc521112d 0x1cec15943599ac2)) (q (w 0xa7461f4363902a 0xe6646988c086f7 0xed2199c333065e 0xe6e2e683c50702) (w 0xc5417c832f0852 0x107e2e88a4887c7 0x12d2214c5d11975 0xdf42d183b50536))))) (q (q (q (q (w 0x2de1b880b6886f 0x276a1b8c4411339 0x73c5de445d81ea 0x155c2288d5e892f) (w 0x10cc1a3846a8933 0x24c12f8390893f 0xe461588c008127 0x23aa25ac9230af1)) (q (w 0x130c1f544bd8016 0x17bc24a43eb874e 0x80c0d88976892b 0x269a101c5e90c62) (w 0x196c04c84c392d6 0x133e37f890f0e12 0xa4a26ac1b10ad1 0x1912289c031063a))) (q (q (w 0xd9c02945158122 0x24a411d872680a7 0x2343ce436781f2 0x2b0228cc80b0a2f) (w 0xe5c2d385378b46 0x15ee06887448aaf 0x269200ac0150ff1 0x26456445a9870e)) (q (w 0xa4425445d39396 0xe9c20884bc8bc7 0x1fba30fc3830756 0x123c14885e303a2) (w 0xc745d941d189d2 0x42c60c43218642 0x19160468c368bc7 0x35b2297c52f1ab1)))) (q (q (q (w 0x194628f8897157a 0xe4a0a1c4e90285 0x23541cb40938126 0x39e05980e68cab) (w 0x342a2bac5750029 0x5f41884681882e 0x50e259814282fb 0x2a4217ac5c105e9)) (q (w 0xf3c12c431189ce 0xcce228833284b3 0x2532273c42719ed 0x18fc5584683881e) (w 0x1b5622b8c328d9b 0x30421b0c36115ed 0x170444046db8b86 0x129615584a48dbf))) (q (q (w 0xf8a1ccc4510731 0x8742e943e38662 0x152e27e854a8ba7 0x173a13dc1d504f5) (w 0x138c02445cf802a 0x129e26e84a68093 0x1d0a284c2710a11 0x3e456846eb89ae)) (q (w 0x19562e386548e03 0x24d2389cd651365 0x16fc13247278136 0x1cee04a881884cb) (w 0x1cf62ef8639103d 0xd7e1b4835f15c1 0x193a3a1cc870151 0x792327c743008e))))))) (q (q (q (q (q (q (w 0x27523a1c1d50b82 0x1dea3a2c5df0c72 0x2ac03080c301e6 0x23a2055c0e501d2) (w 0x29aa079c5c1043a 0xc423a7c51f152e 0x123c0bc800f055e 0x17c02941798b96)) (q (w 0x88c02e80d280a7 0x2b02157c23f1172 0x53c0ae801f0036 0x75409e819d1312) (w 0x2c0a00dc1270916 0x13bc496475b813a 0x110c08b8a5c8ebb 0x1dd61098930822f))) (q (q (w 0x24b208cc43d0231 0xccc242479389ea 0x120418a84848f67 0x1f5e2718c568fa3) (w 0xb7616e831916d5 0xd662fa811706b1 0x1edc3e588ef0886 0x21dc2e683c908be)) (q (w 0x9ea3f6c4b30576 0x1abc4978bf70122 0x9ee3598721045e 0x17343db864b0be9) (w 0x192e1e988770f96 0x295a3f6c7ed10aa 0xea41d783130706 0x42420c848702e2)))) (q (q (q (w 0x1fde044808d0f56 0x20f42fa81191535 0x42c43b87cb0886 0x1a9c11781531512) (w 0x219c46d87f717ee 0x75427182bf024e 0x1ff406483071122 0x215402887ed1136)) (q (w 0xf2443b41198c96 0x16940d541198232 0xf4c05b41539282 0x6ae26d8a84816f) (w 0xb5a183c0f50f11 0x6c44b242d7827a 0x23c2033ca0f00ce 0x6b45b182ef0006))) (q (q (w 0xacc5b141b1891e 0x1e2613c815c8c97 0x18c22b8c5510ae1 0x30fa3f6c5ef089e) (w 0x1fde1c9839506fe 0x202a3fcc5a313bd 0x1444594803857e 0x20262768bbe900f)) (q (w 0x202e29f813b096d 0x121a146c28d075d 0x2ccc3f7480d86d6 0x31dc09b811f1476) (w 0x1444b7868902a2 0xd8e31b83628d13 0x216042820d0b75 0xb32344c6890e6d))))) (q (q (q (q (w 0xbe424a4737808e 0x45619d811485f3 0x1ef2180c30113c5 0x203e12b84958486) (w 0x2c5a408cc4914b5 0x19a2409c40b0836 0x14643a146698616 0x84c3f182230072)) (q (w 0x10ec2228b16902b 0x111640188588877 0x1a4a08dc3c10235 0x7662f281d9046a) (w 0x2b82349c3fd10cd 0x1d8a401c453089a 0x200c43647638822 0x22e4509805f102f))) (q (q (w 0x293240cc7eb00ba 0x88c38385f303b6 0x18c0308ae102da 0x1fac45c881900ca) (w 0x76e02d805f00ba 0x27022f9c7eb1171 0x230c4978a010d72 0x19a449346b98d5e)) (q (w 0x188c58583930336 0x196c46e893f0ebe 0x177c31d86a10d52 0x9428589e49033) (w 0x270408f88cd031a 0x85c35c89971032 0x18ec2ef81d50de2 0x21ec0e582431126)))) (q (q (q (w 0x104c63480cd1122 0x76c416888b07da 0xe42e380890466 0x5bc1eb809d10ba) (w 0x1fac57085f3055e 0x33603280b101f2 0x88c494831f19a9 0x1fac45c823b055e)) (q (w 0x3341ebc1db01f2 0x33a066c0630162 0x1fac03180cd0446 0x33605881db01f2) (w 0x38e07c881701c5 0xc5403b81a307ad 0xabc07c81db01c6 0x2c407c87eb019a))) (q (q (w 0x88c03180e0819b 0x33405880f90fd6 0x9045778ada80c7 0x34841c7846a81c7) (w 0x1db43b586b70e0a 0x20b4445837f01c6 0x68e31f86f10436 0x22241a988091095)) (q (w 0x237437f845b08d6 0x68c1ca86ed121e 0x17c431f889308b2 0x73c0f98a4d111e) (w 0x21ec44882571252 0xc0c18a84270b8e 0x194570885d18d2 0x27403f878f085e)))))) (q (q (q (q (q (w 0xfb41ef80390112 0x34c06780e501c2 0x1fac05880cd00c6 0xe52031c1db01f2) (w 0x11ac37f890f1806 0x171c21783fb06a6 0x14c42588930c72 0x62c298407f81f2)) (q (w 0x10741b583230146 0x14c14b807f10f6 0x18c38381db01f2 0x205c2b685f7071a) (w 0x1bfc50e807680ff 0x300c1ca890f039e 0x76c07c83fb0c76 0x10bc031870700c2))) (q (q (w 0x73c03b40cd8b8e 0x33443d837501a7 0x76c07c807f111e 0x224c031870700c2) (w 0x28c11680d680ff 0x200c213838d03b6 0x224443680cd81f2 0x33203fc06300fe)) (q (w 0x1fda066c86d00c6 0x243c46e808915de 0x84c37f86fd01b2 0x10bc1a9851b08d6) (w 0x36631d83fb0b3e 0x364447836d01a5 0x171c03081db1116 0x212c221887b1126)))) (q (q (q (w 0x1fc436880300a6 0x2244031870701f2 0xd9c03b4053819a 0x21b44018053062a) (w 0x1840ed80f90fd6 0x21b2029c0630e0e 0x39a029c05308aa 0x18649481cb1172)) (q (w 0x261a03fca511465 0x16fc10e89a70b3e 0xfec23986ff121e 0x34e22582f8819b) (w 0x7545fb87890dd5 0x39e27985da81b3 0x1f2422a8a791931 0x12c34e418b8b9a))) (q (q (w 0x5ec0a78d210347 0x674631827b03ee 0x75409e80210036 0x227c26b818b115a) (w 0x22620bdc1270b8a 0x39c447817b1206 0x21d20bdc8750b9a 0x5ee0bd81db8796)) (q (w 0x15ea0f9c3fb0729 0x238a157c09f013a 0x5ec4294323813e 0x2540a5417b8072) (w 0x95c59585928297 0x319a1b3c1cf06e6 0x148c2d9823d13f2 0x195c13584b1095a))))) (q (q (q (q (w 0xd9c3bf80f50096 0x25f2025c7e309ea 0x279c247886f17c2 0x12c43c85df0c76) (w 0x85c08f89a9024a 0x1d0c4e086df0426 0x21c41fd809509ea 0x203c43c404b83aa)) (q (w 0x17fc303863b0426 0x73c1b985930a16 0x30841ca877f0b3e 0x196c336893f0ebe) (w 0x13d41fd804b0d52 0x12e04a85c7009e 0x8c4db89f91239 0x21e40f5836799a2))) (q (q (w 0x25fc3bf43738fc6 0x1aa43368c210f7a 0x2541ae89a91382 0x258c3bf43758fc6) (w 0x2a461087bd0086 0x1e7435480f10cda 0x92c3a6822d03ca 0x186c1ba821304a2)) (q (w 0x21dc0ea87e306e6 0x117c2e380950096 0x17241b3404389ea 0x10e02188588097) (w 0x302c4b380331ad5 0xd9e1e884f5050e 0x265c0db89c30035 0x4f463184d704f6)))) (q (q (q (w 0x21b443785c503aa 0x16b42d7887906ce 0x10c68a870f187a 0x10e01c817b09ea) (w 0x5d469081f70345 0x9ec00d814f09f6 0x135c0108c63033a 0x5d609e81d5024e)) (q (w 0x3620d1c6ab0bfd 0x21a44498373812a 0x75413d8c5c871f 0x116622a8c9887af) (w 0x10e0bd89950085 0x9dc4bd843315b5 0x18ec3118b7506fe 0x14e40f983930bbe))) (q (q (w 0x237449f875f10ae 0x196c62084eb0f9e 0x270442686a10d52 0x254427881d01b2) (w 0x43a28dc12707f6 0x93445c823f0a46 0xfec4e78c20821f 0x211c4e38845012a)) (q (w 0x2cc1088ceb0a16 0x95c5928a650ef6 0x255c3cc85c10fb6 0x1ee40ea85df0c76) (w 0x271c423424d89de 0x18ec0a58531908a 0x84c087824c8be7 0x212c3dc84ef0be6)))))))) (q (q (q (q (q (q (w 0x5ec3ed884d02ea 0x186c02180390b82 0x9341198bd68be7 0x2eec29c85550446) (w 0x18ec4ab87990fb6 0x2112126c1d50bbe 0x211c4e086b9938e 0x1e264cb86af125e)) (q (w 0x844423851b0d71 0x1f6c12b8a650166 0x7544ab87990b82 0x49c3c482330f72) (w 0xbc2108c5df0c76 0x212c10882f184a2 0x1e642fb87db049a 0x7542ef863b12ae))) (q (q (w 0x23744a4421189d6 0x86c10b86a11032 0x2540a583fb1382 0x2074298863b0b82) (w 0x49c0f7824d909e 0x161c675451b89d6 0x142c17a87f48a63 0x1d945d886b7118a)) (q (w 0x934311811f0eda 0x88c29882570466 0x2eec24785390aaa 0x13ac108851b1096) (w 0x18ec4ab87990be6 0x213c40e87db0bbe 0x10c01c817b03aa 0x3cc50586448423)))) (q (q (q (w 0x211c5a386c0849b 0x172442b87db0f72 0x1ebc6bb451b90ae 0x1ee45a382430156) (w 0x3cc354867b108e 0x1e64046821d0806 0x75410888570a36 0x2ae01c804302f6)) (q (w 0x1e6435480f111f1 0xfb4109822d117e 0x21142498b690222 0x18a2108c847138e) (w 0x8cc13b859f18ea 0x95c5c48393072a 0x155463e874d07da 0x10cc236451b8a72))) (q (q (w 0x1e6407883fd0c4e 0x33742c88991068a 0x1dec2ad851b1622 0x24fc3828c210f72) (w 0x1a8435488dd0cda 0x212c0ba8bf7109a 0x21142e380950422 0x754427881d138e)) (q (w 0x211c3ed804b10ae 0xe40bd80ab10aa 0x17140ba451b8086 0x13bc426884b0ab7) (w 0x34cc35445f389d6 0x73c04a8bf70ef6 0x84428d88451096 0x215c42385f3138e))))) (q (q (q (q (w 0x75405588550096 0x5ec01c80430fb6 0x17cc5a381308087 0xe44228847138e) (w 0x1734437404b82f6 0x146e48180ab8bb6 0x191636f895512f5 0x1d8415c803b0c2d)) (q (w 0x7ac62142b986de 0x2f4c46d82b88c2f 0xdbc243861705ba 0xe3c44e42b989ea) (w 0xb7415c82a70882 0xdbc5e984870c2e 0x36443d42a789ea 0x236c04a827d10fa))) (q (q (w 0xa9c443885b0b92 0xae61e5886a854f 0x211a153c2a707a6 0x364425438f8792) (w 0xe3c46d827d109a 0x212442b80950b92 0x12a153c2a7108a 0x5ec02182a7071a)) (q (w 0x271c43c404b8072 0x12c27a8c3d071f 0xe40bd8043054e 0xc7c46d82d88097) (w 0xdbc24384f505de 0x2e4c3de42a787a6 0xf7c30d82a7162e 0x2f4c1e9836f090e)))) (q (q (q (w 0xb6418f8300854f 0x1d7467789c705ba 0x121c1ef82a71722 0x186c1e9836f17a6) (w 0x25a443542a789ea 0x5ec02182a70572 0x24b442342a78096 0x12c01c817b0be6)) (q (w 0x10e02182a71092 0x932025c1030f71 0x3fc3cc877b148a 0x10c0ea87b901f6) (w 0x199c694884a854f 0x17cc0468c210422 0x215c3cc88490ef6 0x2adc07d810301fe))) (q (q (w 0xa9c42a884703aa 0x21aa108c7b90086 0x21bc677825306ea 0x13d404a886d01b2) (w 0x8443742a7932a 0x265468a886d132a 0x94c2d586130a16 0x265415388590e1e)) (q (w 0x1834129835c854f 0x3ec3de42a7854e 0x24bc07982b98f3a 0x1ef216ec1d50cce) (w 0xb74610877f01fe 0x21dc42c886b012a 0x1c3c62185db0796 0x30843b7437589ea)))))) (q (q (q (q (q (w 0x18ec16e89cb0f7a 0x355216ec09503aa 0x4245e5879d0a16 0x7542ef82dd10d6) (w 0x173427a885903d6 0x16bc2e6836710ee 0xa9c12a83750b5a 0x21aa12ac0430422)) (q (w 0x3ec081879d0ffe 0x16cc63342dd8f7a 0x21e46208551049e 0x3643af886f05ba) (w 0x7544e480950cb6 0x21dc4d4886d10b2 0x10c12a8211054e 0x22441b9889a85bb))) (q (q (w 0xab416e436790ce 0x146a16ec21109ea 0xf442e0886d02ea 0x13d44e38c3d10f2) (w 0x22442ad889a86eb 0x30f44e3887906ea 0xa9c12a82dd1a2a 0xe410884f50086)) (q (w 0xf2c2e680e68087 0x9561e589028423 0x53a0bdc04302f5 0x16c404342a7814e) (w 0x21e04e80b115ba 0x247c04383230af5 0x882043c3c30702 0x191c35f8b3d1a8e)))) (q (q (q (w 0xe5c1ca830b004a 0x2c60bb81df134e 0xfb42fe8d39075d 0xc2e598862685bb) (w 0xc8e072833f01c1 0x2c1219fcc170071 0xfa410783ad1a1a 0x29a206ac0d50b6a)) (q (w 0x3ec0e38a650446 0xfec201879a841f 0xeb61ff857286eb 0xaca1f4c00b18dd) (w 0x12a45b18339059e 0x56c0c3800b137a 0x172c01981330146 0x19720c3c4e9091e))) (q (q (w 0x56c5bf85690682 0x15460ee85a88a37 0x16422b9c6511541 0x14d463245b18082) (w 0x50415982ef0be7 0x26f426384c502b6 0x263c1c942b3891e 0xc4c2c985688c1b)) (q (w 0xdc0ad829305de 0xde2548ceb18ca 0xd4c2728caf1495 0x13a424787cf0a72) (w 0x1d9c3b4896f0e72 0x189e1e48bec8c2f 0x25ca32ec1191109 0x137c04546b989be))))) (w 0x1b64525408b8a1a 0x11c13a8091106e 0x4789be 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26911195140),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1966243),(13,38387674885820569786744885),(16,59380540940341),(17,9408979023553701060770),(19,7674638256168252850309),(23,76472860107361394691244233),(26,70126147164364328548991125),(27,5152323846001486377415899858141349),(28,52),(32,9076870068535266394289),(33,16174153800),(35,34156139355750089026347013),(36,12101573074643206086661),(37,123708481216584),(39,67),(41,4624941558950696396677753244131381),(48,549698878387692532640177594510),(49,68914638489795267929342052),(51,2832529517944127283862443841344728831068733599),(53,67102983767833649421090950),(56,7637744766371566289032),(60,5152356035464600917849041108443291),(62,4462669911486872350414054800662668),(63,7748766872353378643851472991404102),(65,139104060407969),(66,9224480046622285922459),(67,72543740499637508886487197),(69,316950433158339382339848257609),(71,111225898279994890608255021),(73,841834289473951532704093274180),(75,11363649242107862032389),(85,127558785630310),(88,285877394572941174794703997075229622600908413327548453),(91,1148541613527785617),(92,139649050722388),(94,9076811512392852299977),(100,15504023768),(102,316950432567971507787887018013),(104,80273342496881),(105,9408947495057036632279),(106,341682879392931493082508744000323540123788),(108,463926292661051412),(109,67405289081771194986889352),(110,115154464449364470646071364),(111,140203907653848),(113,519972726879272356978646113895266250145836),(115,135255299915977),(121,1387177408264028189),(126,1108004270019068111),(128,1013431976714764445),(134,51177630859696522518938014279056654340),(135,628946386297930165078958817439),(136,9335137994715539505340),(137,9335065929974206136480),(138,126457260597391),(139,8302007728900068868255),(140,16913277052),(141,1013430327111753888),(142,71939609694280514199535776),(148,13134550210374361849861),(149,940927521867928830322038710317),(151,1788082989398769696),(152,14899929301),(153,11544076420),(154,15302172804),(159,59489240620826841530413936881300766724),(161,130857387729022),(165,4722929486155085217845),(169,257522056684620191652699734036),(172,37480611392548597035008028),(174,1391668916484743172),(176,11363757363134139375652),(179,13134644792563942072373),(180,1139543212245262498),(181,115457138711704185628008527),(182,102266259734690),(184,1013430876934627488),(185,7708157487304587255853132758491209),(186,4685995473858565283893),(188,8892371100950639181959),(189,917576),(190,1207024624592855044),(191,9372031484513433788581),(193,139652541096062),(194,1351821),(195,69823915668929374925922453),(196,130304879992992),(197,1148549860872085616),(200,10920940921527537672239),(203,13208337187768711503919),(204,170427658133519),(206,1337638915230441525),(208,127006949040225),(209,174245343525695838983214428212186218528788),(212,8560320698774472663204),(213,111225898343048036049805360),(214,628947897750361596845895565510),(215,118211794739221),(216,42208100642530242623556389495541137606),(220,1783483730447704081),(222,76473007717346079250292900),(226,76472675513805021669228689),(228,72845455265533977341075596),(232,69823915673432424395153540),(236,1878070867628875802),(237,131955959603312),(238,12483715218),(240,1387141674136010772),(244,316950432383504056055675256852),(245,2023550),(246,2341921085540623730546088243698904903624409309735002112066),(248,3991987215781190081523141789265487285484634156),(249,102763306875732796031778836),(251,170428396429350),(252,56660919473585832256682824778981482516),(255,18925707291),(256,126941712344346214680379418),(257,9408979023552426246306),(259,309054983652793200710601978121761584809442098868191298),(261,9076838534540707905671),(262,1466523),(263,72845897996400045136781460),(264,15369691337),(271,316951037953331121976131436582),(273,103915527094429),(275,9335137989765186732189),(279,3481897),(284,1765480327390117934),(286,140200551743650),(288,14093889002891698135102),(290,9408839379524223492253),(291,9408965512752537133215),(292,277331515939669825596911108140),(294,4611924736697375531016),(298,15503909065),(300,1013427028241186973),(302,1062977070777794597),(303,3911092595229719101444),(304,459422144217497604),(305,887298196832829572),(306,21270183501185594708872706897444372500),(307,990909030104375492),(308,124804368744580),(317,1400676115739484210),(318,135256105328856),(319,11953940565911115702276),(322,1932106369059070022),(324,1031445275377049801),(326,8117540287063461625989),(327,1044961022799544452),(328,1031444175731146949),(329,954875284611965060),(330,1026932878649892996),(331,1026937276696404100),(332,14020102025498287898684),(335,179225630408775),(336,179227241070663),(339,1333122666856742933),(342,15571017929),(343,1080981019094589574),(345,5111776359163880225948916434780360),(346,1035941177416278150),(347,1035945575462789254),(348,14362615836),(351,55531042054197),(354,609134811717862121814629720211),(355,7379269648765816537155),(357,1477237857751474244),(361,1108005919353659551),(363,495452590638014512),(364,76775681939149551442723022),(365,1139543212379906249),(366,59155027340310336708083173495457423413),(367,138003206561990),(368,140202162692303),(369,9335115471769868886214),(370,8560262142083443753095),(374,3911115110478942584836),(376,623994626140793147029099659421),(378,14020102025498287628341),(379,37783101282034714451451974),(380,9408947495057036656859),(381,3837377663882857152520),(382,4685803661178187157829537433280644),(383,8707908163813707710629),(384,8043748803320638677191),(387,1134986279256858657),(389,58492928150746230293667993401501679636),(390,13429734148748914237484),(392,9076883578784258318534),(400,127008962617485),(401,932349587209052314),(409,1148536666665394383),(410,118211795779732),(411,1085494519158907076),(415,14228357141),(428,4665511348960989360555359397478559),(430,9335137994714801209506),(431,8892357587952733921380),(432,76472860107361394892087380),(433,9408924972111030304968),(434,8855450585157538005193),(435,9298194966422462890037),(440,77078356133924276428005582),(441,56631627522101),(442,954848891298914397),(443,594281345004146902877802709192),(444,163279624372232),(445,32040334654437557904400453),(450,1139529467276009619),(453,981902380739747986),(455,139653547729022),(456,1040450275608510599),(457,1531274456545656852),(460,9408911453064871403718),(461,122060220833990),(470,2576175538225075449395465035399212),(475,122060287959238),(478,9408812373322373521543),(486,569520428339955512702639071392),(491,56631627333685),(492,155037380870171),(494,15385107004170954899476),(497,9298167940976609992911),(498,316951037510550711912844738592),(499,1040455223679312073),(500,1013429226996031635),(501,340319257460493890709275695937201821098118),(527,9408979014206107541666),(532,77078356178959722744570018),(533,8265145769249046364316),(534,5111763974927156791759565879345288),(538,32040076422541273222185026),(539,7261711771709979369254528056352851),(541,1148541615004631244),(546,117661972078665),(556,140204511518879),(557,14093884498193834369118),(558,12987079847173117689873),(577,4237315833064344092732280400734514098184077358),(582,138554573168781),(584,9335137996365948010660),(586,17114513599),(587,1085471976418680977),(588,1148557009375387855),(590,111225898279995991730552877),(591,106390195064580722184020041),(594,70126220951342823417462991),(595,162734633721892),(602,108505815185863076356096080),(605,34156213151733583119433766),(606,10470203527),(607,127558718431395),(608,314470925711973424698256162824),(609,6896781871368195558404906249592852),(612,1071984270166769830),(614,196819964190821),(615,106691983662512022409879581),(618,1144046262788145343),(627,9334975841486903722141),(632,9335137985916090704029),(636,8449599696438547423365),(640,1720445434923409502),(641,13208422760010325221414),(642,770037394747716157782482468902),(643,954875284611965065),(644,126034354072506568654004260),(649,116561655931021),(650,216058464477205),(651,117658213589013),(652,14362574869),(653,628946084324486453285314863249),(654,13429788191944442740780),(662,9408965509455546138830),(663,139102986543277),(664,8892407131397664030897),(665,1080994217999302828),(666,1135039063399170220),(667,257522056610770156716539805716),(677,33854018585804027250196524),(678,13503584177088541343790),(679,13503584176538181550126),(680,76473634906643487138463890),(683,6896306498766480087492445184753684),(685,572018732240248885),(690,1144046262788341934),(691,1080995317645164718),(692,1144046262788145326),(693,1144045712428351662),(695,581026481250803765),(696,9408924972660920139873),(697,9335137995816192082120),(698,17114095718),(701,131951194325124),(703,1071984270166876257),(704,9076816015442857910427),(708,9408947495606993428642),(714,8855419053362740609158),(716,1842030525603495980),(717,115759370103550851404333136),(724,9335160511064878801074),(728,74357830308927492415307984),(732,1333127619088252945),(743,9408920463559774961823),(745,576529477484847133),(753,1013428677844263057),(755,450401749011308548),(761,76171182117838041390874796),(762,1013428677844271263),(770,14093884491595690663998),(772,1589821251701178373),(774,1481734860644581396),(779,948331894007869344047763628040),(783,986407079945732231),(787,139103322202327),(790,77078097884002593556127901),(791,1148557009710866622),(793,140203706269886),(794,9298185943824139460677),(795,140203236565199),(800,26105888772),(801,972894631594008597),(802,38690238463176296609759277),(803,26642759684),(804,995412629462950021),(805,609136625549358436973670891654),(806,27179630596),(807,15090697706924220629024),(808,76473450461726246140805320),(809,32038969451243321323520021),(810,25692699239116721896062996),(811,3394583752916426981384),(812,10920927395334150471688),(813,3547445),(814,16912449632),(817,3514641),(820,114852675792889672658165829),(822,3514649),(823,3547417),(827,3416349),(829,3514653),(830,3547421),(832,1139534415615606868),(833,9335101965918990434517),(836,13614737583812632977456),(837,1535774205734699044),(839,3547433),(840,1769972931565568044),(841,9298113844446847803421),(842,1783483730447679532),(843,9371792762942964875280),(844,1819512527466643500),(845,15385052987364913676341),(846,33853833920188962826453008),(849,1148555905367113890),(850,8855464086055177527368),(853,115154169283443240294711316),(854,2548009),(856,3137847),(859,3547447),(860,2596428234245248338198364271411208),(861,122408425186410819356295234),(862,4649056922774018572332),(864,77078097884006441846825117),(865,111230030418220847813369929),(866,103364830945329),(867,3252549),(869,3252551),(870,37783101282034715055530057),(872,218259904036963),(873,10805813344),(874,9408807865323961450655),(877,107598235323386772274618404),(878,139104395829405),(879,1387177408264028205),(881,628949711360424914527039234203),(882,4612068869479248314397),(883,14610298737421724516418),(884,15938536382617843548210),(885,3800484180133484576788),(887,9372080965826292457557),(888,38690238328064459967733780),(890,14094172730220193202286),(892,1148557009174143191),(893,9335133486168378351764),(896,4462655056205404788154478449705044),(898,3514721),(899,1026900988382969956),(901,900800198816596040),(902,954843394345042004),(903,135256105197769),(904,1085498367650693201),(905,626472017708684324443113701564),(906,3481957),(907,62871706577752443885592712),(908,8523409190731657134287),(909,3449191),(911,106390195055573521922596896),(912,3481959),(915,35061985084652081866227717),(917,2271899778577775274351287710793772),(919,1134987379439861884),(923,12101532530700077006853),(924,3481969),(925,138546787295253),(926,14020097521898996146236),(928,15237560107816880586802),(929,1387177408733814804),(930,14020097521898996146268),(931,117657543164036),(932,1035908187637710950),(933,1008886589873487968),(934,139100905914530),(935,9335137994714465665188),(936,8892344072205713907872),(938,2596428236965737314757292803620896),(939,9335137989218249908424),(941,990910679572783251),(942,132506520920279),(945,66196547783641049131622548),(951,88521356574736),(953,309519165997544756919897989124),(954,1139543210634485821),(955,130857387729094),(956,126039851738175487900819476),(968,15237587135462965567582),(969,132506252402889),(971,1387177408263913501),(979,32040113307019472607395844),(984,309517048790809822844852428804),(985,77077323035183658147897504),(987,1108009218089877719),(995,10920963441173062778888),(999,1071984270166999137),(1000,1013431976446238880),(1001,981901280825409620),(1002,8892344075504718643407),(1003,10920927395334150553608),(1004,9335079445721628975304),(1006,123709488251039),(1008,631421964403264403061163409582),(1010,1126026915805282482),(1012,1612358493171146853),(1014,1148553159608090783),(1015,127008962543780),(1016,114852675792889671651303469),(1018,93696436970546331543576613),(1019,841834289473951532704093249556),(1020,12544240888116859805769),(1021,140204712763580),(1025,8412719718539650654308),(1026,4722929494952251981877),(1027,38689205319407380650524692),(1029,13208377720715449483311),(1030,8302025743848334164113),(1032,9335043410326197608596),(1033,1139534415615672526),(1034,1387226345659285629),(1041,9335133490566693347532),(1045,9371972920119111884869),(1047,89767464981835224367890480),(1049,38689795678274732819775505),(1050,1783487581959700529),(1053,2353026940507877404982411127980052),(1054,8523395679932774629508),(1055,93394057986749173678776356),(1057,945862058632354777972867653694),(1064,1013431422797447196),(1073,762647537650246963435265237012),(1081,1387137825308385300),(1094,1612349146718330950),(1104,9335097462319832662148),(1108,11364333897556675043381),(1112,2892057),(1114,14093889002893778599998),(1115,69219231389185426411004063),(1116,105014904504479),(1117,3416421),(1118,11363716813695129919538),(1119,169330495422517),(1120,9408812373322977894598),(1121,3383607),(1122,3416445),(1123,8080646798916378140820),(1124,2596457951153752788647355769126992),(1126,6287861445940965769255144198021124),(1127,131401304367238),(1128,14093884498193834369086),(1131,463926291654541365),(1132,140204713017564),(1133,16175128792),(1134,3383679),(1135,3137917),(1136,123709488226505),(1138,9335079440223869403293),(1139,21270183535851543029125133690326450256),(1142,8744711522236567945300),(1144,5111761501465225093730987721425028),(1146,140204712886460),(1147,2531613),(1149,3137889),(1150,1144046262788145329),(1151,1148541614803320991),(1152,111229919670204060412805168),(1153,15503917257),(1154,1008925070632681544),(1155,3449141),(1157,169881459212341),(1158,77078097798411661318832287),(1159,3416405),(1160,2596435660676447550407540109606932),(1161,19275672069133640936976286897315938316),(1162,3449173),(1163,19275672131039408277628379748389519372),(1164,15384967400829514850324),(1165,1139528917520589001),(1166,140204713017532),(1168,12986944727088527310875),(1171,262470492037476332793191841836),(1172,102266460979345),(1173,626464154635858883736722636808),(1175,3416373),(1177,2793781),(1180,841831266974935055394060533764),(1182,9076770979996205916295),(1183,3514709),(1184,25692699239112873404039188),(1185,139102985756733),(1186,3383655),(1187,4722929494952386535477),(1188,14093889002891899527230),(1192,703187724824897537175839735820),(1194,3121461),(1195,38690238463179045388828701),(1196,307042076661112988414421516332),(1197,93394242494730004807254076),(1198,2596457951153752716569418014162964),(1200,2531625),(1206,15571149016),(1207,3449161),(1208,2892105),(1210,2596405950115504647231149126713352),(1211,1148557009711120606),(1212,38690312250153691563573286),(1214,3911007013090755969028),(1216,3023145),(1217,1661885440325894180),(1219,2596457951153752739105010149195808),(1220,1387172460931489828),(1221,1032480683002407281767987511332),(1222,940942028977764200924332826669),(1224,1139531116677685405),(1225,9335097462319832735945),(1226,16174997705),(1227,170428463489062),(1228,999903581552361505),(1229,2695479),(1231,14130782474546442895440),(1232,2596457951153752739106110466129952),(1233,10920940921526195453990),(1235,12544222866021097578525),(1236,125358687297573),(1238,4280108551392136036360),(1240,1477242806694649926),(1242,1333121019938250790),(1243,1148557009711120574),(1245,11678310534),(1246,9076870068535266394286),(1248,169330495365156),(1250,1661885440325894152),(1251,15571017941),(1252,1387155418031472676),(1258,114852675792889672457035868),(1262,38689205310393581574455304),(1265,8043748802220925706402),(1267,38552257109160264985263072618692124692),(1268,1026930671908069381),(1269,3481929),(1270,1139506924200648861),(1272,139104060350621),(1273,1108009218291196117),(1274,1108009767241474203),(1275,32040334546336321494114308),(1279,316950433490412300864011780116),(1280,124524082349799007863873556),(1281,131956697792617),(1283,180871810416648),(1284,114852675792889672456642605),(1286,169876694138888),(1287,1144046262788087982),(1288,900799097895395409),(1290,9335097462319832473764),(1291,316951037953344634974104174639),(1292,119311374557280),(1293,9408947495607328972962),(1295,972895731307806868),(1297,4722929499898980507677),(1300,1085498367650930864),(1301,4169292949821986177044),(1302,8523404687681584226503),(1303,1333127617007976486),(1304,13208364209916567248966),(1305,115457138711704186299146334),(1307,314474553079809160784370073648),(1308,3137895),(1309,127008962560166),(1310,12581147876616525348872),(1312,1139536614571745468),(1313,1108004270018969747),(1314,13422952457),(1315,564566552341255224669725327508),(1317,99136086640987943144554504),(1319,2596428236965737314760591606677542),(1321,8302007727800557576352),(1322,9335065929974206242976),(1324,436895897998622749),(1325,139104999874717),(1326,8302007728900270194847),(1327,8892344072205848141984),(1328,8302021240249377882269),(1329,436895897662758920),(1331,139104999932065),(1333,1139548160853319868),(1334,8855473099851636269140),(1335,855771900802089055),(1336,2576175539736601708340870654853168),(1339,1148541614534877382),(1341,1144046256412147761),(1342,15348186522466875359270),(1343,940873120095352198416231268381),(1345,138003609223383),(1349,1080980468465827889),(1350,1080973871395962929),(1353,1139536614907355324),(1355,1130533264211607716),(1356,9335115476717939490980),(1357,1013429776952729733),(1359,1148557008704086178),(1360,139104396026076),(1361,56497869182782076109142275158939271188),(1362,123314344747336099095494722),(1363,1950115817484320776),(1364,1603338098971279413),(1365,3023129),(1366,61151911484971802054776107259610660942),(1367,12544308441011691626564),(1369,626470203840285489743847989396),(1370,139101979844796),(1371,140204712845471),(1372,1612345848116297798),(1376,257522057164172478927826354196),(1377,1144034165945630846),(1379,1148521270884950173),(1381,106390195001530326931054624),(1382,309519165702428384634584989728),(1383,10805813264),(1386,14020102025498824892508),(1387,114852675792886372512530491),(1388,9408965508355497582782),(1389,314468809833471633322033012780),(1390,1108007568553976009),(1391,135255501316309),(1392,1026940575633997924),(1396,1135029716073300092),(1397,170437120507942),(1401,1148550411634589886),(1402,1477237857751474246),(1404,15385071003414905135124),(1405,153936527097876),(1406,12101532540045925842961),(1407,4103511361706824297865518482581042586588905538),(1408,1914087019458641928),(1411,118761684983879),(1413,115457138711704185225207870),(1414,1720445434923434043),(1417,1080952431926181916),(1418,10805313564),(1419,119861130412236),(1422,63145550647122476612680803369643114532),(1426,1085471976418697361),(1428,945862058669541000096066052190),(1430,68916741670855888258367620),(1434,9335137995816192090209),(1436,123151745458197),(1437,77078097884006442517938335),(1438,119688342092277903713206338),(1439,1022438075987951764),(1440,1004420928631717972),(1441,120960709206164),(1443,1004420927826411592),(1448,1108007568553951303),(1449,38689205319400780829196296),(1453,66195625320336024197562508),(1454,139104798777573),(1455,74356907868128919269482655),(1457,9076843046387410583686),(1459,15436906723),(1463,140204713033950),(1464,131956832010345),(1465,106390158108042179981680672),(1466,14093889002893778731102),(1467,66498484090639526938181777),(1468,1148557009375371469),(1470,17114661080),(1472,9076770979996205047879),(1473,1067478469435760772),(1474,77077876473537963310186655),(1476,1531279404817883141),(1477,13208945174268498165798),(1478,1148548762434330850),(1479,12987084341976450539537),(1480,1013428127551529120),(1482,2576175539736601708340871393149008),(1483,1139548160853319900),(1485,114852565071885135562563644),(1486,1148539962515521695),(1488,911162558709718157058575302673),(1489,609136020532996765652469997702),(1490,111225898279995991260733488),(1491,107599010140684363212816420),(1495,1008926177124515936),(1496,1085497268072390820),(1497,129757876101316),(1498,127008961830981),(1499,1108004270019092678),(1500,140204712829085),(1501,130857387728993),(1504,2596462902913799249707862003007568),(1505,139104060465309),(1506,140204712902846),(1512,1477290086768582729),(1514,8892344075504382976160),(1516,9224480049372071608498),(1518,990910679573217413),(1519,131957436235919),(1520,4722938507099443208239),(1521,1108007568822436055),(1522,1531277205324726301),(1523,140201759989950),(1525,106390084321065885143474208),(1526,1139534415481471191),(1527,131948912222229),(1528,8117540287063193264261),(1529,1873559574372712465),(1530,8301967182757513920671),(1531,1387164214124494868),(1532,10957861432924002074662),(1533,15975402814529660551188),(1534,8302007724501015724191),(1535,93091568137790504300855325),(1538,139104060407965),(1539,108203546837467972772839462),(1542,1148550410023714975),(1543,1148557008569884834),(1546,1035913683048079393),(1547,116558701961237),(1548,8302007728900203085969),(1549,2924853),(1550,1135039063399170237),(1551,1139528917520195732),(1552,153938137612305),(1554,1139534415078768788),(1555,15571026135),(1556,1031442526463664276),(1557,89767464981836323879518256),(1559,116010960257179),(1562,115460643597584540124455015),(1564,609138741206458775317889220742),(1566,140203303542985),(1567,3911115114327367557189),(1568,140203907670242),(1569,135255299989705),(1570,131957302001805),(1573,2941237),(1575,584377824689863854081204355269),(1576,9076870068535266394151),(1577,9335043411976606220476),(1580,9076870068535266394247),(1581,9335097462319832858797),(1582,170431215026229),(1583,309519165997544756919495245870),(1586,1062977070778040492),(1587,140204511707326),(1588,1013431426018943123),(1591,1013429226996031622),(1592,279808000370424893023302664236),(1593,107598678058756990325727277),(1594,38387305919409498479935492),(1595,1333122669205651492),(1596,311994441502579288907440308268),(1597,6936682918229545033761),(1598,1139543211641258146),(1599,314474553079809160784370073617),(1600,9371648620262064889941),(1601,911162558709700142109169156143),(1602,107603142224867673034735652),(1604,115457138711704186298810415),(1606,8892186430823780860064),(1607,628947897750361596845895303334),(1608,1144042406913278024),(1609,74357830281905344559308966),(1610,9335083946569658286237),(1612,140204511576223),(1614,115457138711704182876135463),(1615,9298239987020003795016),(1616,9298240000214143328352),(1618,93394242440680211672268880),(1619,1112516666678870180),(1620,519972726879294641108721792209863859257388),(1621,111228886940776205038501992),(1622,2535563671855448907461402672087084),(1624,12987084350772745043985),(1626,37480611392548597034950684),(1627,37480611401557445557133340),(1630,4685936921014887161876),(1631,140204712886429),(1632,76473413595259146729783453),(1633,6936768499818081550495),(1635,626470203840308025336049934484),(1636,12581165904211053289492),(1637,1044962122310475873),(1639,71950753133307536377012407947242127380),(1641,12684927108),(1646,981897982156275784),(1648,1139548159376588957),(1649,11363716796102272516101),(1650,8892407130847169839230),(1651,124809201172684),(1652,11544076423),(1653,1062977070778040497),(1654,9408979020254427988142),(1655,15503990985),(1656,1139548160047816861),(1657,609138741206458775317889220741),(1660,626467786025566783427774578820),(1661,626467786025566783427774578823),(1663,139103456428220),(1665,1148557008704340130),(1666,38689795628729637749915668),(1667,76473450412165205803139229),(1668,8191286718314249969809),(1671,1139534415614607388),(1672,1026935627428962436),(1673,11363716799951167463444),(1674,15503892681),(1677,189339001160440240299942407809811294017082471695941668),(1679,1477242805553799236),(1680,170432825565231),(1682,626466576952128180762808254664),(1683,169331569164341),(1686,238057086050357),(1687,15237474531174938746924),(1690,8486403073003550941265),(1693,1607818055877165076),(1694,140203907473567),(1695,8855504633850288914592),(1696,1044961022799651021),(1698,9371981942711529603125),(1699,1720445434923302971),(1700,3726683702386955296788),(1701,140203303641303),(1702,841892318282227916377462054932),(1703,3911007013090621710340),(1704,218257487732757),(1706,37783433354946639397535773),(1709,139104395952301),(1710,4169292944324025286673),(1717,1085493419445878916),(1719,1148557007630540963),(1720,4722929494952251924509),(1725,563012082741321781),(1726,4686036006804967432286),(1727,4739082599864947057399286453351520889509347394),(1728,139101979844765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569906 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6c217837d0769 0x70441785b884eb 0x2be404482dc8ec3 0xb7609388bb1316) (w 0x1e265f8875b01a1 0xe662ae82ab0731 0x9d431f83fb0115 0xe6a13ac6cd05ee)) (q (w 0x1d64217896f17a2 0x14341a987451192 0x1d8217bc5df0b7a 0x20fc30346cd8c72) (w 0x1ebe15f88468f1f 0x1b6a3ffc86d10b2 0x1a9c38a83fb0ff2 0x1e8236dc6a9127e))) (q (q (w 0x25d23fcc799057e 0xeec1dc829b085e 0xafc448480980a2 0x68c2cf8264901f) (w 0x205e5068bf684cb 0x27c45598c4501a9 0x1464116842514b6 0x2066044885910ee)) (q (w 0x54e6a485a302a5 0x22ba287c50f011d 0x1e3a40dc63d0c7e 0x171410e8797080e) (w 0x21241e589048f1f 0x207e51187f88f2f 0x1ee23d7c7af10d9 0x20b63e08827857e)))) (q (q (q (w 0x224c417c2bf10ad 0x22063ff8038906f 0x31da442c2bb02f5 0x49c0a948978d3a) (w 0x1f4a0a9c27109c6 0x2f72452c413084e 0xaac26448b38c92 0x33940a148cb8aa6)) (q (w 0xcde135882b066e 0x20ae1498d6b11e1 0x31ec1c948d38006 0x1b64337890f0152) (w 0x2d8c14d82c90dc2 0x144c18d882b0006 0x1fbc255803504d6 0x3cc109811f0f5a))) (q (q (w 0x25402888bf1382 0x75442b838d0b96 0x224c274848f0bee 0x3b406742c9905e) (w 0x5b41fd89f50cae 0x33942918887070e 0x144c18d875d0aaa 0x12ac01a88ad04d6)) (q (w 0x47c3d684e50fde 0x270407982c90426 0x172c04a8051117e 0x215c43c838d1002) (w 0x50c274848f03aa 0xe4a164c82f1126 0x23563f7826b012a 0x2d41118033019d))))) (q (q (q (q (w 0xcdc3e687ad1ad6 0xe4c07680f104d6 0x61404a80510152 0x155444383fb11aa) (w 0x215c43c88010eba 0x20bc4498143091e 0xb24354893f0cda 0x1e2c1ab857c8067)) (q (w 0x4cc015807514f6 0x142c18d83170fde 0x6cc2f98c650642 0x283c272815b034e) (w 0x1ce401988ad0362 0x50c29c82c90d4e 0x20bc449848f09d2 0x215c1c685cb0bee))) (q (q (w 0xce00285508057 0x31942948cf91586 0x123c0ad81650ac2 0x2d8c1778cfa80eb) (w 0x2d62478a0f0ad2 0x13a40a180750ae6 0x20dc43c838d0b96 0x95401c802b115e)) (q (w 0x3454434402b90f2 0x49c56040758056 0xb7436c414383aa 0x224c28688051a3e) (w 0x139401588690192 0x2ab212ac07510ae 0x347a164c5990e62 0x1c543eb84a10aee)))) (q (q (q (w 0x2fdc353822f13d6 0x1442e2812703aa 0x32426888930072 0xb7603a885712da) (w 0x21a41e288db115a 0x306c5d343178056 0xc5a19bc12717ee 0x21a443c8b430112)) (q (w 0x291a18bc26b0056 0xb72250c4090e32 0xc5c1d088ad04d6 0xe8446d802b10d2) (w 0xb760158869062e 0x21a418b83a111b5 0x206c12a45518056 0x109444388af06a6))) (q (q (w 0x23443c87ad0942 0x154445680c90072 0xe841cf83a505ba 0xac434826b062e) (w 0xb2212ac07510ae 0x85c34387350322 0x49c402898b0436 0x143427188a70072)) (q (w 0x2b0c1a9881b064a 0x10442118887115e 0x21a42598419084a 0x1fbc449807510ae) (w 0xfb401580b904aa 0x143410e8b1c8593 0x3f456142dd8b8a 0xb74457840f0842)))))) (q (q (q (q (q (w 0x21e438a875f0702 0x2345fb86a70cb6 0x60c01c81d5024e 0x172c1f682c90f5a) (w 0x1d442b886909c6 0x2e412a87ef1126 0xf141d340758056 0x1d443c81838702)) (q (w 0x1d6015886904aa 0x1d445684eb071d 0x2cb2015c02b10d2 0x192414640759166) (w 0x27c06842558012 0x2f12146cc1f070a 0xb2622585a90412 0xc5e24785310081))) (q (q (w 0x172c2d8847b0239 0xe1606484e9091e 0x1ec21c7c5691379 0x1eea1cfc04f0436) (w 0x332a1d2c7b904ea 0x1ce424d85790912 0x11ee35786b31176 0x126e15584530735)) (q (w 0x172c31b85610169 0x240425544a189d2 0x79c525811f0292 0x1bcc32d89eb0e72) (w 0x13941a983930dee 0x72c46741498b8e 0x3ec074890d04ae 0x268a2a8c2230486)))) (q (q (q (w 0xe7c6908afd0d3a 0x58435786870db2 0x1b6c32285091a4e 0x75431d85df07f6) (w 0x9c409384e30b8e 0x324a04dc1530136 0x1c4c1138cff0342 0x54e27585cb045a)) (q (w 0x15ea284c383118d 0x604675406380c6 0x6a60d487ee8aef 0x1da2ccc44b17c5) (w 0x1de47e85690366 0x5e62a9829102f1 0x1f822cac00f0b29 0x16522d4c6330abe))) (q (q (w 0x103620e8c69081a 0x1652222c44510d9 0x41c40645958026 0x298460c85948b63) (w 0x22a083c1070b62 0x14342e1874501ba 0xacc67988f08117 0x123c0d440dd891e)) (q (w 0x11444bb41a989d2 0x19c26345c38aba 0x48c63b40678996 0x22a263c1bf0247) (w 0x22e1fd827109be 0x13942638981011d 0x138c3f88122811f 0x76e0ed88528247))))) (q (q (q (q (w 0x9c643b83cb10a9 0x131e1e883c5108d 0x192643883cb109d 0x2162097c04f025d) (w 0x1b6e26388450796 0x122438a8c851239 0x13843e786a70496 0x21b44d484ed17ee)) (q (w 0x2eec01c81d51102 0x2d1a389c5cb136e 0x131c5b787130796 0xac36d85c7012a) (w 0x2adc41347138072 0x1fec2ca47319096 0x2a7c21483df0f63 0x1b6c1e587311a06))) (q (q (w 0x15b42f484b30aea 0x32643de44298072 0x2a7c3fd859507be 0x1c4c2ae84291a06) (w 0xac2f484b30aea 0xf7c2ca44298ada 0x15762f487fb0c2a 0x211a214c42902f5)) (q (w 0xf243cb47139432 0x10a625984290e26 0x33e2398c56d0085 0x14a466e80338066) (w 0x12840ad816518ca 0x123c2748bbb016a 0x1e9c18540b58b96 0x25241764797809e)))) (q (q (q (w 0x8b403082570466 0x1943cb80f10f32 0x3fc3ed804f064a 0x14bc45c81c485db) (w 0x26441168cdd084e 0xc2a3cbc0ff0fb6 0x1e5a185c0f107fa 0x9dc185879905da)) (q (w 0x16e42ab877b13d2 0x2374117893f0e0a 0x209c35086a70d52 0x212c5018bf7024e) (w 0x192426381d5016a 0xe436d85c7012a 0x1cc4429863d0c36 0xf241e588490852))) (q (q (w 0x1ee42298796816b 0x1dec3cc80b50796 0x254324845d0616 0x214c31e80390db6) (w 0xf2c42484290e62 0x117605a842f0792 0x1c243d3c65b17ed 0x1b6c04a81d508ba)) (q (w 0x1e9c37b445d8072 0x1b6c04a81d508ba 0xcf40d6445d8072 0x212c24784e91776) (w 0x1cc405a83b308ba 0x172c1e483cb1092 0x228205ac4290c36 0xb3c0b281dd000a))))))) (q (q (q (q (q (q (w 0x186c2e581ad0ad2 0xf842f587e50852 0x1c4c5dd833d162e 0x211c276848f1326) (w 0x17ac1ef8b97016a 0x1c4c5dd833d162e 0x211c276848f1326 0x3ac3de42cf816a)) (q (w 0x15a426a81b307bf 0x172c58b85eb010a 0x2eec214861b098e 0x13b424789930e26) (w 0x2d442382db059e 0x2b2c1fe8aa288bb 0x8cc07480ed0572 0x24fc38289970f7a))) (q (q (w 0x1a8435488c30cda 0x1cc631e85c7012a 0x265c3de823301d5 0xfe42cf8ca88f4f) (w 0x1db45578393072e 0x1e9c35786b7121e 0x2854135816d0b02 0x27240bb811f0fde)) (q (w 0x28ec09b8731117e 0xc9415283410ac2 0xb6c0ed863d08ba 0x123c5dd8539059e) (w 0x131c0ea804f0b96 0x1b6c2e380950c92 0x13b438987e30852 0x76e01c80b5108e)))) (q (q (q (w 0x24bc152c9a91391 0xb3e01c81d50d5e 0xa9601c81d50549 0x1854309816f1981) (w 0x2cf46a38b290d2a 0x8b413c82770c8e 0x1384690879d0aae 0x15b431e89a90616)) (q (w 0x171c04a804f02f6 0x2374436884709da 0x1aa4382893f0d42 0x1c4c0ed82cf054a) (w 0x192436d8429016a 0x7bc42140b58072 0x19644d88a5b026e 0x237411789eb0f3a))) (q (q (w 0x205c35086a701e2 0x21d440c863d17ee 0xe3443685f703aa 0x14415d845f07aa) (w 0x205a0b7c0b50072 0x14643ce81db81e2 0x1440b784f1054b 0xe443687e303aa)) (q (w 0x2d415d845f07aa 0xf3c3ff416f8f7a 0x2d415d816f10d6 0xa94435416f8072) (w 0x1ffc20b842500a2 0x2d415d81d51a06 0xac01c886d0fc6 0x14a421d416f82de))))) (q (q (q (q (w 0xa963f188d90406 0x6b410283e903b9 0xf845cb86150fca 0x47419e8b170bd6) (w 0xa94274848f08f2 0x5bc05a82bb07aa 0x13541ef42058b96 0x6b46378c59007e)) (q (w 0x2c5c2f58b97010a 0xf5415284e9091e 0x172c0b780b50576 0x31443d3403f840a) (w 0x1e9a0d6c33b0672 0x28ec26281370682 0x22fc35088c3035a 0x172c04286150426))) (q (q (w 0xe442c84e9091e 0x47408187bc854b 0xa942f6816d0ac2 0x316c3f18205007e) (w 0xaec1ea84e9091e 0x319201fc16f016a 0x123c62d803f0a52 0x2eca01fc16f09d2)) (q (w 0x476274848f189e 0x6b4102c4a10989 0x47c4e086a11186 0x2164274848f0b96) (w 0xc8c3de41ad8072 0xe2c3f281dd0412 0x6b43f78293000a 0x11d408e860b010a)))) (q (q (q (w 0x106c23e86511026 0x172c1ea803f0816 0x5bc24780b50576 0x28ec67489ba807f) (w 0x14ac042c3390ac2 0x10845d987ef162e 0x21ac5dd83a1081e 0x4760b7803f079e)) (q (w 0x6b624780030c95 0x8261c185eb17b1 0x316c04281ad0265 0xaec274848f0b96) (w 0xf3c4358bbb016a 0x21608e803f02de 0x1e9c35989eb1a3d 0x28ec0b6813713ea))) (q (q (w 0xcf419c83410ac2 0xd4c5dd87e30b96 0x21ac05a8b3510ea 0x13a450a8039079e) (w 0x1fbc1ce826b091e 0x6b601f816f010a 0x2c0ee82250c29 0x123c15d85cb0c96)) (q (w 0x2c5c2f5820909d2 0x47404281a9035a 0x2d42e5816f007e 0x21648787f6807f) (w 0x47620984270b29 0xf1405a82bb0ae5 0xcc2ca416f807e 0x56c46c838e8067)))))) (q (q (q (q (q (w 0x14a45d98c650632 0x2d415d85cb0066 0x13a4247803f078a 0xb242ca403382de) (w 0x31944de85290ad2 0x57c274848f0b96 0x5bc01f803302ca 0xcc51682048067)) (q (w 0x172c24784e902de 0xf141e480b50576 0xc941504033807e 0x346c1f6811d0d72) (w 0xcfc28a822d0d9e 0x219426f88170112 0x5be42e812700a2 0x18428d85331785))) (q (q (w 0x114c03284c90996 0x6b608e8427145a 0x33fc0e2823f191d 0x1df411685d9035a) (w 0x3c407a87bb0f36 0x12cc09b816f01da 0xe40ea804f0b96 0xf2442d8033016a)) (q (w 0x6b601f83c50fbe 0x2340fb850f02b1 0x1cfc5fb8d271a42 0x1a14347892f1186) (w 0x1440d686590d0e 0x75443283530c7a 0x186c05a80390bee 0xcc42e83c910b6)))) (q (q (q (w 0x6b601f83c510c2 0x1f4c24485530081 0x31cc4c880fb04ae 0x5643dd82330dba) (w 0x23419f821303ee 0x2fdc6938d21132e 0x1a1449788bb1186 0x14427186590d0e)) (q (w 0x171443085f703aa 0x217405a80390b96 0x13ac01f83c50066 0x22940a94041835a) (w 0x76c3cd41538fbe 0x232c0288153067e 0x6b42758041026e 0xe40ea885b10ba))) (q (q (w 0xfc1e283c9016a 0x8543fa40418066 0x24bc46181e7117e 0x14405486670cca) (w 0x13c07882bf1116 0x4de2e3809503aa 0x15fc0a9c803077d 0x26445708a2d0aa6)) (q (w 0x172c3d087c10dba 0xcc01f83c50792 0x2d409b82bf09d6 0x4de01c80410066) (w 0x4dc0acc2bf10f5 0xfc1e480b50072 0x250209bc0410066 0x15241f241ad8a6e))))) (q (q (q (q (w 0x2cf43738695068e 0x4b609681ac83b7 0xe4c65a84631a8d 0x237469080a903ce) (w 0x19bc32d890f1232 0x1b8436c86d70d6e 0x2540ea8d1f14b2 0x7761a980510b8e)) (q (w 0x16542db8a2d02a5 0x8fc28d84e70f9e 0x172c49482571172 0x8b400a861b0792) (w 0xfc4c883c5026e 0x34fa0a9c0330f82 0x8ec30a8613084e 0x8b42ec81530bda))) (q (q (w 0x3c407a87f90f06 0x1f0409b82bb01da 0x10401980b5057e 0x31d468241538072) (w 0x774139826d02a6 0x13c15f888b111e 0xcc0208137012a 0x54e01c85f7016a)) (q (w 0x18f4102c2bf111d 0xcc05a803902a6 0x1040ac81370082 0xfc1e480b50072) (w 0xafc01c40418066 0x1f020a9c0b5026f 0xac0198153156e 0x205a0a9c03f0082)))) (q (q (q (w 0x1e6c078820980a2 0x2d40ea88a5067e 0x172c020802b0b86 0x54c42e83c910b6) (w 0xe401f83c50066 0x10401585751a06 0x18f401540338966 0x13c2598ab702de)) (q (w 0x219401c885903aa 0x124c3dd803311b6 0x24bc0528bf6807f 0x1440ea86590d0e) (w 0x191c13786e68083 0x252430280491a3e 0x1a8435388dd13d6 0x13c05281ef17ee))) (q (q (w 0x10431e835303aa 0x1eec55b802b0093 0x218401c8859007e 0xfe01988db10ca) (w 0xcc01f89031089 0x314c04f8b82807f 0x8b448186fb13e2 0x2d6212803311b6)) (q (w 0x1e6201fc493007e 0x2adc481802b0092 0x1e743c687a50f52 0xcc46d803901e2) (w 0x103c21085948093 0x18f4508847082a7 0x10bc55b802b0092 0x3444128807b0262)))))))) (q (q (q (q (q (q (q (w 0xa5418e839100ae 0x794354870504a6 0x60c5c186190426 0x124c481838117ba) (w 0x2d0c04481d50b8a 0xcc46d849b02a6 0x2bf40bd416f8072 0x1a9c4f5816f0f0e)) (q (w 0x94c12881e500f6 0xa5430c831d0426 0x9ac6888b8300ae 0x2d0c0c18bdd0112) (w 0x7541c8849b02a6 0xe42e2849311b6 0xcc4b684d11206 0x54c681407b8702))) (q (q (w 0x20220b7c0150732 0xac3dc863d06a6 0xe0403d87c902de 0x240c02488db0b96) (w 0x1ee019896d09a2 0x1ec42388190411 0xe42fb81d51206 0x124249803311b6)) (q (w 0x8244224049807e 0xcfc01981d51206 0x1243cd80f10072 0x1a04243403f807e) (w 0x12608585e306c2 0x23419f8d0f198d 0x84c4978bf70112 0x2a2c2dc82fb0d0e)))) (q (q (q (w 0x14409380490efa 0x25b467784d1108a 0x2164432885b0c4e 0xcc46d803903aa) (w 0x36a024c03f0926 0x344414a8057063a 0x54c098818317ba 0x6dc3c0849b0722)) (q (w 0x8bc3eb85b90f7e 0x49c0468bf70d4e 0x220c3cf838100a2 0x1f64268886b1092) (w 0x75405a890312da 0x124c01988db0072 0x21ea01fc03f0092 0xcc06489030fb2))) (q (q (w 0x3c431e88088093 0x5bc1a987a10056 0x223c05a84d10702 0x240c4b6886d1096) (w 0xcc46d85cb0192 0x280c40440498092 0x15e447884b06a6 0xfc02480c910b9)) (q (w 0xcc064403f8066 0xe448187fe8093 0x1ee01f838d0066 0x114c17640b58092) (w 0xc2c3bd87990f2e 0x8bc49f87050b72 0x1aa44f4827711ba 0x2fdc0d686a10d4e))))) (q (q (q (q (w 0x213c3dc8a03024e 0xcc46d81d51096 0xfc05a8049012a 0x25f206dc63d0072) (w 0x25844e0416f809e 0x6b60df812118ee 0x191c4a486050dcd 0x2374117814f03de)) (q (w 0x13c4e086a10d4e 0x351a11dc0510c7a 0x34840b78647167a 0x13c35088c311ba) (w 0x1ce40a2858284a3 0x179411a876912f2 0x2cf4110851d1a8e 0x191c07886bf0e52))) (q (q (w 0x2540ea804f0152 0x6b402882bf06a6 0x774139826d0476 0x2e0407141458c7a) (w 0x2c44d8837d06fe 0x19ac48788dd13d6 0x13c0a286670cca 0x9b411d81ad0b8e)) (q (w 0x2c631e81dd04e6 0x6b40588251117d 0x222c0ee827304da 0x172c06d8a03057e) (w 0xcc46d85f70072 0x18f405a8049007e 0x36e01989028163 0x36c058820510a5)))) (q (q (q (w 0xcc46d80390056 0x1ec2024c049007e 0x1242e18599153e 0x236c00a85cb016a) (w 0xafc42440498066 0x10fc1db40b190f6 0x2d65f685950556 0x20b406dc103022d)) (q (w 0x32403d80b1016a 0xfc01988db0072 0xce01989030092 0x275201fc4e104c9) (w 0x7cc2cf817b0c7e 0x24fc3af886b07f6 0x2544e086a90cb6 0x9c42e083cb07a6))) (q (q (w 0x49c15d80331206 0x14340bd40498072 0x240c02486da80f7 0x1e406740498576) (w 0x279c3de8185030e 0x172c01585df0572 0x2541fd879d09da 0x84c024886d091e)) (q (w 0x21ac0bd863f0296 0xaec019827107a6 0xf2c1e888590072 0x2ed42ff40799206) (w 0x196c49f875f0726 0x279c08f81e70d52 0xfec2e084ed03aa 0x124436848f012a)))))) (q (q (q (q (q (w 0xf4442c817b0c7e 0xf2c1e9886b0072 0xaec019890304e2 0x12ac0c485f2816b) (w 0x1dfc08f81050352 0x196c24a8c211382 0x167c0f986f70cde 0x5ec2b68079016a)) (q (w 0x21b43ce8095091e 0xf4c276886b10b2 0x9c42e083cb07a2 0xe415d80331206) (w 0x167c0f940498092 0x24fc4358859016a 0x12404680f30d52 0xf441e582710b82))) (q (q (w 0x75415d890307a6 0x5ea024c0330072 0x181c31f817d009a 0x19cc32f81ff12ae) (w 0x30c00c80010c82 0x19ec3af80a912a2 0x100c354865b0cda 0x13c2e080f3043a)) (q (w 0x3c401c808d03aa 0x21543368afa80f3 0x215205ac0330092 0x33e019804900a2) (w 0x298c13587ef0c69 0x1aa44e0811f019e 0x3c403c8867016a 0xe404680490066)))) (q (q (q (w 0x45c2f187d2816b 0x1eec3be83c90f6e 0x20b2067c85b10b2 0x2ecc3d780b10fba) (w 0xdf41358d550a16 0x101c37283930b3e 0x93405480ed019e 0x19b404680490b96)) (q (w 0x197407986a9127e 0xe40ea8033016a 0x14403d884a819f 0x9ac6aa850b1766) (w 0x101c37283930b3e 0x1aa449f808d0092 0x1ee01c81d501e6 0x33c03d80511089))) (q (q (w 0xcc05a865d0092 0x2d62e589f280f7 0x1f24145873d0f81 0x16540158415074e) (w 0x2d422184390882 0x33e46d83810e32 0x2b6a071c4490f79 0x282428883f70a82)) (q (w 0x180430186250c42 0x38c01585df0c72 0x23742e0804f085e 0x1d7c067887510e2) (w 0x75407986a10cb6 0x1ec46d8039043a 0x1cf4064886c81c7 0x196c3af80cf10ea))))) (q (q (q (q (w 0xe410e81d501e6 0x12020a2c07b11b6 0x16e41f6877f0216 0x13a44d4886d05ba) (w 0x5140158b7d09a2 0x236c067887501c6 0x1c54117821d00f6 0x3cc32d875f0d4e)) (q (w 0x60a067c03903aa 0xcdc16e826b07da 0x1a9c38a808d024e 0x754079865b0ebe) (w 0xcc32e84df0072 0x21ea071c0491092 0x220a071c0e30192 0x33c43580e311b6))) (q (q (w 0x33e019865d00f6 0x33c1e783c510d5 0x1e443b40cf80f6 0x322071c0cf0066) (w 0x2ba4098410b878a 0x42c1048890828b 0x3c401c808d03aa 0xcc024807910aa)) (q (w 0x1e603d80cf01c6 0xf142e580fd1165 0xe44397407b8702 0xcc0248b2d013a) (w 0x42c03d8381078a 0x2154064880e819f 0xe401988670092 0x124407885481c7)))) (q (q (q (w 0x33c01c803310ce 0x135437180e482fb 0x6c451683b10766 0x15dc12b4185891e) (w 0x90c48682230313 0x3ec0c2855f08aa 0xcc3fe80490b96 0x15b43e584e9091e)) (q (w 0x33c071803308be 0x2ec2071c17d1776 0x95c45c8523006e 0x88c29887cb01f6) (w 0x38c4558c410aaa 0xcc06780490ffa 0x5f45dd84e9091e 0x1da067c0330f56))) (q (q (w 0x108c009407786ee 0x15ea071c2fd0eb6 0x1ec596809d0722 0x236c1c080490f52) (w 0x1b644d8417d878a 0x1e6414d84df15f2 0xe442bd809d1486 0x1242e58b2d0112)) (q (w 0x14341c083c50072 0xca463c41ad819e 0x6444d8846b0af2 0x1a1c36c86ff0e6a) (w 0x2014047898b042e 0xbdc1a984df024e 0x1ec1f687990f4a 0x12cc28681ad17ba))))))) (q (q (q (q (q (q (w 0xe041e280490072 0x18a0d6c0cf0c7e 0x1ec3e087830722 0x6b402b87a101ea) (w 0x1242e5817d0c7e 0xf1446d8381019e 0x90c2d440578216 0x102031c02b1682)) (q (w 0x2014404810b873e 0xd4c26f827510c2 0x5f62e5863f0072 0x2541fd8127007d) (w 0x143431f85c1108a 0xe4024817d007f 0xfb4044870082fb 0x20141098acd0412))) (q (q (w 0x143409387610efa 0x42c26f83530c7e 0x21843cd8805074a 0x172c31f803f04ea) (w 0x15c067803903aa 0x6b600b80030092 0xafc0eec8db10c9 0x15c0d6817b0072)) (q (w 0x18ec11b8978835b 0xee421784550056 0x7542e5859f06fa 0x191434a41f38072) (w 0x52c10b839f03e6 0xee422a802b0c76 0x7542e5859f06fa 0x16a20f9c3fb0072)))) (q (q (q (w 0xac46d824308aa 0x191c0f9839503f2 0x222c04a83fb0f82 0x12cc00b81ad10ba) (w 0xe406785c1009e 0x18ec40341ad80ae 0x11543c1802b01ea 0x20f43e0842f00a6)) (q (w 0x2543f580491096 0x21743d083fb0072 0xfc0bd4053819e 0x7ce0248039007f) (w 0x23243e983ed16ed 0x177c051842f08a6 0x18c1c48387107a 0x5f43be8acf0f76))) (q (q (w 0x201402388330426 0x15b431f850d06a6 0x1f7c27181270b82 0x77401c81f3057e) (w 0x7cc01c82bf0f36 0x33c02b81ad00a6 0x18e41687ba80a7 0x1fcc3ef809b0fd5)) (q (w 0x28e40f879a8137 0x5f661088b11961 0x1bcc61f89eb1495 0x127c23587f70862) (w 0x1adc66741ad86a6 0x222c02881ad0e12 0x13c50182050116 0xfec04a85c103aa))))) (q (q (q (q (w 0x22e31d814b042e 0x12401c803f1095 0x6b6690897c807f 0x11c23d808f042e) (w 0x14340938353100a 0x22c430885d10ca 0xe42e0804f1406 0x180a045c63b0092)) (q (w 0x48c231854b042e 0x1d7c45a8b0b0c46 0x4e40f788dd045e 0x10435086a70cb6) (w 0x17040ea820917ee 0x2b2091c63b0bbe 0x241c10088dd1292 0x85c0b082350d42))) (q (q (w 0x18ec2ef85c103aa 0x188c4c6854a815b 0x1d7c1198d211616 0x95c46188dd0e2a) (w 0x6dc35086a70cb6 0x18ec2ef82fb1a4e 0x19643568d2083bb 0x77410d839f0d2a)) (q (w 0x138c0938671015a 0x14409180910c8e 0x13c430885d015b 0x49434583928247) (w 0x1fda0eec09513d2 0x25e40f9c90f0866 0x353c69082370d5e 0x4dc44581dd02de)))) (q (q (q (w 0xfec0a5821b042e 0x26c1788123012a 0xfc2ec808b0ada 0x18ec03180a301f6) (w 0x13c259802b0bbe 0x33c2e0803303aa 0x14c02480570072 0xefc158855080a7)) (q (w 0x3ec2da8633173a 0x1f0422c824308aa 0x1e8425985750b96 0x1dbc3c6408b80a6) (w 0x3b4054804d159e 0xafc07d87ba809b 0x95c494877c8137 0x18fc28682231066))) (q (q (w 0x18cc2f888650abe 0x2d0422c824315e6 0x138c3cd809b00c6 0x22c093803f057e) (w 0x12cc029861b0aea 0x12402b80cf0072 0x88c0c486a2807f 0x123c2af84590486)) (q (w 0x12aa029c0fb09d2 0x13a42478049006e 0x88c45c8496806f 0x1da045c5550a46) (w 0x22c0d8848d0556 0x123c02480330b96 0x14c01b80fb09d2 0x1394344857880ef)))))) (q (q (q (q (q (w 0x330a045c8651516 0x26e2aa85230446 0x1df41aa808b062e 0x18ec01b850b00ee) (w 0x172c07d80530056 0x2eec29c84e908be 0x33c3cd87bb0fbe 0x79a045c03f00ae)) (q (w 0x2ecc08f850b194a 0x13940a4826b0fde 0x17040ea863f06a6 0x2eec29c84e9091e) (w 0x28e1fd8039012a 0x17fc08f8bfb0ebd 0x177c31d850b13ce 0x17040ea802b006e))) (q (q (w 0x2545dd84e9091e 0x1f22091c3fb0072 0x15d462087a900a6 0x12cc04580a30246) (w 0x2eec2478057019e 0x48c422408b807e 0x14c3dc40a38092 0x22c3ed87990146)) (q (w 0x33c02b803f1776 0x41a01fc0790092 0x16e43bd85e3081a 0x212c0938af90d0e) (w 0x15b40648a030d4a 0x21243cc817b0792 0xcc32e80490072 0xedc1978ae080af)))) (q (q (q (w 0x1f04221811714ba 0xf245308039057e 0x12405887f90212 0x22e01c809500ae) (w 0x1ac11f80771379 0x13a424785cb01ca 0x123c0298b8c80d7 0x984374405389d2)) (q (w 0x161c04d40778e4e 0xcc2e58037030a 0x14c06484e90092 0xaac1d9806a8137) (w 0x1b8c04d877718b2 0xac2ef807706fa 0x19b402687bf00a6 0x172c25986a90cb6))) (q (q (w 0x19742e081d5009e 0x123c249838d0066 0x1e7c06487e709d2 0x22c01c809500ae) (w 0x1efc07d8b5a809b 0xc5b182ab175e 0x1fbc0d485131056 0x22fc08f8213006a)) (q (w 0x172c3cf804d1382 0xe41c680490066 0xd604584e9091e 0xd4026c3c90191) (w 0x38c3a540358116 0xe0403d820b094a 0x1f9c42d879f078a 0x172c24784e9009a))))) (q (q (q (q (w 0xe443a5404d806a 0xe0403d8b2d013a 0x12442d879f078a 0x121a029c04d006a) (w 0x106412c807b1a22 0x15e1e480490702 0x11041a286cd0055 0x16c408084870efa)) (q (w 0x4245308595081a 0x29c2035c8650792 0x2a2c1f6802b068a 0x178c0b88399090a) (w 0x2194286806b087e 0x170446d896d09a2 0xe41e481270212 0x15e084805710ba))) (q (q (w 0x1e6c05a84430f19 0xd4026805300ae 0x1e401f80330cba 0x1dfc57c8bf2806b) (w 0x3c1d785b10112 0x1d6c3a38d110c3e 0x95201fc86d0832 0xfc5ee809f0706)) (q (w 0x26a443a886d0a1a 0x324243817109a2 0x10641e78adf11b6 0x21dc02480390b96) (w 0xd43ce81090066 0x211c222803f80f2 0x35a026c049006a 0x30e40c3800319a6)))) (q (q (q (w 0xacc20e81a90642 0x424024803301ba 0xfc03c80350f3a 0x13406484e9091e) (w 0x148446940538b96 0xd8c1c280371872 0x13424784e900a6 0xcc2e58109007e)) (q (w 0x1e401a879d0092 0xfe01a87bc806f 0xf5400181d1162d 0x90c0648c390fda) (w 0x123c02485cb0c6e 0xdc4358bbb09d2 0x185c37a404d806a 0xc4419e887501d2))) (q (q (w 0x1e43ce80fb0a72 0x21dc026802b0bbe 0x68442380510066 0x13a401f8c39007a) (w 0x12401b886b1776 0xf62e5848f006a 0x14e1d1876302f1 0x15a413e8d6b07aa)) (q (w 0x1f8c0a08223007a 0x13403c879d01f6 0x13a401f8c390006 0x12401b886b1776) (w 0xf62e5848f006a 0x35ac1ea822300a5 0xf4033827d0aaa 0x3ec0268c390006))))))))) (q (q (q (q (q (q (q (w 0x1f8c02485cb007e 0x13a424780790f3a 0xd401b886b1776 0x21d41b1802a807b) (w 0x12401e863f0c76 0xdc435803310ee 0x12542b8403d806a 0x18ec43a802b09d6)) (q (w 0x21ac01988770c7e 0xfa026c035006e 0xdc43585710486 0x2b201fc4eb006a) (w 0xac3de80fb05e2 0x12cc2b684eb007e 0xcc43b8039009e 0x1e43ce88710fc6))) (q (q (w 0x124423803710d6 0xfe01a803d10da 0xf443680410071 0x14e01a8049108e) (w 0x21c4029839f1009 0x21dc2868047009a 0x21d401e886d0066 0xdc4358039007e)) (q (w 0x14e0248035108e 0xffc34c823703b5 0x85c326864707e2 0x26a4402808f159a) (w 0x11c1a98871009e 0xac029886d0a1a 0x13401988770072 0xfc43a803710d6)))) (q (q (q (w 0x12401a8847007a 0x160c0ca86988057 0x1ce409582f50af2 0x1abc359892f118a) (w 0x4ac35e40538a1a 0x29c32d88c50e86 0x11c44ba87090dfe 0x67c2a7832d0656)) (q (w 0x191c39684df06a6 0x15e2868047009e 0x4ac17a81910d31 0x1cd4347865b118a) (w 0x265c02b85790e7e 0x13c259864d00a6 0x1434023804d10e2 0xcc43b802b0c36))) (q (q (w 0xd4c01e886d09be 0xdc435803f10ea 0xe40248035108e 0x4ac17a897d0272) (w 0x1cfc39a865b118a 0x11c0268871009e 0x21b401988770a1a 0x21ac01f8875007a)) (q (w 0x12401a8847006e 0x354441a402b8072 0x14e0ea804f0412 0x15e02982171a4d) (w 0x196c3af82f500a5 0xac2c1850d00ae 0x137c1a9804d10e2 0x21b401988770a1a))))) (q (q (q (q (w 0xe401f8875007a 0xd4423803710d6 0x42c402402b8092 0x11c02688710056) (w 0x21b401988770a1a 0xe401f8875007a 0xd4423803710d6 0x6dc3eb402b8092)) (q (w 0x1b7c4b08c768067 0xd627281bf0242 0x10d201bc0fb04ad 0xe241dc403d8652) (w 0x1d4c1a88206807f 0x143426989d511ce 0x11e2ef848b0a76 0xffc23084b503d9))) (q (q (w 0x122c22d816b008e 0x14ec28685df09a6 0x12601580aa808f 0x69c0e585cf0ac9) (w 0x9e0328343004e 0xea2026c5d105f1 0x14e2f5840f07d6 0xf3c20b8aa10fb1)) (q (w 0x10e2b680430576 0xe6a02bc291074d 0x19e1e4802b079a 0x1ae2e683810179) (w 0x116a03bc2f31045 0x193a03cc63d133e 0x60a03dc73f0cde 0x237c3a2408b8846)))) (q (q (q (w 0x11e31f85bd008e 0x23e0a982910305 0x1144460833912ed 0x73c38b409b8ba2) (w 0x115c684409d820a 0x23fc5f3840c813f 0x90c2248109090a 0x2ae56d88b48147)) (q (w 0x1f52056c0951545 0x115459d40b1887e 0x326015885e816b 0x173a067c1d517fd) (w 0x25f206ec7bd0892 0x782071c6030bc2 0x167c33440e58242 0x42e1ca83930bce))) (q (q (w 0x14ec08bcc7f0efd 0x21e41a2836b09b2 0x23fc2438847085e 0x21bc20a8a530902) (w 0x45a091c3cf0056 0x14ec24385b1068a 0xe208bc02b10de 0x1084118412b917e)) (q (w 0x3841d38ce70196 0x22fc3de88590fda 0x1c940ad81650cb6 0xcf45ef84b70ace) (w 0x18c463382130a72 0x95c2ec85b70912 0x6dc25884af152e 0x15b42538a2f023e)))))) (q (q (q (q (q (w 0x4f401c849509b6 0xac437887903d6 0x54c45f88588197 0x247431788d90426) (w 0x10442118594826f 0xbe422787bc8273 0x2cfc25741418ada 0x15b409c81410522)) (q (w 0x18cc22b87bc8283 0x22408f81410ac6 0x22fc0f281e310b2 0x17040158213102a) (w 0x4dc43b80f30f3a 0x7542b6887903d6 0x3ec5c241418072 0x15b412184570293))) (q (q (w 0x50412b41798056 0x1ef20a0c879092a 0x1ef20bcc87902f2 0x18fc43b4185958e) (w 0x115c1a9855d0b06 0x1ef406e85cf10d6 0x604517868f0e7e 0x21e42b68185036e)) (q (w 0xac437813d09b2 0x176425641858a16 0x2241d78b3f023e 0x22fc42c874303c6) (w 0xbd20c3c5c103aa 0x494435897d0c7e 0x8bc3af84a701ba 0xc6c0c386a70cb6)))) (q (q (q (w 0x21dc60e8035063e 0x8a4111822d031e 0x21c428581850426 0x21e42b688250fc6) (w 0xac437803903aa 0x12dc29d80ca806b 0x13cc2448875108e 0x12c425784d109de)) (q (w 0x2514015886f027a 0x32e353822f0d42 0x211c43c80510981 0x13bc279813710ea) (w 0xfb40de84b10b5a 0x183c0ea8bf710da 0x105c43581e1023e 0x37610988bf10b2))) (q (q (w 0x292c57e81fb0d39 0x27ac061899702a2 0x19ac33b88c3045e 0x14405486670cca) (w 0x9ac143884709ba 0x105c43580f101ba 0x1d3445f818f10b2 0x1f8c43882130496)) (q (w 0xfb4015886f027a 0x2fdc436879d10e6 0x37601c81d50a2e 0x13bc5ae83a10bb5) (w 0x281c52541858222 0x2a6c013418981e2 0xadc3de877f088e 0x195c00180ed01de))))) (q (q (q (q (w 0x105c20588590526 0x21d40c4886b1026 0xaec26e8051030a 0x9ac1f6802b10de) (w 0x63c6764027956a 0x8cc3fa897d10f2 0xe4c37b86b7132e 0x21bc09e882510e2)) (q (w 0x12da0c2c1250056 0x8540c241898b46 0xa1c42c812b1382 0x9ac013884706ba) (w 0x1e7443983ed0fc6 0x75428b8bf710da 0x20d2013c0dd0072 0x211c51781858c8e))) (q (q (w 0x12dc24484ad09e6 0x1d3c43a84db0a76 0x2094438811f024a 0x854015886f027a) (w 0x1acc390822f0072 0x165c26d8c068343 0x68425381e702f6 0x21b4015886f027a)) (q (w 0x8bc01c81d517ee 0x18c20d0c6b30e42 0x303c3178a6b0aba 0x1f8c43c81eb0bd2) (w 0x14ec5fc814e834f 0x5fc09941a989b6 0x6a443a874f09de 0x49402281e70b2e)))) (q (q (q (w 0xac437813d002e 0x2fdc43681a70c36 0x12a200bc03903aa 0x13bc535851f0b66) (w 0x8540d081ac8267 0x69c439882510e2 0xe40ea8bf710da 0x2c340d6417f802e)) (q (w 0x1c8431e86b70ed2 0x2a4c25b886b0e4a 0x22fc0f288590b2e 0x21d426d853b02fe) (w 0x9c0d380170266 0x21cc5fb886d01ba 0x2094438879d0a2e 0x21bc09e803903aa))) (q (q (w 0x7dc0d640278056 0x6260c4839481bb 0x1abc359890f0e42 0x21d426d853b01ba) (w 0x47c4d4874f034e 0x2544e08177002e 0x109442c812b0b8e 0xe4412887107da)) (q (w 0x8b4015886f027a 0x21ac2178100802f 0x7d42ec863d0c52 0x47c65a84ad161a) (w 0x12dc2cb81e503ce 0x1acc35b87210eda 0x17dc09e81d510e2 0x18542ee8cff017e))))))) (q (q (q (q (q (q (w 0x136c3f18c95031e 0x21b409988750a76 0xe430c850b0042 0x23d443c802b10de) (w 0x18f44194177845a 0x7145fa877f10d6 0x8d43de80fb0fea 0x1f8c43889970466)) (q (w 0x142c47a8879104a 0x21620d0c22d0c32 0x5dc04480951022 0x21d458b84db0342) (w 0x21b40998c950a52 0x185428585eb0042 0xe43f180170c32 0x8b4015886f027a))) (q (q (w 0x6844cd8a4a802f 0x2a845b8805110ea 0x21ac1e886db192a 0x30941d48b1710da) (w 0x142c2da85eb0042 0x36044f8842514b6 0x22404a851710b2 0x21bc09e80390fc6)) (q (w 0x21aa099c26b0056 0x2a4c02881779496 0x168c1cb88590db6 0x136c29d84b70b2e) (w 0x128c2d588750bb6 0x21bc30c86151542 0x1abc487826b0056 0x6c6359872113d6)))) (q (q (q (w 0x10940dec39310b1 0x8b40d381b107da 0x9ac015886f027a 0x746357890f0266) (w 0x9c09e81b1034d 0x4cc375886d03a2 0x21bc135803903aa 0x6c6357892f0056)) (q (w 0x14ec43c81eb136d 0x7942cb84b70a72 0x136c0d882130496 0x1c840138aa110ea) (w 0x1abc35981d1125e 0x4cc375886d027a 0x21bc135803903aa 0xc6c2ca41b18056))) (q (q (w 0x23642f482470fda 0x6b20e8c87903d6 0x5340a781bf008a 0x784353822f03b7) (w 0x1d340e882350fea 0x20943f188710426 0x6c43de89970466 0x2a8443a84db027a)) (q (w 0x75409986eb10da 0xac437826b0072 0x168c32a86da83a3 0x251411784b7094e) (w 0x4f40f086a10d4e 0x1a1c2cb83dc83bb 0x374022814f0352 0x6843ce81dd0432))))) (q (q (q (q (w 0x17b40b685db162e 0x14ac25185ab0bd6 0x185429d82350fea 0x74455a81a70c32) (w 0x21c4550887509b6 0x1bac43688250fc6 0x6c44cb826b0266 0x21bc09e803903aa)) (q (w 0x109442c40dd8056 0x68601c89c1004e 0x129c42382870379 0x1a9c354822f127e) (w 0x4cc375886d0342 0x21bc01c81d504d6 0x4ce06e83ed0056 0x2c5a0d0c2350fe9))) (q (q (w 0x21e40f587ed0c5e 0x37418c81330342 0x6c44cb82330f7a 0x4f401c882510e2) (w 0x4da06ec02b10de 0x2d9c66985290196 0x30bc05d85bb000a 0x8c0d980e1041a)) (q (w 0x94c116874d044a 0x26dc3f68b170ff6 0x1f8c24a87bd0c5e 0x7ac06e802b0072) (w 0x5fa002c8790bd2 0x165c0f280cb8426 0x21d426d853b096e 0x1e7428b802710c6)))) (q (q (q (w 0x24bc390886d002e 0x75435786b304f6 0xac437813d0072 0x782013c00501ba) (w 0x5c3ce85170196 0x265c11a87f501ba 0x9c4128871000a 0xac437813d0072)) (q (w 0x5ec26d81da802f 0x5c353822f094e 0x9c4cb82350fea 0xe44128871000a) (w 0x16015886f027a 0x21ac1fd863f03d1 0x21e461e80b710b2 0x13cc4be81f5046a))) (q (q (w 0x6ec05380450efe 0x53c2dc886d037e 0x5ec26d8167029a 0x209443884a7108e) (w 0x1c54117800510ee 0x230c3de89970d4e 0x21bc09e80390d42 0x18fc08540178056)) (q (w 0x310c36d886b07f6 0x144053884701ce 0x2541fd8392804f 0x39c62186db10d6) (w 0x3da05bc8470bce 0x31606286030c7e 0x31420383fb01ed 0x48c0bb40c58152)))))) (q (q (q (q (q (w 0x32e181885904fe 0x7ec06580950189 0x19b44f581f503fa 0x1904364867f0cf6) (w 0x484323866100b2 0x27c58b8303016e 0x5440e0877f01fe 0x170432d875f004e)) (q (w 0x1fb426d86a7045e 0x7ac43c87bd0466 0x21c441289970342 0x5c4d48127024a) (w 0x21bc09e86a11186 0x21dc354893f0056 0x54441a8039000a 0x21dc2e084db004e))) (q (q (w 0x24fc353822f000a 0x26a432d875f0d52 0x7ac0928647024e 0x4f44cb80170342) (w 0x1a84461802b10de 0x9e43888250072 0x6dc2c983130961 0x14458b81510a42)) (q (w 0x5ec2778c0d09ba 0x7ac3f6802710ea 0x47c4d481a110f2 0x265c11987bd002e) (w 0x1a8435388c3045e 0x4f401c882510e2 0x2c5a00bc02b10de 0x1fb460685591452)))) (q (q (q (w 0x1a5440a823510f2 0x21c4119819304ae 0x3cc3ce80fb0dbe 0x7540028877002e) (w 0x21aa013c1b70072 0x181c42c846715be 0x95c10988bf0c02 0x148c25b88b90b3a)) (q (w 0x16442c985390a16 0x170409e87e3068a 0xac437817b09ba 0x5c079879d01f6) (w 0xe40ea800510ee 0x1abc462887509de 0x181a05bc6b30e42 0x84c2f081d907b2))) (q (q (w 0x65412b86950a9a 0x122429184b71172 0xc3414e84ad0962 0x2dc1668af504d6) (w 0x1acc46289eb0e42 0x1cb40138c5d0d5e 0x49432386710e52 0x20943f18871023e)) (q (w 0x137436f85c1027a 0x5ec028802b10de 0x3cc3ce87bd01f6 0x7540028877002e) (w 0x21d427784930072 0x251409f4027836e 0x79c34280911186 0x21c40138161094e))))) (q (q (q (q (w 0x5c36f85c1104a 0xe4002887703aa 0xac437817b09ba 0x6641aa806e804f) (w 0x2c944be886b0efe 0x84c04880a515be 0x27040f181e710b2 0x1704412887102c2)) (q (w 0x21dc0ea80170dbe 0x198c3de8875000a 0x230c4cb82330d1a 0x137402881510d0a) (w 0xac437813d02f6 0xa44258406f8072 0x2c5c224852107aa 0x21e43f68c0d0d82))) (q (q (w 0x8cc037811f0342 0x54434288c3132e 0x1f8c438827d004e 0x3cc3ce813d104a) (w 0x7540028877002e 0x21bc26e82bb0072 0x1ef40bd80510056 0x79a013c87509de)) (q (w 0x34840d082350ca6 0x1be09e81d5132e 0x794303864310b1 0x95c2858213117e) (w 0x54408f81b70956 0x1acc462822f094e 0x43c2ef806f0d5e 0x16bc2e485d703d6)))) (q (w 0x21c427780270b5a 0x170409e88250fc6 0x21bc26e88750dbe 0x3ec0bd80510056) (w 0x5c079879d0f7a 0xe40ea800510ee 0x4f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,26911195140),(2,2072790),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1966243),(11,2531542),(13,38387674885820569786744885),(16,59380540940341),(17,9408979023553701060770),(19,15369683056),(21,231),(23,76472860107361394691244233),(25,10921269684300335718408),(26,586852797520370313630623604809),(27,855787295105867933),(28,52),(30,32040076422541273087926338),(31,1108007568621101203),(32,454903698095915041),(33,139104395993301),(35,21104030014092485154350856367713615938),(36,15571026022),(37,123708481216584),(38,9408920467961177399511),(39,67),(41,5131999341297973902823682334802054),(43,69219120722233432773116110),(48,549698878387692532640177594510),(49,1026937276696084533),(51,8302034750498370289824),(53,1013428127954231497),(55,6288309586583892520500752451805228),(56,7637744766371566289032),(58,564565947767651439914572292244),(59,1139542662422692059),(60,314474553079777631738687881296),(61,15091098527291056603168),(62,4462669911486872350414054800662668),(63,7748766872353378643851472991404102),(65,139104060407969),(66,1032477055523900095038558380052),(67,72543740499637508886487197),(69,968391031631937693),(71,76473413559224851750363342),(73,841834289473951532704093274180),(75,11363649242107862032389),(77,9408979007059281985743),(78,8892267504960976068744),(79,9408771827179080376465),(81,9408920465211995185309),(85,519972726879302067539588963019115050057772),(86,56497869182782076109142275158939443232),(88,8892344074404938571983),(90,77078097884002594227241119),(92,139649050722388),(94,9076811512392852299977),(100,14227914836),(102,316950432567971507787887018013),(103,11363716813695129919517),(104,80273342496881),(105,9408947495057036632279),(106,341682879392931493082508744000323540123788),(108,463926292661051412),(109,1013428677844246687),(111,140203907653848),(113,517250467903347457703797593394234704363524),(114,1387141674136084500),(115,135255299915977),(121,1387177408264028189),(126,1108004270019068111),(128,1013431976714764445),(131,72543851202621599487598737),(133,517285692506105272728701506447210312794116),(134,51177630859696522518938014279056654340),(135,628946386297930165078958817439),(136,9335137994715539505340),(137,9335065929974206136480),(138,126457260597391),(139,2509133319211082358722305033841158864958718046),(140,16913277052),(141,1013430327111753888),(142,1139542661952815261),(148,13134550210374361849861),(149,20670226492),(150,257522056684557133011377881093),(151,218271849291808),(152,14899929301),(154,15302172804),(156,1080985420899664029),(160,762642399272724165306161807473),(161,3837377684774584754196),(162,1135025317892571260),(164,77077876473537963310178461),(165,4722929486155085217845),(169,1139542661952872654),(172,8412724156710349512757),(174,1391668916484743172),(176,11363757363134139375652),(180,1139543212245262498),(181,115457138711704185628008527),(182,102266259734690),(183,477413449425846276),(184,1013430876934627488),(185,7708157487304587255853132758491209),(186,4685995473858565283893),(188,963884130247884913),(189,917576),(190,4722875442960026206225),(193,120960709206212),(194,4169441578506636369924),(195,762640283320498457371101069365),(196,59489849117875565292023822768329244692),(197,1148549860872085616),(200,10920940921527537672239),(203,13208337187768711503919),(206,1337638915230441525),(209,174245343525695838983214428212186218528788),(212,38387564200849774894940168),(213,111225898343048036049805360),(214,767561211662715548004979671044),(215,118211794739221),(220,1783483730447704081),(226,76472675513805021669228689),(228,72845455265533977341075596),(240,1387141674136010772),(245,2023550),(248,3991987215781190081523141789265487285484634156),(249,69288585433542532864779038615245758484),(255,18925707291),(257,9408979023552426246306),(258,8855464037673981255733),(260,3726571094802541314068),(263,72845897996400045136781460),(264,15369691337),(271,316951037953331121976131436582),(273,103915527094429),(275,9335137989765186732189),(279,3481897),(284,1765480327390117934),(286,140200551743650),(288,14093889002891698135102),(290,9408839379524223492253),(292,277331515939669825596911108140),(294,4611924736697375531016),(302,1062977070777794597),(303,3911092595229719101444),(305,887298196832829572),(307,990909030104375492),(308,124804368744580),(318,135256105328856),(319,11953940565911115702276),(322,1932106369059070022),(324,1031445275377049801),(326,76472528052456166236668017),(327,1044961022799544452),(328,1031444175731146949),(329,954875284611965060),(330,1026932878649892996),(331,1026937276696404100),(332,14020102025498287898684),(335,179225630408775),(339,1333122666856742933),(342,15571017929),(343,1080981019094589574),(346,1035941177416278150),(351,55531042054197),(354,609134811717862121814629720211),(355,7379269648765816537155),(357,1477237857751474244),(361,1108005919353659551),(363,495452590638014512),(364,76775681939149551442723022),(367,138003206561990),(368,140202162692303),(369,9335115471769868886214),(370,8560262142083443753095),(378,14020102025498287628341),(383,8707908163813707710629),(384,8043748803320638677191),(387,1134986279256858657),(401,932349587209052314),(409,1148536666665394383),(410,118211795779732),(428,4665511348960989360555359397478559),(431,8892357587952733921380),(434,8855450585157538005193),(435,9298194966422462890037),(440,77078356133924276428005582),(441,56631627522101),(442,954848891298914397),(444,163279624372232),(445,32040334654437557904400453),(457,1531274456545656852),(463,4612163433526550913028),(470,2576175538225075449395465035399212),(475,122060287959238),(478,9408812373322373521543),(491,56631627333685),(497,9298167940976609992911),(499,1040455223679312073),(527,9408979014206107541666),(533,8265145769249046364316),(534,5111763974927156791759565879345288),(539,7261711771709979369254528056352851),(556,140204511518879),(557,14093884498193834369118),(577,4237315833064344092732280400734514098184077358),(584,9335137996365948010660),(587,1085471976418680977),(588,1148557009375387855),(590,111225898279995991730552877),(591,106390195064580722184020041),(595,162734633721892),(605,34156213151733583119433766),(606,10470203527),(607,127558718431395),(608,314470925711973424698256162824),(609,6896781871368195558404906249592852),(614,196819964190821),(615,106691983662512022409879581),(636,8449599696438547423365),(640,1720445434923409502),(641,13208422760010325221414),(642,770037394747716157782482468902),(643,954875284611965065),(644,986407079945412756),(662,9408965509455546138830),(663,139102986543277),(666,1135039063399170220),(685,572018732240248885),(691,1080995317645164718),(693,1144045712428351662),(695,581026481250803765),(701,131951194325124),(708,9408947495606993428642),(714,131956026753228),(716,1148553159608303831),(717,115759370103550851404333136),(732,1333127619088252945),(745,576529477484847133),(753,1013428677844263057),(755,450401749011308548),(762,1013428677844271263),(772,1589821251701178373),(774,1481734860644581396),(787,139103322202327),(790,77078097884002593556127901),(793,140203706269886),(800,26105888772),(802,38690238463176296609759277),(803,26642759684),(806,27179630596),(811,3394583752916426981384),(813,3547445),(814,16912449632),(820,114852675792889672658165829),(822,3514649),(823,3547417),(830,3547421),(833,9335101965918990434517),(839,3547433),(840,1769972931565568044),(841,9298113844446847803421),(842,1783483730447679532),(843,9371792762942964875280),(844,1819512527466643500),(845,15385052987364913676341),(849,1148555905367113890),(853,115154169283443240294711316),(854,2548009),(856,3137847),(859,3547447),(861,122408425186410819356295234),(862,4649056922774018572332),(864,77078097884006441846825117),(865,111230030418220847813369929),(866,103364830945329),(867,3252549),(869,3252551),(872,218259904036963),(873,10805813344),(874,9408807865323961450655),(877,14563311688),(878,139104395829405),(879,1387177408264028205),(885,3800484180133484576788),(887,9372080965826292457557),(888,38690238328064459967733780),(892,1148557009174143191),(899,1026900988382969956),(901,900800198816596040),(902,954843394345042004),(903,135256105197769),(904,1085498367650693201),(906,3481957),(909,3449191),(911,106390195055573521922596896),(912,3481959),(917,2271899778577775274351287710793772),(923,12101532530700077006853),(924,3481969),(925,138546787295253),(928,15237560107816880586802),(929,1387177408733814804),(930,14020097521898996146268),(931,117657543164036),(932,1035908187637710950),(934,139100905914530),(936,8892344072205713907872),(938,2596428236965737314757292803620896),(939,9335137989218249908424),(941,990910679572783251),(942,132506520920279),(951,88521356574736),(953,309519165997544756919897989124),(954,1139543210634485821),(956,126039851738175487900819476),(964,66498890031621679220834417),(967,7707625167042290613441294739210269),(968,15237587135462965567582),(969,132506252402889),(985,77077323035183658147897504),(987,1108009218089877719),(995,10920963441173062778888),(1000,1013431976446238880),(1001,981901280825409620),(1002,8892344075504718643407),(1012,1612358493171146853),(1018,93696436970546331543576613),(1019,841834289473951532704093249556),(1020,8412616103304641290268),(1021,140204712763580),(1025,8412719718539650654308),(1027,38689205319407380650524692),(1028,40878142403238242073681836510768865312),(1029,13208377720715449483311),(1031,9298185902040080261173),(1032,9335043410326197608596),(1037,1144052852475175009),(1050,1783487581959700529),(1053,2353026940507877404982411127980052),(1055,93394057986749173678776356),(1064,1013431422797447196),(1081,1387137825308385300),(1090,1646704),(1094,1612349146718330950),(1099,49183707736392219377824810791376027664),(1108,11364333897556675043381),(1114,14093889002893778599998),(1115,69219231389185426411004063),(1116,105014904504479),(1118,11363716813695129919538),(1119,169330495422517),(1121,3383607),(1122,3416445),(1126,6287861445940965769255144198021124),(1128,14093884498193834369086),(1131,463926291654541365),(1132,140204713017564),(1134,3383679),(1136,123709488226505),(1138,9335079440223869403293),(1139,21270183535851543029125133690326450256),(1142,8744711522236567945300),(1147,2531613),(1149,3137889),(1155,3449141),(1157,169881459212341),(1159,3416405),(1160,2596435660676447550407540109606932),(1161,19275672069133640936976286897315938316),(1162,3449173),(1163,19275672131039408277628379748389519372),(1165,1139528917520589001),(1168,12986944727088527310875),(1171,262470492037476332793191841836),(1172,102266460979345),(1173,626464154635858883736722636808),(1175,3416373),(1177,2793781),(1180,841831266974935055394060533764),(1182,9076770979996205916295),(1183,3514709),(1185,139102985756733),(1186,3383655),(1187,4722929494952386535477),(1194,3121461),(1195,38690238463179045388828701),(1196,307042076661112988414421516332),(1197,93394242494730004807254076),(1198,2596457951153752716569418014162964),(1200,2531625),(1207,3449161),(1208,2892105),(1212,38690312250153691563573286),(1214,3911007013090755969028),(1217,1661885440325894180),(1219,2596457951153752739105010149195808),(1220,1387172460931489828),(1224,1139531116677685405),(1226,16174997705),(1227,170428463489062),(1228,999903581552361505),(1232,2596457951153752739106110466129952),(1235,12544222866021097578525),(1236,125358687297573),(1238,4280108551392136036360),(1240,1477242806694649926),(1242,1333121019938250790),(1248,169330495365156),(1250,1661885440325894152),(1251,15571017941),(1252,1387155418031472676),(1262,38689205310393581574455304),(1265,8043748802220925706402),(1267,38552257109160264985263072618692124692),(1269,3481929),(1270,1139506924200648861),(1272,139104060350621),(1275,32040334546336321494114308),(1279,316950433490412300864011780116),(1280,124524082349799007863873556),(1284,114852675792889672456642605),(1288,900799097895395409),(1291,316951037953344634974104174639),(1293,9408947495607328972962),(1295,972895731307806868),(1301,4169292949821986177044),(1303,1333127617007976486),(1304,13208364209916567248966),(1305,115457138711704186299146334),(1307,314474553079809160784370073648),(1308,3137895),(1310,12581147876616525348872),(1312,1139536614571745468),(1314,13422952457),(1317,99136086640987943144554504),(1319,2596428236965737314760591606677542),(1322,9335065929974206242976),(1325,139104999874717),(1327,8892344072205848141984),(1328,8302021240249377882269),(1331,139104999932065),(1334,8855473099851636269140),(1335,855771900802089055),(1339,1148541614534877382),(1342,15348186522466875359270),(1343,940873120095352198416231268381),(1345,138003609223383),(1349,1080980468465827889),(1350,1080973871395962929),(1353,1139536614907355324),(1356,9335115476717939490980),(1362,123314344747336099095494722),(1363,1950115817484320776),(1364,1603338098971279413),(1365,3023129),(1369,626470203840285489743847989396),(1370,139101979844796),(1371,140204712845471),(1372,1612345848116297798),(1379,1148521270884950173),(1381,106390195001530326931054624),(1383,10805813264),(1386,14020102025498824892508),(1387,114852675792886372512530491),(1388,9408965508355497582782),(1389,314468809833471633322033012780),(1390,1108007568553976009),(1391,135255501316309),(1392,1026940575633997924),(1396,1135029716073300092),(1397,170437120507942),(1402,1477237857751474246),(1407,4103511361706824297865518482581042586588905538),(1408,1914087019458641928),(1411,118761684983879),(1417,1080952431926181916),(1418,10805313564),(1426,1085471976418697361),(1430,68916741670855888258367620),(1436,123151745458197),(1438,119688342092277903713206338),(1440,1004420928631717972),(1441,120960709206164),(1448,1108007568553951303),(1449,38689205319400780829196296),(1455,74356907868128919269482655),(1459,15436906723),(1464,131956832010345),(1465,106390158108042179981680672),(1466,14093889002893778731102),(1468,1148557009375371469),(1473,1067478469435760772),(1476,1531279404817883141),(1477,13208945174268498165798),(1479,12987084341976450539537),(1480,1013428127551529120),(1482,2576175539736601708340871393149008),(1483,1139548160853319900),(1485,114852565071885135562563644),(1486,1148539962515521695),(1488,911162558709718157058575302673),(1489,609136020532996765652469997702),(1490,111225898279995991260733488),(1495,1008926177124515936),(1499,1108004270019092678),(1500,140204712829085),(1504,2596462902913799249707862003007568),(1505,139104060465309),(1514,8892344075504382976160),(1518,990910679573217413),(1519,131957436235919),(1520,4722938507099443208239),(1522,1531277205324726301),(1525,106390084321065885143474208),(1526,1139534415481471191),(1527,131948912222229),(1531,1387164214124494868),(1534,8302007724501015724191),(1538,139104060407965),(1546,1035913683048079393),(1547,116558701961237),(1550,1135039063399170237),(1551,1139528917520195732),(1552,153938137612305),(1555,15571026135),(1556,1031442526463664276),(1557,89767464981836323879518256),(1562,115460643597584540124455015),(1569,135255299989705),(1570,131957302001805),(1573,2941237),(1581,9335097462319832858797),(1582,170431215026229),(1583,309519165997544756919495245870),(1587,140204511707326),(1592,279808000370424893023302664236),(1594,38387305919409498479935492),(1598,1139543211641258146),(1600,9371648620262064889941),(1601,911162558709700142109169156143),(1604,115457138711704186298810415),(1606,8892186430823780860064),(1608,1144042406913278024),(1610,9335083946569658286237),(1614,115457138711704182876135463),(1615,9298239987020003795016),(1616,9298240000214143328352),(1619,1112516666678870180),(1621,111228886940776205038501992),(1622,2535563671855448907461402672087084),(1627,37480611401557445557133340),(1630,4685936921014887161876),(1631,140204712886429),(1636,12581165904211053289492),(1641,12684927108),(1648,1139548159376588957),(1649,11363716796102272516101),(1653,1062977070778040497),(1656,1139548160047816861),(1666,38689795628729637749915668),(1667,76473450412165205803139229),(1672,1026935627428962436),(1673,11363716799951167463444),(1680,170432825565231),(1682,626466576952128180762808254664),(1686,238057086050357),(1687,15237474531174938746924),(1690,8486403073003550941265),(1693,1607818055877165076),(1694,140203907473567),(1696,1044961022799651021),(1698,9371981942711529603125),(1701,140203303641303),(1702,841892318282227916377462054932),(1709,139104395952301),(1710,4169292944324025286673),(1717,1085493419445878916),(1719,1148557007630540963),(1720,4722929494952251924509),(1725,563012082741321781),(1726,4686036006804967432286),(1727,4739082599864947057399286453351520889509347394),(1728,139101979844765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569906 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26d40b08d2f0d09 0x170409e886d1352 0x5ec01381d50dbe 0x21dc00b802b10de) (w 0x61a013c039000a 0x6ec13580e307da 0x129c0a88a4b03be 0x1acc462822f13d6)) (q (w 0x4f441288710d5e 0x136c0ea86df0b82 0x18fc028802b10de 0x2e2c63340b78122) (w 0x2a9c2d984890e4a 0xd40a081b719d6 0x8cc3de887901f6 0x21c405b899700de))) (q (q (w 0x1b7c2e0813d104a 0x21dc00b80f30f3a 0x136c01c81d5000a 0x144015886f004e) (w 0x28bc29f8c2a806b 0x31626d88350d2a 0x79c10b81250c8e 0xd4c01a80cb8e86)) (q (w 0x1b6c1e7886b0c7e 0x4f441288710bb2 0x1b7c2e0802b10de 0x1443b81d5002e) (w 0xd61c680270072 0x4f406540dd81ce 0x18fc0ea86df0b82 0x1bc0bc40cb86a6)))) (q (q (q (w 0x106443580cb016e 0x21bc41288710272 0x15b436f85c10056 0x5c079879d004e) (w 0xe40ea800510ee 0x1bc0bc829081c3 0x22405b8509075e 0x21bc41288710196)) (q (w 0x1e7436f85c10056 0x1443b801701e6 0xd4013803903aa 0x45c00740b781c2) (w 0x28c0b8842f10f2 0x2dc4358101087a 0x3843ad84f90e8e 0x1ef407d80dd108e))) (q (q (w 0x5c079879d006a 0xe40ea800510ee 0x21bc01384db0ada 0x17ec06240358056) (w 0x3dc39f83570afa 0x14fc5178a2b0d1e 0x32c0b7867f106a 0x1b7c079813d0c8e)) (q (w 0x85c04a84db03aa 0x42a051c9c1024a 0x2de357890f118a 0x159c0e586a318cd) (w 0x1af404f8ac7031e 0x2b3c11987bd10f2 0x5f44cb806f0efe 0x21ac31f83fb016e))))) (q (q (q (q (w 0x49405188471886 0x4ac04a89c10426 0x1f8c438803510b2 0xac437813d104a) (w 0x3cc3ce86df0b82 0x7540028877002e 0x124c013856d0072 0xfec08f89e6806b)) (q (w 0x338a04fc0951382 0x7ac01a40a38122 0xb5c461886d00de 0x1a540a7853f0d0a) (w 0x21c432380a7106a 0x136c36f813d104a 0x28c015886f004e 0x21dc2e081e702c2))) (q (q (w 0xe40ea8017000a 0x604119803680df 0x307429a821f0f7a 0x177c31c853b0636) (w 0x17540f58ca70956 0x47c4d480350b5a 0x9c2b684db00de 0x21dc00b80f30f3a)) (q (w 0xe40ea813d000a 0x6b2002c02b10de 0x4940908997046a 0x230c11784a7002f) (w 0x255a013c6a10d4e 0xce453b40358bbe 0xde37c83c706e2 0x132037c35b06c9)))) (q (q (q (w 0x12145ea806f07ce 0xe0402b404d8882 0xe0413340b78782 0xc041dd40c58502) (w 0x17341e380bd0f6e 0x165205ec0c50702 0x2f420a840900d6 0x2d04360406b8f26)) (q (w 0x2f63dd87df10d2 0x3162df821d14fd 0x1fda065c4410f65 0x243c6a640dd853a) (w 0x1f1a070c5c7125e 0x2e6c1ca40e38242 0x1aa432d893f0ebe 0x87c390850281ef))) (q (q (w 0x42e09e8c5d0d66 0x4942d2880b0219 0x4360f081e50242 0xd208bc1bb1905) (w 0x26c04740358c76 0x48e2e482028137 0x168410988bd0071 0x15e2095c6210c32)) (q (w 0xf243db41338692 0x65c0f841378b9a 0x167c61a8436827f 0x13cc6a541418a76) (w 0x16d423b83b4829b 0x53e30986190b56 0x5863e180210f81 0x12626884db0091)))))) (q (q (q (q (q (w 0x14a401581610071 0x36e28583c701b6 0xbe1e38bed005d 0x53a06dc0db11c2) (w 0xf1c1518b9104a6 0x20c52a414f81b6 0x36c0a7802f0836 0x1dc2017c005078e)) (q (w 0x49c3bc86870b72 0x5c41298a9281b7 0x16d4533414f882e 0xbbc017814f1a4a) (w 0x53e1e7841702e2 0x1eec119810317f9 0x28bc34288c318ba 0x58609e88651516))) (q (q (w 0x10fc2fa832f076d 0x214424041678792 0x70451580ed01de 0x2540b387710f92) (w 0xf242f1843f02c2 0x5c4e040ef827a 0x1a1449788c302c3 0x213c54681510d0e)) (q (w 0x4f4077884510ae 0x545b88a45083e 0x13c1e4875d0bc6 0x12cc0a7802f0bee) (w 0x59c3e040ef800a 0x1f0a077c0ef10da 0x3bc015886f02ce 0x21141b9884c81df)))) (q (q (q (w 0x8cc5fe41678056 0x40c42c83d70792 0x59c15f80c90f76 0x3be0a7802f01de) (w 0xda41af82bf0fa5 0x1f4c15f8ae0829f 0x20c243416781de 0x53c0b3841b0a4a)) (q (w 0xf24313875d0086 0x15b4077800502f6 0x94c52084f68087 0x106c01585cd0bb6) (w 0x20e021802f0792 0x3bc04181370b29 0xad417140838086 0xc4c54c8cd30006))) (q (q (w 0x106c0898529090e 0x189c2ed859509ee 0xbc01585cd0792 0x14041804301de) (w 0x5041ca40038072 0x237464e8996805f 0x287a021c2371186 0x137408640298052)) (q (w 0xdd434987aa8107 0x21941fe87a881df 0x1441bc84a6821b 0x30845558ba08227) (w 0x166c311414f8382 0x21141fe879882cf 0x116c51c888c82ef 0x3120bcc53b09b6))))) (q (q (q (q (w 0xa62062c5df0c72 0x2eba0bfc21d0806 0x278a0c0c453089a 0xaa41c0891b00a6) (w 0x61e0e6818c80a7 0x23420c6c23d04ad 0x237417a8a09027e 0x1cd439988c5128a)) (q (w 0x2e542bc83ff07e2 0x177c2e0850d0916 0x136429d83530c72 0x14441ff8b94827f) (w 0x112c2288594832b 0xaec068817a832f 0x1bac05389ac8333 0xe42de812703aa))) (q (q (w 0x13bc2bd40a78e0e 0x6660cc82968343 0xac3a4826b014d 0x163c3438032814f) (w 0xe42b5869b00a2 0x2e0c55a82ef0426 0x35bc38582951a22 0x15ec05387fd132a)) (q (w 0xac383816304d6 0x135c3a3819904c6 0xce383802b0e92 0x1d1a053c8850525) (w 0xcc2bd84ef138e 0x15ec27784bf014e 0xce019826301a2 0x1ba053c4251021)))) (q (q (q (w 0x110c0c0406f86de 0x34e2e880d281a3 0x2720b1c5d10b31 0xf1c026409d86da) (w 0x606015852c809b 0x202a0c8c4e30321 0xf14146419989b6 0x33e2e380ce834f)) (q (w 0x2d2033c06b00cd 0x13ec12440b58ba2 0x45e26d8116835b 0x133a040c0810589) (w 0x13ec39541b18b8e 0x18607d8060837b 0x6a0b9c5bf02e5 0x16f40d1401b89ae))) (q (q (w 0x35606a80d68347 0x2aa056c5c70159 0x9a414740ab8a02 0xdcc38381a10066) (w 0x35c015874881af 0x35c4e3870c81af 0x4f402081128343 0x49c0d084f50e16)) (q (w 0x1d240448d6b0e0e 0xcc2bd802b066a 0xce06b870d04d2 0x179a06bc0390e8e) (w 0xba449089390582 0x60008673015e 0x554236834d00b1 0xc3c12f8001167a))))))) (q (q (q (q (q (q (w 0x1aa449f8be5134e 0x190432388bf0cbe 0x6c407086670152 0x23dc45f4001812a) (w 0x604a8001018e 0x6448985a7122d 0x662e3801d003e 0x19e448a89070985)) (q (w 0x2a400c80010186 0x2542e380e10cce 0x19d44618d208003 0x2cf42a486288033) (w 0x1db45f2830f015a 0x348435786b7121e 0x85410c8695046e 0x265c0cd8628803b))) (q (q (w 0x1bdc37686b711ba 0xba417383db015a 0x6400e80c1015e 0x1a5411b8671012a) (w 0x11b200cc2150432 0x198459e805900da 0x11b430e8472803b 0x1bfc060801d0612)) (q (w 0xe5437b890f0cfa 0x2a400c859f03fe 0x19c410c80950b8e 0x230c46681e68033) (w 0x643338665125e 0x2542e381d50c8e 0x338200cc219042a 0x2e2200ec5eb045a)))) (q (q (q (w 0x7e0ea80971266 0x6607880190001 0x168c41d401f803e 0x171c66483950b4e) (w 0x1c8c03f4059824e 0x2406b406d8ed6 0x4dc004c013001e 0x3e1e487d114be)) (q (w 0x4ca009c3c90161 0x2adc32e407f8a7a 0x8428680978f7e 0x5ec01c80e710f6) (w 0xaec015887d0b92 0x2be46b887a815b 0xe41d3826b0522 0xb8414d8baf0846))) (q (q (w 0x58c43e85c9176e 0x50a058c3810056 0x8443e40c18916 0xe0404d40c38056) (w 0x16945758ad88137 0x25144468ab90a72 0x2eda063c13d1186 0xf444641339746)) (q (w 0x21fc41489450f22 0x141201ec4db0a76 0x17f400b8579064e 0x282445f89c9195a) (w 0xf43a986a10e66 0x21fc414840507ea 0x177c5f081d5027a 0x136c29d810b046a))))) (q (q (q (q (w 0xeec14d8178807b 0xe042e68131085e 0x23740a087408287 0xa2c0454141928a) (w 0x3cc3df879f01a2 0x1db432d808b83aa 0x4ce1c0813282ab 0xa201dc03b176d)) (q (w 0x1a4411c4029805a 0x5e610b8d12805b 0x18b2011c5d10045 0xc406a419b8ba2) (w 0x1094053851f1706 0x1eb452d822d13e2 0x44a053c089011a 0x35644d88670e76))) (q (q (w 0x33a089c80f10cd 0x1d4400441a1843a 0x46e1e08a5f0236 0x18c20d8c6c3109d) (w 0x220e0c5d11506 0x11540e041cb8a4a 0x33c400441d18486 0x542f4841f01a6)) (q (w 0x7661b4800881a7 0x2adc3e080d30f19 0x6141cf8a2e81a7 0x32c0044185809e) (w 0x75436f40cb8fa2 0x77610b8ad683b7 0x246c0cb80530769 0xf0c00a83810ba2)))) (q (q (q (w 0x1c00680d6802b 0x45407440078022 0x3ac00580ba801b 0x31a005c115056a) (w 0x21a2008c5d116a2 0xafc3c140539902 0x2405983228177 0x8b44c886dd191a)) (q (w 0x79a059c00701f6 0x20c2063c1e5196e 0x237409540d7858e 0x1c2437e850b0cb6) (w 0x10cc1a584710eaa 0x9e409640eb8a76 0x4ae6a08008822b 0x134c42b82891125))) (q (q (w 0x72a096c89d09b2 0x126446c81230896 0x2d9c04041cb800e 0x246c14480818012) (w 0x12f4050813301fa 0x34ec55441df8702 0x37c0cb41e1824e 0x78e22988b681bf)) (q (w 0x7a643381cb10d1 0x2e5c2d982ff0921 0x2d0c5ee81de83d7 0x17340158381078a) (w 0x13bc28f81ea83bf 0x2243ba81e083d7 0x2d0c5ee826b052a 0x26541c08183078a)))))) (q (q (q (q (q (w 0x1c113815b03d6 0x76609b81d883c3 0x11fc1998a830301 0x7ac0ac41818882) (w 0x7242b5858a83db 0x3e41b6805f0a42 0x6061e4818080bf 0x3f414482810101)) (q (w 0x2f7425e80a10266 0xe040c183c51686 0x316a040c5cd0056 0x21ec30884ef0b66) (w 0x21240f682bf0a4e 0x1f540ec40a1932a 0xf24220818108fe 0x32401088ec8267))) (q (q (w 0xfb460288e50a16 0x13bc4ca85f70ada 0x2043cd4181984e 0x200a0c0c3ed0302) (w 0xafc3d087c10dba 0x13bc2b6817b0302 0x75410441c9984e 0x216c42e80f1011a)) (q (w 0x7641fe81ec83b3 0x72405f80811ab6 0xfb4613817b09de 0x235c44841c98ada) (w 0xd5440441ed9136 0x34d440441f18f06 0x173401581f10dd6 0xeb444441f18576)))) (q (q (q (w 0x5e40ed8bf70c42 0x1b8436b865b11ba 0x7540f884690586 0x1344027802b0c76) (w 0x21f20f8c5df0b82 0xa6c0f681f1015e 0x271c14a809d176e 0xec13e817b0576)) (q (w 0x1d6c13580890066 0x60c5a18bdd0102 0x173401583ed0702 0x217201dc42f0ada) (w 0x9f42e0809d82ea 0x173401d88670192 0x56201dc1c90ada 0x56608980af87f6))) (q (q (w 0xec1c6827d02f6 0xee2b685cd0392 0xcc419e85d90b21 0x71c36e801d0012) (w 0x1fe20e4c00718fa 0x3c449541ed87fa 0x1e6c046805109ba 0x7240f680c910ba)) (q (w 0x5ec1e583c503d6 0x7261f68d5b0ada 0xfb40e480a110b5 0x2a9a0e4c03b078a) (w 0x1c2404886470372 0xd1407a8b8f16a6 0x148402f82d90efa 0x113422982350012))))) (q (q (q (q (w 0x75409e87bb12f2 0x10bc30d802b09de 0x144410886101de 0x1374433863b0bbe) (w 0x170404e856d02f6 0xf142b688670192 0xc4c12e80d48373 0x148402f82d9060e)) (q (w 0x1f2c22684530012 0x6e41fd811309de 0xf1430d802b01de 0x129a02fc56d02f6) (w 0x12c408f89c112c2 0x114c29082d90626 0x21ec27787bf01a2 0x17c43e885b057e))) (q (q (w 0x15b40bd861b0056 0xee01d83c50392 0x15b40bd81d90301 0x6d202fcc2709de) (w 0x1614004806913da 0x71c60286dd003a 0x1c6ad88b918fa 0x3540f6887a81ab)) (q (w 0x13bc02f82bf0f82 0x15b44ca8c2702f6 0x17e1f6803b0262 0x44c2e0809d0191) (w 0x15b40bd85cd04fa 0x2bc01d813100be 0x17c13e817b0226 0xec098856d0b9a)))) (q (q (q (w 0x3242ad885c80bf 0x22e468340af8ada 0x3560038d5b01f6 0x7ac06a82bf0f81) (w 0x7b405040d59ab6 0x356c0f580af01aa 0xec098856d02f6 0x17e02f83cb07da)) (q (w 0x5aa013c13d004d 0x79c49380170d62 0x4f40ea85c102f2 0x76c31d85df17c2) (w 0x18040b581bc8143 0x1abc35b88c50eda 0x95c1098989002e 0x76c0508089041e))) (q (q (w 0x1eec07d810f004e 0xac24984ef027a 0x21842b6817b0c36 0x18ec2ef85c11042) (w 0xffc1f8809d000e 0x32442d85c101de 0x2762b683ed10ce 0x95c35981b71601)) (q (w 0x3ec08780af802e 0x13743e589c90426 0x4f401381e500a2 0x1cec451889b03aa) (w 0x171c30d80ef07f6 0x2ba06ac007009e 0x22fc4e4810f0426 0x9c3cf87bf0da6)))))))) (q (q (q (q (q (q (q (w 0x137420381d5027a 0x21fc43e865d00a2 0xac277804f01aa 0x1c2b6817b0c36) (w 0x15b40bd809d02b2 0xee01d813100be 0x7402fc0fd0011 0x60c1e281df1b02)) (q (w 0x2762e683ed0702 0x1b626c828500d9 0x9c0858237018d 0x1ec57f40d583aa) (w 0x17dc1f680eb154a 0xd4c29d83f907de 0xb7c30a407b89b2 0x21cc56d40eb845a))) (q (q (w 0x1e6c60b840107e6 0x12ec14d829d01d6 0x211409e80270216 0x21842e683ed01ce) (w 0x3ae26d863d1042 0x95c5e081a514dd 0x186411f85dd0a16 0x8b464a80fb0c2a)) (q (w 0x44e00384db0c7a 0x2a42198d7f0cd5 0x10041f980f11a0a 0x18f4410879b182e) (w 0x1eea0acc05106a6 0x1b6c1a981590226 0x219453684db01d6 0x17dc01583ed0192)))) (q (q (q (w 0x2bc0f340eb8926 0x75409e8027047e 0x2c4c028822d192a 0x5ec44c889f0f52) (w 0x2f02057c007009e 0x1e143bd880908c6 0x142c0e2814f1422 0x186411f85b50bba)) (q (w 0x8b464a80fb0c2a 0x1344073802b07da 0x1c31e85cd0bb6 0x1e9429d80d48227) (w 0x44c0bb87a301ab 0xac1f680af0c7a 0x134402780e70bee 0x31a089c5cd0bb6))) (q (q (w 0x754013810b031e 0x1f143c6853b192a 0x1f2431e87b90f86 0x39c02784d10226) (w 0x173401583ed0bb6 0x2541fe85c70bee 0xac0574113800e 0x69422980e8815f)) (q (w 0x8fc29482570012 0x7464a80fb0c32 0x35200ec007045a 0x740bb87a30f2a) (w 0x17dc1f680af0c7a 0x35601583cb16e2 0x1f145e0846300f5 0x13c31e83530f86))))) (q (q (q (q (w 0x18642ee850b0f72 0xac1f6822d0c2a 0x1f243c685c70926 0x44c1e58b7101aa) (w 0x3ac2e383fd012a 0x1ee01d809d0056 0x171401089430035 0x1e1200dc0c910ba)) (q (w 0x22e40e28783197a 0x2d7c0a780090a5e 0x185430c85b50a16 0x254015822d01f6) (w 0x18f42e685db09a2 0x32f43d140d5800e 0x1f455940eb8f42 0x1e0a03ec619188a))) (q (q (w 0x53c03e810501b6 0xaec0bd863d01aa 0x17342ed84d109ee 0x142c30a85ed00ee) (w 0x254075822d0c32 0x8140bd40778056 0x14ec119810a80fb 0xafc05d8889038a)) (q (w 0x32f442540bb800e 0x2b3c05d40d5909a 0x1f431e814f01aa 0x142c03b83cb16e2) (w 0x254075822d0c32 0xac1f6801b07fa 0x1f629d81668037 0xec04e807b0035)))) (q (q (q (w 0x4844c181aa8037 0x4f40858adb037e 0x266203dc53b09b6 0x5b445c80a900d2) (w 0x14ac336800901a2 0x1ad42f585ed0a52 0x84c00b86150c32 0x9c45f89c10f7e)) (q (w 0x4f4108884900a2 0x216c59c882910fe 0x1a6003802b10fa 0x21f40348cbd10f5) (w 0x6c42d8b390056 0x28200dc3ed013a 0x1f141ff83f1004e 0x1ee43e1804f0f96))) (q (q (w 0x1a61f6828903c6 0x1a427b82d1176d 0xf140c185cd0056 0xfb45a180890262) (w 0x1a601d801b138e 0x35f422d815510f5 0x1a443e865d1106 0x4c4217801b0056)) (q (w 0xfec43240698076 0xfec42f409d9156 0x129c42240a19136 0x4f40d880171382) (w 0x317c430807a8177 0x8dc11a83fb07fe 0x14ec26d863d0216 0x171c04a80c680f7)))))) (q (q (q (q (q (w 0x25f2068c8671146 0xfec0ed80a310c2 0x1e4435080d10b82 0x8d40ea80ef017e) (w 0x136c31e810b046e 0x32f457f40db8a76 0xfe404a86a70e72 0x10cc03d886701a2)) (q (w 0x8dc06d843108c2 0x2fc02781d50216 0x136c29d863d01de 0x1ee04e802b0142) (w 0x21f204ec21b01c9 0x220c650802b007a 0x1a403d885b0cba 0x77a00dc03b0036))) (q (q (w 0x224c15f81e903c2 0x5ec44e8d5b03d6 0x17dc015856d0396 0x32fc040810c8077) (w 0x351201ec3ed115a 0x2ee44f8850b0946 0xac0c181df138e 0x14a4010885c80d3)) (q (w 0x2364091850b032e 0x1ee00388690192 0x23640918529032d 0x24a434b40a1800e) (w 0x2fe003822d0f16 0x2fe05f80f51ab9 0x59405f813d1139 0x14c42b8c9502b6)))) (q (q (q (w 0xac1f682110142 0x32fc3d04053800e 0x32fc3d140bf9126 0x14c05f80d9113a) (w 0x1a403d83fd012a 0xac1f6803b007a 0x227406088928077 0x3b410487c0807b)) (q (w 0x16ec0c3818d03a6 0x163c2ac862b0446 0xc7401e819b0b12 0x13445c182951a22) (w 0x2d9c09a89c70e1e 0xac2b6827d02f6 0x2f742e6818304d6 0x4c45a180890102))) (q (q (w 0x1c1c083c507da 0x78c06f87cc80a7 0x60c09883c50516 0x22b4096803c80f7) (w 0x271c14084f6807b 0x14c03d803d032e 0x60c5a1826b0112 0xf601583ed0262)) (q (w 0x2f2029c6ef10d1 0xfec3e540bd8b9a 0x14c077819b017a 0x90c0a440bd800e) (w 0x2d04060c7bb017f 0x34602980ef0193 0xfec57480bf0f95 0x14e02980ef01a2))))) (q (q (q (q (w 0x2fe4338d7b10b9 0xac01e80bd00a5 0x21ea01dc01b0076 0x72c050850b0186) (w 0x2c4040403d91b2 0x341df4053878a 0x116422a82430b6a 0x21ec10887bf0da6)) (q (w 0xac43e85cd01b2 0x216c203879f012a 0x221c01e865d00a6 0x361f6801b0076) (w 0x79a00dc02504fd 0x6e13f801b0122 0xee21c843f016d 0x32b201ec2730e6d))) (q (q (w 0x20c2fe807f142e 0x1c6c39c809d02f2 0x1db43b387690cb6 0x18e42ef85c11466) (w 0x101c3dd405389b6 0x1204081807f8f1a 0xc08c80810792 0x1fa041c00d07da)) (q (w 0x204041807f8886 0x341f680030232 0x29b45458a368107 0x14a050c86910ca) (w 0x1f343e187b90f8a 0x28404a87c90f6a 0x1bc1898b710306 0x10bc2218009068a)))) (q (q (q (w 0x41c0b8848714c2 0x46404181090202 0x4cc1e4802b0006 0x11fa029c00d07da) (w 0x204001811900fe 0x241b484870212 0x14c1e48013026e 0x62006c3ed001a)) (q (w 0x902009c0f10c12 0x10c32d88dd018e 0x11ac2cf87090dfa 0x660ea85c71222) (w 0x1d0a029c37f06f5 0x191a03fc5c112b6 0x1a6435d846f0c12 0x1a52041c63b0d2a))) (q (q (w 0x2cf2050c2170436 0x2844d08987069e 0x18ec2e08be10c8e 0x191c05040b18bbe) (w 0x94182825e816f 0x27041ca839308e6 0x19bc497890f0e12 0x4bc04a85c70cce)) (q (w 0x2b2c2378433167a 0x2009c0f10026 0x2c1c235400181e2 0xd4c36c86ff1362) (w 0x1662868058804b 0x1c7c49381910379 0x1c2404e81790bfe 0x19bc49788c5045e))))))) (q (q (q (q (q (q (w 0x10c421986670cd6 0x170402888070152 0x9b40de409d8bbe 0xe541c985ff06fe) (w 0xf205ec90f118a 0x193201ec2730c1a 0x24fc34c839304e6 0x25435086a90086)) (q (w 0x34604286ae8187 0x61206dc0a302dd 0x270405187f50d5a 0x85c2e081d50186) (w 0x177c04a86f10436 0x37e10980e08187 0x1d32072c0071171 0x1c49440ef800e))) (q (q (w 0x4060038a1a81f7 0x43a082c00702d1 0x1c0304107800e 0x2d600380b480c3) (w 0x66a086c0070319 0x1c011410f800e 0x4f44e28ba4800f 0x8e31e84e50a76)) (q (w 0x3f4169815300ad 0x312c5fb40578702 0x2fda091c7e90227 0xa7412f412d83aa) (w 0x9cc13685a30972 0x1aa449f8393134e 0x26407080cf0e3a 0x5ac47d849e8133)))) (q (q (q (w 0x7740b98926819f 0x4be2e3890f118a 0x4b2099c21718bd 0x49c2e081a3107e) (w 0x1e8c066889a826b 0x86c04140cd982a 0x177c03f8be1042e 0x3c426040838c76)) (q (w 0x42a0a4cc170f36 0x8e11680230d8a 0x1a3c32d87390175 0x2dcc38487030d6e) (w 0x3b401140bb8c7a 0x208442f8b710176 0x2114028802b14da 0x2712011c8650c7a))) (q (q (w 0x2ee08b81bb0276 0x196c4b7801b0595 0x7740eb875f0eb2 0x2cf436380bb18be) (w 0x6545ca80cf0862 0x17042ef813f00f2 0xd4c0a4802310ce 0x219442280510c7a)) (q (w 0x2dc442f882110c2 0x31c085401b8056 0x2ec011c1d5004e 0xac60a87a50a76) (w 0x3c431e805106a6 0x141c254413b8bee 0x14ac02e8bc300e2 0x194030825701ca))))) (q (q (q (q (w 0x176408e842708a6 0x1f0c3c2822d003a 0x1c61e2802b1112 0x15e4136843112b1) (w 0xb2c24f846b093a 0x18f436c86ff0e6a 0x7bc25b40e586a6 0x2564399807d128a)) (q (w 0x27240678aff0242 0x169c2cf85a306fe 0x243c1c9839504da 0x1c429d80e5125e) (w 0x171c5b885f70276 0xac15f835301ae 0x1304076863d02fa 0xf1400d809500a2))) (q (q (w 0x2254061889a80e3 0x228c011407d8056 0x14ec26080f10b8e 0x18f404a807d0176) (w 0x4ca011c05106a6 0x2e5437880cf0862 0x2ec01185df00f2 0x254028807100fa)) (q (w 0xf1400d85c716e2 0xac1a980d70c7a 0x186032806080e3 0x213c40e80130f31) (w 0x182009c63d0036 0x8cc08e825708a6 0x8b406a810b003a 0x3e4015884d16e2)))) (q (q (q (w 0x1ee40be877b0026 0x213429d863d012a 0x1c401583c50036 0x243c3b980928027) (w 0x45c05d8735008a 0x2e542198431124e 0x18631e8079032a 0x254427881d0105)) (q (w 0x6644934079909a 0x1c6c1ca85a306fe 0x116c3b28767121e 0xd2c1a8807908ca) (w 0x52c10b821b00c2 0x213404a801310aa 0x18f4038881d109e 0x6c2e3802b16e2))) (q (q (w 0x34400b4013878a 0x1c2463a846c80e3 0x195c054826d0cde 0x1c2041c03d00a2) (w 0x9c09e89c1064a 0x1f243d480af023a 0x171c5b8807181e2 0xac44c889f1072)) (q (w 0x24e42982bf111e 0x20c33383470109 0x27fa041c0510152 0x9b4218825f037a) (w 0x33c01e82cb08d6 0x27fa042c63b0bbe 0x2dd41bf819f035a 0xd3c23280ab116a)))))) (q (q (q (q (q (w 0x1b6437f8765010a 0x33c10b821b017a 0x22ac2ef863b0296 0x2fbc15f80830126) (w 0x226441c889f10a6 0xf1400d85c70026 0xe4a009c02b16e2 0x28c41ca4085947a)) (q (w 0x199c332890f128a 0x24e32b80a9057a 0x27ac1ca805315e9 0x214333866b121e) (w 0x4f40b0405380a2 0x2bd2055c65b0d6e 0x2ac37086f701ba 0xac43e887f1052))) (q (q (w 0x1fda057c5c7012a 0x2ac37b40cf8692 0x20a45b880af019e 0x171c424809510fe) (w 0x21f444183c510b6 0x4e01583c90026 0x1fdc0748d2d0ded 0x474192845300ca)) (q (w 0x14c05480ed003a 0x1440158b710b8e 0x2dc0a5401d812a 0x2104015889d0176) (w 0x74457881b114e 0x1e2c07887cd0f5a 0xf40298c210152 0x1441a985c71126)))) (q (q (q (w 0x215c43482bf012a 0x227444388a7115a 0xac0068b710026 0x1f0a009c3c9078a) (w 0x65c008401d956e 0xe54109837d0ff6 0x199c332890f01c2 0x34a008c5c70bd2)) (q (w 0x7400880a901e2 0x1443dd8095057e 0xf14008cab70056 0x1960498052803b) (w 0x760158b710039 0x3244ee80f10f35 0x30460b40938c36 0xd4c31f8b410126))) (q (q (w 0xf14015886510ce 0x3ea049c0510c36 0x1f0c22a8ac7048a 0x3341098785159e) (w 0xd4c31f86f102fa 0x2be04a88991136 0xd4c5f588a300a5 0x2ae2060c66f0e12)) (q (w 0x30444f8053057a 0x243c4a283950b46 0x2a432b86670cca 0x28437840c180a2) (w 0x159a064c7cb0f8a 0x90c5ce86330daa 0x2ec06440cd88aa 0x191c06687cb0c7e))))) (q (q (q (q (w 0x32601e80ed012a 0x304028804f06a6 0x171c04a802b015e 0x3343e440cf8126) (w 0x2bc06080ed019e 0xac04985c7012a 0x7600e802b16e2 0x3ea049cab70f71)) (q (w 0x1ee422c8ac70be2 0x5f43cc82130ef6 0x215431f85d30296 0x211442980950126) (w 0x1e0200ec3c5003a 0x33407f8b15049a 0xac0ea87bf012e 0x74424809780a2))) (q (q (w 0x4e00683c90026 0x10bc3e6806d0f85 0x2edc09880570536 0x54a00ec5cd0056) (w 0x7431e806901fa 0x9200ec5cd0702 0x217c00c85c703e6 0x27740788895113a)) (q (w 0x1fda00cc35300a2 0x14f448788690b8e 0x12ec36c84fd0a76 0x4f41db829b1362) (w 0x21a42e380c680d3 0x1b0c0ea879118ba 0x1c0c35b865b0e72 0x10bc23587090dfa)))) (q (q (q (w 0x3c400c80bb00d2 0xac1a9805113ba 0x6c43440198bee 0x47452080088037) (w 0x1eb42268453045a 0x1a405480f10f9a 0x18f444e88a700a6 0x6c2e380950032)) (q (w 0x1440158b71003a 0x26c008401986a6 0xac5b8801902c6 0x7627b85da8033) (w 0x6601585cd0032 0x1a62e680570f91 0xac44c80710105 0x2542e3889f1072))) (q (q (w 0x1b400888ac80db 0xac5b8806910ca 0xac2e6801d0032 0x26c44b8846a8023) (w 0x2edc098829b085e 0x206c00cc3530b9a 0x18fc0e887ca80d3 0x227200cc0690032)) (q (w 0x12ea034c02b00fa 0x4bc4fb8c71053a 0xdfc4628ad502f2 0xe542d381e70242) (w 0x171c04a892f121e 0x1b401188ae80db 0x96c13680690176 0x9404a803d010a))))))))) (q (q (q (q (q (q (q (w 0xac5b8881b0036 0x6e1a9801100a2 0x1443dd80c90f85 0x1f2a011c04f06a6) (w 0x14401189dd0c7e 0x2543dd402386a6 0x2dc400d81d10046 0x4400c80110056)) (q (w 0x2f8405180b68033 0x17040ea80270e86 0xac44c801b8bbe 0x8e31d889f1072) (w 0xeac3e481e30261 0x8e1c080230112 0x22ac011818b1159 0x8e2e6802b003a))) (q (q (w 0x62c456863b0035 0x22ac0118865012a 0x6444c8839113e 0x4c006802b0022) (w 0x173402b87b88023 0x173400e80110026 0xba00cc02b0026 0x2ac37b87250eda)) (q (w 0x6442285c7012a 0x4c2e6800d0c7a 0x214c426884f103a 0x660158b710022) (w 0x4400c809310ad 0xac0a1884c8033 0x8e42b885510a6 0x119422d80ab0ed9)))) (q (q (q (w 0x86c030835100f2 0x8c422814b042e 0x2134427881d10ae 0x214c31f802b16e2) (w 0x1ee2011c8550b82 0x4400c802303a2 0x23a008c013001a 0x17342ed868301fa)) (q (w 0x22c09840198702 0x21f443f8829004e 0x6432e88870056 0xec20a80088033) (w 0x4dc0988023887e 0x7400880130032 0x6601580130b9a 0x4f437b87250311))) (q (q (w 0x2ce400ec5c70156 0x220c443885b0a76 0x2dc4414887f10fa 0x6400180258056) (w 0x30a017c00d0022 0x225444e885f0c72 0x28c323403b809e 0x21840138695007b)) (q (w 0x14ec085823503aa 0x13fc0a08a0080af 0x15c04a801d09f6 0x17040ea8be10c8a) (w 0x15e29d85df0c72 0x18602880650151 0x15e0278b7100ad 0x1f34221810306b1))))) (q (q (q (q (w 0x1734015803b00ae 0x5e406d403b826e 0x74013854703b6 0x15e04a85c103aa) (w 0x20e444f88ad10ca 0xbc32e803b1132 0x44009800d004a 0x6600c802b16e2)) (q (w 0x13dc011804b00cd 0x4dc2e6802b15be 0x32ac12b40239092 0x1ee411982130bea) (w 0x177c025810b0c06 0x215464f873f0ebe 0x20745b880030156 0x2134429853b109e))) (q (q (w 0x8c42285c70056 0x3400c884910ae 0x25c00cc0110026 0x93c06540238022) (w 0x960b184410382 0x6401280231091 0x2172008c0130022 0x4e4308869008e)) (q (w 0x6606289550341 0x1d14011c1410ea5 0x1f042ef84d30916 0x4a012c5c103aa) (w 0x54c04040139042 0x173449e8b5f034e 0x5fa017c3810796 0x1f0a01dc0f312aa)))) (q (q (q (w 0x44c26640478056 0x1f3409187c08097 0x11c279806583aa 0x23460f878c808f) (w 0x5ec01780470112 0x17341e585db0576 0x4741928938805f 0x1aa43d18077127e)) (q (w 0x22245fb801f022a 0xac44a889d10be 0x217200fc04f03aa 0x11e027888b003a) (w 0x19e0ea853b0096 0x19c64880d910d1 0x7e268817b003e 0x49c0ce813d054d))) (q (q (w 0x254434885d10be 0x1344279802f003e 0xf2c2e6802b0bb6 0x754025401f8576) (w 0x28c2cb81a8805f 0x1a543238125008a 0x4f402781d510e6 0x14ec0858237046a)) (q (w 0x10bc56e404589b6 0xabc3d5404b8f22 0xbc4488c29008a 0xe0449e853b1146) (w 0x226c02586a10796 0x1eaa022c5cd0056 0x2240468b430272 0x17341c08b5f008a)))))) (q (q (q (q (q (w 0x72022c7cb0796 0x136c0228867012a 0x22bc44d88a30a76 0xaec0bd802b003e) (w 0x7e008800d009e 0x49c0ce82a7005d 0x221c43d813d0a76 0x39c268800310fa)) (q (w 0xac00f865d0bb6 0xaec0bd83cb0b9a 0x4e43c4401f8022 0x1e8c3e18b5f127a) (w 0xe040ea889d006a 0x5c35d8504805f 0x17fc0f386990a22 0x1d4c350823515aa))) (q (q (w 0x12c085864517c2 0x13c0ea853b0bbe 0x11626d813d0b82 0x4e415783e305c9) (w 0x12c4285803b0f5a 0x2e403d8c29050e 0x251c0228c911126 0x1734015838d005e)) (q (w 0x17dc0ea83cb0576 0x164444403b88be 0x11601584d109e6 0x120a025c04f0c99) (w 0x196c3a0875f06fe 0x1b4402580a30d42 0x15042a180a10d32 0x177c32285c1009e)))) (q (q (q (w 0x97a025c21703aa 0x239c4ff834b06a2 0xa0c169800880cf 0x2d7c033850b0962) (w 0x28c04f811f0b6e 0x7541e585cd1382 0x19a435d40678b82 0x1d7c5ba86990726)) (q (w 0x196c46e8043127e 0x170402786a10d52 0x8dc64440698bbe 0x191c35b80a10eda) (w 0x28c0338147002e 0x124c02580691382 0x19143e185c1009e 0x52c10b81d50bbe))) (q (q (w 0x5e022802b112a 0x5c44484e100b1 0x5e015889d10be 0x170402781d50079) (w 0x177c5f0807f0142 0x22340b5829e807b 0xf4350894511ba 0x14ec26d80a10d96)) (q (w 0xf62ef807f17c2 0xf427f802315a9 0x136c2e081d50bbe 0xb448580a28047) (w 0x75429f80a10c8e 0x86c10b85c1009e 0x13c05b402d8296 0x16742fc8a4e807b))))) (q (q (q (q (w 0xf40dd87cd00ce 0x4f42e081d50146 0x224c64888a709b6 0x173415d83cb0046) (w 0x62201ec14b128e 0x1a843548945127e 0x229c434802d007a 0x5c09e84db0046)) (q (w 0x5ec1e585cd0076 0x4e200bc5c10576 0x224c3d0802516be 0x30a45a1802f128e) (w 0xf2c2e6802b0702 0x217c07380128047 0x22404a808d0046 0x1734015800d002e))) (q (q (w 0x4415d817b0796 0x50c4434013803e 0xf2c015806b10fa 0x13842868134802f) (w 0x217c04a80e71112 0x310c05f40238056 0x21fc00e402590b6 0x1ba016c095009e)) (q (w 0x19408485f514c2 0x64016821101d6 0x136c1e5802b0a76 0x8444494019812a) (w 0x8c4a380250032 0x5ec1e585cd002e 0x7c00985f70576 0x224a009c011001a)))) (q (q (q (w 0x21ea00bc89d0ade 0x1974001887d0ade 0x39c00b863d0c72 0xf2c2e6802b0026) (w 0x4e00882bb02f6 0x5743dd87150251 0x1f0424588a90d4e 0x11642f4802b0f86)) (q (w 0x173407380490bd2 0x5415d817b0796 0x115404387a2802b 0x5e44487c31ae2) (w 0x21c2ee89570f41 0x1f040ea845508b2 0x251c15d817b0c7e 0x51431f802b002e))) (q (q (w 0x5e15d817b0c36 0x16c02a82d500e5 0x2f7c3d087830ede 0x174c0be8033076a) (w 0xab401f85b50c66 0xef422c8243012a 0xac3e0885d08aa 0x5ec31f83cb0b9a)) (q (w 0x25409a40198576 0x1384286894710be 0x5c1b380190c7e 0x5415d817b0056) (w 0x53405640158422 0xdc05640178796 0x2b200cc3cb0056 0x1f0200fc3cb00d6))))))) (q (q (q (q (q (q (w 0x8e43d804d0206 0x424355878f0f45 0x21f442f804d012a 0x143427081270042) (w 0xac00c865d0046 0x7c00b82bb02f6 0x440068013002a 0x1e8c04682088023)) (q (w 0x8bc44b4013982a 0x1a9c07a82170086 0x4b4104895d0d42 0x177c32285c5024e) (w 0x1d200ac63b03aa 0x226c00a808901fa 0x2274444801311ca 0x5ec2e6802b112a))) (q (q (w 0x75427784d10ada 0x17a009c3c50702 0x23940ef87570842 0xe0400885cd1122) (w 0x29c1044015878a 0x5ec0ba8041028a 0x171409e81d50ada 0x6a00ac011002a)) (q (w 0x1e0a00bc63b009e 0xa401880f5085a 0x2cb419a8b430162 0x1e8400b808900ea) (w 0x9c01a87c10146 0x75422f888b1126 0x17dc1e28381009e 0x6bc10440198b82)))) (q (q (q (w 0x7540288041135a 0x6400dc127027a 0x3400980150b82 0x44277856d02f6) (w 0x222415f885e8027 0x15143fb40158056 0x2ac02380198dee 0x224c42e80950b8e)) (q (w 0x21a200fc04f1116 0x862e282bf02ea 0x4c00a801f803e 0x13442b6817b001a) (w 0x1e8a009c01109de 0x444109822d0002 0x6015885f112a 0x3d41098b250f09))) (q (q (w 0x226c31d809d0de2 0x1f0c04a81070002 0xac44a889d10be 0x6027856d02f6) (w 0x6cc18a842b01d1 0x8ac077825303d6 0x44405985930b1a 0x23b44338107020a)) (q (w 0x271c2b6802b0f76 0x2ac00c40238926 0x171c26e804f003a 0x44406f871c8033) (w 0x13f427f88a3096e 0x8b404c87ac803b 0x6445781110426 0x137422f8023003a))))) (q (q (q (q (w 0x409e856d02f6 0x5c434401d938e 0x2f453e401790c2 0xbac0ab84fd09fe) (w 0x13c00c85df0c76 0x8e2e0813d09ba 0x70c092864d0d3d 0x129c0a880e30326)) (q (w 0x1a1c07b8c5d1842 0x38445f86af0cce 0x4f402884dd009e 0x14c61040258b82) (w 0x84c592878b06aa 0x229c3e68107004a 0x742e080170046 0x5ec26e84930056))) (q (q (w 0x5e4e380010ada 0x2c200ec22d0221 0x21a400e8867014a 0x2540488c1710c2) (w 0x15b40bd8001002e 0x7a000c04f138e 0x5ec000801509ba 0x3400989c70ada)) (q (w 0x156c44340018022 0x11dc098401390f6 0x5e08d81090102 0xac00b801310f9) (w 0x15c42e401d8ada 0xc08c888b1126 0x540098021009e 0x216a001c56d02f6)))) (q (q (q (w 0xa009c87b057e 0x76277801d09a2 0x21fc42d8b390031 0xac3ae887d110e) (w 0xa00cc56d02f6 0x5ec00c801509ba 0x400e89c70ada 0x22000c011001a)) (q (w 0x1f02001c49916f2 0x5142e087c30036 0x58c0e880030056 0x186c2e683c504fa) (w 0x442b6817b0002 0x1e00381108007 0x16cc2f7812b0b25 0x34f422c81cd0a46))) (q (q (w 0x1c42004c4ef016a 0x2a429c80530202 0x5626e805100c2 0x1acc08f822f094d) (w 0x1742918c5d030e 0x73c24b810d0466 0x5407680f50ee2 0x84c10e87c50f1a)) (q (w 0x17343dd8095004a 0x24277856d02f6 0x243e187cb0b82 0xefa003c02b000e) (w 0x57c2da85ef0016 0x115469e84590486 0x1734015810f016a 0x34001800700c6)))))) (q (q (w 0x1efa001c0110002 0x1efa003c75d0012 0x261e281d1002e 0x1104007824f0381) (w 0x24009400b8792 0x5ec00180070016 0x221400080110ada 0xe400280110ada)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h11 h12 h20 h27 h44 h59 h92 h96 h122 h124 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u9 := (R u27 (R u12 (R u11 Z515 11) 12) 27)
  have u15 := (R u27 (R u12 (R u11 Z518 11) 12) 27)
  have u3 := (R u27 (R u12 (R u11 Z520 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z522 11) 12) 27)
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569906 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z4016,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,Z1470,Z2344,Z3180⟩,⟨⟨(R u65 Z441 65),Z4136,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1749,(R Z2484 u128 128),Z3491⟩,⟨Z812,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2720 21) 37),Z3760⟩,⟨(R u85 Z1106 85),(R u121 Z2093 121),Z2884,Z3909⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4081,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1524 u32 32),Z2372,(R Z3232 u59 59)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4155,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R (R Z1791 u3 3) u43 43),Z2567,Z3563⟩,⟨(R u20 Z894 20),(R u101 Z1941 101),Z2791,Z3789⟩,⟨(R u85 Z1156 85),Z2154,(R u57 Z2925 57),Z3953⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4101,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1588 96),Z2414,Z3317⟩,⟨Z693,Z1831,Z2636,Z3602⟩,⟨Z981,(R u101 Z2000 101),Z2814,Z3833⟩,⟨(R u20 Z1201 20),Z2250,(R u57 Z2953 57),(R Z3973 u15 15)⟩⟩,⟨⟨⟨Z331,Z4118,Z331,Z331⟩,(R u37 (R u1 Z1678 1) 37),Z2437,Z3375⟩,⟨(R Z771 u75 75),Z1868,(R u20 Z2660 20),Z3660⟩,⟨(R u85 Z1064 85),Z2046,Z2851,Z3880⟩,⟨(R Z1309 u28 28),(R u101 Z2313 101),(R u57 Z3112 57),(R Z3997 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4039 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1484 85),Z2356,Z3184⟩,⟨⟨Z459,Z4141,Z459,Z459⟩,Z1753,Z2488,Z3510⟩,⟨(R u96 Z819 96),(R u37 Z1909 37),(R u101 (R u85 Z2746 85) 101),Z3764⟩,⟨(R u85 Z1111 85),(R u121 Z2106 121),Z2892,Z3916⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4085,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u96 Z1540 96),Z2376,(R Z3237 u59 59)⟩,⟨⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z4161,(R (R (R u12 Z591 12) u28 28) u44 44),(R (R (R u12 Z591 12) u28 28) u44 44)⟩,Z1800,(R Z2588 u122 122),Z3569⟩,⟨(R u20 Z899 20),(R u37 Z1969 37),Z2796,Z3813⟩,⟨(R u85 Z1166 85),(R Z2166 u122 122),(R (R u57 Z2929 57) u59 59),Z3957⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4105,(R u20 Z157 20),(R u20 Z157 20)⟩,(R Z1605 u91 91),Z2418,Z3322⟩,⟨Z701,(R Z1842 u44 44),Z2643,Z3632⟩,⟨(R u20 Z1001 20),Z2017,Z2826,Z3841⟩,⟨Z1218,(R u124 Z2255 124),(R u124 (R u121 Z3026 121) 124),(R Z3977 u15 15)⟩⟩,⟨⟨⟨Z346,Z4123,Z346,Z346⟩,(R u101 (R u65 Z1704 65) 101),Z2450,Z3434⟩,⟨(R Z775 u75 75),(R u37 Z1879 37),(R u124 Z2675 124),Z3668⟩,⟨(R u85 Z1069 85),Z2051,Z2856,Z3884⟩,⟨Z1313,(R u101 Z2322 101),(R u121 Z3132 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4043 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1496,Z2362,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u12 Z473 12),Z4146,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1758,Z2537,Z3517⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1915 37),Z2767,Z3776⟩,⟨(R u21 Z1130 21),(R Z2138 u44 44),(R Z2910 u128 128),Z3942⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4089,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1551 u90 90),Z2385,(R Z3260 u128 128)⟩,⟨Z645,Z1811,(R Z2593 u122 122),Z3575⟩,⟨Z928,(R u101 Z1986 101),Z2801,Z3825⟩,⟨(R u85 Z1170 85),Z2198,(R u121 Z2938 121),(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4109,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,(R u96 (R u92 Z1643 92) 96),Z2425,Z3328⟩,⟨Z720,Z1847,Z2647,Z3645⟩,⟨(R (R u20 Z1014 20) u28 28),Z2025,Z2837,Z3868⟩,⟨(R Z1231 u84 84),(R u124 Z2263 124),(R u121 Z3037 121),(R Z3984 u90 90)⟩⟩,⟨⟨⟨Z400,(R Z4127 u43 43),Z400,Z400⟩,Z1726,(R Z2460 u44 44),Z3445⟩,⟨(R u12 Z790 12),(R u101 Z1890 101),Z2685,Z3710⟩,⟨(R u21 Z1077 21),Z2055,Z2863,(R Z3897 u15 15)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z2332,(R u121 Z3144 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4048 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1517,Z2368,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z478,Z4150,Z478,Z478⟩,Z1763,Z2562,Z3524⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1936 101),Z2776,Z3783⟩,⟨(R u21 Z1141 21),Z2142,(R u57 Z2917 57),Z3949⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4095,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1577 u15 15) u32 32),Z2409,Z3266⟩,⟨(R Z668 u69 69),Z1817,(R Z2618 u59 59),Z3591⟩,⟨(R u27 (R u20 Z941 20) 27),(R u101 Z1996 101),Z2806,Z3829⟩,⟨(R u20 Z1188 20),(R Z2219 u75 75),(R u121 Z2943 121),(R Z3969 u15 15)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4114 u43 43),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1659,Z2429,Z3337⟩,⟨Z754,Z1854,Z2653,Z3653⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2031,Z2841,Z3876⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u37 Z2285 37),(R u124 (R u92 Z3098 92) 124),Z3993⟩⟩,⟨⟨⟨Z404,(R Z4132 u43 43),Z404,Z404⟩,Z1732,Z2468,Z3454⟩,⟨Z805,(R u101 Z1895 101),Z2700,Z3752⟩,⟨(R u21 Z1083 21),Z2059,Z2880,Z3905⟩,⟨(R u21 Z1456 21),Z2340,Z3167,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4036 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1475 85),Z2345,Z3181⟩,⟨⟨(R u65 Z449 65),Z4137,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1750,(R Z2485 u128 128),Z3495⟩,⟨(R u96 Z813 96),Z1905,(R u101 (R u85 Z2736 85) 101),Z3761⟩,⟨(R u85 Z1107 85),(R u121 Z2096 121),Z2885,Z3910⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4082,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u96 Z1529 96),Z2373,(R Z3233 u59 59)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4158,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,Z1796,Z2579,Z3564⟩,⟨(R u20 Z896 20),Z1957,Z2792,Z3791⟩,⟨(R u85 Z1157 85),Z2158,(R u57 Z2926 57),Z3954⟩⟩,⟨⟨⟨Z141,Z4102,Z141,Z141⟩,(R u96 Z1589 96),Z2415,Z3318⟩,⟨Z694,(R Z1839 u44 44),Z2639,Z3608⟩,⟨(R (R Z983 u84 84) u91 91),Z2009,Z2815,Z3835⟩,⟨(R Z1206 u32 32),Z2251,(R u57 Z2954 57),(R Z3974 u15 15)⟩⟩,⟨⟨⟨Z334,Z4119,Z334,Z334⟩,(R u101 (R u65 Z1692 65) 101),Z2439,Z3397⟩,⟨(R Z772 u75 75),Z1869,(R u20 Z2663 20),Z3661⟩,⟨(R u85 Z1065 85),Z2047,Z2852,Z3881⟩,⟨(R Z1310 u28 28),(R u101 Z2316 101),(R u57 Z3117 57),(R Z3998 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4040 u43 43) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1487 85),Z2358,Z3192⟩,⟨⟨(R u12 Z470 12),Z4142,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1755,(R u57 Z2490 57),Z3512⟩,⟨(R u96 Z823 96),(R u37 Z1910 37),Z2753,Z3769⟩,⟨(R u85 Z1112 85),Z2112,(R Z2906 u128 128),Z3917⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4086,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z1541 96),Z2377,Z3251⟩,⟨⟨Z618,Z4163,Z618,Z618⟩,Z1808,(R Z2589 u122 122),Z3570⟩,⟨Z901,(R u37 Z1970 37),Z2797,Z3816⟩,⟨(R u85 Z1167 85),(R Z2167 u122 122),(R u121 Z2935 121),Z3959⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4106,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,(R u96 (R u92 Z1633 92) 96),Z2420,Z3323⟩,⟨Z707,(R Z1843 u44 44),Z2644,Z3635⟩,⟨(R (R u20 Z1010 20) u28 28),Z2019,Z2829,Z3854⟩,⟨(R u96 Z1222 96),(R u124 Z2257 124),(R u124 (R u121 Z3027 121) 124),(R Z3979 u15 15)⟩⟩,⟨⟨⟨(R Z349 u69 69),(R Z4124 u43 43),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1712,(R Z2456 u44 44),Z3436⟩,⟨(R Z776 u75 75),(R u37 Z1880 37),(R u124 Z2678 124),Z3670⟩,⟨(R u85 Z1073 85),Z2052,Z2858,Z3885⟩,⟨(R Z1314 u28 28),Z2325,(R u121 Z3137 121),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4044 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1500,Z2365,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u12 Z474 12),Z4147,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1760,Z2541,Z3519⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1932 101),Z2768,Z3778⟩,⟨(R u21 Z1131 21),(R Z2139 u44 44),(R Z2911 u128 128),(R Z3944 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4090,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1553,Z2390,(R Z3261 u128 128)⟩,⟨Z647,Z1813,Z2594,Z3577⟩,⟨(R (R Z930 u84 84) u90 90),(R u101 Z1987 101),Z2802,Z3826⟩,⟨(R u85 Z1171 85),Z2201,(R u121 Z2939 121),(R (R Z3964 u15 15) u90 90)⟩⟩,⟨⟨⟨Z174,Z4110,Z174,Z174⟩,(R u96 (R u92 Z1644 92) 96),Z2426,Z3331⟩,⟨Z721,Z1849,Z2648,Z3649⟩,⟨(R (R u20 Z1015 20) u28 28),Z2028,Z2838,Z3873⟩,⟨Z1235,(R u124 Z2266 124),(R u121 Z3039 121),Z3990⟩⟩,⟨⟨⟨Z401,(R Z4128 u43 43),Z401,Z401⟩,Z1727,(R Z2461 u44 44),Z3446⟩,⟨Z792,(R u101 Z1891 101),(R u124 Z2687 124),Z3712⟩,⟨(R u21 Z1078 21),Z2056,Z2868,Z3899⟩,⟨Z1447,Z2333,(R u121 Z3150 121),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4049 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1518,Z2369,Z3211⟩,⟨⟨Z479,Z4152,Z479,Z479⟩,Z1765,Z2563,Z3525⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1937 101),Z2777,Z3784⟩,⟨(R u21 Z1142 21),(R Z2143 u44 44),(R u57 Z2918 57),Z3950⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4096,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1582 96),Z2411,Z3267⟩,⟨(R Z669 u69 69),Z1818,(R Z2619 u59 59),Z3593⟩,⟨(R u20 Z943 20),(R u101 Z1997 101),Z2811,Z3830⟩,⟨(R u20 Z1189 20),(R Z2220 u75 75),(R (R u121 Z2945 121) u122 122),(R Z3970 u15 15)⟩⟩,⟨⟨⟨Z284,Z4115,Z284,Z284⟩,(R u37 (R u1 Z1666 1) 37),Z2430,Z3339⟩,⟨Z759,Z1855,(R u20 Z2654 20),Z3654⟩,⟨(R u85 Z1060 85),Z2042,Z2842,Z3877⟩,⟨(R u121 Z1280 121),(R u37 Z2291 37),(R (R u124 (R Z3099 u122 122) 124) u128 128),Z3994⟩⟩,⟨⟨⟨Z405,Z4133,Z405,Z405⟩,Z1734,Z2472,Z3456⟩,⟨(R u96 Z806 96),(R u101 Z1896 101),(R u37 (R u21 Z2710 21) 37),Z3756⟩,⟨(R u21 Z1085 21),Z2060,Z2881,Z3906⟩,⟨(R u21 Z1461 21),Z2341,Z3173,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4037 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1478 85),Z2346,Z3182⟩,⟨⟨(R u65 Z450 65),Z4139,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1751,(R Z2486 u128 128),Z3508⟩,⟨(R u96 Z817 96),(R u37 Z1906 37),(R u101 (R u85 Z2742 85) 101),Z3762⟩,⟨(R u85 Z1108 85),(R u121 Z2100 121),Z2886,Z3911⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4083 u43 43),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z1530 96),Z2374,(R Z3234 u59 59)⟩,⟨⟨(R u12 (R u11 Z566 11) 12),Z4159,(R u12 (R u11 Z566 11) 12),(R u12 (R u11 Z566 11) 12)⟩,Z1797,Z2580,Z3566⟩,⟨(R u20 Z897 20),Z1958,Z2793,Z3792⟩,⟨(R u85 Z1158 85),Z2161,(R u57 Z2927 57),Z3955⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4103,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,Z1595,Z2416,Z3319⟩,⟨Z696,(R Z1840 u44 44),Z2641,Z3610⟩,⟨(R u20 Z990 20),Z2011,Z2823,Z3839⟩,⟨(R u96 Z1216 96),(R u124 Z2252 124),(R u57 Z2955 57),(R Z3975 u15 15)⟩⟩,⟨⟨⟨Z335,Z4120,Z335,Z335⟩,(R u101 (R u65 Z1698 65) 101),Z2444,Z3432⟩,⟨(R Z773 u75 75),Z1870,(R u20 Z2666 20),Z3663⟩,⟨(R u85 Z1066 85),Z2048,Z2854,Z3882⟩,⟨(R Z1311 u28 28),(R u101 Z2317 101),(R u57 Z3118 57),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4041 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1490 85),Z2359,Z3194⟩,⟨⟨(R u12 Z471 12),Z4143,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1756,Z2511,Z3514⟩,⟨Z830,(R u37 Z1911 37),Z2764,Z3774⟩,⟨Z1128,Z2117,(R Z2907 u128 128),(R Z3940 u15 15)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4087,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z1542 96),Z2379,(R Z3258 u128 128)⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u15 15),Z4164,(R (R (R Z640 u5 5) u9 9) u15 15),(R (R (R Z640 u5 5) u9 9) u15 15)⟩,Z1809,(R Z2591 u122 122),Z3572⟩,⟨Z903,(R u37 Z1972 37),Z2798,Z3821⟩,⟨(R u85 Z1168 85),(R Z2168 u122 122),(R u121 Z2936 121),Z3960⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4107,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u96 (R u92 Z1637 92) 96),Z2421,Z3325⟩,⟨Z716,(R Z1844 u44 44),Z2645,Z3641⟩,⟨(R (R u20 Z1011 20) u28 28),Z2020,Z2830,Z3861⟩,⟨(R u96 Z1223 96),Z2260,(R u124 (R u121 Z3028 121) 124),(R Z3980 u15 15)⟩⟩,⟨⟨⟨Z366,(R Z4125 u43 43),Z366,Z366⟩,Z1723,(R Z2457 u44 44),Z3437⟩,⟨Z777,(R u37 (R Z1888 u5 5) 37),(R u124 Z2681 124),Z3707⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2053,Z2859,Z3886⟩,⟨(R u27 (R u11 Z1353 11) 27),Z2329,(R u121 Z3138 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4045 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1506,Z2366,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u12 Z475 12),Z4148,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1761,Z2553,Z3521⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1933 101),Z2770,Z3780⟩,⟨(R u21 Z1133 21),(R Z2140 u44 44),(R u57 Z2915 57),Z3947⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4092,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u27 Z1566 27),(R (R Z2404 u15 15) u43 43),(R Z3262 u128 128)⟩,⟨Z648,Z1814,(R Z2615 u59 59),Z3578⟩,⟨(R (R Z933 u84 84) u90 90),(R u101 Z1988 101),Z2803,Z3827⟩,⟨Z1180,Z2217,(R u121 Z2940 121),(R Z3967 u15 15)⟩⟩,⟨⟨⟨Z180,Z4112,Z180,Z180⟩,(R u96 (R u92 Z1649 92) 96),Z2427,Z3333⟩,⟨Z722,Z1850,Z2650,Z3651⟩,⟨(R u21 Z1046 21),Z2029,Z2839,Z3874⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2271 u76 76),(R u124 (R u92 Z3087 92) 124),Z3991⟩⟩,⟨⟨⟨Z402,(R Z4129 u43 43),Z402,Z402⟩,Z1728,Z2462,Z3451⟩,⟨(R u12 Z795 12),(R u101 Z1892 101),(R u124 Z2690 124),Z3713⟩,⟨(R u21 Z1080 21),Z2057,Z2874,(R Z3901 u90 90)⟩,⟨(R u21 Z1449 21),Z2335,Z3155,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4079,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1519,Z2370,Z3214⟩,⟨⟨Z492,Z4153,Z492,Z492⟩,Z1771,Z2565,Z3545⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1938 101),Z2778,Z3786⟩,⟨(R u21 Z1143 21),Z2145,(R u57 Z2923 57),(R Z3951 u43 43)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4099,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1583 96),Z2412,Z3272⟩,⟨(R Z670 u69 69),Z1819,Z2626,Z3598⟩,⟨(R u27 (R u20 Z945 20) 27),(R u101 Z1998 101),Z2812,Z3831⟩,⟨(R u20 Z1194 20),(R Z2221 u75 75),(R u57 Z2951 57),(R (R Z3971 u15 15) u43 43)⟩⟩,⟨⟨⟨Z287,Z4116,Z287,Z287⟩,(R u37 (R u1 Z1672 1) 37),Z2432,Z3341⟩,⟨Z764,Z1865,(R u20 Z2657 20),Z3656⟩,⟨(R u85 Z1061 85),Z2043,Z2849,Z3878⟩,⟨(R (R Z1282 u90 90) u91 91),(R u37 Z2296 37),Z3105,Z3995⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4134,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1735,Z2474,Z3458⟩,⟨Z807,(R u101 Z1898 101),(R u37 (R u21 Z2716 21) 37),Z3758⟩,⟨(R u21 Z1086 21),Z2064,Z2882,Z3907⟩,⟨(R u21 Z1462 21),Z2342,Z3178,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4038 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1481 85),Z2348,Z3183⟩,⟨⟨(R Z455 u75 75),Z4140,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1752,(R Z2487 u128 128),Z3509⟩,⟨Z818,(R u37 Z1908 37),(R u101 (R u85 Z2745 85) 101),Z3763⟩,⟨(R u85 Z1109 85),(R u121 Z2102 121),Z2889,Z3914⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4084 u43 43),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1536,Z2375,(R Z3236 u59 59)⟩,⟨⟨(R u12 (R u11 Z567 11) 12),Z4160,(R u12 (R u11 Z567 11) 12),(R u12 (R u11 Z567 11) 12)⟩,Z1799,Z2583,Z3568⟩,⟨(R u20 Z898 20),(R u37 Z1960 37),Z2794,Z3810⟩,⟨(R u85 Z1159 85),(R Z2164 u122 122),(R u57 Z2928 57),Z3956⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4104 u43 43),(R u12 Z156 12),(R u12 Z156 12)⟩,Z1599,Z2417,Z3321⟩,⟨Z697,Z1841,Z2642,Z3620⟩,⟨(R u20 Z993 20),Z2016,Z2824,Z3840⟩,⟨(R u96 Z1217 96),Z2254,(R u57 Z2956 57),(R Z3976 u15 15)⟩⟩,⟨⟨⟨Z343,Z4122,Z343,Z343⟩,(R u101 (R u65 Z1703 65) 101),Z2449,Z3433⟩,⟨Z774,(R u37 Z1875 37),Z2674,Z3665⟩,⟨(R u85 Z1068 85),Z2050,Z2855,Z3883⟩,⟨(R Z1312 u28 28),(R u101 Z2320 101),(R u57 Z3124 57),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4042 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1493 85),Z2361,Z3204⟩,⟨⟨(R u12 Z472 12),Z4144,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1757,(R u121 Z2516 121),Z3515⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1912 37),Z2766,Z3775⟩,⟨Z1129,Z2135,(R Z2909 u128 128),Z3941⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4088,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1546,Z2382,(R Z3259 u128 128)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u15 15),Z4167,(R (R (R Z644 u5 5) u9 9) u15 15),(R (R (R Z644 u5 5) u9 9) u15 15)⟩,Z1810,(R Z2592 u122 122),Z3574⟩,⟨Z908,(R u101 Z1985 101),Z2799,Z3823⟩,⟨(R u85 Z1169 85),(R Z2169 u122 122),(R u121 Z2937 121),(R Z3961 u15 15)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4108,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u96 (R u92 Z1638 92) 96),Z2424,Z3327⟩,⟨Z718,Z1846,Z2646,Z3644⟩,⟨(R (R u20 Z1013 20) u28 28),Z2022,Z2832,Z3866⟩,⟨(R u96 Z1228 96),(R u124 Z2261 124),(R u121 Z3036 121),(R Z3983 u90 90)⟩⟩,⟨⟨⟨Z378,(R Z4126 u43 43),Z378,Z378⟩,Z1724,(R Z2458 u44 44),Z3439⟩,⟨(R u12 Z788 12),(R u101 Z1889 101),(R u124 Z2684 124),Z3708⟩,⟨Z1076,Z2054,Z2861,Z3896⟩,⟨(R u27 (R u11 Z1358 11) 27),Z2330,(R u121 Z3143 121),Z4004⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4046 u90 90),Z35,Z35⟩,Z1507,Z2367,(R Z3209 u122 122)⟩,⟨⟨Z476,Z4149,Z476,Z476⟩,Z1762,Z2560,Z3522⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1934 101),Z2771,Z3782⟩,⟨(R u21 Z1140 21),(R Z2141 u44 44),(R u57 Z2916 57),Z3948⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4093,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u27 Z1571 27),(R (R Z2408 u15 15) u43 43),Z3263⟩,⟨(R Z666 u69 69),Z1815,(R Z2616 u59 59),Z3579⟩,⟨Z936,(R u101 Z1995 101),Z2804,Z3828⟩,⟨Z1182,(R Z2218 u75 75),(R u121 Z2942 121),(R Z3968 u15 15)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4113,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R (R u96 Z1656 96) u128 128),Z2428,Z3335⟩,⟨Z723,Z1853,(R u20 Z2651 20),Z3652⟩,⟨(R u21 Z1048 21),Z2030,Z2840,Z3875⟩,⟨(R u57 Z1242 57),Z2276,(R u124 (R u92 Z3088 92) 124),Z3992⟩⟩,⟨⟨⟨Z403,(R Z4131 u43 43),Z403,Z403⟩,Z1729,Z2465,Z3452⟩,⟨(R (R Z801 u15 15) u32 32),(R u101 Z1894 101),(R Z2696 u84 84),Z3715⟩,⟨(R u21 Z1081 21),Z2058,Z2875,Z3904⟩,⟨(R u21 Z1452 21),Z2339,Z3158,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4080,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1521 u32 32),Z2371,Z3231⟩,⟨⟨Z503,Z4154,Z503,Z503⟩,(R (R Z1787 u3 3) u43 43),Z2566,Z3550⟩,⟨Z883,(R u101 Z1939 101),Z2790,Z3787⟩,⟨(R u21 Z1144 21),Z2148,(R u57 Z2924 57),Z3952⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4100,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1587 96),Z2413,Z3278⟩,⟨Z671,Z1822,Z2630,Z3601⟩,⟨(R u27 Z954 27),(R u101 Z1999 101),Z2813,Z3832⟩,⟨(R u20 Z1195 20),(R Z2222 u75 75),(R u57 Z2952 57),(R Z3972 u15 15)⟩⟩,⟨⟨⟨Z288,Z4117,Z288,Z288⟩,(R u37 (R u1 Z1677 1) 37),Z2435,Z3372⟩,⟨Z766,Z1866,Z2659,Z3658⟩,⟨(R u85 Z1062 85),Z2045,Z2850,Z3879⟩,⟨Z1305,(R u101 Z2304 101),(R u57 Z3106 57),Z3996⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4135,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1737,(R Z2482 u128 128),Z3471⟩,⟨(R u96 Z811 96),(R u101 Z1901 101),(R u37 (R u21 Z2719 21) 37),Z3759⟩,⟨(R u85 Z1103 85),(R u57 Z2070 57),Z2883,(R Z3908 u43 43)⟩,⟨(R u21 Z1467 21),Z2343,Z3179,Z4015⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

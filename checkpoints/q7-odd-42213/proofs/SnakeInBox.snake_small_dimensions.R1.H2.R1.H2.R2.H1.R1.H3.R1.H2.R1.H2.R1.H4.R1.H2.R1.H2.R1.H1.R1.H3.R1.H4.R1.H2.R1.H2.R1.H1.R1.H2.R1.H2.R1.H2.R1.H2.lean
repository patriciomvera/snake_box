import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2676425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (node (lf 319523) (lf 138552693194836) (lf 319523) (lf 319523)) (lf 4362477601) (lf 15504023779)) (node (node (lf 11342520453) (lf 3359079) (lf 11342520453) (lf 11342520453)) (lf 15637749925) (lf 1044949476048404616) (lf 909419)) (node (node (lf 5704491029) (lf 13087506460) (lf 5704491029) (lf 5704491029)) (lf 11879686313) (lf 6107619411) (lf 8389566549)) (node (node (lf 981886983952629915) (lf 11275165736) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228341787) (lf 1794139) (lf 3514795))) (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 15772450916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1614019) (lf 1044961022799544484)) (node (node (lf 17043571204103) (lf 3473779) (lf 17043571204103) (lf 17043571204103)) (lf 1417261) (lf 1679437) (lf 16980484269)) (node (node (lf 954848892909928580) (lf 13087522846) (lf 954848892909928580) (lf 954848892909928580)) (lf 12550840499) (lf 102762974708232082422267924) (lf 2056315)) (node (node (lf 846764701413228692) (lf 138550545711156) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723839311925) (lf 53332555767885) (lf 3473689))) (node (node (node (lf 13221666949) (lf 3211601) (lf 13221666949) (lf 13221666949)) (lf 56628540153895) (lf 125907840311429) (lf 131407143297191)) (node (node (lf 927828394321764486) (lf 3359103) (lf 927828394321764486) (lf 927828394321764486)) (lf 1433647) (lf 6375989319) (lf 15906709681)) (node (node (lf 118208171532435) (lf 12886237248) (lf 118208171532435) (lf 118208171532435)) (lf 12685058197) (lf 12617996332616565440534) (lf 139105000063164)) (node (node (lf 8191210140627843104910) (lf 117660629778496) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139100905971869) (lf 52232909938719) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3178845) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 127008023044231) (lf 16712016103)) (node (node (lf 5570256915) (lf 116557896908816) (lf 5570256915) (lf 5570256915)) (lf 8781505959783715618958) (lf 1712335) (lf 2056439)) (node (node (lf 1261056276323024904) (lf 1335403) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 12953510057) (lf 6510288983) (lf 991297)) (node (node (lf 6509830161) (lf 15435874371) (lf 6509830161) (lf 6509830161)) (lf 4228309023) (lf 1004422578034032798) (lf 3260715)))) (node (node (node (node (lf 9518817198302440767492) (lf 3522871) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368227) (lf 14362173526) (lf 1368227) (lf 1368227)) (lf 12953575601) (lf 55531981545509)) (node (node (lf 15944059559941) (lf 3506535) (lf 15944059559941) (lf 15944059559941)) (lf 483373) (lf 647245) (lf 1958123)) (node (node (lf 29139004465157) (lf 125354795368476) (lf 29139004465157) (lf 29139004465157)) (lf 106114751733905) (lf 14430150867) (lf 7852433461)) (node (node (lf 51131384569883) (lf 100067638165556) (lf 51131384569883) (lf 51131384569883)) (lf 12819341499) (lf 6376087635) (lf 3326217))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 99517145063557) (lf 15772467302) (lf 99517145063557) (lf 99517145063557)) (lf 1613893) (lf 57731273482279)) (node (node (lf 9961593105863934074886) (lf 3375481) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4094009381) (lf 6241755205) (lf 139104127393965)) (node (node (lf 5838659603) (lf 125354929586206) (lf 5838659603) (lf 5838659603)) (lf 12550824083) (lf 118761551708308) (lf 1007707)) (node (node (lf 1302559) (lf 116560447045686) (lf 1302559) (lf 1302559)) (lf 68723570745373) (lf 68725718556749) (lf 3277083))) (node (node (node (lf 1006706695) (lf 3375445) (lf 1006706695) (lf 1006706695)) (lf 88858040197222780681601030) (lf 56630687948871) (lf 9076843046387410583718)) (node (node (lf 44531361882121) (lf 3506559) (lf 44531361882121) (lf 44531361882121)) (lf 4228243495) (lf 16040730831) (lf 130857723101360)) (node (node (lf 118209782210711) (lf 1597603) (lf 118209782210711) (lf 118209782210711)) (lf 1396149973036711974) (lf 122609976533143) (lf 1007711)) (node (node (lf 2214846493) (lf 12885778496) (lf 2214846493) (lf 2214846493)) (lf 1564735) (lf 6375989279) (lf 3211559))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (lf 57727112224777) (lf 15637995717) (lf 15638257833)) (node (node (lf 12013707411) (lf 9664552976) (lf 12013707411) (lf 12013707411)) (lf 35737416622097) (lf 1712333) (lf 2056419)) (node (node (lf 32437673631771) (lf 16912449571) (lf 32437673631771) (lf 32437673631771)) (lf 16711688373) (lf 8120967257) (lf 8389402689)) (node (node (lf 106113677910173) (lf 1597547) (lf 106113677910173) (lf 106113677910173)) (lf 106115691372719) (lf 6510321697) (lf 3408175)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 125359358771296) (lf 29140078370853) (lf 29140078370853)) (lf 106115557105825) (lf 107598382910851810972958756)) (node (node (lf 86321394720901) (lf 3178861) (lf 86321394720901) (lf 86321394720901)) (lf 1433773) (lf 12175328519692063703106) (lf 68726792429645)) (node (node (lf 99516339626131) (lf 138548935098396) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 14430134419) (lf 16577781975)) (node (node (lf 85835946946058649289785356) (lf 116560312827956) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12550824091) (lf 16846151899) (lf 3293455))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 16644923512) (lf 125906229436549) (lf 125906229436549)) (lf 11953940561512599404548) (lf 13208364209916567371846)) (node (node (lf 113809185431687) (lf 3506553) (lf 113809185431687) (lf 113809185431687)) (lf 11879686309) (lf 14027432133) (lf 7449927727)) (node (node (lf 3691175943) (lf 138549069316126) (lf 3691175943) (lf 3691175943)) (lf 11363464594523139899412) (lf 1761367) (lf 16846119099)) (node (node (lf 86441664369572614550798358) (lf 126456051843126) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021045) (lf 1826911) (lf 3440925))) (node (node (node (lf 4764852231) (lf 3490133) (lf 4764852231) (lf 4764852231)) (lf 96218610196615) (lf 14430101703) (lf 57731273498665)) (node (node (lf 7674638256168252850316) (lf 9663963152) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 91277957943850287122137102) (lf 16040845519) (lf 958515)) (node (node (lf 963870385950048390) (lf 14362632278) (lf 963870385950048390) (lf 963870385950048390)) (lf 11437260579116744491030) (lf 9076798002144061571222) (lf 778303)) (node (node (lf 4362346527) (lf 14227767363) (lf 4362346527) (lf 4362346527)) (lf 35738356211743) (lf 123710025162911) (lf 3375401))) (node (node (node (lf 22541129293829) (lf 3539297) (lf 22541129293829) (lf 22541129293829)) (lf 89464347790445215167578120) (lf 14564335813) (lf 16712016101)) (node (node (lf 14161240211) (lf 86871887822876) (lf 14161240211) (lf 14161240211)) (lf 11215908654132681342992) (lf 1843409) (lf 1859763)) (node (node (lf 87421711769747) (lf 105564391079976) (lf 87421711769747) (lf 87421711769747)) (lf 136352328237236) (lf 15101272279) (lf 3195139)) (node (node (lf 123708011454623) (lf 16913031292) (lf 123708011454623) (lf 123708011454623)) (lf 105015642808479) (lf 1013431976446263456) (lf 3309875)))) (node (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (node (lf 55528088969221) (lf 136354475212896) (lf 55528088969221) (lf 55528088969221)) (lf 565315) (lf 128108474179749)) (node (node (lf 95118293049477) (lf 3285391) (lf 95118293049477) (lf 95118293049477)) (lf 1433763) (lf 1695939) (lf 16980484325)) (node (node (lf 117108525670533) (lf 98966650126366) (lf 117108525670533) (lf 117108525670533)) (lf 3959873587) (lf 51132995510293) (lf 2039929)) (node (node (lf 103914386186389) (lf 126455917625396) (lf 103914386186389) (lf 103914386186389)) (lf 33539064504349) (lf 1126021967331868826) (lf 3277079))) (node (node (node (lf 10000375941) (lf 3260747) (lf 10000375941) (lf 10000375941)) (lf 1368103) (lf 15369674949) (lf 128108608413863)) (node (node (lf 96217938911367) (lf 3391869) (lf 96217938911367) (lf 96217938911367)) (lf 15906218149) (lf 15906480269) (lf 16040714415)) (node (node (lf 47832447049751) (lf 12080930868) (lf 47832447049751) (lf 47832447049751)) (lf 93091568025196665124454420) (lf 12617996333166656897094) (lf 68727732019293)) (node (node (lf 88521357582479) (lf 138550679928886) (lf 88521357582479) (lf 88521357582479)) (lf 106115557073053) (lf 53332690001951) (lf 3440927))) (node (node (node (lf 10134560903) (lf 3473751) (lf 10134560903) (lf 10134560903)) (lf 127005875364007) (lf 14430036103) (lf 15638257893)) (node (node (lf 1543675923) (lf 100065222246416) (lf 1543675923) (lf 1543675923)) (lf 11745419407) (lf 53331750395921) (lf 811091)) (node (node (lf 5972877321) (lf 15302156388) (lf 5972877321) (lf 5972877321)) (lf 9076653868811560468630) (lf 1777753) (lf 1024121)) (node (node (lf 4362346525) (lf 15033172035) (lf 4362346525) (lf 4362346525)) (lf 34638576148511) (lf 1008928926708973774) (lf 3522857))) (node (node (node (lf 9731907719) (lf 3391845) (lf 9731907719) (lf 9731907719)) (lf 11879653543) (lf 14564237449) (lf 1908905)) (node (node (lf 3556941843) (lf 98966515908636) (lf 3556941843) (lf 3556941843)) (lf 106114751783057) (lf 1728595) (lf 8121131109)) (node (node (lf 102815008776339) (lf 117659019165736) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 136904298930389) (lf 3293443)) (node (node (lf 123708011454609) (lf 126458065109076) (lf 123708011454609) (lf 123708011454609)) (lf 860289795624386718) (lf 123709555343520) (lf 3473717))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 286725) (lf 286725)) (node (lf 417827) (lf 123159664394326) (lf 417827) (lf 417827)) (lf 11806208975238779502624) (lf 8634112179769926238370)) (node (node (lf 11342585993) (lf 3408231) (lf 11342585993) (lf 11342585993)) (lf 11879653513) (lf 1044953874094915720) (lf 876643)) (node (node (lf 3556941829) (lf 116558702215196) (lf 3556941829) (lf 3556941829)) (lf 106114751766673) (lf 5839151123) (lf 8389566517)) (node (node (lf 981886983818403986) (lf 15771959336) (lf 981886983818403986) (lf 981886983818403986)) (lf 8254906427) (lf 6376104027) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 136354743648356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1630403) (lf 1062975421309026468)) (node (node (lf 25840603766799) (lf 3506547) (lf 25840603766799) (lf 25840603766799)) (lf 3288703013) (lf 5436448837) (lf 15906480301)) (node (node (lf 1237015) (lf 116558836432926) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 102762974726246480931749908) (lf 1024123)) (node (node (lf 846764701413228684) (lf 105565330604086) (lf 846764701413228684) (lf 846764701413228684)) (lf 33538661785629) (lf 68725987057749) (lf 3490073))) (node (node (node (lf 13221798021) (lf 3244369) (lf 13221798021) (lf 13221798021)) (lf 56627600613383) (lf 125908377182341) (lf 9076870068535266394310)) (node (node (lf 927837190414786694) (lf 3383707) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288719399) (lf 7449731143) (lf 130857723298000)) (node (node (lf 118209782145171) (lf 548899) (lf 118209782145171) (lf 118209782145171)) (lf 12148056213) (lf 122610110881943) (lf 16980590780)) (node (node (lf 8191210140627843072142) (lf 123158187999296) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139100905906333) (lf 6376054863) (lf 3195173))) (node (node (node (lf 11208417415) (lf 3277149) (lf 11208417415) (lf 11208417415)) (lf 22542605918217) (lf 8486466157489704943750) (lf 1908967)) (node (node (lf 82814444134824463330082835) (lf 117657408552976) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 15101206735) (lf 2023651)) (node (node (lf 1261056276323008520) (lf 1925283) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 16711688375) (lf 8120901719) (lf 794689)) (node (node (lf 6510092321) (lf 15436636262) (lf 6510092321) (lf 6510092321)) (lf 4228243487) (lf 1843297) (lf 3309867)))) (node (node (node (node (lf 1106053) (lf 3178813) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 15772336214) (lf 1466531) (lf 1466531)) (lf 12953575585) (lf 57731139018789)) (node (node (lf 24740957921293) (lf 3539303) (lf 24740957921293) (lf 24740957921293)) (lf 385059) (lf 745549) (lf 1925347)) (node (node (lf 46731190509573) (lf 126454307012636) (lf 46731190509573) (lf 46731190509573)) (lf 12953460905) (lf 14698586323) (lf 16712130791)) (node (node (lf 51129505521685) (lf 105565196386356) (lf 51129505521685) (lf 51129505521685)) (lf 12685107355) (lf 6376087579) (lf 3178765))) (node (node (node (lf 2483200005) (lf 3211591) (lf 2483200005) (lf 2483200005)) (node (lf 125906229469349) (lf 136354877866086) (lf 125906229469349) (lf 125906229469349)) (lf 55531042086981) (lf 57731273252903)) (node (node (lf 9961593105864873598982) (lf 3408249) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7315234853) (lf 7315497029) (lf 9298226494919463764140)) (node (node (lf 2080563207) (lf 126454441230366) (lf 2080563207) (lf 2080563207)) (lf 6863008549520194945170) (lf 972894631594852500) (lf 8255135803)) (node (node (lf 52229017165847) (lf 117659958689846) (lf 52229017165847) (lf 52229017165847)) (lf 95509714830349899919622172) (lf 51132995575837) (lf 3326235))) (node (node (node (lf 1543577607) (lf 3391829) (lf 1543577607) (lf 1543577607)) (lf 88859811084653856798556166) (lf 56630687883271) (lf 9076870068535266164902)) (node (node (lf 82209907356971112272592904) (lf 3539327) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 7449468967) (lf 14027448463) (lf 130857454665904)) (node (node (lf 118209782145159) (lf 14227767331) (lf 118209782145159) (lf 118209782145159)) (lf 1396149973036711958) (lf 135804653068439) (lf 1007679)) (node (node (lf 18144022470673) (lf 15772155968) (lf 18144022470673) (lf 18144022470673)) (lf 35738356244535) (lf 123710025195735) (lf 3227943))) (node (node (node (lf 1140924423) (lf 3375457) (lf 1140924423) (lf 1140924423)) (lf 57727649128457) (lf 14564335815) (lf 16712016101)) (node (node (lf 14161191059) (lf 15771762704) (lf 14161191059) (lf 14161191059)) (lf 35737416605737) (lf 14027432081) (lf 2056403)) (node (node (lf 50029859676187) (lf 16912769148) (lf 50029859676187) (lf 50029859676187)) (lf 16711590057) (lf 123709622509781) (lf 8120967233)) (node (node (lf 123705863954589) (lf 16643981379) (lf 123705863954589) (lf 123705863954589)) (lf 106115691372703) (lf 106389051217826615441096736) (lf 3178801)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 126458870415456) (lf 55528357437477) (lf 55528357437477)) (lf 12953460897) (lf 107598678058756990325784612)) (node (node (lf 112709673787525) (lf 3244397) (lf 112709673787525) (lf 112709673787525)) (lf 1417379) (lf 1695949) (lf 68726792429613)) (node (node (lf 117108525670547) (lf 10603487262) (lf 117108525670547) (lf 117108525670547)) (lf 3691421747) (lf 14698569875) (lf 16577781943)) (node (node (lf 85837127537679366701088780) (lf 117659824472116) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 16845856923) (lf 14967070875) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3162443) (lf 10000343173) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 16912449643) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14295867589) (lf 13208364209916567371814)) (node (node (lf 96217938927759) (lf 3539321) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 15906513101) (lf 7449731119)) (node (node (lf 5838659591) (lf 11274616867) (lf 5838659591) (lf 5838659591)) (lf 11363716799950764785700) (lf 48934106488855) (lf 1135045110511911098)) (node (node (lf 86441664369572614550765582) (lf 12214689846) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100906021021) (lf 6510338139) (lf 3490077))) (node (node (node (lf 2617434119) (lf 3539285) (lf 2617434119) (lf 2617434119)) (lf 127005338443943) (lf 15503843527) (lf 66527500754985)) (node (node (lf 7674638256168252850312) (lf 10939924496) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702695) (lf 14966972559) (lf 1007715)) (node (node (lf 963870386419851398) (lf 15033172003) (lf 963870386419851398) (lf 963870386419851398)) (lf 12819292327) (lf 9076770979996205891734) (lf 8255168575)) (node (node (lf 6509830175) (lf 14228676692) (lf 6509830175) (lf 6509830175)) (lf 4362592311) (lf 123710025097375) (lf 3408169))) (node (node (node (lf 2751537157) (lf 3195235) (lf 2751537157) (lf 2751537157)) (lf 10920940888539839889416) (lf 15638077637) (lf 15638241449)) (node (node (lf 7748434236364146507923) (lf 10469269532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783081) (lf 15101206673) (lf 1728691)) (node (node (lf 102815008792731) (lf 11274838056) (lf 102815008792731) (lf 102815008792731)) (lf 136351657132200) (lf 136904298930391) (lf 3227907)) (node (node (lf 106113677893777) (lf 117661971955796) (lf 106113677893777) (lf 106113677893777)) (lf 864796144299327646) (lf 123709958062240) (lf 3375413)))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 138553498501216) (lf 55528894341157) (lf 55528894341157)) (lf 581699) (lf 130307497435301)) (node (node (lf 112710479093893) (lf 3482023) (lf 112710479093893) (lf 112710479093893)) (lf 1532079) (lf 1794255) (lf 15906676941)) (node (node (lf 117110136348821) (lf 100066161770526) (lf 117110136348821) (lf 117110136348821)) (lf 3691405331) (lf 102762974726248130400632900) (lf 8121032793)) (node (node (lf 103914654638229) (lf 12080472116) (lf 103914654638229) (lf 103914654638229)) (lf 68723570860085) (lf 53332555817045) (lf 3375385))) (node (node (node (lf 11074117765) (lf 3293515) (lf 11074117765) (lf 11074117765)) (lf 30239724216359) (lf 14295801989) (lf 131407143526599)) (node (node (lf 113810124955783) (lf 3416479) (lf 113810124955783) (lf 113810124955783)) (lf 12684992653) (lf 1062963875027648652) (lf 1076488969238724782)) (node (node (lf 47832446984199) (lf 12214255651) (lf 47832446984199) (lf 47832446984199)) (lf 11363716799950764670996) (lf 12617996333166656897046) (lf 8389369917)) (node (node (lf 122606218076311) (lf 12885450816) (lf 122606218076311) (lf 122606218076311)) (lf 139101174472877) (lf 6510338127) (lf 3490079))) (node (node (node (lf 11208302727) (lf 3490135) (lf 11208302727) (lf 11208302727)) (lf 127005875298439) (lf 15503777927) (lf 136904835916005)) (node (node (lf 1812111379) (lf 105562780467216) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 1513262256791076940) (lf 811059)) (node (node (lf 1261025489326342152) (lf 15435874339) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 12953510069) (lf 53332287348821) (lf 1024097)) (node (node (lf 6509830173) (lf 15033983072) (lf 6509830173) (lf 6509830173)) (lf 4228341815) (lf 1008928926708973726) (lf 3162411))) (node (node (node (lf 11342520455) (lf 3457381) (lf 11342520455) (lf 11342520455)) (lf 15637749927) (lf 15637979273) (lf 16712016041)) (node (node (lf 5704425491) (lf 100066027552796) (lf 5704425491) (lf 5704425491)) (lf 12953460911) (lf 5839167571) (lf 8121131093)) (node (node (lf 120409073901723) (lf 123156577386536) (lf 120409073901723) (lf 120409073901723)) (lf 4228358203) (lf 16711885013) (lf 3326211)) (node (node (lf 864779649745649808) (lf 14227955796) (lf 864779649745649808) (lf 864779649745649808)) (lf 1581121) (lf 1859683) (lf 3506485))))) (node (node (node (node (node (lf 548869) (lf 3473719) (lf 548869) (lf 548869)) (node (lf 811043) (lf 125358687682646) (lf 811043) (lf 811043)) (lf 12953575613) (lf 1876069)) (node (node (lf 756683911430455428) (lf 3424615) (lf 756683911430455428) (lf 756683911430455428)) (lf 8560081976655523119240) (lf 1044953874766020744) (lf 1007723)) (node (node (lf 5704425477) (lf 117658213859356) (lf 5704425477) (lf 5704425477)) (lf 12953460909) (lf 6107586579) (lf 7852564565)) (node (node (lf 981886983952621714) (lf 136350717116456) (lf 981886983952621714) (lf 981886983952621714)) (lf 3959840795) (lf 8255152219) (lf 3383707))) (node (node (node (lf 2483101701) (lf 3260741) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 138553766936676) (lf 99517413531813) (lf 99517413531813)) (lf 1728707) (lf 1062977070777794724)) (node (node (lf 43432789811215) (lf 3539315) (lf 43432789811215) (lf 43432789811215)) (lf 4094042157) (lf 7315529805) (lf 139104127590605)) (node (node (lf 2080563219) (lf 117658348077086) (lf 2080563219) (lf 2080563219)) (lf 12550856883) (lf 102762974726248130400518164) (lf 8389615707)) (node (node (lf 846763051944411276) (lf 12214362166) (lf 846763051944411276) (lf 846763051944411276)) (lf 68723570810925) (lf 53332555767837) (lf 3522841))) (node (node (node (lf 7231862348606289805445) (lf 3342673) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 8412670172895966150788) (lf 9076870068535266394278)) (node (node (lf 927837191354310790) (lf 3408255) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228259887) (lf 7449862223) (lf 130857723297968)) (node (node (lf 100615985488007) (lf 1597475) (lf 100615985488007) (lf 100615985488007)) (lf 846776247694688404) (lf 122609976631495) (lf 139105000063164)) (node (node (lf 8191210140077751713934) (lf 125357211287616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 7084401006900703232156) (lf 52232641437727) (lf 3326245))) (node (node (node (lf 13355901063) (lf 3293533) (lf 13355901063) (lf 13355901063)) (lf 57727112241189) (lf 14027382981) (lf 15638257833)) (node (node (lf 10134659219) (lf 123154966773776) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 123709085573265) (lf 2023635)) (node (node (lf 1269787) (lf 16643981347) (lf 1269787) (lf 1269787)) (lf 16711606441) (lf 6510288981) (lf 8389599329)) (node (node (lf 87046201075363972919820304) (lf 876611) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115691405495) (lf 53332690051105) (lf 3326251)))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 1204357) (lf 1204357)) (node (lf 1859747) (lf 136353804124246) (lf 1859747) (lf 1859747)) (lf 12953559217) (lf 107598678076773038304280644)) (node (node (lf 42333143965709) (lf 3178857) (lf 42333143965709) (lf 42333143965709)) (lf 876603) (lf 745551) (lf 2056427)) (node (node (lf 46732801187861) (lf 10469859356) (lf 46732801187861) (lf 46732801187861)) (lf 11879653521) (lf 14295916691) (lf 16712130775)) (node (node (lf 51131384602653) (lf 12080144436) (lf 51131384602653) (lf 51131384602653)) (lf 12819325083) (lf 8255135771) (lf 3244301))) (node (node (node (lf 4630683653) (lf 3227975) (lf 4630683653) (lf 4630683653)) (node (lf 125905424130181) (lf 138553901154406) (lf 125905424130181) (lf 125905424130181)) (lf 55531042021381) (lf 56631493189671)) (node (node (lf 87420906365063) (lf 3449251) (lf 87420906365063) (lf 87420906365063)) (lf 7315365933) (lf 5167947789) (lf 1957999)) (node (node (lf 3691241495) (lf 10604077086) (lf 3691241495) (lf 3691241495)) (lf 1482805) (lf 117112082825364) (lf 16980599003)) (node (node (lf 52231030448159) (lf 123157516910646) (lf 52231030448159) (lf 52231030448159)) (lf 106115557187741) (lf 68725718556701) (lf 3375389))) (node (node (node (lf 2617319431) (lf 3424597) (lf 2617319431) (lf 2617319431)) (lf 88859811120685952352403462) (lf 12027664488512300269574) (lf 1908841)) (node (node (lf 82209907429036952849055752) (lf 85771570872336) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228243471) (lf 14966972615) (lf 129757943038128)) (node (node (lf 819742003734659206) (lf 14228414548) (lf 819742003734659206) (lf 819742003734659206)) (lf 1396146124410372118) (lf 9076798002144061571270) (lf 909407)) (node (node (lf 53328528793629) (lf 136352327729216) (lf 53328528793629) (lf 53328528793629)) (lf 4362592315) (lf 123710025195679) (lf 3309863))) (node (node (node (lf 2751537159) (lf 3408225) (lf 2751537159) (lf 2751537159)) (lf 10920688686960707141640) (lf 15638077639) (lf 1908965)) (node (node (lf 10403111059) (lf 136349106503696) (lf 10403111059) (lf 10403111059)) (lf 26941055115281) (lf 15101206733) (lf 2056371)) (node (node (lf 10404369013426501156891) (lf 98967321215016) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16711688361) (lf 14564384981) (lf 3162371)) (node (node (lf 106113677910161) (lf 16644595832) (lf 106113677910161) (lf 106113677910161)) (lf 106115691307167) (lf 123710025179297) (lf 3211569)))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 29139809902597) (lf 15033262176) (lf 29139809902597) (lf 29139809902597)) (lf 869299194305052832) (lf 107598678076771388835266596)) (node (node (lf 95118293082253) (lf 3309933) (lf 95118293082253) (lf 95118293082253)) (lf 1532077) (lf 1679555) (lf 13429720636300764741676)) (node (node (lf 117110136283283) (lf 10940039198) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 8043744303020015894674) (lf 16577650871)) (node (node (lf 85837127663781805736280084) (lf 123157382692916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9224227824150620029082) (lf 14698569883) (lf 3457297))) (node (node (node (lf 11074084997) (lf 3195211) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 16913358972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15369609413) (lf 13208337187768711561254)) (node (node (lf 113810124972175) (lf 3187075) (lf 113810124972175) (lf 113810124972175)) (lf 12684992677) (lf 15906480325) (lf 16040911055)) (node (node (lf 5838921751) (lf 11275624488) (lf 5838921751) (lf 5838921751)) (lf 11363716799950764785684) (lf 52232641470535) (lf 2072701)) (node (node (lf 88521357615255) (lf 15772074038) (lf 88521357615255) (lf 88521357615255)) (lf 106115557138589) (lf 53332690001999) (lf 3522845))) (node (node (node (lf 4764917767) (lf 3359063) (lf 4764917767) (lf 4764917767)) (lf 127005875314855) (lf 13893165191) (lf 66527500738601)) (node (node (lf 7674638256168252833928) (lf 92368640737296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 8781650092566125265038) (lf 1007699)) (node (node (lf 1543675913) (lf 15033720928) (lf 1543675913) (lf 1543675913)) (lf 12819292311) (lf 9076798002144061472918) (lf 7449862207)) (node (node (lf 53330676293663) (lf 14362001475) (lf 53330676293663) (lf 53330676293663)) (lf 4362592303) (lf 122610245099679) (lf 3457321))) (node (node (node (lf 2751602697) (lf 3342691) (lf 2751602697) (lf 2751602697)) (lf 10920940892388331929608) (lf 14027366537) (lf 2040041)) (node (node (lf 1220629) (lf 10940022812) (lf 1220629) (lf 1220629)) (lf 97318524493969) (lf 1712273) (lf 1126035161941164210)) (node (node (lf 120407194837147) (lf 13087604776) (lf 120407194837147) (lf 120407194837147)) (lf 136352328237224) (lf 16711885015) (lf 3252619)) (node (node (lf 123705863938193) (lf 123159530176596) (lf 123705863938193) (lf 123705863938193)) (lf 864796144299262110) (lf 123709957996704) (lf 3391797)))) (node (node (node (node (lf 873787397950718084) (lf 3547567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275589) (lf 126459138850916) (lf 55528894275589) (lf 55528894275589)) (lf 680003) (lf 1062977070778040516)) (node (node (lf 918828891648401540) (lf 3359091) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532067) (lf 1794243) (lf 15906676909)) (node (node (lf 117110136283269) (lf 105563719991326) (lf 117110136283269) (lf 117110136283269)) (lf 92484965266054652776169490) (lf 102762089264516544363790356) (lf 1693419988130267224)) (node (node (lf 103914654638221) (lf 15772057652) (lf 103914654638221) (lf 103914654638221)) (lf 35738221977645) (lf 68725718605909) (lf 3408153))) (node (node (node (lf 13221601413) (lf 3342667) (lf 13221601413) (lf 13221601413)) (lf 56628003282983) (lf 15369543813) (lf 127008828350631)) (node (node (lf 113811198697607) (lf 3441021) (lf 113811198697607) (lf 113811198697607)) (lf 15906349229) (lf 1695823) (lf 16040960209)) (node (node (lf 84023517546408279781031942) (lf 12215148598) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12148170917) (lf 12617969311018801217558) (lf 114852565098911132447113276)) (node (node (lf 7010483411371519295630) (lf 13087801408) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139101174472861) (lf 6510338079) (lf 3522847))) (node (node (node (lf 13355786375) (lf 3539287) (lf 13355786375) (lf 13355786375)) (lf 6715398561535624495238) (lf 127008023109831) (lf 15638257893)) (node (node (lf 1812127763) (lf 9664225296) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 1513254010252525584) (lf 679987)) (node (node (lf 1261056276323024916) (lf 15436374118) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 12282405033) (lf 66526426882133) (lf 1024065)) (node (node (lf 53330676293661) (lf 15301640259) (lf 53330676293661) (lf 53330676293661)) (lf 34638307647519) (lf 1008928926708908190) (lf 3195179))) (node (node (node (lf 92918464454789) (lf 3506533) (lf 92918464454789) (lf 92918464454789)) (lf 11879653541) (lf 1044953874766020804) (lf 1925227)) (node (node (lf 29139004465171) (lf 105563585773596) (lf 29139004465171) (lf 29139004465171)) (lf 11879702673) (lf 6107603027) (lf 8121131061)) (node (node (lf 837756402579759250) (lf 125355600674856) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124083) (lf 16711950553) (lf 3350935)) (node (node (lf 1335331) (lf 15772319828) (lf 1335331) (lf 1335331)) (lf 35738356260897) (lf 6913040483) (lf 3522869))))) (node (node (node (node (node (lf 155655) (lf 3506487) (lf 155655) (lf 155655)) (node (lf 1351843) (lf 126458199326806) (lf 1351843) (lf 1351843)) (lf 106115691421857) (lf 57731139264549)) (node (node (lf 1155085) (lf 3457383) (lf 1155085) (lf 1155085)) (lf 368675) (lf 1044953874766004360) (lf 1941739)) (node (node (lf 5704687637) (lf 123155772080156) (lf 5704687637) (lf 5704687637)) (lf 11879686289) (lf 102157552558725185994768402) (lf 7852564533)) (node (node (lf 1286173) (lf 138549740404776) (lf 1286173) (lf 1286173)) (lf 8254873627) (lf 6241869851) (lf 3178761))) (node (node (node (lf 4630585349) (lf 3293509) (lf 4630585349) (lf 4630585349)) (node (lf 125905692598437) (lf 15435915366) (lf 125905692598437) (lf 125905692598437)) (lf 1859779) (lf 1892455)) (node (node (lf 43433863667727) (lf 3252619) (lf 43433863667727) (lf 43433863667727)) (lf 7315267629) (lf 5436448781) (lf 139104127590573)) (node (node (lf 3691175955) (lf 123155906297886) (lf 3691175955) (lf 3691175955)) (lf 12282388627) (lf 118761551708356) (lf 8389615675)) (node (node (lf 846764701413179532) (lf 13087719478) (lf 846764701413179532) (lf 846764701413179532)) (lf 68723570810909) (lf 68725987057741) (lf 3244315))) (node (node (node (lf 1105927) (lf 3277139) (lf 1105927) (lf 1105927)) (lf 56628540137479) (lf 1630279) (lf 8781695141208057757862)) (node (node (lf 26939175837705) (lf 3441023) (lf 26939175837705) (lf 26939175837705)) (lf 7449485359) (lf 14966989007) (lf 1071986469257216176)) (node (node (lf 118208171532423) (lf 1335363) (lf 118208171532423) (lf 118208171532423)) (lf 1499191) (lf 122609976631447) (lf 16980476092)) (node (node (lf 1318945) (lf 126456722931776) (lf 1318945) (lf 1318945)) (lf 9298010295745849426076) (lf 6376054815) (lf 3162407))) (node (node (node (lf 13356032135) (lf 3342685) (lf 13356032135) (lf 13356032135)) (lf 57727112241161) (lf 14564253893) (lf 16712016103)) (node (node (lf 10403094675) (lf 125353990062096) (lf 10403094675) (lf 10403094675)) (lf 26941189333009) (lf 15101206733) (lf 2023603)) (node (node (lf 17044376608787) (lf 16644333688) (lf 17044376608787) (lf 17044376608787)) (lf 12953493673) (lf 8120901717) (lf 8389599297)) (node (node (lf 88521357631633) (lf 1925187) (lf 88521357631633) (lf 88521357631633)) (lf 106115691405471) (lf 6510321753) (lf 3391789)))) (node (node (node (node (lf 1335429) (lf 3309885) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 138552827412566) (lf 1351717) (lf 1351717)) (lf 12953559201) (lf 107598678076773038304280612)) (node (node (lf 9887797121270329483268) (lf 3211625) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10994736881380318609442) (lf 876635) (lf 1941613)) (node (node (lf 46732801122309) (lf 136349911810076) (lf 46732801122309) (lf 46732801122309)) (lf 12953460881) (lf 14698602707) (lf 16712130743)) (node (node (lf 51131384569869) (lf 13087703092) (lf 51131384569869) (lf 51131384569869)) (lf 16845889723) (lf 104576584825608357357961242) (lf 3211535))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 16643981419) (lf 125906229502117) (lf 125906229502117)) (lf 11953868503918561476612) (lf 61029808136231)) (node (node (lf 96216999387271) (lf 3473785) (lf 96216999387271) (lf 96216999387271)) (lf 90673421238059478307602444) (lf 7315628109) (lf 7449927759)) (node (node (lf 5838725143) (lf 136350046027806) (lf 5838725143) (lf 5838725143)) (lf 33538661834789) (lf 118761551593620) (lf 16980598971)) (node (node (lf 34636696870935) (lf 125356540198966) (lf 34636696870935) (lf 34636696870935)) (lf 139101174472891) (lf 105181121531399715726917660) (lf 3391773))) (node (node (node (lf 4764803079) (lf 3473749) (lf 4764803079) (lf 4764803079)) (lf 100617059377319) (lf 12027736546106338197510) (lf 66527500755045)) (node (node (lf 7674638247921714299016) (lf 86871082516496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449600047) (lf 16040714439) (lf 958547)) (node (node (lf 963870386419851410) (lf 14362001443) (lf 963870386419851410) (lf 963870386419851410)) (lf 1396149973036613654) (lf 8191327264458147414166) (lf 909375)) (node (node (lf 2214846481) (lf 138551351017536) (lf 2214846481) (lf 2214846481)) (lf 35738356211759) (lf 123710025162959) (lf 3326247))) (node (node (node (lf 1140924421) (lf 3514795) (lf 1140924421) (lf 1140924421)) (lf 10920940892388331929636) (lf 15637995657) (lf 15638241449)) (node (node (lf 12013756563) (lf 138548129792016) (lf 12013756563) (lf 12013756563)) (lf 35737416572945) (lf 123709085556881) (lf 1859795)) (node (node (lf 10404369013426501148690) (lf 100066832859176) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105565331554472) (lf 136903762043093) (lf 3187075)) (node (node (lf 123705863954577) (lf 16912449603) (lf 123705863954577) (lf 123705863954577)) (lf 105015911309471) (lf 123709958062288) (lf 3277107)))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 15772418144) (lf 55528894308389) (lf 55528894308389)) (lf 1597507) (lf 107598678076773038304034852)) (node (node (lf 112711552868493) (lf 3342701) (lf 112711552868493) (lf 112711552868493)) (lf 1925293) (lf 1794253) (lf 13429788191944845393964)) (node (node (lf 99516339626117) (lf 92369580261406) (lf 99516339626117) (lf 99516339626117)) (lf 3557187603) (lf 1744981) (lf 1117028512710705334)) (node (node (lf 85837127663781805736230924) (lf 125356405981236) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1548349) (lf 16846119067) (lf 3490067))) (node (node (node (lf 13221568645) (lf 3244363) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 138555109113976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13758931077) (lf 131407277777063)) (node (node (lf 113811198713999) (lf 3219847) (lf 113811198713999) (lf 113811198713999)) (lf 11611185293) (lf 13758931085) (lf 16040911023)) (node (node (lf 47832446984211) (lf 12080021539) (lf 47832446984211) (lf 47832446984211)) (lf 11363716796102272647188) (lf 52232641372183) (lf 8389615677)) (node (node (lf 122606352326811) (lf 136351656640566) (lf 122606352326811) (lf 122606352326811)) (lf 139101174472885) (lf 6510338135) (lf 3359007))) (node (node (node (lf 4765048839) (lf 3408215) (lf 4765048839) (lf 4765048839)) (lf 100617059360903) (lf 15503909063) (lf 1621353597059760168)) (node (node (lf 1204243) (lf 98965710602256) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 53331750412305) (lf 1007667)) (node (node (lf 2214780937) (lf 15301640227) (lf 2214780937) (lf 2214780937)) (lf 12282290327) (lf 9076798001593970114710) (lf 1720442135247568958)) (node (node (lf 2214830097) (lf 14362894422) (lf 2214830097) (lf 2214830097)) (lf 4362592287) (lf 122609976598687) (lf 3506473))) (node (node (node (lf 9740061023700435124228) (lf 3375461) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 10920940892388331913224) (lf 15638143173) (lf 16712016041)) (node (node (lf 1946329107) (lf 92369446043676) (lf 1946329107) (lf 1946329107)) (lf 11879702697) (lf 15101206673) (lf 8389599349)) (node (node (lf 120409073885339) (lf 116559507521576) (lf 120409073885339) (lf 120409073885339)) (lf 136352328220840) (lf 15101272277) (lf 3260675)) (node (node (lf 123708011454621) (lf 125358553464916) (lf 123708011454621) (lf 123708011454621)) (lf 864796144030826654) (lf 1013431976446263456) (lf 3424565)))) (node (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 15301697636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 811075) (lf 1062977070778040484)) (node (node (lf 918828892453707908) (lf 3391859) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053944579064430754) (lf 1053962173398220994) (lf 16980484301)) (node (node (lf 810733704834072708) (lf 10603749406) (lf 810733704834072708) (lf 810733704834072708)) (lf 12282405043) (lf 102762974726248130400632852) (lf 136905708339416)) (node (node (lf 6936696433977169445004) (lf 136351522422836) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738221977629) (lf 51133398294557) (lf 3424537))) (node (node (node (lf 11074183301) (lf 3178833) (lf 11074183301) (lf 11074183301)) (lf 30239321546759) (lf 125908377247941) (lf 135805726941383)) (node (node (lf 113811198828687) (lf 3539325) (lf 113811198828687) (lf 113811198828687)) (lf 15906218125) (lf 7449747535) (lf 16040960177)) (node (node (lf 100615985488019) (lf 12885426211) (lf 100615985488019) (lf 100615985488019)) (lf 12685058213) (lf 12617996333166656798742) (lf 16980590828)) (node (node (lf 8191210140627843104918) (lf 116561118134336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971885) (lf 6376087639) (lf 3211553))) (node (node (node (lf 10134610055) (lf 3359067) (lf 10134610055) (lf 10134610055)) (lf 8486285992611741450374) (lf 118211393151111) (lf 128108608659625)) (node (node (lf 3422740499) (lf 13087408144) (lf 3422740499) (lf 3422740499)) (lf 16040452239) (lf 15101206735) (lf 13651140117477859147826)) (node (node (lf 1261056275651919880) (lf 1925155) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 16711606453) (lf 5973401685) (lf 991329)) (node (node (lf 4362346513) (lf 15302418532) (lf 4362346513) (lf 4362346513)) (lf 4228309039) (lf 1008928926440472734) (lf 3244331))) (node (node (node (lf 9731907717) (lf 3539301) (lf 9731907717) (lf 9731907717)) (lf 11342749833) (lf 972891882010476680) (lf 893035)) (node (node (lf 3557007381) (lf 10469531676) (lf 3557007381) (lf 3557007381)) (lf 106114751766697) (lf 5704933395) (lf 8389566565)) (node (node (lf 981871590655615122) (lf 126455112319016) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228341811) (lf 1117015867454570708) (lf 3416479)) (node (node (lf 303139) (lf 136353669906516) (lf 303139) (lf 303139)) (lf 35738221944865) (lf 106993846205060452603936802) (lf 3359031))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e251cc4fb0a75 0x215429f4a3b9176 0x58451ec79b0f0a 0x290625b809c947f) (w 0x1c24521c1070669 0x230c42a4a458626 0x292646187fe948f 0x5741a58a4b8f36)) (q (w 0x293e0838a4d8626 0xd2245cc8bb1171 0x88414783df0476 0x1dbc3ba87c10fbe) (w 0x2946004876d0ee6 0x294e09a855f02b9 0x127c04f80b1019d 0x2956523879a8163))) (q (q (w 0x173424f4a578a76 0x1b7429d4a598ba6 0x2976189834a94b7 0x230c4604a5f8272) (w 0x298613f83449183 0x298e0b88111033d 0x153e2a786e50aa9 0x14aa2aac5cf08a2)) (q (w 0x1bac532c11d0876 0x29a607f833494cf 0x1d5a369c6d30ead 0x1a644cb4a6b8daa) (w 0x1b8439f4a6d9342 0x273c0f8893094df 0xfb414f4a719436 0x17f43184a7387ce)))) (q (q (q (w 0x267c2bd899094eb 0x27342bd89be94ef 0x1ebe45d87ae94f3 0x29ee42a88c31091) (w 0x286449781f11399 0x1b4e369863094fb 0x29fe3fb88ad0f61 0x148240ac8bb1029)) (q (w 0x157429c8a8194f6 0x1b7a541c4fb0df6 0x1fda44ec785113a 0x226c42c47f7915a) (w 0x1fca543c887150b 0x22ec4254a899492 0x25c433989c49517 0x2a3e34c861c951b))) (q (q (w 0xce60cb8a7f0671 0xcc420188150fe9 0x16341c3816e902b 0x163622b8552870f) (w 0x1ec4426c8ad1099 0x1542548c1970a46 0x10cc2934a938ba2 0x2a5e22c854e952b)) (q (w 0x121254cc64f1421 0x1fdc19d4a9b89e2 0x205420186d1102e 0xbfe17f829e902b) (w 0x17e240bc7ff0691 0xc4c19b4a9d89e2 0xcec3688330953f 0xcee34c87468663))))) (q (q (q (q (w 0x20ea3d9c7810f65 0xa3c24887e310d2 0x2a8e3ad8a369543 0x1d0a552c4590039) (w 0x1b3c2924aa7876e 0xe5c3a1451d8a3a 0xa3c3be87e48a4b 0x1fd445d88aa8fcb)) (q (w 0x2aae28485289553 0x1d0a556c6db0c25 0x1cbc14f4aaf8782 0x2ace45d87f49563) (w 0x27b64b389ed0039 0x1fea55ac69f0e8d 0x2ae64288ab790de 0x2af62908abb866e))) (q (q (w 0x2afe43d889b109d 0x2142560c6130a42 0x1c2455e485190de 0x2a962118aa4957b) (w 0x1d1a561c6f30aa5 0x2a2c4554ac58d1e 0x2b262e58a96958f 0x1b0a440c8c31101)) (q (w 0x1cb42cc4acb8d32 0x2b3e36e8520959b 0x270a3f1c7e3051d 0x133c35d4ad18ec2) (w 0x2b5625a86c295a7 0x1b3256bc30b0d95 0x1d0a56cc6a10602 0x1dfc4004adb8dc2)))) (q (q (q (w 0x2b7618987f50696 0x7256fc6fd153e 0xd3a490c9151242 0x1fdc45e4ae187a6) (w 0x2b96385871e95c7 0xd22573c5590c72 0x22ec3e94ae987a6 0x17662c985d895d7)) (q (w 0x20242a0878310b9 0x2bbe21c862095db 0x14e2578c7310de9 0x1b7419a4af38b6e) (w 0x2bde2bd871e95eb 0x231c401c8ad1005 0x2bee453877295f3 0xa7a57ec0090fbe))) (q (q (w 0x20da57fc3b1077e 0x2bee248800915f6 0x20da580c3130665 0x5d42cc4b03914e) (w 0x2c1e1898348960b 0x2c261d983c3053d 0x1dea585c2170c25 0xc8c079477b8efa)) (q (w 0x146c36c860c8efb 0x21e63bf884b10f2 0x216a586c3250de9 0x2c464038b0f90de) (w 0x1c242d2810d0a3d 0x127c354829e9627 0x1d1c3a1872d0e5e 0xe5c20a46a99612)))))) (q (q (q (q (q (w 0x2c5e27d851e962b 0x2c6636582b30d85 0x1aaa58dc56f0e3d 0x1b2a58ec6c31632) (w 0x9e412e4b1f88d6 0x2c441a64b2185a6 0x4d4189853f1647 0x1e0c3d24b258b6e)) (q (w 0x2c9e08088f88f4b 0x2245ec84d1179 0x205a3b9c7750ee6 0x2bac42547758f0a) (w 0x2bae36e851e902f 0x1fd44258b29866e 0xb5c16984149657 0x1b2c25986aa85af))) (q (q (w 0x5cc0df4b2d8d8a 0x2cc603a8160965f 0x2cce2db85bd1249 0x1f6259ac50f15e1) (w 0x1e0c40447d98f06 0x2cde129829e9013 0x2a7a59cc1730345 0x1e0c3fe4b3b820e)) (q (w 0x1ff657e828e8f07 0xd223efc7df051d 0x71c0b14afd8db6 0x20de41b8490967b) (w 0x2cfe3fa88bb0f39 0x1fd44258acf066d 0x41c19b47f58e12 0xf84527484b8e12)))) (q (q (q (w 0x1d8c4c54b41825a 0x2c9e0838b269687 0x2d02077c0ef0655 0xc441a24b4583a6) (w 0x2d26353861e968f 0x25c25a5c12d069d 0x76c47e4b4d8ec6 0x2a2c3ce4b4f83c6)) (q (w 0x58c5a9c52116a3 0x1dbc3b6800896ab 0x2d661f08b4a96af 0x78c5adc369139d) (w 0x21543c2879b02c2 0x34a5aec1350a7a 0x40448881e709ea 0xb4c0ae893111de))) (q (q (w 0x78c1e8807505b2 0xdac4e7898704ba 0x1e6c403834f06d2 0x215442d87850f02) (w 0x111c4dc81350a7a 0x2b9c03382390412 0x26e45ae806909f6 0x13ec573844706be)) (q (w 0x1fca3c0c457141e 0x2cec29e8b5d948e 0x2d7e38484fb026a 0x2bca3eac89b0fa9) (w 0x2ce25b0cae7088e 0x1b0c14f86ab0972 0x10c430284f51632 0x79c3b6876f103e))))) (q (q (q (q (w 0x244400488ef1262 0x1d4094812f072e 0x2c4c2d0802700da 0x1fd40b1815d0662) (w 0x1e6c3f988491656 0x215442b87850efe 0x261c4e781e316c2 0x26e412a825906c6)) (q (w 0x18e4104844716be 0x25a451a8ae70c82 0x41c38484fb13de 0x95459289b883cf) (w 0x18845128217130e 0x1c2c223871f08ce 0x2b9c31e86390472 0x1e044d08457141e))) (q (q (w 0x295429e463d841e 0x13ec09a8a530edb 0x268431e81e68edf 0x79e22b8a0f0f02) (w 0x14f231ec4fb15e5 0x4d4189877f9646 0x1fd63b189ce8f03 0x2c9628f8b5102b9)) (q (w 0x2cae0ff82031095 0x79a59cc13102c1 0x22b43cf41e78eb6 0x2d7e19283948f3f) (w 0x26aa590c2091641 0x23f25b0c9c106c6 0xd7c354898b1626 0x8244e589a304b2)))) (q (q (q (w 0x2d8e097891a8d53 0xb5c0e381e902ba 0x41c58988fb077a 0xda41b1825d1312) (w 0x1e6c42486a906da 0x13ec31e88550f0a 0x2b9c104842316c2 0x1b2a354c44700ce)) (q (w 0x1d8c35483471642 0x79c38f846b08a6 0x18e4033870b08ae 0x2cfc19b41e78c82) (w 0x1c643b18a7888d7 0x18e4385871f03ce 0x1aa63b189be83cf 0xd3242acb1f0e3d))) (q (q (w 0x2c8442a4ae78626 0x19c38581e706c6 0x14a20f3c6410c72 0x1d6c4c3463981ea) (w 0x2c7e221862090ab 0xd325b2c10302c5 0x6823c2c7850ffe 0x2adc19a47ff82e2)) (q (w 0x110c2974ab78f46 0x2da607a852c96cf 0x1bd25b5c5b712f1 0x25c25b6c50d064e) (w 0x15425b7c9a304aa 0xe4437a4b718a12 0xb640614b738726 0x2dd61d388fc8187))))))) (q (q (q (q (q (q (w 0xd445bbcb110a79 0x26442af899296f3 0x2df6544833496f7 0x2dfe08081d90edd) (w 0x2dfa5c0c5090a55 0x1b6c3074b7f8abe 0x2de25c2c3371707 0x1b125c3c3e10272)) (q (w 0x1dba5c4c6cb0966 0x1b64318476f8abe 0x40447d4b8b8a7a 0x2e3e05980d2971b) (w 0x2a825c8c5ad0a3d 0x11fa5c9c16902d6 0xfd25cac57109e2 0x15325cbc291052a))) (q (q (w 0x1f641384b998b9e 0x143c2e5854c84e3 0x2e7628885529737 0x27b25cfc7150286) (w 0x18dc3664ba18286 0x17b42a946378d92 0x171c53e4ba38aae 0x28e453d851e974b)) (q (w 0xeb41dc829e94f7 0x208645b8820875b 0x2e9e35786b11541 0xd425d4c6010c89) (w 0x231c40287570dae 0x221444388ad1136 0x21bc444863486a3 0x14f45bc885b0db6)))) (q (q (q (w 0x221627385f890b7 0x1cf21a8c3510c65 0x21bc43e48ad917a 0x22f655f860c90fb) (w 0x246255fc16b0329 0x29664c7899d14b2 0x17da5bcc89b110d 0x173c2fb4bab8ba2)) (q (w 0x172c2f94bad89c6 0x2ec60518b92975f 0x59c05080a30ff9 0x72c0d881b302d2) (w 0x2ece36b87568143 0x2ed650785c71261 0x21ea291cab90a45 0x2cc170487b9136))) (q (q (w 0x8e42238648976f 0x2eee52388a89773 0x2dc25dec1730729 0x2b1c28f4b718ad6) (w 0x1bdc37d8a00958f 0x2f0634c8740977f 0x28025e1c759141d 0x1d645164bc58eb2)) (q (w 0x2f263ac89b8978f 0x1b2a5e5c0b90385 0x27a5e6c66d09e2 0x1dec0044bcf8972) (w 0x65c0458b928ef7 0x153a5e8c1cb032a 0xea45e84bd38b96 0x6c405280a31726))))) (q (q (q (q (w 0x72c3d887b90366 0x196438886488147 0x1d6451a43a98c02 0x2e4e05680d28f73) (w 0x273a5e8c75d1399 0x17f43194bd58eb2 0x206e40e881a97af 0x69a5ecc4f701a9)) (q (w 0x17f431a4bdb8076 0x2f7e15c874697bb 0x221e4438a851471 0x2a1627886630909) (w 0x53a43ec87d0f45 0x25aa0a7c1530026 0x10d430e41538eb2 0x1d644d04be18d36))) (q (q (w 0xeec1d7829e97c7 0x1c240868b9097cb 0xa4414d83c697cf 0x2fa63008642878f) (w 0x1ef253dc4fb14f5 0x116c54247bd903a 0x1244581882297d7 0x1ba43114b038862)) (q (w 0xadc11a4bed8e7e 0xf45204bef8076 0x30e03080c29483 0xcaa5f7c20717dd) (w 0x1a34399432b8416 0x1aee34486ba8e67 0x180a231c42308c5 0x109428a4603884e)))) (q (q (q (w 0x111621084448a2b 0x9722aac5710aa9 0x82412f425d8412 0x1aae34386aa84bf) (w 0x8ca11ac2070469 0x81c11b4233840e 0x2b4e3448ad2846f 0x3ba58dc70d1635)) (q (w 0x19fc34b40ef8722 0x1a5633f86948d2f 0x932124c2010491 0x804125424d8402) (w 0xc76101831c8497 0x10c2283c41d0a0d 0x106c22644318832 0x113e20d844e889b))) (q (q (w 0x10ba10fc1ff043d 0x1a0c2ff442f8832 0x8860ff82208bff 0x2a7a111c1ff0445) (w 0x1c2459d4a9f8dfa 0x18f62ad863c9677 0x2e9a5c8c7011721 0x5c0584ba78d02)) (q (w 0x29460ff8a508163 0x223bcc7790011 0x1ddc00447718ee2 0x38e3cb80e28013) (w 0xa3a3bbc7db051d 0x1f8414747978fba 0xabe3f382ae851f 0xc72168c7e905a1)))))) (q (q (q (q (q (w 0x1fc418e47db8fde 0x1f764198490863b 0x12423f0c8350921 0x20ec24847e79072) (w 0x124641e84908fd3 0x163a283c8470a0d 0x21d42ff458f90be 0x17fe43985fe8fdf)) (q (w 0x1b7a3f8c89f0dbd 0x228c36f4833914a 0x1b7e45086de906b 0x163a3dbc8c30f6d) (w 0x22ec157458f9186 0x1fc645d87f0855f 0x1e8a3cac89b0f29 0x21bc3dd47a390de))) (q (q (w 0x38e43780e28f77 0x1f1a3dac81d0f69 0x22d43bb47c7916a 0x1f7645a87dc8eef) (w 0x1dc23e1c8b70f85 0x22dc3cb4771916e 0x1f8645b87e08f2f 0x1f2a2ffc8b70bfd)) (q (w 0x229c41147cb914e 0x208e453882c903b 0x22412c8991049 0x226414740099132) (w 0x1f9e44c87e6851f 0x209a3c8c8690f21 0x21a4417482790d2 0x20be4348864905b)))) (q (q (q (w 0x1fa23bcc8690ef1 0x20443c947e990d2 0x1f1640887c48f27 0x1f3a3d5c8110f55) (w 0x20443c447cf9022 0x126624c801c8f13 0x72212c4250039 0x251400e44218842)) (q (w 0x20e64f4801c9023 0x7220bc4170039 0x109c00e44238846 0x125624a801c884f) (w 0x7224ec49d0039 0x277c00e483b92ea 0x211e4e9801c907b 0x7242fc9bd0039))) (q (q (w 0x275c00e486593e2 0x21be4d3801c90d3 0x72439c9e30039 0x263c00e487593b6) (w 0x226e46f801c9133 0x127a00ec9010039 0x252424f401b8036 0x46008849e913f)) (q (w 0x227a00bc017093d 0x834301449f92c6 0x3be10580ee8c07 0x20e2408c1fd1021) (w 0x251c20b483992c2 0x109e1068426882f 0x17fa3f7c2050fdd 0x24d441d45ff840a))))) (q (q (q (q (w 0x20f64ac883c9077 0x217a423c94d108d 0x25ac432485f9282 0x21a64a8886890cb) (w 0x21ca437c93d10dd 0x255443a487392ba 0x226649c889890eb 0x7244dc8d31135)) (q (w 0x2c058401d91ea 0x227e10b8b848163 0xcca450c2170c2d 0x1092451c217155a) (w 0x14a4297850d0876 0xc5c18a87fc914b 0xcc419a8215114f 0x19b421c8486916b))) (q (q (w 0x28ec45148b789e2 0x27b2451c7071566 0x28c400880170036 0x230e38986489177) (w 0x20241a548d384aa 0x1cbc18083c491bf 0x1a643a3873f0d9a 0x13b436149018cde)) (q (w 0xf8452f49458d36 0x258e55483349293 0x25d627886790909 0x263e37d86f913ed) (w 0x19fc15384ab1541 0x1fa24d3c60f0c26 0x28e24dec5c50b82 0x1be451249d38aba)))) (q (q (q (w 0x138c2f749d78dee 0x1be437e899693b7 0x10b40448a9093bf 0x2ec40d949e38e0a) (w 0x2960d980a50362 0x27a61898b7d14bd 0x27c63fc887b0c1d 0x14b2556c56513fd)) (q (w 0x207c2174b858852 0x2fc65f781a69763 0x2fce27f84fd15f5 0xcd25facb510a39) (w 0x2fde5598a8b159e 0x1d1c3a182b31561 0x8f412187fc9563 0xc0c17c829e847b))) (q (q (w 0x2fe609387728607 0x2f5a5fdc6eb0aa5 0xc845de4bfd8482 0x2ffe20a83030e5e) (w 0x300610081ff04dd 0x1cb42ea850f1609 0x14440a080f2960b 0x4440b883231807)) (q (w 0x28c418188ec980b 0x24f41814c0792ce 0x1e62604c8d9136a 0x1dea09ec13d0012) (w 0x58408280fb0262 0x3ec0ae479982c6 0x1b43bd4c0b824e 0x1e66605879900e6)))))))) (q (q (q (q (q (q (q (w 0x49c605c31b0695 0x303e1ad89b6981b 0x572608c7d5115d 0xd2a609c0fb024a) (w 0x292428f8c158dba 0x5743ce879b1516 0x1cbc3a14c17825a 0x12de25b809e9833)) (q (w 0x105a60dc2410c69 0x14a260ec115023a 0x175445d4c1f8236 0x5242a88c218bae) (w 0x14242b68a950e2a 0x5c00d885e9847 0x24406a4c258022 0x30a611f834c984f))) (q (q (w 0x246048807f01a9 0x5825c9c0791725 0x255a095c06d0256 0x30ae0ff82050c1e) (w 0xd2a5fcc13117f1 0x51c54b4c2d825a 0x10ec08a89ed152f 0x14242b685270a52)) (q (w 0x30c62148b68985f 0x10523dec7bd0361 0x15b42944c338792 0x2445c989ec986b) (w 0x5040a389ec986f 0x2e860a58ba09873 0x30ee20e84190a35 0x30f61a2831f06e9)))) (q (q (q (w 0x19fc3ee88910d2d 0x117e22f8016987f 0x1fae17887770fd5 0x20fe26e87dd107d) (w 0x310638884570a99 0x20a2621c2a70d2d 0x1064016842f0ef6 0x2ede1f88bb6988b)) (q (w 0x20c25a3c20f168d 0x1a0c3074c478ef6 0x1a2416d8afe9893 0x7fc1394c4b8412) (w 0x10ac43c4c4d8402 0x15431a4c4f8d22 0xb1c1618bd698a3 0x1cc082816298a7))) (q (q (w 0x183c43d88ae98ab 0x315e37c85fd0e3a 0x147c28e842b17e5 0x13143184c599876) (w 0xedc1da891098b7 0x14e0298c5098bb 0x584628c7a51165 0x17f43064c5f8e3a)) (q (w 0xbc63f682f098c3 0x1376246848b09b9 0x1fb625484af0c2d 0x30d2631c35b1239) (w 0x1a845394c358a12 0x319e376874298cb 0x31ae1db8c69868a 0x14a257c4af0c19))))) (q (q (q (q (w 0x13d42404c6d8bfa 0x312633f8c4898df 0x2ce2638c0430841 0xac1394b3980da) (w 0x6c00b883c8057 0x1cc13b4c738022 0x15b42c64c758432 0x98c1a64c778a12)) (q (w 0x31c61038c7098f3 0x185a612c9cb1849 0x129443c4617841e 0x1d944e748798946) (w 0xc3c46c4c7b8ed6 0x19fc341860c98fb 0x3206096834c98ff 0x22be38e8b79115d))) (q (q (w 0x1a52641c01b0845 0x20da44ac7e9112a 0x1cbc5de4c859046 0x105463286cc990f) (w 0xb9417587e298cb 0x1adc12c864485cb 0x4400b886885d7 0x33a505ca0b0036)) (q (w 0x2e842a840c5818a 0x52c2a94c898e2a 0x9ca645c71508b2 0x13f428d4c8d8472) (w 0x1e3e3c780a8991f 0x30e661c8c210a9d 0x32463af87631399 0x22ea649c72d0e85)))) (q (q (q (w 0x25c3a08c958e5a 0x28dc20a8a730d42 0x7b41878a3112ce 0x114427084d4812f) (w 0xa7c45d86b9017e 0x1a7c350872f0e5a 0x28c44b387470e86 0x16f449783b7192f)) (q (w 0x7b420a4c998b62 0x326451b4c9b861e 0x27fa64cca0d0eb6 0x3192617c565185e) (w 0x319618784f503da 0x3266648875f1931 0x19445fe84c30c69 0x1ff264ec2410bfa))) (q (q (w 0xd3c18c831b07ba 0x183a64fc12d1902 0x1b44109826f054e 0x1f6451d8c81193e) (w 0x327e44588831012 0x32862b685091881 0x45439680b113d9 0x1d1c29487430d42)) (q (w 0xedc54a8c1f1462 0x15b4532875b146e 0x13d418780690a12 0xd12651c07511da) (w 0x111419080410086 0x1adc350869f053e 0x115c36586cd0902 0x2dc0694ca58cc6)))))) (q (q (q (q (q (w 0x1cb40f9829f1176 0x243c350869f0e5e 0x259c2d287470e86 0x113205bc30f1462) (w 0x1e6464e86351062 0x21c443587a51102 0x18d2435c2410bfa 0x20fc22688791106)) (q (w 0x137441885fd0e0a 0x25c06a483f908a 0x327464f892f03da 0x27ac5178965097a) (w 0x17f451b83b7061e 0x2a2c62c40978482 0x1dec3cc80fb0f3a 0x21ac2f58097107e))) (q (q (w 0x32945158241016e 0x1c143ad8a37076e 0x25944b38ca313fe 0x288c4f58a31145e) (w 0x1a45068c99181e 0x3244187806d00e6 0x1d7c03a88ed09ea 0x6cc3c980a8812f)) (q (w 0x201c22687bb1062 0x2d6464e86350d62 0x17f41208c9f06a2 0x24bc65083e11456) (w 0x15940ac8c2f13fe 0x27ac5178965012e 0x324464c8c0f1446 0x1b4039875f141a)))) (q (q (q (w 0x6e406740a980ea 0xf42ab814d01aa 0x1114287800d0016 0x1b3435a84b51176) (w 0x115c65084810d96 0x19343288a2b0e22 0x23b418784f50152 0xd1c511806900ea)) (q (w 0x1d7c5068c91181e 0x5845258b588153 0x190c16d829e816f 0x1a84374872f0c92) (w 0x115c3c9c7470e86 0x28c44b387110cc6 0x4b405b4799876e 0x2dc64b892e816f))) (q (q (w 0xedc3cc8a2b0482 0x1e66506875b146e 0x14406d8c470899 0x56c0d981b10432) (w 0x1e8c3dd82730c6a 0x201c35787d516f2 0x9045ac8351100a 0xf840968a2b0bfa)) (q (w 0x30bc4ff892f1942 0x27ac4b287990aca 0xedc3c940db941a 0x1e6622b875b146e) (w 0x19343288a2b0e22 0x259c60780a901b6 0x1d7c5068a231462 0x1212054cc991922))))) (q (q (q (q (w 0x20fe33180db88ae 0x1d6c51b83b71949 0x1944515883f0ada 0x23b418784f5012e) (w 0x28c44b3806900ea 0x1d7c5068c911446 0x21163568756812f 0x13a445d486b8dae)) (q (w 0x198c3cc487989c2 0x1e6651889670e22 0x292e284856d1529 0x1d6c51b83b71569) (w 0x90405b892f1842 0x303c04b87991456 0x1d7c5068c910152 0x142454a8c20812f))) (q (q (w 0x243c0b38770985f 0x113460f81b11056 0x201c64e86350f76 0x24bc1f08b59193e) (w 0x19442fe8241185e 0x23b427a883f1456 0x1cc036807502b2 0x27ac517896500d2)) (q (w 0x15944ff85090ab2 0x1443fe4159941a 0x86410980f702d2 0x18d40ad81b10366) (w 0x2de43d187bb04e6 0x201440386b10faa 0xf840968b5906a2 0x307c610890f125e)))) (q (q (q (w 0x19442fe8241152a 0x14240ac87991456 0x25c2ac856513fe 0x324464c80a9181e) (w 0x288c4f58a2f12ca 0x22ea04bc75f141a 0x13d461b40a9956a 0x24bc4768c05061e)) (q (w 0x74c0f0890f139a 0x25c0e381db03c6 0x14a204bc75f141a 0x1cbc3a040f7822a) (w 0x1e6635b864a82b3 0x4ac6098c550ee5 0x301600b8c708257 0x222a617c7631345))) (q (q (w 0x16cc41b4c379012 0x2a2c29045b38b76 0x1dd63ba87d0988f 0x325e3e88a4915d1) (w 0x3266284856f0a51 0x56a64fc3c11569 0x32964038ca38f46 0x305a653c3410e85)) (q (w 0xbec14f4c178202 0x11646414ca9860a 0x4542114c8388a2 0x32b62848a649957) (w 0x972657c437090d 0x32c6324864305b6 0x180a659c4f50909 0xdc23e4cb58d16))))))) (q (q (q (q (q (q (w 0x1d6c4e74cb7890a 0x32ee222847c9973 0x14aa65eca49069d 0x13ac23f4cbf822a) (w 0x1c7a275c07f086e 0x330e3868cc18cea 0x331e04b8cc58aea 0x332622c814b0a9d)) (q (w 0x652665c5110849 0x2cc0684ccd8f6a 0x1d8c4e04ccf85fa 0xd042944cd1998e) (w 0x1b843728cd38e86 0x335e2bd8cd58e3e 0x334266cc4470909 0x2e4204bc09706d2))) (q (q (w 0x83c1424b918202 0x336e123834c99a3 0x1f8c3ef877917f2 0x10b4082851c99bb) (w 0x34c018809e99bf 0x346059803181a2 0x33862e984df0bed 0xfce1f9829b07ed)) (q (w 0x261a1fbc4cd08c5 0x1d844c24ce38eb2 0x339e34c873e99cb 0x1cf2674c75d130d) (w 0x1a6c3664ceb8d22 0x33be008883a99db 0x97a678cb6b12f5 0x33ce03382db0c82)))) (q (q (q (w 0x33ba67ac75f12f5 0x8d2677c01b002e 0x10c230cc0430c32 0x35267bcb57103e) (w 0x8bc30f4095812a 0x79c32240d58d3a 0x180430f41e78c86 0x33ee523853a99f3)) (q (w 0x33f632d86010c39 0x18c267fc5090aa5 0x1cfa680c53f150e 0x2a1c31a4d038dda) (w 0x34162848526950f 0x149a683c397032d 0x2aaa684c5770872 0x22045c54aab8ad6))) (q (q (w 0xb4c12f4b8b948e 0x343627886cc9a17 0x17da687c5cf13b5 0x147a688c57109e2) (w 0x14f22c4c5830b12 0x29244544d13826a 0x345e30086f49a2b 0xd2a68cc52913a1)) (q (w 0x17cc4ec4d1b87a6 0x347e39187f09a3b 0x1542690c74313dd 0x164c2ca80ed0aea) (w 0x76c68e4d238e1a 0x148442987a502ba 0x1c2407f8419083a 0x34762f989d90aca))))) (q (q (q (q (w 0x349629380410a51 0x5d447f8d1d13a2 0x1544091814d036a 0x165469184170aea) (w 0x1c7a68ec70d0b26 0x115c3018d278ce2 0x1c344f386f50e1a 0x194431089dc9a53)) (q (w 0x20145bc86350c9a 0x107c20d8241069a 0x25c2f889d89a57 0x2784695843d08ca) (w 0xc44378833d08ae 0x48c0a681b51a52 0x165c4d285510a9a 0x1c3429885930b2a))) (q (q (w 0xdac4b98d23082e 0x6d62ba8d1d131a 0x16942b28bf502b9 0x26ea19ec10103b6) (w 0x1d6c4ec4bf58eba 0x348e3b189ba9a3b 0x30ee2d187011875 0x34a61cb8a451319)) (q (w 0x572695c74306d2 0x78c0ae4d2d81fe 0x34c655389ee9a5f 0x2744699c5790a51) (w 0x17ca69ac0f5020e 0x17ca69bc57d038e 0x13c42f74d398afa 0x164c69ec57d1a77)))) (q (q (q (w 0x3506080876e9a7f 0x14726a1c57b1a49 0x105a6a2c1010b4a 0x15ec6a1852901ce) (w 0x2abc6944d438b2a 0x35144f788ff0e86 0x2a2c6a189d11876 0x344c42e88570f06)) (q (w 0x106c69f89d90ac2 0x27542cb8419083a 0x278460d89729877 0x106c32686610cee) (w 0x30ea694cb79083e 0x344a0dac9a5036a 0x30ee20e841b0abe 0x1e940ec810114a5))) (q (q (w 0xcd269fcc3b10ba 0x1d644f74d439572 0x165c3ac8d309a8f 0x291c454871c9a63) (w 0x6d43ac89ea9a93 0x13c42b885ee9a97 0x1e0c2928a449a9b 0x41c29088531a9f)) (q (w 0x1bf420c841d0ace 0x39c020811e9aa3 0x354e2ca85290a4e 0x15ac6aacd1313a9) (w 0x1fcc5238d530ab2 0xef447f80ff066a 0x35444e88743072e 0x107420d8d4b13de)))))) (q (q (q (q (q (w 0x263437e83130b2e 0x6d44f589a51a62 0x46421d852e9a63 0x35463af89d89a97) (w 0x34c60da89eb1a62 0x26ea6a9c4f70be9 0x1d844f54d578ec2 0x34c44dd81b51ab3)) (q (w 0x34c62298642836b 0x21726adc6550c25 0x1d9c4f747bd8f7a 0x357e2e885f29abb) (w 0x107420d87bd0a81 0x105a6b0c5c70f7b 0x138c6b1c01b0022 0x359e391889c9acb))) (q (q (w 0x356a6b4c10d0669 0x1bf420f8419042e 0x115c3008cb09ab7 0x19544f089dd0e22) (w 0x35ae4b9864d0ca6 0x1d1a6b6c2b90465 0x5c447f4d6f877a 0x1636388858c9ae3)) (q (w 0x35ce20f841b1835 0x35926bac3bd0e85 0x186c2964d6589da 0x105c07887471aef) (w 0x1bec4e88c1d0462 0x277437b89ef076e 0x110c2964d798df2 0xd143798323082e)))) (q (q (q (w 0x27441db8c1d1af2 0x1be437d89ef13ba 0x2abc0c14d798dee 0xd1437683210646) (w 0x27426bdc3b7036a 0x1c742ac85670a5e 0x19543098a3b1156 0x105c638822912e6)) (q (w 0x35f6107841f0832 0x341b38bdf0469 0x2f7e1db89dd1afa 0x2f7a6bec4390a55) (w 0x35e41db8d7b0676 0x32b44ea4bdf9a8e 0x15642b3856313a2 0x27541b38d6a9af7))) (q (q (w 0x291c4558d130e3a 0x35ec29088491516 0x39c60e841713a2 0x106c6bc8bdf01ea) (w 0x2f7e4d28419083a 0xcd439087371a41 0x214c4248783113a 0x4644e885670a42)) (q (w 0x107c20c841d0332 0x34820ccc0f50dfa 0x60c1c583930eb2 0x39c4c683130332) (w 0x6d40738417134a 0x15dc452419997be 0x6646a889471a43 0x32ee65b8cba8333))))) (q (q (q (q (w 0x343427885710d3e 0xc2c22b8d511ad7 0x193432789ef13c2 0x1c7439b89d512e6) (w 0x22ac5228c3b1ab6 0x1e0c523889d10f6 0x214c424884f1516 0x27442b381070a42)) (q (w 0x106420e89dd0332 0x1bf44d28313083e 0x1d020cccbdf131a 0x251400d47378776) (w 0xdcc05f82df0cde 0x29cc2e881f10386 0x2f940c1818101da 0xcec1c583bd0776))) (q (q (w 0x279c4a3875913de 0x1d7c4ec8bdf0e32 0xd2a0ccc1b50332 0x215c40487f10e96) (w 0x158c689813510ba 0x107420d819913aa 0x1bf44d28313083e 0x105a0cccbdf131a)) (q (w 0x26ea3a5c0e70232 0x237c42e49459aba 0x6660cc8d5691bf 0xcd25efcd71123d) (w 0x1d2c4524d5b8f06 0x1bac3a1838b0306 0x105c4a385791a4a 0x4e42dc87bc914b)))) (q (q (q (w 0x35c63b189d89abb 0x10645854d79914a 0x1c8444e4b0b883e 0x1d0c6bdc41f083a) (w 0x21243c18a45072e 0x1594083852110a6 0x1c241898419083a 0x174c25980109aff)) (q (w 0x15646af4d818bf2 0x214461d852113aa 0x29143f987fb148e 0x1c2420c841d020e) (w 0x60c0f583c1131a 0x357e1cb838b030a 0xd126c0cd810be5 0x14844c680f517b6))) (q (q (w 0x2a2c1a586d10626 0x30ec42e88571012 0x15642b989d5026a 0xf4c0c281eb1b02) (w 0x279c3a387430e5e 0x360e6af8419083a 0x60c1c9c3930e85 0x348c4ec8d5f1b06)) (q (w 0x6d44d28d7913a2 0x26ec20b819913d6 0x35e63768aae9abf 0x357c07783910306) (w 0x21242904391836a 0x15643848d5f9af6 0x229469a8d8113a2 0x105c20c841d13ce))))))))) (q (q (q (q (q (q (q (q (w 0x1cbc0c286eb0626 0x1c240838d5e914b 0x34d61898419083a 0x1d2c0d3803d0a59) (w 0x357e2b28d348e97 0x22944ec874b13a2 0x1bac397818503d2 0xef420b87470e86)) (q (w 0x6d44d28369131a 0xe460cc89eb0722 0x21fa3a5c4e50bed 0x360619b88a58f06) (w 0x107c20c82170c2a 0x361652a815c9b07 0xe2c1c94d879a26 0x6d41c883938306))) (q (q (w 0x154426685528723 0x107420d853c9b13 0x7540ee8bde9b17 0x15e45bf89d083ab) (w 0x1fcc19a41dd8836 0x34fc68c4bdf913a 0x7443de4d1983ba 0x5c448f81390b8e)) (q (w 0x3c40b28d1911fe 0x6a3dec3d301ce 0x15cc2a885cf156a 0x3c44f387bd13aa) (w 0x15023decd7101da 0x76c2b080ff1b0a 0x106c1b4898d026a 0x274268cc5b7083a)))) (q (q (q (w 0x34fe2ac85791a6a 0x14a44e8855f1a69 0x263468c89d91a7e 0x15cc5494d1986d2) (w 0x34d664c89d09527 0x1b8454989d91abe 0x23fc0c08d1913aa 0xda44c680ed01e2)) (q (w 0x1b8439787bd1376 0xc4c6164d1981ce 0x1fc43848d349a7f 0x107c20e8d3f1002) (w 0x202452f4d858626 0x171c2a0885d1b1b 0xf846c289d50272 0x263468c8171123e))) (q (q (w 0x1c843de89bb06d2 0x107420d87430dc2 0x199c57247bd81ce 0x43429183349a33) (w 0x148e20c841d0e12 0x1c340c08a931ae1 0x363e2b28d449b0b 0x29140d887bb0ff5)) (q (w 0x26341e8812d03a2 0x36140b883c1123e 0x15442d88c9913a2 0x3b407880e702ca) (w 0x3266386838b072e 0x35fe1e08d7f1319 0x35142d28ccd10a5 0x7546bf88ff0202))))) (q (q (q (q (w 0x15cc2b789d913a2 0x59420c8c990ab2 0x2dfc47f41d5872e 0x1e0c522898d0782) (w 0xe5c20d8c3b10ba 0x35c40ee852896ff 0x7765bf89d111fe 0x7442bc8d5d13b1)) (q (w 0x5c448f852907a2 0x27545bf89d103ba 0x3c4073816503aa 0x76c2b08d8683ab) (w 0x77609a841d0836 0x157c3848bf710ad 0x276469989d11876 0x77607f841903ba))) (q (q (w 0x276469a85a50a45 0x7744ea870d1526 0x23fc0c0898d0626 0x7544dd83bd076e) (w 0x3b43de83970716 0x26941c880e701e2 0x3b60cc89eb036a 0x1b7a0eacd1d13dd)) (q (w 0xb8c14241dd9a52 0x75607681d48723 0x1fc2291c9e71ac9 0xda44c683130e06) (w 0x1074441875d1376 0x2fd236fc723083e 0x1b7c6b9897306da 0x26341b48bf48dbf)))) (q (q (q (w 0x2a4e1f08d608f7b 0x15025bfc45713a9 0x15cc6aa4bf5826a 0x326620e841b0ab2) (w 0x2fd620e841b17e9 0x247c666c3e11a7d 0x20245fa89d50ba2 0x1c0c41a8833161e)) (q (w 0x1c8c20f841d0626 0x17d268ec7bd0b62 0x1c0c41a4d2983ee 0x1c8c20f841d0626) (w 0x17ba3decb0f0f7a 0x34743de8c990a46 0x6644f581b5134a 0x3b60ea80ed13de))) (q (q (w 0x66658582171b01 0x6d62a680650aa1 0x7564f7864d0dbd 0x26940ea866113c1) (w 0x1bd439081dc83ab 0x263407783130e0e 0x180c5b98183183e 0x269420f841d13ba)) (q (w 0x1c340da85930026 0x279c076856f0a12 0x2762077c6610cd6 0x7762988573198e) (w 0x263418981070331 0x6664ee870503ba 0x1d120eec38b0e81 0x143c0ee81830782)))))) (q (q (q (q (q (w 0x6d44c6868f0dd6 0x6643828b0b0c1a 0x4c20f841913ba 0x19ac4b9864d0e1a) (w 0x17445ac891e8333 0x357c4c641dd8482 0x1d8c4dd8d2b06d2 0x28ec0cc81dd13b2)) (q (w 0x222c44188090f06 0x19dc32689731ae6 0x3bc4e8866113c2 0x3be07689a503aa) (w 0x1c7a0ccc1070a41 0x1eec40341d58e1a 0x1c342ba871e83bb 0x1c7a077c0ef0c07))) (q (q (w 0x187a36fc70d0ae6 0x149419947bd8d32 0x32660f585f29617 0x106420e87090331) (w 0x26341b48d228333 0x30ec42b8a8b0332 0x15ec2be89d113b2 0x3bc68c855913aa)) (q (w 0x15f44ec4cc7934a 0x34ae19f861e9a3b 0x16c42f74d358e82 0x355625a873e9a8b) (w 0x17826aec7210fe1 0x17cc2fc8593098e 0x357c0e38a929abf 0x4e468e89d902ca)))) (q (q (q (w 0x17ba0b2c9d5123e 0x59427885f9036e 0x269407789d91a3a 0x1584120878082cb) (w 0xda41b6898d12e6 0x6de691841d0836 0x107420d85611a25 0x3bc0db89d48f03)) (q (w 0x59466389e1134a 0xc4c381833481df 0x2a4e07a833482cb 0x251c5398bcb053d) (w 0x165c0c14bcb93ce 0x13842434cc78e5e 0x3bc3af89ea9a3b 0x357e2ca85289a47))) (q (q (w 0x356a6acc0ef1ab1 0x15646c5885d01fe 0x7c40e185f30246 0x5f41f680b90b26) (w 0x2f9418986fd0306 0x1d0c4c683970716 0x251c6ac89bb154e 0x3bc4f589a513ce)) (q (w 0x331c47f8d2313b2 0x30ea6acc0ed0026 0x106420e81011502 0x134456b89729503) (w 0x183400b864d0caa 0x17d44ee85930df2 0x279c278833b156a 0x1a3c0fb841f0832))))) (q (q (q (q (w 0x1d844dd83bd0e8e 0x158c68988571476 0x3b420e841b1ab2 0x27644d280ef13d6) (w 0x12cc22f4ad79a46 0x17440a385f50aae 0x1bac3978597030a 0x1d1c3a180130dc2)) (q (w 0x117e4f381f7077a 0x5fe2c985d102fd 0x1d0a2cbc38b0e85 0x7c40bd8bcb0776) (w 0x165c0be4bcb828e 0x5fc66383931796 0x27546ab845f0026 0x3b407789eb15ae))) (q (q (w 0xd2a076cd2313b2 0x1fc20bfc1b103ba 0x174454b41dd8626 0x117e18983348727) (w 0x3bc4f580ed1a8d 0x7dc1da81a081db 0x3d44c68d5701df 0x23fc54585210332)) (q (w 0x344c37d8a8110ae 0x15c42bb89d513a2 0x3b420c841d0836 0x23fa2cbc559134a) (w 0x3d4080898d01de 0x106420e85210332 0xedc19d40ef93a2 0x143402e84249503)))) (q (q (q (w 0x3424577803508fa 0x251c27888b70872 0x10745a9815c95af 0x1d45aa4b538832) (w 0x7bc47f88dd0202 0x71c20c841d03d6 0x23fc0fb8d5696ab 0x247c0968b530202)) (q (w 0x274437d856716aa 0x26ea56bc1c715ae 0x1a644f7876706ce 0x2b5c4b9822b0c3e) (w 0x342256bc9a50b2e 0x158c4e889d50a12 0x5c2914b558ace 0x1a6439f872d0a47))) (q (q (w 0x13b4271875913de 0x14ba5e5c9e70bf2 0x2b5c5e54cc78872 0x3bc6ab4ad78b2e) (w 0x145c07688ab1516 0xf044a240ef8df6 0x4041a288ff06ce 0x174448f494581ea)) (q (w 0x1dbc5a989d5025a 0x17bc4b9822b128a 0x13c4077871d0ca6 0x2784378841b0df6) (w 0x71c5aa8ad70c02 0x25164d285971796 0x1bbc4a28d0913a1 0x5a4a2c66d15ae))))))) (q (q (q (q (q (q (w 0x2d62564c5551592 0x35cc120888b1012 0x25d432689e112e6 0x2b2402c8485150a) (w 0x10cc22c8393123e 0x14242948527183a 0x158c4e889d509e2 0x165c4d289e70ace)) (q (w 0x22be4578d72950b 0x2b2620e841b1a25 0x25d422c89d51a92 0x278432788af12e6) (w 0x17ba56bc6f917d6 0x355a5a9c463099a 0x334430a4b558616 0x3434365868f0c82))) (q (q (w 0x19e4278841f0832 0x2b5c4ba8b5516a6 0x2b2442b8a3b0a62 0x1c7256bc6f909e2) (w 0x2b5c4b98b538caa 0x1be45648a471152 0x1ddc1bc829e95af 0x1b1c3e0830105ee)) (q (w 0xaac35682cb043e 0x183431886350d1e 0x22a451d88810c26 0x25cc33c871d1156) (w 0x20fc4f0864f115e 0x251c20d8ad713aa 0x144f2894313ce 0x1be4196841f0832)))) (q (q (q (w 0x1434294421f89e2 0x1b324a1cc1d0d8f 0x250c22284b516aa 0xdc278807b082e) (w 0x2774542821f08f6 0xde4d28597128a 0x48c4ea85090b19 0x3bc0b08d1313a2)) (q (w 0x22cc45487a5148e 0x1954457871d13c2 0x87c034803712e6 0x277437c841d0836) (w 0x13c42fc81c7128a 0xde4d28597150a 0x291c23e8d1316fd 0x1c744f088a90cc6))) (q (q (w 0x106c4b98655115e 0x87e27886f9083a 0x115c4ea8135147d 0x17bc32785b113c2) (w 0x250c4e880ef0e3a 0x1a403d8081082e 0x87c33c848708fa 0x13c42fc81c7006e)) (q (w 0x1be42cb89a50836 0xde542894513ba 0x562077c0171ac5 0x279c291421f8d32) (w 0x279c077447b89c6 0x1bec2ae871c81df 0x22be30086208a47 0x22124a1c5cb1599))))) (q (q (q (q (w 0x11f40b18445038e 0x20fc22b80690102 0x214c3d28d1313aa 0x106420e841b0a42) (w 0x278432689d10dfa 0x277432a89730c9e 0x1c746bd84f11782 0x21245458a471156)) (q (w 0x106420e81070a42 0x27444c686fd0626 0x25164d28597006e 0x10744f2cd430a41) (w 0xef46ab4a858832 0xe5c542810d11fe 0x1bf44d28313128a 0x351c4e88037131a))) (q (q (w 0x172c2e780ee928b 0x2b245ae8334950b 0x14a44ea839701ea 0x27bc39689430e86) (w 0x165c076850b0eb2 0x263437e89a50626 0x25ca4a1c945006e 0x1ae46c186cb0cf2)) (q (w 0x277423d80ef05f6 0x1a3c34c84b517ca 0x279c4a3873f0e86 0x17bc26886ca93bb) (w 0x1d1c25a847b01de 0xcd438e83970c9a 0x35ec65487f31152 0x149c07a89dd0e5e)))) (q (q (q (w 0xc4c4f389470a52 0x8e45c349dd8dfa 0x134c203891f05c2 0x1ae42fc85ef0ba6) (w 0x2f9423d80ef05f6 0x1cfc3a189d50d3e 0x26ec4ee86eb0a12 0x106c3ac876113de)) (q (w 0xc4c20e89e7128e 0xdc4c685971286 0x108a4a1c945134a 0x114c23e4945836a) (w 0x279e3f8880093bb 0x2b2609c8aed1291 0x174c2e7891f13aa 0x107420d89db0b62))) (q (q (w 0x158c4a14ad7931a 0x2d5625885f895db 0x27542e58a4b01dd 0x165c01b8ad715da) (w 0x1bac39f4aed934a 0x12cc5c3c52716ff 0x142c5664bcb8962 0x17bc6a38bcb01de)) (q (w 0xdc0768ad715da 0x274201bc9a50b2e 0xde4a180370ace 0x165e38884570c95) (w 0x1c344a1c6770e3d 0x2fd409a88de959b 0x2b341b74ad78626 0xfec1e98ad713aa)))))) (q (q (q (q (q (w 0x269401b89eb065a 0x1d46524ad78b62 0x4b41b689731a7e 0x247c47f80ff07c2) (w 0x7e40f881f711ba 0x17e40e38ad71376 0x269401b89eb0bde 0xdac03a897295af)) (q (w 0x28fc47f81f511ba 0x4d420d855f1a82 0x35cc4f048dd838e 0x1b9438f8d190c9a) (w 0xdac21989730a4e 0x2de42fc88dd13a2 0x275246ecbf510b2 0x17bc2d888dd1986))) (q (q (w 0x27ac4d28ad7131a 0xc4c68d48dd806e 0x247a56bc13511ff 0x106c2e68ac99592) (w 0x2b22576c5b1083a 0x106c57680ef0ba6 0x2a144ea85b1083a 0x21744048ae09593)) (q (w 0x26ec120813517ea 0x26341b5836912e6 0x16c454289d51592 0x237468c89e10bde) (w 0x23764d2803713d6 0x2b2601b8cc113d5 0x3b437086e50b31 0x3b646e847b1592)))) (q (q (q (w 0xd3c1208d1913c1 0xf842a0885d1012 0x3bc2e6891f0272 0x16c454284c713aa) (w 0x269420e841b01da 0x11ee46e803713d6 0x247e1b58aed1319 0x25cc01b894313d5)) (q (w 0x247c077494388f6 0x1c344ea80ed098e 0x269423d89731286 0x13b446e803713d6) (w 0xdc4f5857d11ba 0x3b61d08332806f 0x1c7c0db870b13c1 0x19d401b89d9134a))) (q (q (w 0x35c2077ccc513aa 0x6644c641b7806e 0x3bc2bd836913a2 0x2a2c2b081b71376) (w 0xdc4ec878110ae 0x3be4d28cc513aa 0x35420dbc3c10675 0xde07789eb006e)) (q (w 0x1b12077c43908f9 0x10e4682447b8d72 0x237628785508f03 0x187248fc2d50d75) (w 0x1bbc4a1c6211ada 0x27862788486934b 0x14f2542c8ab0e39 0x107420d871d1776))))) (q (q (q (q (w 0x2b8638a83589593 0xe52576ca3b1509 0xf041a24bcb82f2 0x2fd61ad803697d7) (w 0x268a60ec07f08fd 0x12d42224ca5826a 0x294a668c47d196e 0x296c1a64d05820e)) (q (w 0x4400d88469a37 0x332a4fec9fd002e 0x1c442a7855108c2 0x18f6224863c9997) (w 0x1b1217fc2f305fd 0x1d1c58486b705ee 0x133c02e84629a47 0x31da69fc47d090e))) (q (q (w 0x1c4c5864c778e22 0xf6c1ef8aa0961b 0x35262bc871e9a8f 0xad46a8c0430465) (w 0x356e30f8d598c3a 0x1a6419d873f0dd2 0x358e1e088fc9ac3 0x18c431a82cb0491)) (q (w 0x3596368834a8493 0x35b626f84e7002d 0xd2a6b8c6fd0e39 0x292409a8d7394b6) (w 0x7246964d7b948e 0x229e45383349a5b 0x291c1a680570a79 0x4ec45988a91012)))) (q (q (q (w 0x111c65988d09aff 0x9cc31a82ef00d2 0x20143ea8b791802 0x1c2c4ad8ae90ca2) (w 0x80c10086750e3e 0xda449f820503fe 0xdac499835f1276 0x32ce2db8a3895d3)) (q (w 0x4d41a68807161e 0x15d44a9894b129e 0x2ba42ac857d0af6 0x80c100835f1276) (w 0x7fc10180ec95d3 0x314438e40ed8e06 0x1d8c4a94d8182ba 0x36163ac89649b07))) (q (q (w 0x2592656c56d1959 0x1d844b24d878ebe 0x24fa6c8c35f1b17 0x1d7c4a94d938ec2) (w 0x365e3ac89689b2b 0x2ea2628cc5102c5 0x184c4ab4ba984b2 0x366e03a81629b33)) (q (w 0x36466c8835b127d 0x1c746cecd150699 0x20426cfc2030402 0x368600880170036) (w 0x174c4048c811225 0x35b400b887f0bde 0x10a44ab88110c22 0x149c6848a95022a)))))))) (q (q (q (q (q (q (q (w 0x1bac3968a670a52 0x1d1c2bb8aa70d1e 0x7fc4af82030402 0xedc6c8893b040a) (w 0x256a308c761127e 0x153c22384570c6a 0x253c48985710ba2 0x48c09a812d1102)) (q (w 0x1bec38e8d9f1152 0x804308894b0ace 0x18466c8893b040a 0x204632a83671265) (w 0x8bc14f82fb1a19 0x1d04374872f0c3e 0xedc4af81fd0d32 0x18443268761127e))) (q (q (w 0x299c408895694cf 0x18463b0893f0c22 0x2046308836912c9 0x255c533c6e11781) (w 0x19342be8ae90e3e 0x1ef26d1c61112ca 0x2ba438f89570dc6 0x19346d1833f0afa)) (q (w 0x9ca6d1c61112ca 0x7fc1018201192e 0x24fc1b589331b46 0x25946c8893b1022) (w 0x350447948118c22 0x17e4557894f038e 0x252c370870d088e 0x13cc66a871f090a)))) (q (q (q (w 0x1a403a88d10afa 0x24ec1b589331022 0x204630889651b22 0x2044308867512c9) (w 0x204609a834c8c23 0x18444a985611965 0x23466c8893b026a 0x15ec38f86e51af9)) (q (w 0x57407a88d11296 0xd3440387a3161e 0x80c1008561026a 0x255c1b4893f03c6) (w 0x24ec308895315d2 0x180c4a748d19b22 0x8bc5a448d191a2 0x325e2ba894e95d3))) (q (q (w 0x3652468c67511a1 0x184646889650c22 0x3302468c6cf0a75 0x33563868cb38ae6) (w 0x24fc66a876912a5 0x368e308896906d2 0x80c38084fb0fe1 0xd0c6be4da5840a)) (q (w 0x369e328895715de 0x313422380691535 0x1c2c4ad8da70c6a 0x15e46a486e30dca) (w 0x8143918da51296 0xdac499861112d2 0x20145bc87d51002 0x368c4a78135069a))))) (q (q (q (q (w 0x80c1008d911276 0x1d8c49f4a9b8cea 0x2a6c4a98369189b 0x2c5e2d18b169537) (w 0x2a6c4b286111b2d 0x1e6612987988c23 0x254a54dc1d702c5 0x1a442174d918eca)) (q (w 0x7fc00186130c1e 0x184449b8703040a 0x365e17184148007 0x3b630880ed126d) (w 0x255c6be85771b21 0x252c41080031b23 0x8143f884f91476 0x80c559833701ea))) (q (q (w 0x184449b870303fe 0x208632a8d908007 0xa2c143800305e1 0x1f6413980751802) (w 0x20842b1871d1166 0xd8c4b2833701ea 0x24dc38187f109f2 0x252c10182050c22)) (q (w 0xd8449981ff0402 0xe55980ed127e 0xa1e09a85631b3d 0x14ac6be84291b31) (w 0x259410281ff0af6 0x184449b8703050e 0xa2e1b68d84850f 0x255c3288ae512b5)))) (q (q (q (w 0x20844b2857b1afa 0xa2c49942f18c9a 0xcdc07a828705e2 0x3b449f80031276) (w 0x7fc10187f109f2 0x184449b8703040a 0x1c8c51d8ab31296 0x3b61b18d848007)) (q (w 0x1da44a986751a91 0x24fc3b389650e1e 0x24ea076c94b01da 0x80c10080ed1022) (w 0x2042001c0031002 0x2a24076c2030402 0x24dc0ff8b3b0403 0x1fcc59542878c22))) (q (q (w 0xbc630889370517 0xbc2295c57d0e3d 0x1c0c10282031ace 0xc308893709f6) (w 0x25a467389568007 0xd846c942f18e42 0x204652480ed1276 0xbc440886551265)) (q (w 0x2cac55988ab0e3a 0x80c44e855d0006 0x184449b8709040a 0xe5c56242f189f6) (w 0xa2c17889649023 0x2c2a145c611126e 0x3132178c1ff0406 0xa2c143893b06c6)))))) (q (q (q (q (q (w 0x2b9633a852a9043 0x24ec387882112a6 0xcc2143c28b050e 0x24ec1cb80f50402) (w 0x1b9438787430a52 0x7fc2bc8d490dc2 0xa1c4a58611126e 0x2c2a100c00312d2)) (q (w 0x1b842db853b0d9e 0x184449b81ff0406 0x2bdc2b0800312d2 0x20044038ab3161e) (w 0xd8c49d80ed026a 0x8044a982871296 0x24fc1008d828007 0x1bac29640038006))) (q (q (w 0xe33a800281db 0x255a100c2f5171d 0xa2e214868f0c2a 0x70a17ac4c70bf1) (w 0x362a410c0af07e2 0x15dc2fc493b8006 0x7c4600c4f11617 0x360e143894b189b)) (q (w 0xa1e1438c011295 0x23cc07f846b1a59 0x244c097828703ee 0x1bf40ff82031b06) (w 0x25942b18611126e 0x24ec49f8d950006 0x2ea2001c00312ca 0xc64b42878e26)))) (q (q (q (w 0xc4a7870d1982 0x244e4af8da088d7 0x1aea49dc46b1b0d 0x2ea636286cd0992) (w 0x244a64bc93b12a5 0x1b1436686b90962 0x1874021823305ee 0x1cb41e18b090c3e)) (q (w 0x1a64673833b0dd2 0xf0e308895f03fa 0x11ac4b286fd05e1 0x35aa178c611126e) (w 0x24cc22b8c010616 0x30ac327865512b6 0x35bc1e1868f12ae 0x1d844a9893f03ee))) (q (q (w 0x1bf4001894f0ebe 0x184449b846b12ca 0x1d7c2b589528787 0x3d44a586eb0a52) (w 0x1e0c19b8b2b05e2 0x7fc10183c310fe 0x259437e8003129e 0xbc6308893708d6)) (q (w 0xf0e34f84ed0d99 0x1b2c35086b9053d 0xf0c48984e30d9a 0x7f43b0893f1952) (w 0x1cbc235896512be 0xa2c39f41fd8e5a 0x252c28485271a12 0x253c10285590ace))))) (q (q (q (q (w 0xcdc3fc887b0006 0x80c23589650dfa 0x24ec4a981fd03fe 0x24dc17888f301fe) (w 0x1a459e42058c22 0x15c4278883f0bf2 0x339c4ab864f12b6 0x1fec3d18003129e)) (q (w 0x35c449d895303fa 0x80c19b8ab31156 0x23cc07f820503fe 0x184449b86fd05e2) (w 0x252a0fec46b12ca 0xcdc59580f51556 0xc4a781ff0406 0x24dc23589650dfa))) (q (q (w 0x11cc2f741ff8c22 0x253c284856b0a4e 0x325a101c1fd0006 0x80c4a5420583fe) (w 0x24ec38e89530ace 0x1bf41028ab31156 0x184449b846b12ca 0x252a101c1fd0c9a)) (q (w 0x22ac38e85671496 0x172c0ff89131566 0x1bf4001894f0b9e 0x184449b846b12ca) (w 0x80c0fe864d192e 0x7f61de8ab48007 0x3612001c00312d1 0x1fba001c00308d6)))) (q (q (q (w 0x107c2ff41ff883e 0x8162b883928407 0x22da145c56d0f01 0x193c5ee42f18aee) (w 0x107e3278bd68727 0x79a235c64f18d9 0x1be45a941e78e16 0x17fe332879888e7)) (q (w 0x315a308c7071141 0x15c468747818c9e 0x1fbe3848bf68f33 0x227a450c701189d) (w 0x42c4f1489f8e0e 0x22de3328d228217 0x177a479c1e917fd 0x192a2edc5db0936))) (q (q (w 0x2ff22efc6470dc6 0x143407b46478ca2 0x192e2d488a081ef 0x23ca450c66b1ac1) (w 0x195450e48f3877a 0x3945ce49138ca6 0x166c2d084909267 0x85c3838612926f)) (q (w 0x1bac6bb493b8bfa 0xf043a1874718d2 0x6c602493f8236 0x11c436586b91297) (w 0x12d411a828104fa 0x14a4296829f0086 0x1cbc39682070572 0x31a43a3868d0dd6))))))) (q (q (q (q (q (q (w 0x10e08d83c1155e 0xa063278aed1275 0x253e37e89631ae1 0xdec06c80530ff9) (w 0x9bc19b8333058a 0x1f643c18b07069a 0xc12083131012 0x9bc15283328ffb)) (q (w 0xc4c3ec87830ffa 0x1dd413747fd8482 0x9043288c53059e 0x3643bc47758c8e) (w 0x184c1a6802d00a6 0x2acc51d8a49066e 0xc4c38387d30fa2 0x85c2fe8347006e))) (q (q (w 0xb600182410ca2 0x1e0c3fe8023066d 0x3661a380370626 0x10bc39284ff1065) (w 0x9c2558c430ef2 0x21fc309860f134e 0x9cc137804f01b2 0x1ddc4138891005a)) (q (w 0xd1c01b87070fc6 0x9043288635193a 0x85c18987750bfa 0x1ff600186470d02) (w 0x141639585051065 0x1c9c2178bf31065 0x12ac41b8c3f103a 0x13f45d847278006)))) (q (q (q (w 0x1cac282883316ae 0x12ac15387fd0e4e 0x36443f86130c1e 0x32741a380370e0e) (w 0x13c13786470d02 0x904328863504e6 0x227206cc0030bfa 0x87419b41ff83fe)) (q (w 0x90c03682728a0b 0x1cae0018cf68e4f 0xc1e35083070d99 0x25c440ec2410699) (w 0x33f431289c70456 0x1c1421489c50d32 0x202453d851d0da2 0x28e442b8a8b10ba))) (q (q (w 0x236a413c9a3026a 0x1ae40f086cb05fa 0x1a84270829f02ba 0x1cb43978747184a) (w 0x23f45578c9f0782 0x272c4a088270b4a 0x16dc51c885d0f4a 0x156409a857d1386)) (q (w 0x270433a835f1346 0x209e38c8a790aea 0x69c00681eb0309 0x6165f78235034a) (w 0x9c24a9c72d155d 0x1944120885d00ea 0x271c51c88db041e 0x4d417182fd18d2))))) (q (q (q (q (w 0x1b2c07a81e70b6e 0x138441389c31382 0xcec4e2857d0aea 0x268c1b589710d72) (w 0x19d438f855906be 0x10c350829f137e 0x1d1c37086e90e5e 0x272c4a08aaf0676)) (q (w 0x32d437a42718782 0x254c1388c2492af 0x12d43a34271993e 0x29245238d1a92b7) (w 0x258e33a8cd692bf 0x270c4b2c4f30bf1 0x71c0eb8b4f11b6 0x40442e87a502ba))) (q (q (w 0x25a62af813511fa 0x16c42db8d3b1385 0x40441389691472 0x268c09a827111fa) (w 0x258c4df855f06be 0x1c34413871e92d3 0x26fc08089691382 0x19d413888fd12c6)) (q (w 0xcdc452861284e3 0x13c42fa48278e0e 0x57452a8a38914b 0xdec1be834892d3) (w 0xb1457e863286fb 0x191c4bd42c7858e 0x57a4d3c9ad1426 0x1d7c50849e3826a)))) (q (q (q (w 0x2bb62db853a94ab 0x1d1a57eca2118e5 0x17ba1dfc6a1077e 0x2cf62788b2b8aee) (w 0x15dc5a9c1f70bf1 0x112457d4b9d89e2 0xc51c85390252 0x2ec608e8caa95f7)) (q (w 0x2f5e09b831b0699 0x22a2111c2a30445 0x158c09a847312be 0x2eee5dd852297bb) (w 0x1d6c5164bef93a6 0x2ff63ac8a1a97ef 0x184c30682ab0d2d 0x226a155c6d90d9e))) (q (q (w 0x23ac00b80110036 0xbd617a85f291d7 0x227a5ffc56b0a4d 0x22ac3c18c059476) (w 0x159c0838d711166 0x16402e854e9857 0x1c4422b8b9a987f 0xf8409c834e989f)) (q (w 0x307621d8c1c98a7 0x2a8262bc831089d 0x31b600185bf0b86 0x582521c3151485) (w 0x282639c12f03a2 0xc05140a18006 0x2e9e0018ba68147 0x8f245ac0031169)))))) (q (q (q (q (w 0xc5ab423d8006 0x26001800896af 0x2fca3b8c0030ee1 0xc3bd4bf38006) (w 0x1dce00187728ef7 0x1f8a3bcc0030ef1 0xc05247e38006 0x1f9600187e4814b)) (q (w 0x1dda3efc0030fbd 0xc3cb47778006 0xa3e001828e8f2f 0x4f262cc00318b1) (w 0xc550413d8006 0xb9600182e49543 0x4aa3f5c0030fd5 0xc622412b8006))) (q (q (w 0x2fe60018bf8988b 0x351a64bc00319b9 0xc4534cab8006 0x229e38589b08007) (w 0x335e3bc87cd0495 0x33764d7864f1361 0x25e267bc7790fc5 0x1a5a68dca05042e)) (q (w 0x17f449d860f0956 0x1e1a691c2170e0e 0x25a23c3c07716ae 0x35860808d47826a) (w 0x6c008801710e9 0x13a43614a17942e 0x1dec2484d778d3e 0x36160f984149b07)))) (q (q (q (w 0xd346c3c6db0c65 0x50c2a84d8b9102 0x1b326c8c5110e2a 0x36562788d938d32) (w 0x23c26ccc217066d 0x240a6cfc1cf03ae 0xaf40d34da181fe 0x82459b4da3857e)) (q (w 0x3c42ca8182966f 0x36962af8a388307 0xace15e82b30829 0x369e0e8812f12d1) (w 0x36a6148829b0789 0x36ae384839f1ad1 0x10ec297803308fd 0xc4c09a834a9b5b))) (w 0x171c097853a9b5f 0x1b63 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,419247152002633912475140212974032112369668),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(21,89464347758918367367462917),(22,1002839641639843438053548269609),(24,515044718053547161499015979150),(27,1491011),(33,1139536064345972893),(41,13208337187768711176199),(72,7674638256169058181253),(74,62870636653085369849487496),(75,1026920227353051177),(80,389300641935207681905832873525591345864708),(81,38365811920806453636391324482660539411576364630033),(82,3189150858733424164177580376726053472253952017),(84,9335169513865214394488),(88,38884340957047103400135936313234882695),(91,3246874675845255127048),(97,113260906021007),(98,4219251282054889266484086431613062),(104,4219246330294769081509776649846929),(106,1044961022799421613),(108,59488956659663841706005026728650768388),(109,8560329700476840444040),(113,129660319644891343849947155),(118,138003005079700),(119,8560320693277451485382),(123,118761551470739),(133,2048751176628746425861783922286597),(149,983009019246974761539977084959),(158,212945636025492529259076435972),(167,117659959279767),(169,16912769145),(172,139104060145851),(178,11363757332347545362452),(191,232751467765222564116929134614),(193,116010960257179),(194,37887561961829607508515083702670434452),(204,1531272257522393141),(218,9076798002144061571207),(219,139103590326429),(234,136904768684247),(238,126035018222850514941829173),(243,9187550532977523703905),(254,139101979811997),(255,1022661787384852826866206785586),(256,62870599741582824055120008),(257,216060880781411),(258,123709487833223),(271,139103590383803),(272,10773348923201055662084),(273,10773348927599706152964),(281,810742502202318980),(282,1026915284316102788),(283,1026919682631049348),(286,2150190453584585897409895756611588),(292,7261830578286269596025549368918022),(293,10847144907794660253702),(294,10847144912193109417990),(302,819750800968704134),(303,1035923583082487942),(312,1139547607808778304),(320,299616552156315041901262053417),(323,8781695141208258961583),(325,15369691349),(327,1806001728584532012),(341,901327947572963502295234478148),(343,126034501461787381667758092),(345,1067459227310989472),(355,886458763716739078921877053478),(360,125732343802867218601263118),(363,869298093920936096),(370,14905446628855839596585),(373,9076843046387410460847),(376,125909182619784),(378,123709555335328),(383,8633945523490613698722),(385,8633945523490613641361),(387,1139538263033618577),(398,14905230450026009223186),(405,837769598330101906),(408,1387141674136010772),(412,19275672069133640936976286897315938316),(413,16980418748),(414,436895897662758934),(424,2231322579063310946018978504687638),(446,1396149423549374502),(451,1270082716897075218),(456,8560050449808729636913),(457,13208413748962578186278),(468,1040457422433992870),(470,8633945525139679756445),(479,16980025517),(481,1139538264174731440),(483,1135011022027219100),(505,105565935550622),(507,1035950524204638342),(523,80273342496835),(527,13208413752811003355174),(528,887298196832829572),(529,896305396087570564),(530,950348591616016516),(531,124804368744580),(535,1459212463857246212),(536,1459221259950268420),(546,1026937276964839556),(550,1468220762757849094),(551,1468229558850871302),(559,11363716799950899027988),(561,1035945575865442438),(565,13208413748962577801223),(569,1693419987123503145),(573,1062977069301235887),(584,15053020595190753755202),(586,923326993851793540),(588,932334193106534532),(590,986377388634980484),(591,119860593524899),(599,881448370657337264750505599044),(603,887303695062114436),(622,184724061036560),(629,972890232742617221),(642,93091568209844249846513669),(643,14757800630218742456338),(650,981902380739747986),(654,12544200349672429617172),(657,1693419987324821589),(658,16980590653),(661,136905708339425),(679,999917878962077846),(682,123709488226454),(708,102762974739760578751537172),(710,1040450275608510614),(711,124826092304153396034289690),(715,1071984270166909094),(729,14610298741271156064322),(748,1008928926440472731),(749,123160269340830),(751,1071984270166769830),(767,1108012515215138985),(769,16712007895),(776,107598382910851808959569961),(779,107600485893723258083909700),(780,1049447026616762533),(795,1062976519612530855),(796,118761551708181),(798,12618036870511105581135),(803,13208364209366676987945),(805,126035128849273411341033549),(842,1639370194458083372),(843,1639378441399271468),(852,116561118240852),(853,1135037413527748780),(861,131407076245678),(867,118761551200403),(873,945894392933638166542572634174),(879,136904768757975),(915,10920940922624901677063),(917,30225949706249592599789572),(921,138555311210682),(923,1139548160517480621),(933,8302034751047723122833),(950,10367466534026235920406),(951,3210116313280386695188),(952,1769950938648330244),(953,1787965337157812228),(954,886396201694677381888801579044),(955,1751958533056086060),(956,1823994134176776196),(957,1842008532686258180),(958,7748447747163028619411),(959,217903744076384856869003640854),(960,4464598511229095051300),(961,3547445),(962,1860016886029533206),(963,19948751844240868136501252),(964,3350793),(967,14462598659849064669190),(968,3318031),(969,626472017450429907409703501986),(970,3481873),(971,1769972931565568044),(972,15101255887),(975,3449113),(977,3514649),(978,3547417),(981,3350811),(983,3416349),(985,3514653),(986,3547421),(987,3383583),(988,16913358969),(989,3514655),(990,1139538264443338916),(993,3219749),(994,3350821),(995,3186983),(997,3252519),(999,3350823),(1002,3481897),(1004,3547433),(1005,14757656497436332810258),(1006,14352044320389790793794),(1007,1783483730447679532),(1008,14499618272979467206722),(1009,1819512527466643500),(1010,1842030525603495980),(1011,14794766178158820032578),(1012,14942340130748496445506),(1013,32038895664264827462058000),(1014,107598678058756989990314020),(1015,126033763704625420093005844),(1016,15385134060406556999730),(1018,138551351017569),(1019,3449141),(1022,886396201694690895436865437737),(1023,6936696435076882399379),(1025,3449143),(1028,3547447),(1032,16979435581),(1034,160950945671151468505186172948),(1035,2793769),(1037,3547457),(1038,11437445226701466705942),(1040,549700692256037300499918233735),(1041,3252551),(1042,3285317),(1043,257522057164172478927826354196),(1046,3318087),(1047,3318109),(1049,15938536382617843548210),(1050,15790962430028167135282),(1051,14610298737421724516418),(1052,80273342496875),(1053,756685010740740136),(1054,1026900988382969956),(1055,1040450275608494216),(1058,1720506457483100222),(1059,954843394345042004),(1061,1387155418031472676),(1062,3449173),(1064,3514709),(1066,138549740183592),(1069,17282053251296826546188019068156821526),(1071,864771401797632064),(1074,1134987379439861884),(1076,963850593599782998),(1077,1720506455603789875),(1079,819735405523927094),(1081,1035908187637710950),(1082,1008886589873487968),(1084,136354073288824),(1085,3481957),(1086,2924825),(1088,3383655),(1090,123709555318944),(1091,13245185631672781676566),(1098,269902968788186869195566759980),(1100,810728206269186100),(1101,657604719426961424),(1102,15237560107816880586802),(1103,881506399244266231986032812052),(1104,1139547610291798184),(1105,126034354072493372836585513),(1106,15101313184),(1107,1121532109115932726),(1110,103065538357668497993728060),(1111,1044962122512498852),(1114,419247152002633912475140212974033521770502),(1115,76473266007797403948957853),(1116,3416445),(1117,1117012568181407864),(1118,103065206253218178899132484),(1120,3383679),(1121,8560329705973257527462),(1128,12618099919256688451606),(1129,8560329705973257527465),(1134,9076798003793396162710),(1135,1544768760739938326),(1141,981897982155816976),(1145,5132029043999939549621778342191249),(1151,1396151622304178198),(1152,76473007636265341965115548),(1161,1035953266741813289),(1167,131407076245681),(1168,711649014467035166),(1177,9076770979995400183955),(1179,123314344747336099095494722),(1181,107598235332395619655786537),(1183,1139536614101786781),(1185,70126147164355531113824388),(1186,4990022473165680938140083596443780),(1188,1396163716932083743),(1189,8634058124478226407589),(1191,36573843362459620236214292),(1193,139102919237789),(1195,9224480048822248685746),(1197,139101979844796),(1199,124825059259460919339827222),(1201,139104932765877),(1202,123709554950289),(1204,28413003779760657459757076),(1210,1013428676703101064),(1223,125358553636981),(1234,70126147096801536703266948),(1235,886434589627921210525738639456),(1246,122407650373614628820762655),(1257,12618117933655130808342),(1259,138553766912117),(1261,123709958062287),(1262,8560329700476370673860),(1263,125356406153333),(1264,1044958823105200264),(1265,10330573045877004468232),(1266,2352977417163207235222985291218964),(1267,11474424316780132057138),(1268,287228385538451353318900097044),(1270,1116972980930379896),(1272,93393799696301145501483044),(1278,981901280825409620),(1285,981902380337037398),(1291,1008926177124515936),(1308,12617996333166656921622),(1309,3416421),(1310,10367493556174091501590),(1311,28413003779752411122548744),(1312,108313439240333),(1313,11363716813695129968693),(1314,1387155418501275701),(1315,3383639),(1316,3383607),(1317,14430150861),(1318,26598655675514100539113492),(1319,26599504257267789491077142),(1320,3456759802112509794809503356636015011421011972),(1321,10330568541177865568276),(1322,125359358943332),(1323,10367493556174091599894),(1324,8302039248048467902494),(1325,12617996333166656643094),(1326,1396149973036736534),(1327,11437373172956055117855),(1328,6936791021115222950025),(1329,56826191963905616159858828),(1330,972894631594729605),(1331,139104798679228),(1332,11363716799950764785693),(1333,1720435537103970366),(1334,1067452076055625780),(1335,16980566252),(1336,9297884160865784561694),(1337,8633945526239057166495),(1338,13208364209916567396422),(1339,977380083239649332),(1340,977386680309416000),(1341,287230502265566441726428758036),(1342,9150310206077084893214),(1343,2531613),(1344,139103590424757),(1345,36573474423088291454156820),(1346,1873563973225087064),(1347,12654934865557425012774),(1348,2548021),(1349,3416405),(1350,1049444273005002792),(1351,1139538264443338948),(1352,19275672131039408277628379748389519372),(1353,11363865449525263376434),(1354,118761551708365),(1355,999917878961758343),(1356,8412724170455587283040),(1357,10330573013988818427912),(1358,15101264032),(1359,11363739315200122454036),(1360,262470492037476332793191841836),(1361,138555109081185),(1362,968383332164452484),(1363,139104999710901),(1364,3088693),(1365,123709488275604),(1366,1117009263874285657),(1367,139104999612573),(1368,9335106446975810519202),(1369,3416373),(1370,16980222140),(1371,10367592619970448998420),(1372,2793781),(1373,12581201904967103053844),(1374,217903139613466041255649902612),(1375,703177750965524787600768081940),(1376,19275915559573569796066474858350149652),(1377,9076770979995400429718),(1378,16980082797),(1379,113945538557683450266664980),(1380,36574286156390378748010518),(1381,1139541563179573456),(1382,136903694934185),(1383,102762974708232081482604564),(1384,123158188204128),(1385,131407076188334),(1386,1071984268623323333),(1387,1396163717603188789),(1388,1139538263033618601),(1389,16980566204),(1390,1391646373409366038),(1391,36572293687334791498874900),(1392,7932955736241568268438),(1393,3121461),(1394,16712122593),(1395,1396146124611698710),(1396,9335097462319832539309),(1397,102762974726248130400378900),(1398,12618009843965539008534),(1399,1044961022799683748),(1400,9076816018191502762162),(1401,12618009843965539008582),(1402,11363716812595618291732),(1403,136905708339413),(1404,3137847),(1405,31240779577655527425642152473633415434457522946052),(1406,1026940575633997924),(1407,9335106447525834768546),(1408,11363716799950899028004),(1409,262473514794756239832709087236),(1410,1139531116677685405),(1411,1396149973036736550),(1412,9335106447525364908189),(1413,123709354016928),(1414,9224412492627606724791),(1415,3514711),(1416,2810167),(1417,102762273731957281459183645),(1418,869299193499615293),(1419,841837009926003066741935742996),(1420,130857454665901),(1421,136904768676053),(1422,76171108339870595209101516),(1423,8560320698775009263749),(1424,100067437764742),(1425,1544764912113598486),(1426,287229897655069168270947041300),(1427,98966516178965),(1428,6896781871368011104488711931592724),(1429,123709958037712),(1430,76171108339870595208839340),(1431,67102393593621030745907350),(1432,10330573020586693541905),(1433,117658348167263),(1434,9076816018191838306482),(1435,8634116660276118233255),(1436,10330573028283878998023),(1437,1387155418165714980),(1438,15101313237),(1439,2531609),(1440,3247009793181334372383),(1441,105565196656692),(1442,3579064713799797219359),(1443,846776245680496677),(1444,9335097462319832473764),(1445,1396149973036613663),(1446,105564391350312),(1447,105563586043937),(1448,2793753),(1449,1013428677374386333),(1450,1013428677173092512),(1451,1751936540138848260),(1452,170427993604127),(1453,1135044007442743360),(1454,2810165),(1455,9224227824150620070042),(1456,1121513960731312182),(1457,819741999438938135),(1458,10330573027183763193861),(1459,1031443076219043973),(1460,117112082825237),(1461,963862685744357416),(1462,9224480046622218576019),(1463,8523260544995784310824),(1464,9076811516241478590614),(1465,1108009767241474203),(1466,7084252354570109820981),(1467,11474271178448809017366),(1468,3481959),(1469,963886880570155060),(1470,11474397264393022095380),(1471,16980476115),(1472,972895731307806868),(1473,107598678076773038303895588),(1474,117112082432069),(1475,1139540462594072772),(1476,130857454641328),(1477,1022571721747150195846537592854),(1478,819740899793092629),(1479,62870636662092569238446216),(1480,12544348968460132958237),(1481,7674638256169192398983),(1482,1013428126947508360),(1483,105565935476894),(1484,74357239914028594649227462),(1485,9076811514592278274246),(1486,123709353894045),(1487,972895730301067411),(1488,9150553435095270719608),(1489,74357239909522245437104278),(1490,74959341208183481526050880),(1491,33551491928950896100589612),(1492,1062977070844739758),(1493,8302007728900270194847),(1494,1013428677844263072),(1495,1013430327178879136),(1496,7859209291242790887558),(1497,1720435537103798323),(1498,1135024764445753439),(1499,71937838568131166416920721),(1500,9076843046387409543207),(1501,1544801199621595221),(1502,75564874335441879278280861),(1503,138552693170293),(1504,139105000005820),(1505,138552827387990),(1506,138552693170260),(1507,138553901129830),(1508,138550679904310),(1509,75564874335441879278280851),(1510,130857253478576),(1511,1067447680156934276),(1512,136352327770232),(1513,8302021240249378193558),(1514,138551350992960),(1515,1396163716931960851),(1516,8301827554674377588872),(1517,6936718953624775065733),(1518,36573732709031619284246566),(1519,302092432050332777926875299860),(1520,127558718603469),(1521,138550545686580),(1522,9335106449725394895010),(1523,102763306749625409194074141),(1524,9076870068535266418886),(1525,9334867750697129189524),(1526,1139540463466348708),(1527,4464580491881843695638),(1528,68915708450501035595899028),(1529,262468981064678267941168398340),(1530,12953493571),(1531,138553900974177),(1532,1787965339640979460),(1533,9261373529272213880982),(1534,138553498476640),(1535,1013428127954256068),(1536,15101239456),(1537,7932901679850289528979),(1538,1032535084037082625523725967380),(1539,9150454357554480742416),(1540,7121280982050014674960),(1541,1396149973036482579),(1542,170428463505427),(1543,1116998822607650870),(1544,3088681),(1545,10330573044775949426707),(1546,1396161518378606614),(1547,2352987321590326536416250669817885),(1548,16980082875),(1549,108202698242201285109932073),(1550,7969952820925654245509),(1551,972894631594729629),(1552,9150589481488032718968),(1553,9150553451590092841080),(1554,981897982156210240),(1555,62870636594536924620849285),(1556,11437229051169969717255),(1557,36573991008492346086432809),(1558,1396149973036711967),(1559,105565330874422),(1560,117112081784853),(1561,869298093987987519),(1562,14430150804),(1563,2941239),(1564,614083549412826601206813065336),(1565,1540278907021320247),(1566,74960485212607560323203220),(1567,999917878961578119),(1568,1040453574210543826),(1569,1639378441399271473),(1570,3099395315889445421062),(1571,126034796735813694035361812),(1572,13134604256868827963428),(1573,1139542110049312935),(1574,123709353894047),(1575,1040455223679320279),(1576,1697905440177946632),(1577,1396163716931960863),(1578,10330573044776553414661),(1579,1837524728295251974),(1580,462803294968600701273900144005811613515780),(1581,108202698242201286787850310),(1582,869298644079050780),(1583,36574286156390375056654344),(1584,107598678076773038438522948),(1585,824258248214839326),(1586,626468390599008423199957573777),(1587,16980082867),(1588,1139514071965794452),(1589,1139516820744863892),(1590,262472003526792244406432153644),(1591,1044943978355630216),(1592,108312969494662),(1593,10330573045877675646984),(1594,10920940921525859852293),(1595,127008023158934),(1596,93693780387184392930508809),(1597,138551350992993),(1598,869294795519344656),(1599,13134604256868827963460),(1600,1396146124410372127),(1601,70730204196258027511496836),(1602,12064648055249806393410),(1603,76471568700152851159310493),(1604,614085362838499057492575682680),(1605,972895731106373767),(1606,10921224649951181832200),(1607,102762974726249779869425732),(1608,16644571233),(1609,16980336828),(1610,9335183041156771053688),(1611,421967749342159459622661963987299036446724),(1612,1013431976445862045),(1613,869299194304913553),(1614,13208332683068297371689),(1615,139101979713693),(1616,127008492937429),(1617,1932061833804546056),(1618,864791189852258327),(1619,139104999612565),(1620,1053948428160475298),(1621,262470492037476332793527459884),(1622,118211795656837),(1623,8560262142083711697029),(1624,609136625549358428175966994566),(1625,136905708282071),(1626,15436906723),(1627,1044953874766020741),(1628,138551350796352),(1629,70126110225840185393381574),(1630,1860020734655774742),(1631,7969952822025031950483),(1632,16712122584),(1633,16711876823),(1634,2040023),(1635,125908578640020),(1636,999917878961954951),(1637,69823657410009289765077124),(1638,170427993727007),(1639,7674633752569565028492),(1640,71637415128356456358346950),(1641,9335178519965427450037),(1642,16711950551),(1643,252559716987521837668862312452),(1644,1044953874765512775),(1645,11437445226701466550279),(1646,8486529194685113376822),(1647,12544240884268300673029),(1648,1013428677307007135),(1649,138549740380200),(1650,136350716665896),(1651,16980590821),(1652,138549739921448),(1653,940872213290279993158461399100),(1654,1044961021591658672),(1655,8634058124478226169896),(1656,1008923975550230568),(1657,131404995559591),(1658,123156577591336),(1659,262463237744553761983627837444),(1660,1062977070912282788),(1661,15237433991633413226518),(1662,1121526065091354820),(1663,9076770979996407218326),(1664,2231322579063310946033274303594518),(1665,16980476083),(1666,10330568541177865740320),(1667,85840706476247293465100300),(1668,125909182619858),(1669,1035925232349929606),(1670,129757943177392),(1671,123709555400911),(1672,123709958054048),(1673,12617969311018801217591),(1674,3088695),(1675,9224480049372071608498),(1676,16711999704),(1677,8412679160296561352741),(1678,1044953874698895496),(1679,15385147571205439111218),(1680,1013427025019568262),(1681,7383678546517717019819654160678953),(1682,118761551708293),(1683,136905708314840),(1684,1013431975909269661),(1685,8707908163813707849909),(1686,10330573027183696257046),(1687,10330613578824077721620),(1688,9076870068535266394319),(1689,1121520016569286804),(1690,76473782525639220854014133),(1691,136904298971169),(1692,136904298971296),(1693,15101313240),(1694,16711950558),(1695,72241878047170970334658756),(1696,3210116313280386695197),(1697,12581201908815595192340),(1698,123709555343455),(1699,28413003779760659003342868),(1700,1121531562716569813),(1701,118761551274117),(1702,15101313239),(1703,15976019915982854610997),(1704,887308094182588581),(1705,123709957603473),(1706,139104999809221),(1707,12885893187),(1708,584377824689863841435209760933),(1709,71335183677961894706446504),(1710,15385715024758487793714),(1711,986407079945396372),(1712,28413003779760659003342877),(1713,9334917296341484306460),(1714,1396180210076278806),(1715,15237573618615762698290),(1716,93091568137790504300855325),(1717,626467785988668793330532401328),(1718,1053966022494265479),(1719,139104060186781),(1720,1693419987324829749),(1721,846844682090604492249562013718),(1722,139104999710877),(1723,139104194724045),(1724,139100369084573),(1725,15237433991633413062711),(1726,1031443076219551892),(1727,113944505517494023846510599),(1728,36574286156390375056654356),(1729,262470492037476332790507159556),(1730,7121298999746992775313),(1731,13208364209916566986790),(1732,9076770979996205965462),(1733,1022632168259496368033604354070),(1734,15975272215088604815391),(1735,1531277205324726301),(1736,999917878961954963),(1737,1139538264443191472),(1738,1139538264443330736),(1739,869299194304921649),(1740,93091568209844249846685716),(1741,10330573020586693525521),(1742,1697887299444195350),(1743,86871887847441),(1744,954848888547090453),(1745,1067448230181314708),(1746,1540282755446382614),(1747,28413003779760659674423316),(1748,864795044384989340),(1749,11363577191111095369757),(1750,972894631460651141),(1751,1396163717401862197),(1752,1540279456911474719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676425,get4 s2676425 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676425 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ac3c18a8b1651 0x1d043dc4b299166 0x28c46d9c6870d1a 0x1a1c34687409b6b) (w 0x191403386429b6f 0x113a6dcc68b0d12 0x9d26ddc8371046 0x2c1a608c71d1822)) (q (w 0x9045a54dbd8482 0x187c1b48d509697 0x1a1c14b866b0c3a 0x73c0b042978d16) (w 0x36d62068db49b7f 0x41c0af4297852e 0x370e3d2815e9b83 0x2f7214bc2971441))) (q (q (w 0x90413a4a218482 0x36ce2068db297bb 0x1dd4156839b0fc5 0x2204199860f005a) (w 0x1f4c3e88ab31476 0x28d4383821704de 0x36dc4ce82410626 0xd8c2068369136a)) (q (w 0x19442fe867d05c6 0x1ff2016c983052e 0x36f419983db055a 0x22045248ab30626) (w 0x1f4c51d860f0fa2 0xa5e32885fd042e 0xb66d9802d1461 0x9ba33ec7a31a59)))) (q (q (q (w 0xc2c0164775852e 0x1ff61b18b20805b 0x260e01686611451 0x1ff24cec1f90bf1) (w 0x1a244c186451b72 0xb4514870b0d16 0x1a2e09a895e805b 0x315a3fec1350a7d)) (q (w 0xb46da49838ef6 0x26d6107861e805b 0x28a61a686dd1a25 0x1a36343868d0e7d) (w 0x315e30f8d510c39 0x36ce02080e70845 0x202409a8c151a25 0x30564548a471166))) (q (q (w 0x34925ffc50917fd 0x14dc1a74db58a12 0xab43074db78726 0xe40d04db98552) (w 0x1a3451a40398346 0xb601689cb0eba 0x90410b87070ee9 0xc5c11e41a38ca2)) (q (w 0x1dec4184775862a 0x36dc51049cb889a 0x220445988090482 0x15dc4ba4a359152) (w 0x1a2401686c49b6f 0x83c198402d8d0e 0x85c38383328d0f 0xb633a802c8d13))))) (q (q (q (q (w 0x1ff26e2c03f0465 0x15ac2f847fd8b6e 0x16746474dc78ba2 0x22463bb88909b93) (w 0x372e09480fb02bd 0x373610c842d0c25 0x90e121844b0725 0x1dca6e7c5c30921)) (q (w 0xcda6e8c7df047e 0x4cc3bd4dd394b6 0x1345144dd58252 0x5b2514c135009e) (w 0x1e5c3e4416d8702 0xf343f143818496 0x1f2412543cd87aa 0x376638983589baf))) (q (q (w 0x376e19882111169 0x1ee25b3c11916cd 0xb60168a310d1a 0xb3e16482cf0c65) (w 0x57a346c2370509 0x9d23dcc06d0266 0x113c518c04f00ae 0x1dec29e88311bbb)) (q (w 0x1dc26efc06d02aa 0x377c4158275047e 0x3ec6d284c11bba 0x13ec09a8d13020a) (w 0x112c29e4ddd9876 0x323a6efcdd50ef6 0x20a424884310b06 0xe161c2858e991f)))) (q (q (q (w 0x12be21584af0a35 0x1a1414687db1139 0x2bec2248c5a851b 0x2ad42e98cee8b1f) (w 0x7ac1e08953114a 0x77c03b47db805a 0xa342c7883698b7 0x291c27d80090ee6)) (q (w 0x218c2d7458f9102 0x219c2d747e78fce 0x14f429c8dd50b12 0x12a420c88a9148e) (w 0x2a2c27d851f0a42 0x13c42bf4cef9156 0x113a2bfc4830902 0x20c443385af091a))) (q (q (w 0x58c0998dd503b2 0x111c2bf806902be 0x37546e748318a62 0x1dec518853c9bc3) (w 0x1a0c1464a319baa 0x2f5c3408d82851b 0x1f826f1c2410c8e 0x2f5c41582631892)) (q (w 0x28a46f18983089e 0x278c2c484a9085a 0x202437d851f0a42 0x28ec54588b30f4a) (w 0x130461d88811156 0x36942ae84fb1a26 0x148c4548a47026a 0x41426089829877)))))) (q (q (q (q (q (w 0xd6c4e74de381f6 0x18bc3ab4de59372 0x174c612462f84ea 0xa7a6f3c8a5156a) (w 0x21bc1f683bf002a 0xf046f3835b082a 0x318c48d4de9805a 0xd1408b81111bd2)) (q (w 0xb8c6218781041e 0xc4444b83c10c5e 0x23ec1ad88fc8c5f 0x270a317c62f1887) (w 0x18bc6f5c9ad06b6 0x18be0b181c71bca 0x7ac1e0835b1bcd 0x4446f44c6398c6))) (q (q (w 0x7c463584f30122 0x246c60488d9041e 0x1a3c63187811346 0x37ac62183c10e8e) (w 0xde431780751bca 0x167444e831d06fe 0x147c2cd85850b3e 0x1f643d28761065a)) (q (w 0x4bc09488c11166 0x22a4523853917de 0x2a2c51d85fd095e 0x13ec2ae85231156) (w 0x358a317c5810df6 0x2d1c44e4c09876e 0x22a428c85850c26 0x310e07a88ab1476)))) (q (q (q (w 0xe1636b83850639 0x310c1c287291139 0x13ec19686fb1812 0x2272394c5231152) (w 0x37942ce8725070a 0x163c31781010e52 0x37342578dd50ef2 0x157427d86fb0bfa)) (q (w 0x2a2c4548761065a 0x4a429188ab1476 0xc721c2cbef0266 0x312c3c9437f86fe) (w 0x1c4c33183590c86 0x25044d189c7063e 0x127c3c9462f805a 0xd6c4d886630d3e))) (q (q (w 0x2a9c3a386e10e5a 0x22742fd862f076e 0x1bec3ab83c906fe 0x14e422388c1065a) (w 0xb452384fb0aba 0x96435b85de86ff 0x25043a18aff0cc6 0x111c4d189c7005a)) (q (w 0x291c27d855d0a72 0xdfc3908aa71152 0x12f43bc81230ec2 0x148421689830986) (w 0x4cc37d88ab1516 0x14e41c28bef0252 0x22a452384fb0aba 0x1d646f2437f8a46))))) (q (q (q (q (w 0xdfe3b0837f0987 0x9cc13b82c30499 0x1bb455788fa849b 0x30241a28c3d06b6) (w 0x40407a87610e32 0x1dc43e4824d041e 0xdfc0aa8129020a 0x1f645f78133070a)) (q (w 0x1d8426185231166 0x236c6a989c286ff 0x23646a989ac870b 0x17941c284c386b6) (w 0x372c6c08075038e 0x147c2c4858f0252 0x22cc3d28761065a 0x2204121837f0b62))) (q (q (w 0x17f42578dcd1152 0x148c4558a8b1476 0x18be37d84fb0aba 0x18bc07d85bf0b1d) (w 0x17f41218dcd095e 0xcb42ae84fb0df6 0x22044558a3b1516 0x90e1bf85231152)) (q (w 0x33bc43084c10fb9 0x148425485890b5e 0x22ac54584fb0a3e 0x1c966ea89368c5f) (w 0x1dec394c06d02bd 0x1c2274c439baa 0x3754621882b0a7a 0x1e2e184910fc2)))) (q (q (q (w 0x291c45987a51392 0x148425485891152 0x13ec2ae86fb0a3e 0x318e29188ab1516) (w 0x318c003835b1365 0x22a452388b30f4a 0x10b428f84a90b12 0x22ac54584fb0a42)) (q (w 0x1e37d855d0a46 0x1b429e805704e5 0x5541264c638266 0x378c3b8853d0f92) (w 0x22cc3ec84fb18c6 0x3ec08288a9148e 0x30f66048c3c99df 0x40407a871917aa))) (q (q (w 0x1d840038cef041e 0x1574291837f0486 0x23ec6bc83449ac7 0x26e26bcc35b1812) (w 0x37a63ac8dcb86b6 0x33bc07a820f1af2 0x157429180070202 0x1d841bf82431ac6)) (q (w 0xdc1ad89ba800f 0x28d43aa86468487 0x291c09a8da51102 0x31b21bfc5231152) (w 0x9d410982c5095e 0x318c1a786db0632 0x378c11f8d7f00da 0x1f6440486fb06fe))))))) (q (q (q (q (q (q (w 0x22ac51d8a8b1166 0x157427d8d131876 0x22a452381351b4a 0x30cc1a742758a46) (w 0x2ce411f82e3038e 0x191c1da8de31bba 0x9d434089c9121a 0x344c61d8da50202)) (q (w 0x22041218007026a 0x20243d287d9148e 0x13ec29188b31152 0x25ba003c7610aba) (w 0x1d844b8824386b6 0x5b40714275800e 0x303418d81d7039e 0x1eac3c4877b00ee))) (q (q (w 0x12a42168a290922 0x148452989e30b12 0x344c26086fb0a3e 0x4d46d2855d09f6) (w 0x5b60fb88a481c7 0x23dc2d8853119e2 0x22ac54580e30202 0x22c445988090f4a)) (q (w 0x4d46d289731302 0x9d429188a9148e 0x1e3b0800712e2 0x270c3f385811bcd) (w 0x71c3af87351392 0x1e94224872b18aa 0x106c09981291166 0x12a44548a470a72)))) (q (q (q (w 0x157437d851f0a42 0x148c4558a8b09f6 0x9d65f7812f123a 0x4cc1bfc1290e55) (w 0x291c29c87ab8836 0x8e43244a298952 0x9c01782730cba 0x271c38986011452)) (q (w 0x291c27d8539088e 0x28d609a89a3138a 0x148451a8c0904e9 0x22ac54584fb0a3e) (w 0x22a445987d917de 0x9d637d855d0a46 0x13cc51ac66d1b25 0x16940eb89c311b6))) (q (q (w 0x1e9462a89c504ea 0x9c017827705c6 0x4a445987d90e56 0x106c28f84a90266) (w 0x14844548a470a72 0x148c4558a8b09f6 0x2f545f786fb0aba 0x3154200827684eb)) (q (w 0x9d45148027005e 0x1e9437d851f0a42 0x22ac54588b30fb2 0x148c45484fb0aba) (w 0x302419d427597de 0x4043b08bd5138a 0x26ba13ac00704ea 0x2ce63a3835b0d32))))) (q (q (q (q (w 0x37a45f78135076e 0x1c13a8bef026a 0x30ce20c872a84eb 0x170c3ee4c3b8252) (w 0x218420089c919df 0x2f542f287350b5e 0x75c1c24cf18802 0x10642d88cf103b2)) (q (w 0x9c3ec802f04ee 0x30ec62a85e5038e 0x14842c487b90952 0x147c45987a5000e) (w 0x2a2c27d855d0df6 0xe1613a85231156 0x16bc4d98cef10c1 0x17946f4873506b6))) (q (q (w 0x33bc0eb84c299df 0x31540e385e5070a 0x16c400381351876 0x1e943dc82750b12) (w 0x148425484191166 0x13ec2ae86fb0a3e 0xe1629188ab1516 0x2c0c50a8d5311d1)) (q (w 0x1cc03a81c70bca 0x14f40af8d810982 0x162420c84a9070a 0x13ec37d851f0a42) (w 0x22cc3d280070aba 0x22a452388ab1516 0xe1613a85b10a46 0x22ac54585c3191d)))) (q (q (q (w 0x22a4004828d0ef6 0x41407d86fb09f6 0x148c19681350266 0x208404e428d8aba) (w 0x5c40b9885f053e 0x30f40d0803b056e 0x273c0f583c1034e 0x268c48e89c311fa)) (q (w 0x1d84261c02d1282 0x12842d485a10bcb 0x9d42d88719051a 0x4bc091810101ea) (w 0xa360038135070a 0x17922d0c1331875 0x3d42d887190eb2 0x16dc09a812f0246))) (q (q (w 0xa3428d85a10942 0x1c2ae84fb0df6 0x9d429188ab1516 0xa361c281050202) (w 0x16860f481f7124d 0x7a413b8a731b2d 0x23ec103820f045e 0xd6c6bc89af1236)) (q (w 0xb41fd8c5d1bca 0x148c45987d90eb2 0x40407a8007051a 0xe140aa812f026a) (w 0x5545fa8d5682ab 0x1dec1118c6282ab 0x217a111c7c51462 0x4fc0a28c3d0462)))))) (q (q (q (q (q (w 0xdd2146c4c3139e 0x1d6414644c3868e 0x1c642df84910942 0x268c48e89c90b62) (w 0x14f4260810101ea 0x554564822304ea 0x291c1c2810501f6 0xcb445987d91152)) (q (w 0x157437d84fb0a46 0x1c642618007138a 0x16dc13a42238ec2 0x88e13a85c70446) (w 0xa36484816d1421 0x5c42fa8d6d10dd 0x8c40f4802d0342 0x26b44dc8d7912a6))) (q (q (w 0x318a2f2c91b11f6 0x22cc3ec8d7f168e 0x361a3e2c8a9148e 0x9041a7834d0eaa) (w 0x17923aac7c51306 0x31741ad83fb0b62 0x1d6462e828d0eaa 0x13042d888811012)) (q (w 0x22a45238ac90a7a 0x1bec27d85231166 0x3ec08080f50aba 0x88c2db85c7020a) (w 0x1c13a838502aa 0x88e013872a82ab 0x57c26080271605 0x4d412142758a7a)))) (q (q (q (w 0x36942c48274851b 0x13ec28f85210952 0x1d844b8828d070b 0x26044b9855d0df6) (w 0x2a2c45987a5000e 0x148c4548a471156 0x1d844b8400782aa 0x261a146c155051a)) (q (w 0x245c4bd87590fb6 0x291c1468da50b8e 0x40447b85231152 0x36945b58155000e) (w 0x148c4548a47051a 0x2032003c53102aa 0xcc20aac3ab051e 0x1d844c5428d831a))) (q (q (w 0x1c640038376851f 0x32a42e9849e8bcb 0xc741bc81fd114a 0x260c20a85fd113a) (w 0x12342c08585077a 0x13ec37d85af11f2 0x26241f5841b0ef2 0xb44ca89a103e2)) (q (w 0xde600d8898863b 0x12041e1807f00f2 0x17d42e6830f0cc6 0x58c0eb88d709e6) (w 0xb44cc81f10852 0x13cc33184808eab 0x1d54034807511ae 0x2bec2488999097a))))) (q (q (q (q (w 0x26544d0831d0b3e 0x22cc3d2899b1232 0x219c223812f026a 0x2fbc09481331baa) (w 0x22a452385390836 0x148428f84a90852 0x148c4558a8b09f6 0x1a5a18ec6fb0aba)) (q (w 0x85c156c331055a 0x22cc3c1831d1856 0x14e420d8dd5112e 0x12a45f788a9148e) (w 0x157437d851f0a42 0x148c4558a8b09f6 0x14845f788a91452 0x13ec2ae86fb0a3e))) (q (q (w 0x1d6429188ab1516 0x32a4007809c863b 0x69c0b984b9061e 0xef415984150342) (w 0xfac2d089a11ade 0x1d6401689191312 0xc7407a8107164e 0xc765f7812f026a)) (q (w 0x134c05685cd06f1 0x1a9427980310bea 0x8cc0eb8bed11ae 0x10541de83bb11f2) (w 0x26544cb89a107d6 0xb40e389891232 0x20bc24785ae815b 0xeac405880f0eee)))) (q (q (q (w 0xcc418a818d054a 0xb8c1fd80ad1096 0x9cc13b82c30eb2 0x10a4254842d005e) (w 0x1cc62a851f0a42 0x179418e801f020a 0x1bec5f78135025e 0x1f643d2855d09f6)) (q (w 0x22ac54588b30f06 0x373a18ec0070a46 0x212c33f83171886 0x9d21bccc2b042e) (w 0x1ee4523899b1876 0xc5c44e42758832 0xe1411186850d06 0x266c6f0422382be))) (q (q (w 0x10643dc837e8757 0x1ee452382750446 0x148425484190b12 0x235a111c4fb0a3e) (w 0x360403a81c71aa6 0x16c44ca83ab02be 0x148425484190b12 0x22ac54584fb0a3e)) (q (w 0x157429188b30f4a 0x16243c183790df6 0x147c29084a90832 0x22ac545822309f6) (w 0x148c45488b30f4a 0xc7400386fb0aba 0x1d840b6898a8447 0x41c4ca8b270b62)))))))) (q (q (q (q (q (q (q (w 0x88e18e80070446 0x2b213ac4011315 0x278c00f82750eb2 0x10a418e8c550356) (w 0xb8c3d2815f085a 0x414290802f04ee 0x15744558a8b09f6 0x148c45987d90df6)) (q (w 0x2b61118073000e 0x93213ac9c918d9 0x1e5c26287c90c62 0x9cc13b82c31542) (w 0xfac6ec8a2686f3 0x1a044d9892d0c62 0xffc152827506f2 0xcc418886db062a))) (q (q (w 0x8e416180ad1096 0x48c29b827304ee 0x57c0d584a9005e 0x147c290858913c6) (w 0x4082807318aa 0x1bec18e8223000a 0x1f643d2855d09f6 0x22ac54588b30f06)) (q (w 0x1d7c29188a91102 0xe7410d8330800b 0xc446438ca8815b 0x17f41de889d082a) (w 0x16744c188f7130e 0x25cc24685850b3e 0x291c29c851f126a 0x7c409981291152)))) (q (q (q (w 0x4d44b785e507d6 0x10b45f7812f122e 0x144b681070a42 0x148c4558a8b09f6) (w 0xb437d855d000e 0x2f943318c648357 0x290c10d87e30582 0x75c0c688d50662)) (q (w 0x41c49a89810df6 0x198c2bf4223805a 0x88c0b1806904eb 0x25fc3ac89870b5e) (w 0x14c428b81ab15f6 0x260445987830f4a 0x111c28f84a90852 0x245c4548a470a72))) (q (q (w 0x1de44bd85e5025e 0x375443381330252 0x25b40838521085a 0x148c4558a8b09f6) (w 0x1c5f786fb0aba 0x6ae00289730e32 0x1eaa111c6991add 0xb5c1ac42a58952)) (q (w 0x1d0c20a86e11562 0x1cec4c342c3805a 0xcc418883970586 0x6ac152802f1096) (w 0x245c2f281f107d6 0x48c09a812f12de 0x22cc3c18bef0a72 0x148449a88a9148e))))) (q (q (q (q (w 0x1bec4b681070a3e 0x22ac54584fb0aba 0x144bd80070a46 0xa960278c5a8357) (w 0x375429e815f1b02 0x1e942168dcf0f12 0x25cc4548a471166 0x147c29084a91302)) (q (w 0x2a2c0d5858909f6 0x15744b885231156 0x1bec003896d020e 0xe842d7431d800a) (w 0xbc5b2833103b2 0x1f746ea8861004e 0xc741c285c30922 0x22cc3c187a512e2))) (q (q (w 0x26044b988a9148e 0x13ec28f85210952 0x25b408381ab0b12 0x148c4558a8b000a) (w 0xc7637d855d000e 0xc5c2fe8d670c5d 0x1dc3bd844f03ae 0x14f40af8d81009e)) (q (w 0x20dc3c48dd51046 0x22cc3d285c30922 0x147c25488a9148e 0x41c290842d0b12) (w 0x148c4558a8b09f6 0x25cc03bc6fb0aba 0x14003896d1302 0x1841ac43798356)))) (q (q (q (w 0x25fc0b887131076 0x1b6c0c6824911ee 0x2d9442583310622 0x375400f8027005e) (w 0x48c08389730f9e 0x245c09a896f0266 0x6fc0e18dcf025e 0x25bc48b81f107d6)) (q (w 0x48c09a812f0a6e 0x162418e8379070a 0x1e944bd81ab0b62 0x220452388b30f06) (w 0x12a44c089731152 0x25b4083851f0a42 0x13ec2ae86fb000a 0x1c29188ab1516))) (q (q (w 0x13c423e40078ebe 0xd6218ec6630357 0x96c32443798de2 0x31a4347861686ff) (w 0x8c01543ab8e8e 0x1a14341889c8057 0x10063b08bd487ff 0xcc2173c2e70fbd)) (q (w 0x2722247c211073a 0xe5c19d44c58ec2 0x1796336847c8b0b 0xab610b82ad113d) (w 0x2942161cc670585 0xcd230bc3130422 0x85c30b45858b0a 0x218c41284308c2f)))))) (q (q (q (q (q (w 0x268a218c4a90b5e 0xb9a317c8fb077a 0x12a439542e785da 0x1052340c51f0a42) (w 0xb34055472b877a 0xd241c1889c8157 0xe5c3438bec859b 0x22921c1c6990676)) (q (w 0x1dcc449468783d6 0x8f611e86328eab 0xcc2197c32f1139 0x7fa3bbc2110746) (w 0xd341a582410ea6 0x1fb42c185ae83ff 0x1eae374861c8b5f 0x22723e2c6e30c39))) (q (q (w 0x196430e47cf8ea6 0x1f3c09b8c0a8fb7 0x18043ed41378636 0xa7e016829e8f9f) (w 0x29ca058c02d0161 0xb459647db805a 0x1fb60168b088fbb 0x2c721d6c02d0759)) (q (w 0xb45f2480b805a 0x203e0168afe901b 0x23ca008c02d0021 0xb45584821805a) (w 0xc0e01683029047 0x6a00bc02d002d 0xb4632401b805a 0x1e4e0168792904b)))) (q (q (q (w 0x320a417c02d1951 0xb417f4861805a 0x218e01688b685ff 0x252a45bc02d1ad9) (w 0xb459b48e9805a 0xb3618c82cc805b 0x1f8a479c0111131 0x3384612492d879e)) (q (w 0x4400d886e9297 0x28c600d88649453 0x139c26f88b70022 0x6c00b8872916f) (w 0x9840024a738022 0x2ac635686ca800b 0x35c2564c4f10cf2 0x35fa563c107158e))) (q (q (w 0x7c44784aff8626 0x23ca2d0c5a1120e 0x187a478c01b002e 0x19bc11388f38d3a) (w 0x26540b68b269607 0x4400d883a9613 0x2c762fe860e9077 0x922596c1071231)) (q (w 0x13c29e424980a6 0x2d1e1ae8006966f 0x28c232fc65f115d 0x92a457c011002e) (w 0x41c4ca462d8c5a 0x19bc34c86249463 0x2f962fe861297ab 0x344a5fac6791a19))))) (q (q (q (q (w 0x2eee2ae84fb1776 0x302e17b8301053d 0xe12615c679050a 0x157437d80e3026a) (w 0x30ee0978d2c81c7 0x30f60f581f71239 0x3602621c1f11235 0x227262dc12f0392)) (q (w 0xfbc14f462d8c5a 0xd9c4d14c6387e2 0xd844c54b47968e 0x2b1a5a3cb471312) (w 0x2bec4e34ac78df6 0x13ec5468669085a 0x2a3609a8bee8cd3 0x1d0436682d5101d))) (q (q (w 0x319634f84e91aee 0x319e27886790d95 0x20ea641c02f0d01 0x5c514483b802e) (w 0x323e1f2829e990f 0x26b2125c2c90495 0x291c0714c439886 0x22c440487a51516)) (q (w 0x148c45988ab1152 0x19e469f8c669953 0x146544cef8616 0x27427280d29953) (w 0x18b2112c22504fa 0xd2c1a6875307be 0xd1453082248c5b 0x5c05d862d0622)))) (q (q (q (w 0x1dc424887c90942 0xdc42f80470ef6 0x70a05dc367068e 0xc4405f834b0792) (w 0x5441a28011053e 0x2c114809b0132 0x5cc0ba81710176 0x302461e81a70342)) (q (w 0x40407d810511fa 0x25044e7891d01ea 0x4d45dd8ca91386 0x1bec27d853106ce) (w 0x16fc2e385b1000a 0xd1c01b88a90b86 0x26629188b31012 0x2644c58b091951))) (q (q (w 0x1d645a38347006e 0x2663af80070b62 0x2640038a8d168d 0x1d04397829e8133) (w 0x2ee1f48c8e8137 0x26520a8c75f1385 0x17f425742258ebe 0x23c2114ca3b1516)) (q (w 0x262257c5cd0ba6 0x22ac6b840998ec2 0x41c2908a8b0a47 0x2642ae86fb09f6) (w 0x298627185f48c5b 0x9c017828d16c9 0x1bec03b83851baa 0x16dc04c80050aba))))))) (q (q (q (q (q (q (w 0x16fc25484910a32 0x1e0c3d284190b86 0x291c4558a8b1166 0x2642ae8d711152) (w 0x16fc2db84a90fce 0x1d6431684190b86 0x2642ae84fb158e 0xa363af89ac80ef)) (q (w 0x339c33786990f55 0xf0c16a8d76968f 0x379c6128bbb8fda 0x247445285cd0ba6) (w 0x23f40978c3d0cf2 0x236a647c9cf1282 0x1a4041816303ae 0x14c428b86690afe))) (q (q (w 0x111c20c84290e32 0xd8427d855d0a72 0x13ec2ae853900aa 0x22cc45487a5148e) (w 0x15746478d710b3e 0x12a428c8099000a 0x1dc3b08bef06c2 0x270a02ac62d0eb2)) (q (w 0x1543b0875f06c2 0x174c03d8a2880ab 0x22941e1857f0b9a 0x268c0f8830b0cf2) (w 0x1c6429885170ec2 0x1d644dc862d0852 0x111c5f7812f1236 0x35c44548a470a72)))) (q (q (q (w 0x13ec2ae809900aa 0x2b1c02a828d00ee 0x15627d855d0132 0x1a04cc2a90441) (w 0x20bc20a400780aa 0x1c03b8a8c80ab 0x1d841b389c8800f 0x266c00280071302)) (q (w 0xffc4544077800e 0x22b2146c3130e3a 0x18b65f385ad074e 0xa344d983610989) (w 0x14003898100ee 0x1627d86fb0aba 0x1e0a2813f13d9 0x28da03bc101121d))) (q (q (w 0x404483413f8eba 0x139c21b847e851b 0x131625487e6886f 0x16ac215808d1521) (w 0x89e1138b488cd3 0x344a456c6b70c89 0x13bc45d4a2990ae 0x2d445294a8d89ca)) (q (w 0x23b2563c4fb0a42 0x2a1c68943098612 0x2d2609a815c950f 0x2a639685d30151) (w 0x22925f7c5d31175 0x28dc1e08aaf0152 0x10ac3f340a983d6 0x32a62e98a60991f))))) (q (q (q (q (w 0x1d1c396869f1175 0x355e35c86c899e3 0x243c03b81d91649 0x1e8c58783849ac7) (w 0x359e40088071516 0x187a101c2031bad 0xa7a6b6c6990cde 0x20041a54d798d4e)) (q (w 0x57c1528d129aff 0x4d43d18b0f02ba 0x361e6e1885c854b 0x365e08081d9158d) (w 0x124452481370ef5 0x160c2e1879b0896 0x351c529876f164a 0x370e09a84fb03b2))) (q (q (w 0x30326ebc4f5171d 0x30363bd82a5100e 0x262a28dc8bd0a35 0x319a45ec8f9077a) (w 0xa7c45d8dd98d72 0x1cbc396869f1816 0x2b644b387430e8e 0xd3a6eec67909e2)) (q (w 0xa946068057100e 0x1f9c3c481d91a82 0x10ac21685190922 0xa9609a855f09f6) (w 0x28aa28cc057069d 0x232436947898bbe 0x14e442c8b0f16f2 0x1b4e22485c30d5e)))) (q (q (q (w 0xdac002835d136d 0x167c2e182a4981b 0x243c0ec8d611b2e 0x28641a380370152) (w 0x358a6f0c3d30e0a 0x286427d8de10152 0x37726f0c705026a 0xa926f1ca370782)) (q (w 0x358c6cb859f0ea2 0xd1c01b84fb0e0a 0x35846a084c1026a 0x2f426b1c90f03b2) (w 0x365a6f2c00506ce 0x2f5452484291aca 0x294c511879b0456 0x243c03b8d6303b2))) (q (q (w 0x286413083d31bc6 0x358e51b81350abe 0x30341b389cd1bca 0x2732606c763000a) (w 0x30360028c0d06ce 0x351c59285bf0549 0x3032152c1d91b2e 0x75c5924c0d86d6)) (q (w 0x37961b6898a9bc7 0x2684002899f0eba 0xb44564de7981a 0x2b24680402d853e) (w 0x33442d88c0b088e 0x1d0c39f85ef0766 0x15f438f86e109e2 0x2c9c1524ac98cee)))))) (q (q (q (q (q (w 0x1c142fe8ac911f2 0x1cd449c898d132e 0x266436985e3026a 0x19dc2be871f0e16) (w 0x14c428b826116f6 0x379c1b2898907a6 0x13ec6068005133e 0x35b413e8d0c854b)) (q (w 0x1c7c37182a50d32 0x144cf86770afa 0x2652152cc0d1bce 0x30341528ac98ec6) (w 0x14606899f1bca 0x170c0278dba854b 0x215c0af8da50a7a 0x373a606c4fb0f3a))) (q (q (w 0x13ec6068da51bbe 0x2b0419788489a03 0x22ea197c7090a42 0xe126e7c4df09ce) (w 0x1fec52387a310a2 0x4d452283858fe6 0x379e37186209bcb 0xcc46f4cb3f02b9)) (q (w 0x37b611c834c9bd7 0x37be59d86090a41 0x4fa34ac8910d29 0x1c244f24891800a) (w 0x1444889cc93cb 0x37c61f883589123 0x22ea6f9c75b1431 0x17342e98df5910a)))) (q (q (q (w 0x73c4764df78be6 0x1fc46f78a229bf3 0x215c34d87831516 0x174c6d288bb10ba) (w 0x1c2427d85b10b9a 0x229409a8313020e 0x243c0fb8361136e 0x1c2434787230c5a)) (q (w 0xd844db4def89f6 0x23243ab83e11bf7 0x4bc2e38da5161e 0x1ab43918def125e) (w 0x19e41858c671a1a 0x37f627486cc9bdf 0x1451b8def1be5 0x3632448c2a51122))) (q (q (w 0x29ec5928853035a 0x41c38484fb0a3e 0x157c44841ad825e 0x2a726c6c3651123) (w 0x37ce4488def8afa 0x171c4038b0f1b49 0x247409a83e114be 0x297e6c6875d1346)) (q (w 0x268a6ffc1d102b9 0x214c3d28d051b1a 0x7ac3ae88fd17ce 0x37cc0e382a509f6) (w 0x291252fc2a514be 0x111c2404d8d967e 0x344c27b842900d2 0x2c3c477852102be))))) (q (q (q (q (w 0x201c0ef8a8b0f46 0xf4c6d78a4f1002 0x13ec1b289b9026a 0x224408386770e12) (w 0x297e52f89cf054a 0x379608387091bc9 0xf460e883d1149d 0x37ce3ae875b1385)) (q (w 0x1a743664e0194be 0x38163b18a1a9c07 0x297e70089cf14be 0x297a700c5b11471) (w 0x360a448c89106da 0x224252fc44b0892 0x2d406948918abe 0x381e2cf851e9b07))) (q (q (w 0x36ac2908c8f0a3d 0x323e3848ab31516 0x148428f802f0861 0x2acc5458dab066e) (w 0x1c2427d834b1002 0x237c51c44318626 0x215c59b815e91bf 0x1c9259bc1330f3a)) (q (w 0x13ec290851f085a 0xf4c6478d7e8e4b 0xc4c27d85c30b7e 0x24b61e5892c991f) (w 0x10c62df83d30861 0x35fe67386e91ad9 0x2ad2179c2f31045 0x173433c88bb1776)))) (q (q (q (w 0x7ac4b38ca9114a 0x1450c88911777 0x369e2e38da69c13 0x17062e085c50989) (w 0x38242e2cda7125d 0x382600282a5020e 0xf343f282e90805 0x2acc40c80ad1486)) (q (w 0x41c384879d0f46 0x3752174c1d9073e 0xba40ae816300de 0x13ec33484910fd2) (w 0x7641cf81070e12 0x354a521c5bf0b86 0x38364768e0b83de 0x243c4f585b11486))) (q (q (w 0x1c4c12a83589487 0x2b6435d8c631c1f 0x340c6d486791aee 0x22ec276869f0e8e) (w 0x259c4528ca90b9a 0xba40378b649c23 0x19a424887e91baa 0x1c2408381d9073e)) (q (w 0x30c1ac42e989f6 0xe2c2cc81c50dca 0x1cb43a183c5064a 0x383c35d466998c6) (w 0x35dc1e18d0305ee 0x19a2707c6790d3e 0x318c70788bb0b9a 0x259c278867915b2))))))))) (q (q (q (q (q (q (q (q (w 0xf361e684028cd3 0x58c0568197018e 0x206c3d287830f6a 0x147c08588530ef2) (w 0x7641cf81070e12 0x19a425e82e8815b 0x7bc47680ad0b3e 0x48c09481331c22)) (q (w 0xcb427d8a4312d2 0xfec08389eb1122 0x243c0ec82a51432 0x142e280051c12) (w 0xa7a063c2a5020e 0x1bc4192810b915a 0x17163898c6306b2 0x144db8763018d))) (q (q (w 0x138c27688e8818f 0x35fc4808b470e5a 0x320c198466999ce 0x24065598a8b0fde) (w 0x288c1fd832d0cd1 0x31c7048a191122 0x1cfa063c005054a 0x1eae35284350f56)) (q (w 0x31a480c7091201 0x130426240c78ec6 0x2b1c3b78b250b02 0x139c26f81df1176) (w 0x16c46a985f511da 0x4d44f5873509f6 0x320e50c81eb030e 0xff442e87831489)))) (q (q (q (w 0x41c6a38da511be 0x34121fec1350626 0xc4c0ec8dab167e 0x41c3848c829aff) (w 0xff409a83d1125e 0x2912641cd7f121e 0xf3c55987e5073a 0x2c943ce89370796)) (q (w 0x78c69785b5149e 0x31c09a83fd1906 0x27ac448870909f6 0x31e1528107000a) (w 0x1406383611399 0xf2e3968d74873b 0x32ac1e7c3a31489 0x1e7425484c11566))) (q (q (w 0x2b1c3b78a4f164a 0xf2c48781d71a0a 0x139c26f88bb0b02 0x13ec6a985f511da) (w 0x4d408389eb0e12 0x16d650c81f10b62 0x2b1a49bc3c91629 0x7dc2e08d531bf2)) (q (w 0x16c450c89eb030e 0x2acc1e787e28b83 0x1e744de83d907ba 0x72469685ab149e) (w 0x24bc0d685c1121e 0x27ac39a87090b6a 0x5520d6c135020e 0xb240c6837b0552))))) (q (q (q (q (w 0x1e0c1a68a451676 0x29ec46f885d1012 0x4d40d68d471b4a 0x1c241ce89b70626) (w 0xa9408388910e6a 0x55600280c7139a 0xdee2d281db1649 0x7841e483090829)) (q (w 0x16dc6a388df038e 0x4d41bd890f077a 0x5541b089b70626 0x13ec08380c7139a) (w 0x22441528709000a 0x1e742628c4682ab 0x10c2184c15d164a 0x2de4318439d991e))) (q (q (w 0xf661b289b0879f 0x35121eec365006d 0xf0c222443189e2 0x11f413f82831ada) (w 0x9fe2788975196e 0xd94385852b1359 0x10c21ecc67707b2 0xa0c36544318afa)) (q (w 0x148421484871a7e 0x10c429c88571516 0x1c7c371827f088e 0x26b433b84f10afa) (w 0x14c428b83d90c4e 0xf661b2870909f6 0xcd2218c12f1bfd 0x81c6b644c58a4a)))) (q (q (q (w 0x17062f48a7a8b6b 0x22462db85e99a8e 0x21724dec1070e12 0x2b1e27d853b1a9e) (w 0xdb465288911345 0x2246083870906ca 0x292452381371a01 0x1fcc559842b085a)) (q (w 0x1c2427d8a4513ca 0x4de2df8313020e 0x71c1cb8d8d14a5 0x2b1c2d885f30e86) (w 0x19ec2be871f0dc2 0x270c65289e5820e 0xdb41b289a31122 0x220406c4891854a))) (q (q (w 0x209c3f9842d162b 0x85c2fe8297066e 0x185a623c3130e12 0x2c8c29d4617842a) (w 0x131638484c49647 0x2c4a55dcabb0a3d 0x67a647c7fb10a2 0xcb4450419f8076)) (q (w 0x1c3c31787429a03 0x1f6458a4d2f8dc2 0x85c307887f10ee 0xb3258ac3130bfa) (w 0x4d42f442cd9492 0x17a608387090b6e 0x9dc18a87cb05cd 0x2acc3ea884b049a)))))) (q (q (q (q (q (w 0x58c099879d0f42 0x41c0f0807512d2 0xa7c4068c18849b 0x13d418386cb0d6e) (w 0x85c12688d918fa 0x16dc2f489af127a 0x2cc2173c6670c4e 0x2ecc61647cb83c2)) (q (w 0x209420a89190792 0x1b2c35686b7101a 0x1f2c46b830f09ea 0x2c3c40487a51192) (w 0x262409a8a3910ba 0x30b633385b71272 0x31f609781d312d1 0x11c46a883050d99))) (q (q (w 0x1a64300861d0c3e 0xb9c6164d458cce 0x25b42f4896e9a9f 0x35b46a28d4e9adb) (w 0xbe44114d4f9122 0x353c38f42f9882a 0x353e333836906c6 0xb9e6b68d4505cd)) (q (w 0x7cc3d287cb11ad 0x358451c88f910ba 0x35860e38989026a 0xd8c6b68d4f05ce) (w 0x224433383690e3e 0x18244be42e78b6e 0x57c59d852104c6 0x20d43d287831516)))) (q (q (q (w 0x1c8442e8857161e 0xc4c5638a391646 0x41c38484fb026a 0x16dc2e089688c13) (w 0xab22e0c1070e12 0xab26a7cab31476 0x214c427878310f6 0x353c42b863d0e4a)) (q (w 0x10ac2168dd5112e 0x13ec2fe82171582 0x18f62e081070e12 0x26ba0f0c1e11b35) (w 0x1cd431e8d6d9142 0x26c44b78037065a 0xd8c17385e91122 0xc3c27a8ab09b1b))) (q (q (w 0x1f2c33a88d70c66 0x257c591879b0db6 0x25b4558c1350482 0x4d451c885916f2) (w 0x13ec1b489991312 0xb9c6c683630b6e 0x18244d642e79122 0x3636196857d1a8a)) (q (w 0x2144606842b0a41 0x85c59d87fb1566 0x26b450881351b37 0xcb427d857d1a8a) (w 0xdc31381070e12 0x2acc10b8b3a9b57 0x36bc6fcc8011ace 0x37fe0838709026a))))) (q (q (q (q (w 0x41c38484fb1b35 0x16fc6d54d9b826a 0x26d459d4d8d9b1a 0x26d61c286010d32) (w 0x36346d5c57d12f5 0x57a6c6c6610e3e 0x217459d87a504c6 0xc4c51c83851646)) (q (w 0x41c38484fb026a 0x361e6c38a389c13 0x1f940af81ff0f35 0xd3459d821104c6) (w 0x359c1c283db07be 0x13ec09a83131bfe 0x20d20ffc1070e12 0x2c3c02683df0406))) (q (q (w 0x2c8c46f86050e42 0x18245638a391b0e 0x4d4083870909f6 0x199c29542038626) (w 0x36361b18d8c906b 0x311c0ffc1ff1c11 0xdc08389ad1426 0x41c6238d9a9bff)) (q (w 0x383e62185f29c13 0x36366c68ae51bfd 0x171c48b81f10be5 0x1c7c33886090b62) (w 0x36344bd896f0afa 0x384e1cb83309b1b 0x385609785c71b0d 0x26526c6c3631b19)))) (q (q (q (w 0x36366c68ae506d2 0x363270bc36912d9 0x3542173c89105ce 0x2f0430e861f0776) (w 0x38664d786991b1b 0x1b8c37087350c7a 0x25bc4d8832d006e 0xb9c387870b0bd2)) (q (w 0x2ac231ec6751122 0x26644c48135110e 0x1c2c1b485b709f6 0x385c31e82e70e1e) (w 0x382231ec8910c7a 0x221e0ff86090b7e 0x21fc3c185250661 0x17f439f868f0c1e))) (q (q (w 0x221c4d889af042e 0x221e0838709006e 0x2ac66218ce11235 0x383c70bc5cd190d) (w 0x25a2558c91b1562 0x383e09785c70392 0x310c2be88851561 0x18140ff8d2f1c1e)) (q (w 0x1c2c3708dff110e 0x18f4173870f006e 0x4da443c891020e 0x4d456385fd0a4a) (w 0x4dc2928de4826f 0x2244443896f12fe 0x1c3c01b870b0dc2 0x12bc2f9413785ce))))))) (q (q (q (q (q (q (w 0x7c42be84af910a 0x2c9c47c8e0f1232 0xda44ca8743077a 0xf8446f45258dc2) (w 0x149417348878b8e 0x227a09bc1370c7a 0x214c427878310f6 0x14962dc8c7c85cf)) (q (w 0x1e0c31ec7771169 0x26223bbc13310a6 0xd3245ac36906c6 0x4d438483131bf2) (w 0x29ec2cd8e0891f3 0x41c38485b703fe 0x4dc4dd8971026a 0x1a3c44f459b9122))) (q (q (w 0x215c3a387831476 0x2ac627d853b10ba 0x3754156c8970559 0x1b6c1978dcd0856) (w 0x1e0c43d884b0662 0x1cd427d8853109e 0x16dc55882170e12 0x2ad4612432f820e)) (q (w 0x1cb41978725097a 0x2ac438489bb0e42 0xcbe3a181070b6e 0x199c1f883790c91) (w 0x23f44e387ed04b2 0x1c9422384490246 0x21445798a391626 0xcc43f987fb148e)))) (q (q (q (w 0x13ec10b832f072e 0x1c244a089bb12e2 0x24742db859b1346 0x4dc08388910a4a) (w 0x27144488d00865f 0x376a197c137065e 0x1c246c3838500da 0x1e0c1984379820e)) (q (w 0x2ac451c839710ba 0x1cb461243f1842e 0xcc4408889e897b 0xcbc57289c28b37) (w 0x19c4295432f826e 0x2b9668089c48e4b 0xcbc63ec2711315 0x9c45a1432f826e))) (q (q (w 0x23e608388f89a03 0x271c4d1824118fa 0x26ec197870b0e1e 0x4de448813712e2) (w 0xcbe09a83631365 0x20040af8c791675 0xffc3f8879b0fe6 0xd8c4c089b30626)) (q (w 0x1c24341868506da 0xda44cd84fb020e 0x4dc197c9c9065e 0x77638481dc826f) (w 0x1202448c6b50bbd 0x31e6005805b088a 0xcda697c4470f25 0x34bc57946178c2e))))) (q (q (q (q (w 0x23640f0879b148e 0x246c49e84fb104a 0x323c1984af38a4a 0x85c57983970c5e) (w 0x18244b789b1135e 0x19341b1836d09f6 0x182608385b7026e 0x26c2101c1ff0405)) (q (w 0x182430282031a8a 0xdc38f836d06d2 0x4dc32685b706c6 0x25bc3288d6c8407) (w 0xdb41b482030bd2 0x2662101c13706c6 0x16dc6b08651185a 0xdb46a2871e8c13))) (q (q (w 0x20945964af386d2 0x2bcc4cc824116b2 0x202449c8b27077a 0x21743d287cb11ae) (w 0x22d409a85b71472 0xdb44b68609132e 0x2bce326836906c6 0x2c8c5eb86d10d01)) (q (w 0x361c3dc826700e6 0x1e94545860915e6 0x28e442e88571012 0x80c4b688b5026a) (w 0xdb41b484fb0b6e 0x80e09b8363006e 0xa7a304cc931849 0x114c3c94af3977a)))) (q (q (q (w 0x250455a8609165b 0x182609b864d138e 0xc1c3f682590b89 0x48c46d88fd09ea) (w 0x214429d81e11626 0x1fcc3fd8a470f46 0x85c30483970662 0x271c2db894109f6)) (q (w 0x25c40838525123a 0x4dc326832d06de 0x1702304c20315ca 0x18242e0c365194a) (w 0x182c29046098406 0x215c3c18a8b1676 0x13ec09a8a3910ba 0x268a616c1070e12))) (q (q (w 0x1944616897106ca 0x4dc2db860915ca 0x170610185c10406 0x3402100c0830401) (w 0x366a101c2030b82 0x26b22e0cc2d0b7e 0xdc2e086098afa 0x15f44ca4ae59b56)) (q (w 0xdc0ff8d6c991f 0x4d44da4d0195ca 0x34044bf896f12fa 0x323c384810715ca) (w 0xdc1b683690e3e 0x4dc326820306c6 0x2b963288daa936b 0xdc30481ff191d)))))) (q (q (q (q (q (w 0x1c7c4da8ae51b56 0x80c1b1836d06d2 0x57a4dac1370c9a 0x99459d4ae5967e) (w 0x1c2409a88f9070a 0x15f44e14265820e 0x1934101871f136a 0xedc6a84203826e)) (q (w 0x23e630e861f0776 0xdb44cc85c112fd 0x1c2c09b89b106d2 0x1706101870f006e) (w 0x34e44dac1f1122d 0x17a42d885c712f6 0xdb44b7896d185a 0x1704328870f06d2))) (q (q (w 0x25fa2e0c203026e 0xda41b6899903fe 0x1c3c01b870b1362 0x1b8c3708e1883ff) (w 0x17a61b683690e1e 0x9944cb8a6d1b19 0x1b8432687350bd2 0xda438780370dc6)) (q (w 0x774514426586da 0xd343a9862b0c52 0xc4c5638d671b5e 0x25b409a8709020e) (w 0xda41b6826512de 0x1c3c01b86e109f6 0x80c09b85c103fe 0x27944de89c283ff)))) (q (q (q (w 0x19444b8836b1316 0x4d438589c7026e 0x80c38781ff1346 0x984138836e826f) (w 0xc4c1c284c484cb 0xdac4c58709020e 0x1b8409b826512e2 0x7fc4d18135006e)) (q (w 0x344a09bc2030e1e 0x200442b834d0c56 0x4d427d831303ba 0x4de197813683ff) (w 0x20bc101c6b50d95 0x1cb439788bb10f2 0x2e414f426592ce 0x354413287368173))) (q (q (w 0x1a6430e861f086a 0x221a197c65d0c02 0x131618983858272 0x18822e0c2d30bbd) (w 0x10522f4c43d0462 0xbec41142f385e6 0x1f6c3508d0c8e6f 0x1b323a9c9291422)) (q (w 0x20bc21a88e909c2 0x221e30f861d0e5a 0x26f64bd86551421 0x1b2c36284f10d32) (w 0x1ef44ac49e58c9a 0x81c10689350caa 0x1d7c4f24a298c9a 0x221a563c82f0d6e))))) (q (q (q (q (w 0x1a645e0821f0dd2 0x34343af8a12910f 0x1a6444383af105e 0x2574326897f1226) (w 0x265c32a896c991f 0x193444389129a03 0x8b432f4d2f92ba 0x221c511422d887a)) (q (w 0x10f632689670ca2 0x25f204ac0950175 0x24a232fc935110e 0x36544bd4d45910e) (w 0x2a6c4874d5192fa 0x24bc3eb81730f46 0xe5403a8e1504ee 0xc3c397832511da))) (q (q (w 0x259c1718409105e 0x34342928a188faf 0x2ec1f586a1125e 0x14944974d6192ce) (w 0x14960fb81e91432 0x7b42db824d11d9 0x243c707892f14fa 0x1f5c6b084150a4a)) (q (w 0x198c4438a23042e 0x41c5158967145e 0x9841968373068e 0x2b1444f424d826e) (w 0x171244fcab31476 0x286411c85f50376 0x2a2c3ea8b1304da 0x75c0b1879d0f42)))) (q (q (q (w 0x5cc0bd890f10f2 0xe5403a8e15125e 0xc3c397832511da 0x10242098305105e) (w 0xdcc08384fb05c6 0x288c10b8261065a 0x7820ddc967110e 0x2c4c47688530f4a)) (q (w 0x383c4978a7d03da 0x41c27d8525121e 0x6ec6b0841484db 0x9841968373020e) (w 0x28ac126864d04da 0x16dc0d641bb826e 0xf2417941ad945e 0x6b46a388df038e))) (q (q (w 0xd844db81350626 0x261409b810712ce 0x2aba0ddc1370376 0x93633181fd04ca) (w 0x16c4452426580ee 0x23b403a8d8705e7 0x24bc50c8a7d104a 0x9344878e0f06f6)) (q (w 0x4d44b384fb0cc6 0x994382835b136e 0x16dc5d2424d826e 0x221a132c1c71a8e) (w 0x4dc511865d12ce 0x6ec4cf8a2b049a 0xd9c4c2424d826e 0x4dc0dd899f049a)))))))) (q (q (q (q (q (q (w 0x111c33186488377 0xd642e186f10a72 0x30346ea81230922 0x14842cf85ab085a) (w 0x2acc52388510a3e 0x85c19887f30ff6 0x27ac51784fb1446 0x964389890f0e12)) (q (w 0x984197424d9456 0xe5c5158373049a 0x1f6c130899f101a 0x243c5938e0f125e) (w 0x259c1dd83b7077a 0x3792126c1370376 0xd844db81ad185a 0x1496517815513d6))) (q (q (w 0xedc4cf824d130a 0x6ee09b81bb072e 0x1c4c1ac825915e5 0x87c10b8a22849b) (w 0x41c4b3882f0fae 0x1f5e1308373133e 0x1cbc05d8c070829 0x1d43a387430d4e)) (q (w 0x259c5588d871446 0xb0a353c99f020e 0x48c097892f07d6 0xdcc13689670d4e) (w 0xb0e09b8261133e 0x24bc1f587d70829 0x9b41b982c30b8e 0x4dc4cf843d04c2)))) (q (q (q (w 0x23b4176826e8587 0x1de4410820f0fc6 0x3d40828077068a 0x1a9e4b389eb145e) (w 0x1a9c13287370829 0x112c49783c907be 0x2de431a8c53069e 0x1b6c18c831b1012)) (q (w 0x217442c87d10622 0x13ec51c895f1646 0x90409a813712ce 0x16dc1798a1884cb) (w 0x1cde33688868d4f 0x16dc2e38a7d0d4d 0xb0c09b843d04ca 0x9961618137181e))) (q (q (w 0x215c3148d5d0e85 0x4d41898a391646 0x5546fd870909f6 0x37ea0aac137145e) (w 0x55609b8155035a 0x26140aa8367133d 0x5560dd813704ca 0x13ec1bd87771625)) (q (w 0xfc41bc41ad8e12 0x21447038afa84cb 0x10ac3f987fb148e 0x85c5608331085a) (w 0xb0e38484fb0bfa 0x3421bcc4f11469 0x2fb447686a509e6 0x3154214823303ae))))) (q (q (q (q (w 0x21443408521003e 0x24043ce863d0ff6 0x4a420682c31446 0xeec27d82650266) (w 0x6b450c82610e12 0x267c4b3880d0582 0x24bc51789eb072e 0xef44878b271c1e)) (q (w 0x20bc1bc40d1876e 0x9964b386511446 0x99413682f301a1 0x203416081ad1432) (w 0x2c9c487899f12ce 0x27ac1cb83b7077a 0x6ec0aa83af145e 0xe5c29240d1826e))) (q (q (w 0x261409b83b7133e 0x34609b815501a2 0x212c0cc83170d01 0x1b413487831516) (w 0x361c42e885700e6 0x195437d84fb13a6 0x26ba0aac107000a 0x28420ccc93d0e6e)) (q (w 0x2d4434041ad8e6e 0x20f40eb801f02c6 0x1714126825b1212 0x1cbc192839502f2) (w 0x239c417830500ea 0x7c41f58825082a 0x1bec69787371a8a 0x7e32986550c9a)))) (q (q (q (w 0x5e620d84191505 0x28a200fc01f0359 0x1d7c00f41bb84c2 0x4a4097819902f2) (w 0x55409181350266 0x6ec32a84fb020e 0x1cdc680401f800a 0x2fc20aac1bb04c2)) (q (w 0x2424126cc6b03ee 0x6b419d865504c2 0x140dd86550ebe 0x7c0aa80f50202) (w 0x2f5c59c4265800a 0x99c4048a8b0d02 0x217442b807300da 0x1bec27d89d31b0e))) (q (q (w 0x1400f81550caa 0xd6c0aa417982f2 0x195409a8199003e 0x7e132800502f2) (w 0x35140aac1f11149 0x171c2d8864d02f3 0x6ec00f85b7035a 0x15200fc0050caa)) (q (w 0x1adc4f242658fb6 0x6ec1308c8f105e 0x203400286530ebe 0x140dd801f075e) (w 0x1cbc2c98394803f 0x114c188882f1076 0x2ec240884b082a 0x1a8434f84290c16)))))) (q (w 0x2a2c3a388a50a42 0x215c0e380690f06 0x274c4b48d8710ba 0x41c32686fb09f6) (w 0x25bc327897f09e2 0xddc005185a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,419247152002633912475140212974032112369668),(2,66527433515093),(3,9150409306713055330424),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,76471679078821686449709097),(21,10920940888539839766533),(22,609136625549358421578226147490),(24,515044718053547161499015979150),(27,1491011),(28,846764701413228677),(33,1139536064345972893),(41,13208337187768711176199),(42,7121298999747663904928),(59,1116978477548609557),(72,7674638256169058181253),(74,34563842868409727325137024739859112072),(75,1026920227353051177),(76,10773348932546904498180),(77,9335115454174863917218),(80,389300641935207681905832873525591345864708),(81,38365811920806453636391324482660539411576364630033),(82,3189150858733424164177580376726053472253952017),(84,74961702666179132395585656),(85,9961593115210722435078),(86,9683574660188291888634906626151068638318208098310),(88,4422080338314117699579800034803847),(91,3246874675845255127048),(92,6862963503626974257287),(93,869299743725289634),(97,113260906021007),(98,4219251282054889266484086431613062),(99,614069340512605500804619214913),(104,76471679074318086822338624),(106,1044961022799421613),(108,59488956659663841706005026728650768388),(109,8560329700476840444040),(113,39190326541199315507580780537013566795643286257684),(118,138003005079700),(119,8560320693277451485382),(123,118761551470739),(133,609136625549358421578226122914),(149,983009019246974761539977084959),(155,9335173945988599160896),(158,212945636025492529259076435972),(159,138555109081153),(167,117659959279767),(168,123158188204096),(169,16912769145),(170,123709957873823),(172,139104060145851),(178,11363757332347545362452),(182,123709957873821),(188,5132024101912369610695918935113758),(191,232751467765222564116929134614),(193,116010960257179),(194,37887561961829607508515083702670434452),(204,9334921799391423266870),(207,56825601668094157741260933),(209,3800484172986658979881),(213,1044958823105216708),(214,76472823101268410227261536),(218,9076798002144061571207),(219,139103590326429),(221,1551053869976360043724172477583040798389407386584817664022),(234,136904768684247),(238,126035018141778574823579701),(240,10330613578822467092497),(243,9187550532977523703905),(254,139101979811997),(255,2474713970187209534859043462897717),(256,7674633757517434577041),(257,1044962121103302832),(258,123709487833223),(271,139103590383803),(272,10773348923201055662084),(273,139103590424733),(274,123157382897716),(275,9335097462319832473769),(276,8458052038247732569181269674049613),(278,127008962322565),(281,810742502202318980),(282,1026915284316102788),(283,1026919682631049348),(286,3991983132392807325053001755931206494487461892),(289,869294245159551016),(292,7261830578286269596025549368918039),(293,10847144917140509089798),(294,5132014198390985393975598563696788),(302,819750800968704134),(303,1035923583082487942),(306,58337607609941672034828447),(312,1139547607808778304),(314,74961924175755944423620744),(319,626467785914881817585450008745),(320,299616552156315041901262053417),(323,8781695141208258961583),(325,15369691349),(326,1008892084881104917),(327,105565196853300),(331,89767022214937607485693993),(335,102266259734690),(338,6235476935654773530676),(341,901327947572963502295234478148),(342,67797849085458154250345060816981925908),(343,126034501461787381667758092),(345,1067459227310989472),(355,886458763716739078921877053478),(358,124825870961233410323308582),(359,13208337187768711503919),(360,125732343802867218601263118),(363,869298093920936096),(370,14905446628855839596585),(371,103064911087296948547690516),(372,9683574657466032993839649392797531296833309171729),(373,9076843046387410460847),(376,125909182619784),(378,123709555335328),(380,76471679389625041353441425),(383,869296994543542434),(385,869296994543485073),(387,1139538263033618577),(388,92798413019805192423693201345909026674639394970976276),(398,1040455223477846212),(405,837769598330101906),(407,626472621802645718591222382712),(408,1387141674136010772),(412,19275672069133640936976286897315938316),(413,16980418748),(414,436895897662758934),(424,2231322579063310946018978504687638),(444,139103590686896),(446,1396149423549374502),(447,74357498236005667501957255),(448,262474118076930293647676858374),(449,11364333886018043682836),(450,3247018816873397895199),(451,1270082716897075218),(456,8560050449808729636913),(457,13208413748962578186278),(462,11327819759494235004262847072837808996139206361108),(468,1040457422433992870),(469,7221164273386064983183097988948036),(470,869298643609600157),(479,16980025517),(481,1139538264174731440),(483,1135011022027219100),(485,139102919336093),(486,1000352269719158943043243311136),(487,15680227915793647288390),(488,26599504270778588373180438),(492,42041886105142024491666562036363862036),(494,16711491651),(504,344383037336691058227065364348861931503636),(505,105565935550622),(507,1035950524204638342),(510,28413003779760659674619957),(511,1860050424959746098),(512,16913006713),(523,80273342496835),(527,13208413752811003355174),(528,887298196832829572),(529,896305396087570564),(530,950348591616016516),(531,124804368744580),(535,1459212463857246212),(536,10330573045877675646996),(539,8302007723402040770693),(546,1026937276964839556),(550,1468220762757849094),(551,1468229558850871302),(559,11363716799950899027988),(561,1035945575865442438),(565,13208413748962577801223),(569,1693419987123503145),(573,1062977069301235887),(583,11363487112520941248532),(584,15053020595190753755202),(586,923326993851793540),(588,932334193106534532),(590,986377388634980484),(591,119860593524899),(599,8302007709655595474996),(603,887303695062114436),(606,9335183018066892554304),(609,136352328122423),(610,3247018816873397919775),(622,184724061036560),(629,972890232742617221),(642,93091568209844249846513669),(643,14757800630218742456338),(650,981902380739747986),(652,11437301115362016935943),(653,19275996696640531701791573239889805380),(654,12544200349672429617172),(657,1873563972419649589),(661,136905708339425),(679,999917878962077846),(682,123709488226454),(703,74961961069244091842723976),(706,93096623194215833384927252),(708,102762974739760578751537172),(710,1040450275608510614),(711,20740255289480003710388993806709279300318642574011603850674180),(715,1071984270166909094),(717,7221300466432589933459888379559956),(720,869283245211238428),(727,484619914428539040190036082064241027481628),(729,14610298741271156064322),(730,1139536614974103715),(736,8781695141206178537647),(738,574474000446782233771974582422),(748,1008928926440472731),(749,123160269340830),(751,1071984270166769830),(754,1031443075883909316),(756,1044961022799421573),(767,1108012515215138985),(769,16712007895),(772,1121515616441466934),(776,107598382910851808959569961),(779,28320028695955449617202438827066716513288725872646),(780,1049447026616762533),(790,2535603292888878097688151082835997),(791,9334903781686459678748),(795,1062976519612530855),(796,118761551708181),(798,419247152002633912475140212972383449022470),(803,13208364209366676987945),(805,126035128849273411341033549),(815,76473118249173589982740520),(820,76473007712826535630413980),(830,15827702761149142638614),(835,123709957595293),(836,11363649245956354228265),(837,15237433991633413005350),(838,4706083583113257583045430704406660),(842,32947139744644019507281964),(843,1639378441399271468),(852,116561118240852),(853,1135037413527748780),(861,131407076245678),(867,118761551200403),(873,31435871735624144177979454),(879,136904768757975),(914,136905708314849),(915,10920940922624901677063),(916,10330573020586022436871),(917,9334921800490532733085),(921,138555311210682),(923,1139536612759666850),(933,8302034751047723122833),(937,42041541450285007300500024013963919390),(938,1643850149081956356),(950,10367466534026235920406),(951,3210116313280386695188),(952,1769950938648330244),(953,1787965337157812228),(954,2150190453584401461496005454520324),(956,1823994134176776196),(957,1842008532686258180),(958,7748447747163028619411),(959,217903744076384856869003640854),(960,4464598511229095051300),(961,3547445),(962,1860016886029533206),(963,19948751844240868136501252),(964,74962182511230070920511590),(967,14462598659849064669190),(968,3318031),(969,76473634933671680831619234),(970,3481873),(971,1769972931565568044),(972,15101255887),(975,3449113),(977,3514649),(978,3547417),(981,139103792046285),(983,3416349),(985,3514653),(986,3547421),(987,3383583),(988,10330573045876064944135),(989,3514655),(990,1139538264443338916),(993,3219749),(994,1112518865903722692),(995,3186983),(997,10330613578822467108881),(999,129757876101316),(1002,3481897),(1004,3547433),(1005,869299742987010207),(1006,9298230997419579277484),(1007,1783483730447679532),(1008,14499618272979467206722),(1009,1819512527466643500),(1010,1842030525603495980),(1011,2515281263158786803703400460992540),(1012,14942340130748496445506),(1013,32038895664264827462058000),(1014,1139514621251829917),(1015,126033763704625420093005844),(1016,15385134060406556999730),(1018,138551351017569),(1019,3449141),(1022,12618009843965538910263),(1023,6936696435076882399379),(1025,3449143),(1028,3547447),(1029,9298230997419579539660),(1030,1139516821281816738),(1031,1139514621721690274),(1032,16979435581),(1034,160950945671151468505186172948),(1035,2793769),(1037,3547457),(1038,11437445226701466705942),(1041,1139514071697440930),(1042,76473118249173589580570769),(1043,257522057164172478927826354196),(1046,3318087),(1047,106115355779234),(1048,115197774204641947187528441425157694125153718589262416817349099524),(1049,15938536382617843548210),(1050,136905708331233),(1051,14610298737421724516418),(1052,80273342496875),(1053,981897982156013608),(1054,1026900988382969956),(1055,1040450275608494216),(1058,1720506457483100222),(1059,954843394345042004),(1061,1387155418031472676),(1062,3449173),(1064,3514709),(1066,138549740183592),(1069,17282053251296826546188019068156821526),(1071,864771401797632064),(1072,8043748802220791185540),(1073,9335115477814028288157),(1074,1134987379439861884),(1076,963850593599782998),(1077,1720506455603789875),(1079,819735405523927094),(1081,1035908187637710950),(1082,1008886589873487968),(1084,136354073288824),(1085,3481957),(1086,2924825),(1088,3383655),(1090,123709555318944),(1096,1044962121036120230),(1098,269902968788186869195566759980),(1100,810728206269186100),(1101,657604719426961424),(1102,15237560107816880586802),(1103,1032518464258541976166102016020),(1104,1139547610291798184),(1105,126034354072493372836585513),(1106,15101313184),(1107,1121532109115932726),(1110,9076843046387410395302),(1111,1135026966690889852),(1114,136902150111284),(1115,1135030815786934396),(1116,3416445),(1117,1117012568181407864),(1118,9334903780586948034588),(1120,3383679),(1121,8560329705973257527462),(1128,12618099919256688451606),(1129,8560329705973257527465),(1134,9076798003793396162710),(1135,232759326963799322405219221526),(1140,981897982156251301),(1141,981897982155816976),(1144,981897982156111924),(1145,1044961022799356068),(1148,626468995062080380993931813032),(1151,1396151622304178198),(1161,1035953266741813289),(1167,131407076245681),(1168,711649014467035166),(1174,14905446628856175190060),(1177,9076770979995400183955),(1179,869291495843684413),(1181,107598235332395619655786537),(1183,1139536614101786781),(1185,70126147164355531113824388),(1186,4990022473165680938140083596443780),(1188,1396163716932083743),(1189,557138912105502400724992254016),(1191,36573843362459620236214292),(1193,139102919237789),(1195,9224480048822248685746),(1197,139101979844796),(1199,124825059259460919339827222),(1201,139104932765877),(1202,123709554950289),(1204,28413003779760657459757076),(1210,1013428676703101064),(1217,30830486412040401280090116),(1223,125358553636981),(1230,1013428677374386321),(1234,70126147096801536703266948),(1235,886434589627921210525738639456),(1242,8301904120267162320926),(1246,8412724196295184293984),(1253,25994783133581884581265412),(1257,12618117933655130808342),(1259,138553766912117),(1261,123709958062287),(1262,8560329700476370673860),(1263,125356406153333),(1264,1044958823105200264),(1265,10330573045877004468232),(1267,11474424316780132057138),(1268,287228385538451353318900097044),(1270,1116972980930379896),(1272,93393799696301145501483044),(1278,981901280825409620),(1285,981902380337037398),(1291,1008926177124515936),(1296,36573806527536961952342057),(1300,1139503075641204841),(1304,1008905279020638229),(1306,139103590547632),(1308,12617996333166656921622),(1309,3416421),(1310,10367493556174091501590),(1311,28413003779752411122548744),(1312,108313439240333),(1313,22655784428909337669046832553047108809558340411445),(1314,1387155418501275701),(1315,3383639),(1316,3383607),(1317,14430150861),(1318,26598655675514100539113492),(1319,26599504257267789491077142),(1320,3456759802112509794809503356636015011421011972),(1321,10330568541177865568276),(1322,125359358943332),(1323,10367493556174091599894),(1324,8302039248048467902494),(1325,12617996333166656643094),(1326,1396149973036736534),(1327,2150190460839210870385628521054212),(1328,123709957988512),(1329,56826191963905616159858828),(1330,972894631594729605),(1331,139104798679228),(1332,11363716799950764785693),(1333,1720435537103970366),(1334,1067452076055625780),(1335,16980566252),(1336,9297884160865784561694),(1337,1035947774888738918),(1338,13208364209916567396422),(1339,977380083239649332),(1340,977386680309416000),(1341,287230502265566441726428758036),(1342,9150310206077084893214),(1343,2531613),(1344,139103590424757),(1346,1873563973225087064),(1347,2109625644049796111800783270764582),(1348,2548021),(1349,3416405),(1350,9150598490336890331256),(1351,1139538264443338948),(1352,19275672131039408277628379748389519372),(1353,11363865449525263376434),(1354,118761551708365),(1355,999917878961758343),(1356,8412724170455587283040),(1357,10330573013988818427912),(1358,15101264032),(1359,11363739315200122454036),(1360,262470492037476332793191841836),(1361,138555109081185),(1362,968383332164452484),(1363,139104999710901),(1364,3088693),(1365,123709488275604),(1366,1117009263874285657),(1367,139104999612573),(1369,3416373),(1370,16980222140),(1371,10367592619970448998420),(1372,2793781),(1373,2352987321590326626487144913600532),(1374,217903139613466041255649902612),(1375,703177750965524787600768081940),(1376,19275915559573569796066474858350149652),(1377,9076770979995400429718),(1379,5132021616359556236369240242724969),(1380,123157382438964),(1381,1139541563179573456),(1382,136903694934185),(1383,102762974708232081482604564),(1384,123158188204128),(1385,131407076188334),(1386,1071984268623323333),(1387,1396163717603188789),(1388,1139538263033618601),(1389,16980566204),(1390,1391646373409366038),(1391,36572293687334791498874900),(1392,7932955736241568268438),(1393,3121461),(1394,1391660664845664264),(1395,1396146124611698710),(1396,9335097462319832539309),(1397,102762974726248130400378900),(1398,12618009843965539008534),(1399,1044961022799683748),(1400,9076816018191502762162),(1402,11363716812595618291732),(1403,136905708339413),(1404,3137847),(1405,31240779577655527425642152473633415434457522946052),(1406,1026940575633997924),(1407,113944505517494023846535175),(1408,11363716799950899028004),(1409,125909249401001),(1410,1139531116677685405),(1411,1396149973036736550),(1412,67102504242525086272618517),(1413,123709354016928),(1414,9224412492627606724791),(1415,3514711),(1416,2810167),(1417,102762273731957281459183645),(1418,2353026940507951205470604561293316),(1419,841837009926003066741935742996),(1420,130857454665901),(1421,136904768676053),(1422,107598678076773038438522916),(1423,8560320698775009263749),(1424,100067437764742),(1425,232759326963785807757710770198),(1426,287229897655069168270947041300),(1427,98966516178965),(1428,933441851864542824582573490196),(1429,123709958037712),(1430,76473634933671681435599010),(1431,67102393593621030745907350),(1432,10330573020586693541905),(1433,117658348167263),(1434,9076816018191838306482),(1435,15348087433927814447111),(1437,1387155418165714980),(1438,15101313237),(1439,2531609),(1440,3247009793181334372383),(1441,105565196656692),(1442,3579064713799797219359),(1443,139103590449321),(1444,10330573045877004566548),(1445,11437445230550092947487),(1446,105564391350312),(1447,105563586043937),(1449,1013428677374386333),(1450,1013428677173092512),(1451,1751936540138848260),(1452,170427993604127),(1453,1135044007442743360),(1454,2810165),(1455,9224227824150620070042),(1456,1121513960731312182),(1457,819741999438938135),(1458,10330573027183763193861),(1459,1031443076219117701),(1460,117112082825237),(1461,963862685744357416),(1462,9224480046622218576019),(1463,8523260544995784310824),(1464,9076811516241478590614),(1465,1108009767241474203),(1466,7084252354570109820981),(1467,11474271178448809017366),(1468,3481959),(1469,963886880570155060),(1470,11474397264393022095380),(1471,16980476115),(1472,972895731307806868),(1473,107598678076773038303895588),(1474,117112082432069),(1475,1139540462594072772),(1476,130857454641328),(1477,1022571721747150195846537592854),(1478,819740899793092629),(1479,62870636662092569238446216),(1480,12544348968460132958237),(1481,7674638256169192398983),(1482,1013428126947508360),(1483,105565935476894),(1484,74357239914028594649227462),(1485,9076811514592278274246),(1486,123709353894045),(1487,972895730301067411),(1488,9150553435095270719608),(1489,74357239909522245437104278),(1491,33551491928950896100589612),(1492,1062977070844739758),(1493,8302007728900270194847),(1494,1013428677844263072),(1495,1013430327178879136),(1496,7859209291242790887558),(1497,1720435537103798323),(1498,1135024764445753439),(1499,71937838568131166416920721),(1500,9076843046387409543207),(1501,76473708689088690800271480),(1502,75564874335441879278280861),(1503,138552693170293),(1504,139105000005820),(1505,138552827387990),(1506,138552693170260),(1507,138553901129830),(1508,138550679904310),(1509,75564874335441879278280851),(1510,130857253478576),(1511,1067447680156934276),(1512,136352327770232),(1513,8302021240249378193558),(1514,1139536612960837796),(1515,1396163716931960851),(1516,8301827554674377588872),(1517,6936718953624775065733),(1518,89464348038150891925479432),(1519,302092432050332777926875299860),(1520,127558718603469),(1521,138550545686580),(1522,107598678058758090038738980),(1523,102763306749625409194074141),(1524,9076870068535266418886),(1525,9334867750697129189524),(1526,1139540463466348708),(1527,74961702855362755492569208),(1529,262468981064678267941168398340),(1530,129757473013929),(1531,138553900974177),(1532,1787965339640979460),(1533,9261373529272213880982),(1534,138553498476640),(1535,123709488275652),(1536,15101239456),(1537,7932901679850289528979),(1538,1032535084037082625523725967380),(1540,1139514621720789020),(1541,102266461036706),(1542,566247472896414388717491221740533995192340),(1543,1116998822607650870),(1544,299616552193149961261480722440),(1545,10330573044775949426707),(1546,13909241396177664458807),(1547,2352987321590326536416250669817885),(1548,16980082875),(1549,108202698242201285109932073),(1550,7969952820925654245509),(1551,972894631594729629),(1552,9150589481488032718968),(1553,9150553451590092841080),(1554,981897982156210240),(1555,62870636594536924620849285),(1556,11437229051169969717255),(1557,6862949995027451101320),(1558,259997937095259377574542237749),(1559,105565330874422),(1560,117112081784853),(1561,3689691126247949647876),(1562,14430150804),(1563,2941239),(1564,614083549412826601206813065336),(1565,10330573045876870340637),(1566,1013398437381013534),(1567,999917878961578119),(1568,1040453574210543826),(1569,7121262956101197283358),(1570,3099395315889445421062),(1571,257522661737839312978049310740),(1572,13134604256868827963428),(1573,1139542110049312935),(1574,123709353894047),(1575,1040455223679320279),(1576,1697905440177946632),(1577,1396163716931960863),(1578,10330573044776553414661),(1579,71335183677961894102401192),(1580,462803294968600701273900144005811613515780),(1581,299616552193149982701286301716),(1582,869298644079050780),(1583,36574286156390375056654344),(1584,107598678076773038438522948),(1585,860288145685758111),(1586,9335178528760983363746),(1587,130856984641705),(1588,1139514071965794452),(1589,1139516820744863892),(1590,262472003526792244406432153644),(1591,1044943978355630216),(1592,108312969494662),(1593,10330573045877675646984),(1594,10920940921525859852293),(1595,127008023158934),(1596,574473094822490829554969796743),(1597,138551350992993),(1598,1139547607807819828),(1599,13134604256868827963460),(1600,1396146124410372127),(1601,344406963826010682160990761799741151305781),(1602,12064648055249806393410),(1603,981897982156128310),(1604,614085362838499057492575682680),(1605,972895731106373767),(1606,10921224649951181832200),(1608,16644571233),(1609,16980336828),(1610,9335183041156771053688),(1611,421967749342159459622661963987299036446724),(1612,1013431976445862045),(1613,869299194304913553),(1614,13208332683068297371689),(1615,139101979713693),(1616,127008492937429),(1617,1932061833804546056),(1618,864791189852258327),(1619,139104999612565),(1620,123708950970527),(1621,262470492037476332793527459884),(1622,118211795656837),(1623,8560262142083711697029),(1624,609136625549358428175966994566),(1625,136905708282071),(1626,15436906723),(1627,1044953874766020741),(1628,138551350796352),(1629,70126110225840185393381574),(1630,1860020734655774742),(1631,7969952822025031950483),(1632,16712122584),(1633,16711876823),(1634,2040023),(1635,125908578640020),(1636,999917878961954951),(1637,69823657410009289765077124),(1638,170427993727007),(1639,7674633752569565028492),(1640,71637415128356456358346950),(1641,9335178519965427450037),(1642,16711950551),(1643,252559716987521837668862312452),(1644,1044953874765512775),(1645,11437445226701466550279),(1646,8486529194685113376822),(1647,12544240884268300673029),(1648,1013428677307007135),(1649,138549740380200),(1650,136350716665896),(1651,16980590821),(1652,138549739921448),(1653,940872213290279993158461399100),(1654,1044961021591658672),(1655,569520428118585573869822156969),(1656,9335183041156770922616),(1657,131404995559591),(1658,123156577591336),(1659,262463237744553761983627837444),(1660,1062977070912282788),(1661,15237433991633413226518),(1662,1121526065091354820),(1663,9076770979996407218326),(1664,8412526037911579992116),(1665,16980476083),(1666,10330568541177865740320),(1667,85840706476247293465100300),(1668,125909182619858),(1669,1035925232349929606),(1670,129757943177392),(1671,123709555400911),(1672,123709958054048),(1673,12617969311018801217591),(1674,3088695),(1675,9224480049372071608498),(1676,16711999704),(1677,8412679160296561352741),(1678,1044953874698895496),(1679,15385147571205439111218),(1680,1013427025019568262),(1681,7383678546517717019819654160678953),(1682,118761551708293),(1683,136905708314840),(1684,1013431975909269661),(1685,8707908163813707849909),(1686,10330573027183696257046),(1688,9076870068535266394319),(1689,1121520016569286804),(1690,76473782525639220854014133),(1691,136904298971169),(1692,136904298971296),(1693,15101313240),(1694,16711950558),(1695,72241878047170970334658756),(1696,3210116313280386695197),(1697,12581201908815595192340),(1699,28413003779760659003342868),(1700,1121531562716569813),(1701,118761551274117),(1702,15101313239),(1703,8458666062551884109352313714712596),(1704,76473118172601396637728808),(1705,123709957603473),(1706,139104999809221),(1707,1062963875161702575),(1708,584377824689863841435209760933),(1709,71335183677961894706446504),(1711,986407079945396372),(1713,337590185197009857895852865738213712994359),(1714,1396180210076278806),(1715,51676091358126142873914478231665426452),(1716,93091568137790504300855325),(1717,626467785988668793330532401328),(1719,139104060186781),(1720,1693419987324829749),(1721,846844682090604492249562013718),(1722,139104999710877),(1723,139104194724045),(1724,9335119980315284979874),(1725,15237433991633413062711),(1726,1031443076219551892),(1727,3210116310531607797789),(1728,36574286156390375056654356),(1729,62871780364728738858016904),(1730,7121298999746992775313),(1731,28413003779760656788652040),(1732,9076770979996205965462),(1733,1022632168259496368033604354070),(1735,1531277205324726301),(1736,999917878961954963),(1737,1139538264443191472),(1739,287228688692356057799986700317),(1740,93091568209844249846685716),(1742,1697887299444195350),(1743,86871887847441),(1744,954848888547090453),(1745,1067448230181314708),(1746,1540282755446382614),(1747,3247018816874068828180),(1748,864795044384989340),(1750,972894631460651141),(1751,1396163717401862197),(1752,1540279456911474719),(1753,7342691439533838475398),(1754,118761685950597),(1755,1013427027435659400),(1756,107598678058756990325727277),(1757,262474119257666047147430658054),(1758,11437445230550093045801),(1759,10330573015088464273416),(1760,10330573044777358639112),(1761,86811188841326086385219182405840361984981941914599428),(1762,810742502202318997),(1763,8302003224201131196575),(1764,102763306875729497698246724),(1765,1135013221117165622),(1766,881448370657337264749968433157),(1767,1117016417277452408),(1768,17613609726801645310645872814238875652),(1769,56830744089193580399116294422519791636),(1771,6494042131852153725064),(1772,1013423727424430249),(1774,9335169517712296976504),(1775,8296352310013491277394382894022660),(1776,185592166912079078058840712018250865094750261798690856),(1777,2352987321590326626473948894887953),(1778,2150183032594512288826312003870773),(1779,1112516666678870180),(1780,1391660665516769300),(1781,26598581879521260597329940),(1782,1396207697397170198),(1783,16711950496),(1784,74355690216367624021074070),(1785,15033958525),(1786,74961702832843657978314872),(1787,9150598489234090483832),(1789,1116998821802344502),(1790,129757943013552),(1792,12618577297518587715606),(1793,1044961021591421101),(1794,138553498501185),(1795,841834288920531196094565294100),(1797,123709957595281),(1798,9150598492532557938704),(1799,3247018816871787110420),(1800,2821381865110541455595146351293560688997482616),(1801,1387212592636002324),(1803,68010305529033451176714294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676425 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32a4136c69f1075 0xc941ca817b0e8e 0xfac20a882f0e5e 0x6ec097891703e2) (w 0x197c4bd8c2d12de 0x6ee00f80050c9a 0x26b4425886b18cd 0x14841b083c90c16)) (q (w 0x1e0c54588c9082a 0x217442b8b0f038e 0x1bec27d89d312d2 0x14616830b020e) (w 0x13c456c87da8587 0x310c4d6891b082a 0x4bc179c3610616 0x14616864d0586))) (q (q (w 0x1d4c0e384148587 0xd840cc84c51a8e 0x41c002864d0e6e 0x6660dd82c30616) (w 0x7dc20a838d0341 0x237a0ddc0f5164e 0x71c20a83c91766 0x2c3c46481bb1a8e)) (q (w 0x4d435b89d3053e 0x1ab432789891332 0x319c4cb8ad906c2 0x2654185873709e2) (w 0x19343af819912da 0x23da0ccc01f000a 0x25ec07a8101049a 0x114c396826c8377)))) (q (q (q (w 0x10a413a8aa70e8e 0x2a2c4f1852100d2 0x274c42e88570f4a 0x13ec2988517026a) (w 0x25fc0dd82430df6 0x193432f87370c9e 0x7c0cc875f000a 0x4d40978c428377)) (q (w 0x6641b381ba8487 0x41c09a8d868333 0xd840348939127a 0x24d4185828506ce) (w 0x19340cc82070412 0x29120ccc01f000a 0x2c2204ccb3b0132 0x181c3f841bb820e))) (q (q (w 0x1d246d78adf1002 0x13ec18981350ea2 0x2652126c6fb000a 0x171c126891902aa) (w 0x6642d885b70376 0x25ec0aa891684db 0x16dc2e385b102ab 0x14326826d05e6)) (q (w 0x6642db85c7003e 0x5e60bc81ac84db 0x171c2d8836702a9 0x19340bc826d0b6e) (w 0x171c2d8801f000a 0x266a0aac1990b6e 0xd8449e417983ba 0x256213ac24d04db))))) (q (q (q (q (w 0x6ec13a82c38b6a 0x8342db85b11272 0x55449a83670377 0x4dc0688199003e) (w 0x193c563897e82ab 0x9d635b8c668333 0x1d7c179c999132a 0xdee002864f185a)) (q (w 0xe364d682751361 0xd84327837b0ebe 0x934179437b800a 0x16dc002864f071a) (w 0x66417f836106f6 0x35420cccb27000a 0x14326875f105e 0xdee1bc899485e7))) (q (q (w 0x21743c18a45132e 0x10f609a89d30ebe 0x26b2292c361135d 0x1d7c303c36106f2) (w 0x265a21ec43d0a4a 0xd1c01b8a1f1bca 0x197e1bc8a128c53 0x146f2868303fd)) (q (w 0x197c1bd8347006e 0x18a434c86c50d6e 0x16dc002864d0e92 0x7fc303852483ff) (w 0xbcc17f843d0b6e 0xebc1cb880d0332 0x9b20ccc3b7077a 0x6ec1618005185a)))) (q (q (q (w 0x66410689351272 0x38a00fc3b7003e 0x291c1ff87a310a2 0x29143f987fb1492) (w 0x38e37d84fb0626 0x7e068801f02a9 0x2032068c2c10c79 0x20ba0aac6c50d6e)) (q (w 0xdc0714199843e 0x3092071c107068e 0x2f04362872d0d6a 0x187415a82b112b6) (w 0x1a64300861f18ae 0x195432989c5138e 0x30b20ddc64d04c2 0x7fe0838005049a))) (q (q (w 0x9363a1869f0979 0x1d1a136c4531121 0x7fc5b7826d049a 0x262c326864f138e) (w 0x4dc4e680050376 0xde44e141ff803e 0x271410f8c0b0ebe 0x6ec4b8894103fe)) (q (w 0x7c09b89cd000a 0x1fbc305833083ff 0x93642e88570f06 0x48c09785c51239) (w 0x166461242c39282 0xa7c39f838b0d3e 0x234c2ff86e90dde 0x14f44e984470b62)))))) (q (q (q (q (q (w 0x13c456c824d0586 0x1c4c136875f1386 0x41c07189a316de 0x250427d864f138e) (w 0x6ec4b8898b0c9a 0xe5c09b89cd000a 0x339a0ffc01f03fe 0xde4161cc0b0e5e)) (q (w 0x27344a0875f1386 0x7fc4e28137003e 0x273400281bb12e2 0x80a0ddc01f026e) (w 0x1a7c36641ff89c2 0x302c0ff8c2509d2 0x1d0c4a0872d0e5e 0x19544b8864f138e))) (q (q (w 0x4dc4e680050c9a 0x319c0a842f3803e 0xbcc40786b705ee 0x19544b881bb1282) (w 0x2734002864f138e 0x1b0a0a8c01f026e 0xa7c61286b709c2 0x25045e0821f0e5a)) (q (w 0x11942e042f38d32 0x203c35b86c30d8a 0x2ba430e843505e6 0x250432989c70c02) (w 0x30aa179c6990c9a 0x1b143668c4b08ea 0x2f0440783b105ee 0x8ac5ea861f0dd2)))) (q (q (q (w 0x271434c82f312e2 0x14326894102a2 0x6ec09b801f139a 0x22ea09bc763003f) (w 0x1b844b3872d165a 0x1ad424f829e82a3 0x1cb439781e70d6e 0x6ee34f86a10dd2)) (q (w 0x1e4c3968453142d 0x1d1c4aa869f0e86 0xddc3858835026e 0xa7a0f3c01f07f6) (w 0xbac3a382f38d42 0xbfe3a186e90e5e 0x12020f3c66303cd 0x48c03485c50c82))) (q (q (w 0x16040ec8c0d02c6 0x1af43f68a17120e 0x276431386b70d6a 0x369c4938a1512aa) (w 0xdee34f86a1003e 0x111c40a87510a71 0x13d4365848105c6 0x58c034807511ca)) (q (w 0x1fec3d187f3148e 0xbf4365438b8662 0x239448384f50fda 0xe5c1c581df03b2) (w 0xaec25d438b92aa 0x1cbc50b83c509d2 0xdec3f6873f0e5a 0x10ac1c586b70d6a))))) (q (q (q (q (w 0x1e8c42885210852 0x85c19887fb1566 0x4dc4ca8a3112aa 0xe5c00f83fb09f6) (w 0xdbc38588350e0a 0xaee331801f07f6 0x14e42d886871485 0x10ac3b18a191062)) (q (w 0x147c4978429085a 0x1e8c42884310a42 0xcc43f987fb148e 0x1cd427d8517020e) (w 0x28bc38286630c4e 0xdee10b801f13d6 0x267a1c5c2fd171d 0xaee1cb82bb06f6))) (q (q (w 0x1c2c41a87631421 0x7c0f382bb1446 0xaee35a8d3083cf 0xab21bdc57d1425) (w 0xc5c3c1887b1bbe 0x147c55d8853109e 0x17f4560842b085a 0x41c27d8709042e)) (q (w 0xc5467b42ad8ca2 0x1e0c44e848f062e 0xa7c43f88770582 0x1a84390872f0c1e) (w 0x10b43a387430d1e 0x17f444f8ac1166e 0x255450a82170ca2 0x13ec5088a1313b2)))) (q (q (q (w 0x15f4083801f0e12 0x19d4387871f026e 0x7c1fd836f03ce 0x1c7c2be8ac88763) (w 0xdbc33a801f0e1e 0x7c1fd83b10863 0x10f63288b1c8763 0x1fe4347846590f6)) (q (w 0x1c2410b83310e7e 0xd641e4881488eb 0x16bc1f8812302ae 0xa8411c83c5030e) (w 0xb94691827704de 0x31243bc8867112e 0xc5c18a82ad1bbe 0x291c3ea887b166e))) (q (q (w 0x2acc20c842d17be 0x1c8439787f30ff2 0x11d41988ac10dda 0x13ec10b86510bfa) (w 0x1c241cb83fb0e6a 0x28420abc107003e 0x1c3c1bd81570afa 0x79c38781371982)) (q (w 0x7c1fd836f0762 0x55e00f83fb0862 0x61e00f83fb06ed 0xac4366415782ae) (w 0x79e62b861f08e2 0x1b843718d5b1781 0x1872150c66b0d32 0x55a0f3c66b03ce))))))) (q (q (q (q (q (q (w 0xac430f41579142 0x55c0c342ad98ae 0x61e396874482af 0x15f438f870f06dd) (w 0xac633a801f07f6 0x2614158813712f5 0x8e42ef415782ae 0x1cbc175829e8563)) (q (w 0x4dc50c42e58dd2 0xec632c8cf886f7 0x20d21f8c651188d 0x173441d44198e16) (w 0x7ac64c888505ea 0x137c2e985ee8863 0x31d440b852088eb 0x1cbc6bc448f885a))) (q (q (w 0x14963ce81e0897b 0x315a2c0c6a50e7d 0x361a2d7c73f0dd2 0x14ea2e0c13300da) (w 0x12f43a345ff9622 0xf1225ec7ed0e86 0x9646f843898712 0xad615a8622878b)) (q (w 0xcca303cd7b0f35 0x1c4c1e246298422 0x3c42ca8514878b 0x3c61928b0d072a) (w 0x313a25bc03d096d 0x15ac6da45158ae2 0x9b6331826c8b2b 0x371a31ec6511275)))) (q (q (q (w 0x8342da465f83d6 0x117e37e845e8b6b 0xaea175c71305d5 0x10745f942bb8cc6) (w 0xa0637c8280883b 0x278a282c7070a09 0x194c5ee46818ac6 0x1a9e20d89828d0f)) (q (w 0x1ff23a2c7051b99 0x19840dd47538ac2 0x19862af8d468377 0x36ea3bbc7091651) (w 0x1c0c31647d78836 0x106e20d8a5e8c5b 0x383a1e8c12d07a1 0xde46b547fd8abe))) (q (q (w 0x20862af8968902f 0x2b02163c245058d 0x3fc62d48318e0a 0x146e382851a906b) (w 0x3162433c6511629 0x85c06c486b8e0a 0x2960e580a481b3 0xa5a021c93f0085)) (q (w 0x4043fe41cb8e0e 0x1ff62b18834852f 0x9fa41ac70710cd 0x13ec57d427f8cf2) (w 0x221e63c8b2090cf 0x17ba448c35f02ad 0x1b8463284751c2e 0x24f433a84f10e3e))))) (q (q (q (q (w 0x227600f8da71236 0x227244fc6991a69 0x227609b89ad0c12 0x114c136888703fd) (w 0x254c64f8a1709c2 0x1f5a443c4190cce 0x1e6c2df8a490a32 0x294c33084c10856)) (q (w 0xf4c0ec8d411b2e 0x241a28cc705026a 0x145c5088519110e 0x1d8c20c8a150c4e) (w 0x10d447448d3803e 0xaec67e83b10e5a 0x199c3858699113e 0x234e44e88d30c02))) (q (q (w 0x370c51c85830fcd 0x8a4587851f0e8a 0x20044038a8b1476 0x17f4328834f0da6) (w 0x285450882410e0a 0x1d8c1e984fb1426 0x14644854583826a 0x34e228cca27143a)) (q (w 0x28e4369c1c70b62 0x201c3d18b0f14a6 0x2abc28c8241069e 0xf4c33a871f0dc2) (w 0x160c2be8135003e 0xa7a28cc01f0e6a 0x87c36686c305aa 0x1a6427a83070782)))) (q (q (q (w 0x77c0ec88e5120e 0xd3c40387a314a6 0xf4c50989550482 0x19c400f81350ec6) (w 0x1b84371889e8b07 0x19c42c187250fcf 0x227401b88d30a32 0x160e2e685ee8a33)) (q (w 0x14660ab88910a31 0x319444f84471975 0x1b8437181d91a82 0x13c4218871f11ee) (w 0x25bc3b1897b0afa 0x24d428b867506be 0x146400f8da7122e 0x1ba4673443182ae))) (q (q (w 0x1d1c39782f28a33 0x22763f682f38e86 0x234e27086b90d95 0x1d0c55a872d190d) (w 0x262409b83d891bf 0x20ca1ecc43106ca 0xe7440486850d06 0xc4c38483fd1b5e)) (q (w 0xd1c01b83d309f6 0x32f21cec1350ec6 0x294c3b7879b0c56 0xa944cc84af038e) (w 0x266c48c84190afa 0x1d8c6d3839d132a 0x7c1e98735026a 0x10c41b5843107b2)))))) (q (q (q (q (q (w 0xf6623287f8873b 0xe721fec70f1981 0x1f5406c439d8abe 0x14cc31a44319102) (w 0x11964008883069e 0x4da257c41b0c69 0x18ae50c85338abe 0x290c511476f873a)) (q (w 0x1c0ec8821045a 0x2eec2e2890f0246 0x2b644b38da7125e 0x954063864d09e2) (w 0x28bc00f8c83136e 0xe743b785e30abe 0x2b42cf82e8845b 0x112470881ef11da))) (q (q (w 0x14e409181290266 0x13ec521824d1042 0x26dc06383fb13d6 0x28ac2f18a2f1906) (w 0x2eec487839f03b2 0x7c0ab8da7125e 0x2b61ce899f0abe 0x2eec05686691445)) (q (w 0x7c1fd8da7125e 0xe742af81570ede 0x267c2af8157045a 0x1bb41ac40ad873a) (w 0x17345f740c78dc2 0x9363b18a18845b 0x2a3a174c39d06f5 0x1cd405446698cda)))) (q (q (q (w 0xf1440782fe8153 0xf1618f89670e26 0x21243d28c550b1d 0x1a466c46ed90a6) (w 0x1e9452381630a72 0xb923b7c8531092 0x35dc63284630c7e 0x278423e88bb00ba)) (q (w 0x148421483bf08ea 0x259c27d85310ede 0x13c42c180ad073a 0x221411685f68c7f) (w 0x1a3c407809a8edf 0x10a425b851b199e 0x23b42bf81ef060e 0x14e40348075088e))) (q (q (w 0x21243d28a4702c6 0x259c27d851f10a6 0x2b4054870509e2 0x26e2988517073a) (w 0x124442c86af079d 0x10b43bd88670836 0x16ac2cf86ed0a42 0x17f4328809b079f)) (q (w 0x28bc27d83c51456 0x1c144db832d13d6 0x4a409189850b82 0x24bc054890f1042) (w 0x2b4174801f1b4e 0x21c683409b873a 0x8b434f84bb0e8e 0x1d447681ef1aa6))))) (q (q (q (q (w 0x214c3d287b502c6 0xf3c23b84f10a3e 0x19343318a2b0bfa 0x27ac51784fb0136) (w 0x26142e08705065a 0x2a448788210252 0xba400f8da7125e 0x163a043c39d015a)) (q (w 0x1e6c54582291c0e 0xbbc0b1848f0f3a 0x28ac47685fd00ea 0x1dbc326866303de) (w 0x2a448780870c7e 0x1704410892f0252 0x27ac27d89851b4e 0x26dc056832d003e))) (q (q (w 0xe7438282e909e2 0x21c1ae80ac810f 0x243a043c39d136e 0x7440ec892f0152) (w 0x63c04583cc8137 0x1e8c3ca8819019a 0x1d417781630f42 0x7bc42088ed09b6)) (q (w 0x16ac2fa87e10fd2 0x3362f189eb145e 0x1d4706418f930a 0x147c42987a502c6) (w 0x13c427d8985031e 0x16fc2e185b10e0a 0x171c49780a9121e 0xba400f809b010e)))) (q (q (q (w 0x26dc1ae839d015a 0x2ba2043c0ad073a 0x87c5e0829f0dd2 0x19b436182d5101e) (w 0x288c054c3790d32 0xe744b384f1010e 0x1982043c2e9015a 0x1d8c50c80ad0136)) (q (w 0x63e1ce8087003e 0x378418480cd1649 0x13ec39a84f10136 0x24bc05689eb145e) (w 0x4d43b18a191b4e 0x170c2d88087003e 0x1c141ce818f0b7e 0x259c27880a8810f))) (q (q (w 0x7c3b18a19015a 0x21e1ce80871446 0x26e27384df0021 0x1e6a054cc370c69) (w 0xb4c12e40ad8f0a 0x336331826d03fe 0x21a0c7c44b0a81 0x33400840878abe)) (q (w 0x16c24042e98016 0x1114229826d019a 0x4da066c4e105d2 0x1ae414f41378ab2) (w 0xba637486c315d2 0x2c3c20d85bf0a75 0xd3c40088070452 0x8a6120865110b6)))))))) (q (q (q (q (q (q (q (w 0x284444387051426 0xf4c50a84fb0a2e 0x87c1744309803e 0x138418486991782) (w 0xf0464f8953142e 0x25ec08280fb026a 0x156409b8609051a 0x1d8c4aa41378cea)) (q (w 0x4de2ac801f026e 0x4d454386db0efd 0x55c4488136843f 0x1c7a09bc0870ab2) (w 0x26b433a830914ce 0x41407d81350782 0x14cc146897b135a 0x21c09b81571122))) (q (q (w 0x23d209bc62b0abe 0x1ab432342e98202 0x1cbc15c81848613 0xf044a9874718d2) (w 0x22445c64185955e 0x3d409b8157030a 0x40447b439d810e 0x242c3828228878b)) (q (w 0x3ec09a890d1212 0x3ee27d81050202 0x171c09c85ff18a5 0xf1420c80fa8453) (w 0x3d40c2839d07a6 0x55c00f8137010e 0xe760f585f481f7 0x4dc39286710fcd)))) (q (q (q (w 0x3ee2af80fb02ae 0x55e0438107133d 0x3d40c243cd81f6 0x1dc1e68137010e) (w 0x17d209bc08701f6 0x6dc4cf4185845a 0x3ec0438077020e 0x13d410040fb826e)) (q (w 0x21c3b18a30826f 0x2c22241b7803e 0x133463384631a7e 0x9fc34f8c0b0bde) (w 0x806326851709e2 0xecc100860514d9 0x1b8437187430e7e 0x14c420c857d0e3e))) (q (q (w 0x193449c8b270e6a 0x21c083899b054a 0xdac2af81b701f6 0x6de1bd808781f6) (w 0x55a100c69f10c5 0x358c4db4157810e 0x28bc07d873506ba 0x6dc2f1801f010e)) (q (w 0x25fa043c55f02ae 0x3ee489897d0c9e 0x21c2ae8761003d 0x21e2e685f2803f) (w 0x55e3008d590761 0x26620dbc17b0b31 0x284a152c9970c9e 0x306414f435d9532))))) (q (q (q (q (w 0x193c4ae437b901e 0x1ba43a143cd92b2 0x106e2e186a6879f 0x85c5598a3b0b35) (w 0x136e52b815c891f 0xc5c0948de9066d 0x140c09484da8a37 0x14ce51e815c8253)) (q (w 0x27d22c7cab31809 0x1cfa2cdc9ff0832 0x1a640f3459f8e5a 0x1b1a0f3c6011a32) (w 0x2bdc2cd45ab8226 0x1b2a2dfc70b0cce 0xc3c40685c18d6e 0xc3c39545c3904a))) (q (q (w 0x2acc5238dd28bff 0x14ba315c79d0f36 0x18fe2218b1f007e 0x15dc4768a7d12c9) (w 0x58c0ae8075025e 0x24ba363ca19130a 0x1bb650c8a7d1bee 0x23b4382c1f912c9)) (q (w 0x4bc0ad80750e57 0x261436385590dda 0x273450c801f13fe 0x1dbe1f482f88d8f) (w 0xbfc15d869f093d 0x1d1c1e787130cc6 0x170a3bdc7430e5a 0x34440645c38cc6)))) (q (q (q (w 0x170e2e188e081a3 0x17fe47085ff1205 0xef444e82fb0829 0x1f8664680c68f0b) (w 0x25923f3c6550b1d 0x197457747e98aee 0x131c06948198c02 0x14a205ac0b50386)) (q (w 0x2db469280d3823e 0x233a419c72d0a16 0x2106097891700ea 0x22ea0ddc1bb0e85) (w 0x2166375872d152a 0x3494243850b1b9d 0x229242dc43b0102 0xe8c3f148638b9a))) (q (q (w 0x86c00148678732 0x9c30948838662 0x1a7c5bf8a94910f 0x23a619283589123) (w 0x335a18ac3150669 0x35d408f49018a06 0x342429786eb0a1a 0x1ffa486c4390aee)) (q (w 0x44c4f647ff8226 0x14ec1ef89009227 0xdc5238d7b12be 0x3662480c135068e) (w 0x140c30b493b8e0e 0x16dc1ed853b0d9e 0xd3411f8347006e 0x29245238daf0626)))))) (q (q (q (q (q (w 0x4d43ce879b1566 0x2bda30bc561145e 0x1b2a49fc70b0cce 0x30f447e4969861e) (w 0x266e2bb8cc69307 0x127c00b801b0841 0x27f221fc443087e 0x69c2c984b90576)) (q (w 0x35bc0b683cf0342 0x110e48183bd03ee 0x368c52080bb05f1 0x1d0c07683bd034e) (w 0xbe61de81f71ade 0x17cc2bb816d1205 0x1ffc21d887482db 0x27d449383bd0a5a))) (q (q (w 0x71c2d8816d120e 0x13e40b087530a7e 0x11c57f804d00ae 0xdc00f826119ae) (w 0x291c3d28563068e 0x4d41a689491152 0x20246d783df0626 0x15c3a940479166)) (q (w 0x4d4523895f1202 0x6ec6b7416d8b6e 0x4d45b141bb877a 0xf7c11d8b068fff) (w 0x12c426480169203 0x4ee09d8c288993 0x1a3c10b8b830d11 0x2526673873f1422)))) (q (q (q (w 0x278e2478c311145 0x1d1c39786a104c9 0x4243bc42658e86 0x5d44fe40fd81fa) (w 0x3f607e886682eb 0x32a40fe81750341 0x27ec07a80fd1206 0xc4c34440fd872e)) (q (w 0x2796132892e82eb 0x1a6439b83bb0b5d 0x141250fc66d12ce 0x142c2934a278212) (w 0x904056815c9463 0x36251ec1350626 0x1f545bc893b0212 0xc4c40088051566))) (q (q (w 0x3d427c85288213 0x2cfc22f4a418a76 0x36746b84a4382ba 0x294e18986530482) (w 0x1e6c5878a4102b9 0x74c6d78d7b100e 0x287c5114a418272 0x29061f08a4094af)) (q (w 0x297e2db8561125e 0x2acc52388d10669 0x3fc0ae879d0f36 0x2346189813503b6) (w 0x16dc1cb83bd121e 0x136405580ca94cf 0x2a843c8806f0112 0x11242808867192e))))) (q (q (q (q (w 0x14fc29d83df048e 0x291c6bd895f0f2a 0x5743cd87a11492 0x3fc1d183990252) (w 0x7b448788ed11a2 0x28bc4f581c703d2 0x4d40d483130b6e 0xdca055c96704ca)) (q (w 0x11261a380cb865a 0x158452f8a670155 0x1b3c19a44d99456 0x2acc523853b14b6) (w 0x34b43c8c79d0f36 0x243c3cac12f01fe 0x24bc2db8397077a 0x296c49d8a568f43))) (q (q (w 0x1e743cd8ab3148e 0xcb44c280ff1a5a 0x21e426a4a57825e 0x108435c80bd08aa) (w 0x1cb42938d251176 0x16ac44e87430dd6 0x243a05ec96703fa 0x1e841b080bd14ae)) (q (w 0x178c29885db125e 0x1e440ae4a5b8b6e 0x23b40348dd68f23 0x123c3ce81e102c6) (w 0xcb450f8a230ca2 0x14944764a5f930a 0x1944536c48f14cf 0x287c52f8a2303da)))) (q (q (q (w 0x243c19680ff03b6 0x20341d7882f077a 0x297e1b0898512ce 0x194407a848f0a49) (w 0xcec3758a230a52 0x261464d88ed0e86 0x296c1f58a5f06c2 0x158451584d9136e)) (q (w 0xd8446889b689b3 0x23b43d181e08a4b 0x9641988bb70ff6 0x3fc51189b7042e) (w 0x1adc196832f11a2 0x55a52dc525130a 0x1e820abc6990cb2 0x2034487882f14b6))) (q (q (w 0x259c1cb83bd075e 0x16dc52047a18b6e 0x18aa520c92f1bf6 0x288c61d8707042e) (w 0xcb4197812f01fe 0x2f44878a41130a 0x178c29885db125e 0xe0205ec7a10b6e)) (q (w 0x35ec4af800107be 0xe640ae879b02da 0x149407f81db0746 0x98431385b7145e) (w 0xcbe1b089b7026a 0x572292c1e904c9 0x26da2edc1350c2e 0x3fc0ed85db0ef6))))))) (q (q (q (q (q (q (w 0x26144b38525121e 0x1494487832f0bb7 0x259c26c87a1017a 0x3fc3c840bd8ac2) (w 0x32443af80bc89b3 0x185e33e8806817b 0x28f2315c1391b5e 0x57233ec0ff03b6)) (q (w 0x234c3d2847716d2 0x1cb421e88bb10fe 0xbec38382170dd6 0x227451187430d1e) (w 0x287c1de81fd1ade 0x295c09781d3121e 0x16dc4b3832d130a 0xef426c890e8ef7))) (q (q (w 0x24bc0e9812f072e 0x1d0c4698c948f43 0x18ac48781fd113a 0x1e841b089b707c2) (w 0x259c3bd830b0cf2 0x5423bdc92f0b6e 0x1e843a387430d3e 0x16dc3bd8a2b0cc6)) (q (w 0x6f42ec81c282a3 0x26da059c0b3016a 0x296c4688a2b14be 0xebc406890f105e) (w 0x2d64b38397077a 0x26dc1f58c9b14d9 0x176c51584490ca2 0x149448780ff130a)))) (q (q (q (w 0x2ac6fd444992ce 0x288c224832f1456 0x2d42928737121e 0x1d7c4b385b702a2) (w 0x2ae64880bd0ac2 0x360205ac4710d95 0x291c6b940bd81ea 0x1c7445988a91012)) (q (w 0xcbe37c865502a3 0x14b429486790169 0x1ac4357878e816b 0x232c3ab87710366) (w 0x1cc03680750f76 0x201c40486d50a06 0x9045a58229016e 0x303c05bc12f07c2))) (q (q (w 0x11264c2892f13d6 0x1b2c18386b706f5 0x23b4187866309ea 0xf846bd879b0f96) (w 0x303c09785b912ce 0x16e44c284491456 0x10c487892f039a 0xedc6788aa6839b)) (q (w 0x32441b381cc8893 0x2ac3af899f0ac2 0x7b41878d82839b 0x1f2c0b088ed00d2) (w 0x9044af879b10f2 0x1b2a2dcc49b026a 0xac44af45d98cc6 0x28fc3cd86c1088e))))) (q (q (q (q (w 0x1cbc03a87cb0e82 0x1764187882f11da 0x16e451586b509c2 0x76c1ad89b7026a) (w 0xedc22485b7130a 0x243c0e68c9106ce 0x1d7c4b3899f0086 0x1a22055c5610156)) (q (w 0x234447b41cd8fe6 0x16e6468890a8563 0x4d4484895f0399 0xc4c15888d10482) (w 0x109408f852c839b 0x127c00d8011002e 0x16e22ecc6a5087e 0x2ccc1cb83bd039a))) (q (q (w 0xf8431541cd8a62 0x1e0c015893a8b73 0x20d421e887f0fb2 0xc4c3838651042e) (w 0x7343a1402b8482 0x18ba0e6c70b0dc2 0x1d0c26cc39709b2 0x73448d812f03a6)) (q (w 0x2ccc1fd86e10e1e 0xd8c4b741cd8a62 0x18ae1b189ae8bb7 0x734357c67515ed) (w 0x325c0b641cd9142 0x257c6bd85050592 0x1e743cd8ab31492 0xe6409a812902ba)))) (q (q (q (w 0xac407f81db0746 0x2dac4c088f712fa 0xd1c01b83130a62 0x1fac038877282db) (w 0x240415383db0fbe 0x2c1c1398bd70276 0x68c32881090056 0xdc18982410396)) (q (w 0x362038c217068e 0x19445bc827300e6 0x242440281cb042e 0xc4c120867d069a) (w 0x37a449d42b1826a 0x242c360c0ff03b6 0x4d4158893f143a 0x25720b6c31302da))) (q (q (w 0x1a3c49a89590056 0x7a41de8d6f04ca 0x2ca0b6c16d0376 0x78403488d9081e) (w 0x48c3fd87a302c6 0x136419887db105e 0xe5c1dd83af101a 0x24f41fd85e30a62)) (q (w 0x6ee0ed80ff0b6e 0x1e7464d81e111b1 0x1a3c350858f0fb6 0x23ec07f81bb0e82) (w 0x85c370870f127a 0x18ac2ed86af0ca2 0x1c3c45341bb82da 0x5b40dd86af0563)))))) (q (q (q (q (q (w 0x9941b1893c8377 0x5b40dd81e9077a 0x26620b6c8a1039a 0x263405b81bb927e) (w 0x2ac2b081d3116a 0xb7c01840b78b6e 0x209436583bd101a 0x7b418784f5060e)) (q (w 0x1f2c37288d7152a 0x29dc3cd86750d5e 0x1c6400f824112be 0x22d40dd81351272) (w 0x25b42db80b71232 0xc6055856102da 0x271a05bc7631389 0xd1c1b7416d8ec6))) (q (q (w 0x1aba0e6c0310377 0x30bc05584d98e1e 0x325a018c031039a 0x29246bd850507be) (w 0xe643ce879b1566 0x23440ae81290746 0xc4c47e8b4f01fe 0x4a609a89c90b6e)) (q (w 0x8dc128807b0509 0x349414882f710be 0x1b94094889d0b56 0x1d8c4a08a790e3e) (w 0x19dc38c801f016e 0x15841b68c2f07ba 0x2de055803106ca 0x4a621c87c50d5d)))) (q (q (q (w 0x339c5a3872d087d 0x2dc34c8128839b 0x2de05580310cee 0x5b2094c72d19cd) (w 0xc41b680b7127e 0xc41b68b430156 0x1b6405440318156 0x1922054c77f069a)) (q (w 0x1b7405440b79bda 0xda413840a9843e 0xc601880ab0ec6 0x3002055c76304e1) (w 0x1b843a1816d881e 0x278c3758948843f 0x22ac51d88b30f06 0x14b42148610846f))) (q (q (w 0x1d0c3a386eb0d1e 0x123c07a8237072e 0x1c7211bc8ab1476 0xc411b82718ac6) (w 0x25ec50889bd0dfa 0x8de01889951432 0xbfe32682ff01f5 0x4bc3758529017a)) (q (w 0x7c420789170e86 0x15dc10f8c01038e 0x261449a89df0ac6 0x15dc11b43dd86e6) (w 0x123c45582708b1f 0x1ff449442718caa 0x277c13882ff1212 0x123c3e9827284e3))))) (q (q (q (q (w 0x19345118075042e 0x1b2c11c827111da 0x6407284d1018e 0x102c209811f0bc2) (w 0x2e7459e81f103f2 0x349407a84f11802 0x1d0c375872d0a52 0xf742c7821f02da)) (q (w 0x9c611b83730a62 0x246446b812f1661 0x30040e381f103f2 0x158c38e88b30f4a) (w 0x267c4b68d0113be 0x149a11bc23704e2 0x171c3ca42718dd6 0x1a6433685ae85ff))) (q (q (w 0x255430281ad0776 0xf7626886c886e7 0x14b22c7c4e314c2 0x24522d7c6231b8a) (w 0x20342edc8f50ffa 0x163c36481f10d72 0x176a2c7c6fd09c6 0x163c208882f1952)) (q (w 0x355a2c7c3af0dfa 0x176e1d7880d105e 0x176c4b3858f1271 0x19342d7843f09c6) (w 0x1ba4375872d18ae 0xdcc3a3873f0776 0xc411b86991ade 0x1d34510423786ee)))) (q (q (q (w 0x26b44bd8a13134e 0x1c7445488810576 0xd6c34f8a170ac6 0xf3c3a386e10e5a) (w 0x284437c89bd154e 0x28643b089c3076e 0x326a1b9c2370062 0x75c49388e50fb6)) (q (w 0x2b422c7c9550392 0xc450c83731502 0xf840a84373846e 0x7c465441518b8e) (w 0x19340a889170e9b 0x1be427186b90d96 0xdec4178563026a 0x24d44be883b12de))) (q (q (w 0x2a9c396872f077e 0x4e609c81508ef7 0x2f20a8c1f104c9 0x15dc6008529038e) (w 0x31ac30c852c817b 0xeaa30ccaa70dd6 0x2a9c37583b7170a 0x2f609a80bc8757)) (q (w 0x158c62d478f8ac6 0x310c132891a8f2b 0x1e3c49e88fb0f2a 0x22ac51d83ab01ea) (w 0x1be432a85630e3a 0x1dec55386eb0086 0xd6c1db87470d3e 0x171c0e484da8757))))))))) (q (q (q (q (q (q (q (q (w 0x136c3a6892889b7 0x186407a878f0d9e 0x138c35c86cb0c9a 0xdec4178563026a) (w 0x256448489af15fa 0xd6c02180310756 0x1cb439786eb077e 0xedc3a3869f154e)) (q (w 0x27921d5c373046e 0x1d364b383fb14fa 0x198c5248b4b1455 0x7241f086c70f36) (w 0x1b2c30c80f50e9a 0xdec41784e30d72 0x26144878449136e 0xd6c39783ab12ce))) (q (q (w 0xc41fd83b7154e 0x8dc1b983bf0086 0x2fc2e981c48757 0x11262bb8528838b) (w 0x111c26a80bf1239 0x14ec29e85b10b8e 0x247463181c48c33 0x1ae430c8123025e)) (q (w 0x1cfc34f8c2509c6 0x1bac27c850b0306 0x329a0c1c29b1282 0x51463181c5818e) (w 0x1e5442f891d04ae 0x112407a8115023a 0x22a452383750306 0x19541bd86f90e3a)))) (q (q (q (w 0x25c44a089c511fa 0xefc02185630ec2 0x5161d5823706e6 0xbf403c80af019d) (w 0x12dc54a822d03f6 0x33a057c4f10a4e 0xdca0c1c2fd00f2 0x12dc06744498892)) (q (w 0x7ec26982e300d2 0x2cf42018c730a5e 0x206c3d285771802 0xf5c097853b10ba) (w 0x27340ec892f0b8e 0x2cf20ecc4e3121e 0x13e41d581d9045a 0x22ec3a183970086))) (q (q (w 0x142c375873f0d3e 0xdcc1df81450892 0x134c0c141d9846e 0x348423a84b703f6) (w 0x156429782f50bde 0x1a7c45d84e303b2 0x1124375850b0e7e 0xefc4b3837b0086)) (q (w 0x51411b83730756 0x30040578b3c8307 0x1c0e240af8aee 0x2c20e2c96718c6) (w 0xbf403c873f0d3e 0x2bc0fd86eb0a16 0x95c0e284f11802 0x60c08a811d13da))))) (q (q (q (q (w 0x5144b3837b06ea 0xdcc1df80430756 0x1bac6844079846e 0x1e61b9807919ce) (w 0x1a32058c80d05e5 0x11e423b82db0876 0xa44294852d016a 0x5162b182fe816b)) (q (w 0xd744a783131359 0x2fc1708253049e 0x1ae40a289270fb6 0xe5c34f80ff142e) (w 0x35d43a1873f120e 0xc2c05a86eb0a16 0x26544aa80b10522 0x239205aca190ac6))) (q (q (w 0x290c0e381d7026e 0x285c32688d2817f 0x163c34f872d1b02 0x2fc1cb87470e86) (w 0x1be409a85b9124e 0x255405882910616 0xd844d640bf8ac6 0x2fe4ca8a11017e)) (q (w 0x94432688ad06b9 0x1b8443a89ad0272 0x44c1e78361124e 0xef42928d750232) (w 0x2d407a80bf120e 0x286450886f90ac6 0x1e41b389550162 0x138424240b58062)))) (q (q (q (w 0x286405a8ad0817f 0x11ec14f40b58062 0x1ba439782271816 0x203208cc66f0d32) (w 0x2b4409bc30b08f6 0x19bc0e681191782 0x255450c80b50d32 0x319a05ac0790062)) (q (w 0x3a469041838616 0x142c37a832b0026 0x109405e41c58e5a 0x277c00b80110036) (w 0xf6c64b8046817b 0x31fc6d780f901fe 0x87410d852d0852 0x1bac19a833301ea))) (q (q (w 0x1a7c3a3873f072e 0x32d438b81c5017a 0x1e0c51d81830d6e 0x35c445988ab1012) (w 0xb0414d85310626 0xd1c01b89df0162 0x4e46268918808f 0xe5c07f845e817b)) (q (w 0xfb43c282651212 0x22cc494878303e2 0x2f409c8d71008e 0x11e2b189df0162) (w 0x300205ec62f11bd 0xfec05e87fd1886 0xd844ef80471312 0x24ac2dc890a808f)))))) (q (q (q (q (q (w 0x2e7463381f10d6e 0x2f6185864f1802 0x75c2e68d5311cd 0x5145218929038e) (w 0x1d0c484839701fe 0x2bf409a872d1aea 0xc2c32683c3017a 0x51613a82a4817b)) (q (w 0x2f466e86270719 0xd84023871b028a 0x2d4058830b0062 0x11e03c836700f2) (w 0x11c1858dd90161 0x23d2023c0b500f2 0xe5c1de894f01fe 0x24541e481f1082a))) (q (q (w 0x202409c83131b5e 0x2f62b18d711166 0x15dc5ce850b01a5 0x2f432683c3093e) (w 0xc2c49c8361127a 0x256437c800f0032 0x193410183cc828b 0x51449e84e3017a)) (q (w 0x1be41b3893906c2 0x1e4185804712b2 0x16e44874047816a 0xfec2bb8b9d0dda) (w 0x2f61b089b7133e 0x243c1cb80ff13d1 0x1bb45ce8ddd07c2 0x26dc05e83fb0ab2)))) (q (q (q (w 0x288c4cf870706c2 0x1e4018804706ce 0x13b42f74047816a 0x3d40978790817b) (w 0x1d0c294891d072e 0x516396850b0b06 0x158c0a288911849 0x300459e81c70b62)) (q (w 0x5164c5857709e2 0x3094396850b19a5 0xbdc2bb86790786 0x25040a283bf06f6) (w 0x1fb40fd41458ec2 0xbdc18688230307 0x2cf423a84d118ce 0x1d844a085771802))) (q (q (w 0x20c0624145828a 0x47c0fd8013061a 0x3160cd84f11b52 0xdec08a80af13d9) (w 0x14a40cd809f018a 0x1a7c45d822d0a16 0x216442d8ad90e7e 0x30046ee8679167a)) (q (w 0x5144b3857709e2 0x2be03c80b5008e 0x319c17b830d0305 0x377459e847509a2) (w 0x259c05785771802 0x2d403c8047028a 0x339c08c81cc808f 0x11e03c80470b6a))))) (q (q (q (q (w 0x1e612081350151 0x47a054c57713b5 0x15dc05e40af81ca 0x4665be8dae816b) (w 0x26b20a2c35b133d 0x1ba4695418386c6 0x1a64673833b1142 0x35bc48341c58cd6)) (q (w 0xac1a6868f0212 0x265409a83130482 0x16fc509897b06d2 0xd8c4d6801f0e32) (w 0x258c0dd410986da 0xc40238a110212 0x6ec26c89ac8377 0x2a4a0ddc031008e))) (q (q (w 0x7363a18529072e 0xc4c47f88011566 0x1b8437281350e0e 0xdac57b89ad132a) (w 0x270c0dd867b06ca 0x11c2bd8a110212 0xdb44e140318062 0x2bdc3718a8e8213)) (q (w 0x11c01884390ce2 0x6ee35d86c88063 0x2e1a0ecc4d3019d 0x1092101c43f0bb2) (w 0x160400b8227893e 0x149c2d58b670dd6 0xdba101c43f0406 0x1b943878cd3043e)))) (q (q (q (w 0xc435785790dc2 0x20c0ec421f808e 0x13c40fd80c5061a 0x173400d40c58336) (w 0x47c04f80c508ea 0xaf46008b3d0336 0x1cfc6998a951a4a 0x352437086e50e86)) (q (w 0x87c33d836b06da 0xc602380310af2 0x3f2023c35b1321 0xc4c54f83330276) (w 0x7c4e882171202 0x3d40af409f83e2 0x1e943fe812f0886 0xc44ff871d1166))) (q (q (w 0x368419840c5803e 0xfac20a8397077a 0xb8c062892303e2 0x1f644bb821704ee) (w 0x27fc38e88b30f06 0x31600f80310e26 0x25dc09c809f1245 0x22cc3c18809003e)) (q (w 0x1d844df409f8e3a 0x30543a78b8a81fb 0x87e1b3899083b3 0xdea11bc32d06dd) (w 0xdb44ff4251877e 0x7c01889f50ebe 0x138c2cf89fc84cb 0x19bc18583c30d9a))))))) (q (q (q (q (q (q (w 0x1d7c4fa42778d32 0xbce00f803105b7 0x7f40c384e113f9 0x1a3c48186cd077a) (w 0x68c015807105c6 0x7c1fd897713f6 0x3344fe40718062 0x240c1de81fd1926)) (q (w 0x34642ac81350d82 0x26a4038831313f2 0x19d41b4899106c6 0x27d44fb82f313fe) (w 0x336018801f12ee 0xa8438f85590cf9 0xedc4d489031322 0x253439b8363077a))) (q (q (w 0xc44ff867112ee 0xda40f34187803e 0xb6c4ff818713f2 0xc400f89f5019a) (w 0xc400f89f50d52 0xc44fa86a904ca 0x158c04f40cd803e 0x27dc32a898f019a)) (q (w 0x27e018801f12ee 0x158c09c81511245 0x195404f8991076e 0x3344bb894d131e) (w 0x27e018801f13ee 0xda44fc80711321 0x27c4ff859b0cea 0x7c4fb80cd0bc6)))) (q (q (q (w 0xb8c63a40718062 0x225c1cb84151bbe 0x7c41f586dd062e 0x248c49d8d4f0662) (w 0x35bc48187fd01fe 0x18f43c0868f0956 0x158c32a89d10e6a 0x28ec066836313fe)) (q (w 0xc400f8977042e 0x2ec61d85fe813f 0x170c0fc83071246 0x198c062807511c2) (w 0x22ac278809f13f2 0x22cc3c187d90f4a 0x158c38e88a9148e 0x27fc32a898f129a))) (q (q (w 0x33403889a906c6 0xc400f897713ee 0x7c03889a9008e 0xbec40640478062) (w 0x11c038c73706f2 0x33400f8031129a 0x7c01880fd008f 0x111c66886c2813f)) (q (w 0x2de432386350d5a 0x13c409a834f100a 0x17f412083d30cea 0x166c2be89f90ca2) (w 0x25dc2f1809f13fe 0x27dc02389bf019a 0xff2062c01f0062 0x26a404f89ff0afa))))) (q (q (q (q (w 0xc400f80cd018a 0x1b8c44f82a0813f 0x27fc33887250dc2 0x11c4df809f0ec2) (w 0x11e0668031003e 0x9143bc83db0fc5 0x211c4d480d71b5e 0x15fc03d808106c2)) (q (w 0x29d421484470896 0x28ec440860d083e 0x22a410d821d1012 0x35c43c088b31156) (w 0x1c644fd89d10a62 0x158c3478679131e 0x87c4fb864f0bfa 0x319c35686791a1a))) (q (q (w 0x11c3b089bf0616 0x27e00f8031019a 0x27c4fc86b70161 0x1d844df830b18ce) (w 0x33400f8031129a 0x19c1c8409f808e 0x118c201820f00f6 0xe5c26681c70666)) (q (w 0x204c3a185ef0bf2 0x9fc4008a491566 0xf4c3838daf09e2 0x26a44c889bf0626) (w 0xd941b5836d0dc2 0x19ec2be8cb50e3e 0x27dc04f89ff0b36 0x178c018801f0a62)))) (q (q (q (w 0x9fa04fc047019a 0x1c942be8ad30dc6 0xbdc3b089ff0b36 0x1a641bc89bf0d86) (w 0x19cc2f184f104ee 0xc40668047013e 0xef42924031803e 0x27e347843c808f)) (q (w 0x285a062c66303fd 0x1ba447c40cd8866 0x3f634c8ce70676 0x22f209cc1db1691) (w 0x9c43a141519812 0x6340c58330830f 0x111c29b80b68317 0x63641687cc816f))) (q (q (w 0x79e5b2821d110d 0x7fe25984b10c39 0x8764e3864f1389 0x25c210fc2b50b5d) (w 0x15dc4484265936a 0xee01d823284e3 0x1fa213bc42917d9 0x17423e42a183f2)) (q (w 0x76445442b5890e 0x14f420d853a83b3 0xbce0e4816085b7 0xf945af42ff825e) (w 0xa7414d8250860f 0x4400d88388657 0x48c5704373802e 0x14242b5854c86f7)))))) (q (q (q (q (q (w 0xe4638a8cb2871b 0x28543b183631391 0x314438e43918722 0xf360e385f88757) (w 0x34445d685cb06e5 0x1d1a201c571110a 0x107e34f841b881e 0x17bc2e785cb06e6)) (q (w 0x285427885710806 0x1d843af8a331392 0xdce1c88a2f0eb2 0x28221c8c6b517d1) (w 0x147a1b9c9b306e6 0x41c0ae440395ea 0x1d6c4fa44438aca 0x8ee11d8dd08893))) (q (q (w 0x289223bc5cd0be1 0x11e650d8a0105e2 0x11ee37086e71779 0x16b419a8ae30e79) (w 0x121e1d38703021a 0x1c040868d4317cd 0x5f614e817c8963 0x2702259c12d1b01)) (q (w 0x103c3a144b78ec2 0x149601889f289c7 0x2812296c0311381 0x15dc4f9453799ce) (w 0x34ec2b880311a76 0x77c0e888ce8aff 0x24740e788da83bf 0x640be41df83be)))) (q (q (q (w 0x160603a83aa82fb 0x1d1a2c1c5cb1a99 0x136a2c7c6a10776 0x1bf43fe44db825e) (w 0x16be01889508b37 0x342271c72d09c5 0x1b43c18743072e 0x254438e83ab1166)) (q (w 0x264c37e80ff13aa 0x195429b40d1954e 0x24942e68d528a6f 0x3440eb81c911c6) (w 0x1cb450685370ace 0x3442ac8a9c8b6b 0x15fc2e689250392 0xd8c50685370b6a))) (q (q (w 0x25e4396834706e6 0x160c482858306c2 0x3461e5803109c6 0x34a1b9c4510a99) (w 0x138e284856b0b2a 0x7dc4ad82f5093d 0x15ac5ff84e3077a 0x138e00c8951129a)) (q (w 0x322c4308b9f0841 0x15ac5ff85951496 0x1f8229bc0d10a12 0x102c471874300ea) (w 0xbd43e981f9081e 0x3d40728a0b091e 0x264c0688529152a 0x28141b18a0d0caa))))) (q (q (q (q (w 0xbe4482457f8a1a 0x34a17cc0f501fe 0x1d0c0c386eb0876 0x15642bf8b9d02da) (w 0xbe424788ab1ae2 0x28145068d1b0caa 0xd8c29b899312f2 0x27f420f888482db)) (q (w 0x298220fc5590f32 0x12e44fe85378b9e 0xef46b781f7034e 0x123c07a80ff1206) (w 0x1c1c20f871d1156 0x26444ff89f70caa 0xd8c0b689f312ee 0x344018835b09c6))) (q (q (w 0x2fb41dd803a82db 0x10d435284bb0e8e 0x343c4fe403b89ce 0x27cc06885710076) (w 0xeee0b6803106b6 0x165464485cf0405 0x107e50685090ad6 0x173c1c68d911289)) (q (w 0x14242b585950406 0x1dbc25e42038e2a 0x73c48288e3077a 0xbd42ac83ab0392) (w 0x17b46d6890c85eb 0xd8c20f86fd05ea 0x1334263899305f2 0x34410185d3124a)))) (q (q (q (w 0xbe632680fc85eb 0xa8603a82a111c5 0xa8417c82f50151 0x2a6068820312f2) (w 0x1d1c37486eb043d 0x10fc50586a50e7e 0x5b41dd82030152 0xc4068835b09c6)) (q (w 0xd8c50640a986c2 0x80e00f856702db 0x7c083835b1325 0x28140ab8736843f) (w 0x1c743298655140e 0x25e44a887a31162 0x55e00f89930e12 0x1954502830f1b25))) (q (q (w 0xc3c51a42a18c9a 0x10340ac830285eb 0x238c27982f482b3 0xd6c0ab816300ea) (w 0x87c1b18a0d0406 0x2a400f836112f2 0xbe64f8893a85eb 0xbd4502848f0a45)) (q (w 0x1d447184f30542 0xd8c506815702c6 0x87c101836112f2 0x2a400f835b1326) (w 0x1e0c0c5877682af 0x9dc3f7418b9166 0x346c0ac8415072e 0x1c74455818b041e)))))))) (q (q (q (q (q (w 0x238c0e3870912a2 0xa820acc01f03ae 0xd8c506815909ee 0x724471892507d6) (w 0x25e46b7890503ae 0x264c10f820306c2 0x55c054801f06b6 0x56634c8a0482af)) (q (w 0x1f9c0ac418b8caa 0x264c1b089791156 0x55c10f868f06b6 0x62c6b880a9003e) (w 0x264c101836112f2 0x55c054801f06b6 0x55e054801f02da 0xdca0acc3e90161))) (q (q (w 0x16120b6c5cf0ae2 0x123c5118ab30e12 0x10a41c1418b820e 0x1c240c586dd0a42) (w 0x123c5118a8b1566 0xd8c1ad899f020e 0x30c063418b8152 0x17d40e187430996)) (q (w 0x24bc48785d1077a 0x71c0e781d70246 0x62c3ce816302be 0x2a41ad899f020e) (w 0xd8c476815900ea 0x15c42fc40c782ae 0x2a340c5c1f902b3 0xd8c4b380c701a2)))) (q (q (q (w 0x101c1ac40c782ae 0x48c34f87471a06 0x1f4c139815b0472 0x288c10b848f0f3a) (w 0x1c5419681070076 0x7e44768075038e 0x34468788bb110a 0x261406385590152)) (q (w 0x5140ab836306c2 0x10443a340c786c6 0x17e46688817028b 0x28ac43c84570ae2) (w 0x3f43268a230ca2 0x1092101c64d130a 0x5b46648d91196e 0x1c542b884df08a2))) (q (q (w 0x80c063421f8b9e 0xd84054851701a2 0x2a12063c15706c6 0x34b44674203891e) (w 0x1e946c08d9f119a 0x23aa13bc71d1166 0xa863cc883b0b02 0x3441ad8b270076)) (q (w 0x159c37d815706c2 0x7e40e380c70152 0x1bec150403b83ee 0xd6c59342a18ace) (w 0x239c10188d685eb 0x17f412442038b02 0x926223845712fe 0x2e8c23f86eb1aa9))))) (q (q (q (q (w 0x22043bc87cd0492 0x1ac0378123024a 0xeac6c088a900d2 0x25f413288d50e3a) (w 0x139c1ad820312e6 0x7dc01d82f50542 0xd1c1fd81c703f2 0x1bec38a836101a2)) (q (w 0x2a42b381570ae2 0x1d46df403b818e 0x1ac4b2889a80d7 0x174409187a51242) (w 0x1c742a685531166 0x6c0088861084a 0x14dc41d849f002e 0xd84068803b110a))) (q (q (w 0x55c2b886fb0e2a 0xee06380a90ace 0x29cc21088610639 0x15c400b801b0022) (w 0x1a7c0a283c28153 0x2a40a2c885024b 0x80e32685710ca6 0x87c10181451075)) (q (w 0xd84068864d1452 0xec0ab8571018e 0x283432a8a048077 0x7c4fe40c792f2) (w 0x345458340d19416 0x55e2e7874a828b 0x3442101c5cb1a75 0xa862e8824983e2)))) (q (q (w 0xec4378ccd1242 0xc0e1b3883a85eb 0x15341b9c5d10299 0xe0e2b887110b1a) (w 0x24841f08b4b0605 0xec43782030ba2 0x153c124814c8607 0x15c417a88990606)) (q (w 0x92601d838310e6 0x22a438e864d0355 0x159c37d82491492 0x15c4101852713fa) (w 0x15341b985528357 0x12640d588bb0e1a 0x80c430803b0842 0x1ab8ae2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,419247152002633912475140212974032112369668),(2,66527433515093),(3,9150409306713055330424),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,16979255381),(21,3984960646211910934569),(22,609136625549358421578226147490),(24,2072663),(27,1491011),(28,846764701413228677),(29,139103321989303),(33,139102516584605),(35,1139516819469754525),(41,13208337187768711176199),(42,7121298999747663904928),(53,10330573020586626433041),(56,1139536614907191458),(59,1116978477548609557),(60,31435871735624143372476457),(67,1013430327178428575),(72,7674638256169058181253),(74,34563842868409727325137024739859112072),(75,1026920227353051177),(76,762659319474357768217977749508),(77,123709689569413),(79,107603142224867123278454820),(80,389300641935207681905832873525591345864708),(81,38365811920806453636391324482660539411576364630033),(82,389300641935232441916208542080267184160785),(84,68010121102126211715580006),(85,1139547607808778337),(86,1265541735216627734),(87,810733704968315012),(88,139101174349986),(89,37222724788103240020365959704943403144),(90,123709958037709),(91,51512574883901990418802218112551149618),(92,6862963503626974257287),(93,869299743725289634),(94,123709958062285),(95,1044953874698911880),(97,113260906021007),(98,15503843504),(99,9150611998933997396054),(101,136351657033781),(102,8265123246852460290144),(104,9335034403677772824780),(105,65289853518020263967604868),(106,1044961022799421613),(108,7261835529744121302002566739337220),(109,8560329700476840444040),(113,36573216159650315363590184),(118,138003005079700),(119,8560320693277451485382),(120,5071174397523272421231499501068471),(123,118761551470739),(125,1035953269896061033),(126,1139538264443068584),(132,1121519463859748928),(133,609136625549358421578226122914),(140,287228385538451353318900252692),(146,9335097460119400095905),(148,16980418779),(149,983009019246974761539977084959),(155,626468995061981283659919204514),(156,84628386437738941538082836),(157,11437373169107428777991),(158,212945636025492529259076435972),(159,138555109081153),(162,1697891148070559782),(167,117659959279767),(168,1139514613868953628),(169,16912769145),(170,626468995062089370050976153762),(171,8302007728900203085969),(172,123709488234656),(178,11363757332347545362452),(182,1108009217821393103),(186,11363649245956488470569),(188,1032496398927377300605765304375),(190,89620802142363),(191,232751467765222564116929134614),(193,1121519465470361654),(194,74961702787801061547827320),(195,1139529467276329148),(197,1013428127618572433),(198,2679079),(199,103366958029716177836752903),(204,9335083931727190958242),(207,56825601668094157741260933),(209,3800484172986658979881),(213,42041399441236479131812438523021148292),(214,76472823101268410227261536),(218,9076798002144061571207),(219,9224371956382669693087),(221,8707899145068238733486),(226,139104932896936),(229,10957829906074121445417),(230,6247608631150426571731195434278962),(234,136904768684247),(236,933438225492912351417312141334),(238,126035018141778574823579701),(239,105563720646689),(240,10330613578822467092497),(243,59156325174351303724140027582854987781),(254,139101979811997),(255,1044961022799651021),(256,9335092945522240274589),(257,123709756735703),(258,123709487833223),(270,8486529200182671515712),(271,8560302678328783331490),(272,10773348923201055662084),(273,139103590424733),(274,123157382897716),(275,65894242622850078675615876),(276,3247018815224130355231),(278,9150598493085333971064),(281,810742502202318980),(282,1026915284316102788),(283,105565331456053),(285,2150098843603716459575852614696964),(286,3991983132392807325053001755931206494487461892),(289,7121262956101197553687),(293,10847144917140509089798),(294,136354475212865),(296,139100369043618),(302,819750800968704134),(303,1035923583082487942),(306,8301791526421677801502),(310,15503843494),(312,139103322153165),(314,1040455220793303209),(315,26255417329213563750782234759151140884),(319,76472897032375289660358825),(320,36573806527533662142373929),(323,8781695141208258961583),(325,15369691349),(326,1008892084881104917),(327,105565196853300),(331,47834460315677),(335,102266259734690),(336,123709488111775),(338,8486529193585601749044),(341,901327947572963502295234478148),(342,71335183677961894102442152),(343,126034501461787381667758092),(344,136905774383158),(345,1067459227310989472),(346,1044953874766004359),(349,135255434215631),(353,1139536611685769378),(355,108210298305266000844955695),(358,124825870961233410323308582),(359,13208337187768711503919),(360,125732343802867218601263118),(363,869298093920936096),(365,6936836650816463636863971946971140),(370,626473529050426283464194359458),(371,103064911087296948547690516),(372,89620667342869),(373,1044962122311065775),(376,125909182619784),(377,10330573015088934076424),(380,19275996696640531701615911960748261396),(383,10330573045875393929224),(387,9224241334949502181530),(388,13208945173718607781929),(394,11363716799951167463444),(398,1040455223477846212),(405,16980074677),(407,2454421654342791547861161648398358),(408,1387141674136010772),(412,19275672069133640936976286897315938316),(413,16980418748),(414,436895897662758934),(424,2231322579063310946018978504687638),(430,8486529217774857560160),(444,139103590686896),(445,7932955736241568268311),(446,1396149423549374502),(447,74357498236005667501957255),(448,262474118076930293647676858374),(450,3247018816873397895199),(451,1270082716897075218),(452,7084410015749225414812),(453,7674633752569565028488),(456,9076843046387611984070),(457,13208413748962578186278),(462,1013431975908991133),(468,1040457422433992870),(469,36574286156390375056637960),(470,869298643609600157),(472,129757876101284),(479,16980025517),(481,1139538264174731440),(482,756690505009790997),(483,1135011022027219100),(485,139102919336093),(486,123709555343393),(487,16980402364),(488,3247009798679026901023),(492,93393799696300595745202212),(494,1062972121566273712),(504,31133566480215799031472148),(505,105565935550622),(507,1035950524204638342),(510,16711876791),(511,1860050424959746098),(512,16913006713),(513,6896781871368011104488712401494036),(523,80273342496835),(524,16711999713),(525,139104060186785),(526,32039670540121858879045636),(528,887298196832829572),(529,896305396087570564),(530,950348591616016516),(531,124804368744580),(535,1459212463857246212),(536,8621046651157975999391358970568708),(539,8302007723402040770693),(542,107598678076772488547999780),(545,10330613577174005055510),(546,1026937276964839556),(548,123159530414164),(550,1468220762757849094),(551,1468229558850871302),(559,11363739317949035880468),(561,1035945575865442438),(562,8437739917780722073242583626604582),(565,13208413748962577801223),(569,1693419987123503145),(570,123709555335327),(571,8302021240248908120223),(572,9297771570875368996948),(573,9113547359708362563741),(579,37783433354946639397535773),(583,126039851215756278637076500),(584,15053020595190753755202),(586,923326993851793540),(588,932334193106534532),(590,986377388634980484),(591,119860593524899),(599,487301963811353673864738312059618219671556),(600,309511609325692411255598759965),(601,299616552193149965109167382548),(603,117660630065238),(609,136352328122423),(610,3247018816873397919775),(612,1076480171736342663),(620,16711852215),(621,3247018815222519668756),(622,184724061036560),(629,972890232742617221),(642,11363649242107861958661),(643,14757800630218742456338),(650,127008694296791),(652,16980418787),(653,287228688692211925017509920787),(654,12544200349672429617172),(658,139102583947348),(661,136905708339425),(662,139102583783488),(665,28413003779752411122548756),(667,123709488226464),(679,999917878962077846),(682,123709488226454),(705,15101288663),(708,102762974739760578751537172),(710,1040450275608510614),(711,16980123821),(715,1071984270166909094),(717,4464580488031270854685),(719,16980476123),(720,869283245211238428),(725,118761551274131),(727,16980295843),(729,14610298741271156064322),(732,3247018800380589105181),(736,1044962121103048879),(738,574474000446782233771974582422),(749,76473265890690621108625570),(751,1071984270166769830),(754,1031443075883909316),(756,1044961022799421573),(769,16712007895),(771,10367493556174091436087),(772,1121515616441466934),(776,107598382910851808959569961),(779,11474271159753688457238),(788,93091568025196665124528169),(789,1121521664493649974),(790,309521886043736398337828888605),(795,1062976519612530855),(796,118761551708181),(798,13134545706772720951337),(799,8560320698775210991749),(803,13208364209366676987945),(805,126035128849273411341033549),(815,8302003224201131188381),(816,3468379745757912367124),(820,139103590695108),(832,10330721664664707694600),(835,89464975227449398050234376),(836,11363649245956354228265),(837,15237433991633413005350),(842,32947139744644019507281964),(843,1639378441399271468),(851,3763487110841554223108),(853,1135037413527748780),(855,16712122581),(861,131407076245678),(864,250093207633638145530783834134),(873,136904297930785),(879,136904768757975),(898,123709555220625),(914,136905708314849),(915,10920940922624901677063),(916,10330573020586022436871),(917,9150598489236304756752),(921,138555311210682),(923,1139536612759666850),(930,107598235323386772274356229),(937,1540284404713701431),(938,1643850149081956356),(950,10367466534026235920406),(952,1769950938648330244),(953,1787965337157812228),(954,2150190453584401461496005454520324),(956,1823994134176776196),(958,7748447747163028619411),(959,217903744076384856869003640854),(960,4464598511229095051300),(961,3547445),(963,19948751844240868136501252),(964,74962182511230070920511590),(968,232759326963686727465188900884),(969,76473634933671680831619234),(971,1769972931565568044),(972,15101255887),(975,3449113),(977,3514649),(978,3547417),(981,139103792046285),(983,3416349),(985,3514653),(986,3547421),(987,3383583),(988,10330573045876064944135),(989,3514655),(990,1139538264443338916),(993,3219749),(995,3186983),(999,129757876101316),(1002,3481897),(1003,32040297760945562395926534),(1004,3547433),(1005,869299742987010207),(1006,9298230997419579277484),(1007,1783483730447679532),(1009,1819512527466643500),(1010,1842030525603495980),(1013,32038895664264827462058000),(1015,126033763704625420093005844),(1016,15385134060406556999730),(1018,138551351017569),(1019,3449141),(1023,100066162040855),(1025,3449143),(1028,3547447),(1029,9298230997419579539660),(1030,1139516821281816738),(1031,1139514621721690274),(1032,16979435581),(1034,160950945671151468505186172948),(1035,76473118393303624419164336),(1036,127008962683044),(1038,11437445226701466705942),(1040,3468379745756368781332),(1041,1139514071697440930),(1042,76473118249173589580570769),(1043,257522057164172478927826354196),(1047,106115355779234),(1048,2109620692289638961272484285153300),(1049,5132058764535590479379367881769116),(1051,14610298737421724516418),(1052,80273342496875),(1053,981897982156013608),(1054,1026900988382969956),(1055,1040450275608494216),(1056,6198817656678209740809),(1058,1720506457483100222),(1059,954843394345042004),(1061,1387155418031472676),(1062,3449173),(1064,3514709),(1066,138549740183592),(1068,76473819473161766634635384),(1071,864771401797632064),(1072,8043748802220791185540),(1073,123709756276895),(1074,1134987379439861884),(1075,14905446626656480772125),(1076,963850593599782998),(1077,56494340006368608151984496294695583748),(1079,819735405523927094),(1081,1035908187637710950),(1082,1008886589873487968),(1085,3481957),(1086,2924825),(1088,3383655),(1089,419247152002720570091537204958547650068484),(1090,123709555318944),(1098,269902968788186869195566759980),(1100,810728206269186100),(1101,657604719426961424),(1102,139099899183261),(1105,126034354072493372836585513),(1106,15101313184),(1110,9076843046387410395302),(1111,1135026966690889852),(1114,136902150111284),(1115,1135030815786934396),(1116,3416445),(1117,1117012568181407864),(1120,3383679),(1121,8560329705973257527462),(1129,127557241798831),(1134,9076798003793396162710),(1140,9076653871010919268502),(1144,981897982156111924),(1145,1044961022799356068),(1152,1396146124611772457),(1161,74961259836229473207877752),(1167,131407076245681),(1168,711649014467035166),(1174,14905446628856175190060),(1177,9076770979995400183955),(1179,869291495843684413),(1181,11363649242107862130708),(1183,16711999701),(1185,70126147164355531113824388),(1189,557138912105502400724992254016),(1191,36573843362459620236214292),(1193,139102919237789),(1195,9224480048822248685746),(1197,139101979844796),(1199,124825059259460919339827222),(1204,1071984268623224977),(1210,1013428676703101064),(1217,8301899612812734611484),(1229,125909182619796),(1230,1013428677374386321),(1234,70126147096801536703266948),(1253,25994783133581884581265412),(1257,12618117933655130808342),(1259,138553766912117),(1262,8560329700476370673860),(1263,125356406153333),(1264,1044958823105200264),(1267,11474424316780132057138),(1270,1116972980930379896),(1285,981902380337037398),(1291,1008926177124515936),(1296,36573806527536961952342057),(1299,11363649242107862032389),(1304,120411020501188),(1308,12617996333166656921622),(1309,3416421),(1314,1387155418501275701),(1315,3383639),(1316,3383607),(1317,14430150861),(1318,26598655675514100539113492),(1319,26599504257267789491077142),(1320,3456759802112509794809503356636015011421011972),(1321,36573806468968724037967894),(1322,125359358943332),(1324,8302039248048467902494),(1326,1396149973036736534),(1329,56826191963905616159858828),(1330,972894631594729605),(1331,1030041071399455274240758325268),(1332,11363716799950764785693),(1333,1720435537103970366),(1335,16980566252),(1336,9297884160865784561694),(1340,977386680309416000),(1341,287230502265566441726428758036),(1342,9150310206077084893214),(1343,2531613),(1348,2548021),(1349,3416405),(1352,19275672131039408277628379748389519372),(1354,118761551708365),(1355,999917878961758343),(1357,10330573013988818427912),(1358,15101264032),(1359,11363739315200122454036),(1361,138555109081185),(1362,968383332164452484),(1363,139104999710901),(1364,3088693),(1365,123709488275604),(1366,1117009263874285657),(1369,3416373),(1370,16980222140),(1371,10367592619970448998420),(1372,2793781),(1374,217903139613466041255649902612),(1375,703177750965524787600768081940),(1377,9076770979995400429718),(1381,1139541563179573456),(1382,136903694934185),(1383,102762974708232081482604564),(1384,123158188204128),(1385,131407076188334),(1386,1071984268623323333),(1387,1396163717603188789),(1388,1139538263033618601),(1389,16980566204),(1390,1391646373409366038),(1391,36572293687334791498874900),(1392,7932955736241568268438),(1394,1391660664845664264),(1395,1396146124611698710),(1396,9335097462319832539309),(1397,102762974726248130400378900),(1398,12618009843965539008534),(1399,1044961022799683748),(1400,9076816018191502762162),(1402,11363716812595618291732),(1403,136905708339413),(1404,3137847),(1408,11363716799950899028004),(1409,125909249401001),(1410,1139531116677685405),(1411,1396149973036736550),(1413,123709354016928),(1415,3514711),(1417,102762273731957281459183645),(1419,841837009926003066741935742996),(1420,130857454665901),(1421,136904768676053),(1423,8560320698775009263749),(1425,232759326963785807757710770198),(1426,287229897655069168270947041300),(1427,98966516178965),(1429,123709958037712),(1431,67102393593621030745907350),(1434,9076816018191838306482),(1437,1387155418165714980),(1438,15101313237),(1439,2531609),(1440,3247009793181334372383),(1442,3579064713799797219359),(1445,11437445230550092947487),(1446,105564391350312),(1449,1013428677374386333),(1450,1013428677173092512),(1451,1751936540138848260),(1452,170427993604127),(1453,1135044007442743360),(1454,2810165),(1456,1121513960731312182),(1459,1031443076219117701),(1462,9224480046622218576019),(1463,8523260544995784310824),(1464,9076811516241478590614),(1465,1108009767241474203),(1466,7084252354570109820981),(1467,11474271178448809017366),(1468,3481959),(1469,963886880570155060),(1472,972895731307806868),(1476,130857454641328),(1480,12544348968460132958237),(1481,7674638256169192398983),(1482,1013428126947508360),(1483,105565935476894),(1484,74357239914028594649227462),(1485,9076811514592278274246),(1486,123709353894045),(1487,972895730301067411),(1488,9150553435095270719608),(1491,33551491928950896100589612),(1492,1062977070844739758),(1493,8302007728900270194847),(1494,1013428677844263072),(1495,1013430327178879136),(1496,7859209291242790887558),(1498,1135024764445753439),(1500,9076843046387409543207),(1502,75564874335441879278280861),(1503,138552693170293),(1505,138552827387990),(1506,138552693170260),(1507,138553901129830),(1508,138550679904310),(1509,75564874335441879278280851),(1510,130857253478576),(1511,1067447680156934276),(1512,136352327770232),(1513,8302021240249378193558),(1515,1396163716931960851),(1516,8301827554674377588872),(1517,6936718953624775065733),(1519,302092432050332777926875299860),(1520,127558718603469),(1521,138550545686580),(1522,107598678058758090038738980),(1525,9334867750697129189524),(1530,129757473013929),(1531,138553900974177),(1532,1787965339640979460),(1533,9261373529272213880982),(1534,138553498476640),(1535,123709488275652),(1536,15101239456),(1537,7932901679850289528979),(1544,299616552193149961261480722440),(1545,10330573044775949426707),(1547,2352987321590326536416250669817885),(1549,108202698242201285109932073),(1550,7969952820925654245509),(1551,972894631594729629),(1552,9150589481488032718968),(1553,9150553451590092841080),(1554,981897982156210240),(1555,62870636594536924620849285),(1557,6862949995027451101320),(1561,3689691126247949647876),(1562,14430150804),(1564,614083549412826601206813065336),(1565,10330573045876870340637),(1567,999917878961578119),(1568,1040453574210543826),(1569,7121262956101197283358),(1570,3099395315889445421062),(1574,123709353894047),(1577,1396163716931960863),(1578,10330573044776553414661),(1582,869298644079050780),(1583,36574286156390375056654344),(1584,107598678076773038438522948),(1587,130856984641705),(1589,1139516820744863892),(1590,262472003526792244406432153644),(1591,1044943978355630216),(1592,108312969494662),(1594,10920940921525859852293),(1595,127008023158934),(1597,138551350992993),(1598,1139547607807819828),(1600,1396146124410372127),(1602,12064648055249806393410),(1605,972895731106373767),(1608,16644571233),(1609,16980336828),(1611,421967749342159459622661963987299036446724),(1612,1013431976445862045),(1613,869299194304913553),(1614,13208332683068297371689),(1616,127008492937429),(1617,1932061833804546056),(1618,864791189852258327),(1621,262470492037476332793527459884),(1622,118211795656837),(1623,8560262142083711697029),(1624,609136625549358428175966994566),(1626,15436906723),(1627,1044953874766020741),(1628,138551350796352),(1629,70126110225840185393381574),(1631,7969952822025031950483),(1633,16711876823),(1634,2040023),(1636,999917878961954951),(1637,69823657410009289765077124),(1638,170427993727007),(1640,71637415128356456358346950),(1642,16711950551),(1645,11437445226701466550279),(1647,12544240884268300673029),(1648,1013428677307007135),(1649,138549740380200),(1650,136350716665896),(1651,16980590821),(1652,138549739921448),(1653,940872213290279993158461399100),(1654,1044961021591658672),(1655,569520428118585573869822156969),(1657,131404995559591),(1658,123156577591336),(1661,15237433991633413226518),(1663,9076770979996407218326),(1664,8412526037911579992116),(1665,16980476083),(1666,10330568541177865740320),(1668,125909182619858),(1669,1035925232349929606),(1670,129757943177392),(1671,123709555400911),(1673,12617969311018801217591),(1674,3088695),(1675,9224480049372071608498),(1676,16711999704),(1677,8412679160296561352741),(1678,1044953874698895496),(1679,15385147571205439111218),(1680,1013427025019568262),(1682,118761551708293),(1683,136905708314840),(1684,1013431975909269661),(1686,10330573027183696257046),(1689,1121520016569286804),(1691,136904298971169),(1692,136904298971296),(1694,16711950558),(1695,72241878047170970334658756),(1700,1121531562716569813),(1701,118761551274117),(1702,15101313239),(1711,986407079945396372),(1714,1396180210076278806),(1715,51676091358126142873914478231665426452),(1716,93091568137790504300855325),(1719,139104060186781),(1720,1693419987324829749),(1722,139104999710877),(1725,15237433991633413062711),(1726,1031443076219551892),(1727,3210116310531607797789),(1728,36574286156390375056654356),(1730,7121298999746992775313),(1731,28413003779760656788652040),(1732,9076770979996205965462),(1733,1022632168259496368033604354070),(1735,1531277205324726301),(1736,999917878961954963),(1743,86871887847441),(1744,954848888547090453),(1746,1540282755446382614),(1748,864795044384989340),(1750,972894631460651141),(1751,1396163717401862197),(1752,1540279456911474719),(1753,7342691439533838475398),(1755,1013427027435659400),(1756,107598678058756990325727277),(1758,11437445230550093045801),(1760,10330573044777358639112),(1762,810742502202318997),(1764,102763306875729497698246724),(1765,1135013221117165622),(1777,2352987321590326626473948894887953),(1779,1112516666678870180),(1781,26598581879521260597329940),(1783,16711950496),(1785,15033958525),(1786,74961702832843657978314872),(1790,129757943013552),(1792,12618577297518587715606),(1793,1044961021591421101),(1794,138553498501185),(1797,123709957595281),(1801,1387212592636002324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676425 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a124c5671b01 0x80c0d582f59a1e 0x7c40a641ab8ae2 0x5424f85370aaa) (w 0x6ac17a84248607 0x15c4101803b0606 0x11fc207895a8357 0x15c444284e700b2)) (q (w 0x1b845fd42f588b2 0xeaa1b9c73f0607 0x1a7c1b943838ace 0xbd617a84590ae2) (w 0x212c52282a90149 0x20044038ab30f76 0x31ac44c8313199a 0x74103812d07c2))) (q (q (w 0x20e442389211136 0x48417a849510de 0x7c40fc81f70b62 0x292c44284e70bde) (w 0xec01b81ab0942 0x159c38e401d8ae2 0x6c008801c814b 0x53200ec5710406)) (q (w 0x1e6400e41218016 0xbd60188aa28357 0x4140b180270a39 0x21b454588710f4a) (w 0x52c0a18420871b 0x101e2b48aac8777 0x5740b1804b10d5 0xebc5e5441199be)))) (q (q (q (w 0xe94314441f8e5e 0x12c013841c887f 0x5740b1851d0a3e 0x1340278634897b) (w 0x2aaa235c46b02c2 0x10942a644c78236 0x1d7442f44cb8846 0x14763b0885e89c7)) (q (w 0x148e4d5801f1351 0x26fa2bfc65b0c41 0xc4c08c45818eba 0x82410686488233) (w 0x254438884570b0b 0x16d601889928b2b 0x1e5a2dfc66b1285 0x9ba166c82b059a))) (q (q (w 0x1f64109843d054e 0x9be4558a3b1166 0xd2402780df1395 0xb1c1678687069e) (w 0x37e3ec88090482 0x54007801909c5 0xb3e018896a858f 0x14721a4c6990761)) (q (w 0xec600c8015001e 0x3c00c876710bd 0x1a6431145c3802a 0x25522ecc20d040e) (w 0x194c38e45ed8ebe 0x17fe3368aee8be3 0x27b2306c20d040e 0x2fac49c46198ebe))))) (q (q (q (q (w 0x82c07a810705d2 0x3214226420b840e 0x2572311c961128e 0x10c43fc46298b2a) (w 0x344a218c3130fe6 0x7c45d5462f96ba 0x196e3ac88648c6b 0x6d2339c1d30885)) (q (w 0x172c0da467b8b9e 0x7c3808a36836b 0x2734018813e8cfb 0x1a360188a368d0f) (w 0x2912352c0f90ee1 0x18be2af84fb0c5e 0x146a258c3a70961 0xe4207cc0f9042e))) (q (q (w 0x7c4670439188ba 0x1aa61208ae68a37 0x19ae335869b0c39 0x153a09cc5610271) (w 0x2e62363c4cf09a2 0x230a22ec71108ba 0xe9c19846ed8c02 0x143465f471781fe)) (q (w 0x1d361cd823a8e97 0x23723a7c4c10fad 0x18042bf47678b96 0x1dbe22b831c8aff) (w 0x18b636b86dd0c59 0x1b323bbc6a31bf9 0x3ba3bdc69b0cde 0x114400840ef8ce2)))) (q (q (q (w 0x2ee429f478590c2 0x1e3e09a8a470d16 0x17cc2fc84ed14b1 0x13bc27288f08f2b) (w 0x1e863ae898a89cb 0xc6c5eb850313cd 0x111c56183588f8b 0x18c631986310472)) (q (w 0x18ce4d08cc50b69 0x2b323e5c00b023d 0x15cc69347cd8ae6 0x73c46b45738e1a) (w 0x17e42e884e51232 0x139610181c70be6 0x1e523e9c3e11695 0x904114891903e2))) (q (q (w 0x264427d857d116a 0x2c646e2479592da 0x26443568aef1afa 0x2c3c4658da50eae) (w 0x171c5ac88071012 0x19aa3ebc13507c2 0x7c469c8a59086a 0x1c8c27887d71232)) (q (w 0x1b8c2be88b50c66 0x22d412087250dca 0x264c4cc896d0cea 0x1e52335c36d19aa) (w 0x34e23cac99316f6 0x314c48c8a5903e2 0x1ab4323888b1012 0x13c43ca8a951016)))))) (q (q (q (q (q (w 0x19ac38f89970dca 0x25b445a82410afa 0x33544c9867506da 0x19ae4cc86330e6a) (w 0x1e5638a814916e1 0x1f5e36182fb0d75 0x18ca3f0cd0f11e1 0x156c53d47e78eb6)) (q (w 0x10523f4c5b70e02 0x1f5c36647ed875a 0xee435b87dc8faf 0x1f9c4cf43b9875a) (w 0x267c20c866a8fbb 0x33b2335c7dd132a 0xf9447447dd89d2 0x20340cc47e78e2a))) (q (q (w 0x10cc478419985f6 0x142422e876f0a2a 0x1ff414582a48ffb 0x164437a47fd8ad6) (w 0x3a607280e90aa2 0x1f3a1c8c7110721 0x1ff44ca48138d36 0x19ac3d047fd8ebe)) (q (w 0x1e8634e87ce8cd7 0x1cda029c05319b5 0x1d844cf47cf901a 0x89240dc7350c66) (w 0x206c4c5830b102e 0x115c68087fd0c9a 0x18cc4cf82a50b6a 0x4a447842258e6a)))) (q (q (q (w 0xa963e787dd11a6 0x89432689390332 0xde43b589948f9f 0x18cc4cf82250ffb) (w 0x1f3e3e7898b0e6a 0xab432986011331 0x265240dc64d12da 0x206a416c5b50b06)) (q (w 0x24e411286990586 0x1f3c39a8633133e 0x1a6428c82ac844b 0xab649c82c30cda) (w 0x1cd4319899f0ffa 0xb0c152898a8587 0xa9649c866d055a 0x7dc687888511e1))) (q (q (w 0xab62da85710406 0x159c59384b31231 0x292c27389910c6a 0x139415289df044a) (w 0x16d401d89890ae2 0xab439a8633133e 0x18cc3af899e844b 0x89414742a58e6a)) (q (w 0x1cd4319899f132a 0x26542b8882d0fc2 0xc3c6c242258b6a 0x8961528224851f) (w 0x309a152c6590721 0x8945f1407d80fa 0x18cc38c866a844b 0xb0e00987ca855b))))) (q (q (q (q (w 0xe462938db30b31 0x434259caf51625 0x21b454588710f06 0x10ec1dd8c76821b) (w 0x146608186a489cb 0x6f22dac5110299 0xc940b983590186 0x19ae07f89048187)) (q (w 0x209a352c027085d 0x116c1bf47cb8db2 0x180406a47cf8e26 0x144c57847e18cba) (w 0xaec17588af053e 0x1df23fec71312d6 0x1a6c3fe477d86ae 0x1f3c2f48865063e))) (q (q (w 0x1f863f0865d0c02 0x96414382dd06b1 0x2f8400d42878e26 0x180446187fd899e) (w 0xaec00d481b8a26 0x20b6310861f096a 0x180438980f1067e 0x144c288850d0dd6)) (q (w 0xd4c40d864481e3 0x3c6300871301e2 0x1cc446187fd0c89 0x180418f80f10dea) (w 0xd0c416433f8e26 0x2dcc398833f0efa 0x180438980f10dea 0x35414f40f1863e)))) (q (q (q (w 0x3c400c860104b2 0xa7c1a188f281ab 0x6418f80e5050e 0xd1219fc60101e2) (w 0xaf6117861f057a 0x3c406a833f0216 0xc7c30087130032 0x203c172874281ab)) (q (w 0x96c4618065050e 0x1804574831f0e26 0x211c00f886880cb 0xd22032c0d500ca) (w 0x1d644f640f1840e 0x25aa143c8650217 0x17a403242e581e2 0x1f3c21040658c02))) (q (q (w 0x8bc15e86210082 0x8be06a831f0c02 0x42a15ec6010f9d 0xaf419fc86506be) (w 0x18042f4806501aa 0xd7c3ac896680cb 0x1082032c06505ca 0x108c1188621163e)) (q (w 0x1804322864304b6 0x1c4c032860d01aa 0x15dc3ad887484b7 0x1a6435e87e108fa) (w 0x17a421c84230c3a 0x194306825b0f9e 0xdfa032c0d50c02 0x4212dc71308c2))))))) (q (q (q (q (q (q (w 0xaf621084410d6a 0x18741188699067d 0xa7c59a82bd0c42 0x190c2c28259045e) (w 0x35418f87130c92 0x115c300806504b6 0x25e2032c65900ca 0x12c206ac977003e)) (q (w 0x7c506422f89f6 0x10e43d0425b93fe 0x113c0c6824a857b 0x55e0fc8156831b) (w 0x187a172c0ff1535 0x81c34c833f8cda 0x92c1a64207841a 0x2ddc1a7420d8696))) (q (q (w 0x92e27d81350abe 0x1c4c03082d904b9 0xb6632185df09aa 0x19f20e0c1730381) (w 0x17443ca43438df6 0xd4e2bb8a948693 0x6d21bfc3e7083d 0x19b43ee41b58a1e)) (q (w 0x3be2bd80ee883f 0x292220c5710edd 0x1c0c21f40a58df6 0x63602b818c887f) (w 0x362227c5671b81 0x127c05440d98626 0x9be328826e8153 0x9221c1c6fb0705)))) (q (q (q (w 0x16143c942498df6 0x79e38381e688c3 0x359a26ac7150c61 0x193c23545138abe) (w 0x28b43278a2488d7 0x1a0c0bc89b28b0b 0x13040c641798d0a 0x77639181dc8c63)) (q (w 0x18c233ec1071341 0x1a0468989d304ce 0x13ec002879d10ae 0x1002318c1350aba) (w 0x1a161b38683803e 0x1bd618985130699 0x1a2a3b7c01f17c5 0x1fcc55987510c62))) (q (q (w 0x157409a8b3b15be 0x7c3b78bc9020e 0xd8420046318c4e 0x1e4e00f8bc88efb) (w 0x28cc00085130419 0xc4c15487590442 0xd0c00f813501c6 0x18c45e481070e32)) (q (w 0x1f0c00f80370ede 0x195c44687c7111e 0x189c002860504c2 0x600f877d0d0a) (w 0x16c42e38a711149 0x1052110c01f0bc6 0x57c0e382691c26 0xc941ac81230a66))))) (q (q (q (q (w 0x1a7435f829f0176 0x1e9429084290c3a 0x2a2c110853910ba 0x193427d83431566) (w 0x19f44d0898712d6 0xc147014221803e 0x14e40918bb50b8a 0x25ac11088570a7a)) (q (w 0x111c20087610eb2 0x14c438c86ed0c8a 0x13c42ae84fb003e 0x193417580650002) (w 0x8863008713000a 0x244409780c31261 0x104c03a82e5089e 0x7c47787130aba))) (q (q (w 0x82405d879d06ae 0x189401a808484d3 0x2a2c29084290902 0xc14187882f04d2) (w 0x1b0c31b867d19e6 0x13ec38c83430802 0x19343e784f10aba 0x180438982bb000a)) (q (w 0x44c382210412 0xd600f80651342 0x178c53888631261 0xeb40bb830684d3) (w 0x83c31041778e62 0x19341ca83970662 0x14842148ab30e62 0x24c2183ca8b09f6)))) (q (q (q (w 0x2444183817b052e 0x1a0c33e80bb02ee 0x26842ae87190686 0x7c34d88af00ca) (w 0xa7c19287130576 0x180417580350d3a 0x88410480050c9a 0x244461d826882f7)) (q (w 0x1e74200876102ee 0x1a74457829f02f6 0x7c4d080350d36 0x193417580650aba) (w 0x180438982bb000a 0xd63ac82210412 0x5ee356830f1799 0x2324035875711de))) (q (q (w 0x1b5c6bd8b0f0f36 0xe141f089cf13a6 0x157400f87610b8e 0x114c16c4209826a) (w 0x88627886b50ba6 0x9a214bc4351025 0xa5c45783078ec2 0x180410489310442)) (q (w 0xd44dc80050c9a 0x1d6400f8001130e 0xd631684b08003 0x261a110c5cd0739) (w 0x8244d0840106ce 0x157400f8759098a 0x1d6400f83070413 0xd844e743078f26)))))) (q (q (q (q (q (w 0x261c3b08357803e 0x1d641c2ca2d0ca6 0xc1c0008005003e 0x140008384860f) (w 0x29c42fa4385803e 0x319c10488af09a2 0x10043b0830b083e 0x261c18384f10bc6)) (q (w 0x140008a2d0ca6 0x1d6400f83851372 0x7c3ac85848003 0x1aea104c001000a) (w 0x261a183c6ab0522 0x202a1c2ca250caa 0xfe4159439d95aa 0xa5411081f706c2))) (q (q (w 0x10543ed85e0852b 0x125c0fb83b91a52 0x38a159c6cd0d46 0x1f6c4d08415072e) (w 0x136c4988a7106ce 0x1a8c15989110202 0x157427d85310bc6 0x1b34512865512d6)) (q (w 0xc2c06284f10c9a 0xd5c4dc82090802 0x1400083850ec2 0x9a2071c01f0eb2) (w 0xa54488810109b6 0x1adc07188af0d56 0xc2c3668c67018a 0x1d642008761070a)))) (q (q (q (w 0x19342ae84fb003e 0x82400084f1000a 0x145421a80a88003 0x163138441054a) (w 0x2a6508863d1425 0x183a071c1350c55 0x44e042098546 0x29a2134c9cd137e)) (q (w 0x209a14ac703074e 0x9cc21880270046 0xc4c12081cb1602 0x1d3a011c2170bfa) (w 0x14ec2d4859d0482 0x147c09d834d1a26 0x1e6c5458a49148e 0x4d42af84fb0f3a))) (q (q (w 0xa8e08383130e02 0x4d4689874f0a75 0x1cc082815e854b 0xc94581829e820b) (w 0xc44c342b38de2 0x283c2e8893086af 0xc1a1d6cad7199a 0xa0c4058bf509a2)) (q (w 0x15e468c8db701de 0x3524372835309e2 0x21141ce40ef8cee 0x15044f082f10daa) (w 0x3bc22383f700ba 0x201c58785b109e2 0x346429888091196 0x28041e986770af2))))) (q (q (q (q (w 0x2c3c2d881351b4a 0x100451b836f100e 0x26841d6834707f6 0xeb665187fa860f) (w 0x34e21dcc36d139d 0x1f344c343f9860e 0x28041838b3c8863 0x283c1b5836d139e)) (q (w 0x261c1b289b90862 0x24c40f583f8860f 0x35fc488855f07a2 0x26842188a0f060e) (w 0x26e41b689cf06d6 0x202a183c98706ca 0xf4630286470d5a 0x2de41e88d091449))) (q (q (w 0x9041a9834f100a 0x13c451686e507a6 0x4d468c86af0cea 0x283a1e8c3070af2) (w 0x5821e8c3d119aa 0x28e403485b11a6e 0x111c3d18b0f090a 0x157c1a7824b100e)) (q (w 0x283c1e98241026a 0x19d466a84f1145a 0x2804183857d1a32 0x2de406c424b87a2) (w 0xd34139880500e6 0xf4632882170396 0x1c944d08a250626 0x273c38683f986d2)))) (q (q (q (w 0x10c618382410496 0x2acc49d810301b1 0x20145bc87d51002 0x136e1b4863281b3) (w 0x90412583f9139d 0xc4c26d43f9860e 0x90412589cf069a 0x35f450044db860e)) (q (w 0x16fa299c0f50cfa 0x11e46be84390066 0x144a29cca251402 0x289429985390e12) (w 0xda44d0831301b2 0xfe437186e509b6 0x27bc5198431141e 0x273c18382610bc6))) (q (q (w 0x18d2183c57d0496 0x24c43868767116e 0x48c09a812d141e 0x92c4e7857d060e) (w 0x92c20c8a2c8497 0x92c1fe89b88497 0x3d44cd424b8afa 0x92c51b80011402)) (q (w 0x1bbc2ff4307941e 0x1d2c4328a650462 0x142c68442318872 0x41788a0087f3) (w 0x29721fec24b146e 0x8c429f89a10ea2 0x1a043cd8a49148e 0xc1c1fe806900ba)))))))) (q (q (q (q (q (q (q (w 0x28042bb8563026a 0x283c1258a370002 0x76438e405d888e 0x111c02e89d70b0a) (w 0x28dc2b181350c4e 0x24c202eca0f0496 0x17346bd81d987c2 0x92c51b85630b62)) (q (w 0x450085770bde 0x189c2c2871d1152 0x92c51b89d70ac6 0x2cac500423189e2) (w 0x13c41258a370002 0xe7426888ae860f 0x261c33c847d0866 0x8c418385b11442))) (q (q (w 0x28042bb8a2509e2 0x8c61258a370002 0x10e41fc88b70bc9 0x28042bb805d0462) (w 0x283c1258a370002 0x8c62db8b2280bb 0x31ea183c6cf0da2 0xc1c120898706ce)) (q (w 0xc1e50d86fd1342 0xff61258001146d 0xff4218c75f1435 0x90437a44db946e) (w 0x3812299c709026a 0xb7c067453987fa 0xb7e29c8b5a819f 0x1e0c0af82631675)))) (q (q (q (w 0x28e4591885d0f4a 0xc4c27d8135020e 0xff42db8a1a84c7 0x286c2ad89a104c6) (w 0x136c16f898707fa 0xff63848b2485bf 0x136c16f83631371 0x208216fc539139e)) (q (w 0xee229fc107025e 0xb7e16f84db0a72 0x10c21dcc6cf19f5 0x15065078539800a) (w 0x10c226dca0109b6 0x142c68b455b89e2 0xa7c45783250e62 0x25ac38982eb0576))) (q (q (w 0xaf614b82bd0c02 0xfe42bb89dd115d 0xa5c2ad875f1436 0x193416f8a010872) (w 0x261c3298a2d070a 0xe143298a2d0a82 0xaf426d4325930e 0x1f4413942bd8e32)) (q (w 0x12042d8806912be 0x138435a82d90472 0xfe421842d984da 0x4d416c8385915e) (w 0x10e414b820f0ac6 0x283c16f8a011032 0x261c15e89b90a72 0xe1215ec601064a))))) (q (q (q (q (w 0x283c16f8a01052e 0xaf615e845708a6 0x319c1f08b4b12f1 0x20bc35c89251356) (w 0x14b423a803b0162 0x25443af87611406 0x193c630887f1012 0x1d0c39782bb140e)) (q (w 0x1aaa16cc6f90d1e 0x17e21c2c2bf0972 0x20465741eb83d6 0xc3c27a8b9288eb) (w 0xafe15f8bce8973 0x8961568225133d 0x1e12156c4ed0ef5 0x193c50344db893e))) (q (q (w 0x15062ed87408a73 0x280a2adc75f1405 0x159c4f985691802 0x17165a58a068abb) (w 0x17965a58d150be1 0x282a0a2c1451ae1 0x19bc15681370252 0x25441d7882f0d32)) (q (w 0x193c13a8a068253 0x20bc4068129140a 0x31a094c951075e 0x22ac38e812900e2) (w 0xef4335845f1566 0x1bf438c8951072e 0xcec038c03b1356 0x3b60768d748253)))) (q (q (q (w 0x10a4076884b13e5 0x19ac6b7868f0c22 0x1e0c51d893b01ea 0x346c23988b31156) (w 0x25e40948a05018e 0xec4d583130e32 0xa143208a0681db 0x193c36584450902)) (q (w 0x13dc03e80690c9a 0x2414471844f0e3a 0x73c3d188a9041e 0x201c5248adf0392) (w 0x2494666812d1682 0x2814350869f0fb6 0x1bf44a8833b0e8e 0x10541e4803b1356))) (q (q (w 0x1c418589f3020e 0x2492038cc0101da 0xfb4068826d0b8a 0x944396869f05ae) (w 0x26ac4a88aa70e8e 0xd9c4bc83b70076 0x1f61db84150792 0x202403e832b105d)) (q (w 0x254450284731166 0xcec600836712f2 0x283c0388225076e 0x1d7c3ac89c11406) (w 0x14e2038c55d0ec2 0x1b8450280c7005a 0xcec1e783bf0656 0x1c644a883b7154e)))))) (q (q (q (q (q (w 0x2d04112802d8c9a 0x71c2b381010492 0x249409681f7120a 0xec4d5807103e2) (w 0x89430b8ccc80fb 0x7dc482871b005a 0x1c40f88925025a 0x282016c03b1356)) (q (w 0x56c2d882a900de 0x1e8c3dd8b3d08be 0x2b7c40088071566 0xf8409680ff199a) (w 0x61c21482d8818f 0x1d1c1e789f30ab2 0x1d4633897881db 0x1be435c80ed18be))) (q (q (w 0x1cb4502869f1416 0x2a9c19d87470dc2 0x28240638225076e 0x7dc48281c713aa) (w 0x249409681f911c6 0xec4d5807103e2 0x27cc4a880b105f6 0x14a2016c02d00fa)) (q (w 0x117c38e80f50ab2 0x21fc51d87831156 0xb6016855a80fb 0x1bdc2b385ad182d) (w 0x3b62788cee818f 0x84c176808b055d 0x4a651d86931b72 0x12dc09bc02d1785)))) (q (q (q (w 0x9d61db8224830f 0x29244588d650e39 0x2bb2156c79b0f46 0x197415e42af826a) (w 0x1a2c29a82ae857b 0xc1c38e88a9148e 0x5a03cc24100f2 0x1e2157c1b50cf6)) (q (w 0x2ed203cca1b026a 0xc441a282b70fb6 0x22a44048d7b0696 0x283c09a896b1166) (w 0x266c4eb42b78792 0x46c0d382b70e3a 0x131c507856303ee 0xade0b9882e834f))) (q (q (w 0x24c4035830f11dd 0x6844b58415056e 0x4d408d82ad03ee 0x69c2638a0f0ac6) (w 0xc9462e89110862 0x76216bc9871b96 0x69c16b8415056e 0x46c21881f70342)) (q (w 0xc944b58c5d1222 0xee43cd411b9b96 0x69e2b1816118be 0x69c197806908f1) (w 0x4b42b185c70ebe 0x15ac5d741a787c2 0xb5e5aa8526856f 0xadc16b8bad115d))))) (q (q (q (q (w 0x22ba16cc5090ad6 0x15ac15b82d708ba 0xaf404b42b78a12 0x261c29882b71436) (w 0xadc0d38a0e856f 0x46c49881c90a2e 0x46e4c38dcb064a 0x283c2b1805d00f1)) (q (w 0x17416c843080bb 0x372c192811b145a 0x1d744e2405d930e 0x36bc09a851280f3) (w 0x1fc265411b8e12 0x15c45cf847f1992 0x1fe388845709e6 0x69e50782df1401))) (q (q (w 0xda411242b78eb6 0xb5e03a87ea857b 0x41c2d181350fd1 0x249441288e285b3) (w 0x29243d18ccd03c2 0x346c59d87f30ff6 0x7c4a881070e6e 0x1a405988e285db)) (q (w 0x58c0f08123124a 0x76c3d184431682 0xef419a89050ff6 0xe5c2068405101a) (w 0x354189895105da 0x1d6c0d38523003e 0x19d42f18709020e 0xf42059c36306da)))) (q (q (q (w 0xc40d343078482 0x2cc197c9f30eb6 0x1d6c0188a248167 0x16fc0198482875f) (w 0x15ec33a84391afa 0xebc31c893a876f 0x2c3c3a98447076e 0xcb440088071566)) (q (w 0x1abc37286e30af6 0x35d45fb43af8626 0x4d418986c11216 0x2bbc01f85be876f) (w 0x15ec33a84391afa 0xebe1d7881c8773 0x26bc50e80e30626 0x1b8c37283b9127e))) (q (q (w 0xeba1dfc32d0d5e 0x26e21d7c313026a 0x2cc1d7875b0062 0xebe15e836d06c6) (w 0xefc1d783b70561 0x2cc49f86af0dc2 0xac615e836d06c6 0xdb4158875b06ad)) (q (w 0xb8c49b80228563 0x68c32880d9160e 0x281c38383130482 0xac4502897916c2) (w 0x1abc37186e50772 0xcb41fd80b3127e 0xb5a059c2bd06da 0x19fc153890106fa))))))) (q (q (q (q (q (q (w 0x72c06c802304e6 0x85c328802b0346 0x36f20d1c2410626 0x2ca0e5c31301b2) (w 0x1a745d440b3998a 0xac620487db07da 0x281a16bc7070345 0xb8e68c871f0e1a)) (q (w 0xdf64bb8b1b12f1 0x156417183fb05ad 0x15942b0867506fa 0x27dc3868d2685c7) (w 0xee4502437d93e6 0x1abc58d86e30dca 0x2d821bec67506fa 0xdf417189a91636))) (q (q (w 0x158433a836d06c6 0xfec05985590aca 0x14ca059c2bd065a 0x182454e437d820e) (w 0xebe0598363135a 0xede083855f14f5 0x27d21e8c1cf02b5 0x1b8c37283b906fa)) (q (w 0xd3406c8a111a4e 0x2854189832d0482 0x284a06cc13512f6 0x330c50180d91a32) (w 0x35c3b840d9806e 0x12e404887bf10ea 0x23940f2830f09ea 0x34143dc815f00ea)))) (q (q (q (w 0x12c41518907020a 0x7c27d89271436 0x27d409a84c5020e 0x15642ba857b1406) (w 0x37bc50a897b01b2 0xd8c01b83af0626 0xaf405983fb06da 0x2ce10b87168123)) (q (w 0x35e3cd8a491999 0x156420782ed1405 0xfc45038d190832 0x7c29180d5140a) (w 0x331433a8517020e 0x103c56d40d586c6 0x331406a85250d5e 0x81c207873681ab))) (q (q (w 0xb644bb40d581aa 0x7964bd897912de 0x1ffc0f081ed11b1 0x13ec42983fd0f4a) (w 0x41c16c85a3162e 0x3412176c703038e 0x27d450a89ad0546 0x1abc1b181c70eb6)) (q (w 0x3204492437d8e4a 0x241427f823b03d2 0x10fc28f839b042a 0x29240b28b3b052a) (w 0x1e743cd8ab31516 0x41c1898a090e06 0x238c0f68924842b 0x8540ae81e1025a))))) (q (q (q (q (w 0x27cc50181070b46 0x69c0f2837d1356 0x1c9438f85590aea 0xdc33a81c70d5e) (w 0x1a3c24341e586c6 0x280c0fb8d0d120a 0x27cc18987230eb6 0x85638686751356)) (q (w 0xff42d685c70b41 0x41c27d855f1042 0x46211dc243038e 0x3fc1d3837d87c2) (w 0x7dc0f889031246 0x1c0c11d89f51352 0x69c10a875b0477 0x1b8c372870d0772))) (q (q (w 0xd8c196841303ca 0x8ec176832e83cb 0x1d6c50142158122 0x24406a81e4865f) (w 0x24940f8832e83cb 0x212c3f98a49199a 0x26ac68d89f30626 0x34141ff82a2875f)) (q (w 0x1e6c189870309f6 0xb8c10a42a39a0a 0x71c15189f70476 0x79406a81a7075e) (w 0x16b447d42158122 0x90c4d683fd03ee 0x41c27d855f05da 0x69c1d782151352)))) (q (q (q (w 0x79404880d5038e 0x1a3c1ec8716842b 0x85c0fb8d0d11f6 0x19d430182148477) (w 0x90e3918486842b 0x7dc68688f70d1e 0x19d4209885512f6 0x25bc189898712ee)) (q (w 0xd8c04880d5042a 0x36606c89ac842b 0x23dc47d81a31215 0x1d6c06c42a39212) (w 0xa8e15181f705c7 0x15ec1fd8703074e 0x26e2176c363127e 0x261c5128a2d05ae))) (q (q (w 0x1d6c0f880d885af 0x1fcc5248ccd1256 0x1c0c1fd81a30d12 0x2acc14a43af8626) (w 0xd340fb88011212 0x28741df824101b2 0xc4c1d78a0501c6 0xd8c58d893f0af6)) (q (w 0xb8a071c2ed0cea 0x38c4d789b10476 0xd8c49f84130af6 0xa8a071c7030cea) (w 0x1c0c49f857b07f6 0x4e406c423b86c6 0x1fec1f087a304ca 0x8ec07f82950232)))))) (q (q (q (q (q (w 0x38c4b789790626 0xd8c16b870305da 0x8542bd893f1636 0x2441fd80d503ca) (w 0x24615e836d0cea 0x11f206ac313060d 0x134c0de40d988aa 0xd6c11240e3837e)) (q (w 0x19c02d847e8273 0x198c22b8cb6837b 0x87c35d86ca83cb 0x1e6435d421589e2) (w 0x15c420585f88477 0x1bf462f426589e2 0xb5e2b38a008547 0x1a415182e38eb2))) (q (q (w 0x151c2a48d25086e 0x1a8c14f87e70246 0x17e42e581c70022 0xec0078d4d0f32) (w 0x2c12f835b044a 0x15c40f2864d06c2 0x8ec36442a389e2 0x79400782150546)) (q (w 0xd4a10ac4f10ae2 0xa8e171823b8a12 0x23bc171c07505c9 0x1e943ac89871222) (w 0x3ec151871d1166 0x35342e58011083e 0x79411286fd06c2 0x2d4c1e3841503f2)))) (q (q (q (w 0xec10a84f10ae2 0x17e210ac26506b6 0x15c43cc82150826 0x2c9c6d0421589e2) (w 0xc143bb4265844a 0xbb63ac81a68547 0xbb2183c03b042a 0x31342f043af8076)) (q (w 0x125c18380b5816a 0x2782183c2150926 0x14bc23180330cc6 0x15dc00584f11b5a) (w 0x114c18e43b98876 0xf1e3ac8930877f 0x275c2b18277025e 0x3d408e82251786))) (q (q (w 0xe1435582b9008a 0x1b245e6864d08de 0x7c40fc84130d96 0x13c41fb84cf0bee) (w 0xefc01d8d4b0016 0x1162bb843b0772 0xbfc0b08d9f1199 0x22cc3d283c7025e)) (q (w 0x61c03485630e3a 0x19b428d803b13ae 0x32dc60e847f0c9a 0x352c21d83b9008a) (w 0xc1c1d784f10aee 0x44a84045842a 0x44814215929a 0x19b46864277920a))))) (q (q (q (q (w 0xee661d8224860f 0xefe01d8759115d 0x17449883b91221 0x1c7445987a50eb2) (w 0x3b4326866d13ae 0x13c401d831d08fa 0x3b62b18b9d0aee 0x28b451282810449)) (q (w 0x198c3ac805d130e 0x10a421c839d0cf2 0x338426884cd01da 0x15dc278803b0bee) (w 0x21041d5405d8ac6 0x1c7445987a502ba 0x1ac47b40ed8ac6 0x3fc2d088cd025e))) (q (q (w 0x1e94076835b044a 0x193433c871d1166 0x1612076c1c70ac6 0x89469f859b0872) (w 0x19e41b38c67018a 0x24442bb84f10616 0x166c112431d973a 0x244418e8dcb064a)) (q (w 0xfec02e875914e2 0x2e7401d85e3068e 0x34a02ec3af077e 0x1214042801306b6) (w 0x18ec5b6849c81a7 0x1aac14980d308b6 0x2cf42c8850b173a 0xd8401d880b0e26)))) (q (q (q (w 0x13c42bb870507f2 0x34c2098d0c81a7 0x34e27885770bf2 0x1aec3eb82910d55) (w 0x13c401d880b01a6 0x275c07683f90936 0xfe42fc8c4d0e0a 0x13c401d85e300ba)) (q (w 0x61c1d78b9d0aee 0x108c23e405d808a 0x34e0a581430776 0x5c00d842108f9) (w 0x87c06987670f0a 0x212076c7150ae2 0x2e6c242849f02ae 0x9220abc0150ae2))) (q (q (w 0x48c17486290ca6 0x17e43b38d29038e 0x55c228849f0b96 0xd840768935129a) (w 0x1c542b8853109e2 0x48c3b3849e81db 0x226c5ca806b08a2 0x22cc3d2899d010a)) (q (w 0x24544ae85670be2 0x6400a8935129a 0x275c2b886350e2a 0x1e12042c4450076) (w 0x15c40a18b9f0ece 0x155400b41578e2a 0x1c542b8814b036a 0xec0ab865a836b))))))))) (q (q (q (q (q (q (q (q (w 0x160c24f41b5836a 0x212174c50902da 0x3b433686790cc6 0x17438a81b505d2) (w 0x165202ec04509e2 0xec0a940858cc6 0x17e420986c881db 0x95c0de86bb096a)) (q (w 0x52c24984f115c2 0x54e2b88c8b0de6 0xfa441786a30375 0x54c0dac3e50176) (w 0x6d20a9c49309e2 0x1ccc4ab41b58926 0x97c685829b083e 0x6d457084970076))) (q (q (w 0xc9c0a184f10a22 0x3b43138153092a 0x2f1a0a9c3610e2a 0x2f1a0ddc03b0cc6) (w 0x16c57041bd8076 0x20fc5cf86f30842 0x6f422b858d0882 0x13c40dd82a30176)) (q (w 0x125202dc0ed0ae2 0x54c02d814b0286 0x2d41d7405b81da 0x174249849700b6) (w 0x6643664045808a 0x203202dc6590d32 0x1d7c5fe405d8716 0x1ddc33181b4816b)))) (q (q (q (w 0x13841ee40ed89d2 0x1e142ab41438bba 0x52c01880708297 0x1cb40a1840b06aa) (w 0xfac3a086e10dd6 0x1a841f2882f01da 0xc401640718176 0x20340228070805b)) (q (w 0x1c602283e90bda 0x3b6052848f1155 0x3020a1c0311405 0xd640dc805f09ea) (w 0x31437882e10d96 0x1c4c17586b704b2 0x24cc43a40c18cc6 0x30d46928c8b0f0a))) (q (q (w 0x159c4fa85091066 0x85c38a87810ab2 0x25ec5088a131406 0xcb4022875f0062) (w 0x30465a813906c2 0x2c417d829b00aa 0x1a7c347873700e2 0x322c43a414b8e8e)) (q (w 0x27d42848d250b56 0x85c3c085590ace 0x29543af897b1426 0x1d1c347814b005a) (w 0xa6c17d80550182 0x1141b087370162 0x3112038c0710272 0x183c48584ab0e4e))))) (q (q (q (q (w 0x1b6c18b810701fe 0x85c34488a30662 0x28ec45987830fb2 0x79c44140c19156) (w 0x17f40ed80ff08d6 0x26044b9897f11ee 0x1e0c51d88810182 0x22cc45588a90f4a)) (q (w 0x52e37e85690e3a 0x28c450b84e10bb5 0x2a421e84290d1e 0x27d43fc8a4b10f6) (w 0x35c405283310ab2 0x241c10b80c101fe 0xc44bd8a131406 0x1bf407d8a550296))) (q (q (w 0x203416083bd072e 0x177c22b802c8153 0x2a433186b704b2 0xc4502402d901a) (w 0x1c4022802c8153 0x9946f5402d8272 0x19b407e4071865a 0x1142f68361005a)) (q (w 0x3063ae89a2805b 0x280a07ec24b1435 0x1d744e1414b803e 0x13bc2fc41538afa) (w 0x6e6219883a836b 0x1f3a0ddc5d11931 0x25c11241bd8dde 0x79e0188a1a812f)))) (q (q (q (w 0xc412bc75d01f9 0x9646628a0284b3 0x9964d683631386 0x378a14dc35f0449) (w 0x2441b742e18abe 0xdb41b4896f04c2 0x1064132431d8182 0xc9e3ae824a84cb)) (q (w 0x2d821aac75b04c9 0x15d40d380310ec6 0x3464132870b0d5e 0x34c2c6426586aa) (w 0x2dc18d86a681a7 0x1ee40828d130982 0x21243d28a470f1e 0x189c289852110a6))) (q (q (w 0x1c0427d8347006e 0x4d42af801f05be 0xd5612988ac8637 0x14241adc56f0a4d) (w 0x13e02782a486bf 0x120c2ef84c90909 0x52e0a589f486df 0xd1c01b83a50e99)) (q (w 0x26e04d8cb68717 0xebe27384df1849 0xdba113c011044d 0x280a031c05900c6) (w 0x7d40da425984b2 0x26fc00f89c0836b 0x54e0a98d1886df 0x15d41dcc57d1405)))))) (q (q (q (q (q (w 0x34640a980fd0062 0x32e20a9c22506d2 0x2ac0a982bd0ec6 0x2ae15e8153044a) (w 0x27ca0a9c575034d 0x54a1b4c57b0aea 0xc41dc41538af6 0xeee04889c08773)) (q (w 0xc42ba83b90ec6 0xefe3e58abc8773 0x34621e3cae51275 0xade15b83b98772) (w 0x24ec164804d0701 0x1e943c18a5d02be 0xe941cd885d1012 0x157c317853d0efe))) (q (q (w 0x27d409a810709f6 0xc4c5018a151422 0x280c3b483ba809b 0x1664073842087b3) (w 0x1e3a073c5271a4a 0x29143f98a49016e 0x2de2af83130c5e 0x2af428f84a90549)) (q (w 0x13ec09d8589142a 0x1c0c189826305b2 0x1fcc5238a49020e 0x98e59d87fb10a2) (w 0x1564132862707b2 0x34640a985750afa 0xa9605582170772 0x184c30786910d49)))) (q (q (q (w 0x2d5c1a6881f04ce 0x1b40398a4910f6 0x24ec1e387f30ff2 0x1c0c1898347006e) (w 0x169c67543dd842e 0xfa60488a7887cb 0x10bc30a8693125a 0x2d5c1c5881f07ca)) (q (w 0x36bc09d834d0ef2 0x1e0c524887b117e 0xdc38c87f30ff2 0x85c3818313068e) (w 0x15ec4fd857d13ea 0x140c1ee81030daa 0xa941b481350db2 0x34642ac83b902a6))) (q (q (w 0xfa209dc0ab04ca 0x1c6409d83330742 0xee40a987030626 0x346415280ab042e) (w 0xc4c118413b84ca 0x15ec4fa80ab0ab2 0xa941b481350afa 0x8c609d82651a32)) (q (w 0x5d43f98a4705b5 0xf1a11fc23f0716 0xfa2039c10300e6 0x1cc11f80f903c6) (w 0x27ec09a813b0462 0x1c64152836913ea 0x156413283130c4e 0x54c381857b0afa))))) (q (q (q (q (w 0x1ce05583b91a32 0x17ec1a58d1f1001 0x111c2608649031a 0x1c2c313853d0a76) (w 0x1c0c2ac86670626 0x2ac1dc8d1902a6 0x3e613281350472 0x59410d839b0701)) (q (w 0xb243e48519066e 0x20243c18daf041a 0xdc31380f910ba 0x54c3818313068e) (w 0x1cc05583b91a32 0x13209dc265026a 0x15ec2be86270eb6 0xee468c81530aea))) (q (q (w 0x13613286050156 0x4ec42b817913f5 0xd1c026805701f2 0x15ec055832d04ca) (w 0xf6202bc0731a32 0x34640a985750afa 0x16a402740738772 0x147c2c4817902be)) (q (w 0x1c0c1968347020e 0x27d2027ca8b026a 0x1e8c587804f0b6e 0xd345918801100e) (w 0x1cc09a804d00ae 0x99405583130c4e 0x54c2bd857d0ab2 0x1122026c3b91a32)))) (q (q (q (w 0x15f4026807309f6 0xee468c81530af6 0x15f415b89f4809b 0x13e68c85750af6) (w 0x180405b83a10211 0x13c16c897b1422 0x15f433382650e16 0x2ac1dc8d1902a6)) (q (w 0xc6a027c073009a 0x28442bf86010852 0x98c16c820f142a 0x2ac3858627020e) (w 0x15f42ac866704ca 0x1341dc8d1902a6 0x54a026c073009e 0x15f44fa83b90eb6))) (q (q (w 0x13668c857b009a 0x592027c0d702b9 0x72402bc15d167e 0x2ae1b5822480e7) (w 0x7ec63385d30d75 0xfdc6db80830506 0x30040cd82c31b52 0x111205bc5290e86)) (q (w 0x1cfc67389e10d3e 0x1334231800b00f6 0x1b8c37280b704fe 0x1340ea871f0dc2) (w 0x2de2be836b0cee 0x1d744d1862f1381 0x30ac1ca83970b02 0x89405b824b0c36))))))) (q (q (q (q (q (q (w 0x1b9c37086df06d6 0x19dc4f080150e3e 0x1ec4ba8067088e 0x2442be836507e6) (w 0x1b3413e861e80cf 0x5c2e6859300ce 0x1c7c37184f1088a 0x15f403d89e10016)) (q (w 0xb5456940678cee 0x10d425a839d0d9a 0x1ec4f0897500ce 0x13c42be8677009a) (w 0xc9a033c091016e 0x26fa06bc091016e 0x35c4d189c10cc2 0x164c0a780f301ea))) (q (q (w 0xa64210801b0b9a 0x319c68686bb096a 0x25d423e8cb70506 0x16c4026806707ee) (w 0x1b7c1b284f10122 0x19dc38f86e70dca 0xa0c5e640678afa 0x13342688cbb12ea)) (q (w 0x19a06bc4f10926 0x15f406b84f1079a 0x1aac68640678cee 0x2b4c06bc2d50522) (w 0x3e62788cbb1016 0x1b2c1ce828313c1 0x35c35d410989e2 0xd4c03d82f10212)))) (q (q (q (w 0x3bc37283f7099a 0x2dc0338af71636 0x24433b804d0afa 0x172c41d40679a7a) (w 0x1cb41c88528816f 0x143c2ea81b681af 0x4261da822481df 0x4ee27d810105c1)) (q (w 0xed419083e71779 0x25e43ac8356829f 0x5620a9c091130a 0x11020bcc15309e2) (w 0x2cf407d85cb0372 0x20ea07dc5091a12 0x31c4c38203024a 0xf8432680fb12ee))) (q (q (w 0x13c42b88635122e 0x2614022896f02a6 0x7dc47b81c70122 0xf1412440c782f2) (w 0x338a07dc091130a 0x31c07d897704e2 0x2614022896f025a 0x15c431a89170122)) (q (w 0x71c0fb815309e2 0x2dc59e412582f2 0x31c07d8977024a 0x5e40e381f7025a) (w 0x2444c2804512de 0x13c42b88635122e 0x2de0a9879902a6 0x26a063c6630b2d))))) (q (q (q (q (w 0x41c25e409b8a2a 0x25e40188ce881f7 0x339466a809112e2 0x49405b8970824b) (w 0x2d32092ccf5016f 0x25ec09289850122 0xc8c11240b7816e 0x54e1a28224824b)) (q (w 0x47a0bcca630449 0x45c112411f865a 0x4460888224822f 0x89208ac1150449) (w 0x474112418d8682 0x66e1b38224823b 0x8920dbc31f0449 0x8ac11241b98642))) (q (q (w 0x78e196837683ab 0x8ca106c32d06e1 0xf04112421b865a 0x8c660f82248457) (w 0x89207bc0f70449 0x2a9c112423394ca 0x98e19689a4847f 0x892132ccad0449)) (q (w 0x10c112427d92a6 0x9fe5d882248087 0x892141c32d1b51 0xcb41c442918bd2) (w 0xa9619582248533 0x2ba128c2510449 0x1d2c11240af865a 0xb66196867c856f)))) (q (q (q (w 0x892161c32d0585 0x53c112406580ca 0x10b45678504829f 0xb6e0c38a0c844b) (w 0xb864ff804d13f1 0x1ca2178c3131ad1 0x844198431b8262 0x36e2b880da8423)) (q (w 0xc7e2af84fb1721 0x37d2190c1f7121d 0xc8e29b8571175e 0xe8c02480a10f0d) (w 0x289c19a815b0366 0xcb66a589128657 0xcce6a581130929 0x322c0228d2513d9))) (q (q (w 0xd061b185710a12 0x55e00c823b02ad 0x7ec2f943418682 0x442e585ef09e6) (w 0x5b42b883491a96 0x292c1a085090e2a 0x2ffc17484208683 0x142464587150682)) (q (w 0x55e52581570ae2 0x153c00c83910035 0x3494057811f0aaa 0x8ec28485710dc2) (w 0x1d9c26d855285d3 0x15c40b682af029a 0x127c2e5859882db 0x534210855502fa)))))) (q (q (q (q (q (w 0x5a0bec16d0dc2 0x11642b8855517a6 0xabc2a58b3c855f 0x3494293817d055f) (w 0x55c284857102da 0xba446e417d8476 0x3942aa801b0b96 0x8ec2b8801301ee)) (q (w 0x5f42e88b3c8027 0x8ec15740138026 0x27b45ce851c81ef 0x15c46a5870d01ee) (w 0x197a07bc0130226 0x44c07b816d09e2 0x8ec0ab85090026 0x4e28485710a52))) (q (q (w 0x82207bc44d1835 0x9d419d4113854e 0x270c0d68a1a82af 0xd244dc416d92aa) (w 0x280450d8931141e 0x24741a4852c82fb 0x26aa0d6c03b137e 0x6b60d689a90026)) (q (w 0x6b44aa80b11385 0xd84192417d82fa 0x273c0228a1a835b 0x5f60be80311372) (w 0x1542104c01f05bd 0x8ee0d385d10ae2 0x23bc290842900fd 0x97c45580751516)))) (q (q (q (w 0xb640308d711822 0x1bcc27c8ae105ae 0x6b41b089870476 0x52409c85d10386) (w 0x24c453889b90e2a 0x69c50d89cf12d6 0x1052030c6fb0a2e 0x24f4621880d1046)) (q (w 0xb44d6403b8076 0x5f4030803b00ff 0x97c13d84748077 0x89c22b86f315c2) (w 0x153c2a88425075e 0x8142aa8d9111ba 0x174438a81490ae2 0x24744d1836f1386))) (q (q (w 0x145c030803b1282 0xf7c16282c902fa 0xf2416083d507c6 0x1e7430587ee8077) (w 0x7246968d8100e2 0x273a030c5670df6 0xfd43ac838f19ce 0xd542a482b306b2)) (q (w 0x1c444a086010752 0x19942e8804d139a 0x1c61308b6f1346 0x77c18683c30801) (w 0x5f6332804d139a 0xe5c14c837b00c1 0x1a7c3a388fd1a06 0x27142008ad90402))))) (q (q (q (q (w 0x13b4332894100e2 0x2d045b789a3020e 0x173c2e58c2502fa 0x26fc2b385d1123a) (w 0x98402689cd0026 0xf0c17b825080c3 0x1843ac8941139e 0x309402689cd0cca)) (q (w 0x1b22030c5cf0b96 0x94434f86ad05fa 0xd2c66686d70eae 0x236c40488c109de) (w 0x273c03588b31152 0x25043ac82ad0e3a 0x2712038c3e1025a 0x1344e68655000a))) (q (q (w 0x6f442f417d92e2 0x15c40f28b9f01a6 0x13b44a084570cc6 0x30944b880711346) (w 0x16c42e8891d0b96 0x1bec03085cf02fa 0x273400989bf0ace 0x17446a64061809a)) (q (w 0x20241208b59123a 0x4c4df80a51166 0x9dc48740718ca6 0x5f655b815c81a7) (w 0x1c245598a8b0805 0x1a6c336861c835b 0x1d8c50141bd886a 0x24409b8a0c83bf)))) (q (q (q (w 0x81601881868403 0x47a113caa31431 0x14bc377850d0c7e 0x8ee33684390a4e) (w 0x6f403d8d1d002d 0x1bbc2858263084a 0x18342938b670b56 0x8ee11d866d0872)) (q (w 0x36600b84e101b1 0xadc30684250a4d 0xad212fc4390476 0x8ca06cc0d909d2) (w 0x97a119c2910dde 0x8ec119843901b2 0x10e451840d98cda 0xbd450640d981b2))) (q (q (w 0x3642bb80b48467 0x8ee06c856d040a 0x2d202bc13500ad 0xbd450c425f8d32) (w 0x15b411d8a0d0aee 0x1e2206cc0d90af6 0x15a11dc2390482 0x15e0ed83a701fe)) (q (w 0x1e12131cc710c3d 0x82213bc46d0976 0x43c11242a78eba 0x35c45548a9e821f) (w 0x360068120844b 0x14da090c69f0355 0x22120d5c1210836 0x4840d5801d0836)))))))) (q (q (q (q (q (q (w 0xc4100401d8ae2 0xdb405b401d803a 0x22ea0d5c0d50243 0x66c05b42018b96) (w 0x816102825a8337 0x13e0e9812d009d 0x2d5a156c80d0e8d 0x26aa157c1270262)) (q (w 0xace4d689a90002 0xb0636886dd1649 0xfdc00584450569 0x1cfc2f7869f19a2) (w 0x1c7c37084f1009a 0x9840e286750afa 0x14a40c68742858b 0x1c7c37086e5058a))) (q (q (w 0x281c50281cb0afa 0xf4c0e28675009a 0x716130801d1382 0x19e0e28067016d) (w 0x19c4d5870f0a55 0x19e1dd81df0cea 0x716384810702f9 0x2da0efc06705b5)) (q (w 0x2ac05b41d583aa 0x1d04397882e8157 0xb0c07342c58d9a 0x285c61a872d0baa) (w 0x15644fa8a4b0a12 0x50c4aa894f014a 0x285a073c90701fe 0xd7434c841f0b3e)))) (q (q (q (w 0xb5435b86b901ce 0x249c55988ab0626 0x117c3f98a49199a 0xe5c1de890701fe) (w 0x24ea073c9ad04ea 0x327407b42c38db6 0x20043e940f78bfa 0x175c2ea8a168593)) (q (w 0x27d406c8a1085ab 0x1e1216bc6fb0df2 0x11642848a4b01ae 0xb6642c874281af) (w 0x1b0c36682f70d75 0x23b400088e085b7 0x74449742df91c6 0x5c408881a083a3))) (q (q (w 0x13c43368aca8343 0xc9664985dc85d3 0x31121a0c75f10e9 0x49c09884ab020e) (w 0xac5298281044a 0x195404b8569042e 0x159c0e383aa868b 0x1254423820b110a)) (q (w 0xd2666289ed1496 0xd1443a801d0985 0x21cc2988cc513da 0x32c21a2c0b7107a) (w 0xd14331871108ae 0x19a21a2c427068e 0xd1434c866d04c6 0x15cc0854263884e))))) (q (q (q (q (w 0x1f9418c8052868b 0x1d1424880df0c46 0x17f41378c9d0726 0x372419f883d0c96) (w 0x20245458a3b1102 0x159c45988ab1152 0x109c41c8653014a 0x9046388429082e)) (q (w 0x1084298808510e6 0x14e00988470e02 0x2dc0298cd512cd 0x71c60040538842) (w 0x37e2b1813518be 0x1d444d870506e9 0x15dc41e865501be 0x1c6437b82150c1a))) (q (q (w 0x21a41a38421016e 0x259c04882c681bf 0x1aaa06fc42101be 0x219402984b5068a) (w 0x14e210829304c6 0x1d5210ac5c30841 0x13fc155874500da 0x14842fe84a10692)) (q (w 0x81c105883d088a 0x2a2c51d821512d6 0x2dc32985f11156 0x21cc2b88429082e) (w 0x4c42386fb0ace 0x82e2108531010a 0x13c433c849305b5 0x2140098445096a)))) (q (q (q (w 0x24f210ac4210a62 0x82c02982810272 0x10a42b38215016e 0x1084298808510e6) (w 0x14e41e8013108e 0x14c042ccc512cd 0x15cc14340538842 0x14e2108053040e)) (q (w 0x259a105c76113d9 0x37c49e875906c6 0x14c00e88650842 0x37c1b6810a81bf) (w 0x1084163801d10ca 0x10840298869059e 0x1084042834100a7 0x1d94432408590d2))) (q (q (w 0x21d404889ed0062 0x2502042c08500a6 0x108404280df8ec6 0x78a029c05310ea) (w 0x2ffc43a8097198a 0x14c2ec80b70a62 0x42e0188868810b 0x33141054085810a)) (q (w 0x211c10488691282 0x21d2042c865010a 0xec44b387cd01be 0x21643285af010a) (w 0x21d43af809112cd 0x2164328085003a 0x37e432801d0681 0x22ec029835f0215)))))) (q (q (q (q (q (w 0x125424c849d01be 0x27b206fc865010a 0xc4432410b8ed6 0x10941ad810a8417) (w 0x217c5ff8875010a 0x82c434805301be 0x82e66286188217 0x108c23e84f10681)) (q (w 0x19e466289ed00a6 0x127408580d104c6 0x21940428499092a 0x15c4105887480a7) (w 0x127408580d100a6 0x21424c849510ca 0x82e33c80b680a7 0x14c437802d0a39))) (q (q (w 0x42c0688cc513da 0x127424a849910ca 0xc40334053810a 0x21600c808481a3) (w 0xbd2085c32906fd 0x1cc407742158ebe 0x98e18f820881df 0x1cda137c5d105a9)) (q (w 0xa740bb4207840e 0x16e078805a82ef 0xbc2078c5651689 0x19fc34a42818e12) (w 0xa4e0098816850f 0x432074c0eb01d1 0x19fc44a40eb8e12 0xa7638483b6821b)))) (q (q (q (w 0x30a087c709021d 0x194401140c387de 0x4a637f81288047 0x46a13bc46904ed) (w 0x1d64029411b820e 0xb1e33b80b68557 0x2da167c301016d 0x19bc05b42d58616)) (q (w 0xbc633280b685b7 0x2da17ac365016d 0xc3405b430186c2 0xbde17b80b68617) (w 0x2da13cc279016d 0x1ec05b40838106 0x9ee13d80b680f7 0x2da127c24f016d))) (q (q (w 0x95405b425384a6 0x20604080b684ab 0x97205bc285016d 0x98411a425d84c2) (w 0x86e130821a846b 0x78a142c26106e9 0x98406541e384c2 0x8de13082368197)) (q (w 0x86a07dc70901f5 0x86e30e86210572 0x986105808318dd 0x27b4029809109c5) (w 0x2f62155c2ab00a7 0x267447741f583ea 0xae6278857700ea 0x338423b8885115d))))) (q (q (w 0xae417f893114e2 0x244423988b30f4a 0x15dc5ce84f1144a 0xfec29881a701b2) (w 0x286c07e8a370ac6 0xcda15cc19b141e 0x40e081815f004a 0xe0a06dc4f101b5)) (q (w 0x154217fc10103ae 0x2afa186c55708ce 0x30ca18cc90f00ee 0x1ea40b7848d10d6) (w 0xc7e06e804b0012 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123703179010133),(1,419247152002633912475140212974032112369668),(2,127008962781399),(3,9150409306713055330424),(4,1805979735667294212),(6,100066162565253),(8,119860593524869),(9,15101255893),(11,119860593524871),(13,119860593524883),(14,16980385985),(15,16979255381),(17,35062649252999981638787113),(21,3984960646211910934569),(22,139101174423673),(24,2072663),(26,37782916756040584928862237),(27,1491011),(28,846764701413228677),(29,558512880690389039),(33,139102516387892),(34,123708011634809),(35,1139516819469754525),(38,2040039),(39,3579064697306988404756),(41,80273342496888),(42,7121298999747663904928),(43,37782510927672061018415133),(45,1139537714687377601),(46,5131964671117859730789843736862856),(48,8523409194579947683904),(49,70126220915314025257164935),(50,127008962437172),(51,139104932773974),(53,10330573020586626433041),(56,557138004525320126511270256681),(57,2535519096039289704697158955089940),(59,1116978477548609557),(60,125357211492452),(61,9195020328),(62,7241347654433452077654880526196789),(63,9335061413724557148214),(64,9195003944),(65,9731907624),(66,89619191332988),(67,1013430327178428575),(72,2040001),(74,34563842868409727325137024739859112072),(75,1026874047126208553),(76,762659319474357768217977749508),(77,70126220946839223789994117),(79,107603142224867123278454820),(80,389300641935207681905832873525591345864708),(81,38365811920806453636391324482660539411576364630033),(82,206716307046485),(84,139103523487844),(85,16710533160),(86,1265541735216627734),(87,702644564997996597),(88,139101174349986),(89,11363757354887399415837),(90,16913268857),(91,8560081975006121230376),(92,6862963503626974257287),(93,869299743725289634),(94,123709958062285),(95,1044953874698911880),(96,105565331103798),(97,4989982850318530796942535959953552),(98,15503843504),(99,130857387614374),(101,136351656091689),(102,8265123246852460290144),(103,72240992360238507778736264),(104,16980582614),(105,9150598488138068492316),(106,3800484172986658922518),(107,76472749417889753648914594),(108,1876181),(109,1044962122244219016),(111,7859182250401693991036),(113,7637807818416556556438),(115,5132041432769618221942138903404640),(116,74357276821028091041325203),(117,106691282645704824800583709),(118,626434233721823439258244161556),(119,120410953179295),(120,436895896790540319),(123,7261909806448783873882737955119110),(124,623991905983898525372281159884),(125,56497869158019043935492065869169074208),(126,138555176222816),(129,762655693287208244388328292357),(130,10330573044776553332741),(132,106115556941876),(133,1139516821147476115),(134,32946918338680239438708780),(135,102770058316504831514550277),(136,86321663205428),(137,107598678058756990325628973),(138,117107988783156),(139,86321663090740),(140,35062058781549237465686036),(141,262473514684107295089815380021),(142,117107988668468),(143,702643465285042229),(144,16711688232),(146,12013690932),(148,8458074321168365905515481684746257),(149,983009019246974761539977084959),(155,117660697174102),(156,12953509940),(157,35062243361593707395727377),(158,212945636025492529259076435972),(159,138555109081153),(161,139103255052384),(162,36573843362460719882084390),(165,1139533865390080096),(167,9224241334397867106356),(168,1139514613868953628),(169,846774597487591476),(170,626468995062089370050976153762),(171,139103590424628),(172,123709488234656),(178,11363757332347545362452),(182,8264988089928257372224),(186,11363649245956488470569),(187,8080543201829485658269),(188,56825417196149820548546612),(189,1031448022679167087),(190,287228687696087752733775544340),(191,232751467765222564116929134614),(193,1121519465470361654),(194,74961702787801061547827320),(195,14362288214),(197,1013428127618572433),(198,12684795956),(199,103366958029716177836752903),(204,1139536612759576738),(205,12952436776),(207,56825601668094157741260933),(208,6936696435076882391092),(209,35062649253002180662042665),(211,138552828133500),(213,75262753178149408660168726),(214,126033911292098154500366356),(218,1013428677172764817),(219,12282388532),(220,12550823988),(221,1013428677843869853),(222,15369781453),(224,67102393593621030745907342),(226,26599504248259490523381782),(229,3800484176835083935785),(230,6247608631150426571731195434278962),(232,1116979577060073505),(234,125905154768936),(236,1134993975837974583),(238,126035128822243017080889397),(239,16980295766),(240,10330613578822467092497),(241,136352327180329),(242,1040450275608494213),(243,123153624596567),(245,1013428677374107805),(250,8301827553025110147208),(254,139101979811997),(255,1044961022799651021),(256,74961702855361106359713912),(257,123709756735703),(258,139104865665236),(259,139103590424764),(260,8322211925),(261,1908776),(262,136352328237109),(264,11363464594522804396052),(266,16643792983),(269,70126147164355527891656745),(270,8486529200182671515712),(271,8560302678328783331490),(272,1013430326641549469),(273,139103590424733),(274,36573843362456871457030164),(275,138555109933176),(276,3247018815224130355231),(277,139100905775156),(278,9150598493085333971064),(279,37782178881774034973245469),(280,972894631594532916),(281,136353804124257),(282,1026915284114505769),(283,105565330513961),(285,614090199131996715687700930599),(286,3991983132392807325053001755931206494487461892),(287,139104999710772),(289,4612172453919945277469),(292,4464580486930349867028),(293,138555177050236),(294,136354475212865),(295,100617059360808),(296,139099899183156),(297,127005338427432),(298,127005875298344),(299,138555175993409),(300,1121519466879647809),(301,1139547059529613432),(302,819750800901324841),(303,130307497656441),(304,108864805675048),(305,186922815889437),(306,118211795263540),(308,9150598488138068787264),(310,15503843494),(311,1004420928095117408),(312,139103322153165),(314,139101174472756),(315,71335220521904399581462668),(316,11879637032),(317,15637733416),(318,139102919041076),(319,7859209280796557885492),(320,11363577188362450542621),(321,864795044049289269),(322,136352328237097),(323,4021840609816753848364),(325,15369691349),(326,1008892084881104917),(327,869299194304897169),(328,1044961022799028276),(329,9335097460120071225520),(330,1387177408264028189),(331,15504023757),(332,7084410015748688412725),(333,16711606324),(334,3468402264857574285334),(335,102266259734690),(336,123709488111775),(337,127557107720365),(338,16980074548),(339,5839167553),(341,9798992004),(342,1139540461050249378),(343,1751936542622015492),(344,70126184071352828885745823),(345,7896161326732369723446),(346,1044953874766004359),(347,972894630654926900),(348,9298122889581065666612),(349,135255434215631),(350,16711688244),(351,130302598029444),(352,27808540860927451919990804),(353,11363649267396830896148),(354,76473265998777561921323170),(355,16712015912),(356,1873554073526280223),(358,68628027917570805299246845544043479078),(359,11879686184),(360,125732343802867218601263118),(362,12953460776),(363,123153423442016),(364,76473708648580486564118648),(365,15638241320),(367,9150598488138068394000),(368,116556286443604),(369,10330573027184367345681),(370,10330573027183561941000),(371,103064911087296948547690516),(372,139104194699489),(373,1044962122311065775),(374,138552828133497),(376,15638257704),(377,10330573015088934076424),(378,16711606312),(379,11879702568),(380,19275996696640531701615911960748261396),(383,4464580486930148499464),(384,12953509928),(385,1130522268155822230),(387,129757741850800),(388,13208945173718607781929),(389,11879456808),(390,9076798001593970106518),(394,11363716799951167463444),(396,47192624274219782528588158063958294559),(397,10330573028283878899719),(398,136901412495414),(399,2084273262599085833280589653125799573578344672770696224772),(400,9150598476589773553692),(401,1117016417075724408),(402,9335061430222936572062),(403,138555177050177),(405,1038075614322567142851664483102538892321925097816324424594128961175570),(406,74961370768899893651095672),(407,123159664631894),(408,1387141674136010772),(409,65289853495492370293235846),(412,19275672069133640936976286897315938316),(413,16980418748),(414,436895897662758934),(417,136347294294101),(424,2231322579063310946018978504687638),(425,123709354033357),(430,8486529217774857560160),(441,9335115469570778382486),(444,139103590686896),(446,35062058772539289297477652),(449,4464580486930349850632),(450,138554371768461),(451,1270082716897075218),(454,13023815695588877664261),(462,9298230997419579539653),(470,1391629878520086536),(477,136903559659584),(479,2109620689267213655194331299217428),(481,1139538264174731440),(485,139102919336093),(487,16980402364),(488,10330316304961767612424),(504,31133566480215799031472148),(512,16913006713),(515,136353669718105),(520,56497869158021764166173666021795430420),(526,32039670540121858879045636),(527,15369609392),(542,107598678076772488547999780),(545,10330613577174005055510),(546,1026937276964839556),(551,10330721663565061865480),(559,11363739317949035880468),(560,9335160514364218851516),(561,1035945575865442438),(562,8437739917780722073242583626604582),(573,9113547359708362563741),(583,126039851215756278637076500),(599,487301963811353673864738312059618219671556),(601,56498437090248258125246050279507599380),(610,3247018816873397919775),(618,59487334344221021694586083048166318178),(620,16711852215),(622,184724061036560),(626,8523364153084907806882),(629,972890232742617221),(643,14757800630218742456338),(657,1139528367697477686),(671,3468379745757778149407),(672,76473782525626025237815458),(679,999917878962077846),(682,123709488226454),(697,136904567431383),(710,1040450275608510614),(711,16980123821),(720,869283245211238428),(725,118761551274131),(729,14610298741271156064322),(730,7933050311282644934790),(732,3247018800380589105181),(736,1044962121103048879),(751,1071984270166769830),(754,299616552156256480811582562335),(771,10367493556174091436087),(798,13134545706772720951337),(803,13208364209366676987945),(820,139103590695108),(825,10330613577174005047318),(835,136352327729239),(838,136347764326487),(843,1639378441399271468),(850,1459212463857246217),(852,11437445226701668032534),(855,16712122581),(861,131407076245678),(864,250093207633638145530783834134),(867,1076479072627450006),(873,136904297930785),(898,123709555220625),(907,1387177408263913501),(914,136905708314849),(917,9150598489236304756752),(947,9076811514592278274198),(950,10367466534026235920406),(952,1769950938648330244),(953,1787965337157812228),(954,2150190453584401461496005454520324),(956,1823994134176776196),(960,4464598511229095051300),(961,3547445),(962,981902929958592674),(968,232759326963686727465188900884),(971,1769972931565568044),(972,15101255887),(975,3449113),(977,3514649),(978,3547417),(981,139103792046285),(983,3416349),(985,3514653),(986,3547421),(987,3383583),(988,10330573045876064944135),(989,3514655),(990,1139538264443338916),(994,36876517584271886373928979),(1002,3481897),(1003,8707908164362255843521),(1005,869299742987010207),(1007,1783483730447679532),(1009,1819512527466643500),(1010,1842030525603495980),(1014,58337681351883070110957725),(1016,15385134060406556999730),(1018,138551351017569),(1019,3449141),(1025,3449143),(1028,3547447),(1029,9298230997419579539660),(1030,1139516821281816738),(1032,16979435581),(1034,160950945671151468505186172948),(1047,106115355779234),(1048,2109620692289638961272484285153300),(1051,14610298737421724516418),(1055,1040450275608494216),(1062,3449173),(1064,3514709),(1075,14905446626656480772125),(1082,1008886589873487968),(1085,3481957),(1086,2924825),(1088,3383655),(1090,123709555318944),(1102,139099899183261),(1106,15101313184),(1110,9076843046387410395302),(1116,3416445),(1117,1117012568181407864),(1120,3383679),(1129,127557241798831),(1152,1396146124611772457),(1167,131407076245681),(1181,11363649242107862130708),(1189,557138912105502400724992254016),(1204,1071984268623224977),(1217,8301899612812734611484),(1291,1008926177124515936),(1299,11363649242107862032389),(1304,120411020501188),(1309,3416421),(1314,1387155418501275701),(1315,3383639),(1316,3383607),(1317,14430150861),(1318,26598655675514100539113492),(1319,26599504257267789491077142),(1320,3456759802112509794809503356636015011421011972),(1331,1030041071399455274240758325268),(1333,1720435537103970366),(1335,16980566252),(1341,287230502265566441726428758036),(1342,9150310206077084893214),(1343,2531613),(1348,2548021),(1349,3416405),(1352,19275672131039408277628379748389519372),(1355,999917878961758343),(1358,15101264032),(1361,138555109081185),(1362,968383332164452484),(1369,3416373),(1370,16980222140),(1372,2793781),(1384,123158188204128),(1387,1396163717603188789),(1390,1391646373409366038),(1392,7932955736241568268438),(1397,102762974726248130400378900),(1404,3137847),(1410,1139531116677685405),(1411,1396149973036736550),(1413,123709354016928),(1415,3514711),(1417,102762273731957281459183645),(1426,287229897655069168270947041300),(1431,67102393593621030745907350),(1437,1387155418165714980),(1438,15101313237),(1440,3247009793181334372383),(1445,11437445230550092947487),(1451,1751936540138848260),(1452,170427993604127),(1466,7084252354570109820981),(1468,3481959),(1472,972895731307806868),(1476,130857454641328),(1483,105565935476894),(1486,123709353894045),(1488,9150553435095270719608),(1491,33551491928950896100589612),(1492,1062977070844739758),(1503,138552693170293),(1506,138552693170260),(1508,138550679904310),(1512,136352327770232),(1517,6936718953624775065733),(1519,302092432050332777926875299860),(1522,107598678058758090038738980),(1532,1787965339640979460),(1534,138553498476640),(1536,15101239456),(1537,7932901679850289528979),(1545,10330573044775949426707),(1549,108202698242201285109932073),(1552,9150589481488032718968),(1553,9150553451590092841080),(1554,981897982156210240),(1562,14430150804),(1564,614083549412826601206813065336),(1565,10330573045876870340637),(1567,999917878961578119),(1568,1040453574210543826),(1574,123709353894047),(1578,10330573044776553414661),(1584,107598678076773038438522948),(1590,262472003526792244406432153644),(1594,10920940921525859852293),(1595,127008023158934),(1598,1139547607807819828),(1605,972895731106373767),(1608,16644571233),(1611,421967749342159459622661963987299036446724),(1613,869299194304913553),(1614,13208332683068297371689),(1616,127008492937429),(1618,864791189852258327),(1621,262470492037476332793527459884),(1626,15436906723),(1627,1044953874766020741),(1628,138551350796352),(1629,70126110225840185393381574),(1634,2040023),(1637,69823657410009289765077124),(1638,170427993727007),(1640,71637415128356456358346950),(1642,16711950551),(1647,12544240884268300673029),(1651,16980590821),(1663,9076770979996407218326),(1665,16980476083),(1670,129757943177392),(1671,123709555400911),(1680,1013427025019568262),(1682,118761551708293),(1683,136905708314840),(1684,1013431975909269661),(1689,1121520016569286804),(1695,72241878047170970334658756),(1700,1121531562716569813),(1702,15101313239),(1711,986407079945396372),(1719,139104060186781),(1720,1693419987324829749),(1722,139104999710877),(1725,15237433991633413062711),(1726,1031443076219551892),(1728,36574286156390375056654356),(1731,28413003779760656788652040),(1732,9076770979996205965462),(1733,1022632168259496368033604354070),(1735,1531277205324726301),(1746,1540282755446382614),(1751,1396163717401862197),(1752,1540279456911474719),(1779,1112516666678870180),(1783,16711950496),(1785,15033958525),(1790,129757943013552),(1792,12618577297518587715606),(1797,123709957595281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2676425 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa242f584d7011d 0x12b420e831f0b66 0x1fec4288d8f1626 0x2d5c3b98a450f16) (w 0x1e740b1804b027a 0x37408380eb035a 0x65c53f8a4481d7 0x58c02580eb027a)) (q (w 0x37408381ad0f3a 0xce436e8a908097 0x1c2401280270042 0x21343fb84b28043) (w 0x8402581950f62 0x1c240d6879d02c6 0x16ec3ab4021820e 0x2c1c04c82cb0822))) (q (q (w 0x230442687f71202 0x41c3d687b11492 0xbc4515402587be 0xb5411c8245016e) (w 0x200c013c901160e 0x27343bc886707be 0x1d5a025c20f073e 0x12b407d85b30d66)) (q (w 0x202401340999b1e 0x12c463809910a6 0x41c0b18069041e 0x1de443383df0ee6) (w 0x262013c39f139a 0x1fcc3fd88c110a2 0x12c01383368097 0x1dcc3bc886707be)))) (q (q (q (w 0x262013c709020e 0x20044048a8b1196 0x13409089c68097 0x2c1c1228901004e) (w 0x1d7c189839f0096 0xe641d187df07be 0x2c1c1658756804f 0x214c42488091182)) (q (w 0x1234245858b01f6 0x94013819302de 0x1f7c1ef87a7020e 0x17aa012c3990746) (w 0x1e342d9808f0192 0x129c3a485ea804f 0x1ed44368193004e 0xe1c28f88531516))) (q (q (w 0x1c240b180250daa 0x963d383a3020e 0x1b5416585b30ead 0x2c4c5838a510856) (w 0x292446083371b1e 0x1e743cd8ab31516 0x1f7c3e083df004a 0x4c41898bf9055e)) (q (w 0xe640838709024e 0x2444e440258746 0x33144e04027945e 0x27c2a0404b8122) (w 0x259c63b83031456 0x23e06c8a230ada 0x394019805901bd 0x18f42148b8108fe))))) (q (q (q (q (w 0x85c2b68a37011e 0x289c55c8cde8067 0x9401040598626 0xbe2012c12d03b6) (w 0xb9c28f86dd0db2 0xa7a047c2170e12 0x324204cc2cf05ee 0x173c100409f87f6)) (q (w 0x14a4645832c8193 0x26da06ec5090ada 0x45e240df8602 0xe5c0ba82528003) (w 0x31c32183cf0162 0x2d44e186ad018f 0x1c444aa87610eae 0x31a072c66308ae))) (q (q (w 0x31e33184570e22 0x31c35b86bd0559 0x31e4aa87611386 0x2d43b0802d1385) (w 0x3d461a89f481d7 0x2acc32a893b014a 0x3ee52488a91002 0x56c07f85ab120d)) (q (w 0x53447289f5039e 0x1a403d8083089e 0x1e8c07d820b090a 0x48c4938ccd100e) (w 0x82a093c9ad0626 0x79465b8a1301aa 0x49c0a081470556 0x284409180eb135a)))) (q (q (q (w 0x159c08383be81d7 0x1954214843313ea 0xf4c0e54127842e 0x49c65d41318346) (w 0x28440758cff08fa 0x285c2878c40824f 0x49c27484e104de 0xc4c07d8ccd124e)) (q (w 0x4c450986630e22 0x27d207dca110df2 0x15642b68225020e 0x284c22b80fa824f) (w 0x85c09386f90262 0x21d207dca110caa 0x285a093c265056e 0xfc40c1413189c2))) (q (q (w 0x284209ec04d1426 0x1c342ac813d1a4e 0x28644e1855f1406 0x270c09081070ace) (w 0x286415e85671432 0x270a09ec9c30ace 0xc241054147857a 0x21d20a6c6cd0d92)) (q (w 0x50654b854f0282 0x1e5c3b8811318e9 0x5a40b380f71056 0x306c0d981b100a2) (w 0x1ac43ea8b790f76 0xd4440288071476 0x4b40e48b590592 0x16c4137892707c2)))))) (q (q (q (q (q (w 0x17f45018a1513b2 0x8fa028c2410df2 0x14406b854d0dc2 0x2d41188a4b120e) (w 0x26b4508835d0336 0x15644aa813901b2 0x280c28486271386 0x27d40a38a190ac6)) (q (w 0x357c0664051827a 0x114413f81251806 0x2a5c0a08875024e 0x972066c26512aa) (w 0x9b4062806305a6 0x9d4192819b0936 0x198c65084570ab2 0x280c4e18c770272))) (q (q (w 0x286409e89f50ac6 0x2d40288a13009a 0x158c5018ca104de 0x13450c813d13ea) (w 0x49a089c0511426 0x44c24b843300c6 0x280c63b84570cc6 0x284c0268a190ac6)) (q (w 0x4f44fa855900a2 0xf2c0578c3480a3 0x232c07287231436 0x333440088091566) (w 0x28444d6800d07c2 0x270c0488a1901b2 0x249c65085b118ee 0x3940168bfc81cb)))) (q (q (q (w 0x13a4270826f142e 0x31dc22b8ca101d6 0x4f44fa80d90ab2 0x1444e180911432) (w 0x286401680b481cb 0x21f40ad40eb8122 0x3fc0eb812318c2 0x1b3448386c70d1e)) (q (w 0x21d447285ab0d96 0x10a4034807b0106 0x138423e8485196e 0x15644aa8a170f0a) (w 0xb541058a110e0e 0x3ac4d68a4b01f6 0x39450980d906ba 0x1444e180911432))) (q (q (w 0x3182041c13d13ea 0x1d0c347839700fa 0x28c439684290e7e 0x20c05a807d8e0e) (w 0x284c1ae80eb135a 0x2445088a1901ca 0x1444e1855901b2 0x20e09e89f50a12)) (q (w 0x482072c1350355 0x35f46f3803f0436 0x39450884390ce2 0x1b8c372870f135a) (w 0x4f44fa80510ab2 0x158c50c804d1426 0xfe4e180831406 0x158c50c85591a4d))))) (q (q (q (q (w 0x2844072818281d7 0x134509803f01d6 0x20c50185631432 0x2fa01fc0511386) (w 0x1464aa8a170f0a 0x2862041c259007d 0xfc3b080bf998a 0x158c0418a18807f)) (q (w 0x14a01fc03f1406 0x70c0b881730172 0xe6c18a4053837e 0x2e63ae81e68107) (w 0x2f7c18b8775095d 0x147c349859d0e72 0x220443d8851087a 0x10b43f987f90ff6))) (q (q (w 0x85c41883310856 0x1c0427d85fd0ca2 0x1db43dc40e58412 0x2d2075c1330896) (w 0x72448340fb8062 0x164c49381a51682 0x32089c03f04de 0x66c089830d01de)) (q (w 0x27d4222803d0082 0xc92006c9ad0a1e 0xa7c0068ca104de 0x285c406802d0d42) (w 0x1c4406286b7016a 0x3ec0c3825f06ba 0x12d436589551386 0xb543b0864d0d9a)))) (q (q (q (w 0x2d2006c7611386 0x19545098a1100b6 0xf63b089c30ca6 0x4b40e78a4f0335) (w 0xaac085892707c2 0x15b4040807b13ea 0x98423e848111ca 0xd7435b8457053e)) (q (w 0xb434c86a1135a 0xfc4aa80b50286 0xb5436686cb001a 0x19343b089c3007a) (w 0x1b140738ba8801b 0x19341ae8699040e 0x19a201ec02d05aa 0x20343a040418c02))) (q (q (w 0x2c202dc6bd0d6e 0x255402d85df04a6 0x50c01e84570e5a 0x1d844e1864d016a) (w 0x3427084e9142e 0x284402080b4807b 0xf432986551426 0x284456e80c6807b)) (q (w 0x249c673823f07c2 0x1634620812304de 0x285c0a1850f0e5a 0xb44d684e109d2) (w 0x339c1ae402d816a 0x285c05a872d005a 0xf423884e109d2 0x363b089c3001a))))))) (q (q (q (q (q (q (w 0x22cc4048b4b0335 0xcec508402d8e3a 0x198c230403d8df2 0x284c020c71108ae) (w 0xfc1f0803d005a 0x284a016c2750286 0x1cbc331882f029a 0x5b44aa8741058a)) (q (w 0xf613a873507f6 0x284c2fd87110575 0xf434787810c1e 0x9f41078a1709c2) (w 0x3d41468153156a 0x1cd41fd816d0286 0x22044558a3b04ea 0x16e01f871d1152))) (q (q (w 0x31e39684e90261 0xf2020c2750081 0xf613a8741018e 0x3dc20e86b10599) (w 0x84c1208c9d0c8e 0x10ac216819b0636 0x284c2fe878118c2 0xc450a805b0082)) (q (w 0x1cd41fd816d0286 0x28ec45987a504ea 0x220401e868f1156 0xfc16b871d1152) (w 0x168403a82fe8083 0x1040dc80550336 0x1a843ed8c9b11ca 0x1c744548881007a)))) (q (q (q (w 0x249c4aa803f05ae 0x332020c275005a 0x9bc02089f50ada 0x22a4440803d0d3e) (w 0x50c01f82d70e3a 0x512016c02d124e 0x1f7c05b803b0472 0xe641058bf900d2)) (q (w 0x71c2d08d810706 0x24ec08782d5082a 0x1a643508a110fb6 0x1cd44aa8a1513b2) (w 0x22ac54583130dfa 0x41c4048ccd124e 0x83c52282a9072e 0x35c445987831676))) (q (q (w 0xe5c3a3802d007e 0x35c44598783148a 0x14201dc02d007e 0x32842b68a1300fa) (w 0x239417280690416 0x1f6c137893b1936 0x1a64350869f1422 0x3fc22f83970e8e)) (q (w 0x27d42848047120e 0x1e0c66689270076 0xc4c45988090f4a 0xfc4aa802d1ae2) (w 0x2d403f8143001a 0x54042400d95a2 0x55419d402d801e 0xee0cc86590d32))))) (q (q (q (q (w 0xf617882531159 0x1aea01fc20b1bf9 0x32020c6c905e2 0x6c155400d8ebe) (w 0x1aea008c011002e 0x82c01f86c305ee 0x6e00e89be802f 0x3b2028c66d0f55)) (q (w 0x271c00b8653020e 0x271434f84f10036 0x80c3cc8c2500a2 0x3401881870ae2) (w 0x1846a6405b8ec2 0x1ab416e84d480c3 0x92436488810246 0x4044d182fd1152))) (q (q (w 0x54403881fb014a 0x16c2fe82510456 0x18410e89c7002e 0x2ad434f8051138a) (w 0x6c39a802d184a 0x17443cc82030ec2 0x15c42fc81c71a9a 0x342788031030e)) (q (w 0x61c009800d003a 0x100400bc00d0062 0x26e42f28930805b 0x7dc3f64051945a) (w 0x18600b82ec80b7 0xa02038c0171789 0x5c5e4407d874e 0x1d640ec805080ff)))) (q (q (q (w 0x174c0084051977e 0x2c2c0304085810e 0x21e00684f102b2 0x159c3ac8b411261) (w 0x21c0f881c700e2 0x3400b804500fe 0x16e448840a5805a 0x61c2b187591262)) (q (w 0x11403f80a50026 0x3404381f703e2 0x66c043c02d002e 0xa8402840a5805a) (w 0x1fc038856700c2 0xb40068017008a 0x104c3664045814a 0x115c66880518bf2))) (q (q (w 0x15c40228663000a 0xb4006806109e2 0x4c3ac82b8808b 0x5c0168087008a) (w 0xaaa006c00d0bc6 0x3e00c800f002a 0x13aa00ac12d0ce5 0x2f6c0a940178a92)) (q (w 0x4b41794019822e 0x1161d08b74805b 0x2042948333015d 0x115c63b848300c6) (w 0x3c219856d0a12 0x1c61de828e80c7 0x154008817301c5 0x7a41de8b0503fa)))))) (q (q (q (q (q (w 0x7fc0084055801e 0x1b3436286e90d72 0x308406b8c3880ff 0x2062b68a4b1a4a) (w 0xa2c0088cb501d1 0x2bc08f8d891496 0x1aec5c440878a12 0x2b84127827b04f2)) (q (w 0x2be0b78190814b 0x331450c801313fd 0x10d451140b58ec6 0xbbc25d8815042e) (w 0xe5c2fc88ed033a 0x2ad434f84ed036a 0x24bc0e888bb07ae 0x41c0dd82031a1e))) (q (q (w 0x26401f40b78ae2 0x22ec55a869f0766 0x15c400782031a1e 0x2d43b18a19016e) (w 0xfe662813f198a 0x17e42f984ed0191 0x2de5cb8298816b 0xd62063c3fb03c5)) (q (w 0x8342a180a504aa 0x340c53785cf016a 0x32455a80b70d3e 0x1041e140a58ba2) (w 0x31c05281fb0616 0x13b434f8ab50506 0x173c2e880c9027e 0x15c450c404187f6)))) (q (q (q (w 0x42052ccc50ec6 0x29405e82031a1e 0x1d8c50c803f0082 0x12a020ccc5007f) (w 0x1fa025c0410a62 0x11a03fcce70d32 0x204401140a5801e 0x842011c7070056)) (q (w 0x88c4e6402b874a 0x34942728086816b 0x21e2b68c350a4e 0x12c284871501ba) (w 0x2de02580cb001e 0x3c38a8509010d 0x7a41f68414810f 0x141c0248008818f))) (q (q (w 0x38408181b302c2 0x1e8c3dd85870bce 0x201c0bf87f11566 0x4b41f085fd1002) (w 0x28ac2de81d3199a 0x2c4023803d125e 0xef41e7851713d6 0x1c1c6ba87210dc2)) (q (w 0x24ba004c00f0626 0x244db403d809e 0x14c405a8a230602 0x2650c8041139a) (w 0x339c16d872d00fd 0x273400780b105aa 0x142404040498082 0x62419a407f801e))))) (q (q (q (q (w 0xf84400817f1566 0x3fc1898ccd025a 0x76c03f892f0b7a 0x244878a1901be) (w 0x2dc0248a230e0e 0x26020804b139a 0x3c1de80c70161 0x24bc07880de8093)) (q (w 0x22ea024c2d50092 0xbac15d829f02ee 0x123c21e864d1456 0x23b40f0879d1476) (w 0x26dc38a80bb00e2 0x85c052892f01e2 0xf3c3478a230092 0x163c6b781fd0676))) (q (q (w 0xef40838709080e 0x244ff85a5121e 0x10402589cd1432 0x12c50c8aa3001e) (w 0x17e42d683208013 0x4c2b884f113fe 0x1044e6801d146e 0x260048cd50012)) (q (w 0xe343d2802502b9 0x159407f81db10e2 0x325c0178b3a8083 0x13fc1d18ab31492) (w 0x30842ea80628093 0x24ba031cca105e2 0x243c07f804f00fe 0xf6c1ef80488103)))) (q (q (q (w 0x5f4592879d0f36 0x76c19e815d149a 0x126384831301fe 0xe5c02c82071445) (w 0x27fc0248021004a 0x24298804f0102 0x3fc0ed89eb145e 0xcaa010caa3121e)) (q (w 0x2acc3d187bb02ce 0xf84400880702fe 0x3fc0ed8ccd0b7a 0x24bc09687070626) (w 0x288c4f58a2f00fe 0x101c551804981b2 0x28ac06f890f0042 0x135c47640219432))) (q (q (w 0x13f413085eb1956 0x10a421587510746 0xcf452681c5164a 0x1045118059004a) (w 0x27fc203803b0e12 0x26dc189845700c6 0x28bc00485310602 0x3fc50c81db13d6)) (q (w 0x860078021121e 0x26dc0278049080d 0x2864010892f0602 0x2864551890f01fe) (w 0x9600780470043 0x3d40838c3513fd 0xb64469889c8077 0x3c2ac84070416)))))))) (q (q (q (q (q (q (q (w 0xec012803c8083 0xb5401083bd0082 0x324411380df1432 0x35c2a740219432) (w 0x1b0449781231842 0x15b407f8313009e 0x3c52580d91446 0x2a2c575893a804b)) (q (w 0x28aa01dc7091566 0x30844db8ca10346 0x36451187071846 0x21c4db403d9496) (w 0x102023c12d0083 0x13d441f8a2b01aa 0x56c034807511da 0x326c1f580ca8093))) (q (q (w 0xbec0628a2a809f 0x26dc44e802305b2 0x15b44e680dd077a 0x8e00780d91446) (w 0x32c1f5814900a9 0x2864012804080ab 0x299a012c90f0042 0xe5c36681ad09ea)) (q (w 0x81c33686990332 0x7b402e4041801e 0x29aa027c00f009e 0x104428f81af097e) (w 0x1fec3d98851032a 0x16638480ff0662 0x1e0c43d82c30c29 0x214c42784a50946)))) (q (q (q (w 0x85c3848411106e 0xb4202ec03b0f3a 0x1a5c047826b04ce 0x17424484bf014e) (w 0x1641d1886707c6 0x1de42de85eb09ba 0x4ac60988431126 0x1b427a804f125e)) (q (w 0x7840b188ed00d2 0x21b44628c550886 0x288c10b803b0f3a 0x1cd401289ff0082) (w 0x76c4f58a2f0012 0x8448789cd01fe 0x27c50c8aa31432 0x79451540259432))) (q (q (w 0x13846c480331742 0x26dc16c871508a2 0x29241988ccd072e 0x1e743cd8ab31476) (w 0x288c10b87070a12 0x11c024873501b2 0x76c010803d125e 0x288c2ac890f01fe)) (q (w 0x2864012840701b2 0x27c50c8aa3139a 0x8c55140259432 0x7cc04a80708047) (w 0x1a44db84f5061e 0x7840b1801511da 0x288c0e9803b0f3a 0x2402a8041125e))))) (q (q (q (q (w 0x27fc0838407139a 0x286401080250046 0x27c50c8aa3001e 0xeb40b240159432) (w 0x42010c3a701fe 0x462b885550ece 0x3482011c00f0fb5 0x3c4174025801e)) (q (w 0xee00787848067 0x2ea01ec00f1995 0x3c1284041801e 0x126007821e808f) (w 0x9da027c00f0561 0x3c5524055801e 0x14e007805280b3 0x26202dc00f00b5))) (q (q (w 0x1d41e8400f801e 0x26dc189824280bb 0x4c4ff801d146e 0x5640fb890f0d1e) (w 0x13c416a820b1a1a 0x27341808015139a 0xf8c2e480a080c7 0x2240468287021a)) (q (w 0xac041873d02d6 0x22e43db8195032e 0x1e743cd87af1566 0xe9c07f870302b6) (w 0x2a24354406d8e46 0x1b2038c12d00fa 0x44476812300ea 0x1f5c0ac869b03f2)))) (q (q (q (w 0x13c44f58a2f0012 0x12438a86050392 0x145158071136e 0x4c4ff82a1125e) (w 0x273400e8a3700c6 0x8f2036c66d002a 0x19442fe8ba70052 0x198c02840298c7a)) (q (w 0x1a4c34880291456 0x24391873d0d1e 0x15c438189eb145e 0x28dc48783a709e2) (w 0x5a40b38a23003a 0x22fc0ca81970632 0x1e0c440887b0f66 0x1c5c3f987f90ff6))) (q (q (w 0x7240368a23042e 0x28dc004890f074e 0xa844978063003a 0x4c4ff8107139a) (w 0x7dc1914009802a 0x544e680090053 0xf0c01d82928013 0x26a00ac5710406)) (q (w 0xfc004403b88ae 0xfe11980098096 0x12e004868d1419 0x30a028c0ff00e5) (w 0xc3c019817301c6 0x1a32031c1e907d6 0x28342b089b700ae 0x29455140578012)))))) (q (q (q (q (q (w 0x15e4e68057121e 0x1fcc4528a471c01 0x4d420a8397148a 0x30044ff855f05aa) (w 0x2002036c009141a 0x46c6d785fd03ba 0x27fc27d806d0792 0x283451789eb1802)) (q (w 0x7451b8009136e 0x15c50c8a7d0196 0x15e0d489cd1456 0x22ec02d82a30045) (w 0xb5436580c50d6e 0x8bc48782210196 0x13c460089ff0abe 0x28dc01f8a1914fa))) (q (q (w 0xc4c02b80310cc6 0x27340048a0d136e 0xb8c47640578352 0x288c183806d861e) (w 0x214c34780e50f4a 0x27ac1318035074e 0x41c00e8a37145e 0x24506855f09f6)) (q (w 0x107c46988ba80e3 0xe5c0728a230cda 0x28bc4f5841500b6 0x1a039c009141a) (w 0x11ec03180078072 0x1cc019840d02e6 0x13c4038890f0442 0x157c08383eb0602)))) (q (q (q (w 0x245068c4d13fe 0x1e940368d0c8073 0x98c01a88530d1e 0x157c27d801d146e) (w 0x16a01ac009141a 0x5cc003405b8b82 0x16c0198063081a 0x198c3898035121e)) (q (w 0x31344ff80391456 0x286453e84f10602 0x6a402b83eb007e 0xe9c0284007939a) (w 0x1b3434e8040806b 0x27fa01cc65900b6 0xd44878b9d098a 0x2834003892f025e))) (q (q (w 0x286400e8a370012 0x273406f89cd007e 0x2acc0598a22806b 0x30ec4ff879d01b2) (w 0x24bc0048a0d00e2 0x286400e8a37000e 0xd451589cd007e 0x1cec1f180028083)) (q (w 0xac0418ba70eae 0x1e943c188c9020a 0x16a42ce885d161e 0x1c8c2e3829d1b62) (w 0x13ec0758703025e 0x2e744ff8003820e 0x28ac01a8041121e 0x245068a2f13d6))))) (q (q (q (q (w 0x7451b8007125e 0xae4e6803f1432 0x3fc0e483a70f21 0xe140fa4035825e) (w 0x57c686803900d2 0x217447687a5061e 0x14fc6d289b7039e 0x2e744ff8107098a)) (q (w 0x198c2e38035121e 0x24bc09784f10056 0x28dc0048a0d000e 0x273401f8a19003a) (w 0x24bc1be80de8057 0xe9c07f8703000e 0x157c4ff8b9d121e 0x28dc0048a0d0056))) (q (q (w 0x273401f8a19003a 0xe602e872a806b 0x85c38b87fb0f46 0x288c48780ff006a) (w 0x157c4ff80d9173a 0x7451b802b0ab2 0x24bc097803f1432 0x2450689cd000e)) (q (w 0x1c3ae804a800f 0xae59e825a800f 0x2cba011c02300a5 0x34201ac0330812) (w 0x3f201fc0070012 0x178c004804181a2 0x178c020404b800e 0x1460338a0e8083)))) (q (q (q (w 0x142029c0d1139d 0x241dd40578eba 0x2214042405b800e 0x1c02b805a80c7) (w 0x3444dc40578012 0x14a02dc0070012 0x1c09080070012 0x1b6090800680a7)) (q (w 0x17ca038c0531be6 0x18e48e898300c6 0x325c3d3808b015d 0x75c010806f0ee6) (w 0x1fcc52483a701fe 0xc4c14a87fb0f66 0x236c0f78a9c8043 0x29241a682470042))) (q (q (w 0xf6c1ef85010a06 0x4645ef87f3123a 0x3fc1d3829506fa 0x1c8c4e489bb0e06) (w 0x2be43ab40218626 0x18c2e383e1199a 0x202c2fe86ad0042 0x13c406c8353138a)) (q (w 0x1c3c65289a30e46 0x271c2bc8d490dca 0x1cd4038806d137e 0xb1c02b804d00a6) (w 0x260c6f74021800e 0x268c189822f000e 0x131402b855f0412 0x1b402b855f1346))))))) (q (q (q (q (q (q (w 0x1c17a80710042 0x1c1c0e682568043 0x1abc50886e10dca 0x1d8c4fa857b01b2) (w 0x1c56b88011566 0x14e02b83130042 0x18e67386e90f79 0x8202dc05300b5)) (q (w 0x14c4d6805b0ed2 0x16e3ae802080a7 0x12e02d804b00a5 0x12a029c03f04ad) (w 0x82025c00705ea 0x860258057054e 0x840038091046d 0x12c1b180068097))) (q (q (w 0x1a01fc03f1972 0x12a029c76300a6 0xfa02dc00709b2 0x6c0a5403f8ec6) (w 0x7ac022401b803e 0x1c9448e89c501ca 0x13c400181070afa 0x271c4dd89bf1386)) (q (w 0x840268091004e 0x69c003804b0e1e 0x2402b803f0036 0x2444df400380b6) (w 0x15c00380030abe 0x118a001c05300b6 0xa003c47d056a 0x4dc4e04003801a)))) (q (q (q (w 0x52438a80108013 0x86024891e803f 0x55a01fc0030335 0xb6c03140458006) (w 0x2aa024c00303aa 0xfc4e6404b8006 0x171c303802c80a7 0xc09c402d87c2)) (q (w 0x362a02dc9cd00af 0xb0405640639492 0x114551406d82ba 0x116006809f139a) (w 0xaf43b18c7d139d 0x1163ad80450006 0x54a037c20900a1 0xc0bc40718006))) (q (q (w 0x1f6001811480e7 0x47203fc0030319 0xc0db40818006 0x21600181b88107) (w 0xa6a043c0030455 0xc04b40898006 0x10e00180428117 0xa42046c00318f9)) (q (w 0xc152408f8006 0x11e0018046812b 0x442032c00300c9 0xc0a740978006) (w 0x26e00181088133 0x68204fc003022d 0xc00c40a58006 0x660068a188007))))) (q (q (q (q (w 0x29e022800d017d 0x270a055c0450171 0x29c50180ab0122 0x29e022800d1432) (w 0x15cc024800d146d 0xa12024c75d014e 0xaaa055c3fb0ae6 0x2ac024409f813e)) (q (w 0xc40ef4049814e 0x12406c80608063 0x69c068825a80c3 0x124030875d01b2) (w 0x12400680528093 0xe2029c0a70ae6 0x201c3d1802900ee 0x24bc120812d16b2))) (q (q (w 0x142b882a11456 0x27342b980d913fe 0x15cc00680530092 0x40044005814e) (w 0x252a000c0d90062 0x247447e89830442 0x1b43698a7a8013 0x6f400481010b5a)) (q (w 0x13c42be87250dc6 0x1c0402582410452 0x13ec2af806f026a 0x3644df82691382) (w 0x70402f82aa8013 0x27411680730046 0x264374808f037a 0x105464d8033060a)))) (q (q (q (w 0x382a011c66d0136 0x4ec53d88ed0b62 0x34c018c0770b5a 0x24bc53e804f0046) (w 0xd0c27d855f0452 0x24450689ff026a 0x740d380010cda 0x2401f824101b2)) (q (w 0x12400280450c4e 0x1341344009814e 0x5ec4764023938e 0x1e6c464806b0eae) (w 0x171c6d88d7b161e 0x61201cc13507c2 0xfc01c892f14fa 0x28ac27d855f052e))) (q (q (w 0x1c8c2788091141a 0xb84011801d034e 0x25a2000c00101b2 0x1d5c47686ad09ee) (w 0x2c3c3cd88c900d6 0xf842e38db11af6 0x240004023826a 0x29c0248005008a)) (q (w 0x15cc00689b68003 0x160228001135a 0xacc4dc831d136d 0x406c80050a46) (w 0x3f451b4001808a 0x271c0488a2a800b 0xe605282aa8013 0x82022c00d0499)))))) (q (q (q (q (q (w 0x19417483790cda 0x1140068a370002 0x8600080890eba 0x8406c8205034d) (w 0x8600080890eba 0x84000800d00b5 0x62000c0010112 0x20415540219922)) (q (w 0x25c04f404580fa 0x2864045803e8093 0x860008021001a 0x82027c32f00a1) (w 0x86010804f198a 0x14c4068404f842a 0x1d6c02787f50042 0x1b8403f874280a3))) (q (q (w 0x24402740538d5e 0x2a4512404f80a2 0x67c11a40518002 0x13c0f3802080b7) (w 0x13c00c40219be6 0x3a00cc0210122 0x288a007c015012a 0x64502800d19aa)) (q (w 0x14c402840218002 0x24403c40218042 0x4010800d1446 0x7e05e801e8043) (w 0x3a012c0450049 0x3e2f180050416 0x21c55a80c91a99 0xd1c66a8284808b)))) (q (q (q (w 0x642f18005003a 0x3e00c800d001e 0x162027c08d1399 0x5407980550126) (w 0xbf40c0854500fe 0x1a7c023809506e6 0x80c0088ab5017a 0x4638a80830ae2)) (q (w 0x2e846a680170191 0x17e402281fb0022 0x1466a857109e2 0x174400f40118bc6) (w 0x33542b889b70022 0x34002800f003a 0x2832007c0190bc6 0x178c002800f00ce))) (q (q (w 0x16d2002c00d0032 0x3e620803d187e 0x1e8c02e818b11d9 0x1dc2788b4b100e) (w 0x4b400989ff0052 0x28a008c2a1125e 0x56c2d888ed0f3e 0x1a400784a10e0a)) (q (w 0xec22b80db1976 0xfc00880090cc6 0x16b40e4812d07c2 0xa844878077125e) (w 0x27fc3ae89cd0052 0x64009857109e2 0x45178347006e 0x3e3ae80048013))))) (q (q (q (q (w 0x3354002800d0011 0x15c5e840098032 0x3400489b7000a 0x24404480c08023) (w 0x1600480050022 0x34506800f0775 0xafc0674005800a 0x2c03d822d03f6)) (q (w 0xac6008d0d0d96 0x13c41058271004a 0x96c023804305ee 0xfc4e6813f007e) (w 0x3400285310032 0x9cc3528be48013 0x1f8c41487790432 0xfec142400b8fca))) (q (q (w 0x300400c400f8012 0x10f401780a08023 0x28ec09487bb18c2 0x9045a58465100e) (w 0x198c3478a2b0bfa 0x28bc36586c90c9a 0x4e37f813513d6 0x1e9429480f500b9)) (q (w 0x1d5c2f088cb0a16 0x104c00986ad09a2 0x4d42988021167a 0x171c00e8a370e46) (w 0x243c4db83e1000a 0x15dc2788009173a 0x24bc00881f911da 0x3400789cd0032)))) (q (q (q (w 0x7e44768075005a 0x24bc4db80050022 0x3c4e68b9d121e 0x4600680190012) (w 0x8a412086631455 0x27fc27d855f0046 0x24002892f0022 0x7451b8723136e)) (q (w 0x3400c800f139a 0x3c4e68c4d0023 0xe2009c019001a 0x198c11d800308b6) (w 0xc4412086ad1456 0x23241a5834f0eae 0x369442e8b0f1012 0x7451b8723026a))) (q (q (w 0xe04d801903e2 0x1400185b11a51 0x3c4e689b70012 0x3400989ff0022) (w 0x1c2001c01909e2 0x70200ac00100b6 0x361c2d8803500be 0x5cc00a80f50092)) (q (w 0xcc1828075010a 0x14c464d841505be 0x5604d855f03e2 0x2400a83c90005) (w 0x273400889b7026a 0x4c4ff8019001e 0x243a001c005001a 0x27fc2af80030062))))))))) (q (q (q (q (w 0x28dc37f80110026 0x4d400789cd003a 0x140108019136e 0x15c3434003801a) (w 0xe00680050006 0x14c69940098096 0xc35786e5064e 0x14c4020400d8032)) (q (w 0x3e0018019000a 0x12d41ce891f1a19 0x1e07c8493000e 0x13c433a800f0e6a) (w 0x13400285310afa 0x400680190006 0x31b40c7800a801b 0x1a441ef83db0dba))) (q (q (w 0x31841a7834d0426 0x21dc4048b0f17ca 0x10a444588890fa2 0x1ab469f864700c6) (w 0x202c39186ff0f8a 0x17f43288241026a 0x271c4d183530496 0x24401386e5009e)) (q (w 0x8427886750d5e 0x1c6402680050a62 0x145c00680370012 0x400c80030af2) (w 0x13c433a80068013 0x400c804d0afa 0x2400c85e30036 0x14001800d0a62)))) (w 0x30112 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h36 h59 h63 h64 h92 h100 h110 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4122,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u64 Z1626 64),(R u121 Z2516 121)⟩,⟨⟨(R u100 Z183 100),Z3784,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u92 Z1030 92),(R u100 Z1867 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u12 Z472 12),Z3948,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u120 Z1221 120),(R u57 Z2076 57),(R u57 Z2952 57)⟩,⟨⟨(R Z668 u69 69),Z4028,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u21 Z1461 21),Z2276,Z3337⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z906,Z4143,Z906,Z906⟩,(R u101 (R u65 Z1692 65) 101),(R Z2591 u122 122)⟩,⟨⟨Z305,Z3839,Z305,Z305⟩,Z1076,Z1905,(R u120 Z2794 120)⟩,⟨⟨(R Z507 u76 76),Z3968,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u121 Z1268 121),Z2141,Z3105⟩,⟨⟨(R Z720 u110 110),Z4048,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1513,Z2340,Z3436⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R u65 Z70 65),(R u65 Z70 65)⟩,Z945,Z1757,Z2639⟩,⟨⟨(R Z348 u69 69),Z3880,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1129,(R u37 Z1969 37),(R u120 Z2898 120)⟩,⟨⟨Z551,Z3988,Z551,Z551⟩,(R u92 Z1326 92),(R Z2196 u59 59),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z774,Z4069,Z774,Z774⟩,Z1545,Z2395,Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,(R u65 Z126 65),(R u65 Z126 65)⟩,Z989,Z1811,(R u120 Z2678 120)⟩,⟨⟨(R u1 Z424 1),Z3907,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1180,(R u120 (R u100 Z2043 100) 120),(R u121 Z2935 121)⟩,⟨⟨(R (R u12 Z590 12) u28 28),Z4007,(R (R u12 Z590 12) u28 28),(R (R u12 Z590 12) u28 28)⟩,(R u92 Z1425 92),(R u12 Z2230 12),(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R u12 Z795 12),Z4089,(R u12 Z795 12),(R u12 Z795 12)⟩,(R u63 Z1572 63),(R Z2434 u127 127),Z3522⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3579,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4127,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u92 Z1637 92),Z2551⟩,⟨⟨Z258,Z3791,Z258,Z258⟩,(R u21 Z1046 21),(R u37 Z1873 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z476,Z3953,Z476,Z476⟩,Z1225,(R u121 Z2093 121),(R u57 Z2956 57)⟩,⟨⟨Z681,Z4034,Z681,Z681⟩,(R u85 Z1475 85),(R u37 Z2287 37),Z3359⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z923,Z4149,Z923,Z923⟩,Z1712,Z2598⟩,⟨⟨(R Z323 u5 5),Z3858,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1081 21),(R u37 Z1910 37),Z2799⟩,⟨⟨(R u12 Z516 12),Z3973,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u121 Z1280 121),(R (R Z2166 u110 110) u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z724,Z4054,Z724,Z724⟩,Z1520,Z2346,Z3446⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,(R u1 Z89 1),(R u1 Z89 1)⟩,Z957,Z1782,Z2644⟩,⟨⟨Z366,Z3885,Z366,Z366⟩,(R u21 Z1140 21),(R u101 Z1987 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z557,Z3992,Z557,Z557⟩,(R (R Z1363 u28 28) u59 59),Z2214,(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨(R u12 Z778 12),Z4073,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1553,(R u63 Z2402 63),Z3500⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,Z1005,(R u100 Z1847 100),(R u100 Z2683 100)⟩,⟨⟨(R u65 Z440 65),Z3912,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1190,(R u120 (R u100 Z2049 100) 120),(R u121 Z2939 121)⟩,⟨⟨Z621,Z4013,Z621,Z621⟩,(R u92 Z1433 92),(R u12 Z2242 12),(R u64 Z3280 64)⟩,⟨⟨Z806,Z4093,Z806,Z806⟩,Z1584,(R u64 Z2451 64),Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z4133,Z894,Z894⟩,Z1646,Z2564⟩,⟨⟨Z284,Z3810,Z284,Z284⟩,(R u85 Z1060 85),(R u37 (R Z1888 u5 5) 37),Z2770⟩,⟨⟨Z491,Z3959,Z491,Z491⟩,Z1235,(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨⟨Z692,Z4039,Z692,Z692⟩,(R u85 Z1490 85),(R u101 Z2316 101),Z3388⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z929,Z4157,Z929,Z929⟩,(R Z1735 u36 36),(R Z2615 u59 59)⟩,⟨⟨Z333,Z3863,Z333,Z333⟩,(R u85 Z1103 85),(R u101 Z1932 101),(R u63 Z2824 63)⟩,⟨⟨(R u12 Z520 12),Z3979,(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1309 u28 28),Z2170,(R u121 Z3150 121)⟩,⟨⟨Z747,Z4058,Z747,Z747⟩,Z1533,Z2382,Z3454⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3713,(R u1 Z101 1),(R u1 Z101 1)⟩,Z968,(R u100 Z1796 100),Z2651⟩,⟨⟨Z403,Z3898,Z403,Z403⟩,Z1154,(R u101 Z1998 101),(R u57 Z2918 57)⟩,⟨⟨(R Z562 u76 76),Z3998,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1367 u59 59),Z2219,(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨(R u12 Z783 12),Z4081,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1559,Z2415,Z3508⟩⟩,⟨⟨⟨Z153,Z3764,Z153,Z153⟩,Z1012,(R u100 Z1855 100),(R u100 Z2687 100)⟩,⟨⟨(R u65 Z450 65),Z3940,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1206 u56 56),(R u120 (R u100 Z2054 100) 120),(R u121 Z2943 121)⟩,⟨⟨Z645,Z4019,Z645,Z645⟩,(R u92 (R Z1443 u76 76) 92),(R u100 Z2254 100),Z3319⟩,⟨⟨Z813,Z4100,Z813,Z813⟩,Z1596,(R Z2483 u110 110),Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,Z4138,Z899,Z899⟩,(R u37 (R u1 Z1666 1) 37),Z2583⟩,⟨⟨Z290,Z3823,Z290,Z290⟩,(R u85 Z1065 85),(R u101 Z1894 101),(R u120 Z2790 120)⟩,⟨⟨Z503,Z3964,Z503,Z503⟩,(R u57 Z1248 57),Z2135,Z3052⟩,⟨⟨Z703,Z4043,Z703,Z703⟩,Z1506,(R Z2325 u110 110),Z3427⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,(R u65 Z66 65),(R u65 Z66 65)⟩,Z936,(R u100 Z1752 100),Z2630⟩,⟨⟨Z343,Z3874,Z343,Z343⟩,(R u85 Z1109 85),(R u101 Z1941 101),(R u120 Z2842 120)⟩,⟨⟨Z531,Z3984,Z531,Z531⟩,Z1313,(R Z2191 u59 59),Z3166⟩,⟨⟨Z755,Z4063,Z755,Z755⟩,Z1540,Z2389,Z3463⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,(R u65 Z116 65),(R u65 Z116 65)⟩,Z980,(R u100 Z1800 100),(R u120 Z2674 120)⟩,⟨⟨(R u1 Z408 1),Z3902,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1167 85),Z2026,(R u57 Z2926 57)⟩,⟨⟨(R u12 Z574 12),Z4002,(R u12 Z574 12),(R u12 Z574 12)⟩,Z1393,Z2223,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R u12 Z789 12),Z4085,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1565,(R Z2429 u127 127),Z3515⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3776,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u92 Z1020 92),(R u100 Z1859 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u12 Z462 12),Z3944,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1216,Z2064,(R u57 Z2948 57)⟩,⟨⟨Z656,Z4024,Z656,Z656⟩,Z1447,Z2261,Z3325⟩,⟨⟨Z823,Z4117,Z823,Z823⟩,(R Z1605 u127 127),(R (R Z2487 u110 110) u128 128),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4124,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1627 u28 28),Z2537⟩,⟨⟨(R u100 Z186 100),Z3786,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u92 Z1032 92),(R u100 Z1868 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u12 Z473 12),Z3950,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1222,(R u57 Z2080 57),(R u57 Z2953 57)⟩,⟨⟨(R Z669 u69 69),Z4029,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1462 21),(R u37 Z2278 37),Z3339⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,Z4145,Z908,Z908⟩,(R u101 (R u65 Z1698 65) 101),(R Z2592 u122 122)⟩,⟨⟨Z308,Z3840,Z308,Z308⟩,(R u21 Z1077 21),(R u37 Z1906 37),(R u120 Z2795 120)⟩,⟨⟨Z512,Z3970,Z512,Z512⟩,(R u121 Z1271 121),Z2142,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z721 u110 110),Z4050,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1517,Z2341,Z3437⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R u65 Z71 65),(R u65 Z71 65)⟩,Z946,Z1758,Z2641⟩,⟨⟨(R Z349 u69 69),Z3881,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1130 21),(R u37 Z1970 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z554,Z3989,Z554,Z554⟩,(R u92 Z1328 92),Z2203,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z775,Z4070,Z775,Z775⟩,Z1546,(R u63 Z2399 63),Z3489⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3746,(R u65 Z128 65),(R u65 Z128 65)⟩,Z992,Z1817,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z429,Z3908,Z429,Z429⟩,Z1182,(R u120 Z2045 120),(R u121 Z2936 121)⟩,⟨⟨(R (R u12 Z591 12) u28 28),Z4008,(R (R u12 Z591 12) u28 28),(R (R u12 Z591 12) u28 28)⟩,(R u92 Z1427 92),(R u12 Z2233 12),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R u12 Z796 12),Z4090,(R u12 Z796 12),(R u12 Z796 12)⟩,(R u63 Z1573 63),Z2435,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3598,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4128,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u92 Z1638 92),Z2557⟩,⟨⟨Z261,Z3792,Z261,Z261⟩,(R u21 Z1049 21),(R u37 Z1875 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z477,Z3954,Z477,Z477⟩,(R u120 Z1226 120),(R u121 Z2096 121),(R u121 Z3027 121)⟩,⟨⟨Z684,Z4035,Z684,Z684⟩,(R u85 Z1481 85),(R u37 Z2291 37),Z3372⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z924,Z4151,Z924,Z924⟩,Z1729,Z2604⟩,⟨⟨(R Z326 u5 5),Z3859,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1083 21),(R u37 Z1911 37),Z2804⟩,⟨⟨(R u12 Z517 12),Z3974,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1282,(R Z2167 u122 122),(R u57 Z3124 57)⟩,⟨⟨Z731,Z4055,Z731,Z731⟩,Z1524,Z2347,Z3449⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,(R u1 Z90 1),(R u1 Z90 1)⟩,Z959,Z1785,Z2645⟩,⟨⟨Z375,Z3886,Z375,Z375⟩,(R u21 Z1142 21),(R u101 Z1988 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z558,Z3995,Z558,Z558⟩,(R (R Z1364 u28 28) u59 59),Z2215,(R u64 (R u63 Z3215 63) 64)⟩,⟨⟨Z779,Z4074,Z779,Z779⟩,Z1554,Z2409,Z3501⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3758,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1008,(R u100 Z1849 100),(R u120 Z2684 120)⟩,⟨⟨(R u65 Z441 65),Z3913,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1193,(R u100 Z2050 100),(R u121 Z2940 121)⟩,⟨⟨Z622,Z4014,Z622,Z622⟩,(R u92 Z1435 92),Z2250,(R u64 Z3283 64)⟩,⟨⟨Z807,Z4097,Z807,Z807⟩,Z1585,Z2457,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,Z4134,Z896,Z896⟩,(R u92 Z1649 92),Z2565⟩,⟨⟨Z286,Z3813,Z286,Z286⟩,(R u85 Z1061 85),(R u101 Z1889 101),Z2771⟩,⟨⟨Z492,Z3961,Z492,Z492⟩,(R u57 Z1239 57),(R u121 Z2109 121),(R u121 Z3040 121)⟩,⟨⟨Z693,Z4040,Z693,Z693⟩,(R u85 Z1493 85),(R u101 Z2317 101),Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z930,Z4158,Z930,Z930⟩,(R u100 Z1749 100),(R Z2616 u59 59)⟩,⟨⟨Z334,Z3864,Z334,Z334⟩,(R u85 Z1106 85),(R u101 Z1934 101),(R u63 Z2826 63)⟩,⟨⟨(R u12 Z521 12),Z3981,(R u12 Z521 12),(R u12 Z521 12)⟩,(R Z1310 u28 28),Z2179,(R Z3155 u127 127)⟩,⟨⟨Z749,Z4059,Z749,Z749⟩,Z1536,(R u63 Z2385 63),Z3456⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3715,(R u1 Z102 1),(R u1 Z102 1)⟩,Z969,(R u100 Z1797 100),Z2656⟩,⟨⟨Z404,Z3899,Z404,Z404⟩,(R u85 Z1156 85),(R u101 Z1999 101),(R u57 Z2923 57)⟩,⟨⟨(R Z563 u76 76),Z3999,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u92 Z1372 92),Z2220,(R u63 Z3227 63)⟩,⟨⟨(R u12 Z784 12),Z4082,(R u12 Z784 12),(R u12 Z784 12)⟩,(R u63 Z1560 63),Z2417,Z3509⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3767,(R u12 Z155 12),(R u12 Z155 12)⟩,(R Z1013 u28 28),(R u100 Z1856 100),(R u100 Z2689 100)⟩,⟨⟨Z455,Z3941,Z455,Z455⟩,Z1213,(R u100 Z2055 100),(R u121 Z2944 121)⟩,⟨⟨Z647,Z4020,Z647,Z647⟩,(R u92 (R Z1444 u76 76) 92),Z2255,Z3321⟩,⟨⟨Z817,Z4114,Z817,Z817⟩,(R Z1602 u127 127),(R (R Z2484 u110 110) u128 128),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z901,Z4139,Z901,Z901⟩,(R u37 (R u1 Z1672 1) 37),Z2586⟩,⟨⟨Z291,Z3830,Z291,Z291⟩,(R u85 Z1066 85),(R u101 Z1895 101),(R u120 Z2791 120)⟩,⟨⟨Z504,Z3965,Z504,Z504⟩,(R u57 Z1251 57),Z2138,(R u64 Z3069 64)⟩,⟨⟨Z709,Z4044,Z709,Z709⟩,Z1507,Z2330,Z3432⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R u65 Z67 65),(R u65 Z67 65)⟩,Z941,(R u100 Z1753 100),Z2632⟩,⟨⟨Z344,Z3875,Z344,Z344⟩,(R u85 Z1110 85),(R Z1957 u110 110),(R Z2858 u127 127)⟩,⟨⟨Z532,Z3985,Z532,Z532⟩,(R Z1314 u28 28),(R Z2193 u59 59),(R u64 Z3174 64)⟩,⟨⟨Z763,Z4065,Z763,Z763⟩,Z1541,(R u63 Z2390 63),Z3465⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R u65 Z117 65),(R u65 Z117 65)⟩,Z982,(R u100 Z1801 100),Z2675⟩,⟨⟨(R u1 Z411 1),Z3903,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1168 85),(R (R Z2032 u36 36) u56 56),(R u57 Z2927 57)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4003,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,(R u92 Z1421 92),Z2224,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R u12 Z790 12),Z4086,(R u12 Z790 12),(R u12 Z790 12)⟩,(R u63 Z1566 63),(R Z2431 u127 127),Z3517⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3780,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u92 Z1024 92),(R u100 Z1860 100),(R u100 Z2693 100)⟩,⟨⟨(R u12 Z463 12),Z3945,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u120 Z1217 120),(R u57 Z2067 57),(R u57 Z2949 57)⟩,⟨⟨Z660,Z4025,Z660,Z660⟩,(R u21 Z1449 21),(R u100 Z2263 100),Z3327⟩,⟨⟨(R Z824 u76 76),Z4118,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1606,Z2488,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3577,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4125,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u92 Z1633 92),Z2541⟩,⟨⟨(R Z188 u76 76),Z3787,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1038,(R u100 Z1869 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u12 Z474 12),Z3951,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u120 Z1223 120),(R u57 Z2083 57),(R u57 Z2954 57)⟩,⟨⟨(R Z670 u69 69),Z4031,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1464 21),(R u37 Z2284 37),Z3341⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,Z4146,Z920,Z920⟩,(R u101 (R u65 Z1703 65) 101),(R Z2593 u122 122)⟩,⟨⟨Z309,Z3841,Z309,Z309⟩,(R u21 Z1078 21),(R u37 Z1908 37),Z2796⟩,⟨⟨(R u12 Z513 12),Z3971,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u121 Z1274 121),Z2143,(R u57 Z3111 57)⟩,⟨⟨(R Z722 u110 110),Z4051,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1518,Z2342,Z3439⟩⟩,⟨⟨⟨Z87,Z3696,Z87,Z87⟩,Z954,Z1763,Z2642⟩,⟨⟨(R Z352 u69 69),Z3882,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1131 21),(R u37 Z1972 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z555,Z3990,Z555,Z555⟩,(R Z1339 u122 122),Z2207,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z776,Z4071,Z776,Z776⟩,Z1547,Z2400,Z3496⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3747,(R u65 Z129 65),(R u65 Z129 65)⟩,Z993,(R u100 Z1845 100),(R u120 Z2680 120)⟩,⟨⟨(R u65 Z434 65),Z3909,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1187,Z2046,(R u121 Z2937 121)⟩,⟨⟨Z618,Z4011,Z618,Z618⟩,(R u92 Z1429 92),(R u12 Z2236 12),(R u64 Z3276 64)⟩,⟨⟨Z801,Z4091,Z801,Z801⟩,Z1580,Z2439,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4130,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u92 Z1643 92),Z2562⟩,⟨⟨Z262,Z3793,Z262,Z262⟩,(R u21 Z1057 21),(R u37 Z1879 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z478,Z3955,Z478,Z478⟩,(R u120 Z1227 120),(R u121 Z2100 121),(R u121 Z3028 121)⟩,⟨⟨Z687,Z4036,Z687,Z687⟩,(R u85 Z1487 85),(R u37 Z2296 37),Z3375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z925,Z4152,Z925,Z925⟩,Z1732,Z2610⟩,⟨⟨Z331,Z3861,Z331,Z331⟩,(R u21 Z1085 21),(R u37 Z1912 37),Z2806⟩,⟨⟨(R u12 Z518 12),Z3975,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1288,(R (R Z2168 u110 110) u122 122),(R u121 Z3137 121)⟩,⟨⟨Z734,Z4056,Z734,Z734⟩,Z1529,Z2348,Z3451⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R u1 Z91 1),(R u1 Z91 1)⟩,Z962,(R Z1787 u36 36),Z2647⟩,⟨⟨Z379,Z3896,Z379,Z379⟩,(R u21 Z1143 21),(R u101 Z1995 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z559 u76 76),Z3996,(R Z559 u76 76),(R Z559 u76 76)⟩,(R (R Z1365 u28 28) u59 59),Z2217,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z781,Z4076,Z781,Z781⟩,(R u63 Z1557 63),Z2412,Z3505⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3759,(R u12 Z149 12),(R u12 Z149 12)⟩,(R Z1010 u28 28),(R u100 Z1850 100),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u65 Z443 65),Z3915,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1194,(R u120 Z2051 120),(R u121 Z2941 121)⟩,⟨⟨(R Z642 u5 5),Z4017,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u92 Z1438 92),(R u100 Z2251 100),Z3317⟩,⟨⟨Z811,Z4098,Z811,Z811⟩,Z1587,Z2468,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z4135,Z897,Z897⟩,(R Z1656 u128 128),Z2566⟩,⟨⟨Z287,Z3816,Z287,Z287⟩,(R u85 Z1062 85),(R u101 Z1890 101),(R Z2776 u56 56)⟩,⟨⟨Z495,Z3962,Z495,Z495⟩,(R u57 Z1242 57),Z2112,(R u121 Z3041 121)⟩,⟨⟨Z694,Z4041,Z694,Z694⟩,Z1496,(R u101 Z2320 101),Z3395⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,Z4159,Z932,Z932⟩,(R u100 Z1750 100),(R Z2618 u59 59)⟩,⟨⟨Z335,Z3866,Z335,Z335⟩,(R u85 Z1107 85),(R u101 Z1937 101),(R u120 Z2838 120)⟩,⟨⟨(R u12 Z522 12),Z3982,(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1311 u28 28),Z2181,Z3158⟩,⟨⟨Z751,Z4060,Z751,Z751⟩,Z1538,Z2387,Z3458⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,(R u1 Z103 1),(R u1 Z103 1)⟩,Z971,(R u100 Z1798 100),Z2662⟩,⟨⟨Z405,Z3900,Z405,Z405⟩,(R u85 Z1159 85),Z2009,(R u57 Z2924 57)⟩,⟨⟨(R u12 Z567 12),Z4000,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u92 Z1373 92),Z2221,(R u63 Z3231 63)⟩,⟨⟨Z787,Z4083,Z787,Z787⟩,(R u63 Z1562 63),Z2421,Z3512⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3774,(R u12 Z158 12),(R u12 Z158 12)⟩,(R Z1014 u28 28),(R u100 Z1857 100),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z459,Z3942,Z459,Z459⟩,Z1214,(R u120 (R u100 Z2056 100) 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z648,Z4021,Z648,Z648⟩,(R u92 (R Z1445 u76 76) 92),(R u100 Z2257 100),Z3322⟩,⟨⟨Z818,Z4115,Z818,Z818⟩,(R Z1603 u127 127),(R (R Z2485 u110 110) u128 128),Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3620,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z903,Z4141,Z903,Z903⟩,(R u37 (R u1 Z1677 1) 37),(R Z2588 u122 122)⟩,⟨⟨(R Z296 u69 69),Z3833,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1069 85),(R u101 Z1898 101),(R u120 Z2792 120)⟩,⟨⟨Z505,Z3966,Z505,Z505⟩,Z1256,Z2139,(R (R Z3076 u28 28) u59 59)⟩,⟨⟨Z711,Z4045,Z711,Z711⟩,Z1511,Z2335,Z3433⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R u65 Z68 65),(R u65 Z68 65)⟩,Z943,(R u100 Z1754 100),Z2636⟩,⟨⟨Z345,Z3876,Z345,Z345⟩,(R u85 Z1111 85),Z1958,(R u120 Z2888 120)⟩,⟨⟨Z538,Z3986,Z538,Z538⟩,(R u92 Z1316 92),(R Z2194 u59 59),Z3183⟩,⟨⟨Z771,Z4066,Z771,Z771⟩,Z1542,(R u63 Z2392 63),Z3467⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3724,(R u65 Z118 65),(R u65 Z118 65)⟩,Z983,Z1808,(R u100 Z2676 100)⟩,⟨⟨(R u1 Z417 1),Z3904,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1170 85),(R (R Z2034 u36 36) u56 56),(R u57 Z2928 57)⟩,⟨⟨(R (R u12 Z588 12) u28 28),Z4004,(R (R u12 Z588 12) u28 28),(R (R u12 Z588 12) u28 28)⟩,(R u92 Z1422 92),Z2226,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z793,Z4087,Z793,Z793⟩,Z1570,(R Z2432 u127 127),Z3519⟩⟩,⟨⟨⟨Z179,Z3782,Z179,Z179⟩,(R u92 Z1026 92),(R u100 Z1865 100),Z2700⟩,⟨⟨Z465,Z3946,Z465,Z465⟩,(R u120 Z1218 120),(R u57 Z2070 57),(R u57 Z2950 57)⟩,⟨⟨(R Z665 u69 69),Z4026,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u21 Z1452 21),(R u100 Z2266 100),Z3328⟩,⟨⟨Z830,Z4119,Z830,Z830⟩,Z1609,(R u57 Z2490 57),Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4126,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1635,Z2545⟩,⟨⟨Z247,Z3789,Z247,Z247⟩,(R u21 Z1045 21),(R u100 Z1870 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u12 Z475 12),Z3952,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u120 Z1224 120),Z2086,(R u57 Z2955 57)⟩,⟨⟨Z671,Z4032,Z671,Z671⟩,(R u21 Z1467 21),(R u37 Z2285 37),Z3351⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,Z4148,Z922,Z922⟩,(R u101 (R u65 Z1704 65) 101),Z2594⟩,⟨⟨Z320,Z3854,Z320,Z320⟩,(R u21 Z1080 21),(R u37 Z1909 37),Z2797⟩,⟨⟨(R u12 Z515 12),Z3972,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u121 Z1277 121),(R (R Z2164 u110 110) u122 122),(R u57 Z3112 57)⟩,⟨⟨(R Z723 u110 110),Z4052,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1519,Z2343,Z3445⟩⟩,⟨⟨⟨Z88,Z3703,Z88,Z88⟩,Z956,Z1765,Z2643⟩,⟨⟨Z365,Z3883,Z365,Z365⟩,(R u21 Z1133 21),(R u101 Z1986 101),(R u120 Z2908 120)⟩,⟨⟨Z556,Z3991,Z556,Z556⟩,Z1341,Z2209,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z777,Z4072,Z777,Z777⟩,Z1551,(R u63 Z2401 63),Z3498⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3749,(R u65 Z130 65),(R u65 Z130 65)⟩,Z999,(R u100 Z1846 100),(R u100 Z2681 100)⟩,⟨⟨(R u65 Z437 65),Z3910,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1188,(R u100 Z2048 100),(R u121 Z2938 121)⟩,⟨⟨Z619,Z4012,Z619,Z619⟩,(R u92 Z1431 92),(R u12 Z2239 12),(R u64 Z3277 64)⟩,⟨⟨Z805,Z4092,Z805,Z805⟩,Z1582,(R u64 Z2447 64),Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3603,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z4131,Z883,Z883⟩,(R u92 Z1644 92),Z2563⟩,⟨⟨(R Z270 u5 5),Z3794,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1885 37),Z2753⟩,⟨⟨Z479,Z3958,Z479,Z479⟩,(R u120 Z1228 120),(R u121 Z2102 121),(R u121 Z3029 121)⟩,⟨⟨Z691,Z4037,Z691,Z691⟩,(R u85 Z1488 85),Z2299,Z3384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z927,Z4156,Z927,Z927⟩,(R Z1734 u36 36),Z2613⟩,⟨⟨Z332,Z3862,Z332,Z332⟩,Z1102,(R u37 Z1913 37),(R u63 Z2823 63)⟩,⟨⟨(R u12 Z519 12),Z3978,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1293,(R (R Z2169 u110 110) u122 122),(R u121 Z3138 121)⟩,⟨⟨Z736,Z4057,Z736,Z736⟩,Z1530,Z2353,Z3452⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3712,(R u1 Z92 1),(R u1 Z92 1)⟩,Z967,(R Z1788 u36 36),Z2649⟩,⟨⟨Z402,Z3897,Z402,Z402⟩,(R u21 Z1144 21),(R u101 Z1996 101),(R u57 Z2917 57)⟩,⟨⟨(R Z561 u76 76),Z3997,(R Z561 u76 76),(R Z561 u76 76)⟩,(R (R Z1366 u28 28) u59 59),Z2218,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R u12 Z782 12),Z4077,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1558,Z2413,Z3506⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3763,(R u12 Z152 12),(R u12 Z152 12)⟩,(R Z1011 u28 28),(R u100 Z1854 100),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z449 65),Z3916,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1199,Z2052,(R u121 Z2942 121)⟩,⟨⟨(R Z644 u5 5),Z4018,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u92 (R Z1441 u76 76) 92),Z2252,Z3318⟩,⟨⟨Z812,Z4099,Z812,Z812⟩,Z1591,(R (R Z2482 u110 110) u128 128),Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z4136,Z898,Z898⟩,Z1659,Z2567⟩,⟨⟨Z289,Z3817,Z289,Z289⟩,(R u85 Z1064 85),(R u101 Z1891 101),(R Z2777 u56 56)⟩,⟨⟨Z502,Z3963,Z502,Z502⟩,(R u57 Z1245 57),Z2117,(R Z3050 u127 127)⟩,⟨⟨Z697,Z4042,Z697,Z697⟩,Z1500,(R u101 Z2322 101),Z3408⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,Z4165,Z934,Z934⟩,(R u100 Z1751 100),Z2627⟩,⟨⟨Z336,Z3868,Z336,Z336⟩,(R u85 Z1108 85),(R u101 Z1938 101),(R u120 Z2839 120)⟩,⟨⟨Z528,Z3983,Z528,Z528⟩,(R Z1312 u28 28),Z2188,(R u64 Z3162 64)⟩,⟨⟨Z754,Z4062,Z754,Z754⟩,Z1539,(R u63 Z2388 63),Z3460⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R u1 Z104 1),(R u1 Z104 1)⟩,Z979,(R u100 Z1799 100),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨Z406,Z3901,Z406,Z406⟩,(R u85 Z1166 85),Z2020,(R u57 Z2925 57)⟩,⟨⟨(R u12 Z570 12),Z4001,(R u12 Z570 12),(R u12 Z570 12)⟩,(R u92 Z1375 92),Z2222,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u12 Z788 12),Z4084,(R u12 Z788 12),(R u12 Z788 12)⟩,(R u63 Z1563 63),Z2426,Z3514⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3775,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1015 u28 28),(R u100 Z1858 100),(R u120 Z2691 120)⟩,⟨⟨(R u12 Z460 12),Z3943,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u120 Z1215 120),(R u120 Z2057 120),(R u57 Z2947 57)⟩,⟨⟨Z654,Z4023,Z654,Z654⟩,(R u92 (R Z1446 u76 76) 92),(R u100 Z2260 100),Z3323⟩,⟨⟨Z819,Z4116,Z819,Z819⟩,(R Z1604 u127 127),(R Z2486 u128 128),Z3566⟩⟩⟩,⟨⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨Z904,Z4142,Z904,Z904⟩,(R u37 (R u1 Z1678 1) 37),(R Z2589 u122 122)⟩,⟨⟨(R Z298 u69 69),Z3835,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2793 120)⟩,⟨⟨(R Z506 u76 76),Z3967,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u121 Z1265 121),Z2140,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z718,Z4047,Z718,Z718⟩,Z1512,Z2336,Z3434⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R u65 Z69 65),(R u65 Z69 65)⟩,Z944,Z1755,Z2637⟩,⟨⟨Z346,Z3879,Z346,Z346⟩,(R u85 Z1112 85),(R u37 Z1961 37),(R u120 Z2889 120)⟩,⟨⟨Z550,Z3987,Z550,Z550⟩,(R u92 Z1325 92),(R Z2195 u59 59),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z773,Z4068,Z773,Z773⟩,Z1544,(R u63 Z2394 63),Z3470⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,(R u65 Z125 65),(R u65 Z125 65)⟩,Z985,Z1809,Z2677⟩,⟨⟨(R u1 Z420 1),Z3905,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1171 85),(R u100 Z2042 100),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4006,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,(R u92 Z1424 92),(R u12 Z2227 12),(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R u12 Z794 12),Z4088,(R u12 Z794 12),(R u12 Z794 12)⟩,(R u63 Z1571 63),(R Z2433 u127 127),Z3521⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3783,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u92 Z1029 92),(R u100 Z1866 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u12 Z471 12),Z3947,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1219,(R u57 Z2074 57),(R u57 Z2951 57)⟩,⟨⟨(R Z666 u69 69),Z4027,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u21 Z1458 21),(R Z2272 u76 76),Z3331⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4121,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1620,Z2511,Z3572⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

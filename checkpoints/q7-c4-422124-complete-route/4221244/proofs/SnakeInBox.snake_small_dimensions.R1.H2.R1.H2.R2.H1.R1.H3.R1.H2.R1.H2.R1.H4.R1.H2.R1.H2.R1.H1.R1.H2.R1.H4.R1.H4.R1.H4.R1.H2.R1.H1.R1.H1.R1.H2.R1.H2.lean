import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1884193 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315234853) (lf 14631485651) (lf 3252619)) (node (lf 3025491222364862709779) (lf 1107989974287310998) (lf 12913153249393756454942) (lf 3277119)) (node (lf 10404368998033204142098) (lf 12819292319) (lf 7047274537) (lf 100065222246416)) (node (lf 88521357631641) (lf 647245) (lf 679987) (lf 125355600674856))) (node (node (lf 4764917767) (lf 35737416622121) (lf 9076798002144061571222) (lf 3178773)) (node (lf 17044108140563) (lf 4228358203) (lf 53332690051105) (lf 3244363)) (node (lf 2213753419977885646860) (lf 869299194305118384) (lf 132506789388457) (lf 109961363914776)) (node (lf 123708011454617) (lf 14027432133) (lf 7986798647) (lf 123157516910646))) (node (node (lf 110511187435657) (lf 3691421747) (lf 8255135771) (lf 3326241)) (node (lf 84022336846697872777953286) (lf 35738221977629) (lf 59930162520133) (lf 3211615)) (node (lf 52231030431759) (lf 15302492357) (lf 139104396091597) (lf 125354795368476)) (node (lf 56628540153895) (lf 14027448519) (lf 2072701) (lf 131954818023496))) (node (node (lf 13825605775) (lf 134153036562613) (lf 6241755165) (lf 3260715)) (node (lf 119307280507029) (lf 1564735) (lf 61029808136231) (lf 3244399)) (node (lf 53328528793625) (lf 1646665) (lf 7583965233) (lf 1376296)) (node (lf 101716705222793) (lf 132506252353743) (lf 137455464202430) (lf 101716705222793)))) (node (node (node (lf 1409359877) (lf 3288719399) (lf 5503483924) (lf 3326211)) (node (lf 3556941843) (lf 101717107974313) (lf 15101321431) (lf 3227973)) (node (lf 10604478619) (lf 35738356162593) (lf 7047258153) (lf 123154966773776)) (node (lf 106113677910169) (lf 1695949) (lf 2007251) (lf 100067638165556))) (node (node (lf 40133852209159) (lf 35737416605737) (lf 123709622509721) (lf 3293461)) (node (lf 30238650343447) (lf 4228341787) (lf 123710025212113) (lf 3178833)) (node (lf 121506572230805) (lf 869298094524989600) (lf 1080992019110232232) (lf 126454038577176)) (node (lf 55528357437477) (lf 15906480325) (lf 2023607) (lf 138550679928886))) (node (node (lf 109961364504713) (lf 3691405331) (lf 16846135515) (lf 3260709)) (node (lf 118209782161559) (lf 68723570810925) (lf 486445941139456068) (lf 3318163)) (node (lf 122608365592731) (lf 56630687899719) (lf 62129856897103) (lf 1294366)) (node (lf 10846928735012546469894) (lf 13893165199) (lf 68727731888189) (lf 126458199326806))) (node (node (lf 26940249612297) (lf 1499191) (lf 123709890977949) (lf 3244337)) (node (lf 119309428007061) (lf 35738356211743) (lf 4353927054535982366758) (lf 3162491)) (node (lf 35736342732825) (lf 468418346611163204) (lf 132507192074417) (lf 1638472)) (node (lf 127555161366664) (lf 132505178579089) (lf 1126035162746568894) (lf 127555161366664)))) (node (node (node (lf 2483200005) (lf 4228243495) (lf 531476438915366982) (lf 3227913)) (node (lf 1946329093) (lf 101717107875993) (lf 14967070935) (lf 3162439)) (node (lf 51129237069845) (lf 4362575905) (lf 7047028777) (lf 138548129792016)) (node (lf 123708011454623) (lf 1679437) (lf 137455464251602) (lf 123157382692916))) (node (node (lf 22541666230281) (lf 35737416572945) (lf 123159866687640) (lf 3162395)) (node (lf 47832447000599) (lf 4501284810151336230938) (lf 8302034753247350751392) (lf 3342673)) (node (lf 18144022454295) (lf 4899512325) (lf 62129722662957) (lf 1277980)) (node (lf 55528894341157) (lf 5436465223) (lf 2056315) (lf 125357211287616))) (node (node (lf 9887797121270329483268) (lf 33538661834773) (lf 1810525) (lf 3211559)) (node (lf 18143619768341) (lf 95509714830349899919622172) (lf 130307766132933) (lf 3228003)) (node (lf 8191210140627843072142) (lf 56630687883271) (lf 1648378493358686254) (lf 105563719991326)) (node (lf 1384489) (lf 1712209) (lf 563017030879117372) (lf 131956428636256))) (node (node (lf 2951695242168969052172) (lf 34638307581975) (lf 139103053652125) (lf 3178813)) (node (lf 7969822190145161576596) (lf 11732417495893935570990) (lf 135255501365446) (lf 3309947)) (node (lf 35736342700049) (lf 114912455614661) (lf 1085498367650955440) (lf 1884262)) (node (lf 483373) (lf 132506252353681) (lf 925793) (lf 483373)))) (node (node (node (lf 2617319431) (lf 7449600047) (lf 531476438915268630) (lf 3260685)) (node (lf 99516339658901) (lf 106115288604825) (lf 14967038111) (lf 3293511)) (node (lf 51131384602653) (lf 106115691323553) (lf 132506789404873) (lf 92369177608216)) (node (lf 123705863938193) (lf 6241755205) (lf 974951) (lf 138550545711156))) (node (node (lf 79790579942186610048679940) (lf 106114751733905) (lf 6241869851) (lf 3178785)) (node (lf 30238650327047) (lf 33539064504349) (lf 1013430876934635680) (lf 3277149)) (node (lf 34636696870935) (lf 11953940561512800755716) (lf 13429788193594314162220) (lf 105563585773596)) (node (lf 30239724216359) (lf 7449731143) (lf 1702428837122097210) (lf 117661166649416))) (node (node (lf 25840603766799) (lf 32988906012692) (lf 6510321741) (lf 3326247)) (node (lf 17593863946248) (lf 139101174472885) (lf 134156258156740) (lf 3244397)) (node (lf 35736342749213) (lf 127008023060679) (lf 1974385) (lf 125354929586206)) (node (lf 468400752277372964) (lf 101553901283135817486237712) (lf 1139548161054572732) (lf 138553766936676))) (node (node (lf 1543675923) (lf 531454995955236886) (lf 53332690001999) (lf 3326269)) (node (lf 1269787) (lf 11732412989545260630046) (lf 7047274597) (lf 85771570872336)) (node (lf 87046201075363972919820312) (lf 8560226109437932765320) (lf 1007715) (lf 100066832859176)) (node (lf 4094042157) (lf 745555) (lf 3162371) (lf 4094042157))))) (node (node (node (node (lf 155653) (lf 4094009357) (lf 6241689621) (lf 3260675)) (node (lf 1220629) (lf 135252279746710) (lf 123710025195735) (lf 3326271)) (node (lf 10404369013426501156891) (lf 105565935550622) (lf 7584161893) (lf 105562780467216)) (node (lf 106113677910173) (lf 745549) (lf 549504032302579762) (lf 126455112319016))) (node (node (lf 4765048839) (lf 26941189333009) (lf 9076798002144061472918) (lf 3195157)) (node (lf 30238247673875) (lf 4094124083) (lf 6510338081) (lf 3260747)) (node (lf 3394471143134332141580) (lf 869299194305118368) (lf 128108474212521) (lf 117657945423896)) (node (lf 123708011454609) (lf 14832771277) (lf 7986667575) (lf 125356540198966))) (node (node (lf 110512261177481) (lf 3959857203) (lf 4501428942933745877018) (lf 3178789)) (node (lf 84023517438318590189256710) (lf 68723839311925) (lf 59930162520101) (lf 3244383)) (node (lf 2287540397372235497486) (lf 1630279) (lf 139104127590605) (lf 126454307012636)) (node (lf 56627600613383) (lf 16040730831) (lf 8389615709) (lf 138551887888456))) (node (node (lf 13825720463) (lf 1098981675520925844) (lf 8389369885) (lf 3309867)) (node (lf 119307817394327) (lf 35738356244535) (lf 4353927054535982596166) (lf 3285391)) (node (lf 35736342749201) (lf 44535120453701) (lf 4169459615997977296944) (lf 1474612)) (node (lf 128105521225897) (lf 123709085556937) (lf 137455464071358) (lf 128105521225897)))) (node (node (node (lf 4630585349) (lf 4228259887) (lf 6174572564) (lf 3350935)) (node (lf 1946361877) (lf 101717107974297) (lf 123710025162911) (lf 3260741)) (node (lf 14631010459) (lf 4362592289) (lf 57731139051561) (lf 125353990062096)) (node (lf 123705863954585) (lf 1794253) (lf 2056439) (lf 105565196386356))) (node (node (lf 40134925950983) (lf 26941055115281) (lf 119311441666201) (lf 3227927)) (node (lf 47830836387863) (lf 8254906427) (lf 123709890961569) (lf 3211601)) (node (lf 6936696433977169445004) (lf 1613893) (lf 1080992018976014504) (lf 131951596797976)) (node (lf 29139809902597) (lf 14832738445) (lf 16577781975) (lf 109964048269376))) (node (node (lf 109962438312073) (lf 3959840787) (lf 14967070931) (lf 3309861)) (node (lf 118209782210711) (lf 68723570810909) (lf 486445941139456036) (lf 3342687)) (node (lf 7010483411371519295630) (lf 47833655336967) (lf 62129856897071) (lf 92369580261406)) (node (lf 10847144907794660253702) (lf 16040845519) (lf 8389501021) (lf 131955757547606))) (node (node (lf 44533509529617) (lf 34638307680295) (lf 139103322218701) (lf 3260721)) (node (lf 119309428007049) (lf 35738356146207) (lf 1108016365787996358) (lf 3187075)) (node (lf 53328528777241) (lf 468414498119122952) (lf 132507057856721) (lf 1753174)) (node (lf 127555698237576) (lf 132506252353737) (lf 1024113) (lf 127555698237576)))) (node (node (node (lf 4630683653) (lf 3154436111) (lf 423386199232135190) (lf 3326217)) (node (lf 3557007381) (lf 106115288703145) (lf 14967070879) (lf 3211591)) (node (lf 51131384569883) (lf 4362477601) (lf 132506789404901) (lf 85772107743256)) (node (lf 106113677893785) (lf 5436448837) (lf 16980549861) (lf 125356405981236))) (node (node (lf 40133852274697) (lf 62126769446953) (lf 119311374549144) (lf 3244315)) (node (lf 30238650327059) (lf 1548349) (lf 1013431976714764448) (lf 3178845)) (node (lf 52229017165847) (lf 6778626117) (lf 68726792429645) (lf 92369446043676)) (node (lf 55528894275589) (lf 6376005711) (lf 8389615707) (lf 126456722931776))) (node (node (lf 9887797121271134789636) (lf 29140480991253) (lf 6510321755) (lf 3227943)) (node (lf 13745439023113) (lf 95509714816837451367415836) (lf 134156258181349) (lf 3309923)) (node (lf 1318945) (lf 12027664488512367419398) (lf 16175194343) (lf 109961766567966)) (node (lf 26940786663461) (lf 53331750412361) (lf 139104127525053) (lf 138553498501216))) (node (node (lf 2951695242168969035784) (lf 279253416822489110) (lf 1135028616763637916) (lf 3244349)) (node (lf 7969822186296669536392) (lf 11732417495893935570974) (lf 135255904018630) (lf 3342715)) (node (lf 53328528744465) (lf 128107132035271) (lf 1085497268139327664) (lf 1966192)) (node (lf 483375) (lf 8855378520966094717072) (lf 925761) (lf 483375)))) (node (node (node (lf 4764803079) (lf 7449468943) (lf 122609976631447) (lf 3211535)) (node (lf 10470228117) (lf 833265998702641304) (lf 8265145767599913156766) (lf 3342663)) (node (lf 33537050976269) (lf 106115557171361) (lf 132506789404841) (lf 98966247473176)) (node (lf 123708011454621) (lf 7315497029) (lf 974935) (lf 105565330604086))) (node (node (lf 79791760533807327459983364) (lf 132504104607913) (lf 6376087635) (lf 3211553)) (node (lf 47830836371463) (lf 68723570860085) (lf 6913040483) (lf 3293533)) (node (lf 34636696838159) (lf 125907840344261) (lf 13429788191944442740780) (lf 109961632350236)) (node (lf 25841275035655) (lf 5302181903) (lf 2072827) (lf 123158724870216))) (node (node (lf 25840603750407) (lf 29140413874196) (lf 8389402717) (lf 3162411)) (node (lf 17593863929864) (lf 139101174472861) (lf 1892455) (lf 3309933)) (node (lf 53328528793629) (lf 127008023109831) (lf 7584210993) (lf 126454441230366)) (node (lf 468396903785332744) (lf 101553901350691461298487312) (lf 1139548160517701820) (lf 131956831289446))) (node (node (lf 3422724115) (lf 531458844581478422) (lf 53332690001951) (lf 3162431)) (node (lf 17044376608787) (lf 106115691372703) (lf 57731273498665) (lf 86871082516496)) (node (lf 87046201075363972919820304) (lf 8560262138234951729288) (lf 1007667) (lf 105564391079976)) (node (lf 7315267629) (lf 679955) (lf 3187075) (lf 7315267629))))) (node (node (node (node (lf 155655) (lf 7315365933) (lf 6174687300) (lf 3293443)) (node (lf 1677893651) (lf 135252682399894) (lf 15101321435) (lf 3350935)) (node (lf 10404369013426366930962) (lf 1581121) (lf 62129454227497) (lf 109960827043856)) (node (lf 123705863954589) (lf 745551) (lf 2023669) (lf 131952670539816))) (node (node (lf 1122313) (lf 62125695688745) (lf 9076798001593970114710) (lf 3227925)) (node (lf 47830433718291) (lf 8254890043) (lf 6510321697) (lf 3293515)) (node (lf 103914654638235) (lf 869299194305052832) (lf 132506789159081) (lf 123155503644696)) (node (lf 7084274890716363292816) (lf 15906513101) (lf 2023655) (lf 126456051843126))) (node (node (lf 110512261243017) (lf 3557187603) (lf 14967087323) (lf 3195173)) (node (lf 100615985504407) (lf 35738221912093) (lf 55531981545509) (lf 3277151)) (node (lf 3468267126628559306766) (lf 47834058006599) (lf 131957302001868) (lf 131951865233436)) (node (lf 56628540203047) (lf 14966972615) (lf 8389615677) (lf 123159664394326))) (node (node (lf 1187857) (lf 134152768102548) (lf 105181121531399715726917660) (lf 3326251)) (node (lf 101715631349909) (lf 35738356244511) (lf 4353927054535982596134) (lf 3342703)) (node (lf 53328528793617) (lf 40136939708425) (lf 132507192107217) (lf 1490998)) (node (lf 101166882300040) (lf 132505178579145) (lf 137454927200446) (lf 101166882300040)))) (node (node (node (lf 1409392645) (lf 3288719375) (lf 1761367) (lf 3178761)) (node (lf 1677893637) (lf 106115288719529) (lf 15101321423) (lf 3293509)) (node (lf 1286173) (lf 35738221944865) (lf 7584161865) (lf 126453501706256)) (node (lf 106113677910161) (lf 1794255) (lf 2023635) (lf 109963242962996))) (node (node (lf 22541666164741) (lf 62125695672361) (lf 123709622395033) (lf 3277079)) (node (lf 30238247673863) (lf 3959840795) (lf 123709890896033) (lf 3244369)) (node (lf 8117414157133615890572) (lf 5167980613) (lf 1941613) (lf 138548666662936)) (node (lf 55528894308389) (lf 15906480269) (lf 16577781943) (lf 117660629778496))) (node (node (lf 1155085) (lf 11289668611578937106450) (lf 14698569883) (lf 3326245)) (node (lf 117658348617879) (lf 68723570745373) (lf 468429893160960036) (lf 3162467)) (node (lf 8191075032088930599054) (lf 56629748359175) (lf 1648379043718676558) (lf 98966650126366)) (node (lf 10847144912192706764806) (lf 14966972559) (lf 8389369917) (lf 125359358771296))) (node (node (lf 2951623176328392572936) (lf 34638307680279) (lf 123709890863261) (lf 3277107)) (node (lf 6789122479188201341064) (lf 34638576148511) (lf 135255904026855) (lf 3219847)) (node (lf 35736342732817) (lf 468418346611163144) (lf 132507057660081) (lf 1835104)) (node (lf 1044936280432255112) (lf 123709085524113) (lf 1024097) (lf 1044936280432255112)))) (node (node (node (lf 4630814725) (lf 7449468967) (lf 531476438915366934) (lf 3178765)) (node (lf 3556941829) (lf 106115288703129) (lf 14967038159) (lf 3227975)) (node (lf 33537319477269) (lf 292768064666468384) (lf 128108608659657) (lf 86871619387416)) (node (lf 123705863938201) (lf 6241787981) (lf 16980549813) (lf 126455917625396))) (node (node (lf 40134926016521) (lf 62125695639569) (lf 6376104027) (lf 3277083)) (node (lf 47830836371475) (lf 35738222026805) (lf 1013431976714698912) (lf 3195229)) (node (lf 52231030448159) (lf 5167947781) (lf 68726792429613) (lf 98966515908636)) (node (lf 10773348923201055662084) (lf 7449747535) (lf 8389615675) (lf 131954281152576))) (node (node (lf 13691388045) (lf 33538661720085) (lf 8389369947) (lf 3260711)) (node (lf 17593863946260) (lf 95509714830349899516968988) (lf 129757943210180) (lf 3342691)) (node (lf 18144022470681) (lf 12027736546106405347334) (lf 16175194319) (lf 117658348077086)) (node (lf 22542605918217) (lf 53331750363153) (lf 1139548161054703836) (lf 126459138850916))) (node (node (lf 7674638256168252850312) (lf 531458844581576742) (lf 1826911) (lf 3277117)) (node (lf 7969822190145161576584) (lf 11732417495893935505438) (lf 1908841) (lf 3342721)) (node (lf 53330676293657) (lf 8560262142083443769540) (lf 974931) (lf 2064508)) (node (lf 163831125229612) (lf 1728595) (lf 794689) (lf 163831125229612)))) (node (node (node (lf 4764852231) (lf 4058562945784431820814) (lf 9076798002144061571270) (lf 3244303)) (node (lf 12080873621) (lf 864792845495894168) (lf 1843297) (lf 3162443)) (node (lf 51129237020685) (lf 106115288670369) (lf 128108608430249) (lf 100065759117336)) (node (lf 106113677861009) (lf 5167947789) (lf 974903) (lf 109963377180726))) (node (node (lf 79791760605864921497911300) (lf 132504104607889) (lf 8255168603) (lf 3244321)) (node (lf 47832447049751) (lf 68723570860061) (lf 194620404039779) (lf 3342685)) (node (lf 52228882882575) (lf 13691846853) (lf 139104396091621) (lf 117658213859356)) (node (lf 56628003282983) (lf 7449862223) (lf 16980599003) (lf 125357748158536))) (node (node (lf 9961593105863934074886) (lf 32988905898004) (lf 6510321693) (lf 3195179)) (node (lf 88520954929301) (lf 139100905971869) (lf 61029808365639) (lf 3342701)) (node (lf 18144022437905) (lf 117661570236615) (lf 7584194609) (lf 131951999451166)) (node (lf 468400752277372936) (lf 123709085573321) (lf 1139544861982818492) (lf 138553901154406))) (node (node (lf 1812127763) (lf 104465954168982) (lf 52232909938719) (lf 3211583)) (node (lf 32437673631771) (lf 12953575607) (lf 7584161895) (lf 1179664)) (node (lf 87046201075363972919787536) (lf 8560262142083443769480) (lf 811091) (lf 109962437656616)) (node (lf 4094009381) (lf 5839151123) (lf 3195139) (lf 4094009381))))) (node (node (node (node (lf 141838207991812) (lf 3984766962290204639244) (lf 6174687252) (lf 3318163)) (node (lf 1946329107) (lf 106115288719541) (lf 123710025162959) (lf 3178821)) (node (lf 10404369013426501148690) (lf 35738356260897) (lf 7047258185) (lf 117657408552976)) (node (lf 88521357598865) (lf 181425459019852) (lf 2056437) (lf 138549740404776))) (node (node (lf 22541666164743) (lf 35737416622097) (lf 123709622509769) (lf 3277077)) (node (lf 17044108140551) (lf 4228341811) (lf 436900847076114464) (lf 3342667)) (node (lf 103914386186389) (lf 869299194036617376) (lf 1080992019110461608) (lf 125354526933016)) (node (lf 29140078370853) (lf 14832738501) (lf 2023639) (lf 131953610063926))) (node (node (lf 92369178460297) (lf 3959873587) (lf 14832853203) (lf 3227941)) (node (lf 118208171548823) (lf 33538661785629) (lf 59930162274341) (lf 3293535)) (node (lf 88521357615255) (lf 56630151028807) (lf 1957999) (lf 138548935098396)) (node (lf 56628540137479) (lf 16040714439) (lf 68727732019293) (lf 125358687682646))) (node (node (lf 44531361898505) (lf 134153036538004) (lf 139103322218715) (lf 3178801)) (node (lf 119307280490633) (lf 35738356211759) (lf 4353900032388126785574) (lf 3252619)) (node (lf 18143888220177) (lf 44535120453641) (lf 132507192107185) (lf 1572928)) (node (lf 127555698294953) (lf 132506252353741) (lf 135255903944894) (lf 127555698294953)))) (node (node (node (lf 4630618117) (lf 7449485359) (lf 52232641372183) (lf 3211529)) (node (lf 3556974613) (lf 106115288719513) (lf 15101321375) (lf 3342661)) (node (lf 33537051025429) (lf 4362575921) (lf 7584161833) (lf 131951059927056)) (node (lf 123705863954577) (lf 14631420108) (lf 2056403) (lf 117659824472116))) (node (node (lf 40133852209157) (lf 35737416605713) (lf 123159866687688) (lf 3293463)) (node (lf 47830433718279) (lf 8254873627) (lf 1013431976714764496) (lf 3293521)) (node (lf 1302559) (lf 6778593349) (lf 68727060930661) (lf 86871887822876)) (node (lf 55528088969221) (lf 1695823) (lf 16577650871) (lf 123158187999296))) (node (node (lf 24740957921293) (lf 1482805) (lf 9224371956933029675162) (lf 3162407)) (node (lf 1253401) (lf 95507501207548606221221916) (lf 486445941139210276) (lf 3195235)) (node (lf 8191210140627843104918) (lf 56630687948871) (lf 1648379043718479918) (lf 100066161770526)) (node (lf 10847144912193109417990) (lf 16040714383) (lf 68726792364093) (lf 126458870415456))) (node (node (lf 2951695233922430500872) (lf 30239992635415) (lf 139103322218653) (lf 3309875)) (node (lf 7969714099905612644488) (lf 34638307647519) (lf 130857454854342) (lf 3277179)) (node (lf 53328528777233) (lf 468418346611146760) (lf 1085498367919390896) (lf 1867876)) (node (lf 385069) (lf 132505178546321) (lf 1024065) (lf 385069)))) (node (node (node (lf 1543577607) (lf 4228243471) (lf 531472590289027094) (lf 3244301)) (node (lf 83417800140907063963435012) (lf 101716973658265) (lf 122609976598687) (lf 3260743)) (node (lf 51129505521685) (lf 106115691421881) (lf 128108608659625) (lf 1245208)) (node (lf 106113677893777) (lf 7315529805) (lf 16443547829) (lf 131953475846196))) (node (node (lf 40134926082057) (lf 91882494649641645491191824) (lf 8255152219) (lf 3326235)) (node (lf 47832446984211) (lf 35738222026781) (lf 1013431976446263456) (lf 3244381)) (node (lf 17044242358287) (lf 6778560517) (lf 13429734148748914294828) (lf 100066027552796)) (node (lf 10773348927599370608644) (lf 6375989319) (lf 8255135803) (lf 138551351017536))) (node (node (lf 13691486349) (lf 32988906012708) (lf 6241869853) (lf 3309863)) (node (lf 13745371906056) (lf 106115557138589) (lf 134155989721284) (lf 3178861)) (node (lf 18144022470673) (lf 118211393167559) (lf 131957436235982) (lf 123155906297886)) (node (lf 26940786647049) (lf 101553901350691461298487368) (lf 1139548161054703804) (lf 131956697071716))) (node (node (lf 7674638256168252833928) (lf 531458844581576726) (lf 53332690034775) (lf 3309885)) (node (lf 7969822190145161560200) (lf 11732417495893667069982) (lf 62129454243941) (lf 83572547584016)) (node (lf 87045020344130017658339344) (lf 7969930299079227113608) (lf 974899) (lf 98967321215016)) (node (lf 3288703013) (lf 712787) (lf 1729450434148171840) (lf 3288703013)))) (node (node (node (lf 2617434119) (lf 1450033) (lf 8191327264458147414166) (lf 3326223)) (node (lf 1237015) (lf 864792845361676440) (lf 6510338141) (lf 3195211)) (node (lf 51131384569877) (lf 7121298999747529801888) (lf 132506789388489) (lf 105563317338136)) (node (lf 123705863905425) (lf 7315628109) (lf 7986798679) (lf 117659958689846))) (node (node (lf 92919001391241) (lf 131953274978448) (lf 6376087579) (lf 3293473)) (node (lf 47832446984199) (lf 35738221977645) (lf 1876069) (lf 3162463)) (node (lf 52231030431767) (lf 15302459589) (lf 132507057823949) (lf 123155772080156)) (node (lf 30239321546759) (lf 6375989263) (lf 2056411) (lf 126457259802696))) (node (node (lf 9961593105864873598982) (lf 103366442524820) (lf 8389369933) (lf 3244331)) (node (lf 101715094462613) (lf 138551351550108) (lf 56631493189671) (lf 3211631)) (node (lf 35736342749209) (lf 126457663258823) (lf 62129722499121) (lf 138549069316126)) (node (lf 468400752277356552) (lf 132505178595529) (lf 137455464202462) (lf 138554572243056))) (node (node (lf 3422740499) (lf 135252682408119) (lf 52232641437727) (lf 3244351)) (node (lf 50029859676187) (lf 12953575583) (lf 7047274569) (lf 98965710602256)) (node (lf 87046201075363972785569808) (lf 8560262142083443753096) (lf 811059) (lf 123156577386536)) (node (lf 3020201997) (lf 14698602707) (lf 3227907) (lf 3020201997))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10423f0c3490821 0x126a3f1c34f08f2 0x112e22582850836 0x104a24dc3f70829) (w 0x176a209c4190aea 0x96220cc5dd0b0e 0x176e1208575811e 0xb5c2eec29504c5)) (q (w 0x169c24a841c8fcb 0x1fa604780d48fcf 0xc0a3f5c0b101a9 0x1fb62ef85e50b52) (w 0x1fbe2c6858f0bbd 0x1fc62bb85810829 0x2f43f9c24104ed 0x1fde2dd85d48feb))) (q (q (w 0x10823fcc3f7080d 0x1ff606387fb8b4e 0x107e20f858d0845 0x1952211c48706ae) (w 0x6443af46558dc6 0x3d23ffc7d30f6e 0xa543bd48018316 0x12ec2714803852e)) (q (w 0x201e2dd85d8900b 0x20260d081890ead 0x52a405c3eb095d 0x1654403480d85fe) (w 0x12ca408c2d9101f 0x154c2f04813891e 0x1d742d685bb05fa 0x20563a7875b0ebe)))) (q (q (q (w 0x133240bc30104f9 0x148c3d848198afa 0x1e6a40dc77b0f56 0x1de240ec77b0522) (w 0x207640e828f0532 0x1c7438c828d0e3d 0xd642784719903a 0x11041578106903f)) (q (w 0x20860f981068883 0x2032411c8170f35 0x10b43d7480d8312 0x10b43ab48258f56) (w 0x16ec2eb48278ea6 0x52e0c0814a9053 0x20ae10b821304e9 0x12e2416c23b0651))) (q (q (w 0x10b439f482f87d6 0x90412d48318e76 0x20d624c841e9067 0x1dda303c6070c5d) (w 0x18be401878b0532 0xe1c33186c90d49 0xb642ec483783ea 0xbfc19348398b2a)) (q (w 0x182c332483b8312 0x16a4140466583ea 0x20fe17f8150907b 0x1332420c2fd0645) (w 0x16542ec48438afe 0x12643fe484585ba 0x18ae373862a8ffb 0x211e3bb82910f11))))) (q (q (q (q (w 0x211c14b828b0ef1 0x1ccc1488736908f 0xdec1d0837c9093 0x11c42a084189097) (w 0x213e2dd8844909b 0x1e2a428c2dd04c5 0x1eb2429c7910342 0x1eba3e2c7c50342)) (q (w 0x1d5a42ac1950326 0x10620c0c1950302 0x16f422748578a5a 0x216e23584ae90b3) (w 0x102242ec5a90505 0x198c0fa485f8b02 0x62c24784b68cc7 0x218e237884490c3))) (q (q (w 0xf1422283a7071d 0x1caa1e2c4b70972 0x8ec19344458be6 0x644247883e90cb) (w 0x1dac0638748907f 0x1d942d7828290cf 0x21462ca885090d3 0x7b6292823b03d9)) (q (w 0x21ae0c982db0651 0x177a436c04101dd 0x1b9c2ff486f8b76 0x21ce003865f10e3) (w 0xe1c00388710d41 0x21d637386a090e3 0x9d243bc54309a5 0x182c30448798482)))) (q (q (q (w 0x10142be84c88c13 0x21ee0d681d88c17 0x16f42c845058a0a 0x1174049840690fb) (w 0x6b428584cc90ff 0x1ec419787aa9103 0xfdc2d184109107 0x1fd62d187f4910b)) (q (w 0x1cd2443c32f0809 0x60c19148898116 0x18042ff80069117 0x96c2c084068bff) (w 0xdc285836a8c03 0x1e341978792911b 0x224604f80d4911f 0x224e3d1832f0f39))) (q (q (w 0x1ef244ac08f1065 0x7d244bc3370662 0x197c0fa487390e6 0x22662bf82748cbf) (w 0xe1a44dc15301b5 0x8cc28246a18d42 0x227e047825a913b 0x1cba444c08f1111)) (q (w 0x116420248a185b6 0x17ec2fc80069147 0x17ee22e84068bf3 0x22962d180b1082d) (w 0x9ea453c0ad01b1 0x1782454c5a305d2 0x15dc13948ab8b76 0x9ee170827384f6)))))) (q (q (q (q (q (w 0x9622bbc6eb0c61 0x3da318c2cb0126 0x27c20b48ad808a 0x22c624584b0915f) (w 0x22ce26b83a909a5 0x132a45ac3c10961 0x101a45bc25b0afe 0x3fc41b48b988c6)) (q (w 0xfac29348bb81fa 0x22f6213837706f6 0x22fe1ff84830839 0x16bc17e84890bc5) (w 0xdc01887049183 0x23162a987969187 0x1d42463c48f0bc5 0x27c05588239046))) (q (q (w 0x232e2be84e69193 0x12e2466c451095d 0x1022467c46b07c6 0x23461b083f7111e) (w 0x21a2469c48b096d 0xbfc3a648698192 0x1024041826291ab 0x232e465841691af)) (q (w 0x23662d482fd04fd 0x175a46dc4630ff1 0xd2420b45d78a7a 0x237e2cd849a91bb) (w 0x13ca470c5a509e1 0x182400348e38b56 0x23962d284ec8c13 0x13c2473c489083d)))) (q (q (q (w 0xdba474c5130b56 0x14243eb48eb806a 0x2f43ae48ed8a1e 0x12ec27248ef8f4e) (w 0x23ce24487fa91e3 0x23d611982310e1d 0x139a47bc3490f65 0xbf441e48f98976)) (q (w 0x1c4411a87de91f7 0xfac28c837c91fb 0x21a6134886891ff 0x9f2480c0931171) (w 0x17bc3af490385f6 0x177c2df838e920b 0xe1c43a86888b7f 0x17cc3ef48758672))) (q (q (w 0x31440b49078bde 0x1d7c05e87a89213 0x17942c585e69217 0x1f0c19787d88b17) (w 0x179e1e780608bcb 0x23ea211c4270845 0xa2c484490d850e 0x1f9604c87e4921f)) (q (w 0x1f8243bc59310ed 0x167c3f147e18b3e 0x22a605e88a88fc7 0x112a488c59309b1) (w 0x2c4464444b8b1a 0x23262ca88d68b1b 0x1a46bc59f11b9 0x17f400346058c0a))))) (q (q (q (q (w 0x1e30180068bfb 0x7d2301c65b03e9 0x19840fa465b8cba 0x1976336824c83eb) (w 0xe1a126c66f0499 0x1a7c1c346618d3a 0x19be35183868cdb 0xe1a34ec6a5070d)) (q (w 0x1b4425e43878d4e 0x1a8e36a84bc8d3f 0x12f2352c6cf0979 0x1b3425e46a78da6) (w 0x1b3637785b8897b 0x16e2367c6f30b71 0x1ba42dc46d18de2 0x19ee375867a8b73))) (q (q (w 0x1a42327c6eb0c9d 0x1bac35f46918dd6 0x180e37586028d7f 0x12f2330c6eb0cc1) (w 0x1bac2dc44bd8dd6 0x188e37686228b73 0x1ad2322c6ed0c89 0x1bb42fe46b58dda)) (q (w 0x196e376865a8bfb 0x1a92336c6ed0cd9 0x1b9c30846a58dda 0x189637386248c23) (w 0x194a323c6e70c8d 0x1b9c34446538dce 0x1a5637386948d13 0x192234fc6e70d3d)))) (q (q (q (w 0x1b8c34546498dc6 0x186637186188d17 0x1a5a335c6e30cd5 0x1b8c00346978dc6) (w 0x7d637181f4800f 0x18a2337c6e30cdd 0x1b2431f46298d92 0x1a36364868c8c7f)) (q (w 0x1aba34cc6c90d31 0x1b2435d46af8d92 0x1b1e36486c68d77 0x1a72302c6c90c09) (w 0x1a14341469d8d92 0x187e342861e8d07 0x18da326c6850c99 0x1a1432c46378d0a))) (q (q (w 0x184e34286128cb3 0x190233cc6850cf1 0x6b445b46418d0a 0x1b260d684ce8d0b) (w 0x1b4e0d6884304ad 0x1b5616082c30e8d 0x1b8e122824310e5 0xba4373c0bd04ed)) (q (w 0x1bae2d684f08dd3 0x1022376c24104b1 0x14941be46ef8126 0xe6c41b437d87d6) (w 0x1bc626584cd03f6 0x1bce3c683490f29 0x210e2dd83030bc5 0x104c1fe834b0bfd))))))) (q (q (q (q (q (q (w 0x11f434e43fd882a 0x15142ea441388fe 0x23762a984ec916f 0x244e1fd83f910e1) (w 0x36a48ac08b0815 0x217c12c49178116 0x6f40e1887290bf 0x246e2dd85e29233)) (q (w 0x23c203ec07d0201 0xe9c1a041018382 0x247e1238872923b 0x18b2490c08b080d) (w 0x65c39b4923800e 0x2b430449258e02 0x36c06c808d010a 0x24a61248276924f))) (q (q (w 0x54c448492b8146 0x24be2298404925b 0x246a498c1cf03b1 0x114442b49338b4e) (w 0xbcc0f982f6926b 0xbf417f874e85e7 0x21405080d485ef 0x24de05480d48143)) (q (w 0x24ca49cc4c10b05 0x139a49dc49905fe 0xcbc1b7493d8382 0x9e24a0c037127f) (w 0xbfc1924943837e 0x9c05380d8928b 0x65c0c186fa814f 0x251e0548276832f)))) (q (q (q (w 0x1a0617a81f50d01 0x91c2c149498542 0x2536302864a9297 0x60c4a2494f836e) (w 0x198436b853892a3 0x25560fd839712a7 0x199a4abc1fb12a5 0x133a333c2370c06)) (q (w 0x198435449598026 0x256e0fd85388d53 0x21ba4aec28704c5 0xc0448d495f8aa6) (w 0x154c08087b292c3 0x1ed42d3886f0a8e 0xa1c4a2874e92c7 0x259617b82d7063e))) (q (q (w 0x259e105820904e5 0x14ce29983330c15 0x1d420c6c18d1289 0x8427349698932) (w 0x83c10488f092d7 0x25be16c826692db 0x258c3db49718b2a 0xb404680da92c7)) (q (w 0x25d625d84ca92e7 0x101c20583331225 0x25e616c877492ef 0x138a4bdc08510e1) (w 0xb5c3a3497d877a 0xb644ae497f85b2 0x7c4b549818b2a 0x169c24c85e292d7))))) (q (q (q (q (w 0x1d443cd85bb0602 0x12643a449838f6e 0x261e24c875e930b 0x1d224c4c2e104e9) (w 0xbd24c5c93305fe 0x12ec264498d8556 0x1b662ff86d8931f 0x25624c8c1050289)) (q (w 0xb641304959835e 0x265614389938b2a 0x265e1cc839f099d 0x9fc06582870ea1) (w 0x1b724ccc5af050a 0x97a4cdc95b0cca 0xe7c264499d92fe 0x114c22c8386933f))) (q (q (w 0x268e2ca82669343 0x261c4d2c5530b15 0x4024d3c7df0fba 0xbfc4d3858b0a8e) (w 0x1dd24c3c75f130e 0xd6427549a79022 0x25aa4d4c5530a32 0x4824d5c5990976)) (q (w 0x166447c49ad856e 0x26be01b836c91f3 0x133a4d8c535099d 0xdc06d49b38b9e) (w 0x229e01388a6936b 0x76a4dbc2dd100d 0x213c3db49b98022 0x197a4dec7391377)))) (q (q (q (w 0x14409149bf8562 0xe4c1cb860a9383 0x270e2fa87668c17 0x27162fa85ed0f6d) (w 0x271e3d3823d0e01 0x21ba4e4c0a904f1 0xbdc4cc49cb8aaa 0x16744b149998eca)) (q (w 0x1dd24b1c98312d2 0x262a4b4c765132a 0x260e2ce8987130a 0x22c4bf89a30ee9) (w 0x260c05480d50106 0x17c44e185ed12d2 0x17c42f6896292d3 0x258e4b4816102ea))) (q (q (w 0x17c42f689831331 0x258c4b4816102ea 0x25a634a86a092c7 0x1dba4b1c9630edd) (w 0x198a4b1c9630a12 0x4024c1c2210452 0x258c3b549858b3a 0x261e087844292c7)) (q (w 0x17424c5c3f90809 0x7dc0fc84cb0af2 0xee4273499583f6 0x168425d84fb0202) (w 0x25cc2ff41018382 0x24ba053c0a70142 0xb744d1492f87f2 0x27c1a184249333)))))) (q (q (q (q (q (w 0x1cc416b82609347 0x24f62d0893c9387 0x212e425834106f5 0x9d24e6c55710dd) (w 0x273e2d082e7038a 0x10724e8c1c704f1 0x169c4d449d38922 0x237628d88dc9353)) (q (w 0x275619b808d0815 0x275e003862d0181 0x5324ecc3dd096d 0x14f42ea414d80c2) (w 0x2776197836a93b7 0x1e122b9c53f0ae5 0x237a4efc7810a06 0x1a1c19c49e1817a))) (q (q (w 0x20c3fc49e38bf2 0xa0617e828093cb 0x155a2cfc59f0935 0xcbc48a49e78796) (w 0x27a60478406922b 0x27ae05280af0c11 0xff6350838707fa 0x24524f6c8110f0d)) (q (w 0x13dc265491588c6 0x71448f44f78976 0x247e13982771256 0x109c4f7c3eb096d) (w 0x10d421d840693e3 0x27ce04784088877 0x245a416c2931059 0x109c257416b82d6)))) (q (q (q (w 0xfc425a491787d6 0x27de2a985de93eb 0xa944a549f98b4a 0x22d624388b493f7) (w 0x27f604982c104b1 0x20ea4ffc2db0831 0x6240784a018476 0x1140794a038532)) (q (w 0x281e24484b2940b 0x97a504c585100d 0x14940f34a0b8526 0x218a506c23b0526) (w 0x15042ea4a0f8b76 0x201a508c4510a83 0x6841914a1388de 0x21b60c3886c942b))) (q (q (w 0x12d250bc241128d 0x14f42694a198336 0x287614c80ec9437 0x162a03ac19d00e9) (w 0x164c4ed4a1f8aaa 0x28860d084b293b7 0x282a511c48913e1 0x123c25a4a2585ae)) (q (w 0x164c29e87f6944f 0x28a601880da8fef 0x2162515c08301dd 0x164c2eb48598906) (w 0x28b604c80f08baf 0x28be2dd82dd0bad 0x10121efc3df0ae1 0x1244210457188b6))))) (q (q (q (q (w 0xffc2104a3187fe 0x23062dd88c09467 0xa1251ac3eb06fd 0x166c2084a378b5e) (w 0x28ee2cb82649473 0x3d251ec2310629 0x12344e54a3f808a 0x16a418082849397)) (q (w 0x98e14482629483 0x9e2521c2dd04cd 0x1e443947f18fe2 0x9d44e7827905c6) (w 0x29162d6827e939f 0x13aa523c3f7082d 0x16ac1ae4a498b4a 0xe1a1aec4ed09de))) (q (q (w 0x2922525c39f086a 0x21143c54a4d8aa6 0x293e045808f0e72 0x2512528c2dd0e71) (w 0x2543044a538322 0xffc42c4a558112 0x1b8c12c485988ce 0x169c1ff89d28dc7)) (q (w 0x166c055841493a7 0x1042174a5787ee 0x275a020c0ed01e2 0x9741208245002a) (w 0x1baa52cc40304b2 0x250c0da46eb8a2e 0x197c3028647017e 0xf3c2ab49438cc6)))) (q (q (q (w 0x9e4011841694b7 0xec41aa4a5d817e 0x298634e86d094bf 0x236a531c32f0999) (w 0xfbc1bf4a658116 0x169c244891a86ff 0xc8a534c2e114cf 0x16944554a6b8312)) (q (w 0x163c2124a6d8aa6 0x116c3fc45e98bd2 0x29c62d285e294df 0xd7627783c106b9) (w 0x20ba1efc55507bd 0xeb42a244ef885a 0x22b621688ac905f 0x3c40768045085d))) (q (q (w 0x29d614c8a6a94e7 0x3ba53bc18b1025 0xacc49a4a79808a 0x21ae10f886a926b) (w 0x12da53dc2db0bad 0x213253ec19f07e2 0x13e447c484d85b6 0x26ae27c89aa91f3)) (q (w 0x23720c6c23d0319 0x168c37448dd8b4a 0x29fe27c89748dd3 0x25024aac55f12a9) (w 0x169c4e649418a16 0x2a062ca8260939b 0x2972523c59b148d 0x168c3f84a5d8b46)))))))) (q (q (q (q (q (q (q (w 0x261627d89848fe3 0x182a299c45f0a65 0x6b4266460b872a 0x24d43644a838976) (w 0x2a1628386d3110e 0x20be20c882f0259 0xa8403c896b10e5 0x76412d82570416)) (q (w 0x1684120887904f2 0x7e412b48738382 0x704120887303b2 0x21cc004825a90e7) (w 0x13ec439c1db0482 0x153a543c4bb0382 0x2a26370865f0a62 0x1ce2545c1b304b5))) (q (q (w 0xea420c4a8d88de 0x12d41f584328753 0x16a44b04a8f8966 0xa84151827492c3) (w 0x82c44c84e49523 0x26143bf4a93841e 0x35a54ac7a10f9e 0x16ec5384a978162)) (q (w 0xb6c237882e94e3 0x1ec442a87d90f9a 0x15642f985eb0be2 0x1ea4487875e9533) (w 0x96a54dc7990e5a 0xd3c4384a9d8afe 0x2a7e2cf8411014a 0x19b4550c6c10901)))) (q (q (q (w 0x169c1ff84249547 0xe1c22a8404954b 0x2aa630489e3154f 0x2aae05b824904f1) (w 0x25a556c2150aa1 0x29ca557c5f90c42 0xecc1b64a73852e 0x6da442c345110a)) (q (w 0x8ac1ed4ab183ee 0x2144a74ab3845a 0x35c0fb808d011e 0x253e01b81dd03b6) (w 0x1f7a3f8c0b10fe1 0x2aba55ac5ed0be2 0x2ade05880b7017e 0xf9e1f3846d0969))) (q (q (w 0x2ae617d828d04f9 0xf761ee848d0969 0x2362246c2ff118d 0x23c3424abb851a) (w 0x9d400f80c2957b 0xd6445f40c384ee 0x11f420a48bf8b56 0x1a6c1aa44158156)) (q (w 0x6c0468abf8c12 0x2b0605080d901aa 0x17f404683350811 0x8c1aa86930cda) (w 0x2b0409a82731256 0xfdc46f847d114a 0x90c2ba43358156 0x2ac0af80d88aeb))))) (q (q (q (q (w 0x2b0e32b81ca9583 0x2b1639682910f51 0x792563c05d0289 0x29541c3403f807e) (w 0x132c1cd85389593 0x2b2e0d684bb1506 0x198c319821b1321 0x18324c8c6050bfe)) (q (w 0x25340da4acd8bf2 0x25dc21b8a60929b 0x1b342c149778b06 0x1c743fa871494c3) (w 0x2b3e17082fd05fe 0x42a1d4c3a70751 0x2954351410b889a 0x352226c3490696))) (q (q (w 0x2aba0afc15f0156 0x11dc3504ad180f2 0x17ac3db4ad388f2 0xcb44384ad58be6) (w 0x1014048808715af 0xd2c1a283f711b6 0x2b6e2d6828295b3 0x9042d180b104ed)) (q (w 0x2b7628984ec8b47 0x2b7e350869506a9 0x9d2570c1c103b9 0x1664571c2410382) (w 0x704054827295cb 0x2ba604780d695cf 0x17823f8c1c10fe1 0x16044524aeb8b4a)))) (q (q (q (w 0xacc1334aed84f2 0x2bc6145826495df 0x103c1394af38b2a 0x8142654af591f2) (w 0x182434d4af783fa 0xcbc5414af986a6 0x2bf60d581de95f7 0x232a566cacd0075)) (q (w 0x1fc2465c351017e 0x28aa3f8c1c115ea 0xfdc46f8407013e 0x2bfe48c81d89457) (w 0x352580c08f10bd 0x90c12b40a38146 0x2c1622a898a9607 0x8a40ef4b07865e))) (q (q (w 0x1aa41ed4b098352 0x29404280d68d53 0x6bc19b84cc9617 0x2c3e1a888f8961b) (w 0x109c45841c38386 0x2c4601b836e9163 0x126a258c3ed0961 0xb842c54b138162)) (q (w 0x2c5e05888de962b 0x2c400d801915d9 0x2bb601186088033 0x574081c2a90205) (w 0x11bc4ff4b198102 0x2c762bc84e49637 0x139258fc03506d9 0x95a590c2110432)))))) (q (q (q (q (q (w 0x30a591c87903a6 0x10ac50240c39246 0xcbc54e88809247 0x12ec4394881835a) (w 0x10ac51f4873835a 0x20661978818940b 0x35a592c59309a5 0x772593c027015e)) (q (w 0xd5400d8b298046 0x10440108ad09657 0x2cb61fb859b11be 0x2cbe00481af03bd) (w 0x105a598c48f12c1 0x278c2024b33876e 0x18241a88416966b 0x10d44c54b3793d6))) (q (q (w 0x262e34783870672 0x1f3c3a18a0f0fb9 0x2cee15684429673 0x16dc26485830806) (w 0x1b7425d8a9f0a72 0xfdc042808d166e 0xccc4cf8404967b 0x77459e8918933f)) (q (w 0x2342cf80d31612 0x29043af459f810a 0x17bc59fc7a9167b 0x1cdc520872e9683) (w 0x1d1450789069687 0xee42a74b458fa2 0x29fc0e988f111f2 0x25b436e86e512b6)))) (q (q (q (w 0x2d262cd8b37168f 0x12ec4cf8085011a 0xce45534b4b87ee 0x123c3af4aa78d1e) (w 0x2d361f584b5109e 0x2d3454a8a410ead 0xc542a781531686 0x93415382a303e6)) (q (w 0x11941c284370b06 0x2cdc30286bd0dca 0x12ec228824f0b36 0x120435f86b2969b) (w 0x105c21d83b708ca 0x166c5a680a50936 0xcdc203839902be 0x160a5a6c3f70812))) (q (q (w 0x70c5a64b4f886e 0x2a7c1a7897c969b 0x3544f5838712fb 0x17bc5a6816908ae) (w 0xe642cd84bb0386 0xfdc2048337080e 0x2d4624789f4969b 0x29043ad4b53831e)) (q (w 0xedc4ab8a7e96ab 0x126c20b81d70876 0x166c5a480a51616 0x102419b84070732) (w 0x25f4350495787ee 0x160a4bec3f70bfe 0x29fc37885c70496 0x126c20b81d7076e))))) (q (q (q (q (w 0x11544be80a51616 0x166c25d81c312ae 0x102419b84070732 0x2d32125c22107ee) (w 0xfb41bc46f18ab2 0x105c01883430e1e 0x255e1fb80a51616 0x166c4be84571689)) (q (w 0x2c2c01289569693 0x255e2cd87d11692 0x2c2e33786b908c9 0x1bc429385f312ad) (w 0xcac25f84bb0386 0x102419b84070732 0x57c5aa452787ee 0x1d6a293c5270f4a))) (q (q (w 0x1f6c38687cf16a6 0x149c11982310496 0xfdc203845102be 0x10ec35e84648497) (w 0xe6420b841113d6 0x149e1fb84070812 0xdec1bc83eb0861 0x154c2d2886e8de3)) (q (w 0x257a4abc7110e1b 0x1d3c3af895f8b5a 0x255e5478957031e 0xdfc3844b49881a) (w 0x36c0188b490862 0x1044293847502d2 0x166c20686f10686 0x101c228815f019e)))) (q (q (q (w 0x14641fb84090656 0x2d261c2846486ff 0x1af42938b4d9656 0x36c4f581690d36) (w 0x166c1bf802501ae 0xfdc20384090732 0xcdc19785ef09b6 0x2d121bfc3f70812)) (q (w 0x1af45a64b538be6 0x2cc43ae4b4d8d36 0x17cc48387d10f4e 0xdfe0af837f16ab) (w 0x104423a89570ed9 0x36c01286f10686 0x33c2cd840d0626 0xcac228815f0a32))) (q (q (w 0x8c41fb8409080e 0x92c1bf8b550bde 0x213c39d424b82be 0x101c22880db02d2) (w 0x63c25c437f87ee 0x17941bf88c307e2 0x101c22884bf0bde 0x1d4c067840d0866)) (q (w 0x102419787bb02be 0x92c0af8b5507ee 0xedc35f84808497 0x1acc2f7846486ff) (w 0x101c1cc815f06fe 0x10ec2fa83f70812 0x105c06a816906ff 0x17d4125809f0936))))))) (q (q (q (q (q (q (w 0xf2125c3f70b36 0x1d8235fc3870c26 0x17bc3c3424b8496 0x17bc4cc87749187) (w 0x1cdc4b0874692af 0x1d7a4abc5ef12ae 0x17bc4ab872f1332 0x1564041859f08ea)) (q (w 0x22c2f7897d082a 0x92c04681c3010a 0xfdc2cd84bb133e 0x167c2f78b4a8b3f) (w 0x22c5a9824b0ab2 0x9c594459f8496 0x255e4f58609082e 0x7cc10882d30629))) (q (q (w 0x34c58481dd039e 0xedc1aa497d81a2 0x25f424d8b29882e 0x17fc2fe86730ca2) (w 0x2144ab869b0116 0x2caa5a5c3f7011a 0xfdc24d8417076e 0x2bc2f78b4a96af)) (q (w 0x166c4ab869b16ae 0x2d2e042808d07ee 0x115421a897d0935 0x17f41c386730ca2) (w 0x22341a583450bfe 0x250419788870c16 0xfdc2cd89571696 0x214046808b049e)))) (q (q (q (w 0x1d0c4cc87dc92fb 0x123c180858a9697 0x2d5e3d4875f0aa6 0x1cbc5acc30114d9) (w 0x2d2c5ab89990e6e 0x1f4c5ac87ce9697 0x2d2e5a587a10eae 0x20c46f8b598156)) (q (w 0x20c5ac4b5b8116 0x182434d8b5b1652 0x23404583f70b36 0x2b045a54b29810a) (w 0x22c0418b29004e 0x1ac41ed4b298bde 0x22341a583450c12 0x2ca44a0832f0c16))) (q (q (w 0x8c42ac8085011a 0x10d44bd497d92fa 0x2504443834b0c16 0x182e1db808d07ee) (w 0x22c2cf897d16a5 0xd522cfc5f50496 0x25ee34d8387160e 0x283c461497d8c12)) (q (w 0x22c39988c38efe 0x1012125c59f0496 0x2ca61c3859f8666 0x21c2125c5f50495) (w 0x2b7c5a5c1c11556 0xe6419783370032 0x101c2048a970876 0x126c1fb88a5076e))))) (q (q (q (q (w 0x29fa5acc59b0162 0xb9c544865f0352 0x1fc44c285ff05c6 0x182c55f4a898386) (w 0x182e042808d076e 0x9c139830903b9 0x2a2430588a7037e 0xedc5ac808d010a)) (q (w 0x2c424d83f7114a 0x6435f43098b36 0xe64197833702e2 0x10243f58a970876) (w 0xfdc45283b7080e 0x1afe2cd80b10936 0x267c2ff8ad31185 0xfdc45284bb06a2))) (q (q (w 0x2342cd80b10936 0x1afc0458733010a 0x1e1a453c24b0612 0xe1c3bf8533141e) (w 0x2afc44384351342 0xfdc45283b70c12 0x2342cd80b10936 0x1afc0458733010a)) (q (w 0xc26453824b0612 0x8c06c830b04e5 0x2c445283090032 0x92e1fb859b0496) (w 0xc263af82871205 0x2942185c7a90f6e 0x2cec12646bf85b2 0x243439c48a78af6)))) (q (q (q (w 0x229c2c148c38e6e 0x2cc43a84a518b66 0x932544c7af0f36 0xfb425a42a7854e) (w 0x2d6e52087509677 0xfb42f34b5d8f36 0x123c41f84b50b16 0x8240e74b5f8322)) (q (w 0x1e825b0c1db03be 0x2d8e3ce87011676 0x1e825b2c0cd1219 0x25745b3c737141e) (w 0x2da62ca86bf1512 0x1d945b5c28711b1 0x19825b6c24b0ece 0x149c3598b6f876e))) (q (q (w 0x10241cc843b08ca 0x2682293c3f7080e 0x128423c80d513d6 0x35a5b8c3f7080e) (w 0x2dce4f58609004e 0x2dd623b841516d1 0x105c5bbc02303b5 0x13ca5bcc0af004e)) (q (w 0x33446145ad8b5a 0x19f420a82f496f7 0x17f410c8387048e 0x261459b899f04f2) (w 0x12ec0e081c30fe2 0x126c1fb88a5076e 0x214046859b0162 0x82c34047f196b2)))))) (q (q (q (q (q (w 0x91c0ee81a9066a 0x9c5bc834b04e6 0x1fc430581bf14ba 0xfdc45283b716b2) (w 0x2db42cd80b10936 0x2c62013c7610496 0xf4495824902ce 0xe1c31b86130c12)) (q (w 0xe6419783370032 0x10243f58a970876 0xfdc45283b7080e 0x92e2cd80b10936) (w 0x66c2378a8f105d 0x1a0617f8a708c17 0x1fc60db81f10499 0x192c21b8b610b06))) (q (q (w 0xdc1a283fd0ca2 0x278c2fe86050d46 0x2bc05280b113d6 0x2d72495c3990822) (w 0x2ac0588a71813e 0x28bc3d34b1991be 0x77a5b6c7a30e6e 0x2c00a89730626)) (q (w 0xe641a489e316fb 0x2dfc5be892a96ff 0x93c20384091632 0x2941fb859b0822) (w 0x73a58cc8df015e 0x2ac40db81dd03de 0x29c446f4b7d96c2 0x7f417c831494e3)))) (q (q (q (w 0x2ac40db81f103de 0x2904237875685f3 0x2db45a182dd101e 0x29c42fa85f31682) (w 0x27c0138b190116 0x203e46f80ab0162 0x29c616c82870651 0x101c58cc4511021)) (q (w 0xd244f14b4187ee 0x104405780a51256 0x2594461492b8732 0xc243d44965860a) (w 0x2d0e32c8b608613 0x87c18488db12c9 0x544b981df02a6 0x10245a0892b0016))) (q (q (w 0x2c404f824f080e 0xfdc2cd88df0156 0xe4c2538b689683 0xc1458c840513c6) (w 0x18143258b7d0692 0x104412785fd0ca2 0x1e9a58cc3f70b36 0x1c043a78563031a)) (q (w 0x774039828709c2 0x6361278ab104be 0x17c03681970649 0x76c0ef8209043e) (w 0x230c17b82d7031a 0x10141c9839b073a 0x2c641858aa908be 0x192c5be8349069e))))) (q (q (q (q (w 0x17f4302861b0ca2 0x22c04680d101a6 0x203c1828b410106 0x2c405280af0156) (w 0x166c46f8411013e 0x636013824f07ee 0x278c4d783b3070d 0x65e20780a513d6)) (q (w 0x1eda270c07d0561 0xc4c5ae47019512 0x25cc05580b1013e 0x65c005801503be) (w 0x10ec59384070732 0xfdc2048027031a 0x87c0a98964901f 0x29c45b14b1983be))) (q (q (w 0x2c6445c81670612 0x54c250821f101e 0x2c00a897303be 0x2c405581970662) (w 0x10ec23a8027013e 0xe642288b27031a 0xc261fb84070812 0xedc01b802d10e9)) (q (w 0xe64184841701ae 0x166c20384090876 0xc260c6802707ee 0x2b4c23285ef16b9) (w 0x17fc055809f0116 0x23404285f90d66 0x203e21a80b1015e 0x203c1c084590901)))) (q (q (q (w 0x1b04055818d086a 0xc2404680850bfa 0x8cc1ed480f815e 0x2d7417c81df0462) (w 0x2b4c4f18385135e 0x103c055809f032e 0x192c355867d0bfe 0x2c405785fd0c0a)) (q (w 0x2ac24049af849e 0x29c605785fd0d82 0x27143cd89610ea1 0xe041c18a710bea) (w 0xfdc4078405135e 0x2340c68475004e 0x34405580b1010a 0x1d5a407c30901a6))) (q (q (w 0x271a4d7c1830336 0x80412f8563050e 0x1340ef8073036e 0x26bc4b2812d043e) (w 0xecc1de88c305ae 0x93c2288435070e 0x7f42e8404d860a 0x87c0ef81b70402)) (q (w 0x230c18589af12ca 0x10140cb843d16ea 0x93c1fb8ad3009a 0x2ac05780b1013e) (w 0xe04240404d860a 0x26045b640738706 0x1cc2f685f10616 0x192c4078305009a))))))))) (q (q (q (q (q (q (q (q (w 0x181430485ff0d82 0x634013859b0bfa 0x214046808b0106 0x2ac05780b1013e) (w 0x13618480d301a2 0x255c3048ab116f1 0x1b2c240430b8c9a 0x9c04680850616)) (q (w 0x13420b83b7049e 0x63421a83f70b36 0x203e0c6849f0612 0x1ce43db8597136d) (w 0x66454749578f62 0x1fdc3a387d30e22 0x160a4b2cb450ede 0x17cc4b249c78da2))) (q (q (w 0x117c4ab8ac10062 0x22c067840d070e 0x93c04680850616 0x11ec228859b07ee) (w 0xedc23a8435101e 0xc24026818d082e 0x203e2cd83f7004e 0x1814328864b16f9)) (q (w 0xd241a589578bfa 0x12041c1898b006e 0xc2c3658417076e 0x166c1fb808d010a) (w 0x16542cb85e492cb 0x8040fe82650ba2 0x91c331898303be 0x18144a785830372)))) (q (q (q (w 0xdc1a4834b0d46 0xe0c21e898b06c2 0x2594134829d0902 0xedc04180cf0ece) (w 0xc2c365818d082e 0xc240468085009a 0x10142cd824f004e 0x3624b2c3f7101e)) (q (w 0x17c43da44a38946 0x29c6012837b0a3e 0x7045708ab103b5 0x2c663028abf0c96) (w 0xcb43d58a710945 0xedc1a187b1070e 0x214026830b082e 0x93c0138309011a))) (q (q (w 0x203c202832b0b36 0x10c40c6847707ee 0x33c2068965093a 0x1cc24b2c9650bea) (w 0x147c3784a2f945e 0x29c451787c294e3 0x10345a285ef0ede 0xcac1a1808b019e)) (q (w 0x105c2f98405004a 0x2b0401b83f70b36 0x203c4b2847b0ece 0x6340268309004e) (w 0x1f3430587d8901f 0x10d424049658e82 0xc2c3658417076e 0xfdc127808d010a))))) (q (q (q (q (w 0xe0c2404a2f8b36 0x1a3c20b83b70672 0x166c127830b0d96 0x1ba5a0c3f7080a) (w 0x198c11581df03fe 0x120421e8583048e 0x5ec5be81b900be 0x186c31d86510c96)) (q (w 0x1a8c2fe8605129e 0xd241b1834b01b2 0x28bc2028b41006e 0x1b2c20b83b70116) (w 0x93c04680850616 0x253e182859b07ee 0x99a517c8110f51 0x25fc4b28b418b2e))) (q (q (w 0x10341c3845f12cb 0x1054127830b019e 0x22c04183f70b36 0x21025b1c085011a) (w 0x1f3416b82870336 0x772420c7410f46 0x2dea5b4c1db1562 0x25743b24b75860a)) (q (w 0x21042cb8b7505ae 0x210609780cf081a 0x13942a785eb12c9 0x2b9c13c82ef0afe) (w 0x103442083350382 0x93c18586e5019e 0xe1a420c3f70b36 0x1014420895d865a)))) (q (q (q (w 0x11d44a7841516c6 0x105c1db808b0106 0x93c04680850616 0xbd2185c59b07ee) (w 0x2d043b744158432 0xc2c04185ed12fe 0xc24045804d101e 0x278a013c027031a)) (q (w 0x21d2026c00b06ca 0x35c1db800b06ca 0x2c06d418d882e 0x10242038b710942) (w 0x10ec0c6430987ee 0x101c20483990936 0x17f4550430b87ee 0x17b43c3449b876e))) (q (q (w 0x9e01387608943 0x9741218af705a1 0x2b2a407c78b035a 0x21060d6825d057e) (w 0x227240bc8170e99 0x90c42082bf1232 0x1e22420c1ad04ba 0x160c4078841102e)) (q (w 0xe1421b8abf0976 0x181433b859b08ca 0x21062e7825c901f 0x1e2a44ecabd035a) (w 0xcbc407889d0bde 0x2ac05780b1013e 0x1af420384090732 0x166c2088b730dba)))))) (q (q (q (q (q (w 0x43446f80a507ee 0x25962c688de929f 0x1ea45a0c53d1221 0x25945aa885d0f46) (w 0x2c419580ab013e 0x25961fb88df0812 0xd144b2845507f9 0x2bc052894f13c6)) (q (w 0xe642cd841111be 0x253e1fb84070812 0x1d343cc8b310f21 0xb0412e49658f12) (w 0x25945b8c1ad16c7 0x2c404f880f0e02 0x2bc20383990156 0x10445b986dd0d7a))) (q (q (w 0xcbc46f80a50b36 0x1cd2380c3f70812 0x101c38088db113a 0x1cfa380c94f07ee) (w 0x1cdc39787471662 0x2de622b83fc901f 0x2dee1fb8411068a 0x2dec4078455070d)) (q (w 0x253c38089e3068a 0x2bc05280b116e6 0x166c20888df0156 0xfdc20384090732) (w 0xb440fa86748e03 0x1bfc5a887968ceb 0xc3412e874d0f22 0x54c41181710466)))) (q (q (q (w 0x2c00a897303be 0x101c20484510e02 0x2ac058809f07ee 0x17bc4b2470191be) (w 0x1c04047878b1047 0x237c05580b1053e 0x2592380c0cf004e 0x253e46f80ab0162)) (q (w 0xacc59fc419167d 0x2af40d6825d0a5a 0x2ac058809f129e 0xfdc203845111be) (w 0x774109806e929f 0x160c12186630446 0x1194029817b086e 0x1a9c5b081a716f2))) (q (q (w 0x36c1a48363068a 0x253c495804d13c6 0x181418280ab0162 0x194431d89eb0d7a) (w 0x2942fc86150bfa 0x237c057859b0822 0xfdc20384090732 0x2dce17d8b5e929f)) (q (w 0x1e243a68791111e 0x2de622884bf113a 0x2de44f1834507f9 0x10241cc894f08aa) (w 0x294058809f080e 0x104446f80ab015e 0x1d321fec3f70b36 0xff404787891482))))) (q (q (q (q (w 0x237c05580b1013e 0x1e445b9878c87fb 0x237c04f87890e9a 0x16a4142494f88a2) (w 0xbdc18f829b16f3 0x87c4a7825d0566 0x54c198801503be 0xb44b984070812)) (q (w 0x2ac38083fd011a 0xfdc46f809f0162 0x259218fc0cf004e 0x163406a43fd96b2) (w 0x97429381190582 0xfdc203859b035a 0x1e2c0af83fc8e03 0x65c0c643fd8e02))) (q (q (w 0x2c9c0cb418d964e 0x101c20483990876 0x6320cbc30b07ee 0xe6421d859b07fa) (w 0x6361fb84070812 0x105a1fec09f102d 0x1e240af83fd06fe 0x166c44e8b590f16)) (q (w 0x63446d83f7080e 0x33c013831f053e 0xdfe0558964831b 0x54c1fecb3b0dfd) (w 0xdfc06b80d50062 0x114423a8791111e 0x12fc1fb84070812 0xdfe2cd819716b2)))) (q (q (q (w 0x35404f80ab167d 0x97429382b30232 0xdfc55e81ad0a5a 0x2d641fb840708a2) (w 0x1d321bfc59b032e 0x1c0604f80ab16e6 0x1c0406b803107f9 0x1e4444787890336)) (q (w 0xdfc46d889d0e6a 0x65c25f8b59031a 0x166c203840908a2 0xc7c23a802707ee) (w 0x636302824c8063 0x1d8a0cbc2db0c15 0xc4013837f811e 0x10cc1f680548063))) (q (q (w 0x12d409684b30a86 0x66c2378b1b05b6 0x182e013876287fb 0xef432884e316c1) (w 0x77c10488370cb6 0x90c0fc870183b6 0x182c44f825d0afe 0xe6400a840f03be)) (q (w 0x102421d8a9701ae 0x4046802d080e 0xfdc2cd831f0062 0x1e5c10f8562805b) (w 0x27fc53683250a5a 0x1e2c0c182fb05b6 0xcbc3ca8a5f0772 0x2a7c34d89a10bea))))))) (q (q (q (q (q (q (w 0x104405789eb1256 0x1d3405887890b36 0x114420488df0156 0x116c3cc845908a6) (w 0xfdc203845d0e6a 0x164c16d88068063 0x5d43c9878b063f 0x1cd40188973066e)) (q (w 0x114422d845d0f32 0xc61fb84070812 0x16a445585691289 0xdd43cc879705b6) (w 0x223c1e885ed0be2 0x114c49784a70656 0x1e5a305c2fb0306 0x116c2f8879914da))) (q (q (w 0xe1c3ca83b1094e 0x1e2c17d89eb153e 0xc404680d10bea 0xfdc2cd8411015e) (w 0x2ac3a680b10f12 0xccc451481791be 0x10c425f860b102e 0xd0c067840d093a)) (q (w 0x2ac3a680b10f12 0x3442fa878b1112 0x166c20888df0062 0xe4c4f1460b87ee) (w 0xd3c4d08405094e 0x192c3058b7d0692 0x27ac2fe86050ca2 0xc404680d101a6)))) (q (q (q (w 0x237c05780a50162 0xc61fb859b0822 0x90c57b85f505a1 0x130444f825d0cee) (w 0xcdc55e81ad0c0a 0x21fc46f80af014a 0x23c203845b0812 0x129406d40d187ee)) (q (w 0x102422c80d1009a 0x2bc018808f080e 0x166c46f8411014a 0x258414d403187ee) (w 0xbfc0c182db0646 0x34e2f6879881a3 0x22242fa878b01a2 0x11ec23a874d0612))) (q (q (w 0xb401380cf0062 0x182e047830881a3 0x9c016803101a2 0xafc0d8825c804f) (w 0xc628c86f0805b 0x1cb2068c0270ec1 0x1c6c3928713141e 0x1f0c04c89988de3)) (q (w 0x54c40bc4ef0e76 0x9345a382a3062a 0x1fc3028609054e 0x203a153c4bb0b06) (w 0x2d45ab8595136e 0x2d141538abf1672 0x841cc84510be6 0xa9e378859b0822))))) (q (q (q (q (w 0x203e39f884f0fa5 0x203a153c451054e 0xc545a28153102e 0x6a433182d30a96) (w 0x9b4123898303b2 0x12ec4c281c10b06 0x2dc3028abf0cee 0x842288767054e)) (q (w 0x1d8c378859b0822 0xe1421b845708aa 0xcdc46f80d107ee 0x2cc438a42a7865e) (w 0x34438b42d38e3a 0x1e7459887528cef 0x54c0e98314901f 0x14e427788f114fe))) (q (q (w 0x203c2f98b550a9e 0x1e844878756902f 0xadc1558817113b 0x160c4bb81f103e6) (w 0x119454d84bb1512 0x2dc03f80b506aa 0x1a5435986d70dbe 0x1a84330866d0c12)) (q (w 0xe64228859b070e 0xcbc19b8021080e 0x217240bc3f70812 0xfac1ba48a38516) (w 0x24be216892b8a32 0x253e44987a70f4a 0x25ce19585f31146 0x1cda4ccc28b1459)))) (q (q (q (w 0x27c2dd88631146 0x27c4b98766936f 0xfdc2cd84110686 0x1d424b9c4bf11be) (w 0x1d6a516c82514ee 0xfac0c583750a32 0x218254bc42d09de 0x2a5c47788b7074a)) (q (w 0x2af62dd85d5085a 0x16942a9848f10dd 0x2af43df87530f82 0x165451685f3157b) (w 0x2c6e19784bf0656 0x1794485842d14ed 0x25cc13489e11636 0xd3c25f834308a2))) (q (q (w 0x10241538677102e 0x104406888df080e 0x205e3b683f70b36 0x24ac4b9c5f30f2d) (w 0x29de1a1834f0f2a 0x182405b80b512c9 0x1e2c2168a77070e 0xcac40b8791111e)) (q (w 0x166c20880210732 0xa9c19b84bf11be 0x19dc1fb84070812 0x2c6e10c88f0902f) (w 0x1fc593c5c30b05 0x12ec1a783870c12 0x6544cc4b398042 0x17bc41287390f36)))))) (q (q (q (q (q (w 0x2b524ccc32f013e 0xf9c2df4b3b8b82 0x6542d28553091e 0x2a5c39d87bf0ea6) (w 0xebc1a78b3b0ee6 0x278405b8609070e 0xe6419584511332 0x166c20880210686)) (q (w 0xcbc19b88df07ee 0x2d4409874c87cf 0x65453b83870c12 0x223c3c58735085a) (w 0xe64195845107ce 0xfdc2cd84110042 0xa9c19b84bf11be 0x14642a984ea87cf))) (q (q (w 0x1f3c2d28b3b0fa2 0x236c1f387bb1672 0xe641538677102e 0x166c2088343080e) (w 0x1024197833711be 0x264c3ba42a787ee 0x20443e943e7852a 0x16fe1f3876289d7)) (q (w 0x2d7a409c0d10e2e 0x278438a881785fe 0x1c6c392890d0e3a 0xb5c12f49998e42) (w 0x2ce614a8a778132 0x2784259848f0e5d 0x68459c88c31062 0x29dc39f4b3b860a)))) (q (q (q (w 0xe3a59dc2951676 0x12e425983e3090a 0x223c429842d07ba 0x236c4cc8b3b0f22) (w 0x34415383051026 0x101c22888df013e 0xfdc204832f097e 0xf7626e8582854f)) (q (w 0x1a84321865316f9 0x10cc2594b3f8cc2 0x2d1617f819116be 0x214604c828b10a1) (w 0x2d5e2c1826f16d1 0x1a8c321865916f9 0xa2c4004b59897a 0xb7401287370e5e))) (q (q (w 0x160c26f880716d2 0xd3c43a843708ae 0x1a3c326845107ee 0x10b42ca83990672) (w 0x7cc4984801901e 0x8c40b685b905f2 0xe1401d8583136e 0x20041aa8b7d0d4e)) (q (w 0x1a3403f809f07ee 0x2dc05a8a9b12ca 0x193c33d802113c6 0x184c32686870d22) (w 0x22741cc83390d1e 0x278c05b80b512ca 0x2cfa17cc0210732 0x1fc5ac8583086e))))) (q (q (q (q (w 0x10dc5ab45b992ae 0xe1c309c6a30c96 0x16e405b86090c0a 0xbe41a283650692) (w 0x841cc83f70ece 0x228c5b687a885f3 0x1e4c3fb87968b73 0x115c2dc467b8f32)) (q (w 0x22ec17281448b73 0x1194060805d02b2 0x20dc359862b0c3e 0x17633086a1070e) (w 0x76c26f8b430d45 0xb9407e81448c3f 0x181c23280c102b2 0x194432b86b50cb6))) (q (q (w 0x1741dd834f16c2 0x824010809f0b72 0x8cc114823103b6 0x1a64353405d83be) (w 0xe1421b83550b06 0x10b41f688608b73 0x276c3e088f511de 0x18ae1198595157a)) (q (w 0x1a663e18a970fbd 0x8cc34c85bb0c55 0x1a6628a8a4c8c57 0x1f343dd87cf0fa2) (w 0x27840e0862b0d6b 0x8cc33d805d04d2 0x540ef81db0ece 0xbe400183310016)))) (q (q (q (w 0xe64195845111be 0xfdc2cd84110686 0xbe62f7876680bb 0x7044f1801503b5) (w 0x21c2315c04d0692 0x21b2400c331068a 0xbe402e480f885a 0x1c5c1fb84070812)) (q (w 0x184a02ec0d1054e 0xcc440086090c0a 0x2dc315804d07ee 0x28ba309c3990042) (w 0xa3c47d4931921a 0x24c44dbc78911f7 0x2a5e228809f1263 0x1d7a55ec2d90651))) (q (q (w 0xa540d08abd1076 0x123c5104abd89d6 0x1e443c6874d085a 0x540ef821f157a) (w 0x2dc309804d13c6 0xe642288a9713c2 0xfdc2cd84110042 0x29dc4614a9791be)) (q (w 0x26de4db8305052a 0x270a59fc51511c1 0x205c3c64b438b2e 0x205e59d87910e9a) (w 0x27c4db89e10c26 0xfdc2cd841108a2 0x17454b88db11be 0x101c20480d10e2e)))))))) (q (q (q (q (q (q (q (w 0x1e6a02ec2a707ee 0xa9e3db873910a2 0x184e1a781bd106d 0x21463d3890f0eb9) (w 0x26f254bc2a50b05 0x117422d84510bea 0x2d5c2fa878a96af 0x1fdc422874096af)) (q (w 0x2cfc3ed4b6d8b76 0x1f7259fc7d70f82 0x1d1a34cc7c30d32 0x25fc14a8a811672) (w 0xa0614782809503 0xbfc4a885671155 0xa043c489e10e9a 0x27fc16d85d90b0a))) (q (q (w 0x1e6439a87970b76 0x34438b85f11502 0x116c46f8451013e 0x101c02e8b5708ba) (w 0xa9c38f405d87ee 0x159e5408716854f 0x21c2540cb390e81 0x2d5e048845708c2)) (q (w 0x77a4dcc0091371 0x1ea25b9c0090022 0x2d9a5bdc72d0516 0x2dfe2e086f11146) (w 0xdba5c0c8a30f51 0x1e745c1c3450d52 0x1cdc3d3819509de 0x117c22a88a30f42)))) (q (q (q (w 0x8cc5bf87171702 0x2cb40048b730462 0x237c04f840308a2 0x2dfe1fb859b0822) (w 0x260c0ee80710075 0x51417582e5039e 0xec41dd8345069e 0x1814307865116ae)) (q (w 0x47408889d70bfa 0x1e45bf8091022e 0xfdc2cd84110042 0x62c5a84b7f91be) (w 0x1cbc37c87451703 0x1bc44278b858e7e 0x6645a84b878b82 0x1c4c37b872b0e2a))) (q (q (w 0x2e043ef46f78e4a 0x2e263af87d30e22 0x13bc3a98b510e09 0x23bc40787c096a3) (w 0x27c0ca8b510e1e 0x2e3628c8a4c9717 0x1f3c5c7c7d10f76 0x117c22a8b831716)) (q (w 0x2e1c37b8b851712 0x76c11882330382 0x2cb4004801116e6 0x237c20184510106) (w 0xfdc2cd84110686 0x2e0e5bf89e104d2 0x1bee0c5819f0df5 0x11445a8834516ad))))) (q (q (q (q (w 0x8c411987730df6 0x1a8a5c3c02100f2 0x2d5c32f81a9069e 0x9c436881d90b06) (w 0xc5417182e704da 0x115c08f811707ee 0x18142ff860908c6 0x47e01080790122)) (q (w 0x278438b8b870ed9 0x237c1fb8411023e 0x1d9c5bf8b830b36 0x28aa4f0c05d01a2) (w 0x10140128365104a 0x2dfe1fb859b0822 0x1c745c3c29504c1 0x2e2e4c082d90b2a))) (q (q (w 0x17725c8c2230cbd 0x9722eec59505b2 0x9725c9c1a7057e 0x255a5cac1a703f2) (w 0x2dca5cbc013065e 0x2d5c596873510d6 0xd141a48b97080a 0x3b421680250f1a)) (q (w 0x27c3c4828f01e2 0xfdc2cd84110042 0x237c03c80830e36 0x2e662e0881290d7) (w 0x10b41f5851f06e9 0x2e7610285389737 0x2e7e0d6868504ba 0x3bc147842d1125)))) (q (q (q (w 0x1b4a5d0c1a101da 0x24d620286c9126a 0xd945d1c34916c1 0x2e9e0388acc974b) (w 0x80e0fc820303be 0x1ea43af828f1205 0x115c16849038e5a 0x945d187c29753)) (q (w 0xa3c07880ed085a 0x1f4c39687a90342 0xa9e153878a9747 0x197c309865316c1) (w 0x1f8443a461383b6 0x1fdc3d34bab8fc6 0x14f43b94bad9126 0x2446195876f1222))) (q (q (w 0x8940ee82150ac5 0x2ec62898a4c975f 0x241c3ec8bb38fba 0x2ebc2fb8911176b) (w 0x160c29d82430cc6 0xd8c353843708aa 0x1344f183491002 0xfdc2cd81ad034e)) (q (w 0x1b7430283430732 0x5125dbc6090dea 0x84c10881190226 0x1574282866305a2) (w 0x1a145cf8af70be6 0x15fc12185cd13c6 0x2edc12d825d174a 0x181436e86730ca2)))))) (q (q (q (q (q (w 0x275c30485ff0bfa 0x8420384090732 0x237c1fb859b0822 0x1f3459887588233) (w 0x164c40345058f46 0xfc40304bb78a0a 0x62c25a815107c2 0x123c18087b7120e)) (q (w 0x1ea4396875f1206 0xacc2e68bb70fa6 0x2d412d8259035a 0xf86228809f048a) (w 0x180c30986711751 0x17345ca8209061e 0x9740ed81df0486 0x4640d5800b04b6))) (q (q (w 0x10441f080210732 0xfdc20384090b36 0xd1419c411991be 0x1acc35c86610d16) (w 0x1a9a1f0c39908ca 0x1a2e1a283490d3a 0x21d4343834f0979 0x17242c1868b0672)) (q (w 0x271a481c39907c2 0x2ea61a2868b0d3a 0x466068811900b9 0xbac56681630629) (w 0x17fc4c1865f03ba 0xb941584bb78c0a 0x113435384df176e 0xfdc21b84390b06)))) (q (q (q (w 0x6b404a80890c0a 0x2ee612a8253034e 0x17cc3b789db0ee5 0x11342c185b1176a) (w 0xd0c1fb859b0692 0x24645db4bbb8bde 0x1ef427787d6976f 0x12e25dec7cd0e4e)) (q (w 0x1cac3e883ed085a 0x2ef25dfc70f0f82 0x13bc3e14bc193b6 0x2efc5e087d30e5a) (w 0x74c18a815302c6 0x2f062c184e50b62 0x1c9c3a081951779 0x67c5df4bbd8f9a))) (q (q (w 0x8c447a872b0fa2 0x2f0e3fb8bbc91eb 0x1f0c5e2c19509dd 0x2f0c3e9872d0e8e) (w 0xac4098831511ea 0xb942a78bc10af2 0x2eec55f8bb703e6 0x9545dc84650702)) (q (w 0x166c0d681a704a6 0x2544eb809307ee 0x295437286bd0112 0x17cc2f784510042) (w 0x2eee3fb87729773 0x2f262f98bc78ede 0xd0c1a485ef176a 0x2de43d34bb588a2))))) (q (q (q (q (w 0x2de43d44bcb8be6 0xc541708bcb1786 0x260c0ef8acd02c6 0x17bc302824304a2) (w 0xe045a64bcb8be6 0xad40ec8919157e 0x2f2c12b830f057e 0x22404a8093176a)) (q (w 0x2d362f7845114aa 0x265c2678b9d0da5 0x275c04f8bb9169a 0x295436e8089012a) (w 0x17cc2f784030042 0x15440eb8562969b 0xe7c1ca81f306de 0x10dc2fb84650d9e))) (q (q (w 0xd2422685830b86 0x1af404983f7068a 0x94c20186f50dca 0x160c1a786a6973b) (w 0xfdc22f85c3154e 0x1c9c54c8740976b 0x1cdc16d879a9533 0x178c4f388aa9773)) (q (w 0x16ec2ec8bb90b52 0x19c10e82e113cf 0x8940ee8563159a 0x164c4f34bcb8ab2) (w 0x2f3e14780f0979b 0x2f345e582e1137d 0x26fe2ac85ff0b26 0x684147842d01e1)))) (q (q (q (w 0x1ea43968ad50f86 0x137c4df4bcb8fa6 0x16e42c184db09ba 0x175429684370872) (w 0x16e622885930b76 0x22ac4dfc2fd0ecd 0x26fc5e64bd18b52 0x11941c08abf09b6)) (q (w 0x16ec2ec8bb90b72 0x156454c8bcb0b26 0x9545ce8bb50bee 0xfdc2cd81a704a6) (w 0x22430280930106 0x295437a86bd012a 0x89432f45b988a2 0xe7c29d4bcd845a))) (q (q (w 0x2ab40f7856317a7 0x17dc5e681d9039e 0x117c22a86a097ab 0x2f6654b825697af) (w 0xd9c5eb8bd50486 0xd141a4844d16c2 0x1b9436e85ff07ee 0x17f43288a550dea)) (q (w 0x2de21b3c089012a 0x17645dc8bd5937e 0x2a645e585930b76 0x23ec3d84bdb8bee) (w 0x23fa5eec7a30e4e 0x1c7c3d987ab104a 0xa1417e86b5167e 0x8ac5c848ff8b52))))))) (q (q (q (q (q (w 0x1e945d887a69723 0x2d840128bdd11fe 0x117c2f58aa7069e 0xd0c04983f717b6) (w 0x17f43288a550dea 0xd9c2288089012a 0xd9e041859b0b72 0x10642fb8ba315a9)) (q (w 0x1b4c29685cf0566 0x2d341b381ad099e 0x27c04184510806 0x17f43288a550dea) (w 0xd9e04480950042 0x1f742d4851309e1 0x17bc3d487d9120e 0x1f34237874089e3))) (q (q (w 0x13c42f989108b73 0xc52278c3430692 0x15e447a82b10262 0x4c61728bc11786) (w 0x23d63dd846f0e75 0x23fe29e851f09a9 0x24463e8846f0e89 0x4c42dc88f511fe)) (q (w 0x241c5cd87c28263 0x4c43e9872d0fb2 0x2afc5db81f30a9e 0x95427889e30702) (w 0x24c2cd81a704a6 0x25404489d70686 0xcac0108a550dca 0x17bc1fb8367080a)))) (q (q (q (w 0x81c5db41318be6 0x181412182511306 0xafc15a8afe89e3 0x2afc2788257061e) (w 0x278c1c0839b073a 0x19444eb8131174a 0x22404a80210bfa 0x4c61fb8367080a)) (q (w 0xc541c381390885 0x2b340e78163069e 0x14e40ef81d903de 0x90c12884cb1306) (w 0x18144eb857b0afe 0x842fe86510dba 0x84c0384163835a 0x14c32f8acd14be))) (q (q (w 0xad40ef81d91596 0x95c1878311057e 0x6b4197833302c6 0x24c2f785f30262) (w 0x185c52a86dd0d36 0x25404480210bfe 0x166c2088367080a 0x197a098c3f711be)) (q (w 0x16dc2fb853b175e 0xcb435085830b66 0xd141b28363089a 0x58e12981a707ee) (w 0x1f343938ba10f61 0x13c614780ec8623 0x2a9e390879d0f56 0x3b45cd828f0f41))))) (q (q (q (w 0xd0c2068a7116fe 0x1014195859b0822 0x1ed2538c02507ee 0x29c439587a709e2) (w 0x54c0128311154e 0x864107899103ba 0x15e432f891909ca 0x27c2fb85d10b6a)) (q (w 0xe6c1c185ff13ae 0x10144f18381157e 0x166c20888df0042 0x152c2b1420f87ee) (w 0x2ee2188cbcd0cbe 0x13c62dd85d917a2 0x1cda4c8ca8d0f5d 0x2f44538c7a108de))) (q (q (w 0x279a278c59309e2 0x164c2ec8bb9137e 0xa3c38b49e78b76 0x174c53889bf0642) (w 0x87c26c89e71322 0x164c27885470ac6 0x15642f58a991796 0xe6c55f84db041e)) (q (w 0x58c4f183810726 0x27c04181a704aa 0x1b7404a80890bfe 0xcac0108a550dea) (w 0x166c2088367080a 0x24c09883f711be 0x1323 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(12,4353823444801282973703),(19,756661917841694745),(22,454899300049461268),(24,596756922297747833273812451464),(31,828759099802067089),(32,554661821920322225003855773841),(38,30225949715258441121996806),(46,50778721769967954143027220),(57,1576312652513779742),(58,62871263855890825760325768),(62,10404368998033204142103),(80,17594266624019),(81,247715573369307155),(83,1787951594202193945),(97,19607857378574612615203997396513112068),(104,92365956767769),(105,138550545489972),(128,463926292258414633),(129,10404369016175280226331),(133,14161248411),(140,415979288813396001074234859540),(143,1315885539631986072193705512207365622913490965),(152,17281911289284880828658253687282663445),(165,57429843203460139597349006),(166,67102983767833649421140112),(175,391848903789715476),(177,19888212483243691545554129005423155720885401921737664846143509),(181,53328260309000),(192,725165861937872926),(198,17531416866987303042596868),(203,5132014198392055422232060360851604),(225,463926292795170823),(246,8892235973168326844552),(250,220455974060076),(257,9500652770470268142757704431429170540243304103940),(263,10601581193762999031043657905152973358527738746014000239686264622325841924),(293,3726634146296164982804),(294,14905230450026009223186),(305,9002857885317668872340),(313,34088551759894),(317,105007051751446),(320,1107991623487398038),(339,58033014422292546810249240),(361,9335065894779699314712),(377,1432179870104207390),(379,106115690315806),(380,1572989),(388,436901396495933460),(389,4353882009188624941076),(392,8032114010139774500102303992086569),(399,1139536614571647133),(410,292184680089834707102655045657),(430,1071984270166859976),(435,141573417261539335958105473204216089731093),(446,72846082639502610793832584),(447,12079800341),(451,224306412503116),(468,139101979844796),(482,8302007725051375820960),(494,36876591429803774273183794),(495,1085495067438293168),(496,20605062413339159585956242541011763204),(499,106115020038268),(510,5132016674272133992992610159100052),(521,1824010081726464031),(522,11732629165626513375262),(524,139104060407996),(527,999917878962077846),(529,1013428127551529110),(541,6376087572),(544,1270082716897075218),(546,131951596412952),(549,67708074096648892068585630),(550,30226798337545628379684885),(582,1126035161873916063),(589,237713202851742565558676144132),(592,138549740183592),(593,436901392335159304),(600,68010268698602296885641361),(606,213861857525859),(624,46857761528237877659098425386554589207),(629,8265132243054920433760),(631,8892344074403931488409),(632,76473339772181476568121372),(635,508966138433806372),(642,9335079376994097872926),(659,2515310973719803426268002782445572),(665,68726456885325),(672,9335178535360469369037),(691,869294242206547992),(696,68725986967620),(697,8892375604549595537584),(698,32989308690457),(699,3186971),(709,15973728446),(710,7084378434468954972183),(719,55531511889997),(721,391847256133115929),(726,130857387475127),(732,9335079443514820132892),(735,106113140752436),(747,1139548160853319868),(749,32989040255001),(750,1139516820744773780),(754,1135032463845720133),(755,16040198287),(756,74357719556396108056346774),(764,213856219611140),(765,53331817111572),(766,216055242866692),(767,218254266122244),(768,50581091942420),(769,213858904293420),(770,222652312633348),(771,3318039),(772,224851335888900),(773,436901396496162841),(776,3252489),(777,9500764294615695641006561732046626002703617163270),(780,3285261),(783,2109618216711164516482955071258630),(785,3219733),(786,3252501),(788,3318037),(789,141574580478012516496840492885108947304454),(791,833250047998459944),(792,68723033915421),(795,3350811),(799,3318049),(800,3350817),(802,3219749),(803,3252517),(804,3285285),(806,3350821),(807,3186983),(809,3252519),(810,3285287),(812,3350823),(813,216057927548972),(814,14757656497436332810258),(815,217707194990636),(816,213861052039244),(817,222105241501740),(818,224854020571180),(819,33852284393686771224117264),(821,3285297),(822,216060075294796),(823,220458121805900),(826,37479061866046405432672284),(827,92369178132567),(828,3350845),(829,8117378108542367334452),(832,1139537714217492639),(833,3350847),(834,3984965149811403989012),(836,3252549),(837,30226798351064124178899015),(838,3318085),(840,3187015),(842,3252551),(843,3285319),(844,76171218997798340651696200),(846,222657145061452),(847,218259904036963),(848,217709342736460),(849,224307217989731),(850,216060880781411),(851,222108194734179),(852,33853465129440271045066768),(855,3318097),(858,67707151313531662836170824),(861,3318109),(863,1139514621720789020),(867,3318111),(868,3984965149812410720297),(870,1801508028924248122),(871,1837536825943212090),(872,1819522427433730106),(873,3837377668281373466665),(874,1134992872366907445),(876,200662080077828),(881,18135842856281024290144260),(883,4353823448651587272735),(884,391848905400533023),(885,1040457421293019305),(886,32989040254996),(887,45084540575773),(888,5608368697541545656344),(889,8486403092793753395252),(891,544739560599215711433974284304),(893,1013398437112299536),(896,88307583774492318557949226395483902369995284593836038),(902,139104396042462),(908,833201119059836952),(994,7895931627206777421888),(1008,463922444504809545),(1009,463924093772251215),(1010,1098984424098472089),(1011,972895731106570438),(1012,29139205824534),(1013,391843406298685460),(1014,1126030763626070174),(1015,15973728467),(1016,8194816467083355486296141260275716),(1017,531458844581601302),(1018,391847256133115935),(1019,139104396026076),(1020,6174728212),(1021,999917878962176150),(1022,972895731106177177),(1023,9297884160865784561694),(1024,222855504012178968680335556614),(1025,833265447134036008),(1026,4353927054535982620742),(1027,139104597278908),(1028,869283249036984350),(1029,8892344075504718643401),(1030,7121159369465303056526),(1031,68009493660596985775947921),(1032,139102986444981),(1033,7121199885365986123828),(1034,58336500526041083188527134),(1035,299480553619404239331382698321395551813660),(1036,468429892154368036),(1037,8597047484457519939624),(1038,833250047998476328),(1039,1108013067185873097),(1040,10404369007379187195922),(1041,6641260247837418356766),(1042,8006751703237483102272),(1043,8006598580850152505374),(1044,139104597409980),(1045,531454995955310607),(1046,8892199941622327484576),(1047,626470203840285489743847989396),(1048,8006589573650897764380),(1049,30240126828564),(1050,972895730300870806),(1051,3320765255823988736044),(1052,1139548159443738805),(1053,869295894964723865),(1054,104465954168982),(1055,1013416029701980302),(1056,4612176961917619044372),(1057,9335160508864043335838),(1058,1139548159443640477),(1059,833250047327371304),(1060,6825997952930667626524),(1061,8560316189677018726536),(1062,1139543210634780829),(1063,139102986346653),(1064,8855252391033294995486),(1065,6641553030194527731764),(1066,725165861937872960),(1067,139102986403949),(1068,1139534415481462938),(1069,9335065933273479381197),(1070,12349530262),(1071,37387422310420),(1072,1013428677374107801),(1073,1139548159779184797),(1074,8892199942722040438944),(1075,84122773667870),(1076,118209849516185),(1077,23112503736857635227511900111902795349480446296085),(1078,65289410566464070132859025),(1079,139104731644126),(1080,3320765255821304053764),(1081,31435871794153345201283110),(1082,30226466255621554296102916),(1083,139103792046285),(1084,531458844581601318),(1085,3837377660034230853670),(1086,1139545962031309010),(1087,53331817308189),(1088,454903698095939604),(1089,1026930679088717888),(1090,3837314623934776664072),(1091,55531511889993),(1092,98966515687445),(1093,7121298999747529662621),(1094,3726571104149598183449),(1095,1026930678283411508),(1096,83015275585556),(1097,1026930678417629238),(1098,30240126828569),(1099,125357747904517),(1100,531479186016493606),(1101,88512363921416),(1102,8264956580673515601950),(1103,29140413874201),(1104,9334921799939567894556),(1105,100617461899414),(1106,391858252256043033),(1107,8194326240411312030649116459950098),(1108,391848905400434719),(1109,139104731644094),(1110,68009493773195773224362132),(1111,680108420758126662),(1112,68010194889103605864071327),(1113,134155989721293),(1114,68010194893611054185111712),(1115,76473782561672415852331212),(1116,68724979900436),(1117,23576857594774246954082331),(1118,4665518777507808689520197888180360),(1119,8523409192380991725769),(1120,1139534415212847287),(1121,6678423998692394975260),(1122,1076487316615069748),(1123,1126035161873891487),(1124,9334899279194195902532),(1125,35667149065317486306836487),(1126,1013431976446263389),(1127,9335065929974206242976),(1128,8412525993378137407508),(1129,8302007728900270194847),(1130,869299743522979870),(1131,463918595878494230),(1132,12953518263),(1133,68725315444756),(1134,16175128745),(1135,6308945942),(1136,15571148998),(1137,130857387614406),(1138,15973810407),(1139,1013428677844189334),(1140,1085494519158988998),(1141,3837283095438514528273),(1142,131956697014313),(1143,8855256897381701705751),(1144,4353927054535982620710),(1145,1013428677844287638),(1146,9335047906772287815708),(1147,8486367012868504215616),(1148,56631627399206),(1149,106115154256022),(1150,9298239956233342033961),(1151,1139543212245459140),(1152,68724980097053),(1153,10779689743259218551632912725239620562275203776516),(1154,138549068832798),(1155,16913399873),(1156,101167351980185),(1157,9297978755151536250903),(1158,106115154485398),(1159,100617461948569),(1160,9335133486711153885212),(1161,373841655125557252),(1162,563005483657699353),(1163,8892344075504718635209),(1164,31131979875570177766735876),(1165,139104731513022),(1166,15302631621),(1167,2393579367619369442409394106056708),(1168,50583038042137),(1169,64987179224159199817810068),(1170,7121262956098378498064),(1171,1842002486311985160),(1172,531458844581347347),(1173,72846304040972138493558980),(1174,88520819679252),(1175,72846304040963891955007641),(1176,66498041211150271177474100),(1177,139103120842942),(1178,76468395468301273791897641),(1179,247715573772001300),(1180,36876591420795475506798642),(1181,139102650900639),(1182,3837386691973973729321),(1183,468429891953041416),(1184,454907547728814105),(1185,160629894301343519389951444589643965808644),(1186,869298093987987615),(1187,4353710854812276613145),(1188,2361467001749538963486),(1189,4501537032622733484087),(1190,30224768984008543076139012),(1191,37887561912314423641079550191904268342),(1192,869298093987979421),(1193,37480832969667857997201452),(1194,4575283472122811891761),(1195,17282032998587809092419628023616159748),(1196,3984965149810598518789),(1197,13429788193594314162225),(1198,1837518131225501765),(1199,1139543212379848887),(1200,139103120580767),(1201,8412530502476195242009),(1202,6641386365669414961182),(1203,30239858483222),(1204,179776191578188),(1205,4353900032388126400519),(1206,4353900032388327940143),(1207,1139544859096817812),(1208,139101174407316),(1209,131953475461172),(1210,486445941273698340),(1211,1382806832369576643701433305282202998367371268),(1212,106115557138556),(1213,1010196854752323958964562223110),(1214,2535553770752728000226976734429188),(1215,869298644079050780),(1216,1139516820879220884),(1217,1819489987478298665),(1218,495452590638030889),(1219,302085782737004513073710735381),(1220,860252403705200678),(1221,123314123377391768384897028),(1222,11732683208822041722910),(1223,486445941273698372),(1224,141574081936401793223250210161954142748693),(1225,139101174431925),(1226,4612154448320146055213),(1227,468429892825489444),(1228,36557684765517801480435916491387731992),(1229,307042983687456031321362907180),(1230,7121271974299058536476),(1231,468429893161074765),(1232,224306882388046),(1233,9076798001593969074199),(1234,132506655113406),(1235,120959232548988),(1236,132506655056073),(1237,56631627014151),(1238,19647221428669554555518988),(1239,869283249305419806),(1240,4612154448318535409700),(1241,37782769240639187515318308),(1242,328785314934104084),(1243,7121132345661870997532),(1244,468396903785209861),(1245,8117432183076997267520),(1246,8117432183074782183452),(1247,12819292224),(1248,44531004028663239178086170507977293828),(1249,1098984424299995164),(1250,16913006689),(1251,1000293032796868319265371406386),(1252,4353679326865300643865),(1253,1139545961830031567),(1254,9335133491666339160270),(1255,19608202186965514929376544240745627652),(1256,4353895502396998729735),(1257,120411020517574),(1258,55531511422981),(1259,16321605477540953080250372),(1260,8302034751047723458720),(1261,1139548160853319900),(1262,468429891483254792),(1263,1080989266169634856),(1264,31905143430955530715434108274195464233),(1265,30225949719762040749342724),(1266,9999974487),(1268,50583038238745),(1269,1842020078028251140),(1270,8117436686677362835496),(1271,8892344075504450085024),(1272,8892344075504382976160),(1273,45084540575769),(1274,8892344075504718184593),(1275,1126035162947969246),(1276,137455128600798),(1277,4353872999243007352887),(1278,35737685082141),(1279,1139540462862344349),(1280,8892199939422498840729),(1281,65289115463598185789964436),(1282,64987179224159200287596694),(1283,1013430876934693024),(1284,139104798605500),(1285,869298094323605652),(1286,1085478024068374697),(1287,139103321890973),(1288,9335178535360469246045),(1289,1139544861244358813),(1290,8301904132363603345561),(1291,4353710854812477939737),(1292,8302034753246813757597),(1293,1139544862318461157),(1294,58336906516562834594365576),(1295,132506051010750),(1296,8302034753247350628505),(1297,1085491219684466848),(1298,869294245227503764),(1299,1013430876397371551),(1300,184665178586120209),(1301,65287897906419078578012247),(1302,557139515682738756138060742686),(1303,8117436687227991064630),(1304,1108005919353659542),(1305,9076798003793396162710),(1306,72846340934460285912645768),(1307,118210252169366),(1308,51682885648454),(1309,125906430894228),(1310,2398355985747239239697),(1311,65289410679062857581273238),(1312,12282224790),(1313,1139544858291314836),(1314,127006345199799),(1315,5839044630),(1316,130857454854342),(1317,1837528577726980174),(1318,132506722296006),(1319,76473782453559625508921365),(1320,549917076525237694159075903880708045045778),(1321,1013416031648350367),(1322,224853684822022),(1323,51682885230617),(1324,230277703491317079604182835206),(1325,131957436235919),(1326,391858251249369095),(1327,12027736547755672788998),(1328,990389512482585277066178412594),(1329,468429893161000996),(1330,68725315444761),(1331,139103322169534),(1332,139103322169407),(1333,7121298999747529662617),(1334,139104396042430),(1335,68725987008532),(1337,554661821809682296806736838804),(1338,7121298999746523029657),(1339,869295895300251801),(1340,65289410611503914898604180),(1341,9335178533710396399773),(1342,8892344075504449691793),(1343,59380540940324),(1344,8412584591855708831772),(1345,3837386693623106936873),(1346,76468284702263490812223529),(1347,3800484172986658922532),(1348,9334917245206341795870),(1349,454892702778163205),(1351,72846082666534654992187544),(1352,531458295094239270),(1353,35667149065299893718212646),(1354,69521499588933697965695072),(1355,4353872999243007352882),(1356,8412381892485524455448),(1357,9297717489193711812632),(1358,54429382639636),(1359,19608202258776616674080447321509773316),(1360,14462679751585358790686),(1361,3542202753600092471326),(1362,999919528229519510),(1364,2535548813250173215536938313891844),(1365,531472588476825619),(1366,1648378493358686247),(1367,15717068780756244143063044),(1368,10773348927599706152964),(1369,831924723608170158329017245737),(1370,16913399905),(1371,26296165952668867930267652),(1372,869295344739147926),(1373,12953510057),(1374,544751954634877799151530934302),(1375,30830486416546749686530052),(1376,391848903789715464),(1377,14905428604010761609222),(1378,9297992271997732044824),(1379,44863351597381040143491275976083636230),(1380,3320765255823652986886),(1381,7383104138712711144528213442920489),(1382,21761550277852453192908804),(1383,7121303483549437304856),(1384,15717068780757343856017412),(1385,1783478785128718412),(1386,16913006705),(1387,27203708962205362278154244),(1388,37782326469238524385746973),(1389,127005942538390),(1390,1108018015458091237),(1391,30830929165428868883472390),(1392,3837386668332997222408),(1393,4353895506245625225257),(1394,463904850171043881),(1395,3800308532600386084889),(1396,29138736037896),(1397,137454927274174),(1398,1842011282874712068),(1399,134152566505533),(1400,1098978926540300436),(1401,1139511323186634900),(1402,31133566525269388095316006),(1403,468429893160902701),(1404,25994783138088232987705348),(1405,3837386693623442481193),(1406,3837161484502867968005),(1408,37387422310425),(1409,32989308690468),(1410,8389353540),(1411,68726255476809),(1412,3837377666631099293704),(1413,37480242601799905253621788),(1414,468429893160738821),(1415,463926292795146247),(1416,3837283095438514528281),(1417,531476438915145753),(1418,15973728319),(1419,51682885427225),(1420,1159774876231794246943745608293071878906494980),(1421,35667149065325183425175590),(1422,4538430527368699109414),(1423,3837283095438648746001),(1424,4353900032388126728239),(1425,292172589835410787593466814505),(1426,139104060506341),(1427,4612217497065729179698),(1428,15052998078292933886030),(1429,807168341448865030987638505513),(1430,28412966728615186464415748),(1431,3837377657284981858309),(1432,139103321907359),(1433,4353859491194313760790),(1434,247615816176535532694516318212),(1435,1012670619247540833861540921348),(1436,106115020071065),(1437,36557684837319232445610054416601776156),(1438,1135007721478651934),(1439,8855328929686301212744),(1440,139104396026052),(1441,1031430429889437724),(1442,557140121178941004489805725846),(1443,67793143096009265356912377650185904169),(1444,105181121531399714988720156),(1445,19608202248872189333364267682101248004),(1447,4353873005292334759986),(1448,596755109130194667882508697616),(1449,1080963422814216220),(1450,1080916691489570846),(1451,3431445694425239535622),(1452,17282032998601409581726821136954605572),(1453,864791743835930654),(1454,864773596122628126),(1455,68010194826044964005470358),(1456,727940178934492589958258294790),(1457,292763115253374996),(1458,7896075758893232537752),(1459,9334872255941459755036),(1460,722988418703555085364703068164),(1461,12953510069),(1462,9335137989765655986204),(1463,1751952487889862727),(1464,3726535066004918345748),(1465,468400752277233669),(1466,529896674163372172710594920476),(1467,3837242545447534395399),(1468,12752183446),(1469,9297992278594801811480),(1470,400220582430492951235215441899464352120836),(1471,3894618830958646841596506479788041),(1472,8892344074401112858769),(1473,2018359013884303230914660841345192717371768853),(1474,544740771037740433985388118032),(1475,1098984424568430745),(1476,623988276365172657641778036752),(1477,9334921795540850491416),(1478,132506654941382),(1479,8523404677229511966792),(1480,1783457341564592145),(1481,292763115857453076),(1482,238717721305751572),(1483,141574413776843411592553894498010027589638),(1484,9334921788391072391220),(1485,72846230253987597116801177),(1486,305312625766226490633081906671747072067167767933263893),(1487,7383104138712711135507270292807700),(1488,4624946520986575453497407794880566),(1489,1802403342476576537509207024466729589567129052350456725510),(1490,48851238431118070454551571324933013510),(1491,108902321440297268943149516860191005523972),(1492,168799662134187121256359732244484675026994),(1493,17115838926879937729609419262651834372),(1494,76472675558837716051861558),(1495,34156139369251540314693640),(1497,9298244506567180255334),(1498,555407951364352095156116130939666591793156),(1500,9334903781686459678748),(1501,139103590645872),(1502,564567152966733295213676298264),(1503,594277715680523896082900647952),(1505,5132046383317860770441015628890136),(1506,8892344074403931463833),(1507,139102985781348),(1508,139102985683009),(1509,5111538646866837188148275777552408),(1510,1783487578738401321),(1511,65289115526649130328965268),(1513,13429788191944442880044),(1514,12282150976),(1515,217711691669582),(1516,35666927609797616320528420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1884193,get4 s1884193 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1884193 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2afc10782bb1231 0x8420289e30702 0xfdc2cd841111be 0xb2410349e78bee) (w 0xe741cd81d913ce 0x17f43288ba513c6 0x237c2cd84110042 0x81e2fb83f7080a)) (q (w 0xaec0ed8b911599 0x2e942ff820f13ce 0x8420285fd0ca2 0xfdc2cd841111be) (w 0x2b1a107c2070bee 0x8ac08282f102fe 0x81c10781f103de 0x18cc30e867f13ae))) (q (q (w 0xe0c1c085ff0c7a 0x17f43288ba513c6 0x237c2cd84110042 0x2f62103c3f7080a) (w 0x2f3456682430c3e 0x13c42a38563046a 0x1dbc10385eb1796 0x2e944f183930736)) (q (w 0x17fc04f80831322 0x17f43288a550dea 0x101404480950042 0x237c2cd841106ce) (w 0x81e049813107ee 0xa0c17e8b7f053d 0x1e6a107c5a916f2 0x8ae38e87a11742)))) (q (q (q (w 0x83c38f88550e71 0x93c068828505fa 0x16a40ef88df013e 0xa7e5bf871e841f) (w 0x77c012820f0455 0x83e0d684bf0126 0x27c1b38405040e 0x166c20881310106)) (q (w 0x46406888df07ee 0x82456681da8457 0x13c62ff865f1722 0x265427882bb1605) (w 0x22404a85f70456 0x4c40108a550dea 0x1014103832f035a 0x237c2cd841106ce))) (q (q (w 0x8ae1fb80d10232 0x27c1fb820f0809 0x34408c808311be 0x187e5668b60841f) (w 0x83c2ae823509ee 0x81c0d6832f0456 0x19441b384050262 0x237c20880210bfa)) (q (w 0xfdc2cd80950112 0x19ea098c11901a2 0x48a103c45113c2 0x7fc107c3150272) (w 0x5640db8ab1058a 0xb1415b89188457 0x2b34038813b062a 0x4ee0ac81df03b2))))) (q (q (q (q (w 0xc3c4c180fd0245 0xe4c1ce8abf0276 0x8ac5d289e30702 0x18140ac86510c96) (w 0x4c56889d70bfa 0x4c40688207080a 0x1e42f985ef060a 0x166c20880210232)) (q (w 0x29b209dc8df07ee 0xd3c0a2879505c2 0x2d5c3cc87970776 0x8403c89e10222) (w 0x237c1fb859b0822 0xb94175865e8457 0x84c56681dc85cb 0x43c32f814500b2))) (q (q (w 0xb940ac8315056e 0x3f44e040598bfe 0x16418789830462 0x8ac20288870666) (w 0x17fc30281590c2e 0x440d48ad113ae 0x17bc182813101a2 0x8408c80790be6)) (q (w 0x237c1fb859b0822 0x154c27940fd8276 0x13342d484bb0f2a 0x278420187890f2e) (w 0x17cc18281310232 0xfdc2cd84110686 0x83a115c0fd0276 0x16456682c5009e)))) (q (q (q (w 0x1660ac807903be 0x1641188b470c3d 0x275c30485fd0ca2 0x221c009833315a2) (w 0x4ec07e822b080a 0x237c03c84110042 0xfdc2cd85ef0be6 0x166098811901a2)) (q (w 0x4445ab83bb0289 0x2e6c3d540fd822e 0x1ebc38f87b50f62 0x9f4147871a8223) (w 0x1e8a09dc9bf121a 0x1e843ce87a71736 0x2b64088813b0e3a 0xd0c2fb85d10b66))) (q (q (w 0x101419586090dea 0xd945cb413b87ee 0xf742b1420f8692 0xe0c1c98abf0d9e) (w 0x17ac10789e30702 0xbc407e84050276 0x7bc0fe8201049a 0x192c0db8ab103e2)) (q (w 0x18242ff86050cfe 0x27c0088ad113ae 0x166c208802100f2 0x17da07ec8df07ee) (w 0x196432986f517ae 0xd241b78b610ac2 0x24c4378422b868a 0x26dc4cc427d854e)))))) (q (q (q (q (q (w 0x2cb40048b730456 0x166c2088021013e 0x114407e88df07ee 0x21aa115c7670806) (w 0xa9e5c5879110a6 0x17f438b86511746 0x1d9c115809108c6 0x8403c809f0106)) (q (w 0x237c1fb859b0822 0x228c38f422b81fa 0x1c5a172c78b0f36 0x17dc5e582e5054e) (w 0x182437a8083013e 0x8ac202820f0026 0xfdc2cd84110042 0x197a172c8df00f2))) (q (q (w 0x4dc09182cd057a 0x2b340de815700e2 0x4de2ff81df03b2 0xaf62da82bd0ba1) (w 0x17fc32f82cd0275 0x13c209dc2bd0bd6 0x4dc15e813b03de 0xe6c1ce8abf05ca)) (q (w 0x275c4f183810726 0x1014009820f15a2 0x1e404f80fd0456 0xfdc2cd84110042) (w 0xa9c5e540fd91be 0x1bd42fb8717068a 0x2b44304846316ae 0x8403c809f0106)))) (q (q (q (w 0x237c1fb859b0822 0x172c13e41378ece 0x114409b809112b2 0x4de07e88df013e) (w 0x1640988b990ecd 0x8ae5e585f68277 0x1eac3d988251255 0x9f63d7871f0f6a)) (q (w 0x1e5c447892f0f29 0x1e82153c32b0f22 0xcac153890d129e 0x1c6c486871c85cb) (w 0xb96195827d05ca 0xd3c25d8a51070d 0x4ec11585eb05ca 0xccc30486050dea))) (q (q (w 0x4dc20288870026 0xd0c01080fd097e 0x237c04f80790822 0x20c06883f70b36) (w 0x16602c81310232 0x51207ec3811691 0x51208cc2110426 0x4640ec820d0416)) (q (w 0x4c65d381dc8233 0x4de48c84f103b1 0x1b4c55f85cf01f9 0x24c20186c91506) (w 0x4ee52a86bd012a 0x86410d81570289 0x24640ee88f1159a 0x197c1c280ff157e))))) (q (q (q (q (w 0x16dc2c141578bfe 0xe1c32c81ce841b 0x1e5a10dc3450692 0x1a9c5a7422b89de) (w 0x10240d683991002 0xfdc1208833080e 0xdba172c3490b36 0xe541b3c87903aa)) (q (w 0x10dc367846505c6 0xfdc0d6844d0b06 0xf7620186bd0482 0x13ce0ec81b90cbd) (w 0x95c18782bf056a 0x20ac10e44f78482 0x250c4c182e70372 0x160c19688010b6e))) (q (q (w 0xb941ee844d080a 0xfdc1a283490a9a 0x182437286050b36 0x69c0d6824113fa) (w 0x10241cc89e287bb 0x7044e7454d880e 0xe0407e8b348abb 0x157432ccabf0ac3)) (q (w 0x6b40d383dd0a9a 0x17bc2f989fd09ee 0x17fc2cd83f70482 0x2e721eec6090d7a) (w 0xa9436744f7835a 0x1f72435c4371057 0x12fc542852b11c2 0x95c4358583089a)))) (q (q (q (w 0x2f5c2fb855909ee 0xfdc12083430806 0xd141b086f50b36 0xa9432f44f78692) (w 0x95c2c181b903f2 0x58c35381db03be 0x13dc202888706ca 0xfdc120834905ca)) (q (w 0x1b7430285ff0b36 0x58e1ee86090dea 0x13de41981ad0a99 0x14ae3d78a2d0e3d) (w 0x3bc25a848f104d 0x1c5c3b688278342 0xc8a470c31107a2 0x1c4c14d819b05b6))) (q (q (w 0x1cfa413c8270e5a 0xf4441387d3063e 0xaac2c184dd0ac6 0x9a4570802511c2) (w 0xb840d38241049e 0x1f0a18fc59b15c6 0xc94216883105b6 0x1d7a26ec1a101de)) (q (w 0x3ac259848f1142 0x68426e8325064e 0x62416d8324904f 0x20c63ab87d30e7e) (w 0x87c38b88a1904e 0xb842958bd3063e 0x3f454c8abf15c6 0x9042288bb50bee))))))) (q (q (q (q (q (q (w 0x1af430285ff0b36 0xf7430486f50dba 0x58c27b80930106 0x69c0d683f701a2) (w 0x1edc237852a863f 0x1362470c7af0e72 0x23f22e9c5930ba6 0x174c48587c310da)) (q (w 0xc9419380eb1142 0x1c5c41881a109ba 0x17c098821f11c2 0x156454c831103e6) (w 0x182437a809f0bee 0x17fc31e81790c3a 0x8644a1431185c2 0x17442bc85b509ca))) (q (q (w 0x2afc0e08ae30622 0xe041c9839b073a 0xc7c202832b13c6 0x9a40d681a704aa) (w 0x166c12080bd013e 0x13dc049808307ba 0x34405b80bf02c6 0x2f340ec431187ee)) (q (w 0x70432c431f9522 0x1af42ff85f7063e 0x1a9a18fc6090dea 0xaec1648583026e) (w 0x1814120831f0b8a 0x1d7c417872e863f 0x171619282ff09bb 0x19663af846f0e5d)))) (q (q (q (w 0xbfc3ab483185fe 0x202419285c51062 0x13042b1821f0e2e 0xb442ac82a50b06) (w 0x12fc15985f711c2 0x20c627884f28b8b 0xeec10185c50576 0x101455f8a5f0772)) (q (w 0x95c18f813b150e 0x20c04981790622 0x19cc1ee816309ee 0x17fc34d86f50c7a) (w 0x2f405b80d10c12 0x166c1fb8241017e 0x2540d588328277 0xad44c184f282c7))) (q (q (w 0xc461208257057e 0xd9a18fc1d510f1 0x119436783950556 0x24c35e8403086e) (w 0x21e410581dc86cf 0xe1c2db89430372 0xd9c2028365065a 0xd1412083f7034e)) (q (w 0x7e41b281de86cf 0xa9443582d1080a 0x9041fb836704ae 0x257420243678126) (w 0x160c1b38bd70b66 0x19cc1fb8241089a 0x1af42b04367868a 0x85c02f43dd8c12))))) (q (q (q (q (w 0x7e454884f0886f 0x13de105865e89e7 0x1d7209dc1630275 0x2eca2b0c75f0fee) (w 0x1dcc436c3431682 0xcac1b185630ede 0x8042a88b57080a 0xfdc0db8ab103de)) (q (w 0xd1432586090dca 0xd2405f80b70c0a 0xd945ab84049143 0x11042c148f183be) (w 0x76c028826f0246 0x81c2028365065a 0x17cc18782310626 0x18cc30b80bd060a))) (q (q (w 0xd2430286a70bfe 0x2cb41a288a111e2 0x2fc208813b00ba 0x34402c88df016e) (w 0xe1a187c59b07ee 0x91c19685830b6e 0x8945ab865f080a 0x1bd42ff830f0bee)) (q (w 0xd2430286a70c12 0x2cb41a288a111e2 0x2fc208813b00ba 0x34402c88df016e) (w 0x17da187c59b07ee 0x23c41878229045a 0x4ec02e8b2d1142 0x34405f86090dea)))) (q (q (q (w 0x10441a288df016e 0x8b61fb859b00b2 0x9bc2c185b315b1 0x118c202836516d2) (w 0x17459686a7045a 0x2dc302864b0276 0xd2446f80bf01a2 0xfdc2cd80590822)) (q (w 0x8b45ab8886845b 0x2cb405f80b7068a 0x104409d805d01a2 0x16446f83f70b36) (w 0x158c08f85f6845b 0xee44f1853b080a 0x70455f8a5f0702 0x1a6c1fb81b703b2))) (q (q (w 0x192c30486f50dba 0xc3e05f80b70c0a 0x41c566816d0245 0x278c1c083831632) (w 0xfdc2cd811f080a 0x2dc2ff8633017a 0x10b43794313817e 0x3b451582950f22)) (q (w 0x4c40a9829f0e2e 0x9420289e30726 0x17c5ab84db0382 0x2f404f8abf1632) (w 0x20c1fb859b0822 0x2dc2ff861d165a 0x158a220c8df017e 0x17dc22083b10772)))))) (q (q (q (q (q (w 0x7f410081ff0626 0x2dc05f86090dea 0x2cb418781ef03e2 0x166c46f83f70822) (w 0xe1436785828627 0x7041378abf0d4e 0xc3c0f8831303b2 0x2cb41fb859b0822)) (q (w 0x2fc05b86050c12 0x8d42fb430f91be 0x17cc10342358462 0x166c208813b060a) (w 0xc4e02c88df07ee 0x1e54220c5a50919 0x2af429dc7910e9a 0x114418987670e2e))) (q (q (w 0x278c2c184050b62 0x70413783810d4e 0x8d45668b691632 0x17405e830f043e) (w 0xfdc2cd84110276 0x181432586090dea 0x237c05f80d1016e 0x2c72187c22d00b2)) (q (w 0x7f40f785d10a9e 0x2b345c881d9036e 0x2afc58c82bd0382 0x10144f183810736) (w 0x2cb418785eb08c6 0x166c208813b00ba 0x182437285ff07ee 0x34405b86050c96)))) (q (q (q (w 0x8b402c88df017e 0x110c0878314861f 0x15740b6857b04da 0x197c123820c8627) (w 0xe1c18985f70a96 0x267c56681a916ae 0x261425d8ae103b2 0x1bd42ff8abf0382)) (q (w 0x87432f420d8c12 0x9b6123826d04de 0xc4e5df8b510e2d 0x152e233846b071d) (w 0x1f0c396880f0e21 0xc4a30ec09f1216 0x228630e83af0a96 0x2284478cb8f1529))) (q (q (w 0xa9418a815302da 0x2f413486cf0556 0x2dc05f86090686 0x166c20883b9070a) (w 0xadc18a48a187ee 0x6e4138816d0cbe 0x13140ef81d9159a 0x20c13688a10b06)) (q (w 0x8341dd83b90bfe 0x2dc05f822d061e 0x2cb408f84050be6 0x237c208813b00ba) (w 0xfdc02c859b01a2 0x9c40b68314823f 0xb1458481d9159a 0x2fc05b811f0352))))) (q (q (q (q (w 0x4ec02e80d1165a 0x237c1fb859b0822 0x47e187822d00b2 0x17543a685850919) (w 0x1e420b6c61d1072 0x1d9c2d8816d09d6 0x130c202858308a2 0x166c56681df098e)) (q (w 0x14b404188df07ee 0x47408b807082db 0xa545cc8798822f 0x34414f871701da) (w 0x4ec02e8083013e 0x16446f859b0822 0x14aa08ec02507ee 0x4ec05e80d11026))) (q (q (w 0x237c1fb859b0822 0xddc3b4429f80b2 0x1eba1bbc4ad0956 0xa7c1bb87251012) (w 0x131c0ef8025023a 0x5b408b84050656 0x17dc2b1853104da 0xec41dc83bb023e)) (q (w 0xd0c05e8269041a 0x104409d805d165a 0x1bd42ff83f70b36 0x2dc06880bf0c12) (w 0xc3c116805911be 0x2afc2a78984822f 0x1c5a08ec6090dca 0x18742a583130df6)))) (q (q (q (w 0x4741dc88f1075e 0x2f413485f30442 0x4ec02e80830686 0x8b41fb859b0822) (w 0x1bd408b8235061e 0x2dc06880bf0c12 0x160a08fc05911be 0x83613a816d8556)) (q (w 0x1ebc3c885dd0fa5 0x16ec22042218e4a 0x1d9c4b8874d0f2a 0x156c4c282210c3a) (w 0x45c11a811f0bee 0x17404180bd04d2 0xfdc2cd84110276 0x34405f86090dea))) (q (q (w 0x8b402c88df016e 0x261c2e84117861e 0x2d2c0ec85b3098e 0x166c2088abf0382) (w 0x6e415e865e823f 0x77c0ee81a9098e 0xa9c14a80ec846b 0xc4395426d9012)) (q (w 0x9413687210e52 0x47c1a7827d046a 0xd0c05e809f081a 0x17fc041859b0822) (w 0x12fc46f80bf016e 0x118c202832b0a66 0x47208fc3f7165a 0x2efa136cabf12da)))))))) (q (q (q (q (q (q (q (w 0x1c5214fc80916a2 0xa54194431394a6 0x1c92153c809054e 0x48a153c2a70626) (w 0x5f402882371042 0xaf42da89388627 0xacc1898b91048e 0xe141a7827d054e)) (q (w 0x47c10f899504da 0x118c29984050656 0x12fc08b85ef0bd6 0xd0c05e822d061e) (w 0x104409d805d165a 0x18cc30b83f70b36 0x2dc2ff86690c7a 0x34402c88df017e))) (q (q (w 0x9d41548122822f 0x1a45c882471522 0x2afc58c81c1159a 0x100c4f18381073a) (w 0x8cc10340698bfe 0x4c2028b73060a 0x104409d805d022e 0xfdc02c88df0b36)) (q (w 0x2af4513874c823f 0x47c3b382211012 0x20c05e80d10de2 0x11445b9821f0122) (w 0x17408b8013080a 0x237c2cd84110276 0x199208fc3f700b2 0x160c35585b51566)))) (q (q (q (w 0x115434f83870cda 0xf441ca811f17ae 0x10145b9834506de 0x9bc0e081b90026) (w 0x45c008800903b6 0x237c208813b00ba 0x47e2cd83f700b2 0x81e3a68b810f2d)) (q (w 0x2e0c37f86f70d6a 0x10441a182310466 0x8b622883f70b36 0x8b43b388171331) (w 0x2f404f80d1023e 0x76c0e08b730122 0x101422880110012 0x4ec02e81170026))) (q (q (w 0x16446f859b0822 0x8c416a411f87ee 0x19e435782b107b6 0x255436e86db0872) (w 0x157c0fd85391336 0x20dc31b84e0845b 0x8b4583897b0b9e 0xfdc202834506de)) (q (w 0x81c3c8422d83f6 0x8c41198b830dfe 0xbfc413420788a2 0x23841108abd0e9a) (w 0x237c04f86f1040e 0x886228821f0106 0x114411882070ded 0x1e44115878c840f))))) (q (q (q (q (w 0x1d9c4cc88091676 0x8b4110852f040e 0x2c344ac89970af2 0x7041378451023e) (w 0x76c20281b904e2 0x4c0088b730122 0x4ec02e81170012 0x27c05e80bf0822)) (q (w 0xfdc2cd805911be 0x7cc5d4405981a2 0xfdc400821b048a 0x2dc4004117865a) (w 0x45e1968021022e 0x1edc3d887f70f69 0x1ec45a087b4823f 0x2d043d3413b8f6e))) (q (q (w 0x1caa103c7a30f52 0x2f3c39687271682 0x6e409dc13b040e 0x17fc2c185b70cbe) (w 0x113412985f102a6 0x101c253808300f2 0x77c0d3811708a6 0xcc41b2836303ba)) (q (w 0x1044010809f0656 0x10bc1fb88df0b36 0x17d4206849d06c2 0x102452a89a0822f) (w 0x237c0108117080a 0xfdc2cd8411068a 0x2ea454b8258822f 0xfdc3458801048a)))) (q (q (q (w 0x268452a8409040f 0xd141fb845308b2 0x20c04f813a8437 0x16dc5c8413b82a6) (w 0x90405e858302ee 0x129c31d85f10276 0xcb440085fd0bfe 0x254226832b06c6)) (q (w 0x86c203840500f2 0x8443f81170bea 0xfdc46f859b0822 0x103424e8361085e) (w 0x13457e41178bda 0x2eac353413b93c6 0x19e416882a50b06 0x96c347868d034e))) (q (q (w 0xc122833904b2 0x90c10486128437 0x58c5ca825b03b6 0x278c026813b0356) (w 0x21fc20185f50436 0xfdc2cd84110042 0x1164229811711be 0x76408c81ce8277)) (q (w 0x4661218253020a 0x1b3c15782ab0289 0x298208cc1190b06 0x77c0e7825303e6) (w 0x4640b28acd03ba 0x17fc319800713ae 0x46603c85fd0ca2 0x86e3de8b8d0fa9)))))) (q (q (q (q (q (w 0x2cfc10d89db0d31 0x1b3c0f88bd30ac6 0x46412085830b62 0xec41dc83bb0d4e) (w 0x181422883430fc6 0x104401080790dba 0x2e4430f41198b36 0x19442ff824304a6)) (q (w 0x12940a2421b8bfa 0x160c36782af0556 0x181435389d70436 0xaac591421b80f2) (w 0x9042c186cf10d6 0xeec08c86a70436 0x295430289a10fc6 0x4ec2048079012a))) (q (q (w 0x1044010887f08a6 0x45c46f83f70b36 0x1eac47f87b48233 0x175c16d873a8277) (w 0x4ec3b9821b91fe 0xa3c02042218ede 0x2714485872d0e22 0x10604f849d081a)) (q (w 0x94c2c185b10442 0x2b340ee81df09be 0x166c4eb812f02ca 0x20c01083f710fe) (w 0x17c42fa809500f2 0x8fc192422b82a6 0x16ec10d874505b6 0x1dd4116c76f0276)))) (q (q (q (w 0x2b8c0bb82e100ca 0xcac43f822b017a 0xe0455f85ff0c7a 0x129c0a985f10bea) (w 0x8404a89e30726 0x1e408b859b0822 0xfdc20288df080e 0x8ae06880590232)) (q (w 0x59402085bb0441 0xfdc43f89d7025e 0x1060a985f10bea 0x161c2f18493071d) (w 0x147c1ef84d70b0a 0x242c3e187df0fb2 0x5dc1708065045a 0x10413480bd15c6))) (q (q (w 0x17c40a9822b043e 0xe4c55f84a70bea 0x278c31e83810722 0x1e404a832b0bfe) (w 0x46420384050106 0x166c208802110fe 0x16408b88df07ee 0x10602c85ed01a2)) (q (w 0x16208bcb6d167d 0x64c3a341198bea 0x1c5c14a83291192 0xfdc33d876712fe) (w 0x2400881df043e 0x100c06885f1165a 0x114408c804100ba 0x46602c845d08b6))))) (q (q (q (q (w 0x278c0ad8393094d 0x4c03c820f13ae 0x20e408f41778042 0x21b43da411f8cf6) (w 0x21b43cb42218f62 0x1c5c07882950f26 0x54c04f80830442 0x1f841b1842f094e)) (q (w 0x17d424e840d06c2 0x10142cd84110656 0x17408c88df07ee 0x3c606880590082) (w 0x2c64253816f1599 0x8864f183810726 0x8842f885ed01e1 0x4c0108b2d02ee))) (q (q (w 0x237c03c84050822 0x16406883f70b36 0x10608c804100ba 0x1e5a078c8c30e69) (w 0xb4208cc73514f6 0x1b743398b9f0be6 0x91412186090bfe 0x116422d8337040a)) (q (w 0x1024342825b04ba 0x5de0d6887f080e 0x1b4c10285f10a71 0x1b7422c84030d92) (w 0x237c010817714aa 0x8161fb859b0822 0x8860ef8b4716c1 0x152115cbd50f35)))) (q (q (q (w 0x2ee40c9812b109a 0x2f5438e87370f4e 0x51407c8bd50f52 0x7c40f782f10456) (w 0x129c52f80671596 0x884566806502ca 0x1a6c0d6809f13ae 0x19442ff867f0dba)) (q (w 0x1eca02ac0210bfa 0x19e3da8883171a 0x29b2095cb8d0ee1 0x1efc3a9814585fe) (w 0x1f72095c7730256 0x4ac3ef85e5171a 0x15405e8a8700ce 0x20c1a1887f097e))) (q (q (w 0x25404485f514aa 0x104446f802102ee 0xccc44381ad0b36 0x34402c8205080a) (w 0x1642f8804107ee 0xb5202ac0590bda 0x9c403e82b10bea 0x193c33c81cf017a)) (q (w 0x266c36b86dd0aee 0x7ec104802112b6 0x15fc2bc84bb0be2 0x2cbc586895903b6) (w 0x117459680090022 0x164068845308b2 0x237c02a805d0082 0x4ae1fb859b0822))))))) (q (q (q (q (q (q (w 0x55c0278af70245 0x229c07f85830b6e 0xe1c1ec84bb168e 0x56c25383b114be) (w 0x1ac434d860513ae 0x1d32027c0210c12 0x17743ca8797028a 0x1f745c687c281ff)) (q (w 0x19c38b80ff0fbe 0x17d41a18083097e 0xccc596804f017a 0x4ac4438405066e) (w 0x15402e80790822 0xfdc06880590082 0x18207fc8df0b36 0xbfc406858b079a))) (q (q (w 0x25e412f41458e9a 0x3e40a28157852a 0x15ec3b384430e2e 0x864566827500ca) (w 0x70408e8ae10a8e 0x1f8c5a38b4b130a 0x20c02780bd01fe 0x1642fa8887013e)) (q (w 0xcdc3048b2d0666 0x84020812b080a 0x3441fb859b0822 0x15402e88df00f2) (w 0x1642f680590be2 0x6ac5b184648083 0xe1c33786090d72 0x141423f80b50176)))) (q (q (q (w 0x2c7a027c4511776 0x12d438887c307a2 0x28f202ac9f509de 0x241436a8711027e) (w 0x54c0ca819f0316 0x1f4c39687df00aa 0x114423a840f009e 0xc541218982809f)) (q (w 0xb8416089fd02b2 0x16a435c891b08ca 0x14143d1869d0cde 0x81a02cc4511776) (w 0x3e63e1805d8696 0x1cb43ec87df1736 0xd0c1db80590fa6 0x11d42cd804f082e))) (q (q (w 0xcac20383990876 0x1d62027c3f70812 0x2eec07fc7a312c2 0x114423a8775023b) (w 0xfdc203804f08f6 0xd44fa870a809f 0x2ef43a0836f032a 0x2eec3e687270fae)) (q (w 0x11ec23f8059072a 0x11442018435023a 0x23d202cc09308ea 0xd2c400412b91fe) (w 0xcac5a04145865a 0x1dbc5dd891102b7 0x25843ce41658126 0x56c3b941778ea6))))) (q (q (q (q (w 0x10140b2847b01fe 0x16623a83f700b2 0xe1c20b80bb14a9 0x2241fb832d028a) (w 0x73e21689ee82cb 0x59623f847d02c9 0x23aa0f7c0c51481 0x27d425a871107a2)) (q (w 0x1d7c0b2840508a2 0x6540e787c303de 0x24c3a3847507ee 0x7c42fa87d283e3) (w 0x16439687a90fbe 0x344020804f0b36 0x11e435d80fc809f 0x14e44a982c10db6))) (q (q (w 0x10ec5c9825d132e 0x6b41fb84070d0a 0x8162378bc480b3 0x81e3d089610ead) (w 0x814110c18b0e5d 0x5de0bb8207039e 0x105c102c01b16ed 0x11f41c38a550176)) (q (w 0x1c52115c3f708fe 0x8ac0bb871d12c2 0x6b423a832f0666 0x25843ae422d8126) (w 0x8b4115823f8f4e 0x11d41fb89350666 0x257c3ad422d835a 0x1c343d2426d8e9e)))) (q (q (q (w 0x17fc0e1826d12c2 0xfdc49a833315a6 0x8b43b9847b08ea 0x8b604480950b36) (w 0x13b2153c01703b5 0x70c3ee85530a32 0xccc2f28ad30bfe 0x254a154c7d3097e)) (q (w 0x1b243698997057e 0x11e423b82a9080a 0x1f7c2d481f10fa6 0x166c116872d0f52) (w 0x22404a81ad07ee 0x166068804100b2 0x81420b801f054d 0x13e02c804e840b))) (q (q (w 0x1dba02cc185151d 0x3e402a42a79682 0x1cb43e981a1039e 0x3e619582a70f6e) (w 0xaa63ef8bbb0fad 0x1cb43d481ef0ebd 0x3e423d811d055f 0x10ec22883990552)) (q (w 0x11d41fb84070812 0x20a42d48bb881f3 0xbdc2c9853d1236 0x16e2154ca890a0a) (w 0x5945e1812b8256 0xcac04984750552 0x1ea40f887d28553 0xaa615482d58e5a)))))) (q (q (q (q (q (w 0x10142288bc705a9 0xaa61fb87730552 0x1144202815b047d 0x11d41fb811d01fe) (w 0x3e4154847b055e 0x91436c8b9e81f3 0x102412d8997066e 0x1d7a07fc1ad080e)) (q (w 0x7c43e981ef08f6 0x8b439687a90fbe 0x3e40d6820501fe 0x3442cd8041009e) (w 0x3e62f9804f87ee 0x3fe2d482fd1235 0x105a0adc7a30f62 0x21d4304805d0176))) (q (q (w 0x97412c81ab048a 0x17620f8c38707ee 0x56e2dd815b0b26 0x1f4c17e828f1429) (w 0x56c3db872d0f52 0x11d423f81f10566 0x13920f8c39908a2 0x15fc12282431232)) (q (w 0x9643d281ab034e 0x16a42d2854704ba 0x56c48d858b0566 0x8b623a8a8905ee) (w 0x1d7c2d480c50501 0x8b43db872d0f52 0x102421d845103e2 0x246a062c3f7080e)))) (q (q (q (w 0x1e820f8c5a9137e 0x2ee439b815b08de 0x11bc259415b83e2 0xa3c2d4827e845b) (w 0x1cb43d4823f85fa 0x24c0ad82818f6e 0x166c2f88475018a 0x3e4027804101a2)) (q (w 0x3e6015836c818b 0x292c0adc2450c11 0x1024342825b066e 0x105a154c1ad080e) (w 0xedc157c47f13ae 0x96c1548337048a 0xaa60d683f70812 0x14c416ac243026d))) (q (q (w 0x12ec53f843d0b06 0x105c1db8abf070e 0xcbc199822b13ae 0xaa452a8089012a) (w 0x166c1fb81ad040a 0x10d4569846485e3 0x1af41788405132e 0x2540448a550bfe)) (q (w 0x6b410282a90126 0xfdc2cd804f018a 0x17e2027c04101a2 0xf843598417016e) (w 0x202062c39908ca 0x13a435342f1816e 0xe1c0dc8583077a 0x18244a186cd05ca))))) (q (q (q (q (w 0xbc400386050a9a 0x166c0b182b90226 0x90412c843b14ba 0xfdc20384090732) (w 0x105a172c833034e 0x21d42ff805d016e 0xb94062847915a6 0x101c204843b0732)) (q (w 0x90452e859b02c6 0xc7c1b6405d87ee 0xedc1d983dd05c6 0x10f436584810d9e) (w 0x69c2ae86a30b06 0x24c2cd86e90622 0x2242ff860514aa 0xfdc1208a5d00ba))) (q (q (w 0x70455f42e582c6 0x105c189c279061f 0xfdc05e847f02ca 0x153a18fc0890482) (w 0x70457184e90432 0x262c2c1844d0d4e 0x9041c28383087a 0x1b3a1bbc6e507ee)) (q (w 0x13a435185830556 0x160a1dcc24110f2 0x75435182571056 0xf741b683b90382) (w 0x12041db83b3077a 0x162a1dcc6cb0482 0x2b8c27482e10a8e 0x160c22686a70382)))) (q (q (q (w 0xe141c1843d1316 0x295404984750772 0x90418f80890c0a 0xd9c18743bb87ee) (w 0xee405e841704f2 0x2954049824107ee 0x10d407e80890bfe 0x166c17283bb080a)) (q (w 0x17452a86bd0126 0x90452e81630082 0xc4a172c04f07ee 0x4ec3d8430f881e) (w 0x23bc34087da8277 0x86e09d876f0436 0xbfc189c55315d5 0x1edc3ef890b0fba))) (q (q (w 0x21e40e985630436 0xa94155855104ae 0x160c2d886cf03e6 0x1b9412082690d46) (w 0x8642f8854e83a7 0x74c0e08ae309d2 0xe6c2fa830f082e 0x1014195832d0726)) (q (w 0x11e423b8ad31342 0x29542ff86e505ca 0x11d402e80930112 0x29742cd81630082) (w 0x17602783f70482 0x5e433882030b89 0x13720e9c5f90c72 0x2b3c3ab86591012))))))))) (q (q (q (q (q (q (q (w 0x11bc3e7420385fe 0x16142d285d90e86 0x218210dc5bb0bc6 0x1f4c2f2890b085a) (w 0xf44101821b0e5a 0x17c2fb855903a6 0x9a41fb81b9155a 0x9040d68a87097e)) (q (w 0x23842fe861b0566 0x13cc43d405f865e 0x17c20b4203835a 0x1bd43728475061e) (w 0xfdc120832f0406 0xefc1de81d280bf 0xcbc18f805f0766 0x20c0d683f70482))) (q (q (w 0x22452a86f50126 0x265c21a846480bf 0x74c02f840483a7 0x1af404981ad07ee) (w 0x26842cf405f94aa 0xc4402f847915a6 0x22452a86050bfe 0x1740d6883304ae)) (q (w 0x13c120816314ba 0x10406883f70b36 0x20041578386809f 0x166c12289e30c12) (w 0x2d4240405d87ee 0xe1c33686090d82 0x13a40ea836c80bf 0x74e34786a30672)))) (q (q (q (w 0x80e0eb81d50439 0x1a1c25e81bd09d1 0xbcc101836d0672 0x11fc0e986830cca) (w 0x17c1d983bf077a 0x17244818583082e 0x96c12c81a70576 0x116c480859b00ba)) (q (w 0x10ec203845f0bde 0xf6a02ec3f70812 0xdb40ee82250446 0xd2c01586ab0376) (w 0x6ee43a866d106e 0x2d443d088fb0f5d 0x1dcc37b8b8510aa 0xce43448bcd1722))) (q (q (w 0x5c00f836d03ba 0xecc23f8417013e 0x69c12181bb076e 0x1a9a101c59b040a) (w 0xdb427483390d1a 0xecc1de8017003e 0x240c0dd8583082e 0x80c12c82bb0b92)) (q (w 0x166c02e8205034e 0x17bc22d84511202 0x102421d840708be 0x184c380405d87ee) (w 0x15fc12182c90412 0x96c12e81db03be 0x17400081ab0016 0x101c204843b08be))))) (q (q (q (q (w 0x105a02ec3f70b36 0x8ac4f189d7174a 0x15ec20185d10736 0x8142fe865104a2) (w 0x22404a83f704a6 0x2f5c4eb8b328357 0xfdc10285ff0456 0x6ee22f8089012a)) (q (w 0x166c12981ab080a 0x160a0d5c05d07ee 0x105c0a2844d087a 0x22404a816513ae) (w 0xbf43b2420387ee 0x246427285470b16 0x166c1a18abf0222 0x82642a81ce8223))) (q (q (w 0x1c7c39c87af0f56 0x16942a98adc844b 0x94e48c877104a3 0xa962d482fd0bc5) (w 0x1e843ce8925039d 0x4c45c882a50e3a 0x4cc09e822504a6 0x16d43b98111082e)) (q (w 0x17442f585b10af2 0x11d42cd81a704aa 0x1c2088c76f0bfe 0xec20b82130266) (w 0x13c45b0835503b2 0xaec1648663026e 0x166c240811104ae 0x19442fc860d0c0a)))) (q (q (q (w 0xe6c1ce85ed0bfa 0xce41c083830726 0x1a6c36585ef0406 0x2544808a550d1e) (w 0x166c1fb81ab0112 0xee02e84030656 0x161c2f182f70ecd 0x174429684d90b0a)) (q (w 0x44623a847d087a 0x21d433681651541 0x16943d24137812a 0x89417b82a50bc6) (w 0x16c42da8bcd0ee6 0x1a1c34484bd0b06 0xdb40ee84e90672 0x11fc20b8017003e))) (q (q (w 0x4dc1db83b3077a 0x4de1fb809508ea 0x1cdc3d082090f39 0x1dcc11282a50e3a) (w 0xe6c2e885eb0b62 0x1dbc0888137065a 0x17bc195890108ea 0x100c01d820504aa)) (q (w 0x1742cd83f70356 0x17b40688041009e 0x30420b403b809e 0x18b41db847f0223) (w 0xfdc52a8007070e 0xdaa003c089012a 0x50a09bc34b0056 0x414111820b02fe)))))) (q (q (q (q (q (w 0x1a7c2c185b5106e 0x8c1a8801d03ba 0x18dc05d84170036 0x1b0424083870c82) (w 0x166c1fb8bd70cda 0x7622f843508b6 0x1b4394829f0f9d 0x162c02981790aa6)) (q (w 0x1a7c17b86170c7a 0x170c3b98583044a 0x1eba082c4510bd6 0x4120bfc7a1054a) (w 0x105c00b801f09d2 0xecc1df83bd08fe 0x4dc2f7801d076e 0x117c0dd81a7000e))) (q (q (w 0xec202845b086a 0x17404a80890356 0x10423a80d10b36 0x761fb804f1202) (w 0x29fc2c1853505a9 0x10f420b8abf0976 0x1c4eb8887070a 0x254044822b0376)) (q (w 0x6b429982050552 0x3441fb859b003a 0x74a00ec04f0082 0x2dc1d983bd0c12) (w 0x240c2c1841700be 0x96422d845f0b92 0x101c20488330876 0x29742cd81631202)))) (q (q (q (w 0x13a201dc3f70482 0x82c098405d8382 0x14c4a181b910f2 0x17e430a8241034e) (w 0x17c2e4825680bf 0x17435185830b6a 0x11fc1b485ef02f2 0xedc1d983bf077a)) (q (w 0x116c201845f17ae 0x17fc52a859b1202 0xec04485f90c72 0x58c1fb824114ba) (w 0x18142f5837680bf 0xec52a81630112 0x166c1fb824114ba 0x1b2c2f68480820b))) (q (q (w 0x6ee2d287708357 0x250c10e82e10bc6 0x95c0d381d703aa 0xefc12084750b36) (w 0x82c0ec41a7877a 0xb2433181b910f2 0x16c42da81a704aa 0xdb402e86a30b06)) (q (w 0xedc1d983bd0672 0xc7c08281ab0702 0x1814347805f080a 0x34401d808914aa) (w 0x166c0b1804f0082 0x741fb824114ba 0x21ec10588788077 0xb2430286630372))))) (q (q (q (q (w 0x20cc12b80890576 0x58c52e803b035a 0x166c027801d0482 0xd945be401d87ee) (w 0x1fc01dc41711ae 0x1202027c3390c12 0x28bc3c4405f82b2 0x4163b38717047e)) (q (w 0x58e3928a8f0e55 0x1194090805f0209 0x1ae433686c108a2 0xab4151849f0cde) (w 0x13c001800f049a 0xe1c32586570d0e 0x10ec2cd869d0cc2 0xfdc20384090732))) (q (q (w 0x2c32a8b60809f 0x3044eb862d002a 0x11fc20b84e300fe 0x166c02783b7077a) (w 0x13e1fb84090afe 0x3e202fc64b0fe1 0x1a7419c83b70766 0x4102805f0d1a)) (q (w 0x10ec1cc804f000a 0xfdc2cd84070812 0x1ebc4088790809f 0x34402740c18fa6) (w 0x202027c01d0082 0x26b2040c0fb016a 0x6f411489831176 0x3c5b081db03be)))) (q (q (q (w 0x20430480150016 0x195c360848102b2 0x1a7433683871616 0x17cc5dd40b58732) (w 0x2d423f8a9b0a0a 0x8040ef40b588a2 0x7406880b481f3 0x1024020843b009e)) (q (w 0x192a027c3f7080e 0xdb45b483390d1a 0xecc20b8017003e 0x105a05ac001076e) (w 0xd2c0158b69003e 0x2d434e88750c96 0x114408240fb8002 0x101c1cc80fb009e))) (q (q (w 0x10400e84090876 0x13e2cd83f701a2 0xfdc082c49f080d 0x19ea027c041009e) (w 0x2caa0d3c4510be6 0x2ec558841706a2 0x2445ab8205026e 0x2c2c3258693010e)) (q (w 0x100c1fb869d0cda 0x17cc2288bc68357 0x74e5dd8504837b 0x1e643ec8b7b1475) (w 0x11fc07d887083ab 0x195c01d41d788fa 0x21d401dc0790c96 0x4c0eb841301f6))))))) (q (q (q (q (q (q (w 0x1da20efc47d08fe 0xcb43b9876f11fe 0x20c0ea83f703be 0x10142cd85f30656) (w 0xfdc04181d5037a 0x1d742aa838e8403 0x80e2d4896110de 0xfdc4eb820f082d)) (q (w 0x174c2eb42098026 0x81c23582030f4e 0x74c282832b0b76 0x81a101c08303aa) (w 0x7540e9820308ce 0x227439241d38106 0x8042f981d28407 0x11d41fb81bd080a))) (q (q (w 0x1e2a0e9c08303aa 0x1d9a100c78901fe 0x7540e982011716 0x8220e9c08308ea) (w 0xcb407d869d0076 0x4c43a83f70026 0x1cec0c581ce8077 0x1e720eac72f0e8a)) (q (w 0x21c5ab4207839e 0x10406881d2841f 0x1d320e9c04f003a 0x11ec23a878912c2) (w 0x1c7c48787508427 0x29aa114c9810447 0x1e6c14a82f705b2 0x17d4114871d0e9e)))) (q (q (q (w 0x2a6c23d80830426 0x34402781d308f6 0x2b7a027c01d0082 0x105c0e082491002) (w 0x2f423f88a90dd2 0x69c20341d387ee 0x92404041a787ee 0x151c02e408183ae)) (q (w 0x16942c587950de6 0x84e2dd848d05fe 0xcc406280810e9a 0x1e2c510842d0f1a) (w 0x1e4438d80fb034e 0x114421d84750b36 0xfdc20384090732 0xcc43158354818b))) (q (q (w 0x19b404086930006 0x11fc20b80fb1616 0xe6421d859b017a 0x2061fb84070812) (w 0x1d9a0d3c0b71251 0x2c0ed42299022 0x76e5558609002a 0x11440628bc90451)) (q (w 0xc8a062c3f7080e 0xa54115c2ff12f2 0x15448387b70493 0x62c23a8aa3076e) (w 0x1cb402ac7d30ebe 0xe6404080c50f32 0x101c204843b08a2 0x9443cb408187ee))))) (q (q (q (q (w 0x2afa062c7930f2a 0xdba126c013028a 0xe5455781170012 0x101422881ab041e) (w 0x7042f980c5049a 0xba445481a7037e 0x166c05e84170686 0xb645c340c587ee)) (q (w 0x1d8c2ca87670e2e 0x20423f847d018a 0x45e12887de818b 0x2da2062c0c50ee9) (w 0x94e0df81ab8036 0x2fc0df81ab082d 0x1d8a0d5c6450bfa 0x7041aa4255803a))) (q (q (w 0x1a1c12981db0d22 0xe0c4c583390c9a 0x1dbc2e982668553 0x2f2419585950106) (w 0x15fc4c4858a8557 0x70402e84e70a8e 0xabe2a184d8855b 0x10bc384818701dd)) (q (w 0x202077c7250eae 0x10400e804f0556 0x10120c3c25501a2 0x61e0c383f7037a) (w 0x45e3ec85f3022d 0x235c55582a90935 0x1f740dec1c106a2 0xfdc2cd840f022e)))) (q (q (q (w 0x1f7c28984d6822f 0x1f642cb87dd0be6 0x45c15682ab8f32 0x61c06284750b36) (w 0x13c04080130656 0x45e0688041003a 0xedc1de805d0555 0x61c2cd832b022e)) (q (w 0x45e020801d009e 0x2e2427788eb0f85 0x1541ca85f30fbe 0x45c2028451086a) (w 0x1cb43e9875f0316 0x3141fb81870f32 0x344020801d009e 0x1dc4128877281a3))) (q (q (w 0x3e42b141178ede 0x2ab432f8117179a 0x160c5b482470372 0x17fc2fc86a30c86) (w 0xd2c1b183650c12 0x1b7c240843d0552 0x3e61fb81ab0d82 0x86c2d286bf0f29)) (q (w 0x69c17081879236 0x4c23a80f9010e 0x4c1fb840f037a 0x21bc2a9877281f3) (w 0x86e3b881bd8b4a 0x6dc0ff81fd0245 0x5f410d8bcd03b2 0x91c1378b69006a)))))) (q (q (q (q (q (w 0x10f421f89e30b06 0x1a8c32184810706 0x17fc2fc863b0d82 0x2fc55b81ab0c12) (w 0x3e420b82ad00f2 0x4c201847507ee 0x1d34109878a81f3 0x48c2a582288247)) (q (w 0x2214012803501de 0x27c03c89e306c2 0xe041db80b5082e 0xfdc20680f9075e) (w 0x3be009808308ea 0x259c5c881f70ccd 0x94c59582470c8e 0x9340a28a5d040a))) (q (q (w 0x4c1fb81ab0d26 0x91c3238bcc81f3 0x1a4c52e82531656 0xfdc0d5824d028a) (w 0x204446a417d8026 0x6ac004836f11c2 0x1b040c382e1034e 0x2a8c2408461072a)) (q (w 0x1014228843508ea 0x10404080c501de 0xfdc027859b004e 0x74400e85c101a2) (w 0x14ac408853a830f 0x61c1db83b306d2 0x3bc20284510b76 0x7404080c501a2)))) (q (q (q (w 0x13c2cd80270082 0x61e1fb81d10b82 0x243418baf05e9 0xe7c1ca86cb048e) (w 0x12041398279155e 0xedc2078b571546 0x7041568aab1196 0x114421a811f030e)) (q (w 0xfdc07785bb080a 0x34406284750b36 0x742e0804f0102 0x3be0e880270082) (w 0x47e2ca896f0275 0x83209dc1cf0f2d 0x17c408f4187848e 0x11e43048387065a))) (q (q (w 0x20c02080ef08ee 0x47e0e880130656 0x2fc20b817d01f1 0x742cd83f7023e) (w 0x11dc23c85c1009e 0x3e60e8804101de 0x1d343c586810f29 0x5f64c68582823f)) (q (w 0x1a4c34d86a50d06 0x1a2c0b68ba8836f 0x6e40db8355065a 0x1ec55581a7082e) (w 0x47c07c8005016e 0x11d400e859b07ee 0x11e423d85c1009e 0x74402080ef08ee))))) (q (q (q (q (w 0x15fc10c827481f3 0x70402e84e70a9e 0x9cc21b813082db 0x17c40b6840f00d2) (w 0xcb41ce8acd02de 0x11e423d83870726 0x2abc02080ef08ee 0x6ac30d81db0dca)) (q (w 0x17e43218b6907ee 0x9c2cd8aab1196 0x13c00981c1003a 0x3e607c81d10b82) (w 0x5be2e088111379 0x6de55589b9012d 0x8360e0816f023d 0x11643308621036e))) (q (q (w 0x3e4202845108ba 0x9c00e859b07ee 0x11ec2e0804f08ea 0x104077847708f2) (w 0x8340ed40f983a2 0x117422c80fb1342 0x3e4203840908a2 0x11d400e859b07ee)) (q (w 0x11e423d85c1009e 0x74402080ef08ee 0x135a077c0ef0bea 0xcac19687c30a2a) (w 0x5f40d340f98b2e 0x76c30481b900f6 0x3ec0bec6830026 0x11ec1c38ad30d3e)))) (q (q (w 0x1f7207dc47708f2 0x17b43cc87d901f2 0x3ec0e880ef003a 0x74020859b07ee) (w 0x17b402740f983a2 0x101207cc1d101f2 0x1041fb80f9093e 0xaf432e40f983a2)) (q (w 0x1b742c180970a6e 0x19240fb84bd0c52 0x774321864b0c9a 0xac20b801f16d2) (w 0xae10280050696 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,19608039989595360046114819516798246918),(12,4353823444801282973703),(14,756661917841793065),(19,756661917841694745),(21,3451284361129965302699210909783497708596458474676534466561119103523807236),(22,454899300049461268),(24,596756922297747833273812451464),(29,723415726463328778294910778205316196098224543711713493013),(31,828759099802067089),(32,756661918311833641),(38,30225949715258441121996806),(39,50779459684774047973294121),(42,2810193373574635862024993958318774307552305182),(44,596755109204251893695933292696),(46,35667370430758767548620841),(47,1000285776880560203029144551428),(51,68916077493439759892652096),(52,5926221631185488231306662383636489833878735598978974284300292),(57,1576312652513779742),(58,62871263855890825760325768),(62,10404368998033204142103),(64,168797335985209355352089587228284358426644),(80,17594266624019),(81,247715573369307155),(83,1787951594202193945),(90,1315885540795222867401556191796951071764848647),(96,8265132205116064530484),(97,19607857378574612615203997396513112068),(98,168797335985209355352089587228284358483992),(104,415985333737669005947242553385),(105,138550545489972),(119,1139467887040978985),(120,5756059726129482072092),(124,257522359469544981961789218837),(126,12839492374438441771036),(127,139103120662711),(128,463926292258414633),(129,10404369016175280226331),(130,53332689960980),(133,14161248411),(136,46193066393285409878262970044423225350),(139,7517028452),(140,626473226191606412872996257820),(142,76472749435847519725076510),(143,76472749255698034656182302),(145,23112503776333713266013081579784502530077677133854),(149,626470505813377841595343765532),(152,9500652770468108066127486679072313332726499426308),(155,3837314620635906121735),(157,557140120477811589159167328308),(162,3320805786572240232466),(165,57429843203460139597349006),(166,67102983767833649421140112),(171,869294244153688188),(173,1842001388075270148),(175,391848903789715476),(177,549711876258714769718288056344),(178,292182564469627861854060797973),(181,53328260309000),(182,7423654102639543060800165913223209),(183,1139531664151019548),(187,5132046383923836295234780542517276),(190,37360951489811668600178488704364927834191550390278),(191,9224380965223540457526),(192,725165861937872926),(195,4353872999242873102374),(198,17531416866987303042596868),(203,5132014198392055422232060360851604),(211,531472588946726931),(213,534943489022271305158343104555215197716484),(221,2023526),(222,139103724879984),(225,463926292795170823),(231,8892344075503443116185),(233,160629063594765189498326057864061826359302),(234,557140118817482998941653123100),(235,10779734350194465729753547416247927484652175114244),(239,10779734350194465729753547416247936497899415003157),(246,8892235973168326844552),(247,12282224793),(248,139103120580672),(250,220455974060076),(256,9335052399374651277364),(257,8264956549334615441432),(258,35667148993257142550298631),(259,596755109204080727222875914294),(260,10779734332496126907723634034983879057898477862918),(263,418877648245268486),(272,8301759998481479745564),(273,7084373982546374148120),(274,596754201402524013875983253528),(276,139102986346560),(277,7121271974299864129660),(278,9335065933273478987933),(282,539028040499821355912048620606294956679176),(287,12953510041),(292,7121258451956042768508),(293,3726634146296164982804),(294,2069028635076556340179292817342470),(296,16175128805),(298,810740298883457065),(305,9002857885317668872340),(310,76473450421154808844435486),(313,34088551759894),(317,105007051751446),(318,4016402432051002484603970919071768),(320,1134975280113696792),(335,37388999989454663002172945302261268496),(338,137453853221047),(339,139104395755620),(340,88307583796793063922856475327046769366914743360888836),(342,67099736888644305443807273),(343,1139544861512933572),(350,563009333223710749),(361,9335065894779699314712),(376,26297162090371741957390355),(379,106115690315806),(380,1572989),(388,436901396495933460),(389,4353882009188624941076),(393,137455128600766),(410,292184680089834707102655045657),(430,1071984270166859976),(446,72846082639502610793832584),(447,12079800341),(451,224306412503116),(468,139101979844796),(482,8302007725051375820960),(495,1085495067438293168),(499,106115020038268),(510,5132016674272133992992610159100052),(521,1824010081726464031),(522,11732629165626513375262),(524,139104060407996),(527,999917878962077846),(529,1013428127551529110),(546,131951596412952),(549,67708074096648892068585630),(550,30226798337545628379684885),(592,138549740183592),(593,436901392335159304),(600,68010268698602296885641361),(606,213861857525859),(635,1783460090947706924),(659,2515310973719803426268002782445572),(665,68726456885325),(672,9335178535360469369037),(688,8449599664546737160222),(691,869294242206547992),(696,68725986967620),(697,8892375604549595537584),(698,32989308690457),(699,3186971),(709,15973728446),(710,7084378434468954972183),(721,391847256133115929),(726,130857387475127),(735,106113140752436),(749,32989040255001),(754,1135032463845720133),(755,16040198287),(756,74357719556396108056346774),(764,213856219611140),(765,53331817111572),(766,216055242866692),(767,218254266122244),(768,50581091942420),(769,213858904293420),(770,222652312633348),(771,3318039),(772,224851335888900),(773,436901396496162841),(776,3252489),(780,3285261),(785,3219733),(786,3252501),(788,3318037),(791,833250047998459944),(792,68723033915421),(795,3350811),(799,3318049),(800,3350817),(802,3219749),(803,3252517),(804,3285285),(807,3186983),(809,3252519),(810,3285287),(812,8302030215556687446044),(813,216057927548972),(815,217707194990636),(816,213861052039244),(817,222105241501740),(818,224854020571180),(819,33852284393686771224117264),(821,3285297),(822,216060075294796),(826,37479061866046405432672284),(827,92369178132567),(828,3350845),(833,3350847),(838,3318085),(842,3252551),(843,3285319),(846,222657145061452),(847,218259904036963),(848,217709342736460),(850,216060880781411),(852,33853465129440271045066768),(863,1139514621720789020),(867,3318111),(871,1837536825943212090),(872,1819522427433730106),(873,3837377668281373466665),(881,18135842856281024290144260),(883,4353823448651587272735),(884,391848905400533023),(885,1040457421293019305),(886,32989040254996),(887,45084540575773),(888,5608368697541545656344),(891,544739560599215711433974284304),(902,139104396042462),(908,833201119059836952),(994,7895931627206777421888),(1010,1098984424098472089),(1011,972895731106570438),(1012,29139205824534),(1013,391843406298685460),(1014,1126030763626070174),(1015,15973728467),(1017,531458844581601302),(1018,391847256133115935),(1019,139104396026076),(1020,6174728212),(1021,999917878962176150),(1022,972895731106177177),(1023,9297884160865784561694),(1025,833265447134036008),(1026,4353927054535982620742),(1027,139104597278908),(1028,869283249036984350),(1029,8892344075504718643401),(1031,68009493660596985775947921),(1032,139102986444981),(1034,58336500526041083188527134),(1036,468429892154368036),(1037,8597047484457519939624),(1038,833250047998476328),(1039,1108013067185873097),(1041,6641260247837418356766),(1042,8006751703237483102272),(1046,8892199941622327484576),(1047,626470203840285489743847989396),(1048,4415689118737930970432831653042667662799323140),(1049,30240126828564),(1050,972895730300870806),(1051,3320765255823988736044),(1052,1139548159443738805),(1053,869295894964723865),(1054,104465954168982),(1055,1013416029701980302),(1056,4612176961917619044372),(1057,9335160508864043335838),(1058,1139548159443640477),(1059,833250047327371304),(1060,6825997952930667626524),(1061,8560316189677018726536),(1062,1139543210634780829),(1063,139102986346653),(1064,8855252391033294995486),(1065,6641553030194527731764),(1066,725165861937872960),(1067,139102986403949),(1068,1139534415481462938),(1069,9335065933273479381197),(1070,12349530262),(1071,37387422310420),(1073,1139548159779184797),(1074,8892199942722040438944),(1075,84122773667870),(1076,118209849516185),(1077,1837536825943236669),(1079,139104731644126),(1081,31435871794153345201283110),(1082,30226466255621554296102916),(1083,139103792046285),(1084,531458844581601318),(1086,1139545962031309010),(1087,53331817308189),(1088,454903698095939604),(1089,1026930679088717888),(1090,3837314623934776664072),(1091,55531511889993),(1092,98966515687445),(1093,7121298999747529662621),(1094,3726571104149598183449),(1095,1026930678283411508),(1096,83015275585556),(1097,1026930678417629238),(1098,30240126828569),(1099,125357747904517),(1100,531479186016493606),(1101,88512363921416),(1103,29140413874201),(1105,100617461899414),(1106,391858252256043033),(1108,391848905400434719),(1109,139104731644094),(1110,68009493773195773224362132),(1111,680108420758126662),(1112,68010194889103605864071327),(1113,134155989721293),(1114,68010194893611054185111712),(1115,76473782561672415852331212),(1116,68724979900436),(1118,4665518777507808689520197888180360),(1119,8523409192380991725769),(1120,1139534415212847287),(1122,1076487316615069748),(1123,1126035161873891487),(1125,35667149065317486306836487),(1126,1013431976446263389),(1127,9335065929974206242976),(1128,8412525993378137407508),(1129,8302007728900270194847),(1131,463918595878494230),(1132,12953518263),(1133,68725315444756),(1134,16175128745),(1135,6308945942),(1136,475406455328093235577469763608),(1137,130857387614406),(1138,15973810407),(1139,1013428677844189334),(1140,1085494519158988998),(1141,3837283095438514528273),(1142,131956697014313),(1145,1013428677844287638),(1146,9335047906772287815708),(1147,8486367012868504215616),(1148,56631627399206),(1152,68724980097053),(1153,10779689743259218551632912725239620562275203776516),(1155,16913399873),(1156,101167351980185),(1157,9297978755151536250903),(1158,106115154485398),(1161,373841655125557252),(1162,563005483657699353),(1163,8892344075504718635209),(1165,139104731513022),(1166,15302631621),(1167,2393579367619369442409394106056708),(1168,50583038042137),(1169,64987179224159199817810068),(1171,1842002486311985160),(1173,72846304040972138493558980),(1174,88520819679252),(1177,139103120842942),(1179,247715573772001300),(1181,139102650900639),(1182,3837386691973973729321),(1183,468429891953041416),(1184,454907547728814105),(1186,869298093987987615),(1187,4353710854812276613145),(1188,2361467001749538963486),(1189,4501537032622733484087),(1190,30224768984008543076139012),(1192,869298093987979421),(1195,17282032998587809092419628023616159748),(1196,3984965149810598518789),(1200,139103120580767),(1201,8412530502476195242009),(1202,6641386365669414961182),(1203,30239858483222),(1204,179776191578188),(1205,4353900032388126400519),(1209,131953475461172),(1210,486445941273698340),(1211,1382806832369576643701433305282202998367371268),(1212,106115557138556),(1213,1010196854752323958964562223110),(1214,2535553770752728000226976734429188),(1215,869298644079050780),(1218,495452590638030889),(1221,123314123377391768384897028),(1223,486445941273698372),(1225,139101174431925),(1227,468429892825489444),(1230,7121271974299058536476),(1231,468429893161074765),(1232,224306882388046),(1233,9076798001593969074199),(1234,132506655113406),(1235,120959232548988),(1236,132506655056073),(1237,56631627014151),(1239,869283249305419806),(1240,4612154448318535409700),(1241,37782769240639187515318308),(1242,328785314934104084),(1244,468396903785209861),(1245,8117432183076997267520),(1249,1098984424299995164),(1250,16913006689),(1251,1000293032796868319265371406386),(1252,4353679326865300643865),(1253,1139545961830031567),(1254,9335133491666339160270),(1256,4353895502396998729735),(1257,120411020517574),(1258,55531511422981),(1259,16321605477540953080250372),(1260,8302034751047723458720),(1261,1139548160853319900),(1262,468429891483254792),(1263,1080989266169634856),(1266,9999974487),(1268,50583038238745),(1269,1842020078028251140),(1270,8117436686677362835496),(1272,8892344075504382976160),(1273,45084540575769),(1274,8892344075504718184593),(1275,1126035162947969246),(1276,137455128600798),(1277,4353872999243007352887),(1278,35737685082141),(1279,1139540462862344349),(1280,8892199939422498840729),(1281,65289115463598185789964436),(1282,64987179224159200287596694),(1283,1013430876934693024),(1284,139104798605500),(1285,869298094323605652),(1286,1085478024068374697),(1287,139103321890973),(1288,9335178535360469246045),(1289,1139544861244358813),(1291,4353710854812477939737),(1292,8302034753246813757597),(1293,1139544862318461157),(1294,58336906516562834594365576),(1295,132506051010750),(1296,8302034753247350628505),(1297,1085491219684466848),(1298,869294245227503764),(1300,184665178586120209),(1304,1108005919353659542),(1305,9076798003793396162710),(1306,72846340934460285912645768),(1307,118210252169366),(1308,51682885648454),(1309,125906430894228),(1311,65289410679062857581273238),(1312,12282224790),(1313,1139544858291314836),(1314,127006345199799),(1315,5839044630),(1316,130857454854342),(1318,132506722296006),(1319,76473782453559625508921365),(1322,224853684822022),(1323,51682885230617),(1324,230277703491317079604182835206),(1325,131957436235919),(1326,391858251249369095),(1329,468429893161000996),(1330,68725315444761),(1331,139103322169534),(1332,139103322169407),(1334,139104396042430),(1335,68725987008532),(1337,554661821809682296806736838804),(1338,7121298999746523029657),(1339,869295895300251801),(1340,65289410611503914898604180),(1342,8892344075504449691793),(1344,8412584591855708831772),(1348,9334917245206341795870),(1349,454892702778163205),(1351,72846082666534654992187544),(1353,35667149065299893718212646),(1358,54429382639636),(1359,19608202258776616674080447321509773316),(1361,3542202753600092471326),(1362,999919528229519510),(1364,2535548813250173215536938313891844),(1365,531472588476825619),(1367,15717068780756244143063044),(1368,10773348927599706152964),(1370,16913399905),(1371,26296165952668867930267652),(1372,869295344739147926),(1373,12953510057),(1375,30830486416546749686530052),(1376,391848903789715464),(1377,14905428604010761609222),(1378,9297992271997732044824),(1380,3320765255823652986886),(1382,21761550277852453192908804),(1384,15717068780757343856017412),(1385,1783478785128718412),(1386,16913006705),(1387,27203708962205362278154244),(1389,127005942538390),(1391,30830929165428868883472390),(1392,3837386668332997222408),(1394,463904850171043881),(1395,3800308532600386084889),(1396,29138736037896),(1398,1842011282874712068),(1399,134152566505533),(1400,1098978926540300436),(1401,1139511323186634900),(1402,31133566525269388095316006),(1403,468429893160902701),(1404,25994783138088232987705348),(1405,3837386693623442481193),(1408,37387422310425),(1410,8389353540),(1411,68726255476809),(1413,37480242601799905253621788),(1414,468429893160738821),(1415,463926292795146247),(1416,3837283095438514528281),(1417,531476438915145753),(1418,15973728319),(1419,51682885427225),(1421,35667149065325183425175590),(1424,4353900032388126728239),(1426,139104060506341),(1427,4612217497065729179698),(1428,15052998078292933886030),(1429,807168341448865030987638505513),(1431,3837377657284981858309),(1432,139103321907359),(1433,4353859491194313760790),(1435,1012670619247540833861540921348),(1436,106115020071065),(1438,1135007721478651934),(1440,139104396026052),(1441,1031430429889437724),(1442,557140121178941004489805725846),(1445,19608202248872189333364267682101248004),(1449,1080963422814216220),(1450,1080916691489570846),(1451,3431445694425239535622),(1452,17282032998601409581726821136954605572),(1453,864791743835930654),(1454,864773596122628126),(1455,68010194826044964005470358),(1456,727940178934492589958258294790),(1458,7896075758893232537752),(1459,9334872255941459755036),(1460,722988418703555085364703068164),(1461,12953510069),(1462,9335137989765655986204),(1463,1751952487889862727),(1464,3726535066004918345748),(1466,529896674163372172710594920476),(1477,9334921795540850491416),(1480,1783457341564592145),(1485,72846230253987597116801177),(1494,76472675558837716051861558),(1500,9334903781686459678748),(1501,139103590645872),(1503,594277715680523896082900647952),(1507,139102985781348),(1510,1783487578738401321),(1514,12282150976),(1515,217711691669582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1884193 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3425e805f0b05 0x4c01583390d0e 0xea015c205000a 0x2d42f5802b087a) (w 0x104013859b07ee 0x100c0e8804f003a 0x160c1b28b588057 0x82403c807b082e)) (q (w 0x74013859b07ee 0x160a02fc01303a2 0xce403d8687097a 0xec21e805f1552) (w 0x74020859b07ee 0x4c0e8804f004e 0x1e44eb403b8056 0xac01d8b3300bf))) (q (q (w 0x74401380130082 0x2da2015c3f70b36 0xee20b801f002e 0x2d61028ab11656) (w 0x17c07dc355082d 0x1b143228697016a 0xe0c19684810d82 0x166c1fb802b0702)) (q (w 0x74400e8041004e 0x4540a1402b8026 0xa5438e40b5821e 0x4ec3c6410f850e) (w 0x50e3c8871b10a6 0x25c15e8bcd022d 0x77432586470c52 0x105c00d802316d2)))) (q (q (q (w 0x1c20dbc0050176 0x17fc15e8acd1722 0x4cc09e8ad112ae 0x2e6c3ce407180f2) (w 0x16c40bf82a50e3a 0x1a943b9827d0b06 0x1ec349876f0bd6 0x105c1a1824d06aa)) (q (w 0xe6c1ce81b700e2 0x11f40ef8393065a 0x100c009802b08fe 0x11d42cd83f70656) (w 0x7407c804f0082 0xea015c1d1004e 0x189c3308649076e 0x1400080970c42))) (q (q (w 0x105c1db8aa28077 0xedc088407180be 0x194432b866d0c0e 0xc004801116c2) (w 0x1bfa001c03b00e2 0x1c638d885313ea 0x446557807b164d 0x444004801116c1)) (q (w 0x11fc5eb86530d3e 0x10d422f803b0006 0x13c015840508c6 0x9c00e859b07ee) (w 0xe07c81d10082 0xae14a880901d9 0x92201dc5eb022d 0x1cb43db875f0ffe))))) (q (q (q (q (w 0x9c00e803b0f32 0x44607c80ef03a2 0x7407c803b0189 0x4440e880270082) (w 0x17ac3da40038006 0x3e62da894a8077 0x1e6439681570f6d 0x744013801d0bda)) (q (w 0x1e6a088c08301de 0x15a426b41338446 0xc9c2cb88510b16 0x43c02084750ede) (w 0x202417b81d1004e 0xfdc23184050656 0x4f60e880270e2e 0x202439281910e29))) (q (q (w 0x4cc2f5813c82af 0x4f60e880270222 0x1c6c3c481ef0e99 0x74400e8027027a) (w 0x5fe10387a6827b 0x43c3b681a111b2 0x50c3b381b78e2e 0x4f40ef832d0bd6)) (q (w 0x11d4013801d0b36 0x101408881d10082 0x1cfa09ec3f708c6 0x270a0a1c1930342) (w 0x1dbc3b38597021e 0x1e2411f878a83b7 0x9c09e81db0e36 0xab209ec1d1003a)))) (q (q (q (w 0xaa424041db88ea 0x4440ed83b70692 0x101402081ab0d82 0x9c4dc8aaf08c6) (w 0x2aac46581d1003a 0x166c09e80030382 0x1a409841ab87ee 0xe4c1ce81350282)) (q (w 0x75c13988d7082e 0x2abc02083f7017a 0x74400e80271372 0x166c0e08aab1196) (w 0x2abc23184050356 0x70455588cb1372 0x742cd83f7027a 0x1a600181d1004e))) (q (q (w 0x10b404f88d70f85 0x2da401280f701da 0x26e446585f90c86 0x1ffc0e082951556) (w 0x1cb43db87d3018a 0x444034804f0f32 0x166c1fb80830006 0x744013801d0082)) (q (w 0x80c3c8400381de 0xa545a18a8080d3 0x31600188db0ece 0x66c07bc5eb02c5) (w 0x31439287130223 0x10423a8027081a 0x236c537876703a2 0xc1fb840708a2)))))) (q (q (q (q (q (w 0x3140e88254818b 0x13c0828080818b 0x7402083f7018a 0xe00181d1004e) (w 0x2714068404f8bde 0x3bc0018305009e 0x8fc3b2400383a2 0x105c1058b2a809f)) (q (w 0x16c0e180bb016a 0x2a8c41b86950bfe 0x4ea02dc59b0d42 0x20638d888f10a6) (w 0x9f205ac5530f4d 0x2ec20b8343036e 0x1a8455185ff0386 0xcac44385330b36))) (q (q (w 0x1db41fb84050102 0x10423a8003097e 0x3160e88027003a 0x31423e81b70265) (w 0x2044438091010e 0x17ac3b683f7080a 0x11d400184bf0bda 0x744013801d0082)) (q (w 0x77410f8326818b 0x5c17b8157021e 0x105c099805f003e 0x20406283b708fe) (w 0x17b42f5876d080a 0x9c2cd83f70122 0x7440208475003a 0xb3a00fc003097e)))) (q (q (q (w 0x6dc040405f95ee 0x1db44438405044a 0x7c2f685eb0ee6 0x11d400e802707ee) (w 0xc25f81d10082 0x1cfa00fc3f7080e 0x1c943c887af1672 0x97c16b8730818b)) (q (w 0x154c2d640d1821e 0x1c4068879b0f66 0x38c42a80f081a3 0xf4425784b50866) (w 0x2b7c1b080d111d6 0x1e420b8343076e 0x166c1fb840d000a 0x117c020843508ea))) (q (q (w 0x12ec2f587730106 0x31420185cb0992 0x7c228845b08c6 0x744013801d0006) (w 0x5c036829e80f3 0x5e40ab8417151e 0xecc1df847f00a6 0x186431e8225076e)) (q (w 0x189c31281370cc2 0x1e404b8aaf0c42 0x1dcc4ac84cf0352 0x103420185eb0b96) (w 0x10d423a859b07ee 0x118c062845f0082 0xc00f845108b6 0x5e0e88027003a))))) (q (q (q (q (w 0x1cea03cc2d70645 0x1c5c0a181cf1672 0x17ac0408773044a 0xcbc0208475018a) (w 0x118c1fb80170812 0x7425f801f08b6 0x5e00181d1004e 0x5a00fc17f0e39)) (q (w 0xa842e840178bde 0x1a0c0be82f50982 0x2b7c4bd847d087a 0x2aac0d381b90382) (w 0x101c299859b000a 0xc00b8405110e 0x74402083b707ee 0x6a427b81dc81a3))) (q (q (w 0x81400d824704e6 0x2abc3128a5d037e 0x2adc20b80d1012e 0xfdc2038405066e) (w 0x744013801d0b36 0x2a8a068c003002e 0x26c2071c83705da 0x2b7c19780e30352)) (q (w 0x105c0dc81c1076e 0x1405b8aab034e 0x5c299859b07ee 0x10421a845b0006) (w 0x8943da40ef83a2 0x43e59c81d4820b 0x204082815702c6 0x17fc5eb847f0bd6)))) (q (q (q (w 0x166c1fb840d040a 0x1144062804108ea 0x9c00e84bf08b6 0xcdc06880ef03a2) (w 0x412099c003065e 0x2f3437b8081021e 0x6e40bc81311722 0x14c1d983bf08fe)) (q (w 0x185c31e8bd70cbe 0x14cc02084750bfe 0x12fc22d8451018a 0x3bc0e88027003a) (w 0x6a4197833701a2 0xc09984c501f2 0x14e1fb859b002e 0xedc07182ef1545))) (q (q (w 0x2fc0df841704e6 0xfdc09981a900a6 0xc00b85330b36 0x104068843508b6) (w 0x1b9c551405383a2 0x744020859b01c6 0x31600180170a66 0x18fc036c17900d9)) (q (w 0x8da087c6630cce 0x15dc335863900da 0x43c158807d0c6a 0xefc23f841704e2) (w 0x6e406283b70766 0x240068b2f1372 0x14bc2e7857f155e 0x133410285c70a6a))))))) (q (q (q (q (q (q (w 0x9c00e859b099e 0x744020843508b6 0x14c20480d101de 0x36001801707ee) (w 0x25c20b8b6f0c41 0x10240068011156e 0x34421a80ef00a6 0x74020859b07ee)) (q (w 0x5c29981d1004e 0x3e4418400d8006 0x462ff84c10a6a 0x1742029c5ff1061) (w 0x132c0298579059a 0x166c1028011057a 0x9cc10b81308023 0x1eba029c1b912ce))) (q (q (w 0x1ed2036c7910056 0x16142c387b313ee 0x1b404082670056 0x55c4a2407d8e2e) (w 0x1c0a062c7af0eae 0xa5407587b514fa 0x31404080d184be 0x940ee821f1722)) (q (w 0x103c0b6871700fa 0x46c1eb8053013e 0x17442f582b3022a 0x74350847d087a) (w 0x131c04184bf08ea 0x14cc56986e10d5a 0x17fc32f81b90082 0x6a42cd84c501f2)))) (q (q (q (w 0x22e404380910022 0x342318887080a 0xc1fb81d1004e 0x1b43924053802e) (w 0x1ecc18987b480db 0x1b404087170056 0xb841058235004a 0x17ac2bd85b104ea)) (q (w 0x6e423184bf0ba2 0x204068807c80db 0x2f345c880c50e2e 0x45408d8131043e) (w 0x105c04f806d0566 0xecc1df847f0202 0x197c0dc8053076e 0x11d400e85ff15a6))) (q (q (w 0x20c29984bf0082 0x166c26280f90352 0x21c0488011098e 0x74401388871172) (w 0x3423183f7080a 0x2522029c003002e 0x17b44b3805b08fa 0xedc00d85d103ba)) (q (w 0x6fc20b82730af6 0x3e402980bf14ba 0x440d484c5098e 0x221c20280870122) (w 0xfdc00684631172 0x74401380410b36 0x17bc00180170a66 0xa045c58200801b))))) (q (q (q (q (w 0x5e16c825e8023 0x1e6a029c2010f31 0x1e2c38f87b715e6 0x7402084750022) (w 0x20c00681d1004e 0x3ea008c3f7080e 0x1b600280b71696 0x6a4595820b0cc5)) (q (w 0x70c20b824704e6 0x2fc52e81bf040a 0x1a7434a806d0bfe 0x166c23c847715a6) (w 0x25fc14a832280db 0x20608f879880fb 0x2384378815700fa 0xb841db8adf08fa))) (q (q (w 0x69c04384170382 0xfdc00280b71556 0x2bd203ec4750b36 0x26140e08187082a) (w 0x1d7a062c59b0976 0xa544c980d18456 0x1d9c040871702ae 0x20623a83f7018a)) (q (w 0x20423f847d0d41 0x202062c3330cfe 0x38c32d847d0cfa 0x6a41db8b2b0416) (w 0x70c20b824704e6 0x2fc52e81bf040a 0x166c06286950bfe 0xccc19b806d00fa)))) (q (q (q (w 0xfdc2038887080a 0x7400680110006 0x460e880270082 0x14c3b383e70e2d) (w 0x10400e800d08ea 0x42029c1d1004e 0x1b60e88041093e 0xd2c03ec20f0811)) (q (w 0x105c21687c30bca 0x15405e847f0966 0x159c14a84611326 0x12fc23a859b07ee) (w 0xc0298041086a 0x30401387170342 0x34008845100da 0x20ba02ac1d1003a))) (q (q (w 0x20c107873505b6 0x23ac468847f00e2 0x1e34091888f026e 0x288425a842d07a2) (w 0x1c5c0d080550f32 0x10423a80270b36 0x3040018053097e 0x34008845100da)) (q (w 0x2d2a029c1d1003a 0x4040e1899f161a 0xc2cd83f70976 0x1e2c11487b680ab) (w 0x1144006801d00a6 0x17d4008c1d10022 0x1b6006877480a7 0x17541f583e30a89)))))) (q (q (q (q (q (w 0x1c62ca85bb095e 0x1a41698af10ec9 0x8cc59540698b2a 0x2ec3d28417037a) (w 0x2d9c04385ff0386 0x101c02984750b36 0x1a8434a8337110e 0x44202833308fe)) (q (w 0x10423e800307ee 0x101c0418af103a2 0x1a438b859507ee 0x20c0298027003a) (w 0x1b41fb81d1080e 0x2061f5897280d3 0xc5416282b700b5 0x1bfc39a8231010e))) (q (q (w 0x12dc0a9819f032a 0x10b448d82e10102 0x1e342d4847f08fa 0x1e4438d878912ca) (w 0x9c00e806d00d2 0x14c006804108ea 0xccc19b8887080e 0xfdc0e88011080a)) (q (w 0xcbc1b4405b8006 0xecc0c585f3003e 0x11d4551874f076e 0x224c2168070803f) (w 0x16943d284bb0992 0x14b400f812f1086 0x2d9c2dd84610baa 0x114418284bf08ea)))) (q (q (q (w 0x12ca00fc595086a 0x99445180dd01c2 0x7c034c28b0b2a 0x44001806d0eda) (w 0x14c02d84510e2e 0x744013804108ea 0x1c64628794803f 0x3164cf84bb0be6)) (q (w 0x2062168081095d 0x223c09b820f11a1 0x31458580810f1a 0x25942d4847f10de) (w 0x7c3c887990f12 0x9c00e83f70e2e 0x3400184bf08ea 0x10d422880530022))) (q (q (w 0x7e0e8804100b6 0x2a8c56f81bf1151 0x221c00f805300aa 0xfdc00884050666) (w 0x74402083b70006 0xb8c0fa86c480b7 0x1ba413b848105ce 0x6a4204857f156e)) (q (w 0x265c199899f035e 0x742cd83f71616 0x14c008800d0006 0x7440208435003e) (w 0x7440138716801b 0x316029876c8103 0x8b206ec5f303a9 0x2c5457a40e1885a))))) (q (q (q (q (w 0x11d44c281c10a8e 0x1efc0e787da81d7 0x3be0c585f3037a 0x3bc3ad85f30379) (w 0x7c020847501d6 0x204001888700da 0x74400883f7018a 0x11f402d84168103)) (q (w 0x166c1fb8081017a 0x16e00f81d10082 0x11845ab81d30811 0x22a400681a7037e) (w 0x166c1fb847f05d2 0x16c21a801f0022 0x21ba006c1d10082 0xe9445b85650376))) (q (q (w 0x16542ea818b096a 0x169442140818b76 0x9a418280810eb6 0x12fc029876d0e2e) (w 0x114421a8055001a 0x4400f806d00b6 0x9c02084750006 0x154c4b9400383a2)) (q (w 0xc3ca85a510de 0x1b402d843500aa 0x440208475003a 0xe1a001c01f03a2) (w 0x10140428333166e 0x166c1fb89d5080e 0x105c00d84a2801b 0x1a841c385ff13d6)))) (q (q (q (w 0x101c20280850666 0x11e42cd83f713aa 0x1cb2008c71708ee 0xbfc03c401d8bda) (w 0x1e200fc1850526 0x2d7414982f7135e 0x22c127809f01e2 0x2aec05a858a804f)) (q (w 0xc04522404185ee 0x1563ff80d080a7 0x2a8c1db8027082d 0xfdc20384050666) (w 0x7cc0e440278b36 0xd44302818d0cae 0x16e25d880509ca 0x7cc10a8b0f0319))) (q (q (w 0x2cdc372805b0a9e 0x160c4ea840700f6 0x12ec001859b07ee 0x12ec02d858280db) (w 0x1b6127806c80b7 0x151c56a82f70b15 0x2754203807b00b6 0xc2cd83f70b06)) (q (w 0x16e127806d0976 0x1d443cd828900a5 0x152020c7710082 0x1042f587b70526) (w 0x9c1c2843d00b6 0x4433b871708ea 0x1f4c00f8746804f 0x9ac58d40418ebe)))))))) (q (q (q (q (q (q (q (w 0x174429a891f0cc6 0x1814123867100be 0x12ec1a885830bf2 0x8ec3b940538162) (w 0x9cc0a982e1064e 0x25f400c802301b2 0x166c149804100a6 0x22944ea80b1049e)) (q (w 0xccc20380850116 0x1563b383f7080a 0x17ac02dc0410f6d 0xfdc203808b00aa) (w 0xccc1db8aa3087a 0x9c38b8405114a 0x4633b83f70022 0x9e16b819b1059))) (q (q (w 0x1dcc013892116e9 0x4bc1fb840d0eda 0x2d942f587a880ab 0x1c5c097840d00aa) (w 0x3419a40558cee 0x17e2cd83f7110e 0x1d9a036c51b1499 0x11ec38b805f00aa)) (q (w 0x46008847d08fe 0x1e5c0c1828d10c9 0x23c444874d0f12 0xbdc00e83090be2) (w 0x2b2200ec0110cee 0x904199805594ba 0x1cb438d857114de 0x23c069407987ee)))) (q (q (q (w 0x11dc23c80790612 0x1e2c305871e80f3 0x760088079003a 0x101c0478abb0f11) (w 0x19dc1fb871700f3 0x17ac0298070816b 0x2a8c17f843d0b16 0xccc1db87990e9a)) (q (w 0x2294047808b010a 0x1c5c4ea8407080a 0x11d42cd83f7016a 0x1c7a00ec01d0022) (w 0x1c72029c78b13d2 0x101a038c71911b2 0x90452e85331592 0xc396871b00e2))) (q (q (w 0x1e2038c3f700a6 0x11fc23e807100be 0x19dc0088053003a 0xc250401187ee) (w 0x1d7c50087de803b 0x17c400188030bda 0x1d2202fc011003a 0x1c63b9823b1076)) (q (w 0x1d8403885eb01a1 0x200c02f80cf02ae 0x297202fc0110006 0x17fc17b80718482) (w 0xccc0c98ad3064e 0x25404485710e5e 0x20ec3a6875f0126 0x17c41fb87730476))))) (q (q (q (q (w 0x7602f8011003a 0x1e1c120853300a9 0x7414c862f0e32 0x44067800307ee) (w 0x763fc847708f2 0x1d5c45688870ea5 0x55c3b9823b1076 0x1f0a02ac083019e)) (q (w 0x221c2f587d3115a 0xc1fb876100aa 0x44067801d02ae 0x73c3c240558106) (w 0x1dfc44385eb0efa 0xc1fb82990f0e 0x17e067815708ea 0x1e63a68a010f2d))) (q (q (w 0x7402f8055080d 0xda200ec01107ee 0x1eaa02ac3b70766 0xfdc40188ad110e) (w 0x17e0c580030ef6 0x41205ac3f7110d 0x1e2c04980b50bd6 0x33c23a808300be)) (q (w 0x271420387510f5e 0x441fb801d0f6e 0x17e0388a54803b 0x1db205ac0030ec1) (w 0x221c3b440c58342 0x34e3b688ad01a3 0x200c05a83f7018a 0x3163fc80830006)))) (q (q (q (w 0xfdc42989010285 0xfdc06840eb88f6 0x101c3b68083115a 0x34623d83f701d6) (w 0x20c45688870f85 0x1f4c0d084070fa6 0x31405a83f701a2 0xa64008801d08f6)) (q (w 0x28d2062c011016a 0xcac068c0450a4a 0x221c20287ab104a 0xd0c45740eb8f5e) (w 0x10b4022837d01e6 0x17ac07587b481df 0xc3db877b07ee 0x28d448e84ae81d7))) (q (q (w 0x3aa078c52507d6 0x4400e847b018a 0x22c16b87448023 0x76041872b1416) (w 0x1cb4505808b12fd 0x19dc04185ed018b 0x1cfa075c3f7080e 0x1c9404580fb944a)) (q (w 0x28ec3a041058106 0x7401387170116 0x41404182930bd6 0x4404180c50cee) (w 0xfdc20380eb0cee 0x741bf8716803b 0x1dba00ec3f7080e 0x24c0a140279476)))))) (q (q (q (q (q (w 0x14840f340c590a6 0xa643b9823b0ede 0x46008801d016a 0x4400ec5eb0ee9) (w 0x2ee444540118ece 0x3ae39b82f70e9e 0x20c0068017023d 0xa4c006811e802f)) (q (w 0x3633b8717002e 0x5e0388a551651 0xfdc006808f0e3a 0x11dc20385bb054a) (w 0x441fb847b08f2 0x16544e1400d88ea 0x43e0458763020b 0x20c3c881971111))) (q (q (w 0x454149810e822b 0x19dc23a840d0e2e 0x65c389410f897e 0x43c04780930e4a) (w 0x12fc23a840d0106 0x441fb800d080e 0x43e1498026801b 0x43c3c985f10231)) (q (w 0x20c38b808b011e 0xfdc20385bb0cee 0x2222087c011001a 0x20c3c9879107fa) (w 0xb645054115811e 0x101c0418717022a 0x11d41fb840d021e 0x3600686770022)))) (q (q (q (w 0x21c3bb862f0209 0x2b4c1c385ff14aa 0x201419b833306a2 0x16942a384050f06) (w 0x1d2c17f891b0b16 0x11d4001859b07ee 0x21e23b847908f6 0x1d8c049801701d5)) (q (w 0xfdc04382991326 0x442dd82a5001a 0x11dc23c847b08ea 0x34a00bc3f7080e) (w 0xa640418993018a 0x31614c8992810f 0x5c05a8087080d 0x5e008800d07ee))) (q (q (w 0x1d2416d82ff14e9 0x1d8c43f80878e62 0xfdc23d80b5018a 0x284a069c011001a) (w 0x1dbc398859305b6 0x101c3b180930eda 0x5c06980b5018a 0x36006801107ee)) (q (w 0x164c4378565105d 0x16ec2ec84190b0a 0x343b34011896a 0x1e24047871c801b) (w 0x1c54047874c802f 0x17e1fb805e818b 0x34e304801b082d 0x3ae14582890ced))))) (q (q (q (q (w 0x2b02082c5f50019 0xfdc04280ab01a6 0x2bb420b40d38b36 0xba405e88a9034e) (w 0x1f0a087caa3070e 0x3b44568025110a 0x105c3af809f0316 0x166c1fb83b708fe)) (q (w 0x135a08ac0030f0e 0x17bc3ba41198a2e 0x29e208fc00d0237 0x137c0e54123885a) (w 0x9dc13c82e70263 0x34c1c34133881e 0x23c3c841379546 0xc0413f413b8e4a))) (q (q (w 0x1b43ee413d8b52 0x231a0a0c3430692 0x2afc2d2802304f6 0x5c437c41438e86) (w 0xde4012804301b2 0x218c39d852507d6 0x229405883430eda 0x221c33b85bb16ce)) (q (w 0x101419584070116 0x17d45a985f507ee 0xfdc38b84070116 0x13520abc11f001a) (w 0x11140b1c5210a7a 0xfdc39384050656 0x55c33b811f001a 0x1654521873e82db)))) (q (q (q (w 0x262c59b814282f3 0x2c41fb88a50b36 0xd2408c874282fb 0x218c3a0872f02fa) (w 0x16541c1847d02f2 0x5e61fb88a50b76 0x5145a9812b16d9 0x47c5b388a502f2)) (q (w 0x22c00980830bea 0x10141958407010a 0x2292095c3f7001a 0x22c5b3812b076e) (w 0x55c0b685f5080e 0x19dc08f800d07ee 0x101c04182648257 0x16541fb812b01d6))) (q (q (w 0xb8c4e3412b823e 0x1ec0d384170266 0x1604b8ab7000a 0x43a03dc34b082d) (w 0x22b204bc47f08fa 0x43e397873b0316 0x9920abc59504c9 0x55a0b6c595052e)) (q (w 0x2d414b811f0106 0x10b4068412b8256 0xfdc095840681a3 0x3c621680f08257) (w 0x5e6395808f0f2d 0x222438980930e35 0x1e4c047872682fb 0x314199809682ff))))))) (q (q (q (q (q (q (w 0x2a3c3fb818502fe 0x5f423785f302f2 0x103400b85f50276 0x4c08f84750b36) (w 0x340958407080a 0x17cc5d6401787ee 0x11bc062c4b3085a 0x1e840498737032a)) (q (w 0x101c20284750f12 0x5c1fb800d0256 0x38209dc105023e 0x1e4444780e1832a) (w 0x1dfc070877c82f3 0x1f4438687ce81c3 0x20140bec09f0246 0x11d41db83bd082e))) (q (q (w 0x12ec0be841682ff 0x2a8c21e85830266 0x4ce374847502fe 0xedc1de88050395) (w 0x1b4455181f3030e 0x5f632b8583087a 0x4cc3dd88f50021 0x131412b82b30be6)) (q (w 0x166c44380e102fa 0x47c2e084750006 0x1b2c039810d0106 0x1c4302865700be) (w 0x101c04484050026 0x904374818107ee 0x5c082800d0276 0x101423a81790ede)))) (q (q (q (w 0x47c00b83f70256 0x221c06e4011820a 0x24c37487410e7e 0x11d400887630482) (w 0xfdc006812b080e 0x4609d8105002e 0x1d8a009c0bf00f5 0x88439f40178256)) (q (w 0x17cc3c240738302 0x1dfc399846f0fee 0x11bc5dd40dd8006 0x4cc0b187448267) (w 0x24c06e85f30eda 0x47c0828011002e 0x3420384050656 0x9b43ae401187ee))) (q (q (w 0x3760478716802f 0xfdc3b18105880e 0x1d14077873a8267 0x1db40ca88490e66) (w 0x166c1fb807302ca 0x3be049808304d2 0x19640bb88870239 0x22b208ec5c10eba)) (q (w 0x4ee3c287c10522 0xccc4028351000d 0x73c3df88f5178e 0x11f40b2813b0aa6) (w 0x24c077876d023a 0x1d8c20384050106 0xfdc4b0886f0a8e 0x16a413480030b36))))) (q (q (q (q (w 0x442fa8133019e 0x11d4006811f0256 0x1d22006c00d0be6 0x38439940119662) (w 0x3be24f800c81c3 0x1e6a08ec13d0ebd 0x7e3a787a1003e 0x1cda08fc3f71149)) (q (w 0x19dc38b811f003e 0x10d455183b70bde 0x4da00fc00d08be 0x3421a815f011a) (w 0x64304412b88fe 0x1fac06c80a1011a 0xc2a050c0bd0b36 0x8c2ff808d0496))) (q (q (w 0x28409a81a704e6 0x2f4001859b023e 0x66c2f7871e8143 0x1d94050872501ee) (w 0x1a842288475081a 0x10d422f847f070e 0x28438940f7801a 0x1a841c380f70e6e)) (q (w 0x10d422f801f08fe 0x2a3c483401f801a 0x1d7c02081850f6e 0x1f4c2288475081a) (w 0x165c57740418e8e 0x267c11787d9062a 0x1ba455f857f123e 0x1c4400c803305d2)))) (q (q (q (w 0x66c0cc80d90f6e 0x47c2cd83f702a6 0xa4c4ce40198162 0x6454787df15aa) (w 0x20c04680850082 0xedc58583990812 0x1cb43e98747023e 0xfdc206801f0f52)) (q (w 0x3421a845108ea 0x55455140198cee 0x47c05880d5076e 0x11843d4872d0116) (w 0x3421a801908c6 0x3422888448033 0x4c0a1401f8b76 0x23404285ff166e))) (q (q (w 0xe6436586c30812 0x2c41db8b0b0902 0x1bc439f872f023e 0x3421a859b07ee) (w 0x1c5a009c5bb0b82 0x118455183b7023e 0x10d43b2801f0026 0x4e0778019001a)) (q (w 0x2d9c3cd84610255 0x114400c88110e3a 0x267c5b6401f801a 0x293c374857f16a6) (w 0x1bc458583990812 0x1704077843507ee 0x3422888110b76 0xcdc204404188fe)))))) (q (q (q (q (q (w 0x1fdc04887270163 0x1c7c2f9872b012e 0x118435083870142 0x4c23f801f0082) (w 0x166c1fb80191022 0x3bc006843508a2 0x5bc02d87868027 0x1f0c14b88ac8033)) (q (w 0x1cfa00fc7870fa6 0x3844278297021e 0x14004836f003e 0x195400c84090106) (w 0x1b0436286c70c46 0x120422f83950732 0xc2cd83f71546 0x3421a845108ea))) (q (q (w 0x3bc0398765019e 0x29cc3bf40058026 0x9444287688033 0x2d414b88ad01da) (w 0xc20680990032 0xedc523809f00e6 0x4c07780050e62 0x17cc2b040058eca)) (q (w 0x16943ad88050eb2 0x62c3af87511086 0x1dea00cc59b0342 0x8a43ba401f93da) (w 0xa5c0ab81148083 0x1dca02dc0030ec2 0x7942b5821f0ac6 0x12cc073852d03d6)))) (q (q (q (w 0x16ec2ca85d5096a 0x1d8414b805b0eea 0xecc1de876d0032 0x118c2308aa3076e) (w 0x11d40018765000a 0x3bc006843508a2 0x26407d40058026 0x17bc3d740198e7e)) (q (w 0x1cfc42787d30032 0x66001877f08a2 0x1f34022852303d5 0x10240a283370f76) (w 0x25c0d384170122 0x118c23080c105d2 0x1e8414b80bd0032 0xc2cd83f70efe))) (q (q (w 0x3bc006843508a2 0x46200cc0050026 0x16e19588830b2e 0x17bc14b8a770ecd) (w 0x118c3988013016a 0xcdc3c040c1801a 0x83c3c284090fee 0x118401185f3012e)) (q (w 0x211439988a9082e 0xfdc3c3801f0b76 0x3422880030b36 0x1ba200fc0bd08fe) (w 0x1d145b6899f0afe 0x2c2c39c87470be6 0x1d9a070c45107ee 0x1fdc38540f78342))))) (q (q (q (q (w 0x17cc11787110e1e 0x71441b82c5062a 0x10240a2833715be 0x105c01182470122) (w 0x22a437481a7012e 0x38423080f705d2 0x54c0d08195033e 0x10d4228859b07ee)) (q (w 0x38605e847f001a 0x3ee14b8a771375 0x3ec3a388110e71 0xdbc0b687c281f7) (w 0x2abc0418009115a 0x69c20484170046 0xe6407d82e91152 0x166c1fb8b0b072a))) (q (q (w 0xa5c05e80cf08a2 0x10b44fa87048013 0x17cc11784b3177e 0x71441b82c5062a) (w 0x244204814515be 0x69c20b8023048e 0x56445486e9012e 0x24230804105d2)) (q (w 0x1d9405e801f01c2 0x1423f80190182 0x166c1fb8013019e 0x3421a845108ea) (w 0x234069400581de 0x3bc3b6400982be 0x291c04f82828027 0x117c21a8aa3076e)))) (q (q (q (w 0x6607585a9001a 0x1d9a00fc0cd0505 0x8e2f780130336 0x1c4c1c380090e71) (w 0x8c547803a8013 0x11fc0978b650012 0x117c07780050032 0x1144009843508c6)) (q (w 0x17bc2068475001a 0x3ac53b82f88013 0x3423180090e62 0x4f400f4009800a) (w 0x6607585a9081a 0x7e022842d01e5 0x2400c80690ee9 0x11d400684510026))) (q (q (w 0x2845514005800a 0x116c22f8bd7070e 0x47c1db800d086a 0x1600287628013) (w 0xcbc19b801b0079 0xc2c20b80d702ba 0x2a8c30880ab01aa 0x117c22d843517ae)) (q (w 0x38a00cc3f70812 0x1fd437682ef0592 0xbc2011c38700be 0x542ff81a70206) (w 0x90402f825b0812 0x18dc2cd83f700e2 0x96415a8976807b 0xcdc25d85ff048a))))))))) (q (q (q (q (q (q (q (q (w 0x2b1448440418812 0x1a606787870ebe 0xe643658a550811 0x24621a8aa30902) (w 0x3f435e803d0d6d 0xfdc03884350122 0x1d3c5a2879a807b 0x6140cd8750812f)) (q (w 0x2a3c55d803a8143 0x114423a840d0142 0xee00686770026 0xec3978ab90e71) (w 0x103420b809f012e 0x114423a859b07ee 0x117c55183b70cee 0x4c24e800d086a))) (q (q (w 0x25e32181b48077 0xb4201dc5ef0075 0x5ec121806f03f2 0x96c12e86790c82) (w 0x5400786bd01b6 0xecc1df80fd0016 0x149c00080910812 0x342cd83f7011e)) (q (w 0x3e009849d000a 0x872037c2d30e59 0xafc3278603039a 0x90c271830d060e) (w 0xedc1df83bd0d66 0x36c12d8a9d04ba 0x540008b0b08ca 0x3c29383990016)))) (q (q (q (w 0xec037808f0812 0x10d4001859b07ee 0x4c24e8005001a 0x6405885268003) (w 0xfdc04780ab0616 0x1400680030b36 0x1c5c23f8013093a 0x6443a740018002)) (q (w 0x1ffc2dd8a89054a 0x169452d400f893a 0xbfc41f891b0b16 0x663a787a90f36) (w 0xee3af8ab90f6d 0x6401d80ff1511 0x3e24e800f151e 0x154c3d28b310fb9))) (q (q (w 0xb84547858b034a 0x89c032831516aa 0x4840ff86e300a2 0x17fc30b8633020e) (w 0x9742bf801509c6 0xb044fe81690aea 0x2bc052800f060a 0xedc1de8417013e)) (q (w 0x103403784091546 0x114423a859b07ee 0x19dc009849d086a 0x118c0028093021a) (w 0x66006800108c2 0x1c7439680ff0e3d 0x2ac0aa80d48077 0x1041a8880480a3))))) (q (q (q (q (w 0x2eec4fc87270e52 0x21bc2a385f30e56 0xec35085a90b76 0x11fc028871d0e5a) (w 0x24c23184610032 0x11d42cd83f70002 0x14006843508a2 0x6840ca87388003)) (q (w 0x209451f87aa8033 0x1d8455d87668077 0x1cc2020c0030eca 0x17bc0204051832a) (w 0xda400d809080df 0x12c202ac05506de 0x2ec03d4091885a 0x964198815a80f7))) (q (q (w 0xfdc03d80070812 0x1e23f83870b36 0x241a034c01100d1 0x23741f940a18282) (w 0x21bc25a83c30ee2 0x183c01c80650142 0xda41b785fd0692 0xa44456876900f6)) (q (w 0x20c04a80890ec2 0xe441ca83990812 0x1bc034847f1616 0x166c1fb87650b52) (w 0x10d422884750006 0x10402880cf093a 0x3400280130002 0x407b80128073)))) (q (q (q (w 0x1e14216880a80a3 0x1d2c00385f30efa 0xb0406784750006 0x138c2f9801680d3) (w 0x1d7c55183b7077a 0x5e0c5849d08ea 0x1c3c037c04501e1 0xbac18a82270e0a)) (q (w 0x21d425f802d106e 0x5c23f80070be6 0x15fc121801500d2 0xb0437789fd04ba) (w 0x54c0c5819f00a2 0x114423a859b07ee 0x40678013086a 0x118423180050126))) (q (q (w 0x1dd200bc00d0072 0x118c23a876503e2 0x1a2016c00d0072 0xc3c387791662) (w 0x1a606287a880a3 0x138c04f8adb0eb5 0x2a8c1db83bd082e 0x21bc2a987be80f7)) (q (w 0x105c3e187c106a2 0x17fc25980bb085a 0x11fc00386a10be6 0x16a4148890900f6) (w 0x91400a805100d2 0x1bbc4fe825d0afe 0x118400b802d0582 0x33c01c809308c6)))))) (q (q (q (q (q (w 0x11d42cd83f70002 0x14006843508a2 0x1c7a000c013093a 0x114420687130222) (w 0x173412c4007893a 0x2b0a00bc0550806 0x104c13c88d705de 0x1df400b80bd0fea)) (q (w 0x12cc25a842d07a2 0x127422880030b36 0x117c12083f700e2 0x400480070032) (w 0x4c23a800d000a 0x11d421684b2802f 0x162c11c85e6805b 0xa6441f82ff1076))) (q (q (w 0x25a01cc7ab0ea6 0x296441985f90592 0x154201832f0662 0x117c21a8aa30766) (w 0x27c05b802d0072 0x166c55183b7082e 0x127421a84510006 0x6422f83f700e2)) (q (w 0x140008009000e 0x5c0098475001a 0x10d423f8022800f 0x17bc003400988be) (w 0x4c24e800d0012 0x160a003c0050002 0x17f436786510262 0x102404a808900be)))) (q (q (q (w 0x105c17782ed0732 0x2f43fa8b0b04f2 0x166c003803d08fe 0x127400684350006) (w 0x9041fb80710026 0x6d2003c0050002 0x1b3c3218583098a 0xb1c17886090bf2)) (q (w 0x102400a82b90226 0x24c231883304b2 0x40388241000e 0xc2cd83f7000a) (w 0x1ea2000c00d086a 0x98c3cd4005823a 0x1afc4f285951326 0x22c3fc4007800a))) (q (q (w 0x17b438b8677000e 0xa4c3cd40078ec6 0xa34029400981d6 0x19dc1fb80090f12) (w 0x3452b8006801b 0x12003c5f50e2e 0x24342c6400594ae 0x5bc002400d813e)) (q (w 0x1622e845b08a2 0x143c48abb0f15 0x1600387170cee 0x243c4828d0f15) (w 0x17d433b8005000f 0xfdc08240058002 0x163417b883c8013 0x4e04f80ab0eca))))) (q (q (q (q (w 0x5e000871711be 0xc7440a89510e6d 0x17c4033828d0636 0x13400584bf153e) (w 0x2bc055815301b6 0x10441a18719014a 0x212a005c3f70b36 0xc942c981e303c2)) (q (w 0x1ea43ce82db100e 0x8e17b828d0e6e 0x147419b8a9f0f65 0xb63d583f71036) (w 0x10c06d81730e05 0x1eac016837b004a 0x5141a1800b0046 0x29420484110656))) (q (q (w 0x237c04780ab015e 0x117422c80170e32 0x24228845308b6 0x4001859b07ee) (w 0x127420684310cee 0x1c5a002c5f5000a 0x40028009962e 0x2e0278766800b)) (q (w 0xa6455a8a011215 0x21fc03c40178bda 0x2f400b8993010e 0x9a41fb85f111be) (w 0x21ac2c140178532 0x2d2011c609098a 0x4002800b002e 0x9645458022800b)))) (q (q (q (w 0x1d9a00bc40904b6 0x237a002c5f5000a 0x343b140238002 0x1c01187650e2e) (w 0x1e00080090cee 0x114013832f0ed1 0x1fe4041802b080a 0x16c47b400d87ee)) (q (w 0x166c1fb84050822 0x1d440c5803b06c2 0x27c05e800d0f5e 0x118c398400d91be) (w 0x1d9c2288a77134e 0x2d4001862f001a 0x400280070016 0x21743b240078ec6))) (q (q (w 0x237c011c09f001b 0x123c02c402b8002 0x1c7439b80ab0e9e 0x2ac411402d881a) (w 0xf62d984428077 0x1c6a021c0eb0ec9 0xac46f80430076 0x2400380050002)) (q (w 0x211c011402b8002 0x1f72011c8df0006 0x1f0c2cb83490232 0x7c0ab832b0bca) (w 0x10440418761052e 0x237c04f8407080a 0xc2cd83f70eda 0x14003802b0bde))))))) (q (q (q (q (q (q (w 0x104200fc7630002 0x8c015403b8686 0xd3c35040238002 0x123c398808108ae) (w 0x11442dd89db10c6 0x1d4c22b81448087 0x225c2ff80430e5e 0x218c22889db01a2)) (q (w 0x10e1cc832b0b76 0x10c026c5f30ee5 0x1dd40b680830812 0x2dc05f84110ec2) (w 0x1db401188df017a 0x17bc001859b07ee 0x400280070056 0x51403e4007803e))) (q (q (w 0x7e22b83f7068a 0x1db2003c0070ec5 0x13144814023800a 0x542e484550b06) (w 0x240420384090822 0x2d7a015c83304b2 0x10e3cd874f05ee 0x10e021828d16b5)) (q (w 0x10c3d5828d0f39 0x2ac05281450026 0x101c22884550e2e 0x446f809f0812) (w 0x8c33b80dd07ee 0x2aec3a74013800e 0x2ac007848f0ea2 0x4c04f840d0e2e)))) (q (q (q (w 0x237c1fb840708a2 0x8c33b80dd0002 0x166c1fb8411000e 0x3e00080090002) (w 0x2d52009c0dd000d 0xc45aa402d805a 0x540128a9f0f4a 0x5a412e879d01b6)) (q (w 0xb41608457003e 0x10440108343081a 0x101c1cc84510b36 0x2ac1fb84090656) (w 0x2cf200fc8df014a 0x2ac2f7809f0022 0x4c38b801f11be 0x140038023001e))) (q (q (w 0x2600080090002 0x1dc2007cabb0f55 0x2f5c443876f0dd6 0xd241a2834b0bfe) (w 0x3c20883f70686 0x20743b28761115a 0x4001859b07ee 0x6404a80890106)) (q (w 0x8c00480070126 0x1d4c2478038801f 0x11342d985828023 0x2f5c2028887028a) (w 0x1d840918011068a 0x17fc04f80bd0822 0x3c120807111be 0x4001859b07ee))))) (q (q (q (q (w 0x6404a80890106 0x8c00480070126 0x1d9c0438774801f 0x2c46f80bd0ec2) (w 0x40018093001e 0xaa007c009000e 0x166c1fb80410482 0x3c00380050002)) (q (w 0x7f400b894c8023 0x9642038409002a 0x1c446f80b71066 0x3c008800b0482) (w 0x4001859b07ee 0x32005c009000e 0xc3b087650522 0x1b4483400d813e))) (q (q (w 0xd0c3e183490fba 0x132007c09f0246 0x1d243b8848f13f2 0x3c2dd87690692) (w 0xc2f787610246 0x2f40398083013e 0xfdc2cd8411001a 0x400588df0046)) (q (w 0x2400280070126 0x400688de800b 0xafc4a640098012 0x20cc12c8017002a) (w 0x10240048241016e 0x842f78005080e 0x1c00588df0822 0x4001859b07ee)))) (q (q (q (w 0xe1988ad68003 0x16042808d0c11 0x1e29e852109a5 0x1352004c8770679) (w 0x35a005c53f0676 0x161426b400d8052 0x117c22a8836801f 0x4e26284088023)) (q (w 0x19d200ac08f0ff1 0x1c3b9401783fa 0x7e1ea88ea8033 0x16ec2f083cb1235) (w 0x14f428984d28043 0x164c26b40238b26 0x1dbc2c98a1a8057 0xb627a87610a12))) (q (q (w 0x45a018c8ed13bd 0xc425f87610a1e 0x1140f54031805a 0x10614c80398ed2) (w 0x438b84f50062 0x10602087168063 0xc42868507022d 0x1043b040318002)) (q (w 0x140400084f50083 0x2021c0310002 0xc6018804309fe 0x143c0e8802d0ee5) (w 0x264a021c001005b 0x2c4c3b240518526 0x1d8411d81e7051a 0x1dcc00084f50b36)))))) (q (q (q (q (q (w 0x1644223840080a7 0x16ec2d285930bb2 0x13f428187710ede 0x10c000840d00a6) (w 0x156149826080a7 0xb842288a090bc5 0x1d942dd85a3002a 0x14c23a876301fe)) (q (w 0x1543b040158062 0x5602180150b2a 0x1d8c2ed8abb0ec9 0x5415982d90ec2) (w 0x45a00ac0310086 0xc6286850709fe 0x25d200ac0150ecd 0x155c455404389f6))) (q (q (w 0x1561d288b680a7 0x1752010c02100a5 0x24015405380aa 0xae21388be8013) (w 0x2a02ac4911549 0x67c048400b8a3e 0x1e2c9800680b3 0x2bea02dc50115c1)) (q (w 0x168402e405f8a16 0x19e0e28a9280bb 0x19a00cc5930031 0xcc06d40678b42) (w 0x1cc2036c17100d3 0x1d82038c7170116 0xe8419e402d805a 0xb4000407386e2)))) (q (q (q (w 0x11d401d8a48805b 0xfdc2dd855313f2 0xee2cd800109ea 0x1dbc00084f90ee1) (w 0xb400c803b00f3 0x13e43b7402d8ab2 0x154c472403b8ee2 0x54016804c80f7)) (q (w 0xa6402281ec802b 0x8ec14c8320805b 0x2060e0887280fb 0x1da2042c2610ec5) (w 0xfc37e4087805a 0x2460c784b4807f 0x25e3b785070ed1 0x1f2a050c5890839))) (q (q (w 0x3c51940a58be6 0x2ae20f837106e6 0x2ac057c0a50f59 0x12bc00a83eb00a6) (w 0x119c2598191028e 0x22c03440538b7a 0x2ae39e87230f72 0x28cc20f85ab06bd)) (q (w 0x2ac38340b1871a 0x540a380530162 0x63c0a981850316 0x1daa029c4670966) (w 0x14e00a805310b2 0x1c1c05583eb0149 0x113c0a384210f5a 0x5402985850b12))))) (q (q (q (q (w 0x6140c8818b031e 0x12cc0a984af0b7a 0x151420c405388ce 0x22dc2c4844f024a) (w 0x292055c5bd0716 0x164c2ec812510b2 0xfac00a85bd0156 0xc1425783ed034a)) (q (w 0x2ae02984670966 0x14c058c10910b1 0x119c2598195016b 0x5405580a5016f) (w 0x29623384af07d6 0x12cc24e80b70f89 0x24dc3cf40ab88ce 0x22242de8755054a))) (q (q (w 0x1eb439188390336 0x119c25981530b7a 0x273205dc01500a6 0x29405580bb0056) (w 0x12bc1f58015071a 0xb0442f402b88ce 0x263c3e440a58126 0x14b44ed87c713f2)) (q (w 0x2943c785950baa 0x1cf43e38507065e 0x276c05b87ad0f72 0x28840ca819f07e6) (w 0x12bc2de838b071a 0xac00a84670966 0x10741ae835e814b 0x10642c2856b0aca)))) (q (q (q (w 0xffc42c81250bb2 0x16f425784b3071a 0x1a438340ab88ce 0x1c8c3c7808f0f72) (w 0x69442280ab002a 0xac02984b302a6 0x12bc1f885bd014a 0x2c4391406988ce)) (q (w 0x1a40cd801500a6 0x29605284670966 0x119c259819b0169 0xcc283893e8157) (w 0x2ac38387c70f72 0x276c1f88069014a 0x119c25783d10b7a 0x2ba034c02b002a))) (q (q (w 0x68c0cc80b1002a 0xe34015806907e6 0x119c25984af0716 0x543b5402b80a6) (w 0x1a6197898e80a7 0x29600a88c10ed5 0x2ae213848713b1 0xf0c057c5a710dd)) (q (w 0x2d61e0835e8163 0x2de21481a1140d 0x10a40d08489096d 0x12a4058838e8177) (w 0x2ec05b846708d6 0xae241802a8163 0x108a050c5850141 0x299a05bc0ab125a)))))))) (q (q (q (q (w 0x16ac40f40bb8606 0x11a41c740bd8ed6 0x30611d81e6817f 0x6a402181fb03b1) (w 0x6c03f8af88087 0x2c8402d827304ea 0x6e0e0859d00ce 0x21a2033c28b10d1)) (q (w 0x154c026407f8522 0x1dac2d584ed009b 0x2fa062c775002a 0x17bc06240bf88da) (w 0x1daa062c7670ee2 0x31606284f50002 0x1db2066c489015d 0x46c06680d18bea))) (q (q (w 0xe3a062c767018a 0x34e25b84b30746 0x36e214819f0056 0x1dc4062804d0ecd) (w 0x1d244338834809b 0x299c3b640c58ed6 0x1d9c00a811a81bb 0x42c06d814c81c3)) (q (w 0x107c06687fd078e 0x2ec063848b0316 0x1d9c16f80d10852 0x2ec16e811a8177) (w 0x3843b3876b04ce 0x2262066c7630e2e 0xd0c0a784e705c2 0x1dac3a480c50932)))) (q (q (q (w 0x299c2fd876c818b 0x1664062812f0606 0x1d942f787750ed6 0xfd40858767009a) (w 0x1dac2d385bb0b22 0x1d9c39885ef0eea 0x21407480df01ca 0x1dac02681c10176)) (q (w 0x1d8c04c80830eca 0x272c037835e8177 0x1dcc00c848911ce 0x169c2fa85f30eda) (w 0x106c18189328033 0x342037c76b018e 0x1bc00c40c58852 0x136c2d385bb0b22))) (q (w 0x1d9c026876b018a 0x1d8414b808505be 0x663b180990176 0x14043b082970071) (w 0x1cc4f509fe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,852055),(1,3320765254175459262470),(2,224851805773830),(3,139104396026025),(4,139103792046280),(5,132506520756425),(6,328776518169952263),(7,135805257162948),(8,4612104896077579534380),(9,454917993693224980),(10,2072663),(11,37479061866046405432614940),(12,604172774325911051845019287604),(13,141574580437445222013958393579326310522884),(14,2064497),(15,3837359656632179826705),(16,1139545961762963646),(17,139104396042469),(19,101167217672292),(21,1139534415481471191),(22,1085478024068276377),(24,860233),(28,99516070830183),(29,15436906601),(30,4612109407376003186714),(31,828759099802066960),(32,1044941221254201368),(33,3837386693621563334694),(38,1572966),(39,12953264182),(40,139101174407337),(41,2072790),(42,120410953269398),(44,8302034753246343667857),(45,463901001410486280),(46,4058752127206894788649),(47,463926291855745065),(51,118209782390937),(52,486445941273698377),(54,328798508603834385),(56,10470227989),(57,14027382981),(58,62871263855890825760325768),(60,15436906583),(61,16175136999),(62,8892199942722308874393),(63,118209782292633),(64,3837386693622234521641),(66,134153036562484),(67,1085473624411021384),(72,8302034753246813479057),(75,15302459497),(80,1103503968993730758),(81,247715573369307155),(82,139103321989303),(83,1787951594202193945),(85,1013428127551529120),(87,139104194642135),(88,1139534415212847257),(90,126457864585415),(91,8302003220902125445140),(94,127558852616278),(95,123709890871453),(96,1085495066498629801),(97,19607857378574612615203997396513112068),(98,119311441272897),(102,9002875899164206989336),(104,1835073),(105,8302034752147839107232),(110,139102650876000),(112,1572951),(124,4612217497064990793783),(128,463926292258414633),(139,7517028452),(141,2064449),(165,57429843203460139597349006),(181,53328260309000),(231,8892344075503443116185),(296,16175128805),(313,34088551759894),(339,139104395755620),(343,1139544861512933572),(380,1572989),(451,224306412503116),(468,139101979844796),(482,8302007725051375820960),(495,1085495067438293168),(524,139104060407996),(527,999917878962077846),(529,1013428127551529110),(549,67708074096648892068585630),(665,68726456885325),(672,9335178535360469369037),(696,68725986967620),(697,8892375604549595537584),(709,15973728446),(735,106113140752436),(749,32989040255001),(756,74357719556396108056346774),(767,218254266122244),(768,50581091942420),(769,213858904293420),(770,222652312633348),(772,224851335888900),(792,68723033915421),(803,3252517),(815,217707194990636),(818,224854020571180),(828,3350845),(852,33853465129440271045066768),(873,3837377668281373466665),(886,32989040254996),(1010,1098984424098472089),(1011,972895731106570438),(1012,29139205824534),(1014,1126030763626070174),(1015,15973728467),(1017,531458844581601302),(1019,139104396026076),(1021,999917878962176150),(1031,68009493660596985775947921),(1032,139102986444981),(1036,468429892154368036),(1049,30240126828564),(1051,3320765255823988736044),(1056,4612176961917619044372),(1062,1139543210634780829),(1067,139102986403949),(1069,9335065933273479381197),(1075,84122773667870),(1076,118209849516185),(1084,531458844581601318),(1086,1139545962031309010),(1087,53331817308189),(1088,454903698095939604),(1091,55531511889993),(1093,7121298999747529662621),(1094,3726571104149598183449),(1096,83015275585556),(1098,30240126828569),(1101,88512363921416),(1103,29140413874201),(1112,68010194889103605864071327),(1113,134155989721293),(1114,68010194893611054185111712),(1118,4665518777507808689520197888180360),(1120,1139534415212847287),(1126,1013431976446263389),(1127,9335065929974206242976),(1129,8302007728900270194847),(1137,130857387614406),(1139,1013428677844189334),(1140,1085494519158988998),(1145,1013428677844287638),(1148,56631627399206),(1152,68724980097053),(1161,373841655125557252),(1162,563005483657699353),(1163,8892344075504718635209),(1165,139104731513022),(1169,64987179224159199817810068),(1171,1842002486311985160),(1173,72846304040972138493558980),(1177,139103120842942),(1179,247715573772001300),(1181,139102650900639),(1182,3837386691973973729321),(1184,454907547728814105),(1187,4353710854812276613145),(1201,8412530502476195242009),(1204,179776191578188),(1205,4353900032388126400519),(1212,106115557138556),(1232,224306882388046),(1233,9076798001593969074199),(1234,132506655113406),(1236,132506655056073),(1237,56631627014151),(1241,37782769240639187515318308),(1242,328785314934104084),(1252,4353679326865300643865),(1253,1139545961830031567),(1254,9335133491666339160270),(1256,4353895502396998729735),(1257,120411020517574),(1262,468429891483254792),(1272,8892344075504382976160),(1273,45084540575769),(1274,8892344075504718184593),(1277,4353872999243007352887),(1279,1139540462862344349),(1281,65289115463598185789964436),(1282,64987179224159200287596694),(1286,1085478024068374697),(1287,139103321890973),(1288,9335178535360469246045),(1291,4353710854812477939737),(1292,8302034753246813757597),(1294,58336906516562834594365576),(1295,132506051010750),(1297,1085491219684466848),(1300,184665178586120209),(1304,1108005919353659542),(1305,9076798003793396162710),(1306,72846340934460285912645768),(1307,118210252169366),(1308,51682885648454),(1312,12282224790),(1313,1139544858291314836),(1322,224853684822022),(1329,468429893161000996),(1330,68725315444761),(1331,139103322169534),(1332,139103322169407),(1334,139104396042430),(1335,68725987008532),(1338,7121298999746523029657),(1394,463904850171043881),(1395,3800308532600386084889),(1396,29138736037896),(1408,37387422310425),(1410,8389353540),(1411,68726255476809),(1414,468429893160738821),(1416,3837283095438514528281),(1424,4353900032388126728239),(1426,139104060506341),(1440,139104396026052),(1461,12953510069),(1464,3726535066004918345748),(1514,12282150976),(1515,217711691669582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1884193 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1d9c00c85950235 0x6602687630072 0x3342ca811b0ecd 0x1c5c3b180e10032) (w 0x1dac38b876300ce 0xcec157401981c2 0x12541c740398b26 0xd5c24a841e80cf)) (q (w 0x11ac2c4854080df 0x1db424488f3139a 0x1dd426d85bb0bea 0x1bc02687670bde) (w 0x2663b580c90856 0x1bc04c8a31071d 0x1dac06485af0856 0x19e248806680df))) (q (q (w 0xd7c2c783c70fd9 0x19c062841f0ff6 0x266026876709b6 0x2ee0048b410a51) (w 0x1bc0648a410131 0xe9c3fb40998ed6 0x1dd400480bb0a52 0x17c3b7809905f2)) (q (w 0x1fc3b0806f0ed2 0x263b5804d09b6 0x17bc2fa80dd0ee9 0x62c23584b280bf) (w 0x17d43ba876d0852 0x254061406f8bde 0x1ba03fc2410112 0x6400483030932)))) (q (q (q (w 0x1c5c3b380e10ed6 0x1da400587728013 0x136c27f84fd0076 0x71c4d582788033) (w 0x197c32385ff036a 0x2402f406f8b32 0x2607087670ed6 0x169c1e483cf0bd1)) (q (w 0x154215835e80bf 0x19c2d3838f1466 0x17e02f815080ab 0x10a401589cb071d) (w 0x1dd43b687730b4e 0x242f785f50be6 0x1c5c3b380e10ed6 0x1d840128a1c8013))) (q (q (w 0x2438b801f06de 0x125c02f401f87aa 0xb8400487170312 0x17e38b84db00aa) (w 0x15f41fc8b21106d 0x268433c82d08113 0x22443f840708b6 0x1bb412d82a103fa)) (q (w 0x27fa044c5a10482 0xb6c238812d075a 0x17b43ba40998012 0x20c0c480990177) (w 0x6404480930e62 0x1c5c433805f0722 0x2418287490ed6 0x164094809c8033))))) (q (q (q (q (w 0xf24030835f101e 0x122c0a8814f083e 0x125c03040598852 0x1db202fc14b029e) (w 0x136c17080590032 0x243a48189049e 0x6638b88670ed6 0x1660048a750e2d)) (q (w 0xf54030c4ff06d9 0xd0c1af88b50eda 0x49c02c8149083e 0x28143b484db0252) (w 0xa6407a8025013a 0x16600487170312 0x1dac02c82ff00bd 0x219c00487490312))) (q (q (w 0x93c04e86fd0e2e 0x8ec2f8877280b3 0x39c3b6805f83ca 0x1dac14c80590852) (w 0x180a02cc7170012 0x6d4489864313f6 0x7f4198832d065e 0x137c376825b003e)) (q (w 0x1db427f83d500c2 0x280c0768429004a 0x9042d086fd00b2 0x28143b481c5038e) (w 0x6243b587610532 0x1c5c43380090e92 0x19411c803e803f 0x71c14c807f003e)))) (q (q (q (w 0x6457288790ec2 0x662d080090e2e 0x13fc00fc5010081 0xfe004800109ea) (w 0x8400e40198032 0x1dac26d82e10b4e 0x272020c773007e 0xa644918a050326)) (q (w 0x2b9413b8761013e 0x93c00487170082 0xfc3b582410b42 0x1540338a1e8083) (w 0xb8404f876f0016 0x140457282790102 0x10401687610382 0x168426d80090e2e))) (q (q (w 0xb601f876b0482 0x163c2aa835f0849 0x1062d385e30b16 0xe1c426803d0ee9) (w 0x295439889131342 0xe440448093012a 0x10424480670eda 0x27c05c8139027e)) (q (w 0x1da427f84db060a 0x24c398403d85c2 0xc9c15981930dda 0x1d8414c823b00fa) (w 0xb8401e82790382 0x6412080090e2e 0x1684016803f0ed6 0x1b6c07c8538807b)))))) (q (q (q (q (q (w 0x6cc03786051226 0x298c1b783970362 0x9425d832f00d2 0x8ec29081e50ede) (w 0x2e40e282990182 0x9dc43c87610166 0x1c5c2ac803d15ca 0x13fc00c82410012)) (q (w 0x662d0802d0ed2 0x1c5c05885f10ed9 0xfc3b5801d0012 0x7a00cc0190ee6) (w 0x177a00fc00909ea 0xb62ab838f0892 0x13a01ec03f0ed5 0x6600487170032))) (q (q (w 0x274c05087e508e5 0x12dc25983a3016a 0x2421481a10912 0x17b43b640598e2e) (w 0x1d8c1b0805900cb 0xe8c01640598eea 0x27c405584b3005b 0x1db40d08489096e)) (q (w 0x1643b4842b0176 0xfc3b584db0b4e 0x1be00c87170012 0x1d8c16c85950109) (w 0x1d8c14a806f00fb 0x6600487170032 0x1be004807d0175 0x114502831903c9)))) (q (q (q (w 0x9dc572809f0ec2 0x1684004871705c2 0x2043b740458482 0x19c04380390ec2) (w 0x169c022891b0042 0x17b43ba80150ed6 0x1da426d801f00de 0x7e0048717009e)) (q (w 0x6743b9823d064d 0x17437e82e10a92 0x17c3b0803515ca 0xf4c27f8061004a) (w 0x13c00c801f068e 0xf2010c0090e2e 0x8403e84db00b2 0x12da00fc01f0012))) (q (q (w 0x12240e784b3005a 0x10b401f876b0b4e 0x641d784db0ed2 0x2400f876d0342) (w 0x274c06940218e2e 0x68401e84290912 0x1c5c004801f0eda 0xebc010836106be)) (q (w 0x2ea00fc4db0032 0x239c02a876d0072 0xd0c1a7876b0856 0x27c3b483af09b6) (w 0xa543b1824104f2 0x4043b785990382 0xa3c3b282990ec2 0x6438b8009003e))))) (q (q (q (q (w 0x2c02a803c8043 0x8427485490ee6 0x9e4080809f0ede 0x166400c83af09b6) (w 0xa643b085010382 0x1d8c14787650482 0x1c5c004801f052a 0x14fc2b7400b8ed2)) (q (w 0x1bf402a823d07d2 0xdb451c80350ed6 0xed41de857d0ee6 0x27c3b785470a92) (w 0x9e408084e909ce 0x1404120800b068e 0x1d8c3b285990382 0xa6414a828f0ec2))) (q (q (w 0x136c00c83af003e 0x21a2005c0090e2e 0x23c4404019851e 0x1c45218762803f) (w 0x860678083011e 0x1d8a016c96906a5 0x23c01080398b2a 0x1d8c14a807c8043)) (q (w 0xfe0c888d2807b 0x25e401e809b04cd 0x170412785f30ece 0x28a201ec01d0b2a) (w 0x283c3ba404582e2 0xf42f8876d0bd6 0x13e00a801c807b 0xb843a4859d142d)))) (q (q (q (w 0x299c49d87170eca 0x1db400e80b11182 0x1dac01e87630be2 0x17cc3b3401d809e) (w 0x215c264401d803a 0x32c17d8284807b 0xfb4458404f8b5e 0x16601b8ae880ab)) (q (w 0xf202ec8190809 0x2c0420482b30afa 0x17e2418a32807b 0x24aa030c2930181) (w 0x1604480406786b2 0xdc0b5406f8c62 0x1fe002806c80fb 0x15ca042c1990971))) (q (q (w 0x1fbc3f3408787ca 0x24e4b589d08113 0x2562aa8495015d 0x23604689130809) (w 0x1dd400e80230ee5 0x26600e81168047 0x21f204ec01d0ee5 0x8f403a40a187fe)) (q (w 0x9401a83d10dfa 0x18c19789dd06d2 0xd0c1ad87690ec2 0x238c4d484f50a36) (w 0x1dc408b807b0aa6 0x743b987170016 0xcbc4468760806b 0x238c08b851b0686))))))) (q (q (q (q (q (q (w 0x1dcc26d807b0aa6 0x14d40084063803a 0x27740348887068e 0x79429080250ede) (w 0x8ec14980610eea 0x1d8c0e2876100a2 0x9cc5738581048e 0x1dc427f89470fe6)) (q (w 0x167400e877300c6 0x28343b040118152 0x1dcc3f98ae70ec6 0x1dc4028c0a9003a) (w 0xd400887691352 0x1dcc17f874905c2 0xbf43b2859d003a 0x1dcc28c807a8023))) (q (q (w 0x1443b44035803a 0x1ec3b8800b09fe 0x443b5800109ea 0x1d2400e877305c2) (w 0xbf43b2859d05fe 0x15541ab80888023 0x122421384af017e 0x14600e877307d6)) (q (w 0x18e29e851f1649 0x101a034c01d0ee6 0x2841fa838f1422 0x1dac00e87730b22) (w 0x109c4664075802a 0x1db420383eb0912 0x1dcc12c85f50b02 0x1440684089803a)))) (q (q (q (w 0x1d8c04482c10e62 0x169c04a80750b2a 0x542dd80210ed6 0x743b982f90eea) (w 0xf2044c0090ece 0x25c197840b08a2 0x16542c987630ede 0x254010876900ea)) (q (w 0x16ec00a876b0b4e 0x46c01ec01d0ee6 0x1d600487670112 0x272044c08d0815) (w 0x2d0404e407b80f6 0x286060809c811b 0x21a02ac18f00a9 0x109c03340878a3e))) (q (q (w 0x2ae28389dc80cf 0x172021c4fb0085 0x1684049405d865e 0x20627d80808127) (w 0x2862057c1a1039d 0x299439840b388d2 0x121404e83eb0166 0x1c5a059c5ef0ece)) (q (w 0x2cc17c8485015e 0x2be00a8775013a 0xe3a00ac0150ee9 0x13d404380af07be) (w 0xbe2043c09d0002 0x21c04e80150476 0x14043b840878ec2 0x21e01a8001010e))))) (q (q (q (q (w 0x1e203ac01100e9 0x1da203cc035010e 0x403c80318062 0xc60188000810f) (w 0xa430480050145 0x9da002c927005e 0xa014c2a30542 0x102c20383f907f6)) (q (w 0x115422f86a88007 0x28e0ae80a6805f 0x15f413c89a309cd 0x32053c58107ea) (w 0xb643b1400d815a 0x2be0478a6e815b 0x9dc0148211002d 0x27c3f4401784f2))) (q (q (w 0x2ce14387628053 0x1daa05ac08f0c01 0x21c3b5407980f2 0x2ee03880d48173) (w 0xe3a060c153013e 0x28a437e405f80be 0x54c0cd81a300e2 0x1c63b08a230e2e)) (q (w 0x282061c5190179 0x64038828d0a4a 0x663b4809d00f2 0x1d8a038cb6b0ec5) (w 0x11bc042407992c6 0x2861fb8570810b 0x227a062c2d70ec5 0x23c2bf857d0026)))) (q (q (q (w 0x31e13387628027 0x1d8a064c5970ec5 0x93c14d40cb8526 0x34e1328762819b) (w 0x1d8a06ac8110ec5 0x1843b14027804e 0x12244f8809c80c3 0x109c1f5803e81b7)) (q (w 0x9d42bf893c807f 0x17206ec1c10b42 0x24202ec32f1366 0x210405a409187e2) (w 0xec405540b5811e 0x173c20540ab86de 0x9640aa801681bf 0x9040548833126e))) (q (q (w 0x25442d838e802f 0x109c01583eb0912 0x1d82070c053013a 0x2c402940e38532) (w 0x39619e808c8163 0xc142e080170e91 0xa9a00bc08f0b3a 0x102c3b4832b065e)) (q (w 0x1240f440e788a2 0x15ac2b68329019a 0x39c20c84b513ea 0xacc00b81910916) (w 0x38413485db011e 0x27405880530e2e 0x31a024c0d5002f 0x5c01c80ad0136)))))) (q (q (q (q (q (w 0x5e058804908de 0x1d82024c05d0da5 0x27427a851100c2 0x186005877080bb) (w 0x33c2448011134a 0x17b43b5876d013a 0x28400a40ad8b7e 0x1dbc28480008143)) (q (w 0xc601880ac8163 0x33c018803500c1 0x299c22585908063 0x2542dd80751266) (w 0xd602985af0072 0x109c3b6808100f1 0x2252040c76f081a 0x233a03cc079035a))) (q (q (w 0x34a04ac0211136 0x22f402380850136 0x2041f58269053a 0x5c5348ae50072) (w 0x103404e80790eda 0x1c5c3b0876f0ee2 0xe41a180dc8073 0x1dc403c876d14d2)) (q (w 0x1dbc2848717081a 0x24dc3a440398ec2 0x233c42d81530916 0x1db41f583410042) (w 0x1dbc01c808100f2 0x1dc438b840d0ec2 0x274031809d1352 0x120c243838e8073)))) (q (q (q (w 0x32405389f2808f 0xcec26980470b0a 0x18e2d0832b0a3e 0xb433282470125) (w 0x23e458683870036 0x14cc25d80430202 0x140458280630ede 0x1dc40e083610656)) (q (w 0x1d84206809d0186 0x1aa403580048037 0xcf45828391070e 0xcfc474877100b6) (w 0x2c441b583b10686 0x6c3b480370a22 0xcac3b0801d013a 0x108c02f4005893a))) (q (q (w 0x122448b401b884e 0xb604e8341074e 0x36c02880c10035 0x30c03080cf0b4e) (w 0x274016833b081a 0x10940a980288037 0xd7c25a85890192 0xe241d383a11166)) (q (w 0xcf424485a70036 0xa604e82510036 0x68447480730789 0x1c5c00480610852) (w 0xe1a014c09d0052 0x224582802f00fe 0x10241fc86a8805b 0xb43ba802100da))))) (q (q (q (q (w 0x29400b8764805b 0x28c0278748802f 0x140178bd70eca 0xb43b380170eea) (w 0xdac1d8834d0112 0xdc19e83911622 0x13443b080610ee2 0xa427a85210a26)) (q (w 0x1274195801d013a 0x6c19f801b0ed2 0xcac05040058172 0x2c0200dc0050eda) (w 0x1dd41d480d50566 0x1842fa85ed0ece 0xd041d3801b0186 0x1db4195809d067e))) (q (q (w 0x2f401d401b800a 0x1d9a014c4f5012e 0x26d4398817513fe 0x1d841d3802100fa) (w 0x14f407280610ed2 0x1dd40118069000e 0x6c002876d013a 0x16002876d0bda)) (q (w 0xd2003c03d0011 0x1cc42358b7100aa 0x2dc042802b071e 0x14046876f084e) (w 0x2402286fd07de 0x1d94068809d0ece 0x843b580070072 0x1d9c3ba8761002a)))) (q (q (q (w 0xe3a003c009019e 0xdd40128357012a 0x109c1f58a350056 0x27429285f50eda) (w 0x1d9c003803d000a 0x1dd402987750012 0x1d944488bd4800f 0x5840108305126e)) (q (w 0x24ec3a480170eda 0x4453640178ed6 0x5a00dc09d00c2 0x1dd4003801b002a) (w 0x560578014800f 0x1d8200bc5070155 0x14843b0401b8476 0x8e28d87608043))) (q (q (w 0x1d82012c0cb0ec1 0x744025402b83ce 0xbe0e880cc805b 0xbe201ac0c909ad) (w 0xaa018c0070062 0x13403080e30046 0x2400d80cf0016 0x17bc0034009819e)) (q (w 0x33c00580988057 0x1da419780488017 0x274003806100ce 0x6b428480cf000a) (w 0x12fc058876b0062 0x2400380650016 0x27c5ea4009813a 0x17b43b6801900b2)))))))) (q (q (q (q (q (w 0x1c5c3b380070eca 0x222c3a4400b8012 0x2b9401789c905c2 0x2c13482410382) (w 0xacc00487170b32 0xb2c39882c30ece 0xac0054019800e 0x23c00c82590482)) (q (w 0x1da2005c0090e2e 0x1dc404e801f1352 0x26400487170016 0x442f1400b8016) (w 0x17b43b3876d008e 0x3c2c380070bde 0x1426a853f09ae 0x2e04e800b0042))) (q (q (w 0x2c02007c40d0051 0x23c05a84c701be 0x1db402887688033 0x132439885ed065e) (w 0x3c009801900de 0x1dbc0048717000e 0x8c03d400b8016 0x543b6400f813a)) (q (w 0x1dac0048717010e 0x36c3b4400b8016 0xbfc4d280408027 0x122c0158767007e) (w 0x36404f80a90e92 0x560048717013a 0x543b28075146d 0x2438b80d9013e)))) (q (q (q (w 0x1d2405480ba802b 0x27c401f87650336 0x1c5c04e876900e2 0x17bc3b3800b0012) (w 0xc9a00cc0070912 0x6c37e81a30022 0x6401b8033004a 0x1c00a85ef0ece)) (q (w 0x2c0048717013a 0x460088322802b 0x26c3988915004d 0x1c5c0038011018a) (w 0x2c00a81530012 0x35c04f80408023 0x1cc40458489134a 0xd8404e80c5062e))) (q (q (w 0x2438b8025006e 0x15a00cc0110016 0x8f403b80910756 0x1d2437e848b07e2) (w 0x1c5c398815502ce 0xb404e801502a6 0x2c0048361004a 0xebc001401b8022)) (q (w 0x28640068451017e 0x1364063856b0106 0x222001c0c909ae 0x1ac22881dd037e) (w 0x5c1e886a91432 0xcbc2998b071282 0x1dba006c037093a 0x27400e800d0006))))) (q (q (w 0x1c0048717000a 0x2cc3b28025002a 0x64008800b00ba 0x54c00984890036) (w 0x19400382f9002a 0x1401a4003800e 0x1dac00084f50016 0x3c3b840058006)) (w 0x143b780b109f2 0x1876b0002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h60 h64 h81 h106 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u42 := (R (R u81 Z3996 81) u106 106)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1884193 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1083 21),(R (R (R Z2112 u73 73) u97 97) u106 106),Z3322⟩,⟨(R Z429 u137 137),(R Z1390 u89 89),(R Z2406 u63 63),Z3610⟩,⟨(R Z640 u5 5),(R u127 Z1598 127),(R u60 Z2656 60),Z3902⟩,⟨Z804,(R u37 Z1873 37),(R u57 Z2928 57),Z4026⟩⟩,⟨⟨(R u1 Z103 1),Z1187,Z2219,Z3412⟩,⟨Z513,(R u21 Z1449 21),Z2439,Z3665⟩,⟨(R Z692 u142 142),(R Z1654 u128 128),Z2686,Z3928⟩,⟨Z822,(R u101 Z1932 101),(R u57 Z3014 57),Z4056⟩⟩,⟨⟨Z185,(R u57 Z1239 57),(R u37 Z2296 37),Z3475⟩,⟨Z533,Z1512,Z2547,Z3752⟩,⟨Z744,(R (R (R Z1763 u66 66) u97 97) u106 106),Z2793,Z3953⟩,⟨Z945,(R u101 Z1985 101),Z3158,Z4110⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),(R (R Z1336 u82 82) u89 89),(R u42 Z2347 42),Z3522⟩,⟨Z595,Z1553,Z2613,Z3821⟩,⟨Z784,Z1818,(R u64 Z2879 64),(R u81 Z3982 81)⟩,⟨Z1032,Z2045,(R (R u127 Z3259 127) u128 128),Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1130 21),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3327⟩,⟨(R u42 Z469 42),Z1422,(R u127 Z2414 127),Z3635⟩,⟨(R (R (R Z665 u69 69) u73 73) u93 93),Z1614,(R u60 Z2662 60),Z3909⟩,⟨Z809,(R u101 Z1889 101),(R u121 Z2933 121),Z4034⟩⟩,⟨⟨Z150,Z1193,Z2256,Z3418⟩,⟨Z518,(R u21 Z1461 21),Z2463,Z3689⟩,⟨Z704,(R Z1658 u128 128),(R Z2698 u124 124),Z3933⟩,⟨Z896,(R u101 Z1937 101),(R u127 (R u121 Z3038 121) 127),Z4063⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u57 Z1251 57),(R u101 Z2310 101),Z3493⟩,⟨Z548,Z1518,(R (R Z2562 u58 58) u178 178),Z3756⟩,⟨Z766,Z1773,Z2812,(R u81 Z3962 81)⟩,⟨(R Z957 u17 17),(R u101 Z1997 101),Z3168,Z4126⟩⟩,⟨⟨Z370,Z1341,Z2359,Z3547⟩,⟨Z607,Z1559,(R Z2619 u179 179),Z3865⟩,⟨Z789,(R (R Z1839 u44 44) u164 164),Z2892,(R u81 Z3994 81)⟩,⟨(R (R Z1038 u82 82) u83 83),Z2053,(R u127 Z3263 127),(R (R Z1038 u82 82) u83 83)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1140 21),(R (R Z2191 u44 44) u171 171),Z3353⟩,⟨(R u42 Z477 42),Z1428,(R u127 Z2420 127),Z3642⟩,⟨Z678,(R u64 Z1622 64),(R u60 Z2667 60),Z3916⟩,⟨Z813,Z1905,(R u121 (R (R Z2945 u89 89) u113 113) 121),Z4041⟩⟩,⟨⟨Z158,Z1199,(R (R Z2272 u106 106) u124 124),Z3441⟩,⟨Z522,(R Z1470 u157 157),Z2483,Z3696⟩,⟨Z725,(R u42 Z1727 42),Z2766,(R u81 Z3942 81)⟩,⟨Z901,(R u37 Z1959 37),Z3105,Z4071⟩⟩,⟨⟨(R Z270 u5 5),Z1294,Z2329,Z3500⟩,⟨Z566,Z1524,Z2579,Z3769⟩,⟨Z775,Z1785,(R (R Z2832 u53 53) u63 63),Z3966⟩,⟨Z989,Z2011,(R (R Z3183 u58 58) u190 190),Z4137⟩⟩,⟨⟨(R Z377 u136 136),Z1358,Z2375,Z3598⟩,⟨Z614,(R Z1575 u63 63),(R (R Z2644 u83 83) u113 113),Z3871⟩,⟨Z794,Z1845,(R Z2910 u128 128),(R u81 Z4004 81)⟩,⟨(R u21 Z1046 21),Z2057,(R u64 (R u60 Z3281 60) 64),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u21 Z1144 21),(R (R Z2195 u44 44) u171 171),Z3376⟩,⟨Z497,Z1437,(R u127 Z2427 127),Z3649⟩,⟨Z687,Z1640,Z2679,Z3922⟩,⟨Z818,(R u37 Z1910 37),(R u60 (R u57 Z3001 57) 60),Z4048⟩⟩,⟨⟨Z162,Z1225,(R u37 Z2285 37),Z3469⟩,⟨Z529,Z1506,(R Z2487 u128 128),Z3746⟩,⟨Z736,(R Z1735 u33 33),(R Z2777 u53 53),Z3946⟩,⟨Z941,(R u37 Z1970 37),(R (R Z3129 u53 53) u63 63),Z4104⟩⟩,⟨⟨Z308,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u42 Z2340 42),Z3506⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1539,(R (R Z2592 u82 82) u113 113),Z3813⟩,⟨Z780,Z1799,Z2859,Z3973⟩,⟨(R (R Z1011 u28 28) u148 148),Z2034,(R Z3207 u128 128),Z4146⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1365 u28 28) u155 155),Z2387,Z3604⟩,⟨Z618,(R Z1579 u63 63),(R u60 Z2649 60),Z3896⟩,⟨Z800,Z1867,(R u57 Z2923 57),Z4018⟩,⟨(R u21 Z1078 21),(R u57 (R u42 Z2070 42) 57),Z3317,(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1084 21),(R u42 Z2135 42),Z3323⟩,⟨Z459,(R (R Z1391 u83 83) u89 89),Z2409,Z3612⟩,⟨(R Z642 u5 5),(R (R Z1600 u87 87) u93 93),(R u60 Z2658 60),Z3903⟩,⟨Z806,(R u37 Z1875 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4027⟩⟩,⟨⟨(R u1 Z104 1),Z1188,Z2221,Z3413⟩,⟨Z515,(R u21 Z1452 21),(R u64 Z2445 64),Z3666⟩,⟨(R Z695 u142 142),(R Z1655 u128 128),Z2689,Z3930⟩,⟨Z823,(R u101 Z1933 101),(R u57 Z3015 57),Z4057⟩⟩,⟨⟨Z186,(R u57 Z1242 57),(R Z2299 u173 173),Z3488⟩,⟨Z534,Z1513,Z2548,Z3753⟩,⟨(R Z745 u143 143),Z1765,Z2796,Z3954⟩,⟨Z946,(R u101 Z1987 101),(R u64 Z3161 64),Z4112⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),(R Z1337 u89 89),(R u42 Z2348 42),Z3524⟩,⟨Z598,Z1554,(R Z2615 u179 179),Z3823⟩,⟨Z785,Z1819,(R Z2882 u184 184),(R u81 Z3984 81)⟩,⟨Z1033,Z2048,(R (R u127 Z3260 127) u128 128),Z1033⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1131 21),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3328⟩,⟨(R u42 Z472 42),Z1423,Z2415,Z3637⟩,⟨(R (R (R Z669 u69 69) u73 73) u93 93),(R u64 Z1616 64),Z2663,Z3910⟩,⟨Z810,(R u101 Z1891 101),(R u121 Z2935 121),Z4035⟩⟩,⟨⟨Z151,Z1194,Z2258,Z3425⟩,⟨Z519,(R u21 Z1462 21),Z2474,Z3690⟩,⟨Z718,Z1712,(R Z2699 u124 124),Z3936⟩,⟨Z897,(R u101 Z1940 101),(R u121 Z3039 121),Z4067⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R u57 Z1254 57),(R u101 Z2313 101),Z3495⟩,⟨Z557,Z1519,(R (R Z2563 u58 58) u178 178),Z3757⟩,⟨Z771,Z1774,Z2813,Z3963⟩,⟨(R Z959 u17 17),(R u101 Z1998 101),(R u64 Z3172 64),Z4129⟩⟩,⟨⟨Z373,Z1352,Z2369,Z3548⟩,⟨Z611,Z1561,(R Z2641 u113 113),Z3866⟩,⟨Z790,(R (R Z1842 u44 44) u164 164),Z2897,(R u81 Z3998 81)⟩,⟨(R (R Z1039 u82 82) u83 83),Z2054,(R u64 (R u60 Z3275 60) 64),(R (R Z1039 u82 82) u83 83)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1141 21),(R (R Z2192 u44 44) u171 171),Z3359⟩,⟨(R u42 Z478 42),Z1431,(R u127 Z2424 127),Z3644⟩,⟨Z681,(R u64 Z1626 64),Z2674,Z3918⟩,⟨Z815,(R u37 Z1906 37),(R u121 Z2977 121),Z4042⟩⟩,⟨⟨Z159,Z1200,(R (R Z2273 u106 106) u124 124),Z3445⟩,⟨Z524,Z1500,(R Z2484 u128 128),Z3742⟩,⟨Z731,(R u42 Z1729 42),Z2770,Z3943⟩,⟨Z903,(R u37 Z1960 37),(R u57 Z3111 57),Z4072⟩⟩,⟨⟨(R Z272 u5 5),Z1296,(R u42 Z2330 42),Z3501⟩,⟨Z567,Z1525,(R (R Z2589 u82 82) u113 113),Z3773⟩,⟨Z777,(R Z1787 u33 33),(R u127 Z2837 127),Z3969⟩,⟨Z990,Z2016,Z3204,Z4139⟩⟩,⟨⟨(R Z379 u136 136),(R (R Z1362 u28 28) u155 155),(R Z2380 u106 106),Z3601⟩,⟨Z615,(R Z1576 u63 63),(R (R Z2646 u83 83) u113 113),Z3872⟩,⟨Z795,Z1850,(R Z2911 u128 128),(R u81 Z4010 81)⟩,⟨(R u21 Z1050 21),Z2060,(R u64 (R u60 Z3282 60) 64),(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u21 Z1145 21),Z2209,Z3384⟩,⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R Z1444 u124 124),Z2430,Z3651⟩,⟨Z688,Z1644,Z2680,Z3923⟩,⟨Z819,(R u37 Z1911 37),(R u60 (R u57 Z3002 57) 60),Z4050⟩⟩,⟨⟨Z163,Z1226,(R u37 Z2287 37),Z3470⟩,⟨Z530,Z1507,(R u57 Z2490 57),Z3747⟩,⟨Z741,Z1750,(R Z2778 u53 53),Z3949⟩,⟨Z942,(R u37 Z1971 37),(R u127 (R u121 Z3132 121) 127),Z4105⟩⟩,⟨⟨Z317,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u42 Z2341 42),Z3517⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1542,Z2594,Z3816⟩,⟨Z781,Z1808,(R u64 Z2868 64),Z3974⟩,⟨(R (R Z1013 u28 28) u148 148),Z2035,(R Z3208 u128 128),Z4150⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1366 u28 28) u155 155),Z2389,Z3606⟩,⟨Z619,Z1585,Z2651,Z3897⟩,⟨Z801,Z1868,(R u57 Z2925 57),Z4019⟩,⟨(R u21 Z1080 21),(R u57 (R u42 Z2074 42) 57),Z3318,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1085 21),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3325⟩,⟨(R u42 Z463 42),(R (R Z1393 u83 83) u89 89),(R u127 Z2411 127),Z3613⟩,⟨(R Z643 u5 5),Z1606,Z2660,Z3906⟩,⟨Z807,(R u37 Z1879 37),(R u121 Z2930 121),Z4030⟩⟩,⟨⟨Z141,Z1189,Z2222,Z3415⟩,⟨Z516,(R u21 Z1456 21),(R u64 Z2451 64),Z3668⟩,⟨Z700,(R Z1656 u128 128),Z2692,Z3931⟩,⟨Z824,(R u101 Z1934 101),(R u127 (R u121 Z3036 121) 127),Z4058⟩⟩,⟨⟨Z187,(R u57 Z1245 57),(R u101 Z2304 101),Z3489⟩,⟨Z544,Z1514,Z2551,Z3754⟩,⟨(R Z748 u143 143),Z1770,(R (R Z2802 u86 86) u117 117),Z3957⟩,⟨Z954,(R u101 Z1995 101),(R u64 Z3162 64),Z4124⟩⟩,⟨⟨Z353,(R (R Z1338 u82 82) u89 89),Z2353,Z3525⟩,⟨Z603,Z1556,(R Z2616 u179 179),Z3825⟩,⟨Z786,Z1822,Z2888,(R u81 Z3986 81)⟩,⟨(R (R Z1036 u82 82) u83 83),Z2049,(R (R u127 Z3261 127) u128 128),(R (R Z1036 u82 82) u83 83)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u21 Z1132 21),Z2170,Z3351⟩,⟨(R u42 Z474 42),Z1425,(R u127 Z2416 127),Z3639⟩,⟨Z671,Z1620,(R u60 Z2664 60),Z3911⟩,⟨Z811,(R u101 Z1895 101),(R u121 Z2937 121),Z4038⟩⟩,⟨⟨Z155,Z1195,Z2267,Z3427⟩,⟨Z520,(R u21 Z1464 21),Z2476,Z3691⟩,⟨Z723,(R u42 Z1723 42),Z2753,Z3938⟩,⟨Z898,(R u101 Z1941 101),(R u121 Z3040 121),Z4069⟩⟩,⟨⟨Z247,(R Z1256 u17 17),(R u101 Z2320 101),Z3496⟩,⟨(R (R Z560 u67 67) u73 73),Z1520,(R (R Z2565 u58 58) u178 178),Z3765⟩,⟨Z772,Z1775,(R (R Z2827 u53 53) u63 63),Z3964⟩,⟨(R Z960 u17 17),(R u101 Z1999 101),(R u64 Z3174 64),Z4133⟩⟩,⟨⟨(R Z375 u136 136),Z1353,Z2370,Z3559⟩,⟨Z612,Z1565,(R (R Z2642 u83 83) u113 113),Z3868⟩,⟨Z791,(R (R Z1843 u44 44) u164 164),Z2901,(R u81 Z4000 81)⟩,⟨(R Z1040 u83 83),Z2055,(R u64 (R u60 Z3276 60) 64),(R Z1040 u83 83)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1142 21),(R (R Z2193 u44 44) u171 171),Z3372⟩,⟨(R u42 Z479 42),Z1432,(R u127 Z2425 127),Z3645⟩,⟨Z683,(R (R Z1627 u28 28) u160 160),Z2676,Z3919⟩,⟨Z816,(R u37 Z1907 37),(R u121 Z2979 121),Z4043⟩⟩,⟨⟨Z160,Z1201,(R u37 Z2278 37),Z3446⟩,⟨Z525,Z1501,(R Z2485 u128 128),Z3743⟩,⟨Z734,(R u42 Z1730 42),Z2771,Z3944⟩,⟨(R Z906 u17 17),(R u37 Z1961 37),(R u57 Z3112 57),Z4075⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z1305,(R u42 Z2335 42),Z3503⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1526,(R (R Z2590 u82 82) u113 113),Z3774⟩,⟨Z778,(R Z1788 u33 33),(R u127 Z2840 127),Z3971⟩,⟨Z992,Z2029,(R Z3205 u128 128),Z4141⟩⟩,⟨⟨Z404,(R (R Z1363 u28 28) u155 155),Z2382,Z3602⟩,⟨Z616,(R Z1577 u63 63),Z2647,Z3892⟩,⟨Z796,Z1865,(R u57 Z2921 57),(R u81 Z4014 81)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2064,(R u64 (R u60 Z3283 60) 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1154 u151 151),Z2217,Z3385⟩,⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R Z1445 u124 124),Z2435,Z3661⟩,⟨Z689,Z1649,Z2683,Z3924⟩,⟨Z820,(R u37 Z1912 37),(R u60 (R u57 Z3003 57) 60),Z4053⟩⟩,⟨⟨Z164,Z1228,(R u37 Z2290 37),Z3471⟩,⟨Z531,Z1510,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3749⟩,⟨Z742,(R (R (R Z1760 u66 66) u97 97) u106 106),Z2790,Z3951⟩,⟨Z943,(R u37 Z1972 37),(R u121 Z3137 121),Z4106⟩⟩,⟨⟨(R Z323 u5 5),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u42 Z2342 42),Z3519⟩,⟨Z592,Z1545,Z2606,Z3817⟩,⟨Z782,(R (R Z1813 u67 67) u97 97),(R u64 Z2874 64),Z3977⟩,⟨(R (R Z1014 u28 28) u148 148),Z2042,(R Z3210 u128 128),Z4152⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1388 u83 83) u89 89),Z2395,Z3608⟩,⟨Z621,(R u127 Z1586 127),(R u60 Z2652 60),(R u81 Z3899 81)⟩,⟨Z802,Z1869,(R u57 Z2926 57),Z4022⟩,⟨(R u21 Z1081 21),(R u57 Z2080 57),Z3319,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1102 u150 150),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3326⟩,⟨(R u42 Z466 42),Z1421,Z2413,Z3632⟩,⟨(R Z644 u5 5),Z1609,(R u60 Z2661 60),Z3908⟩,⟨Z808,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2931 121),Z4032⟩⟩,⟨⟨Z149,Z1190,Z2254,Z3417⟩,⟨Z517,(R u21 Z1458 21),(R (R Z2457 u44 44) u176 176),Z3670⟩,⟨Z703,(R Z1657 u128 128),(R Z2695 u124 124),Z3932⟩,⟨Z894,(R u101 Z1936 101),(R u127 (R u121 Z3037 121) 127),Z4061⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R u57 Z1248 57),(R u101 Z2307 101),Z3491⟩,⟨Z545,Z1517,Z2560,Z3755⟩,⟨Z751,Z1771,Z2806,Z3959⟩,⟨Z956,(R u101 Z1996 101),Z3166,Z4125⟩⟩,⟨⟨Z360,(R (R Z1339 u82 82) u89 89),Z2358,Z3545⟩,⟨Z606,Z1558,(R Z2618 u179 179),Z3854⟩,⟨Z788,Z1825,Z2889,(R u81 Z3988 81)⟩,⟨(R (R Z1037 u82 82) u83 83),Z2051,(R (R u127 Z3262 127) u128 128),(R (R Z1037 u82 82) u83 83)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u21 Z1133 21),Z2188,Z3352⟩,⟨(R u42 Z475 42),Z1426,(R u127 Z2418 127),Z3641⟩,⟨Z677,(R u64 Z1621 64),(R u60 Z2665 60),Z3914⟩,⟨Z812,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2940 121),Z4040⟩⟩,⟨⟨Z156,Z1196,(R (R Z2270 u106 106) u124 124),Z3428⟩,⟨Z521,(R u21 Z1467 21),(R Z2482 u128 128),Z3694⟩,⟨Z724,(R u42 Z1726 42),Z2764,Z3940⟩,⟨Z899,Z1958,(R u121 Z3041 121),Z4070⟩⟩,⟨⟨Z261,Z1288,Z2325,Z3498⟩,⟨Z565,Z1521,(R (R Z2567 u58 58) u178 178),Z3767⟩,⟨Z773,Z1782,(R (R Z2830 u53 53) u63 63),Z3965⟩,⟨(R Z962 u17 17),(R u101 Z2000 101),Z3178,Z4134⟩⟩,⟨⟨(R Z376 u136 136),Z1355,Z2371,Z3560⟩,⟨Z613,Z1570,(R (R Z2643 u83 83) u113 113),Z3870⟩,⟨Z792,(R (R Z1844 u44 44) u164 164),(R Z2909 u128 128),(R u81 Z4002 81)⟩,⟨(R u21 Z1044 21),Z2056,(R u64 (R u60 Z3277 60) 64),(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u21 Z1143 21),(R (R Z2194 u44 44) u171 171),Z3375⟩,⟨Z480,Z1434,Z2426,Z3647⟩,⟨Z684,Z1633,Z2677,(R u81 Z3921 81)⟩,⟨Z817,(R u37 Z1908 37),(R u121 Z2981 121),Z4046⟩⟩,⟨⟨Z161,Z1206,(R u37 Z2284 37),Z3449⟩,⟨Z528,Z1503,(R Z2486 u128 128),Z3745⟩,⟨Z735,(R u42 Z1732 42),(R Z2776 u53 53),Z3945⟩,⟨(R Z908 u17 17),(R u37 Z1969 37),(R u57 Z3124 57),Z4077⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u42 Z2336 42),Z3505⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1538,(R (R Z2591 u82 82) u113 113),Z3810⟩,⟨Z779,Z1796,(R (R Z2855 u87 87) u117 117),Z3972⟩,⟨Z1001,Z2032,(R Z3206 u128 128),Z4144⟩⟩,⟨⟨Z405,(R (R Z1364 u28 28) u155 155),Z2383,Z3603⟩,⟨Z617,(R Z1578 u63 63),Z2648,Z3895⟩,⟨Z798,Z1866,(R u57 Z2922 57),Z4017⟩,⟨(R u21 Z1077 21),(R u57 (R u42 Z2067 42) 57),(R u64 (R Z3288 u63 63) 64),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1182,Z2218,Z3390⟩,⟨Z512,(R Z1446 u124 124),(R u64 Z2438 64),Z3663⟩,⟨Z690,Z1653,Z2685,Z3925⟩,⟨Z821,(R u37 Z1913 37),(R u57 Z3013 57),Z4055⟩⟩,⟨⟨Z184,(R (R Z1231 u86 86) u87 87),(R u37 Z2291 37),Z3473⟩,⟨Z532,Z1511,Z2541,Z3750⟩,⟨Z743,(R (R (R Z1762 u66 66) u97 97) u106 106),Z2791,Z3952⟩,⟨Z944,(R u37 Z1973 37),(R u127 (R u121 Z3143 121) 127),Z4107⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z1335 u82 82) u89 89),(R u42 Z2346 42),Z3521⟩,⟨Z594,(R (R Z1550 u86 86) u93 93),Z2610,Z3820⟩,⟨Z783,(R (R Z1814 u67 67) u97 97),Z2875,Z3979⟩,⟨(R (R Z1015 u28 28) u148 148),Z2043,(R (R u127 Z3258 127) u128 128),Z4163⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1389 u83 83) u89 89),Z2400,Z3609⟩,⟨Z622,(R u127 Z1589 127),(R u60 Z2655 60),Z3901⟩,⟨Z803,Z1870,(R u57 Z2927 57),Z4025⟩,⟨(R u21 Z1082 21),(R u121 Z2102 121),Z3321,(R u21 Z1082 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2081033 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178785) (lf 57349) (lf 57349)) (lf 55528894275589) (lf 103915996946589) (lf 6510321745)) (node (node (lf 110511187435657) (lf 10200834072) (lf 110511187435657) (lf 110511187435657)) (lf 1532079) (lf 1597507) (lf 7047258153)) (node (node (lf 99516339658901) (lf 1925155) (lf 99516339658901) (lf 99516339658901)) (lf 7084346957107568115856) (lf 1925327) (lf 16040911023)) (node (node (lf 121506572230805) (lf 15033983072) (lf 121506572230805) (lf 121506572230805)) (lf 35737953542185) (lf 14698569875) (lf 7986798679))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9463472261) (lf 9463472261)) (lf 1026919682362613892) (lf 34638576148511) (lf 1876069)) (node (node (lf 918828892453732493) (lf 138548666662936) (lf 918828892453732493) (lf 918828892453732493)) (lf 11611185293) (lf 112713432342661) (lf 1080992019110461640)) (node (node (lf 118207768879251) (lf 131952670539816) (lf 118207768879251) (lf 118207768879251)) (lf 12282388627) (lf 15906611405) (lf 132507191877809)) (node (node (lf 720663361889681550) (lf 13422649416) (lf 720663361889681550) (lf 720663361889681550)) (lf 101716973658265) (lf 5839167561) (lf 4722929499901061201980))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (lf 127005875364007) (lf 12819226783) (lf 9003074085041038983332)) (node (node (lf 7674638256168252850316) (lf 131951865233436) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040468655) (lf 127008023060679) (lf 62129722662989)) (node (node (lf 7896026205551422750854) (lf 105565330604086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9002839869819446395028) (lf 1071971074416623758) (lf 1007699)) (node (node (lf 87046200935750735069642768) (lf 15772336214) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 16845856923) (lf 16846135515) (lf 17181819070))) (node (node (node (lf 40134926016521) (lf 98965710602256) (lf 40134926016521) (lf 40134926016521)) (lf 101716705222821) (lf 106115691389089) (lf 1071984270166769830)) (node (node (lf 29138736029715) (lf 15771877406) (lf 29138736029715) (lf 29138736029715)) (lf 62125695639569) (lf 128106595147913) (lf 130307497500845)) (node (node (lf 828750302635262088) (lf 12885590080) (lf 828750302635262088) (lf 828750302635262088)) (lf 855785096552530086) (lf 132506252353741) (lf 1024117)) (node (node (lf 123705863905425) (lf 138553901154406) (lf 123705863905425) (lf 123705863905425)) (lf 68723570810925) (lf 105180088500219139439820828) (lf 17248821441)))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 7084401006900703232156) (lf 141302345474209)) (node (node (lf 7379454313395251101828) (lf 105563317338136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1417261) (lf 811075) (lf 62129453998121)) (node (node (lf 810733704834072708) (lf 100066832859176) (lf 810733704834072708) (lf 810733704834072708)) (lf 8855301943827497287824) (lf 1679437) (lf 1974385)) (node (node (lf 6936696433977169445004) (lf 876611) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35737953443865) (lf 6241820693) (lf 8389615707))) (node (node (node (lf 10000375941) (lf 3293511) (lf 10000375941) (lf 10000375941)) (lf 56628540153895) (lf 106115691405495) (lf 4280131071041755185188)) (node (node (lf 96217938927759) (lf 98966515908636) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 918844288368394372) (lf 1080992018976014504)) (node (node (lf 100615582834823) (lf 12080144436) (lf 100615582834823) (lf 100615582834823)) (lf 4279914871868140961828) (lf 1695823) (lf 141303419117745)) (node (node (lf 1318945) (lf 14362001492) (lf 1318945) (lf 1318945)) (lf 833265998702641304) (lf 712729) (lf 141304224653501))) (node (node (node (lf 13355786375) (lf 3211631) (lf 13355786375) (lf 13355786375)) (lf 1035927981128999046) (lf 35738356260897) (lf 4353927054535982596166)) (node (node (lf 3422740499) (lf 98966650126366) (lf 3422740499) (lf 3422740499)) (lf 12819226767) (lf 118211393151111) (lf 68726792429645)) (node (node (lf 101715094462613) (lf 12214501430) (lf 101715094462613) (lf 101715094462613)) (lf 34638307581975) (lf 62128917192781) (lf 4501537042519412064306)) (node (node (lf 88521357598865) (lf 126458870415456) (lf 88521357598865) (lf 88521357598865)) (lf 35738222026781) (lf 1126020867820241050) (lf 8658067553))) (node (node (node (lf 92918464454791) (lf 13087408144) (lf 92918464454791) (lf 92918464454791)) (lf 6789194545579406164104) (lf 106115557171377) (lf 7047274597)) (node (node (lf 46731190542357) (lf 12080021539) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849705) (lf 1044945627757707400) (lf 9298226494919463764140)) (node (node (lf 102815008792731) (lf 126456722931776) (lf 102815008792731) (lf 102815008792731)) (lf 855784546461073558) (lf 132505178546321) (lf 8389566565)) (node (node (lf 8265006124671624773776) (lf 16913358972) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187765) (lf 139103322218701) (lf 141303419248833)))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 1597575) (lf 1597575)) (lf 125906229469349) (lf 9298010295745849426076) (lf 140752589652128)) (node (node (lf 86321394720901) (lf 10201235480) (lf 86321394720901) (lf 86321394720901)) (lf 4094009381) (lf 1859779) (lf 128108608659625)) (node (node (lf 30238650327059) (lf 109962437656616) (lf 30238650327059) (lf 30238650327059)) (lf 3959857203) (lf 6241755205) (lf 4722875450107926216784)) (node (node (lf 8117414155484147122316) (lf 16107724912) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115288719541) (lf 1761367) (lf 16980598971))) (node (node (node (lf 13221666949) (lf 3244363) (lf 13221666949) (lf 13221666949)) (lf 88859811120685952352403462) (lf 12953575599) (lf 130307766132933)) (node (node (lf 927837190414786694) (lf 13087506460) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228259887) (lf 56630687899719) (lf 876643)) (node (node (lf 118208171532435) (lf 117659824472116) (lf 118208171532435) (lf 118208171532435)) (lf 4279914871868140847124) (lf 7449731143) (lf 9445818464107209818288)) (node (node (lf 35736342749201) (lf 876628) (lf 35736342749201) (lf 35736342749201)) (lf 4094124083) (lf 5704851481) (lf 9445872513899808129212))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (lf 22542605918217) (lf 4722659250934311747616) (lf 4353927053985891008550)) (node (node (lf 10403094675) (lf 13087522846) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 8486466154191170060422) (lf 139104396091621)) (node (node (lf 88520954912905) (lf 126456051843126) (lf 88520954912905) (lf 88520954912905)) (lf 4353683833214512447510) (lf 123709085573321) (lf 2007219)) (node (node (lf 123705863954577) (lf 138553498501216) (lf 123705863954577) (lf 123705863954577)) (lf 68723570860061) (lf 68725718605853) (lf 8657969217))) (node (node (node (lf 110512261111943) (lf 123154966773776) (lf 110512261111943) (lf 110512261111943)) (lf 8560118009301034123400) (lf 141300197728417) (lf 62129454243881)) (node (node (lf 46732801187861) (lf 1597475) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766697) (lf 745551) (lf 13503521126143666798638)) (node (node (lf 837756402579759250) (lf 138551351017536) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813337) (lf 1728595) (lf 7852564533)) (node (lf 811043) (lf 139100906021045) (lf 1135030266232520908) (lf 3260675)))) (node (node (node (node (lf 1409359877) (lf 3277117) (lf 1409359877) (lf 1409359877)) (lf 125905692565637) (lf 35738356244511) (lf 1859683)) (node (node (lf 95118293049477) (lf 126454038577176) (lf 95118293049477) (lf 95118293049477)) (lf 12685025453) (lf 55531042086981) (lf 132506789388489)) (node (node (lf 47832446984199) (lf 125355600674856) (lf 47832446984199) (lf 47832446984199)) (lf 12282405043) (lf 14027432077) (lf 132507192107241)) (node (node (lf 52231030448159) (lf 117661166649416) (lf 52231030448159) (lf 52231030448159)) (lf 106115288719513) (lf 14430126230) (lf 2072701))) (node (node (node (lf 1543577607) (lf 3211601) (lf 1543577607) (lf 1543577607)) (lf 100616656707719) (lf 12819325087) (lf 9003074085041039229092)) (node (node (lf 114909770817679) (lf 123155772080156) (lf 114909770817679) (lf 114909770817679)) (lf 7449600047) (lf 98531217785703672605851654) (lf 1925347)) (node (node (lf 118209782210711) (lf 12080472116) (lf 118209782210711) (lf 118209782210711)) (lf 103915996881045) (lf 14027448463) (lf 958515)) (node (node (lf 53330676293661) (lf 123159664394326) (lf 53330676293661) (lf 53330676293661)) (lf 12685107355) (lf 598041) (lf 16846282943))) (node (node (node (lf 22541129293831) (lf 85771570872336) (lf 22541129293831) (lf 22541129293831)) (lf 3837174995301750308872) (lf 106115691421881) (lf 131407143297191)) (node (node (lf 14161207443) (lf 123155906297886) (lf 14161207443) (lf 14161207443)) (lf 35737416605713) (lf 114912455614661) (lf 139104396091565)) (node (node (lf 720660063086346376) (lf 138550679928886) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015777091735) (lf 123709085573265) (lf 1859795)) (node (node (lf 123705863938201) (lf 138553766936676) (lf 123705863938201) (lf 123705863938201)) (lf 35738221912093) (lf 68725987057693) (lf 17249050849))) (node (node (node (lf 92919001325701) (lf 131951059927056) (lf 92919001325701) (lf 92919001325701)) (lf 10994736881380318609442) (lf 9445602264933595545760) (lf 7584161893)) (node (node (lf 86321931657363) (lf 15033172003) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607917) (lf 1794253) (lf 132507192058031)) (node (node (lf 981886983952621714) (lf 1597524) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362543159) (lf 6107619411) (lf 16443547829)) (node (lf 29139809902597) (lf 139101174472885) (lf 52232909938719) (lf 3178761))))) (node (node (node (node (node (lf 155655) (lf 3293473) (lf 155655) (lf 155655)) (lf 88253503491431971867082756) (lf 139100905971885) (lf 4722803383716721328160)) (node (node (lf 110512261177481) (lf 92369177608216) (lf 110512261177481) (lf 110512261177481)) (lf 1925295) (lf 565315) (lf 57731139051561)) (node (node (lf 99516071190661) (lf 16107044899) (lf 99516071190661) (lf 99516071190661)) (lf 8855301943827497320616) (lf 1794243) (lf 131407143362735)) (node (node (lf 103914386186381) (lf 15301640259) (lf 103914386186381) (lf 103914386186381)) (lf 4362543157) (lf 981902380672499858) (lf 7986798647))) (node (node (node (lf 10000343173) (lf 3195205) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 34638307647519) (lf 4280131071041755430980)) (node (node (lf 918828892453707908) (lf 86871887822876) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218149) (lf 125907571875973) (lf 1080992019110461608)) (node (node (lf 87421443301511) (lf 138549740404776) (lf 87421443301511) (lf 87421443301511)) (lf 12550824083) (lf 14832738445) (lf 132507057856721)) (node (node (lf 855771900802187414) (lf 15772221512) (lf 855771900802187414) (lf 855771900802187414)) (lf 106115288604825) (lf 712789) (lf 4722929499900524331068))) (node (node (node (lf 9597689991) (lf 3260781) (lf 9597689991) (lf 9597689991)) (lf 127005875298439) (lf 7084410014100092207262) (lf 1892455)) (node (node (lf 7674638256168252850312) (lf 138548935098396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226791) (lf 118210990497927) (lf 62129722662957)) (node (node (lf 1253401) (lf 12214362166) (lf 1253401) (lf 1253401)) (lf 9002857884217955877012) (lf 1712209) (lf 1007667)) (node (node (lf 88521357631641) (lf 131955757547606) (lf 88521357631641) (lf 88521357631641)) (lf 9224227824150620029082) (lf 14832853147) (lf 16779165886))) (node (node (node (lf 40134926082057) (lf 100065222246416) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289445) (lf 106115691323553) (lf 1071983720075411622)) (node (node (lf 29139004465171) (lf 131951999451166) (lf 29139004465171) (lf 29139004465171)) (lf 62126769446929) (lf 1044949476249747652) (lf 139104127393965)) (node (node (lf 1269787) (lf 117660629778496) (lf 1269787) (lf 1269787)) (lf 855785096552530070) (lf 123709085556881) (lf 958565)) (node (node (lf 123708011454617) (lf 16107044971) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810909) (lf 139103322218715) (lf 141304224686305)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (lf 95119098552453) (lf 9298023808194401697964) (lf 141302345375905)) (node (node (lf 7379454317793297612932) (lf 10201096216) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3288703013) (lf 1614019) (lf 7047028777)) (node (node (lf 1237015) (lf 105564391079976) (lf 1237015) (lf 1237015)) (lf 8855301943827363070096) (lf 5436448837) (lf 62129856946225)) (node (node (lf 8117288054694580748428) (lf 1925187) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4362543145) (lf 5704818709) (lf 8389615675))) (node (node (node (lf 11074117765) (lf 3342663) (lf 11074117765) (lf 11074117765)) (lf 56628540203047) (lf 12953575611) (lf 130307766132963)) (node (node (lf 113810124972175) (lf 100066027552796) (lf 113810124972175) (lf 113810124972175)) (lf 8707709976289488437388) (lf 1026932878448541828) (lf 1925227)) (node (node (lf 118207768879239) (lf 13087703092) (lf 118207768879239) (lf 118207768879239)) (lf 4279914871868140961812) (lf 5436465223) (lf 9445818464107210014928)) (node (node (lf 35736342749213) (lf 15033172052) (lf 35736342749213) (lf 35736342749213)) (lf 864792845495894168) (lf 794709) (lf 9445872513900345131228))) (node (node (node (lf 10134610055) (lf 3244399) (lf 10134610055) (lf 10134610055)) (lf 1035927981531652230) (lf 35738356162593) (lf 4353927054535982596134)) (node (node (lf 5570256915) (lf 100066161770526) (lf 5570256915) (lf 5570256915)) (lf 16040583343) (lf 127008023044231) (lf 110016382146554406048989228)) (node (node (lf 88520954929289) (lf 117659958689846) (lf 88520954929289) (lf 88520954929289)) (lf 2287648496959042666518) (lf 62127843385361) (lf 2056437)) (node (node (lf 106113677910169) (lf 15033262176) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311931) (lf 1810525) (lf 8658067521))) (node (node (node (lf 110510650499207) (lf 109960827043856) (lf 110510650499207) (lf 110510650499207)) (lf 8560118009301034123428) (lf 106115557171361) (lf 57731273498665)) (node (node (lf 29138736029701) (lf 12214255651) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783057) (lf 1044949476249747592) (lf 1957999)) (node (node (lf 120407194837147) (lf 12885778496) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 132506252353681) (lf 8389566549)) (node (node (lf 303139) (lf 138554572243056) (lf 303139) (lf 303139)) (lf 106115557187741) (lf 123709890863261) (lf 1157563658807279808)))) (node (node (node (node (lf 1597587) (lf 3260715) (lf 1597587) (lf 1597587)) (lf 125905424130181) (lf 9298023808193998979228) (lf 1153045214430625952)) (node (node (lf 95117487743109) (lf 117657945423896) (lf 95117487743109) (lf 95117487743109)) (lf 7315234853) (lf 1613893) (lf 132506789404873)) (node (node (lf 47832446984211) (lf 11274977320) (lf 47832446984211) (lf 47832446984211)) (lf 3557187603) (lf 14027432133) (lf 4722875450107926216752)) (node (node (lf 8117414157133615890572) (lf 16912449603) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 101717107974313) (lf 4353854987594686316566) (lf 2056411))) (node (node (node (lf 13221798021) (lf 3293515) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 12953575583) (lf 130307766132901)) (node (node (lf 927837191354310790) (lf 109961632350236) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449485359) (lf 56630687948871) (lf 1007723)) (node (node (lf 118209782145171) (lf 123157382692916) (lf 118209782145171) (lf 118209782145171)) (lf 101716973740197) (lf 7449862223) (lf 9445818464106941382832)) (node (node (lf 53330676293663) (lf 1925204) (lf 53330676293663) (lf 53330676293663)) (lf 8254906427) (lf 696345) (lf 9335178535360133824700))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (lf 3837174995301750325284) (lf 4722659250934311682080) (lf 131407277777095)) (node (node (lf 12013707411) (lf 109961766567966) (lf 12013707411) (lf 12013707411)) (lf 35737416622121) (lf 8486466157489704943750) (lf 132507057823949)) (node (node (lf 101715631349909) (lf 12214689846) (lf 101715631349909) (lf 101715631349909)) (lf 4353710855362368028694) (lf 132505178595529) (lf 2056419)) (node (node (lf 123708011454623) (lf 126459138850916) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977645) (lf 68725987057749) (lf 8657838145))) (node (node (node (lf 84122371432581) (lf 125353990062096) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034107016) (lf 141300197630113) (lf 7047274569)) (node (node (lf 46732801122309) (lf 13422362659) (lf 46732801122309) (lf 46732801122309)) (lf 97318390276241) (lf 12175328519692063703106) (lf 13503516619794991923246)) (node (node (lf 981871590655615122) (lf 13422362691) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825655861) (lf 5839167571) (lf 7852433461)) (node (lf 1351717) (lf 139100906021021) (lf 1008927827197264028) (lf 3293443)))) (node (node (node (node (lf 2483101701) (lf 3277119) (lf 2483101701) (lf 2483101701)) (lf 125906229436549) (lf 35738356211759) (lf 6913040483)) (node (node (lf 112710479093893) (lf 10201423896) (lf 112710479093893) (lf 112710479093893)) (lf 11879686285) (lf 55531042021381) (lf 132506789388457)) (node (node (lf 84023517438318590189256710) (lf 126455112319016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550840499) (lf 14832738501) (lf 132507192107217)) (node (node (lf 88521357615255) (lf 123158724870216) (lf 88521357615255) (lf 88521357615255)) (lf 101717107875993) (lf 118211594469526) (lf 68726792364093))) (node (node (node (lf 4764803079) (lf 3178845) (lf 4764803079) (lf 4764803079)) (lf 127005875314855) (lf 105015642808479) (lf 8707908163813707907236)) (node (node (lf 6493974569610265067656) (lf 125354795368476) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702695) (lf 118211393167559) (lf 2056427)) (node (node (lf 118209782145159) (lf 15772057652) (lf 118209782145159) (lf 118209782145159)) (lf 6936804533563976614036) (lf 16040714439) (lf 1007735)) (node (node (lf 35736342700049) (lf 125358687682646) (lf 35736342700049) (lf 35736342700049)) (lf 16845873339) (lf 1794139) (lf 17181917422))) (node (node (node (lf 40134925950983) (lf 86871082516496) (lf 40134925950983) (lf 40134925950983)) (lf 128104447402149) (lf 106115691421873) (lf 1071984270166999238)) (node (node (lf 14161240211) (lf 125354929586206) (lf 14161240211) (lf 14161240211)) (lf 62126769446957) (lf 128106595147973) (lf 132507057627309)) (node (node (lf 828750302635278484) (lf 12885450816) (lf 828750302635278484) (lf 828750302635278484)) (lf 101717107859607) (lf 123709085556937) (lf 1859763)) (node (node (lf 123705863938193) (lf 15435915366) (lf 123705863938193) (lf 123705863938193)) (lf 68723839311917) (lf 68725718556749) (lf 17249050817))) (node (node (node (lf 110511187370117) (lf 138548129792016) (lf 110511187370117) (lf 110511187370117)) (lf 1433773) (lf 9445602264933595480224) (lf 62129454227529)) (node (node (lf 99516071190675) (lf 15301640227) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833297) (lf 1925325) (lf 16175194319)) (node (node (lf 1286173) (lf 14362001475) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 5839151123) (lf 974951)) (node (lf 55528894308389) (lf 106115557073053) (lf 52232641437727) (lf 3178773))))) (node (node (node (node (node (lf 286727) (lf 3178789) (lf 286727) (lf 286727)) (lf 88255274378863047984037892) (lf 139100905971869) (lf 141302345474257)) (node (node (lf 110512261243017) (lf 98966247473176) (lf 110512261243017) (lf 110512261243017)) (lf 1925307) (lf 581699) (lf 7584161865)) (node (node (lf 99516339626117) (lf 16912449571) (lf 99516339626117) (lf 99516339626117)) (lf 8855234388183685070992) (lf 1925339) (lf 16040714415)) (node (node (lf 121508719730843) (lf 15435874371) (lf 121508719730843) (lf 121508719730843)) (lf 3825639465) (lf 5704933397) (lf 7986667575))) (node (node (node (lf 11074084997) (lf 3211591) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 11732417495893935505438) (lf 4280131071041755430948)) (node (node (lf 87420906365063) (lf 10469269532) (lf 87420906365063) (lf 87420906365063)) (lf 12684992653) (lf 125907840311429) (lf 1049465172316979368)) (node (node (lf 100615985504407) (lf 100067638165556) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 15906480269) (lf 132507057660081)) (node (node (lf 855771900802187406) (lf 131954818023496) (lf 855771900802187406) (lf 855771900802187406)) (lf 864792845495992488) (lf 794711) (lf 4722929496601989447740))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (lf 819750800968704134) (lf 1581121) (lf 56631493189671)) (node (node (lf 7674638256168252833928) (lf 10603487262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745419407) (lf 127007083520135) (lf 68727060930637)) (node (node (lf 88520954929301) (lf 13087719478) (lf 88520954929301) (lf 88520954929301)) (lf 9002857885867424645268) (lf 62127843434569) (lf 811059)) (node (node (lf 88521357631633) (lf 138552827412566) (lf 88521357631633) (lf 88521357631633)) (lf 1548349) (lf 14698569883) (lf 2105473))) (node (node (node (lf 79791760533807327459983364) (lf 105562780467216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128105521225897) (lf 141300197744817) (lf 1908841)) (node (node (lf 46732801122323) (lf 138549069316126) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783081) (lf 936859236700815496) (lf 8855504637150434525356)) (node (node (lf 10404369013426501156891) (lf 123158187999296) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 828762948696850582) (lf 132506252353737) (lf 958549)) (node (node (lf 123708011454609) (lf 16108052592) (lf 123708011454609) (lf 123708011454609)) (lf 68723570745373) (lf 123709890977949) (lf 141304224686273)))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 9298023808194401697948) (lf 140752589652176)) (node (node (lf 7379454317793767399558) (lf 13087473688) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 4094042157) (lf 1630403) (lf 132506789404901)) (node (node (lf 30238650343447) (lf 11274838056) (lf 30238650343447) (lf 30238650343447)) (lf 1466419) (lf 6241787981) (lf 70926084186161)) (node (node (lf 8117414157133615939732) (lf 1925315) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362543129) (lf 51132995510293) (lf 2072827))) (node (node (node (lf 13221601413) (lf 3162443) (lf 13221601413) (lf 13221601413)) (lf 56628540137479) (lf 106115691372719) (lf 130307497681093)) (node (node (lf 113811198713999) (lf 105563585773596) (lf 113811198713999) (lf 113811198713999)) (lf 1433647) (lf 1630279) (lf 893035)) (node (node (lf 118209782161559) (lf 109963242962996) (lf 118209782161559) (lf 118209782161559)) (lf 4279896855820162596884) (lf 6376005711) (lf 9445818464107210014896)) (node (node (lf 53328528793629) (lf 15301640276) (lf 53328528793629) (lf 53328528793629)) (lf 864792845361676440) (lf 6510256153) (lf 9445872513900345131196))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 2398355985748246003744) (lf 4353900032388126785574)) (node (node (lf 3025491222364862709779) (lf 105563719991326) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040452239) (lf 7896134315035445444742) (lf 110016824881924623630434348)) (node (node (lf 101715631349911) (lf 123157516910646) (lf 101715631349911) (lf 101715631349911)) (lf 4353710855362368127014) (lf 62128917192721) (lf 2007267)) (node (node (lf 123705863954585) (lf 15772418144) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504349) (lf 53332555816989) (lf 70926889525313))) (node (node (node (lf 92919001325703) (lf 9664364560) (lf 92919001325703) (lf 92919001325703)) (lf 8560081976655523119240) (lf 106115557105825) (lf 7584161895)) (node (node (lf 46732801155093) (lf 12885426211) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607919) (lf 1044949476249731208) (lf 62129856897103)) (node (node (lf 120407060603027) (lf 15772155968) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558581) (lf 8855378520966094717072) (lf 8389566517)) (node (lf 319523) (lf 139101174472891) (lf 139103322218653) (lf 3227907)))) (node (node (node (node (lf 106662426886276) (lf 3309867) (lf 106662426886276) (lf 106662426886276)) (lf 99517413499013) (lf 1564735) (lf 140752589553824)) (node (node (lf 95118293082253) (lf 123155503644696) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 55531042054213) (lf 132506789404841)) (node (node (lf 30238650327047) (lf 117659019165736) (lf 30238650327047) (lf 30238650327047)) (lf 3959873587) (lf 14832771277) (lf 4722875450107657584688)) (node (node (lf 1302559) (lf 16913031292) (lf 1302559) (lf 1302559)) (lf 101717107974297) (lf 118211661586583) (lf 2056379))) (node (node (node (lf 7231862348606289805445) (lf 3342667) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96218610196615) (lf 105015911309471) (lf 130307497435301)) (node (node (lf 1187857) (lf 10469670940) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 56630151012359) (lf 1941739)) (node (node (lf 100615985488007) (lf 125356405981236) (lf 100615985488007) (lf 100615985488007)) (lf 103916265447589) (lf 14027448519) (lf 9445818463007429755056)) (node (node (lf 35736342732825) (lf 16107044948) (lf 35736342732825) (lf 35736342732825)) (lf 12819341499) (lf 794697) (lf 9445872510601273245884))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3837174991453258285064) (lf 4722659250934043246624) (lf 131407277777063)) (node (node (lf 14161191059) (lf 10603888670) (lf 14161191059) (lf 14161191059)) (lf 62126769446959) (lf 1646665) (lf 132507057823917)) (node (node (lf 101715631349897) (lf 15772074038) (lf 101715631349897) (lf 101715631349897)) (lf 101717107957927) (lf 114912858284177) (lf 2056403)) (node (node (lf 88521223381137) (lf 15772450916) (lf 88521223381137) (lf 88521223381137)) (lf 35738221977629) (lf 53332555767837) (lf 70926084087873))) (node (node (node (lf 92918464454789) (lf 126453501706256) (lf 92918464454789) (lf 92918464454789)) (lf 385059) (lf 7121298999747529801888) (lf 7047274537)) (node (node (lf 83418980732527781374738436) (lf 688163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030833321) (lf 1695949) (lf 16175194343)) (node (node (lf 981886983952629915) (lf 13423370312) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953558569) (lf 6107603027) (lf 16980549861)) (node (lf 29140078370853) (lf 106115557138605) (lf 1135028616763637916) (lf 3326211)))) (node (node (node (node (lf 2483200005) (lf 3326271) (lf 2483200005) (lf 2483200005)) (lf 810742502202318980) (lf 35738356211743) (lf 15504023779)) (node (node (lf 112711552966797) (lf 15771828248) (lf 112711552966797) (lf 112711552966797)) (lf 15906250925) (lf 97926090784102505085681668) (lf 128108474212521)) (node (node (lf 87421443301523) (lf 11275165736) (lf 87421443301523) (lf 87421443301523)) (lf 12148170899) (lf 15906480325) (lf 132507192107185)) (node (node (lf 105014166282391) (lf 125357748158536) (lf 105014166282391) (lf 105014166282391)) (lf 106115288703145) (lf 14430027926) (lf 4722929499901061333084))) (node (node (node (lf 2617434119) (lf 3293535) (lf 2617434119) (lf 2617434119)) (lf 127004935774343) (lf 12819292335) (lf 9003056068993060733092)) (node (node (lf 7674566190327676371080) (lf 126454307012636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819243183) (lf 127007486189767) (lf 1941613)) (node (node (lf 6715326495144419672198) (lf 131953475846196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9002857885867424759972) (lf 13893165199) (lf 974899)) (node (node (lf 53330676293657) (lf 126458199326806) (lf 53330676293657) (lf 53330676293657)) (lf 12819325083) (lf 6376104027) (lf 140754267521214))) (node (node (node (lf 22541129293829) (lf 9663963152) (lf 22541129293829) (lf 22541129293829)) (lf 101716705222823) (lf 106115691421857) (lf 1071984270166999206)) (node (node (lf 7748434236364146507923) (lf 126454441230366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416572945) (lf 110514274869385) (lf 139104127590605)) (node (node (lf 828746454143238280) (lf 13087801408) (lf 828746454143238280) (lf 828746454143238280)) (lf 100617327796375) (lf 132505178579145) (lf 1728691)) (node (node (lf 123708011454621) (lf 15772467302) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311901) (lf 68725718556701) (lf 17248952545))) (node (node (node (lf 110512261111941) (lf 85772107743256) (lf 110512261111941) (lf 110512261111941)) (lf 1532077) (lf 9445602264933327044768) (lf 62129454227497)) (node (node (lf 99516339626131) (lf 15435874339) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607913) (lf 1695939) (lf 16175194287)) (node (node (lf 88521223397525) (lf 14362894422) (lf 88521223397525) (lf 88521223397525)) (lf 3825655849) (lf 14698602707) (lf 974935)) (node (lf 55528088969221) (lf 139101174472877) (lf 12913153249393756454942) (lf 3277079))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227941) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274414894044026257412) (lf 139100905906333) (lf 123709890896033)) (node (node (lf 7379382255801213173892) (lf 100065759117336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128655344124076) (lf 680003) (lf 7584161833)) (node (node (lf 702645114753925252) (lf 98967321215016) (lf 702645114753925252) (lf 702645114753925252)) (lf 8855301943827497320592) (lf 1053962173398220994) (lf 8855513644349823500462)) (node (node (lf 121506572181645) (lf 15436636262) (lf 121506572181645) (lf 121506572181645)) (lf 3825639449) (lf 6241820741) (lf 2056315))) (node (node (node (lf 13221568645) (lf 3227975) (lf 13221568645) (lf 13221568645)) (lf 30239321546759) (lf 11732412989545260630046) (lf 4280113054993776934948)) (node (node (lf 113809185431687) (lf 92369446043676) (lf 113809185431687) (lf 113809185431687)) (lf 15906349229) (lf 1026932878649893058) (lf 1080992019110232232)) (node (node (lf 118208171548823) (lf 105565196386356) (lf 118208171548823) (lf 118208171548823)) (lf 2213861519564692815892) (lf 8707854109071898083468) (lf 141303419314353)) (node (node (lf 855771900802154638) (lf 138551887888456) (lf 855771900802154638) (lf 855771900802154638)) (lf 864792845495992472) (lf 712777) (lf 139105067180221))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (lf 1035923583082487942) (lf 35738356260913) (lf 61029808136231)) (node (node (lf 1543675923) (lf 92369580261406) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 127008023109831) (lf 68727060930605)) (node (node (lf 84122774184073) (lf 109963377180726) (lf 84122774184073) (lf 84122774184073)) (lf 1499191) (lf 62128917192783) (lf 679987)) (node (node (lf 123705863954589) (lf 125359358771296) (lf 123705863954589) (lf 123705863954589)) (lf 35738222026805) (lf 16846119067) (lf 8658067569))) (node (node (node (lf 84122371432583) (lf 9664225296) (lf 84122371432583) (lf 84122371432583)) (lf 128104984289417) (lf 141300197744801) (lf 62129454243941)) (node (node (lf 29139004497941) (lf 11274616867) (lf 29139004497941) (lf 29139004497941)) (lf 97318524493969) (lf 8560226109437932765320) (lf 9298240007368015970476)) (node (node (lf 87421711769747) (lf 125357211287616) (lf 87421711769747) (lf 87421711769747)) (lf 855785096552431766) (lf 123709085524113) (lf 958517)) (node (node (lf 7084274890716363292816) (lf 16912449643) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95509714816837451367415836) (lf 139103053766813) (lf 141304224555201)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (lf 99517145063557) (lf 9298023808194401632412) (lf 123709823778976)) (node (node (lf 7379454317793767399556) (lf 109961363914776) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 7315267629) (lf 1728707) (lf 128108608659657)) (node (node (lf 47832447000599) (lf 13087604776) (lf 47832447000599) (lf 47832447000599)) (lf 3691421747) (lf 7315529805) (lf 62129722499121)) (node (node (lf 8117414157133615939724) (lf 16107044931) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 3825541145) (lf 4280059003001081724948) (lf 16980599003))) (node (node (node (lf 11074183301) (lf 3195211) (lf 11074183301) (lf 11074183301)) (lf 88858040197222780681601030) (lf 12953575607) (lf 130307497681061)) (node (node (lf 113811198828687) (lf 10469531676) (lf 113811198828687) (lf 113811198828687)) (lf 3288719399) (lf 56630151028807) (lf 909419)) (node (node (lf 100615985488019) (lf 12080283700) (lf 100615985488019) (lf 100615985488019)) (lf 4279914870218672078868) (lf 7449747535) (lf 8892402629997261095088)) (node (node (lf 35736342749209) (lf 15435874388) (lf 35736342749209) (lf 35736342749209)) (lf 4228358203) (lf 696393) (lf 9445872513900345000124))) (node (node (node (lf 11208417415) (lf 3342703) (lf 11208417415) (lf 11208417415)) (lf 26940786663461) (lf 4722659250934311747632) (lf 4353927054535982366758)) (node (node (lf 10134659219) (lf 10603749406) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715618958) (lf 8486430125394151096454) (lf 110016824868412175078228012)) (node (node (lf 101715094462601) (lf 125356540198966) (lf 101715094462601) (lf 101715094462601)) (lf 4353710855362368126998) (lf 101553310987325458780586000) (lf 2007251)) (node (node (lf 106113677910161) (lf 131956428636256) (lf 106113677910161) (lf 106113677910161)) (lf 68723570860085) (lf 68725718605909) (lf 8657969249))) (node (node (node (lf 110511187370119) (lf 117657408552976) (lf 110511187370119) (lf 110511187370119)) (lf 8560118005452542083208) (lf 141300197728433) (lf 62129454243913)) (node (node (lf 29139004465157) (lf 548899) (lf 29139004465157) (lf 29139004465157)) (lf 132503030849681) (lf 745549) (lf 62129856897071)) (node (node (lf 120409073885339) (lf 131954281152576) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813353) (lf 8855446076609906966672) (lf 7852564565)) (node (lf 417827) (lf 103916399665309) (lf 139103053652125) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 3326251) (lf 1089541) (lf 1089541)) (lf 125906229502117) (lf 35738356244535) (lf 1153045214430625952)) (node (node (lf 112710479126669) (lf 125354526933016) (lf 112710479126669) (lf 112710479126669)) (lf 11879686309) (lf 46734143692805) (lf 128108608430249)) (node (node (lf 47832447049751) (lf 123156577386536) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 15906513101) (lf 4722875449008145956912)) (node (node (lf 34636831121431) (lf 13422461000) (lf 34636831121431) (lf 34636831121431)) (lf 106115288719529) (lf 14430126278) (lf 16846119099))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (lf 127005338443943) (lf 12819325111) (lf 9003074085041039229124)) (node (node (lf 44532435656713) (lf 117658213859356) (lf 44532435656713) (lf 44532435656713)) (lf 7449468967) (lf 98530627489893313900199942) (lf 1958123)) (node (node (lf 118208171532423) (lf 126455917625396) (lf 118208171532423) (lf 118208171532423)) (lf 103916265447573) (lf 16040730831) (lf 1007733)) (node (node (lf 35736342732817) (lf 16912449620) (lf 35736342732817) (lf 35736342732817)) (lf 12685107379) (lf 794649) (lf 17249034479))) (node (node (node (lf 1122313) (lf 83572547584016) (lf 1122313) (lf 1122313)) (lf 3837174995301750325256) (lf 4722659249834531618848) (lf 128108608413863)) (node (node (lf 10403111059) (lf 117658348077086) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 5436416009) (lf 139104396091597)) (node (node (lf 6789122479188201341064) (lf 131953610063926) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091751) (lf 132506252353743) (lf 2056371)) (node (node (lf 106113677893785) (lf 131956697071716) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311925) (lf 53332555702301) (lf 17249050865))) (node (node (node (lf 110510650499205) (lf 15771762704) (lf 110510650499205) (lf 110510650499205)) (lf 483363) (lf 9445602264933595545776) (lf 57731273269289)) (node (node (lf 83418980840616371656237060) (lf 14362001443) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 106114751766673) (lf 1679555) (lf 132507192058063)) (node (node (lf 981886983818403986) (lf 688195) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953558553) (lf 5704933395) (lf 16980549813)) (node (lf 55528357437477) (lf 106115557138589) (lf 53332689936415) (lf 3350935)))) (node (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (lf 1026915284316102788) (lf 35738356146207) (lf 1053968771944571074)) (node (node (lf 918820095555379332) (lf 131951596797976) (lf 918820095555379332) (lf 918820095555379332)) (lf 12684992677) (lf 125907840344261) (lf 132506789159081)) (node (node (lf 100615582834835) (lf 15771959336) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 13758931085) (lf 132507192074417)) (node (node (lf 87421577519247) (lf 126457259802696) (lf 87421577519247) (lf 87421577519247)) (lf 106115288703129) (lf 118211594469526) (lf 4722929499901061333052))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (lf 100617059360903) (lf 12819292319) (lf 9003074083391570215076)) (node (node (lf 7674638247921714299016) (lf 15771861020) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702671) (lf 113812943986823) (lf 68727060930661)) (node (node (lf 7895918115861830975622) (lf 138550545711156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9002857885867424759956) (lf 16040714383) (lf 1007715)) (node (node (lf 53330676293649) (lf 14362173526) (lf 53330676293649) (lf 53330676293649)) (lf 16845889723) (lf 6376087579) (lf 17181917374))) (node (node (node (lf 22541666230281) (lf 92368640737296) (lf 22541666230281) (lf 22541666230281)) (lf 128104984289447) (lf 106115691389105) (lf 1044962122311188646)) (node (node (lf 1220629) (lf 10604077086) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 114912455614601) (lf 139104127590573)) (node (node (lf 828750302635278472) (lf 109964048269376) (lf 828750302635278472) (lf 828750302635278472)) (lf 105015642742935) (lf 114912724066449) (lf 1126034062429536434)) (node (node (lf 106113677861009) (lf 131956831289446) (lf 106113677861009) (lf 106113677861009)) (lf 33538661785629) (lf 68725718491165) (lf 17248952513))) (node (node (node (lf 92919001391241) (lf 86871619387416) (lf 92919001391241) (lf 92919001391241)) (lf 1925293) (lf 9445602263833815416992) (lf 7047258185)) (node (node (lf 86321931657349) (lf 876579) (lf 86321931657349) (lf 86321931657349)) (lf 132503030800529) (lf 1794255) (lf 16040911055)) (node (node (lf 103914654638235) (lf 15033172035) (lf 103914654638235) (lf 103914654638235)) (lf 3825655833) (lf 14430134419) (lf 974903)) (node (lf 55528894341157) (lf 139101174472861) (lf 1843297) (lf 3293467))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6ac4f6c41d08a1 0xe2c1bc890893df 0x16d42d5899693e3 0x27d62d289aa93e7) (w 0x168c4dc49f79352 0x524fbc9f70b56 0xd124fcc06700e6 0x100419dc33b0ea2)) (q (w 0xd8a4fdc105042a 0x83c19d49fd8632 0xa840c449ff820a 0x10c41434a01853e) (w 0x1ec00a442b8856 0x1f8430b4a0380de 0x1ed43a587b0940b 0x1dcc076832a8f63))) (q (q (w 0xe7c19f47b5861e 0x1d141a84a0787ee 0x1d343204a098c9a 0x1d6c32e463b8c76) (w 0x282e3aa87ba8c83 0x5f60be80d102e1 0x62c0c983b902f1 0x283e187834e941b)) (q (w 0x49c2cc4a11822e 0x3ec08180149427 0x59c07e8188942b 0x4740918014942f) (w 0x286e25d859c9433 0x92a50ec0e70655 0x26b250fc2c306ae 0x28864da89b70da2)))) (q (q (q (w 0x242a511c1cd02bd 0x57a512c3a1073e 0x186c3244a278396 0x1e343ed87ae9453) (w 0x28b642a882e9457 0x1eba421c84d1085 0x1ddc5154a2f8f1a 0x1f843084a3187f2)) (q (w 0x28d622082869467 0x15251bc66d0e29 0x10fc1b340558986 0x28ee21f83629473) (w 0x242c4af869d12cd 0x28fe3688636947b 0x197a520c3730659 0x29162608a438476))) (q (q (w 0x220a523c4c10cbd 0x2264449888f148a 0x28ec4434a49910e 0x220c34b8a489497) (w 0x166a524c899111e 0xe744444a4d8982 0x1eb2512ca251106 0x130c2ce4a4f8f1a)) (q (w 0x8444ea828694a3 0x1f645174a538412 0x29563c883c2945f 0x163a52bc669138d) (w 0xbc41434a598eca 0x29764d9842a94b7 0x185a52fc2fd08fd 0xc3c5204a618aca))))) (q (q (q (q (w 0xcc439c83269483 0xcc636887b0864f 0x298e3a887570f59 0x20ca532c777125d) (w 0x9e42798815107e 0x29a611c836494cf 0xcea535c4c30029 0x10541b14a6d8412)) (q (w 0x1ddc1fc87ae94df 0x72c219847c94e3 0x9e43fb881694e7 0x8242158476902f) (w 0x10bc23c4a7587f2 0x29e63a2862694ef 0x29ee20287770f5d 0x115253ec791050d))) (q (q (w 0x1d9c5204a7f882a 0x22d4080892e9483 0x241c1cd89249503 0xe841ca89089507) (w 0x144c2754a839506 0xa5c1434a8589d2 0x24741cd8952950f 0x2a2e36b87b09513)) (q (w 0x19e444b4a8d8bde 0x101419f4a8f913e 0x2a4e21b82869523 0x2a5649981e3124d) (w 0x2582535c48d14d5 0x258a54bc9ab03c6 0x259254cc9b903c6 0x236254dc1d903ae)))) (q (q (q (w 0x1ec254ec1d90386 0x1b443954a9f8d7a 0x2a8e3ae83649543 0x1832552c78f0b91) (w 0x2aa62b08aa78bd2 0x185240ac81504f1 0x8f41384aab839a 0x17b453d4aad8d2e)) (q (w 0x2ac628e872a955f 0x5b62c0816d0b91 0x1cd2559c7d1113d 0x5255ac6d905ea) (w 0x58255bc12b0242 0x5255cc1d70202 0x4ac09088d191a2 0x286446b4abb824e))) (q (q (w 0x235255ecabb12fa 0x2a4250cc9791432 0x11fa548c3190eee 0xc9a55fc1d707fe) (w 0x1afc3d24ac183f6 0x2b1604081589587 0x115a563c08102bd 0x37c0ae4ac985c6)) (q (w 0x3fc0b04acb8216 0x1e5e3cb875e959b 0x21fa567c7470655 0x28b44244ad18366) (w 0x1e343dd484989e6 0x204442887ec945b 0xa8c3734ad3800e 0x9ca56ac6370c7a)))))) (q (q (q (q (q (w 0x2b5e373829d0546 0x2b661f88403050d 0x189256dc30f0651 0x179c2e44add8e7e) (w 0xc6c1434adf82d6 0x2b8e36e863695c3 0xdb4572c30f0699 0x2ba604b80bc95cf)) (q (w 0xfce1f98407050d 0x3723fac7f70fe9 0x1e4c3af47f7863a 0x2bb618f875e95d7) (w 0xa1a577c1fb04a5 0x1e3c3af4af1863e 0x2bd6214847895e7 0x2bde4a786bf12ad))) (q (q (w 0x1cb429a86db0a0d 0x1caa57cc48d0e66 0x284257dc733053a 0xb7c22a4a118f0a) (w 0x1cac57d86e895fb 0x2c063ca828695ff 0x22a2581c6c70f3d 0x1af43ce40e981d2)) (q (w 0x1fbc3f68006960b 0xb0c15d84768fdb 0x1ccc28b86e88fdf 0x5a40d14b078e5a) (w 0x2c2e3a183509613 0xd8a586c57d0f2d 0xcf2587c24115e2 0x8dc1434b118632)))) (q (q (q (w 0x2b4e56982789627 0x9e258ac2171621 0x1d141a648119022 0x2c6639f8622962f) (w 0xa1a418c83109e5 0xfbc1434b1b87d2 0xa7c19f4b1d8802 0x1dcc076832c963f)) (q (w 0x3a607680e89643 0x18e2591c0910325 0x1aec5804b258dbe 0x7ac0f78b209603) (w 0x2c9e3c987c29643 0xd4a594c16b0a0d 0x1ef2595c785083a 0x1cf41a54b2d8f1a))) (q (q (w 0x10fc3e1434b86a6 0x1cf604a80c086a7 0xcac597c7430f41 0x2cce0b380dc9663) (w 0x2f259ac4390f85 0x3c41954b3780e6 0x2cee3b683e31673 0x1e7259ec41d15cd)) (q (w 0xf843cf4b3f8d7e 0xb1405d4b418d8e 0x2d160488b369687 0x1f0a205c3b90815) (w 0xa043ca8245086e 0x2cd63ca8b34968f 0x5825a4c2c50161 0xb7422b4b4b810a))))) (q (q (q (q (w 0x2c6e1fa8b1a969b 0x2b0a5a7c29f081d 0x9f42094ac38ed2 0x6a4309440d881a) (w 0x14f459444138b96 0x2ca624681a70346 0x2d461ee81b508ad 0x18925a9c57f0ebd)) (q (w 0x1cb25aac32d0e8a 0x2ca5abc7330a2e 0x1a2412b4b59858a 0x18c12b468980c6) (w 0x2d7614b821e96b7 0x11f423c82eb1635 0x11e436f842a96bf 0x2d863c683f90f5a))) (q (q (w 0x11e423f82f70855 0x1d5c14b833c96c7 0x6925b2c29d0f5a 0x1c641554b67815e) (w 0x187432f4b6985f2 0x2c004813e96d7 0x2db604a8192827f 0xc125b7c701050d)) (q (w 0x11f423c82c10532 0x2dce2be859696e3 0x2dd6099857f0b35 0x2dde23f82970675) (w 0xa1a5bcc42f0f7d 0x208a5bdc3eb07f6 0x87c19e482390aa 0x11fa5bec27d0636)))) (q (q (q (w 0x14c1b24b7f83ba 0x7cc19d4b8180a2 0x2e162fa860c9707 0x91a5c3c61d0cb9) (w 0x2a8c1b18b898586 0x11c0af4b8b8eba 0xd8c5c08b88971b 0x2e26096859b06ca)) (q (w 0x40c0b080250681 0x2e463a38592971f 0x2dea5c9c2ed08f9 0x2e5623e847f085a) (w 0xbb41438b7b15e9 0x185a5cbcb9505f2 0x1eb25ccc5e90ab6 0x155c30a4b9b8d7a))) (q (q (w 0x2e7e2f28610973b 0xd8c15d8129048d 0x1ec5664ba186c2 0x2e9635f879e9747) (w 0x10bc3de865506c1 0x57c011815a974f 0xcfc1da8b4e9753 0x3ec4fc4b4f8682)) (q (w 0x27e60f0815f02b6 0xa1a5d5c2bb08f9 0x11fc214842d05f2 0x168c4484bad88f2) (w 0x1f025d8c893175f 0x10b43f08361058e 0xc6444e836b1636 0xe14442837d110e))))))) (q (q (q (q (q (q (w 0x2ed621482869767 0xd820b4c1690785 0xc641b58bb7885e 0xe14442837d110e) (w 0x3545c080149773 0x221a5ddc5990b3a 0xcea5dec37d085e 0x1f0a5dfc023004a)) (q (w 0x1f845bc4bc18cb2 0xdf4443874b1787 0x2f1e2d18892978b 0x2f2600a80cf13f9) (w 0xbc5e4804f13f9 0x2ef45e28b11067e 0x221c18c8bb31772 0x22241c2837d110a))) (q (q (w 0x2ece1c7836b111a 0x78c1b587e108f1 0x1a2c33a899e9773 0x1d843b289b6977b) (w 0x2c0435b87bc978b 0x1f8423e82bb1636 0x2ee41b583f503c6 0x2f2602782449773)) (q (w 0x1eb25e5c2c306be 0x2e341224bcd8da2 0x9345e582c303c6 0x2ee61b58bb9085e) (w 0xdac5dc8319176d 0x2f3e1be89549773 0x2a1a5e8c7e7155d 0x12432f4a87857a)))) (q (q (q (w 0x11fc14b834497a7 0xc6c5434bd587ea 0xd1623f833f068a 0x1b4418285590179) (w 0x87c28380a30096 0xaf414e8147142a 0xd1419e85e90bc6 0x1ebc3d6847f08f2)) (q (w 0x78c3f383f917a2 0x2adc2d1894a97a3 0x1b444fc8304956f 0xefc5be8bd10f5a) (w 0xaf45b282870636 0x11e41a2847f0206 0x78c4a2895907f2 0x2f3c1b5824d06fa))) (q (q (w 0x2f461be895893f3 0x1ef24fcc9f90fce 0x1d6c19e4bd78ea6 0x2d7419d4bd98e9a) (w 0x1d343ad834096bb 0x11f416087bc97b7 0x2efc5ae4bdd8856 0x1c8c30a4b5d88fe)) (q (w 0x148428b861697bf 0x18fc31e8bdf0dce 0x1de4012802717b6 0x1fd63fa800697bf) (w 0x2f8630e868d0cbd 0x40c55bcab71291 0x25140f1815f02c2 0x2bdc3e387a497c7))))) (q (q (q (q (w 0x10ac23e82ed12ae 0xfd458d88ab0bba 0x2d743b083c507ee 0x16bc4a34b5d83c6) (w 0x2d7407d8a0317cb 0x2f8c1268949128a 0x252c2d1894896bb 0x2f545ef8ab697cf)) (q (w 0x25143cc81e302b6 0x2ade5ae877917c6 0x2d761e2841508f1 0x252a5eac2ed1635) (w 0x1244a3859d0b42 0x252450a81471406 0x25145f18ab701f6 0x152e2a587168b43))) (q (q (w 0xdac3f0837d0b41 0x1ddc5e845a1979e 0xd822d0c5a113f2 0x16824fcc42d1756) (w 0x1a044eb45a19772 0x90c1b24a038d0e 0x11f42168b1a956f 0x159c0614bab88fe)) (q (w 0x2f4605481a69773 0x103a549c43d1525 0x86c1a04bdf8502 0xb1c1b04be38ef2) (w 0x1e3421e87bd17d3 0x27f4161836497d7 0x1e441438bed8632 0x2fc62d1896097df)))) (q (q (q (w 0x186c3254bf38716 0x4b45f9896297eb 0xe2c2d0837d1282 0x2fc65f8896297e7) (w 0xd025fbc4c509d5 0x168c4b14b1f963e 0x25845c0859d17f3 0xc644ae8b1f142a)) (q (w 0x28564b689fd1526 0x1d3c4b0859917f1 0xdf44a0836b142a 0x16865f985a10716) (w 0x285600580090281 0x1f0a5c1c3c51705 0xb7443c4bf38dd6 0xeec3af4bf985be))) (q (q (w 0x2ff620a836097f7 0x27f25ffc2bb06cd 0x186c3264c019526 0x301621789fc9807) (w 0x2b622d0c5a11765 0x1ef25d9c31917d6 0xb844da4c079602 0x1a4c2754c0990da)) (q (w 0x13405d4c0b8aca 0xe2c2d04c0d808e 0x303e1608b008b43 0xe142d085a3125d) (w 0xff41f682869823 0x166c02480149827 0x2ea45dd875d0642 0x24c4096815b02be)))))) (q (q (q (q (q (w 0x17fc54a836b1822 0x16841c2892b0716 0x9ec14084109777 0x304c1608b2c8823) (w 0x30563ab87bc9823 0x11f260bc61d0cb5 0x114a5ffc42d17fe 0xb844b744538f9a)) (q (w 0xdf4492486590ca 0x2eee2d08bbb070a 0x2eec1c2838f1109 0x131460545a18b42) (w 0x216c1ee8b4c9777 0x306647287cb1146 0x306e4ac83dd1155 0x1f043df86fd1601))) (q (q (w 0x27841ee88bc983b 0x30861ee88b2983f 0x10543df4c23934e 0x30963a18787069e) (w 0x309e3e587d113d5 0x30a634586871349 0x30ae18c81251475 0x1bd459a8a351839)) (q (w 0x2eac5ea8bac946b 0xfd417c847e9757 0x2f563a9863e975b 0x2c0414384390f7d) (w 0x1d5c35a87ac985b 0xfe423c833f068a 0x2d9453e87ae868b 0xac150821e94fb)))) (q (q (q (w 0x2d660268b58985f 0x134a5a4c04d1691 0x1adc38344d3891a 0x133e24684ce8e0f) (w 0x133230fc4910c3d 0x122c25344cd891a 0x160e2478582894f 0x12a2255c48b0955)) (q (w 0x123426844a98916 0x1b9635a86e489a3 0x1ba2373c6b50dcd 0xe4460246e98d6a) (w 0x30ae1ca8c2a980b 0x1b3a503c101140d 0x1ab436646cf8d5a 0x1b2e35686ca8d9b))) (q (q (w 0x8c2117c1ed045d 0x121425b423183da 0x12e624284b8896f 0x1bc2101c1eb0405) (w 0x120c24e46f18d5e 0x1bce35786f2893b 0x81a102c1eb0409 0xdc43da420783d6)) (q (w 0x4de09b8a508f6b 0x2ab255cc39f1571 0x1dd45924aad80e2 0x2d160ea8b44964b) (w 0x2d92595c1171655 0x9fc57c4b658806 0x2b5e35a8ad695f3 0x2b02594c1c71651))))) (q (q (q (q (w 0x11bc6084c318702 0x304639d8c2488df 0x30625b0c77516c1 0x1fcc0034c198716) (w 0x1e3f880068fe7 0x9e23f8c80d04f1 0x204c13c480d901e 0x203e41684f284f3)) (q (w 0x13ca409c82f09e5 0x20d4279482d9066 0x1fc642987f089e7 0x2032407c853101d) (w 0x2154409480d90aa 0x201e42888069027 0x209a405c8511015 0x2134003482790a2))) (q (q (w 0x9e64268278800f 0x200a3ffc83f0ffd 0x20fc4144803907e 0x20be41f883c9053) (w 0x20b23f9c83f0fe5 0x207c40e482d907e 0x207e4c68014903b 0x5227ec4fd0029)) (q (w 0x122c00a448f891e 0x20ce47880148917 0x52240c4810029 0x124400a448d891a) (w 0x13de27b80148923 0x52281c5030029 0x25d400a4835921e 0x20fe4bc8014907b)))) (q (q (q (w 0x52426c95d0029 0x264400a4851932a 0x21564be801490a7 0x52478c9450029) (w 0x223400a490f930e 0x25164c08014911b 0x52495c92b0029 0x22c400a486990d2)) (q (w 0x4e0098506802b 0x141a006c00d0a0d 0x1ddc5b240118022 0x22c658783668a0f) (w 0x29d2237c45b08dd 0x1f6c5b0495d873a 0x25e60fd8b5492eb 0xca24bec41d1421))) (q (q (w 0x2eea4c0c1fb14f2 0xf5c461498780de 0x1a044ce498d87aa 0xc4456949918d16) (w 0xcac0fc89958626 0x9410f4a75864e 0x260253cc341163e 0x128c27649818ee2)) (q (w 0x2e92587c6990aca 0x45c1a74b558eda 0x1da45d24b61883a 0x1b4c2b0872a96cb) (w 0x1b9415387ae974b 0x2c7c207833e9777 0xcaa612c7570f2a 0xd8a619c373061e)))))))) (q (q (q (q (q (q (q (w 0xf5422b4c359526 0x1afc2a54c378706 0x1a7c275454b85c6 0x169c4cb4c398aca) (w 0x1d8c4d64c3b8b46 0xe0c4924c3d8eca 0x1bd43964c3f86f2 0xb2c2214c418d2a)) (q (w 0x310e3c68a2d0f7e 0x17e62fd85f91059 0x31163e882e308a9 0xd02623c37913dd) (w 0x31263bb8319041e 0x312e33c86851339 0x26d2612c74b1849 0x277a626c9ad0cf2))) (q (q (w 0x22a2627c6690cf2 0x1eaa628c3d707ba 0x1d8c4ec4bbb9776 0x155c3064c538ec2) (w 0x234c20e894698ab 0xd8421b8a8698af 0x1a54320827104de 0x25f262cc23b0dea)) (q (w 0x47c41a497d86da 0xf744f74c5b8252 0x303a62fc7cb18bb 0x1efc607c7c10532) (w 0x3186219847d08f2 0x318e0fd87710651 0x11bc632c43108f9 0xbdc5da446f9826)))) (q (q (q (w 0x2ed623f847905d6 0x318a237c46f08f1 0x2ea5aacb550e86 0xcf2633c2bd0592) (w 0x2df418d8c69805e 0x141c15e828716fb 0x31ae1a2847f08f2 0x64a636c8210939)) (q (w 0x1e72637c33b185e 0x31c63b486250e7e 0x31ce29082a30dc9 0x31aa63ac78d0f7d) (w 0xcfa635c3f90eee 0xa1a5bec31b16fa 0x13ca63bc2f705d6 0x20fa279c5470a92))) (q (q (w 0x8a45fa454981fa 0x31ee28d84aa98f3 0xc6c0b44c7d8062 0x31fe16f845682d3) (w 0x320635686af0e25 0x320e0f681eb04a5 0x2b7e3c7857d15bd 0xc742bf813101b9)) (q (w 0xd3a098c0fd02ce 0xe445884c85862e 0x322629086e4990f 0x1c52645c1790311) (w 0x1dec3244c8d8dd6 0xf9c13c8818991f 0x324e05281a69923 0x32563ed843318e9))))) (q (q (q (q (w 0x19321ecc3d908ad 0x14843d74c978452 0x326e25d85969933 0x3400880131099) (w 0x327e1138350993b 0x328604880770189 0x11ea651c7db18e9 0xe441b14ca58866)) (q (w 0x7c431288fa994f 0x1afc3114ca983d6 0x12244c189931957 0x174c6384cad8906) (w 0x7ac47d89050d7e 0x32c6359879c995f 0xf44659c78b0f41 0x32d63ed8a4e87a3))) (q (q (w 0xcec1a183190755 0x32963ef8ca4996f 0x165a65cc80f106d 0xa3c3664cbb8982) (w 0xc641c8833e8d9b 0x32fe3eb8a2c997b 0x31d2660c43f18e9 0x1e343e14cc38fae)) (q (w 0x11dc1fa8c1c998b 0x331e3ef8391085e 0x332615882af0695 0x32c2665c2b10699) (w 0x7ac12a4cb18d5a 0xa343d24ccd83da 0x32ce1e58cb2999f 0x1b242858b190f39)))) (q (q (q (w 0xfe01f864c99a3 0x334e15982af17e9 0x1d8c66ac61b0c49 0x1ddc1fc8cbc99af) (w 0xfe01e803e99b3 0x26da66dc50b0939 0x10541a64cdd8f92 0x338637a873299bf)) (q (w 0x952671c61b0c45 0xfe45884ce580c6 0x211a673c3910eee 0x1b3635686cd102e) (w 0x196a423c6f50f81 0x1bd43498ce98982 0x1dec30d803e99d7 0x33be21f88e499db))) (q (q (w 0x1142601c77b1805 0x2c643cf4cf1878a 0x329e18c8ca699e7 0x114267ac0330915) (w 0x333a67bc3cb0832 0x1d542cc4ccf851e 0x1f0c37a87ea99f3 0x1ddc4db4cfb8f7e)) (q (w 0x33fe37a866099fb 0x3272680c13906d1 0x4341a84c9d92da 0x341637d8a2c9a07) (w 0x100c683c6d9149d 0x2df41434d098eee 0x3436009848c9a17 0x20b641688450d95)))))) (q (q (q (q (q (w 0x1972422c7890f41 0x31e2687c6f90482 0x1f5c6844d118efe 0x331c17c8c1c9a27) (w 0x2152663c7df085e 0x2704009800d0022 0x345e05980be9a2b 0x196a213c81b084d)) (q (w 0x130437a859f0eb2 0x1d4c3e1481b8d26 0x206c32d8bcb1a33 0x206e26086f519fe) (w 0x33fe261813b0b35 0x1f5c6848a930f7d 0x2b646854d1b8f1a 0x1f7c2158c1c9a17))) (q (q (w 0xbb42158c069a3b 0x206a603c7df05f2 0x14c4326481b8d26 0x1e0c30d866b18f2) (w 0x1bd45ab4c798452 0x1f7c37a8c070d26 0x1a4c26084ea9a3f 0x1e463c887ac9a43)) (q (w 0x31d451682cb1859 0x1be43304d239a12 0x165c028813c9a4b 0x34a60088cf49a4f) (w 0x34ae3dd87530cb5 0x28ea696c4411839 0x1afc38b4d2f8272 0xbe417682869a63)))) (q (q (q (w 0x34d6684842a9a67 0x1f0269bc7570681 0xfd458d842b0e02 0x34ee256859e9a73) (w 0x343625d84c31a19 0x62269ec783192d 0x30269fc343185e 0x444294d4185de)) (q (w 0x13b2429c9e50026 0xf6c22b4d438942 0x351e260859c9a8b 0x13a26a4c06b09d5) (w 0x9126a5ca850956 0x353632f865b058e 0x15be2758a850add 0x138a30fc6b90c3d))) (q (q (w 0x138a6a7c4eb004e 0x16545c54d518956 0x31a6634833e9aa7 0x28b46aac2cb0e0d) (w 0x349c2cc4d5798ea 0x3566085834a9a4f 0x16726adc3c51735 0x123a6aec4c30276)) (q (w 0xc646974d5f8afe 0x358e37d8afe9ac3 0x11526b2c6fd0f79 0x7bc1a84cc99992) (w 0x334c22a4d6783da 0x35a6403820299a7 0x4346b5c41d069d 0x35be02084b69adb))))) (q (q (q (q (w 0x1e0c20d822b0699 0x35ce11683509ae3 0x35d6297852b0c91 0x3026bbc43d06c1) (w 0x115a060c0c30042 0xf7445a42d985b2 0x174c2ec88b49af3 0x43420e834a8ba7)) (q (w 0x35f61eb879e9af7 0x18526bfc53b099d 0xb240584d818aa2 0x28a164c1a30342) (w 0xa6c0148523030e 0x20d2051c0bd0186 0x57c07d818780de 0x2e3c62d829b82b6))) (q (q (w 0x27c448383190eee 0x61a6c1c36b0706 0x316c0ad815f01f2 0x13045ba41879746) (w 0x2424217890a9b0b 0x5826c3c3730706 0x362e03d8d898206 0x168c48a429b8536)) (q (w 0x3ec41a812b1b1b 0x241c6c5829b1226 0x10ac1fa8b769b1f 0x242c6c78b778fc2) (w 0x362c14d8c5b13e2 0xdac48f8d87120e 0xd163bb83448537 0x168c4894d878fce)))) (q (q (q (w 0x4846c9c9151b23 0x58403d806f106a 0x363a6cac36b02b6 0x13a26c7cd9506d6) (w 0x2e8401886590caa 0x2edc0a38c5b0f7a 0xeec1db891f186a 0x11f42088299050e)) (q (w 0x61c3cc891f08f2 0xe0c484890b0fc2 0xdac6c7832506e6 0x11ba0a3cd950536) (w 0x248c6c1890b0fce 0xdac48f829b028e 0x24545268b88828f 0x4b46c641878b46))) (q (q (w 0xc643a78913030e 0x2b643ec8bea830f 0xc640c3833f123e 0x1964272429b828a) (w 0xa04123860b168e 0x103c1dd83610f7e 0xcfc019829b169e 0x4a40a58341163e)) (q (w 0x7640f1814518b6 0x363214dc1870632 0x3ec081883514a2 0x247c61a8b1f1226) (w 0x241c14d81870632 0xa6e3f187aa830f 0x242c4f88383030d 0x51e1b5814703c6))))))) (q (q (q (q (q (q (w 0x1eaa0c3c7d91765 0x3c04443b78da2 0x2ea40ad815f0212 0x11be217846e93e3) (w 0x24422a5c7cd0a95 0x244c0a38b478b5e 0x316e5a38912828f 0x301a6c1c12d02b5)) (q (w 0x11c5e94d8f8dea 0x3656369873497a7 0x365e1b2804702b9 0x24826ccc12d0b31) (w 0x32d26cdc9190cf2 0x1bf460984770e3a 0x16ac48b471d965a 0x51e48981471b3b))) (q (q (w 0x5826cfc7db1659 0x368e07f8da180e6 0x36960968aa30b35 0x2dea6d3c54d0e2d) (w 0x123a5eec3fb17ba 0x48c0af4da980de 0x36ae03381c90247 0x12be37684af0c91)) (q (w 0x244a6d6c10b02b9 0x10ac23c4daf9b3a 0x19cc48d4db1975a 0x16ac4894db39222) (w 0x56c02281609b6b 0x36e621783629b6f 0x18e26ddc0b1034d 0x20d26dec6d5042e)))) (q (q (q (w 0x18e26dfc0f901fe 0xb2c5f44dc18c3a 0x370e2178c7497d3 0x91a38ecd350e39) (w 0x16dc4414dc5809e 0x32ae3b48caa9b8f 0x2fa45804dc98c36 0x372e54987c10f7e)) (q (w 0x37360e78c7708e9 0x220c6e7c5b31225 0x91a6e9c1471ba3 0x159439a4dd58576) (w 0x2c562008b149baf 0x18926ecc10517c5 0x115a6edc61b0cce 0x1852667c3db199e))) (q (q (w 0x7bc1a64ddd8aca 0xe7452f4ddf83da 0xc3c3bf834e94bf 0x2d561eb8b549bc3) (w 0x33d26f1c0791599 0x379619d833f063a 0x379e457816b119d 0x69a6f4c6fd0f81)) (q (w 0x25da6f5c7c1059a 0x78c5194ded8b56 0x37be6f6897f1467 0x16cc4bb4df18b86) (w 0x37d606b813c9be7 0x37c46fbcdf31115 0x37e62b2860c9be3 0x1eaa6fdcded12fd))))) (q (q (q (q (w 0x1bf43dd4dfd8fae 0x38062d789769bff 0x37fc1434e0392e6 0x1ebc3d583b9054e) (w 0x170c2e3898b0fc6 0x1d8c33c86229bff 0x28ba702c4890906 0x264c6f6897f0b86)) (q (w 0x219c0e888ce9c0f 0x114430882e3083a 0x381c1e287a908ae 0x37fc4c787d10b86) (w 0xde44c98ded12fe 0x37fe3ec87aa8f53 0x25fc2e185c70f52 0x379a3d4c9931bda))) (q (q (w 0x380a6f3c1b1036e 0x381e2e1860f0ace 0x219a704c56b0c25 0x1ea40d48de71c0e) (w 0x233a3d4cded12fe 0x1664509810b1ad6 0xde43bf85a312f6 0xc3c2e285b31116)) (q (w 0x382e2b289729ad7 0x1ddc4bb8d6b1251 0x256c4a189930f52 0x1afc70247a99be2) (w 0x38361ee8c469ad7 0x383e46787cb115e 0x219c4c78de71889 0x7643078e070aca)))) (q (q (q (w 0x25dc2d789731c1e 0x233c20e83790b86 0x25ec6fa85989bcf 0x250c6f3888b0b52) (w 0x37c44ad87a90b8a 0x25ec2d189768f53 0x1ea46fb8a131bcf 0x196a3d4cdfb0b8a)) (q (w 0x37d637f8df1897a 0xcea703c6810c4d 0x1eea707c3a10422 0x26c5064e118dea) (w 0x12040b9800d1c27 0x35c2cc4e159316 0x7640e681729c2f 0x386e2d789729c33))) (q (q (w 0x286c307855b0019 0x15443074e1d824e 0x5cc07f8e149c3f 0x387c4c584811c3a) (w 0x385e06d8e169c2b 0x386270ace031c2a 0x379c70a8e179c2e 0x1f0270ac7a91bf6)) (q (w 0x385c30a4e1d8df6 0x120270bc5a312f6 0x155c710c013001a 0x25da711c98b0a2a) (w 0xcaa70bc7dd1c2e 0x389e0788e2587aa 0x38a63b28379061e 0x37ec70a8e231c2d)))))) (q (q (q (q (q (w 0x16644bd4e178f52 0x388e06d80d70b46 0x260c715c4a309c9 0x346b585510976) (w 0x5cc2f685eb1326 0x25cc03d8159024e 0x262c2d185af12f6 0x388c2408e199c32)) (q (w 0x1ea46fd8e1512ee 0x24a270bce17131e 0x22bc4bb81031c52 0x385c06881810902) (w 0x6064a1895b1c2a 0x120c24380df14b1 0x3c452c4e158b96 0x385e2e58483090e))) (q (q (w 0x24a41cf8bbf02c1 0x22bc0bb83b91c2e 0x38644c74e1783c6 0x25cc2a886150fd2) (w 0x17ac00681e30b5e 0x38544c584811c2e 0x38662d1897a9c2f 0x16bc4bd8a1b12e5)) (q (w 0x17ac4574e238b46 0x296471180f10026 0x172c24184871316 0x56a243c0d712ee) (w 0x35c2438929073e 0x25dc0f18e151c2e 0x38562d5897e890f 0x381a243c977090e)))) (q (q (q (w 0x1d9c244848303f6 0x130430e8d4c9c0f 0x6043d484869c2f 0x1ea6042815c890f) (w 0x325e2448485192d 0x37dc0c084871bdd 0x121e6a78d508303 0x1dd43c683fd0f59)) (q (w 0x17b45174d518dbe 0x562716c4051bdf 0x38be07f81930042 0x2b12718c5590c29) (w 0xdc41a74e338392 0x55a71ac30f021a 0x165a71bc1c900fe 0x19dc64b4e39898e))) (q (q (w 0xb7422a46778f06 0x38f637586489c77 0xf061e083bd0f7d 0x38fe2a185cb0c1d) (w 0x1852720c1dd0c25 0x1442cc4e4383a2 0x13242ce4e458b2e 0x10740d984549c8f)) (q (w 0x392e027859a9c93 0x39363dd8d550f7d 0x1db4727c36d0655 0x25c5064e51861e) (w 0xede3ba83b69ca7 0x184272ac7551c89 0x294272bc7e703c6 0x396e6f38e598256))))) (q (q (q (q (w 0x380c0c08df31116 0x5641cf81088303 0x156c3074df382be 0x10740d784509cbb) (w 0x76462f88ae9cbf 0x256c1bc81cd119e 0x1caa730c94303c6 0x1b4456c8dd70582)) (q (w 0x39844c987e30662 0x25dc70d898b0aca 0x1f7430b43319bee 0xcc43ee86109cc3) (w 0x1bc26184ea8663 0x19dc4864e638902 0x1a6434d898512e6 0xcc64a183310d1a))) (q (q (w 0x19de4c28c971219 0x39963bf86930d3e 0x1972733c77f192d 0xc0415d82bd17ae) (w 0x1f7437a8afb0e66 0x39845ebc1e303c2 0x39864868e67130a 0x25cc2b28d211bcd)) (q (w 0x15fc06e4e699c02 0x37609080fb063a 0x9cc13782e90495 0x130c06e8e6b99ea) (w 0x39a44bb85a312f6 0xe8404284ed09d6 0x6044a18e651cc2 0x398670089730aca)))) (q (q (q (w 0x261448680851cd1 0x25cc73086690d02 0x37dc19889831c02 0x317e1bc8c5e8663) (w 0xdfc4ad81e31115 0x447104e6186f2 0x2614733890c9c43 0x1e4636887909ccb)) (q (w 0x382a710c98b1c41 0x382e4bb86150b5e 0x37da733c2bd0e61 0x2614701869317ae) (w 0x1a043bf8607192e 0x382a5ebc983121a 0x18525ebcbd70fba 0x2f5c4a14c978fba))) (q (q (w 0x362c63d4bd78662 0x222c04283a109da 0x159434f89770b66 0x130c7354c7b9c06) (w 0x37461c84ed1a42 0x222c4bd80850742 0x181c0c085b30b46 0x2f5c34f833118f6)) (q (w 0x391a198ce0312ee 0x1ec5874bd78256 0x25ec06e8e6318f7 0x25dc2d985a31116) (w 0x38044b985650d32 0x3992198c1810662 0x3486332868f0d3a 0x19da6fbc2a90dcd))))))))) (q (q (q (q (q (q (q (q (w 0x19de332868f0d3a 0x382e3bf8df70c76 0x391e2a88d2109d9 0x1722690cd211285) (w 0x18f470587530bc6 0x1204081821b006a 0x1de40c080dd0afa 0xcc472d8e471c42)) (q (w 0x1d7a705cd211286 0x1e3c240831d0b02 0x187431e8ad50436 0x34842748e0b09a6) (w 0x391c3bc898b1c42 0x34864a183311cb6 0x34842ad867709d9 0x386233bc9430efe))) (q (q (w 0x128c690c48101ba 0x396c0c089770cee 0x120406e8de68cef 0x60472d867700f6) (w 0x33c06a85988cef 0x391e2d9888a9c17 0x120233bc9770cee 0x398e08180fb1cb2)) (q (w 0x16cc44585a312f6 0x39845a54e6592ee 0x51e1b5837d028e 0x89418a81ab1921) (w 0xd2c1a7844f08aa 0x26264c488ef083a 0x262446781271c31 0x42c4ad890d05be)))) (q (q (q (w 0x5840ac839f0742 0x31124c4c3250efe 0x233c4ad8867083a 0x6a40e681e303c2) (w 0x1bc03d8d20919f 0x60470286c31312 0x1b0e4a18d6b12ee 0x1f444ad839f1b0d)) (q (w 0x35ac4c988cf0d86 0xcc44c78943028e 0x391c73286771306 0x5620a3ce0312ee) (w 0x19de085833180ae 0x1722361c7751799 0x1a7c48648cf8f26 0x2f3629b87c09313))) (q (q (w 0x78c4578e2912b5 0x2cec4574d2183b2 0x361e2f485eb1326 0x199427284a31959) (w 0x1f746a7807b131e 0x4ac09086150902 0x17947108e230976 0x1d9c4c98b3b115e)) (q (w 0x168c4bd85af12e6 0x361c2d9888b1a42 0x32b6187837312ee 0x38a44ad87e70c29) (w 0x348465685ed115e 0x32b64bb85b31116 0x38842d7855112e5 0x361e28a85e312ee))))) (q (q (q (q (w 0x22bc2a885e51c41 0x14542d78b3b12e6 0x32b44bb8d871326 0x1eca656c373061e) (w 0x15f44674d878f1a 0x51c4948cad0302 0x25dc2d1897b1286 0x38161ea8c328303)) (q (w 0x6047108d211c3d 0x250c0a38929195a 0x16cc44585af12e6 0x1ec272418192ee) (w 0x391e26086609c47 0x6042ad8d210c1d 0x16bc2d989731116 0x51c4948cad12ee))) (q (q (w 0xf6c58141479286 0x250e0e3860e8303 0x1f3463f4b038bd6 0x34862be8e44995b) (w 0xca2730c2df0e29 0x15fc5264e6587ae 0x39ae085834e9cd3 0x348a736c5530e65)) (q (w 0x19344c24e6f8fae 0x51e0a38dfa9ce3 0x13aa352c24d0d49 0x6e42284e73897a) (w 0x39de03784fc9ceb 0x165a73cc6fb0e65 0x42c1a84e7b899e 0x2dd473b84e89cfb)))) (q (q (q (w 0x51c4c58d0d1c42 0x39fe2be85989cef 0x39de0a3812d1cee 0x262c5c4820d1869) (w 0xda2740c147025a 0x9ec6228247082a 0xe6c4ad821d037e 0x3a041b58399072a)) (q (w 0x18ec24083210afe 0x13044c7886712fe 0x157c2ad85170986 0x4b427684e90aba) (w 0x166273bce77028e 0x12062408e818afe 0x51c0968e7700de 0x3a0e73f8e209cef))) (q (q (w 0x13a429a8dfb0ab6 0x4b473b807b09da 0x1e345e14dfb828e 0x379c6fd8e029cef) (w 0x3a162b284ec9bf7 0x11ba743c23b04dd 0x1f1c4ad899303c6 0x1f140a3898b0fa2)) (q (w 0xbf418f8ba088df 0x10bc23e8d8f1a66 0x2e863e281471316 0x4a4744c06f02bd) (w 0x365e0948d969d17 0x4b472c8b8b0b31 0x25cc347869d028e 0x25fa5c5cdfb1c02)))))) (q (q (q (q (q (w 0x379a237c7cf08de 0x4b470c4b8b9716 0x39c270cc977028e 0x122424282230cae) (w 0x1a6470d4e718cca 0x105422782df131e 0x51c2ce8e7106d2 0x1a3c70d4e718f96)) (q (w 0x39c470dc77b130a 0x39c61eb85990eba 0x1bac746c7d91459 0x25cc34789850c92) (w 0x199424484850b5e 0x256c73889931c36 0x24341ca89290732 0x38541b581470736))) (q (q (w 0x379c5c58dfb12ee 0x12140968de6890b 0x11bc4c74485828e 0x51c0f183991742) (w 0x1e343688dfc88df 0x381c48644898eea 0x2e2e2178366930b 0x256a5d0c0851309)) (q (w 0x2e844c1446f88de 0x38640af4ba1890a 0x25fc3e5846e9bf7 0x2e84742446f9bda) (w 0x263c7018ded12fe 0x37f624289831ad6 0x35ac16e8989131d 0x256c43388af186e)))) (q (q (q (w 0x6a40f181e103b2 0x37b44bf8ba11bf6 0x37f423784851306 0xe6c4c2446f9c06) (w 0x12144c1814708de 0x17a437187aa88df 0x28b4549853b1c42 0x51c4c587d918ea)) (q (w 0x264c2be874f0eaa 0x16746f6897f08de 0x4b42cc8147025a 0xd92237cde7028e) (w 0x398c3d448678476 0x16bc4bd8973025a 0x11bc49483950b46 0x2932457c977028e))) (q (q (w 0x5741238a790e9e 0x398c6cb836517da 0x16bc4bd8973025a 0xe5418c84850b46) (w 0x22bc0a3846f1252 0xc40ae446f92ee 0xed43d84485804e 0x11c0248da4915f)) (q (w 0x3a0c250848092b7 0x11bc0a3812d1436 0x396c70089731bce 0x1f345aa446f9c06) (w 0xc643bc83408903 0x84407d83409307 0x2140af49858ef2 0x2d561ee84569313))))) (q (q (q (q (w 0x8725d0c1d902ad 0x10fc1b4421d8542 0xe4c10889828543 0x365e3ae82a09ad7) (w 0x379e34b807d04dd 0x358a6f6c3d708a1 0x358e3ee84f50aae 0x440068013107d)) (q (w 0x10e40b44dfb9366 0x3ec081883e82d3 0x16642658d5e9bfb 0x25c0c54d5f8b3a) (w 0x31c56940978bd6 0xd346b88351082e 0x380e18d833c9c03 0xb9452d4e078422))) (q (q (w 0x8dc174827094b7 0x14ec02484d29c2b 0x9ba70cc4e309da 0x2b6419c82730576) (w 0x388630e8a429c37 0x216a257c66f095d 0x2b42337c1bf0366 0x74c6524ad1837a)) (q (w 0x1f840e98c60994b 0x44009888c98c3 0x2a9272dc89d001a 0x5da552c5e30afa) (w 0x1f643df4177877a 0x156c0084e638eaa 0x1a144ef4e718aa2 0x2a4c5964e838ce6)))) (q (q (q (w 0xa9c1da82869d1f 0x214a748c7af0f56 0xcaa429c9e5001a 0x3ec1a24995932a) (w 0x3a560818b1e9d27 0x19d44ef84c116d5 0x2dae3328c291406 0x3882614c12d0b39)) (q (w 0x327c1024e218d22 0x20443f988070232 0xa4c3d24e97902a 0xb3429f87069d33) (w 0xf8474c83289d37 0x3a763ab89f89d33 0x1f8423c8b7b17ba 0x12e25eec399085e))) (q (q (w 0xc744194e9f8a56 0x7ac0f78e649d43 0x33c4194ea38eda 0x40c5f14ea5867e) (w 0xc64094811f1066 0x1e04258864c9d4f 0x166a754c1f103da 0x125447a4eab825a)) (q (w 0x3ab60f881eb0c4e 0x7ac0f6838f19c9 0x29a609d8a6899cb 0x2c7c12d8a9306c1) (w 0xe4c18c89010682 0x3ac60d584509d5f 0x12b42724eb387ba 0x189c3bd864d0926))))))) (q (q (q (q (q (q (w 0x1a4c2b488fb11fa 0x15c481885d0d32 0x320c12a82df05ba 0x220467288f31d6b) (w 0xe441ca88e711da 0x7ac0f6836b0726 0x3ade3b0866503e2 0x7c40f581ed1d69)) (q (w 0x320a75ac38b0cca 0x3aee4818eb985be 0x32a275ac7611d69 0x23ec4818ebd8d7e) (w 0x3ad4473869d0d3e 0x189a75ac7610cca 0x3afe0f881eb092a 0x3ad4760c5af11e5))) (q (q (w 0x16cc4404eb591ea 0x301475b88f51d4e 0x3a92753ceb511da 0x4b44fb4ea598d2) (w 0x2eac2d9888103c6 0x2c6c12086a30fbe 0x3adc5db88f51202 0x3ad44768c050632)) (q (w 0x2e9c1234ec39d4e 0x240a3f7cbb70fde 0x1f843ef88f9195e 0x1d2c3f78ba78f8a) (w 0x1e643328ec31d4a 0x3adc5db804f11ea 0x3ad44768c050632 0x2e9c23b47ef9d4e)))) (q (q (q (w 0x1fbc119825f1636 0x23b42178bb71d4e 0x1e6447a8eb71d6a 0x97e33283191202) (w 0x23d23f7ca7f06c5 0x4a41b24ba78b56 0x3ec08188330472 0x24143bb83191d5e)) (q (w 0x342a657c39304be 0x2ecc5f58d090d86 0x1ddc18c89010fae 0x1f6c6e14beb8f1a) (w 0x3a9e1708c829a17 0x3abe12f8d0b1209 0x93412f8beb1209 0x3ad62d988f497d7))) (q (q (w 0x2fac75d4eb79102 0x2fae75788ed0cca 0x192c68486eb1d1d 0x1a4c3f188fd0ef6) (w 0x339416f88f31206 0x2fac1ca88811906 0x19940f8890103da 0x2e9c47c825f120a)) (q (w 0xcf25f5ceaf11da 0xc644808211030e 0x23e412f89050eee 0x293a0c3c393174e) (w 0x1ddc48087d91766 0x2e9c47c825f120a 0x23ec3b186250d7a 0x19940f881eb030e))))) (q (q (q (q (w 0x61e5f588e70726 0x97e1c981031891 0x16844408caf11cd 0x3abc4768187071a) (w 0x23d20c3cba711f2 0x32be47b8beb8b46 0x2144794d09825a 0x103c14c85af04e6)) (q (w 0x1ddc58d8b1d076a 0x24041a0833b11ea 0x34244fe8bed030e 0x3002757c3930632) (w 0x34244808eaf0412 0x40c4194eaf8726 0x8e47578ebb81f6 0xe4c18c8d0906ca))) (q (q (w 0x3b0e3e584509d5f 0x3ada762c1b507ba 0x8c1374eaf9d5e 0x1afc6384ec7841e) (w 0x16a44404ec991f6 0x22046848bec9d97 0x1cbe2b2872e9a13 0x2e1a684ceb51a11)) (q (w 0x1d9447a4b878482 0x35de1208d769d9b 0x3b2e68483951d95 0x23cc47d84c117c1) (w 0x1a1c345868116d6 0x130467288f296d7 0xe5444081870cc2 0x23dc1208b6b1a12)))) (q (q (q (w 0x61e3808eaf11ce 0xe44476836b1d71 0x2dae75788e70cea 0x1bc425b88271095) (w 0x3394326864b0a62 0x9d40f8800503da 0x19d43bd83951102 0x23f45b58eaf11ce)) (q (w 0x61e6848ecb030e 0x23e2413c61d19d5 0x784061484b974e 0x2c043af4b6b8ad6) (w 0x130460188fc974f 0x91a5f0c1ed095a 0x1bc1b288331b0a 0x3adc1ca812d00f6))) (q (q (w 0x61e0c38eaf0632 0x4b40ae8e591d75 0x61c75a8881072a 0x23cc2d788f4830f) (w 0x61e65781871a13 0x57a6c2c00d1065 0x1b0c1824eaf92b6 0x1b40338b7d077e)) (q (w 0xaf40958df3050e 0x3aec08081030a0e 0xd1423f8e9308f2 0xe7c1fc87e703c6) (w 0x293a1a2c7771202 0xfc438380110dae 0x357c690853b0502 0x1f642ce8c43145a)))))) (q (q (q (q (q (w 0x243bb81871202 0x14ec6918d5496fb 0x2df45168c751abe 0x2409587d90b3a) (w 0x36121a2c3451202 0x16742cc853b0afe 0x14dc0064b7d9202 0x4840a688330c2a)) (q (w 0x3a442f485e316fa 0x1e345168c750596 0x3ae2691c9010fb2 0x385c47d4d558d0e) (w 0x19d434088f311fa 0x1ddc6914d858d16 0x36144734d23868a 0x1b446e04d858cca))) (q (q (w 0x19cc47d88fd0422 0x37ce33287770cfe 0xcec19f82a315c1 0x31d41658ad9149e) (w 0x1ddc48087d9145a 0xd1669183451d76 0x23f2570cead11f5 0x2b843488d239d52)) (q (w 0x385e1a288f70cca 0x385a749c75d0681 0x289c4624e179d9a 0x42c08b88ed00ae) (w 0xdf41a88d55199a 0x1e140f781ed11ce 0x61c475834511ee 0x45c51188c4944f)))) (q (q (q (w 0x380c52d4ea98216 0xfe40f1847f04c6 0xd42701c7771202 0x3aa470188ed06f2) (w 0x289c70b88f3010a 0x1e140f781ed1206 0x61c475834511ee 0x348c4794a278cca)) (q (w 0x348e332869f0d2a 0x3aa4701c0571999 0x385e473837d1ace 0x1e143328a271a46) (w 0x61c475834511ee 0x23dc3c28e16944f 0x348e0c388eb068a 0x1b40e68ebb02b5))) (q (q (w 0x42c08b8ea9118a 0x359a70bc18711d6 0x385c0c388eb0f0a 0xd161a288f71a46) (w 0x381c2f486e50f59 0xb9452d8a7d077e 0x11fc23c8a5f0a0e 0xde447683f903c6)) (q (w 0x23ac4808d23068a 0x37921a2c777030e 0x13b41dfcad91d76 0x15940428e15130e) (w 0x19e447988fd1206 0x1ddc480867f0cd2 0x386a283c345144e 0x23cc5ed8bd9010a))))) (q (q (q (q (w 0x24043688df30c72 0xefa52fc2110eee 0x9bc31e8237047a 0x23cc47e80850c3a) (w 0x297c48186850cda 0x240428388fb0422 0xefe1a28a270eee 0x18dc37c8ad91bc9)) (q (w 0x261c368872b1d76 0x23ec48185650c3a 0x1a0434388f311fa 0xefc473868b0cea) (w 0x1ddc4808a27068a 0x15ac30a43458fb2 0xb7442e83bf83c2 0x1f646aa8c831206))) (q (q (w 0x1be43c882868a0f 0x18e43958335042e 0x23ec2b2861d0da2 0x1a0448188f311fa) (w 0x1994343868b0cea 0x239c47687d90a0e 0xd141b583a1073e 0xd1675b87771202)) (q (w 0x2cb2283c2171649 0xd144254a278dea 0x297e20a8dde868b 0x359a53ec1211065) (w 0x19d447e4d23821e 0x37ce28e84a89bcb 0x1f0c70ac7550b3d 0x11f270dc4ad1c2f)))) (q (q (q (w 0x15cc3a44ea983c6 0x23d40f881ef0ed6 0x38de1d08e368ae7 0x3ab603c806d1065) (w 0x1bd447e86750c95 0x240c3ee87c10dd6 0x1dfc0f881ed1aaa 0x35560c388eb06f2)) (q (w 0x1bac3aa8d3b0ca1 0x7c40f687c10f7e 0x386e3758e1a9d6b 0x240c336864b0c9a) (w 0x7c40f68eb50fba 0x3ad60c388eb0efe 0x3afc47d84a50c79 0x23cc5be820f0d0a))) (q (q (w 0x130426586531abe 0x1d3c1a289050ec2 0x167447a857d0eb2 0x194e67c87c30b32) (w 0x194c48187dd108d 0x35544738eb511fa 0x23e2329cbeb11ee 0x377c20a86530b6e)) (q (w 0x1dfc1bc83510216 0x61c47581ef03da 0x396412546539102 0x214137827305d2) (w 0x240c47d83a10422 0x19b433488f311ce 0x61c33286730cea 0x23f43298beb11ee)))))))) (q (q (q (q (q (q (q (w 0x42c20a8e1a96fb 0xd446ef864b0c9a 0x7bc0f688fd16fa 0x23ac1bc877f03e2) (w 0x2df65f588f7030e 0x239c6c2805704a9 0x2ea408183a102b2 0x49c2ce8d5f0996)) (q (w 0xde40f581ed039a 0x23dc5be818711d6 0x194e425865317d6 0x194c462841d1bbd) (w 0x61c475877f06f2 0x48403c88328ca7 0x212c0f1815b02c2 0x3aec32988ed073e))) (q (q (w 0x77c42e4b7d8996 0x42c02b806102ae 0x7bc0f68351199a 0x194c476839f0efe) (w 0x36140c388eb06fa 0x23cc75d8b7d11ce 0x165c0c384c10996 0x34e40f18db096fb)) (q (w 0x1f243e388f91206 0xd1448289010f8a 0x34e632988ed073e 0x3aec6aac12b0b39) (w 0x197c1638b1b067e 0x23b41cf89010cb6 0x1d643ae874f0ca6 0x240a6c2c4c116fa)))) (q (q (q (w 0x1994349868f1d92 0x177469c81eb1b0a 0x1d3c3ae8a07114a 0x2df447a865311da) (w 0x23d47608345120a 0x2c6c703828696fb 0x18e411b86d51a73 0x18741ce821104d6)) (q (w 0x23ec47382fd0ef2 0x1a1433f868b1206 0x194c47689010cca 0x9ac11b8d389b0b) (w 0xe7448082fd0daa 0x84431c865311da 0x34e6348861d0ef2 0x2f4c0138dcd010d))) (q (q (w 0x1b9c56b827d07ea 0x18e431e851d1a72 0x1de430e86910422 0x43446284d51202) (w 0xe746ef84151ace 0x1dfc1a28ce511ce 0x22040c388eb06fe 0x194c4768d8516fa)) (q (w 0xcf45df8ea095af 0x9cc11e82371636 0x23b41ce890104d6 0x2b5c5704d398ca6) (w 0xd1448287611b0a 0x2b8611b8d2495af 0x1d6c3ac8ea51499 0x2c6c37a865b0e9a))))) (q (q (q (q (w 0x240417e8aad15c2 0x194c476839d0982 0x2ab656b88f30d2e 0x1d8447d86791d79) (w 0x1b9a570c345120a 0x18f469c849f05e2 0x1de430e82110c72 0x1a5c556890315c2)) (q (w 0x23cc32988ed068a 0x73c0d34aad95ae 0x3a9c462841510ba 0x13c0268d031bbe) (w 0x1874347865f1a9a 0x7b4481868715c2 0x194c476877f03de 0x23ac5be888106fe))) (q (q (w 0x2b5c47984c1030e 0x33ac570caad11ce 0x302a692cad711e6 0x16dc34088f91c06) (w 0x2b84692861d11f6 0x23cc2608aad11ce 0x2df4440837f15ae 0x348a556c18711d6)) (q (w 0x2b5e0c388eb0efe 0x381a556caad195d 0x2b861ce877907d2 0x1a7413980851d6d) (w 0x2b8452d8211073a 0x2df6480865311da 0x3422605c5b511f1 0x73c42e4b7d96fa)))) (q (q (q (w 0x3334168805f08ea 0x359c08688c51906 0xdf432988ed0efe 0x23f433a818711d6) (w 0x73c5e84475955a 0x2314666805f10ba 0x11d4085810d1636 0x23b43bf89011ace)) (q (w 0x61c475837d0ca6 0x239c55688fd0cea 0x362c53e41cf96fa 0x23e472c81e302b6) (w 0x23d42d785ab11e6 0x23ca23ac65311da 0x3aec47a85af1cb2 0x73a23accaf08ea))) (q (q (w 0x1dfc23a888114be 0x239c0c388eb06fa 0x207421241cf96fa 0x193429884b71056) (w 0x7b46818ddf0c96 0x9d40f8800503de 0x220456b877f04ee 0x194c47681cf073e)) (q (w 0x19d40c388eb06fa 0x2ab447e8b7d11ce 0x73c1cf888119ca 0x23b45be88e70cea) (w 0x73e55688fd0ca6 0x2eb458d842b1725 0x15d43a442779b62 0x12dc41288130f12)))))) (q (q (q (q (q (w 0x7bc2c888f5092a 0x1b2447f88ef000a 0x1d840f586271952 0x192c2988345120a) (w 0x23ac3bf81f10c9a 0x73c47d8669030e 0x160f68aad11fa 0x9d43c488490de1)) (q (w 0x1afc36488ff11de 0xd1448287611952 0x7c4326864b0a62 0x19a40c388eb0efe) (w 0x2ab447e81cf11f6 0x1447b857303da 0x23ac1a289050efe 0x1bac3884005830e))) (q (q (w 0x23a41c18ea2830f 0x1bec73641cf800a 0xd16105827284eb 0x296c419828700f2) (w 0xc8418f82390466 0x10bc480836306ce 0x11d628b8636884b 0xcba2b9c31f06c1)) (q (w 0x7ac0f783e301e2 0xcbe00288e90eda 0x2a7a326caf514b5 0x7bc1964653878a) (w 0x1447486c983d6 0x22942f687ae903b 0xcb419480f1078a 0x23a43b981eb03de)))) (q (q (q (w 0x1bf46094833800a 0x217604281589093 0x39f2462c42f1b3d 0x23ac3bf81ef03da) (w 0x23cc52688fc91df 0x166247fc67f0cd2 0x23be5f588f711de 0x23dc75f8be111e5)) (q (w 0x14474876717d6 0x23bc096859b11fe 0x23ec3a78beb11ee 0x359a477c8f50eea) (w 0x42c09688eb0efe 0x1096096842491f7 0xe0c47388eb11da 0x23bc1b5838506e6))) (q (q (w 0x2fac47b800511d2 0x291630e8a4491ff 0x23b45f5842511ed 0xdac1c288e70706) (w 0x14474837311d6 0x297e0908e68884b 0x23ee5f588fb11ed 0x23dc47a8cf91065)) (q (w 0x23ec605883397d6 0x1094419884a94fb 0x109621288fb11fe 0x11ea419c0330951) (w 0xb4422388ed03ae 0x23d2223c415078a 0x1d9c40e884b81da 0x1d9c654481d870e))))) (q (q (q (q (w 0x3ada47fc00511d2 0xe1c1964425884a 0x23a43b381eb03de 0x1d9c3644a9f800a) (w 0x9a2364c00511d2 0x296c3d682a31d5a 0x1d441908c13050e 0xd9421684290eae)) (q (w 0x23b411d812d06ce 0xdcc1c188e711d6 0x2204364836b070a 0x144748901153e) (w 0x2e2a364cbeb11ee 0x23b4440823b025a 0xe0c1c388e711d6 0x23dc1b5838506e6))) (q (q (w 0x2a7e00288e917d6 0x293447f87551735 0xf1453e88f30d1e 0x7ac0f7832911de) (w 0x23a43b38beb11ee 0x109454f8665000a 0x2202477ca9f11f6 0x23a436488ef1096)) (q (w 0x1bac3dd46c9800a 0x19940f881ed0c96 0x23f43c6877b084a 0x207444041f18d92) (w 0x7c60f88904884b 0x1efa364c3ff1519 0x73c0f8481d8f0e 0x111e2238dde9097)))) (q (q (q (w 0x10541cb8ddf11d5 0x23b417e847b08fe 0x379464148ef9096 0x23bc1688d8f11ce) (w 0xca420a83c508f6 0x7bc1b9877f1bbe 0x23a43b381eb1202 0x23be42588ed000a)) (q (w 0x11f41b1831f1a65 0x23ac1cc842f025a 0x212c476890111de 0x23d2477cbeb11ee) (w 0x23bc0eb88a5065e 0x109442588ed03e2 0x1932212c00511d2 0x19365ff8b9516f6))) (q (q (w 0x23d419788a503ae 0x23ac4768881025a 0xdcc1c1838711ce 0x23a4480836b070a) (w 0x7c45f588f7000a 0x1936480864c865f 0x1dfc6ef8b5d0651 0x7ac0f7864d11d6)) (q (w 0x193600288e90ece 0xca416883c508fd 0x7bc0f6868704a6 0x14474876703d6) (w 0x29da477c4251206 0x23ce3bf88eb0732 0x75c477864d11cd 0x111c129464d91f6))))))) (q (q (q (q (q (q (w 0xe6447388eb0d0e 0xf14479864d0746 0x7ac0f681d70652 0x240c59d88a50ece) (w 0x7bc00288e9084a 0x7c442588ed065e 0x7ac590888083d7 0x23d4197800511d2)) (q (w 0x23b40e78904800b 0x16ac47c87d90fc2 0x3282002c8f5000a 0x222a0e7c1db0ace) (w 0x14946fb41eb88de 0x7be3ed8d5083db 0x1b220f8c7d7144d 0xe4c624432f8fca))) (q (q (w 0x111e3ee8c54884b 0x33b2237c6691805 0xddc6bd464d8cd2 0x212e3bc8b148d93) (w 0x25a3c8c7750f21 0x1de4703409783b6 0x222e1d089849103 0x2d82452c6911489)) (q (w 0x19ec2a548e78f0a 0x19ee3c68c248a97 0x35b2474c66919ad 0xddc72f48eb86ee) (w 0x6063e6818091db 0x2572477c5011ac5 0xe445d548f38fb6 0x9de3ef827691eb)))) (q (q (q (w 0x378247bc7df1a69 0x75c5ee48f986f2 0x23f633c8caa91f7 0x33ca47fc77112f1) (w 0x1da466849018ed2 0x241616d8d449207 0x23a38ec7df0e39 0xc2a046c08d0012)) (q (w 0x374a047c30904f6 0xc7444543098716 0x222e3358d108617 0x347a4aec7671865) (w 0x1434481497989f6 0x24163e689049207 0x352a38ec7770e39 0x274a4c2c4e90062))) (q (q (w 0x2902513c6750d02 0x1dc43134a4583f6 0x34a253bc61b03f6 0x2ef46d94a7d8026) (w 0x2ab63348a76953f 0x2b5e3a586ff0f75 0xebc063803f15a5 0x94c19683290562)) (q (w 0x1e0c1878ae506a2 0xca2063c0050452 0xc3c0638253051a 0x6419640c78452) (w 0xd1c0a3830f018e 0x2b4e100832c818f 0x1ec257ac7dd1c11 0x146c4194b158a3a))))) (q (q (q (q (w 0x2c5e58b864a9067 0x1d7a159c2b30562 0x8e41374b218f1a 0x240844b3b80da) (w 0x1b043114b5d801e 0x2d862be859e8d83 0x2df6089831706a1 0x36825c9c805040d)) (q (w 0x3ec0ad4b9b8206 0x19fc4d24bab8242 0x252a33fcc4b13ae 0x1f0a5d6c77d0efe) (w 0x2b745b24bdd8e02 0x2dbe35b8b6e95bb 0x17b43d94be18cc6 0x15842f5861297d7))) (q (q (w 0x300e21987be97ff 0x2d9a16cc1bb05b1 0xf408d4b678882 0x1672605c34f069a) (w 0x1672612c04f00a6 0x2dca619c0450092 0x15640064c498982 0x1f646604c4b8ac6)) (q (w 0x2eec36f87aa98ab 0x29d60028a749907 0x1fd2003c005000d 0x143f647f5800a) (w 0x1fce00287f28fdb 0x205a40ac0051029 0x144084817800a 0x1fc600287f09023)))) (q (q (q (w 0x9e2406c0051019 0x145334279800a 0x32460028c9094cf 0x3802366c0050d99) (w 0x144ca4ca1800a 0x160028e96932b 0xd92654c7f31029 0x88c1344cab8c82)) (q (w 0xac0bc8190995f 0x20220c8c00b005e 0x8ba404c2050fe6 0x2512117c8111016) (w 0x2734009800d0022 0x1b5c2ae872a9983 0x17bc2f38e5a999b 0x2dfe5bd8b7e99a3))) (q (q (w 0x335e1a887450c95 0x349a672c7db1459 0x224c19e875d063a 0x1ddc65a82a3175e) (w 0x10ac217843307f2 0x2242676c89d1946 0x340e44a8cf38b56 0x222c44c4d098bc6)) (q (w 0x28946848e5b0dfe 0x225c67286eb19da 0x10bc215888703de 0x28c465a85211946) (w 0x111444e877707f2 0x15fc099859899cb 0x2c5628d8b1499db 0x367a196c1fb0659)))))) (q (q (q (q (q (w 0x39c45a48499092 0x64a688c0ed1a13 0x2fb268fc2a9054e 0x30cc0ac4d23872a) (w 0x30cc02a4d258256 0xd8a693c12b184a 0x34a63ae812d0732 0x34d66af84cf0b39)) (q (w 0xca4195801d1011 0x31dc04980ba9013 0x86431d4c7780e6 0x35161cf8d8a9a73) (w 0x354613d82810811 0x2bc26b1c3931621 0x2bc61b38c350466 0x359e2ee80f11661))) (q (q (w 0x35b6081839517c5 0x183a6bdca930f85 0x2826c2c5210a2e 0x1dcc7134da18552) (w 0x1f443e389709b63 0x26642d789a89b67 0x43c1a74dcd9876 0xdc6187878506e2)) (q (w 0x2b1a6efc42f12a9 0x1a5c33183051796 0x345467484c10d26 0x268c2d985a3113a) (w 0xa0c35b827f0b5e 0x1ae4282850109f6 0x22fa563c46308be 0x2b1c4d94de187c6)))) (q (q (q (w 0x3796346865c958f 0xd926c4cbbf1b11 0x168c4d94df7825a 0x380e11482569c03) (w 0x255448f8a9f179e 0x15c4ad806f00da 0x2eac40f812b02be 0xb446c48e011a2a)) (q (w 0x117c282850109f6 0x2b1c4ee845b08c6 0xc3c114834c92b7 0x2f3e1c2877b153f) (w 0x283a6c4c4151bbe 0x4a44aa8a0f86e6 0x247c036815f0216 0x118c22f84151b12))) (q (q (w 0x24ec56389dd0ef6 0x2142674d8992b6 0x3454090815f0b36 0x1eb43a789b30b46) (w 0x141428084fb0d76 0x37841954e078d6a 0x42c0ad80df01f2 0xc3c70389e9069e)) (q (w 0x27743b3877b06e6 0x118c22f84151bbe 0x24ec563845b08ca 0x116e6c4881f12b6) (w 0x11960af80cf02c1 0xe142178a9f12a9 0x10543bd845b123e 0x256c49d8ac713ba))))) (q (q (q (q (w 0x47c094881e88b7 0x10541b9834e953f 0x117c2318ba90216 0x256c49d830f08b6) (w 0x277421789550f06 0x4341a5445b958e 0x16cc4d9445f8452 0x116c4adce5b08c7)) (q (w 0x116e27d85010a0a 0x3302563c5ab1365 0x141427d85010b6a 0x268c2d789b29b13) (w 0x16ac3f089cc9bbf 0x4ac40f4de19366 0x2702703c46502be 0x32e42a74e099c02))) (q (q (w 0x1adc35d87bc9973 0x299a22dcde108b6 0xdf47014de18d8e 0xd846e283629c07) (w 0x386e35f8da69b8b 0xcec31f80310951 0x1ae435a84fb0ef2 0x1404282895a9c4f)) (q (w 0x15ec3a4450189f6 0x3ec081881e92b7 0x39a62d08dd29cbf 0x360a5c6c04f1719) (w 0x1a5c1814d838732 0x27044d18ce90d26 0x1adc13f85a30b5e 0x26cc22d86b90506)))) (q (q (q (w 0x3a5e096815e9cdb 0x1adc2b587dd0e55 0x6cc4704ea18d6a 0x3a8e20a843f08aa) (w 0x56407f80f90919 0x294c31c4ea583aa 0x1ad4142828313aa 0x2a8c2cc4a538d72)) (q (w 0x159c04184ec9547 0x17b43d887e3060e 0x116c35a828304fe 0x1adc35d87c29d4f) (w 0x3ad618c83609d5b 0x294e4ea877914a5 0x1f0a75bc1af08a9 0x1adc35d8eb9882a))) (q (q (w 0x14040428dde9d77 0xb4475d84549d7b 0xc1a75fc45b12da 0x268c4e68e8503c2) (w 0x26cc25585af0b56 0x13ec141827f1c0e 0x9bc1078e0908b6 0x3af4231889d0742)) (q (w 0x113a231ca530c42 0x116c4b682d11d76 0xb40188a0c94a7 0x1dd450984ab0016) (w 0x3a9c5f585ed0e9e 0xf5c45f89e903b2 0x13ec35d83c507aa 0x116c4b686b50a0a)))))))))) (q (w 0x22744d189cd14a6 0x26cc2d985af0b56 0x118c49d83831c12 0x1eea231c45b12da) (w 0xd9227dc6b70d76 0x227418c825f153e 0xe0c1c689551276 0x282c36b06f2)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,88307766484486837095554049575951591491228645000888324),(3,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(31,4353900032388126400519),(42,64987179143083960426365063),(70,900812294652559497),(71,1080969475564830864),(75,8301958157414907936913),(81,66800826099900788803485832),(96,7674638256168252850309),(99,157908632631885241230937169340822083371017),(110,968373436022988947),(116,810733700538114069),(145,6789122482486937452679),(152,968373436358566035),(155,118210990170247),(159,963857191877664901),(163,1491011),(180,9224218816401206665373),(182,1126020867819806867),(187,981889732597473426),(190,837758051981418645),(192,4612235521361185349677),(195,8818120190115124674640),(200,544759510679549850211432243333),(231,8301940153461960220805),(245,548888),(246,138554573168781),(247,139103590424749),(248,139104396042430),(257,10773132750418941878276),(258,10773348923201055662084),(259,10773348927599370608644),(270,810740302977540228),(279,262460819745340580137078677510),(280,10847144912193109417990),(303,9334876759545986883717),(314,9445818460806728720560),(315,8892384591956030169248),(316,1806001728584532012),(333,76473782561672966145056988),(336,824256599485046934),(345,292185285142941236237894541350),(356,62265583384414002768642182),(364,38688024574644482820218897),(388,11274821689),(389,1031423831812808851),(403,270246767524872212),(406,35062575263357854942568468),(407,1139543210634780829),(408,720660063086346249),(413,846777897163456660),(418,70124486732196270763475077),(421,279253966913847318),(425,137454926880927),(440,391847256133115929),(475,9445872513900143747292),(479,1153054010858741905),(480,17181401243),(488,4722929496600915435549),(492,38688024556625686264283165),(505,1139539361270186141),(517,9298023808193998979227),(518,1135012671898681500),(520,1135011022027219100),(521,1153045213624377377),(530,9334876759545986842757),(531,14757679017633627095070),(533,128655814025388),(547,132506252443855),(553,37783101119885884734701600),(557,15772164273),(559,31132127503573659687313433),(561,8671014647075161030784),(562,828750302635253896),(567,56631627399206),(570,73753035317191154398240964),(576,37783101282017120319086633),(578,887310291930628229),(579,8560316185279173566662),(580,139104396026076),(581,108311694327940),(582,109411205955716),(583,116008275722372),(584,124804368744580),(590,11953868503918762827780),(595,125358017413317),(596,112163609419908),(597,125358017388676),(599,4353940564784773193801),(603,12027664488512367419398),(604,12027736546106405347334),(614,963883583378350214),(615,1035941177416278150),(616,1035945575462789254),(617,1035945575865442438),(633,123314603042287727034376258),(635,112709740839044),(637,2097387),(638,113809252466820),(640,1925272),(641,120406322233476),(642,9335110940129338335289),(643,9335097462319832539309),(676,6678428501746964791380),(677,4612194980715517452305),(695,594281344819589377503037358216),(697,855786745887121574),(705,119861130453138),(720,15099961385),(745,85770296369245),(764,122407650373614628820762655),(783,15436906723),(797,1062977070777794724),(800,1071984270166614182),(806,56631627014151),(809,1153060607592603709),(823,711647912471830561),(827,720660062951104521),(829,9261130317297867784340),(831,131956697792617),(836,34154847880976005943574553),(850,1049465172316979241),(864,35063018201414797586178116),(865,9445872513900143747260),(868,292764214899236889),(869,13429734148748914294828),(870,307042983687456031321362907180),(871,13429788191944442740780),(882,1080994217999302828),(883,1135039063399170220),(884,1135037413527748780),(888,1648379043718479918),(889,1648378493358686254),(899,1080995317645164718),(910,9335137997463043375285),(919,72846562344937564032016560),(926,62870636653085369849487502),(968,9445872508951535780027),(971,9003029041896664555698),(980,7416419872881677353108),(984,1153060608667254972),(986,382838957366747161),(1014,1787965337157812228),(1015,3732416506929019379756508645818400),(1016,1751958533056086060),(1017,1823994134176776196),(1018,1842008532686258180),(1019,7748447747163028619411),(1023,3318043),(1025,3318049),(1027,3252517),(1028,157907634940050362068058663730895401402374),(1029,3252519),(1030,1769972931565568044),(1031,14352044320389790793794),(1032,1783483730447679532),(1033,14499618272979467206722),(1034,1819512527466643500),(1035,1842030525603495980),(1037,1085494518219350184),(1038,17181425787),(1039,129202415255684),(1041,3219781),(1043,1085494519158989001),(1044,3318087),(1046,2271899778577775274351287710793772),(1047,3318111),(1048,14610298737421724516418),(1049,121509458256037),(1050,756685010740740136),(1054,900800198816596040),(1055,80273342496852),(1057,3285357),(1058,4722929496600915697724),(1059,140753663484094),(1060,9335137997463043424445),(1061,8449437548707872874653),(1062,864771401797632064),(1064,1134987379439861884),(1065,1080983771162443888),(1066,963850593599782998),(1070,7416352313939464470676),(1074,8855301925678172479529),(1075,8523224525002509721750),(1076,657604719426961424),(1088,8449455565305607004329),(1093,495452590638030889),(1094,684627416702812184),(1106,8523427204579471057065),(1111,9445872506202152755387),(1112,70730683699002957085638806),(1122,139104194404535),(1127,120960977617050),(1128,711649014467035166),(1139,3210026233591258038303),(1140,59380540940324),(1141,4353724365611158724633),(1142,4722659249834464370713),(1143,9298244508218461790415),(1144,819735405523927094),(1145,76473192036146037067686053),(1146,77380144839928223144255648),(1147,9335137997463043432629),(1148,292768064330965014),(1149,8634089642527382806681),(1150,563012082607079492),(1151,32644834507256671550906388),(1152,38690238400132502117711932),(1153,4722929490004449828941),(1154,4612194960923167137824),(1159,1035908187637710950),(1173,810728206269186100),(1185,1013430876397363357),(1186,1008886589873487968),(1197,36876591452319023966339091),(1198,32989040254996),(1210,76473192198282221259759776),(1212,1085494517548261569),(1214,391848905400557599),(1216,31435797858561011640344617),(1217,8449437548707872800916),(1218,8560316181430479790216),(1219,8892371098750474723463),(1220,7416419872882147139734),(1222,1134992872366907445),(1224,125357748199465),(1226,157908631861047200754963323571790759903236),(1270,38688024574644483491364895),(1271,38688024574644483491356701),(1272,4056937537072651814059404961169552),(1273,1638497),(1274,15033098324),(1275,1835222),(1276,77378373727311667765043360),(1277,828761848849604741),(1278,855785096552554646),(1279,6936804533563372576901),(1280,6383316631413488566420),(1281,131956697014313),(1282,1013430876397641888),(1283,9002880402216092672153),(1284,292185285143004287182836121622),(1285,17181819091),(1286,544759509646406076895413289100),(1287,531458844581601302),(1288,3210012722792375951391),(1289,118211594150041),(1290,963870386419851397),(1291,56826191963905616159858828),(1292,689133764974641182),(1293,118211393167510),(1294,35061062630343810759237657),(1295,1035932930072174726),(1296,1067421288924741716),(1297,8301863582922177691784),(1298,833265441161150488),(1299,126459138875433),(1300,4353927054535982620742),(1301,1139544860908855484),(1302,17181941998),(1303,1139544861244620988),(1304,139102986444981),(1305,123709823656089),(1306,9445818461907850723487),(1307,4722875450107590475824),(1308,828762947891486870),(1309,828762948696793238),(1310,8597047484457519939624),(1311,76473561187228334476247236),(1312,30240126828564),(1313,8560329705973257527465),(1314,454893802491289620),(1315,8560329705974398525606),(1316,559594840701660380353788182552),(1317,55617155459319096339251224),(1318,1040449725517078678),(1319,1153060609204256956),(1320,118210990096519),(1321,1058443227801550904),(1322,9334908288592877338778),(1323,1026943867390058592),(1324,414377900465750036),(1325,1053948428160475305),(1326,106115691282516),(1327,1040449724912705683),(1328,9445818456959310438560),(1329,1153060608666992819),(1330,139104663273524),(1331,262470492037476332793191841836),(1332,7932928714643804070023),(1333,968384434159108228),(1334,6936804533563641110676),(1335,828762948696719423),(1336,9445872513898734166197),(1337,9445602261634255151257),(1338,157908631861047200754963323571792169304070),(1339,3837386693623106936873),(1340,604183654732200676539210301577),(1341,9445872513898734067869),(1342,8634058124478226407589),(1343,7047232732647238533152),(1344,689132662241525788),(1345,833250047327371304),(1346,1044947826982305928),(1347,1053947328648847525),(1348,833250050884157480),(1349,9445872508950931939516),(1350,9445872508949925167261),(1351,1080989265095893016),(1352,9334881264245931221140),(1353,128655679742124),(1354,6641553030194527731764),(1355,725163659089313856),(1356,7895931627206777421888),(1357,725165861937872960),(1358,725165861937872926),(1360,77380587593335931865440464),(1361,968375087236694166),(1362,1139534415481462938),(1363,1153060607928959181),(1364,1153060609002840269),(1365,1153045213624918169),(1366,463926291520200745),(1367,9445872513899069612189),(1368,77380144857964063808397509),(1369,1080947482110205976),(1370,77380587593332631719485609),(1371,8523224525002509566087),(1372,869294244422164616),(1373,968358042658701342),(1374,689133764974657566),(1375,77380587377133459179020441),(1376,3726512549656854339604),(1377,4722929494952252244028),(1378,7416311777694326096017),(1379,1925217),(1380,38689795484595756835536913),(1381,828746453202690069),(1382,6789122481387425824901),(1383,4280018456858795089940),(1384,711652310518341665),(1385,35062575263357854942396421),(1386,5111771407403575510474127448834244),(1387,140753931919567),(1388,1139539361270243502),(1389,4279914871868275204132),(1390,2596457949340253378764818509955108),(1391,1139531116677685405),(1392,1031430430090764457),(1393,76473561146694288360972484),(1394,4353710855362368151590),(1395,4353724369459785146406),(1396,62871706505693199774892168),(1397,1099002568590901426),(1398,9224471039422762541239),(1399,31435797804513967284232230),(1400,70729171038966764644147350),(1401,9335151503865624019122),(1402,1085491220019675281),(1403,8855464076159572877366),(1404,633898146676441616215547707565),(1405,9445818464106941382829),(1406,38689795484596856347238432),(1407,5192920853161189796119410466488524),(1408,16845750444),(1409,1013424279126270109),(1410,8744333220418295857244),(1411,5192920853161189796119410466226348),(1412,7010605009111549714582),(1413,4538430497678596292630),(1414,9003029041897000100018),(1415,8892362091551219843205),(1416,9002857885867559002276),(1417,8634116660276118233255),(1418,1153060606586691772),(1419,292187098568775819360322641958),(1420,4538421519069932724292),(1421,1053948428361834670),(1422,1053946228801650845),(1423,9002839869819446468756),(1424,1139544861311647922),(1425,66497856775238581375606917),(1426,9335097462319832473764),(1427,15973703870),(1428,579423947990079194407487381654),(1429,3210026233591257939999),(1430,140754468847806),(1431,4722929496600915443763),(1432,316950433268979296791326793748),(1433,63475173286816934754680979),(1434,15973441695),(1435,62870046267194771252543621),(1436,35061984985563544215240733),(1437,70124486763719268796407943),(1438,4353724365611360108575),(1439,38690238463189494776242268),(1440,38690238463189494775849005),(1441,53199193175658590463164552),(1442,7674552683927042113669),(1443,109962437763112),(1444,113260906021007),(1445,7416419872882147139732),(1446,38688024574644482551840785),(1447,5111771392894879038909064716451988),(1448,38690238206451326304624665),(1449,9224471039423098011795),(1450,38690238206451326304649245),(1451,9445818464106941358256),(1452,113260906135695),(1453,31434764786843090300485657),(1454,98966516703367),(1455,633896029395861154103377002641),(1456,120410953269398),(1457,77379886400860857776210065),(1458,4722929499900859949116),(1459,932341340871843994),(1460,596759340850327303037004316812),(1461,72846082459332233862955144),(1462,66497856833787026402869393),(1463,131407143190700),(1464,5192891141994123632034088530215056),(1465,14698602694),(1466,118210789040275),(1467,579423947584214792691799818388),(1468,140754267152567),(1469,1053948428361777309),(1470,4353823445353052291091),(1471,633896030576466285619334987933),(1472,896317493198864519),(1473,828761847171096613),(1474,77380550627779193681313948),(1475,8781695141208258961583),(1476,569517405582540486678446145689),(1477,869295895434543254),(1478,828754151395762311),(1479,73751264213560904599675013),(1480,4353854987593880854550),(1481,14315123789751604518916),(1482,633896029395834131955521421469),(1483,633898146528692004547632300189),(1484,9445872500153832251552),(1485,6789217058628868120709),(1486,1153054010859184288),(1487,1153045214363123869),(1488,68008866462291280396451976),(1489,7416419867934143488133),(1490,77380144857964065217847501),(1491,9003029036946714640556),(1492,828750302635278469),(1493,7932928713543084351635),(1494,14362787959),(1495,10201260056),(1496,14362542104),(1497,77380587561783793217364149),(1498,633896029395852146904256479377),(1499,869295895434641574),(1500,68009493737162027396350088),(1501,633901773896676373164203933900),(1502,126457259827241),(1503,846777897163235461),(1504,1126026913791852711),(1505,137454054547639),(1506,2064501),(1507,117657945415704),(1508,819750800968704151),(1509,105014636109975),(1510,140751515803838),(1511,463904850171043881),(1512,7010550965916021211281),(1513,1044962122310688903),(1514,9261364533069014925476),(1515,118211392774279),(1516,1022420481855627428),(1517,1022418282630906004),(1518,137454457176239),(1519,9298023808193663434908),(1520,8523413684433733386406),(1521,8449437547608159715461),(1522,109963377287222),(1523,14362787894),(1524,1076461478293684399),(1526,828762948898250902),(1527,626473528607488226524638052502),(1528,14362869824),(1529,16778772591),(1530,4353927054535982620710),(1531,8560329696077853819015),(1532,1080943079768596521),(1533,9003029036947452944562),(1534,828762948696850495),(1535,9445818456958303469725),(1536,8633904989444968382614),(1537,140754267152543),(1538,106115154485398),(1539,1085498367785050289),(1540,1080943081043664937),(1541,46193066390803484654089816880030351378),(1542,6494006103054195196039),(1543,1153059506068365489),(1544,1152989128330502166),(1545,1139539361538744494),(1546,140753461821619),(1547,1071984270167023814),(1548,623969538125739141482160586782),(1549,9297978754048064987190),(1550,140753663148204),(1551,9298194926832661831741),(1552,7379400259749999550525),(1553,9298059818841827450941),(1554,14429773959),(1555,138554572283969),(1556,118210789040281),(1557,100617461948569),(1558,1153050159145648287),(1559,125355601207437),(1560,3726535069854014447636),(1561,14429528199),(1562,8633904989444767056022),(1563,4722659245985703919645),(1564,8892344063958369771656),(1565,1638487),(1566,1867893),(1567,100067638255673),(1568,9445818463007362384041),(1569,9445872482010615169182),(1570,4169256928722756567057),(1571,4722659249834464370717),(1572,127008291610825),(1573,8634089656273022886021),(1574,131956697014356),(1575,131956831232101),(1576,810733703222796349),(1577,16913301621),(1578,139103321907359),(1579,7379517371482253041727),(1580,72846414748440585120850056),(1581,13423149096),(1582,38690238206451326774403101),(1583,562985691240456221),(1584,123708011643039),(1585,3726512549656854413353),(1586,9445602261634255282336),(1587,7047444454062500708488),(1588,9002857885867424759941),(1589,5192923326925279062998908862267552),(1590,14315051745353585434628),(1591,4624934140076169162931527503552660),(1592,38690238400132502117908516),(1593,1080994217999442085),(1594,17181941950),(1595,4746561748331088942179590742327429),(1596,463926292258414633),(1597,8892362091551219982469),(1598,125359158239381),(1599,38689795484595756835610656),(1600,576522881891893296),(1601,633901773896676373163666931885),(1602,4353710855362367897619),(1603,9002880406064719110308),(1604,1080994217999442092),(1605,4422030815271789737242769252040844),(1606,8818120190114856042544),(1607,495453140528414790),(1608,307041168527758110209454997532),(1609,7010483411371250819207),(1610,16980123807),(1611,132506252345504),(1612,77380587633871627382005948),(1613,118211594543305),(1614,981897982156210240),(1615,35665377961693286171328519),(1616,10779756655018233765665839683546264738416012869636),(1617,16980123838),(1618,8892344059559652229279),(1619,869299193969549462),(1620,262463237744553761983627837444),(1621,71939646596753318401589398),(1622,37783101119884784954581024),(1623,6789194545579271716903),(1624,576529479565664348),(1625,4722929496600915484731),(1626,1139544861982597308),(1627,604172774547398091968487817364),(1628,2150173129678439523142843855552528),(1629,127008023134409),(1630,9002880406064719110292),(1631,16980517102),(1632,1008926177124515936),(1633,16980517054),(1634,16980492478),(1635,132504104657077),(1636,316932297389274585057106067478),(1637,35665377961693286708404262),(1638,77380587593335931865243849),(1639,316950433268979299540105797664),(1640,9335047910074916995096),(1641,21270041514414546601320183574131236896),(1642,4280131071041889673252),(1643,292187098568775816061720510486),(1644,1139516820879220884),(1645,11953868506667541897220),(1646,138547122937940),(1647,7047187691703095410726),(1648,9445818460808339390640),(1649,4280131071041889673284),(1650,1139516820744765464),(1651,1139516820879220900),(1652,8781695141208057897161),(1653,1085494518957662409),(1654,14429905043),(1655,1135012121739755550),(1656,6973445756352803045408),(1657,10201341976),(1658,108312969494662),(1659,38690238206452976108961823),(1660,16846086294),(1661,9298285040065083605182),(1662,134702322122836),(1663,968389382095954055),(1664,7932955736241568268447),(1665,15033630744),(1666,140754468872399),(1667,9445872510601608528045),(1668,702607724915138581),(1669,16980123831),(1670,70730204196258027646017668),(1671,8892375605650314944687),(1672,85765463941141),(1673,139104395632813),(1674,981902380337037398),(1675,4219251282054889266484086431613062),(1676,15973769406),(1677,1139543212580855989),(1678,132506856202412),(1679,8744747577974843482260),(1680,14698602631),(1681,824258249356419222),(1682,968361891083747463),(1683,968384431072067719),(1684,7933050317332106633369),(1685,1153052362061701318),(1686,1153054007503454367),(1687,968375087236792479),(1688,38690238422650500254662704),(1689,1085496166010273969),(1690,7933027803179575722116),(1691,9261364504478491115668),(1692,8707908163811694452869),(1693,118211594076231),(1694,3837386691973973729321),(1695,40546078726349731936860903593536077972),(1696,72845455265533976401526924),(1697,8560226111637156855941),(1698,7416460411875863240837),(1699,127008023060630),(1700,8560226109437932347527),(1701,8560316181430479683716),(1702,70126220951332925597876358),(1703,1044949476249747589),(1704,864795044384989340),(1705,569517405619501529370367164550),(1706,118210788794503),(1707,1153060608935772366),(1708,680077632351952934),(1709,9445872513900344090685),(1710,118210990366855),(1711,127008022642820),(1712,968375087236817055),(1713,9002857885317668872356),(1714,1153058959735111855),(1715,316950433268947771593935200285),(1716,14646949005897947717636),(1717,1031424932129874068),(1718,8449433044008532385925),(1719,12027664488512367419431),(1720,3800322043949963690031),(1721,35667111960142563879600135),(1722,4353900032388126875727),(1723,1040432681274720431),(1724,702630266984210493),(1725,1126030764431302828),(1726,38690238463189494440402997),(1727,1076486768202145926),(1728,1153045213558153376),(1729,7932969247039242313876),(1730,130307229065376),(1731,1139544861982818492),(1732,15772418121),(1733,7416419879479216906373),(1734,117659019157544),(1735,1085496168560468145),(1736,11275001896),(1737,14362673192),(1738,77380144830940816776732848),(1739,950360137830490262),(1740,118211594346649),(1741,1080989266169634856),(1742,123156577296424),(1743,139104194404542),(1744,1067465272343003277),(1745,6789122481387425898629),(1746,7932991765588678590617),(1747,38689795678274732819873809),(1748,7785431306752970793092),(1749,828749752879423623),(1750,828746454008922135),(1751,15033761832),(1752,3136239257296285614109),(1753,138551351058545),(1754,11275083816),(1755,828750302635262087),(1756,869295895434641558),(1757,510088726582195969156782882950),(1758,73753367372096930460377261),(1759,6198813158030546354216),(1760,9003074085041173471396),(1761,140754468479159),(1762,69520245219352135872135336),(1763,92369178075176),(1764,4612194982366798454852),(1765,9445786909219447259308),(1766,1753288),(1767,11274616857),(1768,11275534376),(1769,11274756136),(1770,1035925232349929606),(1771,77380144848956865694474416),(1772,8449437547608159789189),(1773,4280153591239049781284),(1774,1153054010859135136),(1775,1925320),(1776,20771479616327491572077834781940203566),(1777,6789163015433608175749),(1778,8892402627248280846502),(1779,69822882502617717389164677),(1780,140753663148207),(1781,9445588745886496972950),(1782,38690238206454625376575520),(1783,1139544861244358813),(1784,8781695141208057831625),(1785,130305551278212),(1786,1044962122311262409),(1787,7932928714643804045465),(1788,1153054010859290825),(1789,119860593524820),(1790,815235655193903188),(1791,9335178535360133865692),(1792,1925207),(1793,3837386668332997222408),(1794,4279937389316521828372),(1797,14429626515),(1798,4722929468560885669917),(1799,8449455562006065258644),(1800,140754267545831),(1801,4462669916623847844076646281920645),(1802,138003139313814),(1803,1071974922103275670),(1804,72241878047169870420320452),(1805,316950433158352898087337721873),(1806,140753663287486),(1807,1013430876330598560),(1808,1040457421293019305),(1809,7674750867053080682629),(1810,35061247097784547854753812),(1811,71032841411968514905252004),(1812,382841706145816605),(1813,8449545644995674964101),(1814,1139544861244301469),(1815,66497856775238581711192197),(1816,1153045213557817489),(1817,7416307274094698725521),(1818,4353710854812477939737),(1819,54710129053215347442876561),(1820,127008023134415),(1821,38688024583651681806581777),(1822,8818075149170713051206),(1823,123705796304977),(1824,9445746396615688069277),(1825,1153045213624918161),(1826,14430126215),(1827,8781695141207319584934),(1828,38689205188783199039651871),(1829,968389381894496391),(1830,1153058959668330702),(1831,35061247115800046077362196),(1832,4611978785392207241236),(1833,4462669916623847844076646281920657),(1834,16846086279),(1835,1139534415548391577),(1836,118210990121095),(1837,981897982155882520),(1838,1013430876196380832),(1839,1058445428503257222),(1840,38689795687281930933903401),(1841,139103322136766),(1842,37783211800347027987382308),(1843,77380144857966262831538351),(1844,15100870713),(1845,5571448169104933314610),(1846,15772475569),(1847,1139543212580839583),(1848,8634089656273023344775),(1849,8560329696078257004680),(1850,38689205188786497910145053),(1851,139103321989303),(1852,9445818460806795878576),(1853,8486470663288825380998),(1854,5571448165806331281446),(1855,14698602646),(1856,14429634707),(1857,131956831232073),(1858,8892375602350102446216),(1859,70126220762173494038659208),(1860,7416419867933875028103),(1861,7416419880578728534151),(1862,16980492513),(1863,9445872507302603841708),(1864,633901773896676369865131942062),(1865,9002961468658854166676),(1866,73751264213560905472090245),(1867,7932928714642595979400),(1868,316950433268979294592102187053),(1869,131957436235919),(1870,77380513590157164810723488),(1871,12027736547755672788998),(1872,1085496718383653009),(1873,581889551424100172806356402224),(1874,60149852492600162332508294),(1876,77379554359468630516039833),(1877,968389381894627481),(1878,1925310),(1879,64986552030352146263359623),(1880,38688024583653881836462109),(1881,38690238206454625376395293),(1882,855785096552554662),(1883,38688024583651682276335641),(1884,16779165759),(1885,1925183),(1887,1058443227801518112),(1889,4611978786492054437920),(1890,4611978786491785781273),(1891,70124486754712069675851909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2081033,get4 s2081033 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2081033 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x118e23187c509f5 0x2a7e03c820f04dd 0xcf41a08101081d 0x39ea5f5c28504fe) (w 0x1fd44154e079c8a 0x125453b47f5896e 0x25b41688ea294ef 0x3a846c44e0988b6)) (q (w 0x9fc23183010606 0x2b126c4c45b0506 0x42c44e88bf0202 0x6a40de81b91276) (w 0x3aec22a8ae70696 0x1dec22d896d05a2 0x25b43e98e6d13ba 0x1f0a573c9a308b6))) (q (q (w 0x2b9c704c9551c12 0xc246c486b70d76 0xc0c75089cd0fa6 0xa0c13f84630602) (w 0x3822573c45b12da 0xc243e98ae70452 0x27744b686b70d76 0x3a844e6891f1cda)) (q (w 0x116c23183010606 0x207a231c28304fe 0x22fc2328dab1bc6 0x6cc0dc889d11c2) (w 0x2b9e4b681a9037a 0x2b9c3f585051d7d 0xc1c181826704ca 0x17fc27d87c50e4e)))) (q (q (q (w 0x116c4b6828304fe 0x201c408426788c6 0x1e242e7879c8a0b 0x208c4098cdb15cf) (w 0x142c6ba854f1072 0x18943118717003e 0x186c168898b0d56 0x275435f8e6d13ba)) (q (w 0x1dec33284d50d3a 0x1d8405a8e6d13ba 0x1de45f540b593d2 0x255449d889d0632) (w 0x25b41bc8383071a 0xf1475c844e8c47 0xb4435b86bb1c4e 0x116c311845b12da))) (q (q (w 0x294a35dc7c50fb2 0x188c35d893b07ae 0x98c13280b50d42 0x2794183830313d2) (w 0x9fc3e287270fb2 0x39b422d896d0506 0x13ec13389cd08c6 0x98e21f87be816b)) (q (w 0x1672133c12d06cd 0x6a422a4463824e 0x18e03182588c47 0x57c5c6812d0495) (w 0x287c183808103c2 0x13ec75687dd184a 0x16ac4e0889d139a 0xa0c13f85a30b66))))) (q (q (q (q (w 0x2d605a8e6d08b6 0x26ca13fc0531c95 0x213a05acddf016a 0x1aee378845b902e) (w 0x299a378c053099d 0xe245ad48238dde 0x1afc0fd8dda909f 0x1afc6ed489d8eda)) (q (w 0x49c5d48d5e93ab 0xf141954a53839a 0x193632687f296b7 0x1132420c7f11081) (w 0x159c307444d878a 0x204411387ec97d7 0x35d616f844e99b7 0x27f26c4c2290695))) (q (q (w 0x1f6427d4ddf8726 0x186c24a88fc9bc7 0xf6c16d844e91fb 0x1e7428687109c13) (w 0x2d240d34e278d8a 0x2ea4619881e9cdb 0x18ea73dc50102be 0x193a26ec4e109ba)) (q (w 0x88c1a544e18446 0x238462e88be9d43 0x1f2c28081cd03b2 0x1f742b5873091c3) (w 0xb7c16e89e510ee 0x3a8e05a86b50d6e 0x3a641458e3f0e2d 0x1e2c5b24ea78526)))) (q (q (q (w 0x1aac75388091022 0x1fb43b383291316 0x2b941a782af007a 0x74470898b089e) (w 0xe0c3b3830f0652 0xabe1eb87cb12ba 0x397c3a781d9169d 0x33b45c085991cf6)) (q (w 0x30a41ca8319025a 0x1f847568de30a02 0x9440f46ab89f6 0x40469281590686) (w 0x113c1e283dd117e 0x39ec1d0891f1d46 0x284c3a7875d0afe 0x1aac2218127039a))) (q (q (w 0x1f1428082850506 0x378c4f48ead082a 0xa0e27d87e112da 0xa161eb8ea3089d) (w 0x6a40f08c4510ed 0x4b4676839b1cf6 0xa0c49d8285123e 0x25b43ee89e50a02)) (q (w 0x1f1475684150fc2 0x14066f189e909f6 0x1dfc4ae80e5055d 0xf5c142850112aa) (w 0x378c4f482831276 0x25b475684150f8a 0x1f844d987dd13ca 0x1aac49d428389f6)))))) (q (q (q (q (q (w 0xa0c1bc838312aa 0x270427d87e112da 0x268a141c9cd1c02 0x19b433989e50e5e) (w 0x273405a86b50d6e 0x279205ac2830cca 0x33a43ee89a30d0a 0x277470089c109f6)) (q (w 0x27341418665016a 0x192a05ac6b90d6e 0x2b1c05a42838e7e 0xa1604080c2816b) (w 0xabe15a82b90c95 0x113c572824f0651 0x302c00387fc849f 0x140601384a889f7))) (q (q (w 0x283a339c4ad08dd 0x31c12a46ab8efe 0x2cca063c1fb0c36 0x3cc3f646b58642) (w 0x1ae620e88f88d6f 0x10412b472f8216 0x1c5240fc4b90076 0x3112296c5330a5a)) (q (w 0x1f6463a45338376 0x134162824690ef 0xa8421f88bf834e 0xa8445148e1838e) (w 0x1f743e048f99156 0x173c422491f887e 0x1ddc71648458eca 0x17942f58c9c9277)))) (q (q (q (w 0x25b63c5879e92ab 0x262e0fd83d5064d 0x22824d1c7e314c1 0x221444a887d1276) (w 0x253461588d89277 0x2d41ca8c009367 0x90c07d89449383 0x27041b28e95163e)) (q (w 0x27064e483950632 0x27364a38c2b11a5 0x1cd24eec06f10a1 0x2a424f2c6d10d32) (w 0xd924f4c101072a 0xf2c4b64a91872a 0x2b1e1cc8b8a92db 0x2cce3e882df1901))) (q (q (w 0x2fba5a7c3991b71 0x90c32f4b8b816a 0x10a4216828697df 0x962605c0b506c6) (w 0x256200cc019003a 0x2a426dcc8a1072a 0x1ac43a44de38632 0x78442d4e018d66)) (q (w 0x14c43884e2d839a 0x1bd460b452b8a56 0x7645304e5f8d1a 0x266c2f688b29cf7) (w 0x106420f88109d2b 0xb5e16b83d89d47 0x7e607981f91481 0xece1a683b30e91))))) (q (q (q (q (w 0xcea1ecc7430f39 0x1f5c4e74749873e 0x1341234ea78fb2 0x69c29f87c29d5b) (w 0x39ee2f68e7a9d73 0x87275dc1cd1145 0x1d5c5a7421d8056 0x259275ec1251806)) (q (w 0x95a75fc7db0fb2 0x44c0664ec180ae 0x3b2e37a87bc9d93 0x25944af8a9b1bb9) (w 0x3792766c889115a 0x193a6f2c61d0dea 0x1f8c49e464f8452 0x26cc44a4ecf9266))) (q (q (w 0x3b4634686369367 0x11e2089c1131909 0x2d41cf81e316ee 0x3b4e3e88716990b) (w 0x3a3437a86ff10a5 0x3b4630e8ed09dab 0xa1a215c0b50855 0x2d44794287816a)) (q (w 0x22c605a88b091e7 0xfca583c0b5160d 0x2d458e43f3816a 0x2b5605a8ad4963b) (w 0x2dea58dc0b51635 0x2d44ba4b7b816a 0x2ca605a8b2892eb 0x2e5257fc0b515fd)))) (q (q (q (w 0x2d451a4b95816a 0x23d605a88f4946b 0x2a4a543c0b5150d 0x2d46094a93816a) (w 0x2b6605a8ad89827 0x2eca616c0b51859 0x2d46004bb3816a 0x2d7e05a8b5e9803)) (q (w 0x316261ac0b51869 0x2d40064c59816a 0x31ae05a8c6a801b 0x2d8a5dac0b51769) (w 0x2d40084b63816a 0x4e05a80128023 0x39ba68dc0b51a35 0x2d46034e6f816a))) (q (q (w 0x347605a8d1c980f 0x1c725bbc0b516ed 0x2d4699471d816a 0x9de05a82769a67) (w 0x363a47bc0b511ed 0x2d45cb4d8f816a 0x343605a8d0c972f 0x23ea6e5c0b51b95)) (q (w 0x2d474848fb816a 0x3a3e05a8e8e9d23 0x39c252dc0b514b5 0x2d46254e71816a) (w 0x29f605a8a7c9897 0x35ea5bfc0b516fd 0x2d463b4d7b816a 0x2c4e05a8b1298ef))))))) (q (q (q (q (q (q (w 0x2bc2424c0b51091 0xc541d940b5816a 0xa4e14982068767 0x2bc61c8839f110d) (w 0x3b5e0f982d104a5 0xc6421789f91b89 0x75c0f188b893f3 0x23d63f488f49db3)) (q (w 0x24aa4d9c9b31265 0x1de45034edb801a 0x22ac61588a2940f 0x3b7e16f87169dbb) (w 0x1e92770c41b1029 0x2e0e35f8c711706 0x221a01cc03904ad 0x3b344b74ee3998e))) (q (q (w 0x3400988f09d9b 0x3b9e00988509dcb 0x340098011121d 0x178c2f48ed51dd3) (w 0x1f843ef89ce9dd7 0x2e0e3e38b829ddb 0x11fc777c3f50855 0x10ac23c4ef188fa)) (q (w 0xb941788b1b1de7 0x1a7c7424ef19de2 0x4476d4ef5810a 0xbc42154edb8026) (w 0x296a77bc47908fe 0xcec19f88f30636 0x20d2479c77707f2 0x11f277cc00d0026)))) (q (q (q (w 0xfb477dc42b14b6 0xfb63ed8ef707fa 0x11046f44efd83c6 0x3c0622082869dff) (w 0x1e92781c31b1885 0x447734f0587ae 0xa2c2274ee7801a 0x2052783c3291012)) (q (w 0x229a784c3c707a6 0x7645a54f0b87ba 0x30e60428c389e1b 0x189a787c1bb10b1) (w 0x3a6c0d346278c36 0x37ae2208dea9e23 0x3a443e80f11109 0x2f762208bdc9e27))) (q (q (w 0x30b278ac6eb0f81 0x3aec45c4deb9bd6 0xde44434ebb953a 0x26c7724f17871a) (w 0x1f847784f1991e2 0x2a4c58e8a6c9e37 0x6c442b4a6d887a 0x2a4611c8a909e3b)) (q (w 0x3bdc1f583fb1df5 0x3fc4a243eb8fc2 0xbd41434ef781f2 0x20141024efb85d2) (w 0x78c0ec88ac9e3f 0x217c5f589109e43 0x1de41088d629e47 0x10ec21a82869ac7))))) (q (q (q (q (w 0x3c9629d87ba886b 0x2a4c05a4f2789a6 0x3ca63758a28816b 0x2b6477d86fd0e61) (w 0x1eac3d6851507e2 0x3cae3bb878d0dae 0x21f407e81051119 0x2a4618c8a909e5b)) (q (w 0x27aa797c2d114fd 0xca2798c7d90fba 0x219a1e9c3d303fe 0x78442c4f338642) (w 0x4477c485983b2 0x3b960088ee49df3 0x219a79ac429050d 0xb8c61b4f378632))) (q (q (w 0x3cee1e182869e73 0x2b8434e8a5b04e5 0x10b479a4ae18422 0x3cf656c8b109e6b) (w 0x3cfe56c82bd04d1 0x2e5a7a0c5570c25 0x2c241434b978fd2 0x4047864b09886a)) (q (w 0x18ec0f680349e1b 0x9a414c8a929e87 0x12842724f4586c2 0xce479f4f478ab6) (w 0x3cfe74d81a48673 0x19727a4c4d309cd 0x2c040b44f4b8df2 0xba41394169850e)))) (q (q (q (w 0x1f8c1db4f4d8d3e 0x2c965928286876f 0x2612229c2e308a5 0x12aa7a7c697098a) (w 0x3cae3ec8ef51e56 0x2b644408bd91649 0x1a7413782730576 0x2cfa440c211010a)) (q (w 0x2c7419d4b199632 0xc46f94b258202 0xa1a5ecc63d0c72 0xcfc19d831b0412) (w 0x8ac3254df3963a 0x1b146f04f518dde 0x17942f580129bc3 0x1c4c2978cb89ea7))) (q (q (w 0x14bc3894cb98e2e 0x1c143e14f558e2e 0x3d6616583f29eaf 0x1212616cd2d1859) (w 0x1bfc7464485942a 0x1b4c24f863a9a5b 0x3bee21c8efa9eb7 0x3d762f185e91db5)) (q (w 0x134a7afc5430e2d 0x3d8627484ed0a6a 0x3d8e0d38e9b0f85 0x92a7b2cb810919) (w 0x88c1a84f678576 0x3a1e3488e869ed3 0x3dae2ed85cf14cd 0x1b2a7b6c05702bd)))))) (q (q (q (q (q (w 0x200c40a46cb9082 0x21060dd8ac89007 0x1cd221dc43b06d1 0x7741f54f6f8aba) (w 0x75c5bd847e87d7 0x3dce1168ca89ee3 0xd8418f8b6f0c81 0xbcc173828696df)) (q (w 0x1f541718da69eeb 0x369e20b8ee08fab 0x28be2f683f3145d 0x3b862f185e91dc9) (w 0x3b9630d81fb0c49 0xd9a0f7c1ef0855 0x194c47f4f77858e 0xa742154f79864e))) (q (q (w 0x75c55f8a4f08f2 0xb1c38343ff87fe 0x3dee25584e6957f 0x2a4a7bec6d90855) (w 0x1cb27bfc1f10db2 0x363c37a81f11efa 0x128c10d863c83e3 0x3e06027865e9efb)) (q (w 0x127c53e85530e69 0x18e431b878f1a66 0x245c34089c69f07 0x3e1e1c28dd29f0b) (w 0x9c26cdca031b35 0x1d4c7c14a5b94b6 0x1b443ba86c30f22 0x3e0e3808d9e8f23)))) (q (q (q (w 0x3e264e78679138d 0x277a7c5c7010cb9 0x2ce27c6c91b0d0e 0x1a4c0f84b39861e) (w 0xff42158f8283e3 0x1a643c84f839826 0x27962b289e48f23 0x4c00680111079)) (q (w 0x275c33689d29f1f 0x178c2f48c9c93af 0xa1c5898f8a9f23 0x2b8e24f8ae29627) (w 0xa1a7a7c0711e9d 0x5bc2e44f8b8872 0x37c27c9c74f0e96 0x1bf47474df18dee))) (q (q (w 0x3352203c3f3080e 0x6d445c4cd58cd6 0x3c0621c8f009d1f 0xc0a6e0c68d1b81) (w 0x3e5606280bd057e 0x2eea784c7f31e11 0x76c0614f978a2e 0x3e6e0ec86169f33)) (q (w 0x10ea7cbcf970f55 0x1c045c3443b8482 0x208e37688229f3b 0x10fc0928f1106a5) (w 0x7d60fa83289e23 0x160a591c0ff1645 0xf0c06dc0db0b8a 0x95a576c31f15da))))) (q (q (q (q (w 0x14946d0405b80b6 0x35b618c8d6c9b43 0x3d6a79bc3931e6d 0xe6c59d4f5b8d32) (w 0x34163ec8d049677 0x300a7cfc7dd077d 0x1e145be4c038fc2 0x2a7e1d08a9e96fb)) (q (w 0x44a73dc7e31cf5 0x1a1c59941138f0a 0x3c361d08f0c9667 0x23ca7d0c1e117d5) (w 0x1de47be48f3873a 0x27963f189e49efb 0x1b326f8c6931be1 0x1dc456946cd851e))) (q (q (w 0x380e33a8e0295a7 0x117a341c68314ed 0x1e0c327437b86f6 0x193e3e68e0888bf) (w 0x3b2253bc76d1681 0x1dc41e94b41862e 0x2b861ce8ae087a7 0x3c6a0b4cb1d02d1)) (q (w 0xe747784e09873a 0x2e5e0ee8b969d93 0x3c126bec76d1af9 0x1da459f4ef18eda) (w 0x22061d08880967f 0x101a782c7831ea1 0x1db474c44078fae 0x359e3b68d669d33)))) (q (q (q (w 0x3c0a642c7e11909 0xe444fc4f038632 0x29b61c98a6c93f3 0x37821ffc7db07fd) (w 0x1abc4114de18d5a 0x3c6e3b087a09047 0x2bba115c22b0565 0xe3429942b38cd6)) (q (w 0xcde19b83388a67 0x2e0a19cc66b1dc9 0x1e0c6504b838ec6 0x163c280049943) (w 0x2d02240c3810901 0x77c63b4b418af6 0x359e1f18d6698ef 0xce2115c7830455))) (q (q (w 0x19e45c143398ee2 0x341477084889707 0x3b963ab83689dc3 0x1bec13a8efb0f81) (w 0x134c02880b49df7 0x159461c8c59156a 0x2d668287d9010a 0x2c2251fc699147d)) (q (w 0x3221ac43517a2 0x293a5e8c55b0aa2 0x19c41294c599932 0x116e22d86f28ce3) (w 0x121679584851de9 0x1392379c16b0345 0x3cae0b08c9998fa 0x2d2657c2d1195d)))))))) (q (q (q (q (q (q (q (w 0x220424240b58d3e 0x6f443e44858742 0x1bac4454f518372 0x3d5e2208f569f47) (w 0x1a6439682bd0f81 0x1b0c56c86fd0da2 0x5627d2c7d70f1a 0x1bac22f4fa780e6)) (q (w 0x3eae0e386129f53 0x3eb645980f11259 0x110a7d7c0f11179 0x35466a88c75076a) (w 0x31ae0f1839f18d5 0x289c48c86691235 0x220c33a88989f63 0x19b433a89209f67))) (q (q (w 0x295e52b89c89f6b 0x31d27dbc1cd1bb9 0x4046f94fb9876a 0x225c33488989be7) (w 0x3ef600988d09f77 0x12163f18fb70909 0x1eba4ebcc4f13ad 0x2c4a627c7530e9a)) (q (w 0x2a4c1b0875b063e 0x1f4c4e74b138476 0x19b449b4fb78fa2 0x19b44cf4fbf927a) (w 0x7ec7bc4fc1934a 0x3f0e2ac860e9ef3 0xa1a515cf831455 0x1a0447f4fc58482)))) (q (q (q (w 0x67c62580bc91ff 0x2ac0d3419f82d6 0x178c2f48dfa9f8f 0x9e613c84269f93) (w 0x1892213c2bd050d 0x17b445a4fcb8d9a 0x12442468a429f9b 0x2440e3819e9487)) (q (w 0xf341ef8814833f 0x3f3e1ea887c87bf 0xcb27e8c3110655 0x158c6fd432d8ee2) (w 0x101e2038a8c8ee3 0x168c7e9c5a91121 0xb7c171885e9fab 0xe6c08f8f329faf))) (q (q (w 0x3f6662288709e67 0x427edc3d512b9 0x327a7eec5130a6e 0x3cd445841198232) (w 0x38c07787f29163 0x1dd46e04c9f87be 0x3f861878c629fbf 0xd42077c0ef15a5)) (q (w 0xdcc569c30f0452 0x3f961b98a109fc7 0x21261fe842b1091 0x3f9e4a083d51155) (w 0x110a7f4c36f1ba5 0x3a427f5c27b04fa 0x318a7f6c78d0882 0x356e18783391ab6))))) (q (q (q (q (w 0x8a419c870d0565 0xce62198e1c8567 0x1832386c0e712b9 0xe344934fef8ac2) (w 0x78c5024ff1870e 0x3a0e7418fc0940b 0x1832559cab31111 0x2a4c60e4fc18aa2)) (q (w 0x1ebc14d82a71fe7 0xa6e6828fc90f1a 0x28aa7fac5611bf5 0x3bf2515cd2d1f92) (w 0x8a40634efd8746 0x1c741cf8fd2818f 0x26c41be80c7125e 0x244c4d68681187a))) (q (q (w 0x1f1461d81f1135e 0x168c4fa41f18b46 0xace7f482b293eb 0x7c47f4cd0b1291) (w 0xbb460941f18b46 0x1f140f8879113ca 0x395a0f8c9f51876 0x34b47e987919f92)) (q (w 0x244c4fa82b3135e 0xace2d181f1136a 0xacc4978c6b1fa5 0x168c4d689f50f8a) (w 0xacc6e189488567 0x1e42159c5a30f8a 0x335a3c8c1e31b02 0x1e44448810f1e2a)))) (q (q (q (w 0x7bc51589af0452 0x244c61d87c50d0e 0x7c44da89f51cd2 0x1e1415987750b46) (w 0x37e2087c5a31fd2 0x26d461d8d051f92 0x27d408789610fa2 0x2a4a087c5a30f8a)) (q (w 0x1bec7e441f195f6 0x159434c872b0567 0x1f444da8a210912 0x1e4631087c50f32) (w 0x2ad43c68a5d0f7d 0x23524f2c69f0aca 0x37e44fa4a2192fa 0x2882515c7c51876))) (q (q (w 0x1a7c5158fc91df6 0x27d408789e512c2 0x27962d187c51876 0x16a4448839b0169) (w 0x168c2c889e51292 0x2d60878c3b13ea 0x299414d84851fa5 0x1f142c880b5125e)) (q (w 0x168c08789f51876 0x258477e8fd2816b 0x27d405a89b50fa2 0x3e2a05ac5a3021e) (w 0xa1a087ce1d1dfe 0x90c1b0429b85de 0x121615c827885df 0x115c22882db1b4d)))))) (q (q (q (q (q (w 0x1bb42598a2893cb 0x288659989e293eb 0x13b2515cbf30e25 0x18743534ab58d1e) (w 0x18fa599c63f0c76 0x1cc41e4c138eb2 0x27364e6892c907b 0x39ca6e1c0e312b9)) (q (w 0xf5422845558aaa 0x145c28986369ce7 0x2264336889e9df7 0x25a433489669dff) (w 0x3fa6006848e9f17 0x3fde4b7866d12d1 0x296e52d84290ae5 0x398e3ec8fed1cc5))) (q (q (w 0xda27f6c745055d 0xf547584ff9826a 0x154c2ae800c9d63 0xe340da8e729ff7) (w 0x3ffe0ed8bea9ffb 0x3ad27fcc2431ff1 0x318a75ac23b0726 0x1c1a800c32d193e)) (q (w 0xb1c32c90038a76 0x1f043aa8ee50b3e 0x2d0c13450058f7e 0x2441078b2505ce) (w 0xb9e1d0807f03aa 0x165a5a1c12d1499 0x40265e190078eaa 0x83c1c98f450675)))) (q (q (q (w 0x26c2805c3190476 0x1304614500d8b66 0x26c42d789a1201f 0x254c4ed900d1136) (w 0x1dec32849db937e 0x1ac43578aa30446 0x19460968c29095a 0x2a24647c675191d)) (q (w 0x1abc61484ad0ca2 0x226a328c9530d62 0x276c4df8651201a 0x1f434f83448ca3) (w 0x24e46be896a8d63 0x276e37b8c1692a7 0x122a544c74f0b2d 0x17dc3014c179a9e))) (q (q (w 0x180e1128cda8bef 0xda266dc6bd1af9 0x19f4389500d825a 0x1f646ab467d8d7e) (w 0xee40bf8170a023 0xd2809c19b01ae 0x9f415482a302fa 0x1b9426c84df091a)) (q (w 0x1ec43ba85971c8a 0x35c0cd90130f5e 0x137e2dc889089b3 0x1f4422b5015932e) (w 0x224c4e1838d05c6 0x39fc4b1886f202f 0x6a40e68fd50aca 0x66c1e2860d03a2))))) (q (q (q (q (w 0x178c3d7861103a6 0x39fc6e650198f1e 0x178c308819b2032 0x406473185c8a033) (w 0x405a731c5e30f1e 0x24c46e683d50aca 0x16644b188b710de 0x1d3c3bb85c90336)) (q (w 0x7340e88fd51cc6 0x18343c781c703a6 0x66e2f186110352 0xb8c3e886790e2d) (w 0x39fa731c9bb1386 0x1ec435e8e6309b2 0x2eec3a785c902fe 0x1e3c2d1854309f2))) (q (q (w 0x5fc55290169cc7 0x398c3ba87af078a 0x15942d181a90f1e 0x1114306856703ce) (w 0x398e0cd85e30c22 0x15f455284d90b31 0x18342b2878f09f2 0x115a26cc5e30c22)) (q (w 0x55427450179cd2 0x18bc3168bdb09a6 0x1d7c204861d0c56 0x1ebc3d58f971906) (w 0x18ae3c784f909fe 0x168c3bb8c371261 0x3c315462d8fa2 0x10240be8171063a)))) (q (q (q (w 0x13e43d78c830772 0x178c31685c50f1e 0x76445b84450352 0x18ae2b285a31386) (w 0x3ee42048881202d 0x3e5c64183c50813 0x18ac2e4874f0f5e 0x13644e182e30fa2)) (q (w 0x13e42228e6303b2 0x66c30881a90f1e 0x178c30685650b46 0x17fc26c8a988c57) (w 0x31d226cc5e30c22 0x16cc449462d88ba 0x221a440c5a30c5f 0x249254cc38706e6))) (q (q (w 0x398e54c888506fe 0x22047dccc491aad 0x168c27f862b09b2 0x13662f1860d0aca) (w 0x159c26c8fb910dd 0x178c30684ff0aca 0x391426744d98b46 0x15f47088e068c57)) (q (w 0x183430881e10ada 0x13e42f1878f09fe 0x3ee626c8dcd09b2 0x4f42678d0f050d) (w 0x1c8c73f85971c8a 0x5fc62787b10db2 0x13fc2be8aa502de 0x5b40cd860d0c22))))))) (q (q (q (q (q (q (w 0x223a0b6c5e30f1e 0x1972687c5b30b5e 0x1c8c38d847706b6 0x313c3d884290e4a) (w 0x35c809813d02e2 0x2a947038e7f1c8a 0x66c30684ff0afa 0x10a62f1861103ba)) (q (w 0x136626c8fb91a1d 0x1b942b5842903cd 0x1ebc3d8827d0eea 0x39fc06b901302e2) (w 0x1834308878f09f2 0x10a6552819b0bc6 0x10a40ed816d0ad9 0x183430884f909fe))) (q (q (w 0x38442b6416d8bc6 0x15f40b681e11c0e 0x18343c784f909fe 0x5b66e685e30c22) (w 0x115a0bec3b902f9 0x11ac4b082e30f22 0xf1443681a906d6 0xb8c3c890168853)) (q (w 0x6a40f389610f52 0x33b44a4472390da 0x39c2d4895d1352 0x29c472b8891125e) (w 0x22d40b884290e46 0x404c1dc817f02fa 0x26d40cd86110b92 0x15947cb84d90ace)))) (q (q (q (w 0x1ebc1e2860d02da 0x79a0bec78f0bc6 0x3fc456444298c5a 0x10a40ee8a7b12c2) (w 0xf1443681a91122 0xb8c2044429816a 0x10a472b81d9152e 0x5f42be89a9016a)) (q (w 0x1ebc7cb8c83078a 0x6a42ff878f09f2 0x26d40cd886d0c22 0x18340b685650ace) (w 0x2a5a0bec4d90bc6 0x26a405a84291e72 0x404c0bf8e7f116a 0x66c30881a90bfe))) (q (q (w 0x172453289b510da 0x5f42b2878f0e9e 0x178c306816d0ace 0x1f4461b417f89b2) (w 0x76454b88b505c6 0x21b430881a90bfe 0x5f42b28a65136a 0x178c306816d0ace)) (q (w 0x39fc4d4440989b2 0x5c60b885a901ae 0x7744b082e31da5 0x9f4204889102e2) (w 0x5fc3d886bd0dca 0x1d3c3ba85c9189a 0x159c43689b502fa 0x66c26c816d0aca))))) (q (q (q (q (w 0x13e4308860d0a86 0x3a420b6c5e30f1e 0x6bc42d41718e9e 0x14c1b4417d8376) (w 0x66e1fe87b082ff 0x168c49844098db2 0x20fa26cc92f0853 0x23fc4dd462d8b46)) (q (w 0x33b46a7848e8dcb 0x154425d8c9b1aba 0x18747e286628e47 0x34542d18dfa8e4b) (w 0x42404481608f1f 0x165c3ac86628f23 0x29c63ac859694cb 0x3430a85371d19))) (q (q (w 0x27c409581210f22 0x17b42f481e30fce 0x4426747918bc6 0x341c38349f18a6a) (w 0x10c422c85370e9e 0x31d474685970856 0x1f9c30a89f10fce 0x1e442f185e903c6)) (q (w 0x1234247859688b3 0x44009800d0f23 0x34b42f185e914f7 0x1f9c0f1861108b2) (w 0x44009879088b3 0x178c2f485591896 0x1f9c0f186149593 0x395c5648458989f)))) (q (q (q (w 0xe7c4ba4459989e 0x1f9c0f1845918d6 0x25d6078895c88b3 0x165a22ccefd08b1) (w 0x4c008848f1a1a 0x11645cc8d81001a 0x11663f381e302da 0x1e921ecc73907b1)) (q (w 0x196a39bc7a30e6e 0x1c3239cc6ff098e 0x1afc404470d87c6 0x32cc40847a38d8e) (w 0x32044f14809999e 0x216c08e88689593 0x20f2627c08100f6 0x313c469886b023a))) (q (q (w 0x20f60b0815b1b6e 0x313e72f80531bc9 0x33220fac3e103e9 0x2aa47c74c6b86f2) (w 0x1d742cb4aa982da 0x320e20a88769903 0x1e2e3c587891bc1 0x33260ee8b7b08f1)) (q (w 0x7cc3a18cdb0c75 0x333e1eb83270656 0x9bc59d80791485 0x290e799839b0476) (w 0x399259dc5a31355 0x305a66dc7610706 0x130452f84e304fe 0x20941d9880c982f)))))) (q (q (q (q (q (w 0x335414782528767 0x3243fa428f83ee 0x380c1a5834d0076 0xdf43bf822b055e) (w 0x1f3422740c98452 0x1b447ef422b87ae 0x20362b18b028feb 0x19f2412c5630c1d)) (q (w 0x1b7431f467d85be 0x1e343eb86c29a0f 0x395e2f58e5c9c0f 0xc3c07280f309f5) (w 0x14f429f8e1689f7 0x21741d24e17834e 0x1f640b6485d82b6 0x1ade07286b69cbb))) (q (q (w 0x1674164853d0341 0x3996267859e8343 0x133a769c5ab107d 0x17043dd4efd8a6a) (w 0x3e3e3f086149e73 0x35be3258d6f0c91 0x3bf47cbc1d30c29 0x3ee62cc8597027a)) (q (w 0x24027e2c1390541 0x1f1c24ac6bf092a 0x14ec21787c09fbf 0x3ee63f084cf1f72) (w 0x62221ac1390869 0x18b468a4ff1812a 0x13dc27e862d8f22 0x1d0c78d44fd8a06)))) (q (q (q (w 0x9ec218840e8a07 0x8e41345013876a 0x11d456a50178726 0xf943cf447589c6) (w 0x40c03c900aa033 0x3cdc799812910aa 0x26a42ee8b829e67 0x30e43ee8f269707)) (q (w 0x26645c189c313ee 0x8cc59288b70b5e 0xd044e28f450e96 0x1e412f89a90676) (w 0xc641b58009041e 0x24c47998d6b1376 0x224c1bc894b0706 0x215212fc309071a))) (q (q (w 0x2a425c1c0fb0206 0x40c12f4a918252 0xe0c498838d1126 0x47c094885484bf) (w 0x2e860808ba09873 0x1ea4799c5af1331 0x215461c89a901f6 0x252c4988a9104be)) (q (w 0xc241bc83831126 0x215212fc36b071a 0x2152805c07300ce 0x334a80dc06d00f2) (w 0x318a157c61b055e 0x6fc5a64b2f965e 0xb740d88456969b 0x276e26389da99a7))))) (q (q (q (q (w 0x19c2175c2eb16f5 0xb7c115467185be 0x407e3a18b64a03b 0xa1a4eac76d13a9) (w 0x2902605cc0b063e 0x14ec2ce502181ce 0x3e067c08d4ca047 0x622812c3a10f51)) (q (w 0xc9a813c0cf01ae 0x5e2814c0e707c6 0xf3c30145c38b86 0x2b6c0fa80e101d6) (w 0xdfc3b083511482 0x1b1c39b502b861e 0xc3c66d43e587ca 0x40b6345806299b7))) (q (q (w 0x62e0c5840b0325 0x15c1288e7d02b1 0x102e0db845684a3 0xe64757502f87ba) (w 0xbc069848c9d5f 0x1ec55a84d281a7 0x6c471d4ab58012 0x40ce3ee8ce0a063)) (q (w 0x166a7b7c6db1edd 0x12ec00650358242 0x156476d4d0d9a1a 0x17ac70950378ac6) (w 0x3fc0ac4e1389f2 0xb3616680b2a073 0x1ef281dc7cd0e6d 0x4844954b7196e2)))) (q (q (q (w 0xb2c143503d8256 0x41060ce8614a07f 0x410e2ab85611db5 0x179471885eb1db5) (w 0x40fa718c1db0c22 0xed439a8733054e 0x41160308e02a07f 0x78c823c5b31109)) (q (w 0x412e5bd847aa093 0x1852826c3150c05 0x31947b84bcd979a 0x1be45834c6583ae) (w 0x2ed21fdcb7b07f6 0x3e3a175cb9505d6 0x1be62228933152a 0x24ca583c5af1259))) (q (q (w 0x15746ca4b958b56 0x36563698ed0976b 0x3dc65b98d21099d 0xb32827c1390b3d) (w 0x411c49742cd8a7e 0x414e2d5892ea0a3 0x16bc49750559266 0x313c2665057925a)) (q (w 0x312476d50599cbe 0x24c45ca905b8aa2 0x417628a892f0b46 0x415a82fcc291249) (w 0x1f7c708505da0ba 0x418e6288c46a0c3 0x154476d85c11c99 0x24bc2d7892d1bba))))))))) (q (q (q (q (q (q (q (q (w 0x414c49986050c0e 0x1f0a2e0d05d0a2a 0x282c2cb4f3f9e7e 0x114e2298860a0bb) (w 0x419629b853520b9 0x2a0a6c4c41d1b11 0x2a0e3e8836b18fe 0xd8c0f0841508a5)) (q (w 0x1d7403d8a8302be 0x33b46cc812d09fa 0x1f440d59063124a 0x24c426183dd02f6) (w 0x3dd415544538b46 0xb241438029005e 0x10e442e8d85074a 0x34345d4844102ee))) (q (q (w 0x15f42478f631e22 0x284c09387550afe 0x1c2422988c9039a 0x11143cc817b081a) (w 0x168c49884c30976 0x2324831905e8593 0x1f44164843988c6 0x2e542d1893102f6)) (q (w 0x130421c42c9a08e 0x411c2d189310592 0xb2658387d102f6 0x31d201fc03f1ae5) (w 0x16cc49741ef83de 0x24cc22c90508873 0x249c229c4d920a6 0x2a0e3ed81ee9263)))) (q (q (q (w 0xd763ae835d0b3d 0x13925cac4ad0c91 0x159c7214d7380de 0x21843ec8e309b0b) (w 0x6ac0d889331152 0x33d4274505f8366 0x241c34b826d20cf 0x417c22a82d105be)) (q (w 0x1ec20e834b0446 0x4ac4928c3f1192 0x4b40938a5f207a 0x1f4426c84c120a2) (w 0xc5c65450698216 0xd2c1a7822d062a 0x417c22a82db05aa 0x30fc4648017083a))) (q (q (w 0x4b4093903d124a 0x1f4426c89391252 0x41a449b877b0216 0x1ec6d44315a0a2) (w 0x3d7416581709253 0x21dc3ec8a1b0b32 0x136482989331d1a 0x2d3a0b8c3150f1a)) (q (w 0x5c44984315825a 0x128404d852682e3 0x15947ae860c9263 0x5c449e89331d9e) (w 0x5c449e89331a0a 0x1bec65f4171a0a6 0x276e34689da9273 0x3d7472e90430c19))))) (q (q (q (q (w 0x71421a4c3f8fae 0x18542e08610886b 0x32a63ef87348b83 0x32fe190813306c9) (w 0x22a26d4cd0d09c9 0x1702767c7cb20c6 0xa443144f5d8fc2 0x18a63c98e4c8523)) (q (w 0x28b2423c7df108d 0x1e343df8e910596 0x410e0ed860ea07b 0x146628c85230c1d) (w 0x76400580ff1c25 0x5b47f78dfaa0bf 0x26ac4da89391f92 0x1f2c3e987d1136e))) (q (q (w 0x1a5c6a550698f8a 0x20fa835c0850982 0x41b60678023008a 0x419e52f84c120cd) (w 0x1e9439f803f0f45 0x19b44ae80e30f42 0xdcc187877f0ec2 0x47c41f47a587c6)) (q (w 0xa64213506f8252 0x15fc09e4427876a 0x7d2838c5970b3a 0x41ce3b681810e86) (w 0x1d7425684e11a01 0x138609c85990b3a 0x340620f84190fe1 0x1e5a83ac4c517dd)))) (q (q (q (w 0x2a4c57647978b02 0x41e61658368a0ef 0x41da83dc241170e 0xc6430e8369076a) (w 0x15fc3aa827d0ef2 0xd5c19f507781b2 0x4a83ec319076a 0x147425486e71be2)) (q (w 0xfc419a863d0c72 0x1de430e8aed13fa 0x15fc3aa827d0016 0x41da2c0c58101b2) (w 0x1de406a858120fa 0x1de430e8319174e 0x25822c0c27d0502 0x1e4c0094aed9af2))) (q (q (w 0x3545ec875f1bea 0x18e428e82a70686 0x90414382170c7a 0x16043bc83190c3a) (w 0xda43dc875e974f 0x1de418c80cf01aa 0x35630e8ba70cba 0x85c31c82a70685)) (q (w 0x3e7414347b98ef2 0x18742c080d50f72 0x160c5fd40d58632 0x1b5427f8343050e) (w 0x3df431c84cd17b2 0x16063bc80090436 0xd0c37383f1050d 0x18e45ec84a50f72)))))) (q (q (q (q (q (w 0x86c7be85810c7a 0x196c5c38243091a 0x1de418c861d0cba 0x2b6479d458181aa) (w 0x1e343808a9301b6 0xc6430e85071642 0x12a2283c5810ef2 0x18e410d8cf520ea)) (q (w 0x160c27c86e715aa 0xc6430e8b010ebe 0x1bd428380d50ef2 0x41d424545078b02) (w 0x1ee431e803117b2 0x1de418c861d042e 0x141e283858381aa 0x1442468f7d0999))) (q (q (w 0x904381907b0cbe 0x35418c861d0a0e 0x1de46de44cd8b02 0x16062658bee8a0f) (w 0x341f886f70dcd 0x33d425283430c72 0x1de430e848b0062 0x18f410d87908def)) (q (w 0x160c1438b0d0dee 0xc6432f865b0482 0x13342c080d50ef2 0x1e9c37346f78c3a) (w 0xa1c3af82411e96 0xd0c0068b0d0afa 0x18f431c8bd9094a 0xc642c1848d0436)))) (q (q (q (w 0x18742c080d50ef2 0x133437b84c70982 0x13362d789a481ab 0x160606a868d0d1e) (w 0x341a2c1c57d15e5 0x26d237bc00d094a 0x160606a868d0b02 0x1bde3bc821b0ded)) (q (w 0x343a3d3c5631f31 0x18fa3dcc0d50d1e 0x2b563bc821b094a 0x35b41ca8cbf0f21) (w 0x2bcc3dc901495e7 0x35432b868f0996 0x3543478dcc8997 0x16e44cc44cb8996))) (q (q (w 0x1ee62d189c28caf 0x90483c4af3936a 0x132c18c82870e4a 0x1c965f487249643) (w 0x32f458f83e91636 0x132c3bc83190722 0x2e9e3ca8be0970f 0x1c4a5f0c1ab18fd)) (q (w 0x2fbe441889f05be 0x3cd458d8217190d 0xc244444bfb8ef2 0x32f60d788a2990f) (w 0x25ba683c129156d 0x2fea613cdb3184e 0xc641c882ef17d2 0x132c30e82430cc6))))) (q (q (q (q (w 0x270c3e889628487 0x21dc3808e9085df 0x25946968e8d1f22 0x1e343e287d10f9e) (w 0x34b4775903c9af3 0x190c6bc896f1f6e 0x33c4584d798f8a 0x90c10d821709fa)) (q (w 0x35e41c88cd919ce 0x22c606a868d0ef2 0xe444fe8bed17f5 0x2c6c1fa872499b3) (w 0x33c27e8c6907d2 0xe445c3824319b2 0x90e26587790632 0x35434688b1184d))) (q (q (w 0x341c27e47258486 0x22c618c8d6d072a 0x94c1118a9306d1 0x199418c81f3042e) (w 0x10045904b8781aa 0x2e1c1f7c34307de 0x32b2590c7790632 0x86c0d78343078a)) (q (w 0x4ec09c84fd11a6 0x223c5a888b31642 0x1c943bc83191162 0x266416f86910612) (w 0x2dd406a85a30d1e 0x1a3c2d78999134e 0x3542d185810996 0xc6458f8c349643)))) (q (q (q (w 0x1a3c5908b46970f 0x137a590c0d50d22 0x35434789971162 0x339e0998dcc99b3) (w 0x336606a868f19b2 0x18c45a81f307dd 0x2e1c1ca889116a2 0x265c4db82df19b2)) (q (w 0x1de418c8b211226 0x1604392868f0cca 0x18e06a86910612 0x22c21f7cd0f2029) (w 0x1a3c1f7458181f6 0x18e031858101aa 0x1a3c2c0c5af12bd 0x90e12180d512c2))) (q (q (w 0x1c9607e810509f9 0x32b2031c0630485 0xd6c79e42438712 0x295414343898482) (w 0xd640b9863f0dbe 0xd0c19e87250062 0xe24331870315b2 0x4e427e821b0dee)) (q (w 0xc6430e85830276 0x373403184cb0ef2 0x1a3c67380d50d1e 0x2fe4432406381aa) (w 0x18c2ce8dcc8713 0x18e06a868f0996 0x35643881b111b1 0x2a1a10ec21d0a4d))))))) (q (q (q (q (q (q (w 0xb7481744cb863e 0x66e371819a8a4f 0x1b4476888330fe9 0x1bde0ed8af48dbf) (w 0x1c0e3ba87d92079 0x38f43e147f58bda 0x3e32419c7870e7e 0x1f7c19c48659f6a)) (q (w 0x22c60968c388673 0x2c8a52ac27d18ed 0x1dd45714a8783aa 0x2bd60e88fc695c7) (w 0x2de2590c1e31f1d 0x7445f54b238f26 0x2ed634c8bb497d7 0x2fea5fcc57f2069))) (q (q (w 0x1dac5734bfb885a 0x4663c2811895cf 0x27d24c5c3811315 0x15643b849f58f02) (w 0x7d63b681f48ee3 0x40fa61cc00b1c25 0xe3c8164c77884e 0x339e0948eae99b3)) (q (w 0x41ca6bcc55b20b5 0x1d4c5d34db38702 0x36f63c18fe2974f 0x3f7a147c66b051d) (w 0x1e0c66b4df18cf2 0x2aa63f18aa899af 0x2cba635c41b18d5 0x1f2c8314b2f8ed2)))) (q (q (q (w 0xfe3c1803e9c27 0x31a6adc36f1ab5 0x354420640c78cd6 0x20266588808881b) (w 0x13ea268cfb909a1 0x1db43d144fb83d6 0x2f415f80b28f47 0x159481942bf818a)) (q (w 0x248c34389ea9963 0x7b468f818a9aa3 0x1b4c10e8f5a8317 0x347e0f18ddc843b) (w 0x1ab44a94e918fd2 0x365624f8d9492a7 0x3abe3ee87931c21 0x15ca768c5e51f55))) (q (q (w 0x9d472d45739526 0x3cee0d884549dd7 0x248a16cc3db05b1 0x2bfa79ec9d90d02) (w 0x363c8194ab19562 0x2c0415d865c95ff 0x1f847204f8d8ea6 0x3e4600684fc9c83)) (q (w 0x248a7ccc16b02ce 0x2f7a7d5c9a70d16 0x1f745554bdf84f6 0x123c75588f09f6b) (w 0x2ab44e448f1891a 0x16f43d04aad938e 0x2a2481e45bd8f12 0x4cc7324eab8fb2))))) (q (q (q (q (w 0x3cd41b04fb9801e 0x3c0454f358722 0x332c129408b8016 0x3f7e2d7899a9997) (w 0x28763b683e31439 0x3f8e34784a30c79 0x25127c3cf871acd 0xd3a80ac1210256)) (q (w 0x291a1d8c3b1075e 0x1d22523c61d0d1e 0x6dc71d502d8206 0x57c0248d349c77) (w 0x49c23181cd1752 0x35062b58d409a6b 0x40d64de85a3135d 0x39542cb855b099d))) (q (q (w 0x40fe3aa84f50c1a 0x13d430685612021 0x4194306505b8bda 0x17b40b6905b1dd2) (w 0x359a774c7d9206a 0x419430a505b8f96 0x184428a8614a0c7 0x18ae3158a88a0e7)) (q (w 0x2632727c30f1c9d 0x1c04580507783b2 0x40e603d9038a0f3 0x41ee271851b090d) (w 0x282283ec7571475 0x41fe3bd86750452 0x1722840ce571a19 0x1ef22e4c16b0bca)))) (q (q (q (w 0xeec18387270e3e 0x9a414c8427081e 0x83c19d8bdf153e 0xde475084450206) (w 0x1c9e4b88959083a 0x10741bc844d0675 0x1eec7d189e0889b 0x27ac3ee867b1c22)) (q (w 0x113410d89d9188a 0x1074393892305ba 0x2714096895906f2 0x21ec0d4810b0b46) (w 0x25c40e688e503c2 0x40c0b081d903c6 0xd1603e8344889b 0x1c9e08180fb10a1))) (q (q (w 0x3cfa54fc21304e5 0x2772750c79302d6 0x3a7418249dd80f6 0x11f423c829916e2) (w 0x1e4c3df4e9d885e 0x3e8e34984d29e7f 0x1d9c56d8c9f1481 0x1f7c6704c9f86e6)) (q (w 0x168c67589c499c3 0x18747d58d51136e 0x3cf4491867513c2 0x27142d189b69aa3) (w 0x4ac09088509e7b 0x40c07d8f649f57 0x16ac4db50838632 0x421e0d48456a10b)))))) (q (q (q (q (q (w 0x11441d8828d1921 0x1dfc0d9845518d6 0xb34532428d883a 0xafc5a289e10976) (w 0x159c04882230452 0x248c818887b0696 0xa344e88f0d03b2 0x42c19289e702f6)) (q (w 0x10747d5807b0256 0x168c4e2812711ca 0xc5c301428d936e 0xb5c1e4834b069e) (w 0x264c4f38923188e 0xb5e0d5841d0efe 0x11341d8d08513a1 0x230c16b83a10793))) (q (q (w 0x239400b807b051a 0x271408581271f56 0x2142146c9b70b46 0x27147d580fb14a2) (w 0xb5e08189b70b46 0xe8481283c91f55 0x2144db85a3138a 0x1d2c69b42d785ae)) (q (w 0x264e3a78e928793 0xb5c4d385af136d 0x31ae2d789a685af 0xd9269bc12b1d11) (w 0x2eac4284e898632 0x27141cf8d451a6e 0x3a02428c9b70b46 0x1c9c0ac4e938242)))) (q (q (q (w 0x271474989dd14a2 0x309a393c9b70b46 0x25624eec7c51bba 0x1c9c4ee812d051a) (w 0xb5c734885112e2 0x26dc2d189c50762 0x1132146c9b718d6 0x168c4e28fab0296)) (q (w 0x2782226c28d136e 0x3cc47088a0b1f52 0x1d542568c4513d6 0x7842cc859d10f6) (w 0xa346a883090352 0x168c4e282d71246 0x25c4472841d136e 0xc2620e903085af))) (q (q (w 0x1136146814d0899 0x42144e881cd05ae 0x420c5c342d7851a 0x1d3c16b89591b72) (w 0x274422685990b3a 0x168c4e28143210a 0x78c1d842d7936e 0x13aa146c28d05ae)) (q (w 0x19a467142d7897e 0x7cc6ed43b18ec6 0x26f2226c6bf0682 0x8ec52d44bf80c6) (w 0x1d8e2b28fb48e4f 0xaa615485250dd1 0x1142428c1cd0b81 0x128420a8ef51cd2))))) (q (q (q (q (w 0x1d5447885f50f7e 0x4b46cc8d5d1cfe 0x31443e58e13124a 0x5c42b2893f0c1a) (w 0x6a474988511192 0x1f742e081d91152 0x34845eb8eda93bb 0x3b6c2678b7294b7)) (q (w 0x249c54a8f5c99c7 0x40ba6dcc9331aa3 0x2c1a709c7cd05c6 0x415a77ac93f02e2) (w 0x203c6364f0d82e2 0x35262628d489e63 0xa6a7d4cbe91b89 0x1d2c3dd429b85f6))) (q (q (w 0x18ae3a7862a9f57 0x158c2ac8d2119c5 0x1f46a14ce3a06e 0x130c0408ea4a04b) (w 0x30a2817c59d1d4b 0x8345215037898e 0x9c69c4a438d22 0xbcc14e84dd010e)) (q (w 0x834521826b1d0e 0x388434880511626 0x1f8459140878476 0x290e5e0859e89bb) (w 0x2c1a589c939187d 0x2ac24eed04713ba 0x41525e0c4ad1e52 0x4202214c42913ba)))) (q (q (q (w 0x4b461481d91cfe 0x16bc4998885125a 0xb2445485ab0b66 0x3bd421484d9127a) (w 0x24b607f8fa68853 0x2a7a214c429125d 0xbac74e49dd80fa 0x1a9a175c7e107d6)) (q (w 0xfae31b863f0426 0x414c49990491eb9 0x10a64978429124e 0x33823f8c41b0fe1) (w 0x361a499c2fd0d2a 0x1f742e04a9f8dc6 0x2c4c49f4c3fa0aa 0x7340ec88c91d9e))) (q (q (w 0x41542148925187e 0x29c46744b13924e 0x2c4e589905099d3 0x30fa69cc10d1191) (w 0x111421c8885152a 0x2c4e82a85ff1626 0x249473183791aa1 0x30fe82a85ff0852)) (q (w 0x354620e81b11889 0x317e4938c5f1191 0x170446481d91d9d 0x10a44928db910a2) (w 0x415a710d0550bfe 0x35e626c90551af2 0x136482a856719c5 0x241c106863e99c7)))))))) (q (q (q (q (q (q (q (w 0x3d8c11485131e02 0x1d3c3ac8a091db6 0x12b429a8e7f0eaa 0x118c0938a13126a) (w 0x1c5c46486bd0d7e 0x338c43082e31aa2 0x17fc6dc8e210c16 0x24dc2a184d920aa)) (q (w 0x24943bf8d791f7e 0x2c4c49e87c70852 0x18a229ad051187e 0x317c454462989fe) (w 0x18547188e4303ca 0x14d482a8429124a 0x24f416488a8920f 0x129a49ac92f1626))) (q (q (w 0x1b9c01a87590c72 0x9942cb8a891a9e 0x14f41d282f304c2 0x2445a28161018a) (w 0x3b6c495807301fe 0x24d42f585e514b6 0x10a474981e10c1e 0x1e6426c90551626)) (q (w 0x241c3f09051124e 0x250a130c53520aa 0x1152132d0550a6a 0x354446444a7883a) (w 0x39044938265120f 0x415461f8429124a 0x218429a8b13127a 0x1f84306426584c2)))) (q (q (q (w 0x24de29a90551257 0x249c1718c510815 0x30fc13288a9126e 0x2184589893d0f8e) (w 0x118c483426584c2 0x24d42f585e51a1a 0x2c4c49e8429124a 0x9941308861187e)) (q (w 0x221482b84d920aa 0x1be482842618872 0x17fc29a8261124e 0x114c49f4261a0aa) (w 0x3544430426584c2 0x21442e088c903c2 0x9944938439110a 0x30fc49e8429124a))) (q (q (w 0x98449f8b130fb2 0x34e44424261a0aa 0x24940ec81c704cb 0x1672205d0550852) (w 0x415c21cce7f2102 0x42c26c90550816 0xb24493440b84c2 0x24f40b8893f1eba)) (q (w 0x22a482a892f1626 0x5c64978b070816 0x249c54a81d304c9 0x41542ff8429124a) (w 0x3c34164893e84cb 0x2c4c49e817104ca 0x102c4548261125e 0x2eb43bd84be82e3))))) (q (q (q (q (w 0x9963f18aa084c3 0x9da164c2251995 0x1c7c70c4277873e 0x10bc1cc847d180e) (w 0x10a64ae894a8817 0x37344fb87c51bb9 0x39746c0878e88a7 0x1f1c4e284bf9732)) (q (w 0x37344fb84531386 0x37746e644538f8a 0x14d62d989a889b3 0x155c3e084270e61) (w 0x178c2f48d150df6 0x1e341db86d10d86 0x9de13b8170876f 0x3c42e0c3e312b9))) (q (q (w 0x3d6c76b8bb48d87 0x1be658d81708da3 0x26a422981e30c5d 0x1a4c57f445393ee) (w 0x17a468a471f8aca 0x158468a48518bc6 0x34144288e5d0c1a 0x1f1417787d31372)) (q (w 0x114c4b187cb138a 0x21861fc817085df 0x141e30e868d0a0d 0x247a2eac5d5136d) (w 0x130467448858dea 0x23263f18aa69153 0x241e3a78395170d 0x20b21ddc3bb050d)))) (q (q (q (w 0x1e42416ca6705aa 0x2dd42728d5d00ee 0x219a48fc4c10ace 0x19ec0b84087810e) (w 0x24962d789608cf7 0x48a493c3172099 0x47427e412380de 0x3604429411d8246)) (q (w 0xfee23483fa8247 0x26d2234c2c30495 0x4346de492f8b66 0x24d609b84fc821b) (w 0x40aa49bc5a31369 0x26d249ec77f03f6 0x35cc27e493f8b56 0x3dca4a1ca5f0982))) (q (q (w 0x1dfc5078351056a 0x13f215ac30f06e6 0x283e81c815900de 0x3bb42ad862910a5) (w 0x130425d89cf1642 0x2dcc4e1485395e6 0x48a52dc9b50b46 0x78c7768b210ab6)) (q (w 0x273c44f885314b6 0x48e4d2892f127e 0x362c5d58d3709f9 0x24be6db84fc90a7) (w 0x214a49fc5b3113d 0x214a52dc39f0396 0x2c041e14a95873e 0x1ea2550c2870856)))))) (q (q (q (q (q (w 0xcea553c0fb0242 0xfe465a8a3118e6 0x5c418c831487f3 0x2bce0428ae0862b) (w 0x28741f185d90a05 0x297c2bf8b888a07 0x26245d484fd0642 0x140a2ecc12d1a6e)) (q (w 0xe440b84503870e 0xc4e189895a9313 0x256e09d813309f9 0x1c9e1cb86970e4d) (w 0x277481283450dd1 0xd1617e869f1bae 0x15943f4836b1cd2 0x39dc1cb834493bb))) (q (q (w 0x1ba21a2c5650fd2 0x13046a74aff8a42 0x17d47e04b078d26 0x150625d85409627) (w 0x2f0c3e087571f51 0x2c1c1a287e9085e 0x16cc45a43458aca 0x16cc4db4b1b90fa)) (q (w 0x17ac0064b899142 0x7745cf8b9d0c2e 0x13fc5894b9f8fd2 0x40a458d4b1389ea) (w 0x5c40748d08980f 0x301e603817081d3 0x22441f18f13064d 0x2e240b88c0710fa)))) (q (q (q (w 0x3dbc2918b6903e6 0x183400682f908d6 0x2c8c3e08ff31bba 0xe645cf8b13085e) (w 0x39dc4ee83450722 0x26f21a2c5650fd2 0x3dba1c8c77d0ef6 0x1c7c269446b85f2)) (q (w 0x9427a856509ce 0x2b02273c4a10012 0x22d448989ad07c6 0xc9407483870b46) (w 0x26a47c388b681d3 0x139c7ad49dd85de 0x3a64ee80e90d32 0x26bc0c9869307f5))) (q (q (w 0x7ec47f88e901be 0xfee1c38913135a 0x168c07686e51229 0x7743f4838707f6) (w 0x26c498821d0d7a 0x15941cb80e90bd6 0x39dc1a28f3d0942 0x1c9c7a4421d864a)) (q (w 0x13d4004869f00fa 0x2e5c07443fb8942 0x3cf42b283fb043a 0x3d1a074ce77068a) (w 0x2403d8e851f46 0x14d210ec4a109ea 0x4fc60243fb8b52 0x3a40b888f503a6))))) (q (q (q (q (w 0x3a61a2821d1762 0x10bc5918e1d0019 0x3a609180e90fd2 0x4fe45b85a31169) (w 0x1e3a10ec6991bad 0x1fa42178b231c3a 0x11c0228366868b 0xd161a2812289cf)) (q (w 0x4cc5ba8e7f1a19 0x348450d80108a6b 0x14d43c846e58276 0xd1607483450dca) (w 0x1b966ae8ced09ed 0x102a393c3fb1761 0x78c530851b12f2 0x15943f483fb1762))) (q (q (w 0x48c07483450dca 0x3954268859681d3 0x2f0c67688470eaa 0x265c2d18999085e) (w 0x23c21a2c0e90246 0x4b46738ba91d02 0x26641a281e30732 0xd1c07489970b46)) (q (w 0xd163e4850281d3 0x91a205c28d1141 0x85481644d194be 0x134626888f08a07) (w 0x48a372cb3b1371 0x33ca474c171198e 0x1e5c00945b78b6e 0x130425184748f2f)))) (q (q (q (w 0x129400644758c3a 0x23fe3a18d7c91eb 0x251a4eecb7f1155 0x131c82e4ac18b62) (w 0x17b43d84b698dfe 0x22c455b84fc96eb 0x2ade18c810301f6 0xcaa5cbc3db102d)) (q (w 0x77417548ff91fe 0x25842d8895e85d7 0x30162e58b2e973f 0x301e4b184811389) (w 0x36dc08f807309f9 0x2b7261fc15b02c2 0x62256ec6bf0ed2 0x2e7c4444c518b86))) (q (q (w 0x17ac2f2800c973f 0xf8c078832698bf 0x1da44d6432783f6 0x4142a44c738ed6) (w 0x19c2474549916a 0x2c62663c159125a 0x13aa3b4c6bf0ed2 0x2c6627486611fba)) (q (w 0xd3c1a6803d09f5 0x4ac27e403d861e 0x332e20d845a89f7 0x51c1a789270695) (w 0x156472d4927868e 0x33a637f87c099c7 0x93e1878375049d 0x3400880130c59))))))) (q (q (q (q (q (q (w 0x357a679c5e90c5b 0x255430844fb89f6 0x4002684c8ad1e42 0xd1c0a382c90232) (w 0x357a69cc1fb061e 0x24ba27dc4fb0242 0x4041fb8bab177e 0x2d7a497c1d71572)) (q (w 0x2fda55ccb631dde 0x128c55a4b5f97a6 0x2d8e1ba8dd2956b 0x110605484410349) (w 0x11040b48b1d1fe1 0x5a25fbc0fd02ce 0x357e2208189012a 0x35ce62f8f530919))) (q (q (w 0x3fa25e8cbd11a9d 0x35e62ad85511ce2 0x2c626dccf0b1245 0x242a58cc045009e) (w 0xf7445b4dbd9b72 0x447c84e2192c6 0x38c62f58f530bca 0x28b2720c5632085)) (q (w 0x447f44e438dfe 0x17bc3164e638f2e 0xc8c3cb4e878bce 0x1e5e2ad862c8647) (w 0x37b274ec2d10189 0x41048114ded883a 0x3b3e8088e8d20ca 0x1d2c5448f250c55)))) (q (q (q (w 0x13d429b8b849daf 0x2e163148e4d0f76 0x2404195858d0e6d 0x14344114edb8eda) (w 0x17d2286c7130e2e 0x13d4306861503b2 0x407c76d4eef89fe 0x6d47874edb8d7e)) (q (w 0x18b473882d69deb 0x19c6114867085af 0x5c23f8c4170fe1 0x419471843f787ee) (w 0x1d2c64d8e4c9e17 0x199c6e44f0d8e9e 0x165c29d8a2c9b93 0x1cc43c38b049e1f))) (q (q (w 0x31a40b84b058f76 0x245c0ee8f8e98d3 0x3c2c3084f259b6a 0x3c9448985a3122a) (w 0x36d448b81dd0fc2 0x36d47c789169e17 0x2ae42d98a249e4b 0x1f1c2b68d6702e2)) (q (w 0x178c31489231892 0x374c28a90651df2 0x229c38487e1088a 0x168c48a8f251e16) (w 0x1f843088db5122e 0x3c2e4898db5122e 0x78c792c5b31105 0x244c6da89171e16))))) (q (q (q (q (w 0x24847488c5a9e17 0x3c946da89171e16 0x12ec2314f0b9226 0x391e3498e469e53) (w 0x1702512ca2502e1 0x16f42fe4f4981be 0x17f63498cb08b7b 0x242c6de87cb188d)) (q (w 0x1832658c8a71246 0x130c6198e711932 0x15844644c999a42 0x3d7649c8ef91ce3) (w 0x5b47ae87d11241 0x3dbe3e287cb1246 0x3dbc7c3cf0b1215 0x245c3e98f869edf))) (q (q (w 0x399c3de4f6f9ede 0x14c6a94e678dfa 0x4b46cc8aa30b3a 0x113622681709aa7) (w 0x5c2598c76d1661 0x34342ce41018202 0x7247d34f919cfe 0x326c3aa8f569f47)) (q (w 0x3dc627f8f709f4f 0x3e6218ec31d02e1 0x68c0d3880d014a 0x1d2c5ea480d95ea) (w 0x10263f2840895eb 0x5c23f2c5a91761 0x1f84832439f873e 0x35e44984bd59642)))) (q (q (q (w 0x39fc71884fd0c5a 0x24c650d8a510b32 0x5c2200c40102e1 0x8240b84215842a) (w 0xcf619e81708413 0x5c21a0c34102e1 0x27f40b849fb93f6 0xcfe19f817093fb)) (q (w 0x5c21f4c3e902e1 0xd0c0b843f587ea 0xcee19d81708687 0x5c250bca1702e1) (w 0x4140b849ff93fe 0x4261928108820b 0x5c207ec0fd02e1 0x40c0b840fb81f6))) (q (q (w 0x1dde3bb81708207 0x5c23bcc77902e1 0xe840b8439d873a 0x83e10781708743) (w 0x5c21c9c39302e1 0xc640b84395872a 0xcce19981708633 0x5c218dc31b02e1)) (q (w 0x8440b843f187e2 0x85e10b81708423 0xeb210dc21b02e1 0xc941d443ad864a) (w 0xe9e19283a68753 0x8821d2c3250749 0xcd40b84221864a 0x10162028170866b)))))) (q (q (q (q (q (w 0x5c2201c40302e1 0x2c740b84b119622 0x2efe5df8170963b 0x5c2615cc2b02e1) (w 0x2b640b84b1f963e 0x2ece5d9817095b3 0x5c2600cc0102e1 0x2e3c0b84bed97da)) (q (w 0x2f8e5f18170971f 0x10425edcbdb02e1 0x4c40b84411864a 0x109621281708263) (w 0x5c253cca7902e1 0x329c0b84cfd99fa 0x346e68d8170994f 0x5c2689cd1302e1))) (q (q (w 0x32dc0b84d799cde 0x28c65188170996f 0x5c25bbcb7702e1 0x1c740b84aaf955e) (w 0x31be63781708e3b 0x5c269fcd3f02e1 0x23dc0b84d8b9b16 0x35866b0817091ef)) (q (w 0x5c2425c84b02e1 0x3740b84e0f9c1e 0x37666ec817081bb 0x5c26fecdfd02e1) (w 0x1fdc0b84e6f9d8e 0x35ae6b581708fef 0x5c24c1c98302e1 0x38dc0b8430b8616)))) (q (q (q (w 0x2eae5d581709c6f 0x2d725cdcb9b02e1 0x35140b84b5d864a 0x339667281709a8b) (w 0x5c2691cd2302e1 0x377c0b84d6d9ada 0x2e2e5c581709bbf 0x5c24f4c9e902e1)) (q (w 0x32140b849c19382 0x378e6f18170990b 0x5c2578caf102e1 0x3b8c0b84ec79e06) (w 0x27e64fc81709dc7 0x5c2503ca0702e1 0xc947894ae195c2 0x3c4e79681709e07))) (q (q (w 0x5c2796cf3702e1 0x5a40b84337866e 0x358e6b1817082d3 0x5c2704ce0902e1) (w 0x29b40b84ec99d92 0x3b7676e817094db 0x5c2479c8f302e1 0xc947d64b25964a)) (q (w 0x3df67be81709e6f 0x5c2206c3250819 0x3ad40b84f999f4a 0xb9e17381709d6b) (w 0x21723a4c74902e1 0x2e840b8485d864a 0x2a4654881709743 0x5c27d2d01702e1))))) (q (q (q (q (w 0xc944a94bfb97f6 0x2e1e5c3817092a7 0x5c256acad502e1 0x18c0b847258e4a) (w 0x62e192818a80c7 0x5c2192cf3502e1 0xa340b84e899d12 0xf261e48170851b)) (q (w 0x5c24c9c99302e1 0x2adc0b84f35a106 0x2a5654a8170956f 0x5c2130c26102e1) (w 0x214c0b8440b8816 0x296e52d817090a7 0x5c25c1cb8302e1 0x241c0b84df39be6))) (q (q (w 0x140e2818170920f 0x5c22a4c54902e1 0x2bcc0b84aa7954e 0x141e283817095e7) (w 0x5c21fcc3f902e1 0x2ae40b8492f925e 0x2fde5fb81709573 0x333a0b8cd5f02e1)) (q (w 0x3dc47fa4ccf8ece 0x357e5908bd51d22 0x22441d485b901d1 0x357e12689b51abe) (w 0x1bac3e0841506f5 0x2354114867519ae 0x262437c8949194a 0x1f74384810b1abe)))) (q (q (q (w 0xdac68e82f904f6 0x2bb47614ca5935e 0x1efc20a846112c2 0x16740d487551ae6) (w 0x37745288a1b0b32 0x357e1b587dd1bf2 0x31402182cd1609 0x1bdc04a873d0b96)) (q (w 0x21b416881db0ad6 0x23540d7903108aa 0xeac45a8ff3087e 0x1f7422287cb1d8a) (w 0x9341b587610286 0xdec4a44ec3882a 0x2584219842f11aa 0x25221bdc4151d86))) (q (q (w 0x12b4378845f06d2 0x1d543ab86eb0b3e 0xdec70e87bf0f82 0x26bc33a87dd1abe) (w 0x28a4256859686f7 0x37ec36d8ad5135a 0x1d4c3aa87930dd6 0x20fc70e87bf0f82)) (q (w 0x4cc09d8ff306b2 0xdec65283ad0756 0x50c3ee824d0cea 0x2e0a1bdc9af0ef6) (w 0x1bc60ad815f00de 0x329634382e104b1 0x21442fa86eb1e71 0x15442ad87151c62)))))))))) (q (q (q (q (q (w 0xb8451986150a86 0x24543438ab910de 0x1f847648dcd073e 0x16cc44981e31386) (w 0x10a2229c4531352 0x3cf459183e301e2 0x38c442885f5027e 0x28cc30a85510ab6)) (q (w 0x224c0f18dcd0fc2 0x3a4422989a90b66 0x26a42d988931b9a 0x114e5ae8db68853) (w 0x2052591c61d1fc5 0x1ff408d84210846 0x32e2003c0070fe6 0x46e2e785db0f36))) (q (q (w 0x1b4c39a85130c75 0xcac3b989a88ffb 0x1f845e64cb981be 0x347de4bcd885e) (w 0xf7481d4d5f8022 0x40441ac8a1a9bf7 0x168c46b4ec390ee 0x103456c4ec591aa)) (q (w 0x12ac31881ef149e 0x2461982d709ca 0x13d4767816d20e2 0x28bc808853b0aa2) (w 0x3a3416587d91e1a 0xc6c3af41ef90ee 0x1afc6fd42d78f2a 0x18c62a88796881b)))) (q (q (q (w 0x299a3cbc1f30675 0x3b7c15c852f1206 0x3722297c6bf0cfa 0xae422d8a670932) (w 0x299c24c87688573 0x28be35f8ae71ed6 0x2db658e8b6d02d1 0x3ad21bbc377094d)) (q (w 0x13c27e4dfb94da 0x377c1b089ff01ae 0x3b3e53683190726 0x1c1a79cc90514cd) (w 0x4c449a4fad97d2 0xaec16280c28263 0x18a249acb1d03b6 0x18546ee86311892))) (q (q (w 0xa0e39d82829f7b 0x250a5cbc3cb172d 0x1ec24a1c4c11c46 0x1f0a7dfc5150a2e) (w 0x1bfc34b8a651796 0x1d643aa859d1bea 0x353a532c4c10b2e 0x2f2c3c887c30caa)) (q (w 0x15fc3aa859d184a 0x2cfa5e5c4c10b2e 0x1d0c8188d750236 0x46e20e82df069e) (w 0x6941dc8183081d 0xa9478087c31d36 0x2bd431f875b0686 0x86c591803503da))))) (w 0xc1c4a30ef2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,9683563503006389360226722564636575695824484450308),(3,144294014114227627264418196650797851262980),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,3837174995301750185989),(28,31434137561511938664620039),(30,19607857435521970263989350461851500565),(31,31435871780643096209276935),(42,64987179143083960426365063),(45,31434764786843090300485639),(49,127008962437172),(67,8523427187535832826025),(69,900812294652584073),(70,900812294652559497),(71,1080969475564830864),(75,8301958157414907936913),(81,66800826099900788803485832),(90,16979599447),(96,7674638256168252850309),(99,287234129448912184986275586089),(100,1159778962943551258738347160251385130154008580),(105,896314743211597958),(106,8264852992934283845665),(109,14363025563),(110,968358592548855860),(116,1013416031312281672),(119,3726494533608875991045),(125,84122639949876),(126,86321663205428),(128,86321931657268),(129,84122639835188),(130,86321663090740),(132,702643465285042229),(134,3800277006303482863641),(135,1153054009650938015),(137,391847256200241171),(140,3209985700644520271879),(141,52662423659436441640759931053217934724920947491322304026032463894),(142,60755311558117602966560900),(145,131954348261448),(152,7933005262641920245812),(155,118210990170247),(159,14362574876),(163,1491011),(180,783720903834050612),(182,140754468741339),(184,465513817670859333782522175540),(187,981889732597473426),(190,711647910324084761),(191,7342659925882862485639),(192,4612235521361185349677),(193,343044507341349027813636984216961942593588),(195,8818120190115124674640),(197,5111761502976050173704969630416949),(200,544759510679549850211432243333),(205,9445872497405053116589),(207,557121078272726585324201902213),(208,64985666478546918411731078),(231,8301940153461960220805),(245,548888),(246,138554573168781),(247,626470203914094998882981691544),(248,77380144857964063808282807),(250,4611938249146934599721),(252,382836208453361669),(257,10773132750418941878276),(258,10773348923201055662084),(259,10773348927599370608644),(260,95119098552372),(263,92919806599220),(264,125905424130100),(266,95118829854772),(267,125905692565556),(269,125905155432500),(270,77380144848955216427032752),(272,1026913085091250229),(277,37783101119885884466307120),(279,262460819745340580137078677510),(280,10847144912193109417990),(289,37783101119884783947874329),(295,2596440618177932288820118603341865),(296,26587663490833593170085259791365873673),(303,117653516066873),(304,1031441970398674996),(305,140754267070623),(306,76473450493253093336817872),(307,7932955736791659626649),(314,9445818460806728720560),(315,1085473623807041588),(316,32038858770779428822024222),(319,118211594215559),(321,554003234286264358),(322,62871559003799853940744334),(323,12483674284),(326,138548733771828),(327,35062649252997781944344614),(328,35062833733974058477264941),(329,10773389486384832880644),(333,132503634845841),(336,824256599485046934),(340,138554371768461),(343,2596440614552556958168967318724640),(345,9335138000213970231380),(346,17614360195764928077464281604348329988),(348,1393950400983200837556254553854297399106158636),(351,515045321926098099812703469702),(356,292185283408942786960655982628),(358,131402243891334),(363,1099002567986733108),(364,38690238206451326103265297),(371,6235706646177697013812),(373,8855450571411964747933),(375,14362353750),(388,38688024556629534286536721),(389,1031417233669251124),(393,36876591452319023966363667),(394,968380035038912564),(396,12282388532),(397,12550823988),(398,12013690932),(401,9003029034749436321939),(402,7121267469051774681140),(403,37782658488096809248170013),(406,3726494533608876089364),(407,1139543210634780829),(408,720660063086346249),(409,101716839407668),(410,103916265316404),(411,626455393059919477110750642228),(412,132505044263071),(413,846777896022474804),(414,9002857885867223318580),(415,9002857885867223187508),(416,9002839868169239298100),(417,9002857882567748780084),(418,563003283292266521),(421,279253966913847318),(425,137454926880927),(430,968382783818195111),(440,391847256133115929),(443,38688024552122085764489241),(445,4888630234908134133606983519248409),(452,1080969473349263401),(456,15436791927),(457,101717107875892),(458,101717107744820),(462,106115288604724),(463,106115288473652),(464,101716168220724),(466,864792845495894069),(467,864792845495762997),(468,833265997897203765),(470,864792844556238901),(472,59380540940356),(473,445108944398547324652849686289373655826470),(475,77380587593330983593230422),(477,138001394286764),(479,1153054010858741905),(480,17181401243),(484,1130504672546816052),(488,4722929496600915435549),(489,3726535067654991265837),(492,576529479028670515),(495,14905446626656480772125),(498,4722929494951647879197),(500,106115557187636),(501,4949502225844974456960681499984005),(502,1139516820946231456),(503,1638552),(504,139100906020916),(505,139100905914525),(506,106115557072948),(507,106115556941876),(508,626471413208862993689460506676),(509,1753113),(511,9335151485721332916377),(512,103915459944500),(513,139100905906228),(514,139100905775156),(515,9445872508949925126301),(516,1139543211641413805),(517,138546787024920),(518,4612194980716792520733),(520,1135011021691519029),(521,1153045213624377377),(530,9334876752947507666996),(531,12819341489),(532,123709421002838),(533,12953575596),(538,7932924204995587580049),(540,8302003217600840179862),(541,8523220018653901873302),(544,788217906391629969),(547,132506252443855),(550,40545186275558394884053738889822380084),(553,6789122480837670002741),(556,1139534415212847257),(557,33551602663459632861003820),(559,4058752127206894788649),(561,118210788843673),(562,828750302635253896),(564,1035932929870848134),(565,77380144830927622167339181),(567,56631627399206),(570,5111771407403501718994232245035141),(576,4612194980714980483113),(578,33551602487808252008824862),(579,8560316185279173566662),(580,139104396026076),(581,108311694327940),(582,109411205955716),(583,116008275722372),(584,124804368744580),(586,316950433158352898086532620348),(590,11953868503918762827780),(595,38688024556629534756306975),(596,112163609419908),(597,125358017388676),(599,4353940564784773193801),(603,12027664488512367419398),(604,12027736546106405347334),(607,9445872500154436231328),(613,860288146155643045),(614,131954818023509),(615,1035941177416278150),(616,4361215769275373875449563387559990),(617,1035945575865442438),(620,1153054010859241632),(622,123709756547255),(623,10201235529),(624,532371647621369681289438625895),(627,855785096552194183),(633,123314603042287727034376258),(635,112709740839044),(637,127008022667396),(638,9798992004),(640,112163609419913),(641,7121289984299857125428),(642,1319612968828518444),(643,1085494519158644788),(646,174243349399718715085775684997939405914156),(652,123708816752781),(659,38690238206451325834862609),(661,4722875449008145948743),(662,4722875446808518713392),(663,11693407049047375738404850135859177904093666836521),(665,508942496181723153),(666,968386083561070739),(672,8781618567368733696142),(676,671110017394835484),(677,4612194980715517452305),(682,8560329695528098078856),(695,594281344819589377503037358216),(697,842274297670369446),(704,109964048375872),(705,9335151503865624060082),(720,15099961385),(731,1245281),(734,7099160311711353645711970716319774),(736,562980193548083220),(737,995397782834733202),(740,9224385467181551575197),(745,85770296369245),(746,1134975282328608797),(748,7933005276387560652953),(763,38689205310393584728670239),(764,122407650373614628820762655),(766,1085494518890438832),(769,2150098843603716459575852614696964),(783,15436906723),(785,5940428088225068154928),(787,4280113056093489889316),(788,140753596367067),(789,1103508366973059272),(790,14631420108),(791,117657945423957),(792,123709689569481),(797,1062977070777794724),(800,1071984270166614182),(806,122407539720160235898421252),(807,4612194960923569881133),(808,7181353014),(809,1153060607592603709),(811,117661166649369),(823,711647912471830561),(824,34155954726157224149065764),(825,109408320004134),(827,720660062951104521),(829,9261130317296189997108),(830,38690238422653798789423145),(831,131956697792617),(833,3800484189480675614761),(836,34154847880976005943574553),(850,1049465172316979241),(853,34088551882774),(856,72845197051658139086430341),(858,63475357754257671850197139),(859,14647097636781151133702),(860,292764215905869846),(861,33854018603818425759678508),(864,35063018201414797586178116),(865,562996686356914205),(868,292764214899236889),(869,277331515939669825596911108140),(870,37480832969660160073408558),(871,13429788191944442740780),(872,5192893614852330425111442339733542),(879,76473561187227784720392392),(882,15034138720),(883,1135039063399170220),(884,1135037413527748780),(888,529899092125700871961054986292),(889,8080529676185585819798),(891,1085491220019650705),(892,106115557081140),(897,139103590686940),(899,1080995317645164718),(902,562980193548083225),(910,1139543209829400628),(911,1085494518890438849),(913,8560302678328783478967),(914,86321663098932),(915,1753240),(919,680079281552269343),(923,576529479028670524),(924,1044962122311327951),(926,62870636653085369849487502),(932,7121289979352054923316),(945,1085491218744598681),(948,38690238422650500254761028),(952,1013429776952729684),(955,16980549684),(956,16443547700),(965,37783470270965980770877486),(967,119861130412236),(968,118207298977924),(971,846777894947946533),(977,170159961016855766687563384671111456374790),(978,21270183513564692538113102577437835293),(979,68009641311112967805321352),(980,7416419872881677353108),(984,1153060608667254972),(986,382838957366747161),(988,131955757547605),(1002,4169450606599229415441),(1010,14362542167),(1014,1787965337157812228),(1015,3732416506929019379756508645818400),(1016,14352044306644888641580),(1017,1823994134176776196),(1018,139103590686877),(1019,7748326147773932134452),(1022,77380144830940816575168676),(1023,3318043),(1025,1301598570319036460),(1027,3252517),(1028,8032151153479330467182651615068192),(1029,3252519),(1030,68009087836734262797844625),(1031,14352044320389790793794),(1032,1783483730447679532),(1033,14499618272979467206722),(1034,1819512527466643500),(1035,1842030525603495980),(1037,1085494518219350184),(1038,17181425787),(1039,6612323053149102333850735174090793),(1041,279808000370424893023302664236),(1042,1013430876196044945),(1043,1085494519158989001),(1044,3318087),(1046,148380726276937133354443399985792811409452),(1047,3318111),(1048,14610298737421724516418),(1049,7010316755641962389574),(1050,756685010740740136),(1054,55616491349508640773226512),(1055,80273342496852),(1056,38689795484595756835479569),(1057,3285357),(1058,576529477887762492),(1059,132506654875838),(1060,139104395731133),(1061,8449437548707335872564),(1062,864771401797632064),(1063,31434764827375486946820121),(1064,9335065932723589333078),(1065,7933005276386017091636),(1066,963850593599782998),(1068,1013398437112283152),(1070,497709930947399875603196969013),(1072,139101174472756),(1074,131956831748201),(1075,8523224525002509721750),(1076,657604719426961424),(1083,16980385982),(1088,14362542165),(1090,1085494518890291359),(1093,495452590638030889),(1094,684627416702812184),(1102,4612194981816908029993),(1106,8523427204579471057065),(1108,1071984270166909129),(1111,9445872506202152755387),(1112,824242854582845526),(1119,69520245147285744533102742),(1122,139104194404535),(1124,1139543211977081037),(1127,120960977617050),(1128,711649014467035166),(1136,569520426900938313425690534038),(1139,3210026233591258038303),(1140,869295340913229876),(1141,4353724365611158724633),(1142,4722659249834464370713),(1143,9298244508218461790415),(1144,7932789082711437377590),(1145,1139516819939426356),(1146,1031444175261311109),(1147,1139543209829457972),(1148,53803323994527478711566364),(1149,1013416031312650393),(1150,4612194981816908292169),(1151,2596457949340068717645105161740308),(1152,38690238400132502117711932),(1153,4722929490004449828941),(1154,4612194960923167137824),(1155,7785350241959946649652),(1159,1035908187637710950),(1167,69823768085962438095593617),(1170,12885499968),(1171,2393586795259642097729233456644100),(1172,950370032562618505),(1173,123709823779009),(1174,5903665252851260727429),(1175,7932969247588796801076),(1176,71334925360480721946460306),(1177,1085494517749522601),(1178,557135888794662531743066685492),(1179,16107044951),(1180,16980517071),(1181,5608368697541545656344),(1182,2535563674272599466825920662413334),(1183,131951596798037),(1185,8523364150336397279385),(1186,1008886589873487968),(1193,7084126253784436138037),(1194,8302030241949530955840),(1197,118209782145156),(1198,32989040254996),(1206,4722929496601989226555),(1210,382838957366747165),(1212,1085494517548261569),(1214,391848905400557599),(1216,31435797858561011640344617),(1217,8449437548706731819060),(1218,8560316181430479790216),(1219,8892371098750474723463),(1220,106115288719412),(1221,3726535066004918345748),(1222,1134992872366907445),(1224,125357748199465),(1225,950360687451996212),(1226,157908631861047200754963323571790759903236),(1233,9335137992517053128864),(1241,8264573720276410548248),(1248,604182445769361457575457718324),(1254,7379386719812851236894),(1258,4612194981816908029988),(1259,131956832239721),(1261,1085494519158989007),(1262,5192853989889966067631084611747868),(1266,8194410426681397315248929192206368),(1268,1139511321576022068),(1270,38688024574644483491364895),(1271,38688024574644483491356701),(1272,8486484173537817460935),(1273,1638497),(1274,4169432591651232735311),(1275,1835222),(1276,77379738826905518246985780),(1277,828757449729155124),(1278,855785096552300596),(1279,6936804526965497307188),(1280,6383316631413488566420),(1281,131956697014313),(1282,1013430876397641881),(1283,8449478078354129362996),(1284,292185285143004287182836121622),(1285,17181819091),(1286,544759509646406076895413289100),(1287,60754426100887967289737362),(1288,3210012722792375951391),(1289,118211594150041),(1290,963870386419851397),(1291,56825417196149820548546612),(1292,689133764974641182),(1293,118211393167510),(1294,4611938249146934468633),(1295,1035932930072174726),(1296,131948576514089),(1297,8301863582922177691784),(1298,833201118925619224),(1299,126459138875433),(1300,4353927054535982620742),(1301,75564874065185215007752240),(1302,17181941998),(1303,1427417852666915983691998123186600310598909996),(1304,139102986444852),(1305,123709823656089),(1306,1153054011261550751),(1307,4722875450107590475824),(1308,828762947891486870),(1309,828762948696793238),(1310,8597047484457519939624),(1311,76473561187226685007274180),(1312,30240126828564),(1313,75566387090065758589608086),(1314,454893802491289620),(1315,1040457422434017446),(1316,559594840701660380353788182552),(1317,55617155459319096339251224),(1318,1040449725517078678),(1319,1153060609204256956),(1320,118210990096519),(1321,8523409190179820527769),(1322,7121222419309793493125),(1323,1035953273654026336),(1324,414377900465750036),(1325,7933005281333752307764),(1326,106115691282516),(1327,1040449724912705683),(1328,9445818456959310438560),(1329,1153060608666992819),(1330,127008023109833),(1331,262470492037476332793191841836),(1332,7932928714643804070023),(1333,968384434159108228),(1334,7047480487808127369268),(1335,828762948696719423),(1336,15235473606),(1337,9445602261634255151257),(1338,157908631861047200754963323571792169304070),(1339,4722929499900859555885),(1340,604183654732187160241427783732),(1341,119861197521100),(1342,981897982156251301),(1343,7047232732647238533152),(1344,689132662241525788),(1345,16980418753),(1346,1044947826982305928),(1347,8117414155484079988869),(1348,16443433158),(1349,9445872508950931939516),(1350,9445872508949925167261),(1351,1080989265095893016),(1352,824251650810110004),(1353,12819292332),(1354,7933005281333819416628),(1355,725163659089313856),(1356,100065759141941),(1357,725165861937872960),(1358,725165861937872926),(1359,9335151500566149431469),(1360,7121289987050045800602),(1361,968375087236694166),(1362,1139534415481462938),(1363,64987179224159199817785396),(1364,9335137992516113596488),(1365,1153045213624918169),(1366,69521647351997886754103337),(1367,9445872513899069415476),(1368,633901471333153050184327495877),(1369,1080969473886789656),(1370,567041223198826935265331978373),(1371,69822255308806814402527284),(1372,9445602261633181294644),(1373,968358042658701342),(1374,689133764974657566),(1375,1080995317645164711),(1376,900819986736922649),(1377,4722929494952252244028),(1378,7416311777694326096017),(1379,869295344537772182),(1380,1080934286494597168),(1381,828746453202690069),(1382,6789122481387425824901),(1383,4280018456858795089940),(1384,711652310518341665),(1385,35667111960142564081082390),(1386,8707894651364148551732),(1387,140753931919567),(1388,139100905914420),(1389,4279914871868275204132),(1390,38690238422650500254498852),(1391,1139531116677685405),(1392,8449514115398290702388),(1393,9335097462319832735945),(1394,4353710855362368151590),(1395,576529479028662357),(1396,62871706505693199774892168),(1397,1099002568590901426),(1398,864776898751397949),(1399,31435797804513967284232230),(1400,869296436532379672),(1401,8449514115398290841652),(1402,1130533264211607716),(1403,8855464076159572877366),(1404,633898146676441616215547707565),(1405,9445818464106941382829),(1406,38689795484596856347238432),(1407,1135037413527888044),(1408,16845750444),(1409,1013424279126270109),(1410,5192893617572524087132008326529116),(1411,8892371093253386739845),(1412,55314776489014043176312982),(1413,4538430497678596292630),(1414,9003029041897000100018),(1415,8892362091551219843205),(1416,9002857885867558862900),(1417,9445867996554339098780),(1418,1153060606586691772),(1419,292187098568775819360322641958),(1420,70126220915305778919956615),(1421,10470227996),(1422,103915527053364),(1423,9002839868169843277876),(1424,123709018349721),(1425,9003051565391755378821),(1426,6789185535630768283700),(1427,15973703870),(1428,68009604521225754697244822),(1429,3210026233591257939999),(1430,140754468847806),(1431,316950432715576974580040245289),(1432,38690238328050715803951124),(1433,604187283428337088971148689572),(1434,15973441695),(1435,62870046267194771252543621),(1436,35061984985563544349483037),(1437,15033172055),(1438,4353724365611360108575),(1440,391843405895991315),(1441,8523364151435908800665),(1442,7674552683927042113669),(1443,109962437763112),(1444,113260906021007),(1445,7416419872882147139732),(1446,38689205188785398129958929),(1447,869295345343078550),(1448,38690238206451326304624665),(1449,9224471039423098011795),(1450,38690238206451326304649245),(1451,9445818464106941358256),(1452,113260906135695),(1453,6973391708208868245524),(1454,85771907293237),(1455,8560329705973928763527),(1456,120410953269398),(1457,92363339276343),(1458,4722929499900859949116),(1459,932341340871843994),(1460,140752992264399),(1461,72846082459332233862955144),(1462,544746211462394819574118883380),(1463,70126220789195642498285734),(1464,5192915901097140794543243806376080),(1465,14698602694),(1466,9445872506202488275101),(1467,68009198656824037600297012),(1468,140754267152567),(1469,106115557081245),(1470,391843957598109715),(1471,77379554359465331444269213),(1472,896317493198864519),(1473,7895895596213285339188),(1474,77380550740381280470048924),(1475,9002839870917078843444),(1476,16912679036),(1477,76473819184913245789143092),(1478,828754151395762311),(1479,73751264200040209642987572),(1480,4353854987593880854550),(1481,14315123789751604518916),(1482,7342335626572550955106),(1483,15089999660526313381934),(1484,9445872500153832251552),(1485,6789122479187865673780),(1486,1153054010859184288),(1487,109964048924736),(1488,68008866462291280396353588),(1489,7416419867934143488133),(1490,77380144857964065217847501),(1491,1130530513351966886),(1492,828750302635278469),(1493,7932928701997742448692),(1494,14362787959),(1495,10201260056),(1496,14362542104),(1497,9445872480361213517876),(1498,9445818459157327061168),(1499,869295895434641574),(1500,68009493737162027396350088),(1501,633901773896676373164203933900),(1502,126457259827241),(1503,846777894210412596),(1504,2854838430085475524699910278713606360611479653),(1505,137454054547639),(1506,2064501),(1507,117657945415704),(1508,819750800968704151),(1509,8523364150336397050023),(1510,1013423728565346464),(1511,463904850171043881),(1512,8560302679977648242821),(1513,1044962122310688903),(1514,1013428127551463577),(1515,118211392774279),(1516,73753035317191153793925269),(1517,1022418281489924148),(1518,137454457053343),(1519,1135012671898640540),(1520,316946804609808439997322485789),(1521,8449437545956878884916),(1522,109963377287222),(1523,14362787894),(1524,1076461478293684399),(1525,1013430875927601297),(1526,828762948495392820),(1527,4868194298673504796813824316940312),(1528,14362869824),(1529,16778772591),(1530,4353927054535982620710),(1531,5903674262249337397300),(1532,118210788794515),(1533,1031430430359216180),(1534,828762948696850495),(1535,9445818456958303469725),(1536,828762948294066228),(1537,137454054547615),(1538,547208187602506664617863192617),(1539,623986464415239727803475075113),(1540,1080943081043664937),(1541,7121271975400315388054),(1542,6494006103054195196039),(1543,1153059506068365489),(1544,1152989128330502166),(1545,9003074083390563582116),(1546,140753461821619),(1547,574474001627545014367587459225),(1548,623969538125739141482160586782),(1549,9297978754048064987190),(1550,140753663148204),(1551,9298194926832661831741),(1552,7379400259749999550525),(1553,9298059818841827450941),(1554,14429773959),(1555,138554572800129),(1556,118210789040281),(1557,100615985504308),(1558,140753663000735),(1559,125355601207437),(1560,3726535069854014447636),(1561,14429528199),(1562,828762948696899734),(1563,4722659245985703919645),(1564,68009641239055924328562821),(1565,1638487),(1566,1867893),(1567,6789226065828122886289),(1568,9445818463007362384041),(1569,9445872482010615169182),(1570,4169256928722756567057),(1571,4722659249834464370717),(1572,127008291610825),(1573,1013429776952729733),(1574,131956697014356),(1575,132506655170695),(1576,4482878044082744748514611005898892),(1577,16913301621),(1578,139103321907359),(1579,7379517371482253041727),(1580,9445872513900344877244),(1581,13423149096),(1582,38690238206451326774403101),(1583,1013431426018943109),(1584,123708011643039),(1585,3726512549656854413353),(1586,9445602261634255134873),(1587,7047444454062500708488),(1588,9002857885867223064628),(1589,138551887888469),(1590,14315051745353585434628),(1591,4624934140076169104380334099824692),(1592,38690238400132502117908516),(1593,15301845109),(1594,17181941950),(1595,9445818460806795747517),(1596,463926292258414633),(1597,8892362091551219982469),(1598,125359158239381),(1599,38689795484595756835610656),(1600,14430027955),(1601,16980385855),(1602,8301904131261742612532),(1603,864783497632882712),(1604,1080994217999442092),(1605,4422030815271789737242769252040844),(1606,8818120190114856042544),(1607,495452590436827177),(1608,307041168527758110209454997532),(1609,7010483411371250819207),(1610,16980123807),(1611,132506252345504),(1612,77379665184062005885182087),(1613,118211594543305),(1614,981897982156210240),(1615,262463237633904823839481896966),(1616,1182079702824743913664042263677468453510365188),(1617,16980123838),(1618,4169216384779895840776),(1619,869299193969295412),(1620,8892393620597372362928),(1621,71939646596753318401589398),(1622,37783101119884784954581024),(1623,6789163017631221293095),(1624,76169410942136445470834719),(1625,4722929496600915484731),(1626,1139544861982597308),(1627,604172774547339542973503406132),(1628,64683028866459183354388530),(1629,127008023134409),(1630,5829873724570430832665),(1631,968375087236694163),(1632,1008926177124515936),(1633,16980517054),(1634,16980492478),(1635,522459059404181833535510954129),(1636,77379554359468630516023453),(1637,2251609940124150302693580440264748),(1638,77380587593335931865243849),(1639,4706086063827268333107056610811924),(1640,9335047910074916995096),(1641,38688024574644482551832593),(1642,4280131070491999150116),(1643,33249297426071185527193622),(1644,328789163828871193),(1645,562985691240636452),(1646,138547122937940),(1647,7047187691703095410726),(1648,8892375605649107067056),(1649,68010121075103510949928984),(1650,1139516818797789208),(1651,7932969247039242313863),(1652,140752992198846),(1653,1085494518957662409),(1654,14429905043),(1655,1135012121739755550),(1656,6973445756352803045408),(1657,1139534415615705294),(1658,108312969494662),(1659,38690238206452976108961823),(1660,16846086294),(1661,9298285040065083605182),(1662,134698496589876),(1663,968389382095954055),(1664,14352044306644888551455),(1665,15033630744),(1666,139104395993295),(1667,8523224525002509590663),(1668,77379554418016523102191644),(1669,16980123831),(1670,981902929958609095),(1671,13423018069),(1672,85765463941141),(1673,139104395567156),(1674,981902380337037398),(1675,4219251282054889266484086431613062),(1676,15973769406),(1677,139104395649076),(1678,16174817452),(1679,9445818456958035304601),(1680,14698602631),(1681,824254949345116212),(1682,968361891083747463),(1683,968384431072067719),(1684,7933050317332106633369),(1685,1153052362061701318),(1686,139103724904655),(1687,968375087236792479),(1688,38690238422650500254662704),(1689,132504104681649),(1690,68010010381126072934850713),(1691,7933005276386017091719),(1692,19608263130767552960686159758172168221),(1693,118211594076231),(1694,3837386691973973729321),(1695,40546078726348824873525280700976234548),(1696,72846082454832482526281868),(1697,8560226111637156855941),(1698,7416460400330521223220),(1699,127008023060630),(1700,8560329696077853892743),(1701,8560316181430479683716),(1702,70126220951332925597876358),(1703,1044949476249747589),(1704,4169256925424154566673),(1705,8486470648993630453913),(1706,118210788794503),(1707,1153060608935772366),(1708,680077632351952934),(1709,5192923331761572231898179614187561),(1710,118210990366855),(1711,981897982155931678),(1712,968375087236636724),(1713,1031427681043161140),(1714,1153058959735111855),(1715,4722929479556069236765),(1716,14646949005897947717636),(1717,1031424931324395572),(1718,1031424930250530868),(1719,6612357717889013334045957464637512),(1720,3800322043949963690031),(1721,8302030241950000717958),(1722,38689795484596856615796777),(1723,1040432681274720431),(1724,139104395452468),(1725,137454926880940),(1726,4722929499900524109877),(1727,1076486768202145926),(1728,1153045213558153376),(1729,7932969247039242313876),(1730,1153045213155156113),(1731,1139544861982818492),(1732,31132238184038101944623126),(1733,7416419867933874888756),(1734,117659019157544),(1735,132506654875825),(1736,11275001896),(1737,14362673192),(1738,9003096602489420095689),(1739,950360137830490262),(1740,118211594346649),(1741,131956697530473),(1742,123156577296424),(1743,139104194404542),(1744,130302598054029),(1745,6789122481387425898629),(1746,7932991765588678590617),(1747,14905446628856175190060),(1748,65894390205809871298265224),(1749,828749752879423623),(1750,828746454008922135),(1751,15033761832),(1752,3136239257296285614109),(1753,4612194960922965811241),(1754,11275083816),(1755,828750302635262087),(1756,9297915703653281800232),(1757,510088726582195969156782882950),(1758,9298023796647515365416),(1759,6198813158030546354216),(1760,9003096605238333579428),(1761,270246217769000979),(1762,69520245219352135872135336),(1763,92369178075176),(1764,563012082741321796),(1765,1153022671958982828),(1766,1753288),(1767,11274616857),(1768,11275534376),(1769,11274756136),(1770,1035925232349929606),(1771,77380144848956865694474416),(1772,8449437545957482864692),(1773,4280153591239049781284),(1774,1153054010859135136),(1775,855784545856962612),(1776,309519165997544756919495245870),(1777,824250001542791220),(1778,132506655170726),(1779,69822882502617717389164677),(1780,140753663148207),(1781,1153016073345556630),(1782,316950431387249268937386623007),(1783,1139544861244358813),(1784,4612194980716322824252),(1785,73751264182030759204429876),(1786,1044962122311262409),(1787,7932928714643804045465),(1788,1153054010859290825),(1789,8523220013704891498548),(1790,689132665597231156),(1791,9335178535360133865692),(1792,531488534885449778),(1793,463901001410486280),(1794,4279937389316521828372),(1795,139104396026044),(1796,1013416030373150772),(1797,14429626515),(1798,4722929468560885669917),(1799,8449455555407921709108),(1800,140754267545831),(1801,4612194960923167006737),(1802,138003139313814),(1803,7933032301282316247190),(1804,72241878047169870420320452),(1805,316950433158352898087337721873),(1806,140753663287486),(1807,1013430876330598560),(1808,7896071240446439505981),(1809,7674750867053080682629),(1810,35061247097784547854753812),(1811,316950433490448341207580737613),(1812,382841706145816605),(1813,8449545644995674964101),(1814,1013398437112299536),(1815,66497856775238581711192197),(1816,123709890871453),(1817,7416307274094698725521),(1818,4353710854812477939737),(1819,51082982632466738561818676),(1820,127008023134415),(1821,38688024583651681806557201),(1822,8818075149170713051206),(1823,123705796304977),(1824,1013430876196020369),(1825,140754468790479),(1826,14430126215),(1827,8892402627247341117606),(1828,38689205188783199039651871),(1829,968389381894496391),(1830,1153058959668330702),(1831,4279937392065435312148),(1832,4611978785392207241236),(1833,4462669916623847844076646281920657),(1834,16846086279),(1835,1013422629590401181),(1836,118210990121095),(1837,981897982155882520),(1838,16980386011),(1839,132506655170758),(1840,38689795687281930933903401),(1841,604183051523804589621272600754),(1842,69521167673662057521266822),(1843,9445858998153123594415),(1844,15100870713),(1845,5571448169104933314610),(1846,62266690225090521499615376),(1847,70124486700667223738982452),(1848,139104395993293),(1849,38688024583651682611888157),(1850,38689205188786497910145053),(1851,139103321989303),(1852,9445818460806795878576),(1853,9335137992515777699993),(1854,5571448165806331281446),(1855,14698602646),(1856,14429634707),(1857,131956832010345),(1858,8892375602350102446216),(1859,139103053660317),(1860,828762947891413044),(1861,7416419880578728534151),(1862,16980492513),(1863,8264843959344669401113),(1864,1085491218744877209),(1865,14429659283),(1866,9335047906772287815708),(1867,7932928714642595979400),(1868,38690238328048516579344429),(1869,131957436235919),(1870,7674566190327542120497),(1871,12027736547755672788998),(1872,72544035665544439613612189),(1873,14610298723676822274079),(1874,64987179291706597158600849),(1875,141304223629408),(1876,77379554359468630516039833),(1877,1139534415548571846),(1878,1035923583082487951),(1879,132506655138011),(1880,38688024583651682611879965),(1881,38690238206454625376395293),(1882,1040435979809529908),(1883,38688024583651682276335641),(1884,9224304386441984860310),(1885,725163659088871452),(1886,1153027619761152153),(1887,141304223498304),(1888,5054876281347210813478),(1889,626470203914094998882981716151),(1890,14362591262),(1891,9445872482010145210420),(1892,1153027618821636148),(1893,1153058959735447742),(1894,633883332685959260610618425368),(1895,56826265791413207998562356),(1896,9445746396065931976861),(1897,80273342496865),(1898,9335092956520645230704),(1899,1153056210218049736),(1900,869283249036984348),(1901,2596457948433226941124874353442869),(1902,5756073231430671646748),(1903,38689795678274731679162409),(1904,9335137994716411772982),(1905,8892199921822594400280),(1906,1130507972356915350),(1907,1135026966690889852),(1908,1139537164662710374),(1909,5192893615759504418732463919136792),(1910,141300197097568),(1911,9445867996554406256793),(1912,4722929492202868973621),(1913,9445602263833815384224),(1914,702640711069343769),(1915,8264848494286016135264),(1916,981897982156013608),(1917,9003056068993060839629),(1918,1035942826683719814),(1919,1080990364607520792),(1920,12819202207),(1921,702645110458195989),(1922,4169432591651031146543),(1923,11693306677992652339622445612874910127792045834246),(1924,2150098845719558045365482201071620),(1925,12953387048),(1926,9445836479604828332233),(1927,1153060607257886927),(1928,75566719198998234351788185),(1929,5608481308422950846488),(1930,17181425775),(1931,100065759207481),(1932,539804123523457941504101761078),(1933,576529479968194620),(1934,5608458752490387791896),(1935,14315123785353289572356),(1936,1013398437112578076),(1937,68010194677408026440564752),(1938,92369177976872),(1939,9445858992104333172870),(1940,968387732828315801),(1941,4624936622001504097633719058374792),(1942,1040432130579152948),(1943,7047453443664200007712),(1944,2150158272584468679683760567369732),(1945,117661166649429),(1946,7342632904283420532788),(1947,7379400237759766896661),(1948,1393950400152108764687549958031664988304031776),(1949,38688024583651682276335633),(1950,16913186940),(1951,17181663422),(1952,9445818456959310487712),(1953,5111761501465224958596606862622853),(1954,467996952189886081485147242632),(1955,8301958181607116439685),(1956,671105067646361629),(1957,8892375605650314879142),(1958,72845197051657589062140040),(1959,8523422693281114529927),(1960,702645111263600673),(1961,1013431426018943123),(1962,4722875449008145948720),(1963,137452846440607),(1964,1139542110183596189),(1965,1085493418036633764),(1966,9335137992516918640680),(1967,7711315545692551577648),(1968,70126184003803232857030790),(1969,75566719199002082642485398),(1970,7342632904285098229892),(1971,1035927981732978822),(1972,6161743976165036933142),(1973,2535563671855448907461402672087084),(1974,828750302635278345),(1975,11275345960),(1976,126458535796936),(1977,17614360195764928077432756408097587204),(1978,102266461036689),(1979,8818399452329718177942),(1980,5192923322689463487415883728756756),(1981,574473094674898860917516206212),(1982,8560320698774203703348),(1983,1139543212782575799),(1984,70126220951332925597876375),(1985,139103724642493),(1986,1026943871617933408),(1987,11274813480),(1988,1080989269927731296),(1989,1035953271506542656),(1990,9261337509272361509036),(1991,123709018349728),(1992,118211191840918),(1993,1103502869683200157),(1994,4868293345967529398097962876371080),(1995,1153045213625196703),(1996,1139543212245458996),(1997,9445746396615687774361),(1998,1044962122512392367),(1999,132506251894929),(2000,1013430875927552145),(2001,5866753748655930482821),(2002,55314850262481736611979316),(2003,968387732828446879),(2004,72241804080033096134967464),(2005,17181876462),(2006,72544367756486159990448306),(2007,8486204891529061244949),(2008,126459139391593),(2009,1035920283473354776),(2010,1085491219214360729),(2011,131956428775489),(2012,69521167673662057521537171),(2013,1035953268822188056),(2014,1153045214095024288),(2015,1153060606855192764),(2016,1153045214430617801),(2017,1013430876330262673),(2018,968374537145335967),(2019,7637807818416556523665),(2020,1139534415615606868),(2021,168799330070611756824142206481096799272996),(2022,1139534415614607388),(2023,5756068733878962397208),(2024,4279914873517609754644),(2025,10201260116),(2026,1245271),(2027,756683909819277361),(2028,554640663098753031765972418592),(2029,292764215905853460),(2031,123158724870229),(2032,3726512549656988655657),(2034,391847256133115935),(2035,7084369465202650300469),(2037,864796144030818462),(2038,4353900032385777819695),(2039,1153054010859290829),(2041,140753663090860),(2043,1080990367291875392),(2044,8523251546600273862791),(2045,1085487370991116421),(2046,4722659250933841764377),(2047,1013430875927584913),(2049,1080995317645107374),(2050,9445813947860111515798),(2051,16846086342),(2052,1013428126947483831),(2053,7895895594564756512854),(2054,7932955736241568268441),(2055,1040449724912951449),(2056,1139542662556950734),(2057,1135012122142826652),(2058,8265109703064537825376),(2060,38690238463189494440239133),(2061,7895967656007152246870),(2062,37783101119885884466307113),(2064,247727118979670041),(2065,131406069620886),(2067,6936696433976968110220),(2071,7933005261542140330129),(2072,38688024583651681806573585),(2073,8892375605650248040624),(2074,15436791910),(2075,1040449725315604633),(2076,7416311779893550694533),(2077,4612194984565083217980),(2078,140754468896988),(2079,77380513756812893495156941),(2082,3800358072196757004305),(2085,77378373754329416970010781),(2087,968389381894627487),(2092,8892371100950370828488),(2093,4612068860133600829469),(2094,140753462026438),(2095,8301958157964865118341),(2096,137455128600769),(2097,1153045214095073440),(2098,140751918473423),(2099,574474001627504458328219648134),(2100,8657731649),(2101,69823878766426878540718212),(2102,83023128240212),(2103,824242854582845524),(2104,7932991764487489126534),(2105,140752589529248),(2106,8560329705973458854023),(2107,76170628395718464313466933),(2108,138004750196908),(2109,8560316192426267582662),(2110,1130504673821974678),(2111,3800344561948100468758),(2112,68010121102123462600949917),(2115,5940428088224933937200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2081033 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c60b884411639 0x16e301805b0fe5 0x1afc36385050525 0xee630e8f808527) (w 0x1e82207c5e50ded 0x11061ee876b0f9a 0x2232282c76d11fd 0x33c09e46f791e2)) (q (w 0x39fc686859a8eb7 0x2cc23b5ce45027a 0x23c6073876d87c6 0x343247fc12312dd) (w 0x3e5a59fc5e30bd2 0x2ffa3f4c5650fd2 0x1d1469e4f81838e 0x2a5c25f4f97869a))) (q (q (w 0x26a42d389971faa 0x3f763f384450bfe 0x13046968fc91d55 0xcea7e4cfdd135e) (w 0x189a7eec1030742 0x282a7f1c9ad187a 0x16742cc84ad1c7a 0xfec4484e3d8fba)) (q (w 0x3fc66fe815a9fd3 0x119e3dd84670f85 0x1d5c72a8dfd0899 0x61c233444d8e96) (w 0x77c436854d089a 0x2a543e386bf152e 0xe7c6398445136a 0x352a0c3c9ad0cd2)))) (q (q (q (w 0x9cc107883f0986 0x2a9c0c382fd0d3e 0x166a0c3c39f010a 0x26b4090857f0ce6) (w 0x222c06486ba889b 0x282414783d118f2 0x1f242e988b50216 0x1ec54b81d702ba)) (q (w 0x113441f80171a8a 0xdf41148e591bfa 0x61c30d86691226 0x11144bb89b1135a) (w 0x23a44a4877f073e 0x1d842c8870909aa 0x368456a80a08193 0x2f6c0eb81df07ea))) (q (q (w 0x1ec2518749006a 0x2861cf821b1a8a 0x26d2147c1df04ed 0x1e4c3dd444d9a3a) (w 0xc3c1b983508a9b 0x1d7418e876a8d77 0x20fe2e58ffe8ed7 0x36045cc816d0c59)) (q (w 0x16740a6834095ab 0x241a5ccca891902 0x2e6a483cd99025a 0xfc0034c7383c2) (w 0x1d1c2bb8351069a 0x8a43c18f96800f 0x105478a845e9b43 0xe7c55c4da19b42))))) (q (q (q (q (w 0x314662881929573 0x456113811506a1 0x13d427f85f50c21 0x2c8428a8a329e2b) (w 0x1b4c34c86369467 0x3e427b4f97893e 0x10a44fb44f781fe 0x1f7c17684769feb)) (q (w 0x1a647fd84ec85db 0x22dc5ba89c4a003 0x2dd61e283d507ae 0x3c7a80bc41d11ad) (w 0x33dc4114f1f8fe2 0x285650a8ba8a03f 0x22c2812c8230505 0x109c39650299ada))) (q (q (w 0x2d8c1a8472d965a 0xc644a587830452 0xd02596c915061a 0xf245b84b6383e6) (w 0x42c033815c96e3 0x1074184834f10de 0xc6418e894b10aa 0xcfc48a821b061a)) (q (w 0xbbc3bc8e0f0676 0x1152707c25f04c2 0xc3420e834d195e 0x358c036833d1296) (w 0x98417787790422 0x22dc0d58b8304be 0x270a657ce0f0202 0x107422a82df1c0e)))) (q (q (q (w 0x22dc0d5825f05de 0x2c4410b8c00a057 0x2454815894b1162 0x40c71089c5195e) (w 0x11143bc8e0f0202 0xc7419f4caf878a 0x40ae08081609c1f 0x2af446b8a2313ed)) (q (w 0x2e0c0378caf0206 0x2154037815ca05b 0xcfc10d831d157a 0xf143bc902d0676) (w 0x21ba657cdcd195e 0x1a6c4e1502d9b56 0x410616882e304e6 0x6dc20a8c9310dd))) (q (q (w 0xbbc22b844f0352 0x4104816504384be 0x2e0c45b8abd2086 0x84465781010206) (w 0x40b60ca830b2036 0x21bc1118e7d1c6d 0x984168904104d2 0x252c185901b04be)) (q (w 0x40b41a0830d1306 0x9a271bc2110ef2 0x1f0a73ecf751ed2 0x22dc1348df30582) (w 0xd440db84150446 0x97c1778457089e 0x42c73e886f1296 0x406c657825f04c2)))))) (q (q (q (q (q (w 0x260c4a583c90616 0x40b41a0831b061a 0x98671b82110ef2 0x38dc130908702ad) (w 0x32bc12f82ef205a 0x22da130c30b2036 0x6a40d581570202 0x10744fe894a9be7)) (q (w 0xbbc6f98451082a 0xc2c80d8caf04be 0x5026f9c26111ae 0x113a0a0cb831306) (w 0x9a44a582d1083a 0x37cc0a0804f0252 0xc2c80d826111ae 0x32bc12f82ef0422))) (q (q (w 0x270c5b589b88283 0x35d443782d10366 0x1074669844f08a2 0x240258045157a) (w 0x3732025c25f05de 0x215459689bd1646 0x12c5c183410216 0x32bc0a089151296)) (q (w 0x2e0c1a0831d0ef2 0x32bc3bc894b0096 0x270a025c141122a 0x97c1778d751bca) (w 0x12c10d8abd083a 0x8a44de8223195e 0x50448a90291296 0x1074085825f0696)))) (q (q (q (w 0x252c025821b157a 0x1bc46e6404ba052 0x55c0528b8284c3 0x7242b480810186) (w 0x95418e8b628617 0x2cb60ab80572016 0x8a45968dab1705 0x266482c868b137a)) (q (w 0x235c0e48fc70616 0x270c20a841d10de 0x31fc22882d105ba 0x97c3bc82ef08ae) (w 0x12c0a08915195e 0x7240d482608393 0x3b045d041c98096 0x6dc1b388b70446))) (q (q (w 0x113c22b89b9082a 0xbbc12f82dd169a 0x19c5c18b8684c3 0x19d4130886f0ef2) (w 0x7244a58063137a 0x32bc0a089150096 0x1142033c04b02be 0x19c0a0c1a914de)) (q (w 0x12c0e4894b0632 0x12e177825f195e 0x12c033cff512c5 0x7263a1879e8097) (w 0x13b4271806f0919 0xc2e1c78dd284c3 0x321a028c05102fd 0x1d843ce417f8616))))) (q (q (q (q (w 0x12363ef8d648617 0x329a3ceca930f79 0x1a3c1dc49b992b6 0x2c7410a8cb68773) (w 0x2cb6186836294df 0xd0a5a6c7dd1c39 0x1d9c7124b63842a 0x2e86318860c96d7)) (q (w 0x8ba643c41d1ce5 0x49c7c8422f8082 0x11062ee8440995f 0x3fbc27a903f1c99) (w 0x37e45a34dab8c86 0x3f045a34df39226 0x36ac6f986291df2 0x3be26d5c9130c86))) (q (q (w 0x3e840f08f711f86 0x37440f088251be7 0x374c4538e1310be 0x165a412c9231216) (w 0x3bec3ac8e451dfa 0x76472b860f0d4e 0x3dac3c48f1a9c3b 0x1e1c5154e2594ce)) (q (w 0x60436382db1e02 0x387479241818512 0x1f744908913104a 0x36d448b87031b56) (w 0x407a515c6431e16 0x18c446385bb0362 0x24347b78dd3195e 0xb41f545bb9242)))) (q (q (q (w 0x36fc41a8759141a 0x27c45eb859708c6 0x1b142dd8f710ada 0x28dc38b86bd0d8e) (w 0x183c42f8fd70a86 0x220c74981d91be6 0x21944128a2b1b9e 0x3dbc6d587dd1242)) (q (w 0x248c785890b0c86 0xfae6da89170e06 0x242446381b11bd9 0x3dbc6e98d991426) (w 0x16ee3a789131e4a 0x37ca412cfa11ba1 0x229c2d888831c82 0x217c41289111ace))) (q (q (w 0x374c1f587790b76 0x242c32189131ede 0x245c38189231e16 0xfae4898d8d1b6a) (w 0x16ee04881050325 0x1c0e62486311795 0x297c6248bd11069 0x16ac44189171cb2)) (q (w 0x130434789130b66 0x353424f8534904b 0x2f445af84e3106a 0x1a3c30e8c490c62) (w 0x20946c949118982 0xfae1f5891b18b6 0xf2412ccb1118d 0x6a4831403d81da))))))) (q (q (q (q (q (q (w 0xd0a076c41508a2 0x399c56c49f18436 0x17ac2f28ef89457 0x2d7e6da891707d6) (w 0x40c6588183118d 0x3a4c3ee883500f6 0x374472c8909074a 0x182462d8d91122a)) (q (w 0x60e1f58db5122e 0x60c5e5cd670729 0x229c6e88f6f1ba6 0x2f2a0c1c9231226) (w 0x244c4538f6f1ba6 0x20925e5cdd11246 0x245c6e88fbd039a 0x316c6c889151b6a))) (q (q (w 0x20945e58908904b 0x24446a941838306 0x24546da89171ba2 0x214a488cc5b1b22) (w 0x2424412860912ea 0x244c6de81831222 0x316c6c8891507d6 0x229c6e88db5122e)) (q (w 0x20d42518e228307 0x18262a88a1b0242 0x17a42f18b3f1df2 0x245c6e88e5907d6) (w 0x316c6c889151b6a 0x20947858182904b 0x2d7c68686088307 0x39640c185eb0bca)))) (q (q (q (w 0x245c6c889151ba2 0x60e1f58c5b1b6a 0x124c3b487dd1241 0x199441a807b09ca) (w 0x2f5c6c0907b0242 0x3be468685511436 0x17b42f585e51246 0x60c48c8f6f0b96)) (q (w 0x35447c343eb83b2 0x183c2b289211ba6 0x4b446389091e46 0x7641f584d5024e) (w 0x40e4749883487d7 0xfae72c81d907d6 0x1b5c5468e6707e5 0xfac6d745518aba))) (q (q (w 0x4172304cdc707d7 0x3be43b4cd0d0df6 0x1f7430685eb0bca 0x182630489170aca) (w 0x343453286a320f5 0x60c2f585e51c62 0xae438948258c12 0x115416c8ae71eaa)) (q (w 0x231c35f8d9b19ee 0x3f5c0d481c71246 0x3ffc30787d910be 0x374c48e88250c1a) (w 0x2464489890d1ede 0x24841f588830306 0xae6785890b0c12 0x246c49186671a61))))) (q (q (q (q (w 0x18c47eb8c491cba 0x3dbc15c85430ace 0x182449081831232 0xd0a15ccf0b1216) (w 0x1a8c24342d981be 0x12ec27a818314ca 0xae42d689168c13 0xae61f588831226)) (q (w 0x3a3443b8f590f61 0xa421f5c5ed0fb2 0xae45a34291852a 0xae64898d8d1226) (w 0x16b62c787471b61 0x1e840968c111211 0x374c4918dbd1ba2 0x60c48c876f1ede))) (q (q (w 0x364448a82b91226 0x5b47ae476f8216 0x186c3bd8e3d0ede 0x37e448d8fb10b96) (w 0x60c48c8f0b1036 0x398a3b7cd91122a 0x187c16b8b0d0bd2 0x3b1c37a8c43207a)) (q (w 0x3a3468d8d790eee 0x1dbc62d42d79a0a 0x244c6ce87dd1b5e 0x248c6dc8ac28edf) (w 0xae40c189191ede 0x18220c1c76f1242 0x1dbc6c889150a6e 0x18c4679860c8c13)))) (q (q (q (w 0x3a343ec8e5d0c12 0x60e6da89170306 0x18263ec8e5d1741 0x60c2e585dd1246) (w 0x245c15c88a71226 0x60e4898b471b6a 0x3e1a15cc5e319e5 0x17a454541838306)) (q (w 0x17a437f862c8edf 0x20963048e8d03de 0x159449c88c914f5 0x5b441287e702da) (w 0x20d60a187e7068e 0x10a242fc5a30851 0x12fa41ac8350b52 0x217c3f3889103c6))) (q (q (w 0x24e44648e5a897f 0x11640b688250aca 0xd1c41a84bf0fce 0x223c2d78890897f) (w 0xe8c0c147e7897e 0x1f9c22c8dcc8747 0x20962dc87e7897e 0x12fc41285b3132d)) (q (w 0x16bc26f44bf8fce 0x1f9e2dc899689bf 0x20961ce820f0675 0xd1c0a3805b1029) (w 0x73480b845480b7 0x1d9c78348358352 0xde41a38147061e 0xdb40d58c869107)))))) (q (q (q (q (q (w 0xa160ef828486db 0x1ebe3d68c890f5d 0x2284453c3d71959 0x2962463c889113e) (w 0x2e2c5a948c98926 0x31a430f8209111a 0x1ddc56c8d631622 0x2fb418c8a6910ce)) (q (w 0x24266768f1690cf 0x2222485ce7f02e9 0x1ac4447490d9212 0xed421382870b5e) (w 0x1a7c74288948d63 0xc42d7888f0b56 0x1ac419d8bbf1223 0x24344468891041e))) (q (q (w 0x5fc534836317da 0x3c5c1b583830632 0xcea358cbb11112 0x83c5df88911222) (w 0x97c5348133111a 0xc640bf836b175e 0x1ac44448f170706 0x2c740f38c96921b)) (q (w 0x9cc7a6856505fe 0x16ac34f807d112a 0x83c09c890d07de 0xc641b58a69111a) (w 0x5fc3588f170266 0x222412f88890706 0x4cc44646b18b46 0x29b41b0490d94d2)))) (q (q (q (w 0x1ac444849118632 0x192c3758d7a8d63 0x88c3a98619054e 0xc4737863d0c76) (w 0x22641088d630ef2 0x41a30cc319010e 0x1dec39286191212 0x3bfc2d1825f1132)) (q (w 0xc640bf836b010e 0x3c5c44886b10706 0x1a741f740879112 0xd82043c17f010e) (w 0x8c56c8233066e 0x1ddc433895b18d2 0x177439b41078632 0x186635f83dd066f))) (q (q (w 0x168c12f81071142 0xdac7898087112e 0x222478b838302fe 0x22443588ab3113e) (w 0x3bfc0318a8e810f 0x223c1e28494820f 0x10946f3833b1142 0x3cb411d895b041e)) (q (w 0x12566b58897113e 0x8cc58e861910f9 0x23f4447807d1e8a 0x83c212833b1142) (w 0x10966b588970632 0x29b40ba84f90a69 0xef447e888f1496 0xd8c2bf87f71142))))) (q (q (q (q (w 0x1094486888d10ce 0x35ac44b84951132 0x168c12f8a69010e 0xde40bf836b1122) (w 0x41c559889f0632 0x222478b83830d62 0x41e34988a8810f 0x3b6a0bfc7cb1d65)) (q (w 0x4ec392442587ae 0x153a24aca6d1e5a 0xadc41c825709ae 0x240c568845b1026) (w 0x40c476f84551eaa 0x12540c18bef05be 0x7ac4b68ae7084a 0xa243e587611136))) (q (q (w 0x21f432187091526 0x21fc44b86bf02fe 0x10bc4448087087e 0x22442d18893082a) (w 0x291c3818894856f 0x224c1f785ab114a 0xade15b88910b46 0x192c32482d5045d)) (q (w 0x1264411867d0e26 0x37244b6889115ce 0x7ac44b861b0d7e 0x1d843bd83471136) (w 0x223a117c8890f96 0x151444a8e311ffe 0x205c53384f30a52 0x1c4417182d510ae)))) (q (q (q (w 0x226c0f588230e26 0x135e6b18182892b 0x1cdc7788edf078a 0x2b9c24a85db0a16) (w 0x81419444f392da 0x223c25784970e8a 0xaac34e83c50802 0x83404a88070c76)) (q (w 0x20b40c188571022 0x398416882e305aa 0x124c310889b0e2a 0x7ac14488230d7a) (w 0x1c9452886a6840b 0xd0c31d839306b2 0x1de410b884b163a 0x21c384822b0632))) (q (q (w 0x8bc5d788931112 0x2a4c14482b71132 0x125e20a842f087a 0xf2c659858d1fa1) (w 0x8142788e24895f 0xaac20084af078a 0x60c42b820d012a 0xb7c17182d50e1e)) (q (w 0x1af4362849705a2 0x226c0f5849309e6 0x1f2c3b080870ef6 0xadc44c822f1112) (w 0x8162178a930512 0xa0c35b80410c91 0x1e8459888110e7e 0xfba106c3d71966)))))))) (q (q (q (q (q (q (q (w 0x8342e582839ffe 0x1c2c5688857112a 0x8ac22882e305aa 0x1dec44d81eb07ae) (w 0xb5644887cb0ec2 0x1e6c41185750b1d 0x60c6ba8e610796 0x2c741a1839301be)) (q (w 0xc643bc82171096 0x1d8414481eb05aa 0xb5636288910f96 0xd643928a511a1d) (w 0x85c4258b1d0686 0x1c3c11583190ef2 0x224c444808705aa 0xadc44c822f175e))) (q (q (w 0x10fc21e8a930512 0x22441028415085e 0x85c16c8a588457 0x1d041e283190ef2) (w 0x176c18587371de2 0x8ac4b68ae7092a 0x1f2c3b08891040a 0xadc44c822f1112)) (q (w 0x8162178a930512 0x10541028eb310f9 0x10bc44487cb010e 0x2922102c43f10fe) (w 0x3bfc342861d175e 0x814343866d151e 0x2c12102c3470e12 0xb347a082178b96)))) (q (q (q (w 0x1cf406280430166 0x215c2b587dd012a 0x2b440d882d1112a 0x1d84228844f0352) (w 0x21fc0bf887d0f96 0xb3410b81928457 0x1cf406280431e26 0x2542b581db0fba)) (q (w 0x29a45e3404390fa 0xe4c5368f131122 0x340a10bc31910fa 0x40c442b829b0086) (w 0x8ac10b83c50306 0x21c3b0841502fe 0x10f421788890f96 0x2a4c21f887f086e))) (q (q (w 0x8aa021c205113e 0x81444f804307ae 0x21c21f843d1526 0x10e2178889082a) (w 0xdfc18780e716d5 0x174c2ea88c281cf 0x85e709886c840b 0x21ba115c0df199d)) (q (w 0x17ca117c86d0b46 0x37fa14dc4f509fe 0x3c42d642b78f1a 0xb663f183b685ab) (w 0xdfe758841518e9 0x22dc3f1825f05de 0x1ddc0e688d71cf6 0x34544d186d7056e))))) (q (q (q (q (w 0x34146e68e5d10a2 0x9a416387bc876f 0x1ddc38e83f8892f 0x1afc3e38c7087f3) (w 0x13ce7fd84e4895f 0x3e142578d1d139d 0x7cc10a820f138e 0x117423887be89ff)) (q (w 0x13fc19d83c90a17 0x26ac1fc828d0bba 0x40c1cf81611db2 0x9ce139818287f3) (w 0x86c3ab850b0675 0xe7c0b083f917c6 0x1ec7ef43f98206 0x1efa1fcc9ab07f2))) (q (q (w 0x941e487e116ee 0x40c1fc81e302c2 0x2eac27e43f9873e 0x251227fc39f03c6) (w 0xfe427f839f1756 0x3cfc0ba450b9fea 0x14d61f4845d08e2 0xe7c10f87a91fbd)) (q (w 0x242a2a2c749202a 0xcfc3bc854504fa 0x142c54d81cb0a6a 0x3744d59015088a) (w 0x13fc4a280fb063a 0x72e1cf83f91fea 0x218451885211969 0x147428b84e487f3)))) (q (q (q (w 0xfe63bb83f889ff 0x72c6aa84c31fbd 0xcf2285c9ab1fea 0x8440c1453583e6) (w 0x78c619815e8423 0xe7c0e5812b0a16 0x1d7419f41cb9fea 0xe7c497450b8e9e)) (q (w 0x15d62d589ae8a8b 0xf2437c845d1ac9 0x8a412a81f30e92 0xe7c3ef881b0aea) (w 0x95654a818306fa 0x54412a85ab1811 0x2040c18057152a 0x9560e58ff513e6))) (q (q (w 0xfa4487817501b9 0x39fc4c98749149a 0x151454a814b02a2 0xe7c03d806f14b6) (w 0x96470181f313e6 0x9540c1805706fa 0x140212ac1cb1fea 0x18746e0863d0da6)) (q (w 0x19944c88bbd0ef2 0x1114343868b11fe 0x13042488d4c8a03 0xc741a0449194be) (w 0x3ec4487877901f6 0x140403d806f0922 0x60c33a8665073e 0xcfc1f4890a8a03)))))) (q (q (q (q (q (w 0x3ec18e80dd140e 0x243c3bc8a5b0242 0xe7c03784911f62 0x940c186750cca) (w 0xa3c04443e98a02 0x26445de861d17a6 0x23fc280802507d2 0x95433286870d16)) (q (w 0x60c7fa8445068e 0xc542da89468113 0xa3e2d5894884ab 0x3a24653842d09a1) (w 0x1ec037828f025a 0x3fd41cf808904aa 0x1a8c6a540898396 0x1c240818f35156e))) (q (q (w 0x329c474815d17f6 0x3fd426a839f025a 0xc561fa850284ab 0x4845cc8cf509c9) (w 0x386c4d643e98256 0x16ac216c86d1812 0x12463e481830246 0x12442d580c9135d)) (q (w 0x2846a28fb103be 0x3fd40e584d50206 0x4ac09081cb1da6 0x419c5ed40c99fea) (w 0x1242268c4c11a9a 0x77c26886650d26 0x13f408180a11a8a 0xe7c090812b0192)))) (q (q (q (w 0x72c044825509aa 0x29ac2ce40a19fea 0x57408180fb0193 0x2247fa839f0142) (w 0x13ea044c1cb13e6 0x18a463a842b062a 0xfe41ff829b0c5a 0x1ddc38e87db1462)) (q (w 0x3fd41cf8089051a 0x18b2044c1cb0bfe 0xffc0a2829b1cfe 0x23cc1f68a3107f2) (w 0x27ca050c39f0eee 0x61c4d74255952a 0x61e570906b0b56 0x27cc042842b062a))) (q (q (w 0xc562ff80a1051a 0x61e0428103030d 0x1be4238846d092d 0x13f410788250792) (w 0xc540c387a90256 0x9544f98aa7010a 0x17fc1cf80a1051a 0x2260e580891fea)) (q (w 0x348a050c0fb1c1d 0x29ac2cd4187825a 0x95618d83c28397 0x9403d89931cc9) (w 0xc56081800902ba 0x574024850b0b35 0x1d5c19f40498256 0x169404443c38e96))))) (q (q (q (q (w 0x32141f6c0891676 0x58401284fc87ff 0x78c13b446d9b6e 0x29743f08b7088e3) (w 0x1a1c604825903e6 0x124673481830b46 0x20402b83f50112 0x111426a88ff02c2)) (q (w 0x78c5a583ff08e2 0x168c0444497873e 0x14060f18ab889a3 0x18413b84911369) (w 0xfd41cf886d132e 0x60c24b81e307fe 0x140404485a30112 0xfb40f18e090fc2))) (q (q (w 0xffe1148cd680c3 0x27e208ecd8b0239 0x78c32187e11d92 0xa4c80c88108923) (w 0xd4421084230e86 0x57c0858a190696 0x94c02b805d0fda 0x1f1c1148b7d1c06)) (q (w 0x39a4432886d1812 0x3b2455c89b50306 0xa343b087e104ee 0xdc2488949097e) (w 0x168c09f8dfd1362 0x40c2c8839f03d6 0x50c32180610202 0xfb40f180890f02)))) (q (q (q (w 0x1b60368182806f 0x185a13bc3191a0d 0x2bcc7a744919e56 0xdc03089af1bfa) (w 0x302435f8f5e892f 0xee455c89ad0922 0x125c0c186870fc2 0x3f24146815f0f8e)) (q (w 0x1bc384839f04ee 0x1844d78dfd098a 0x9de26883ed006e 0x111413b85a5152d) (w 0x16446e684d10112 0x11c44da42778112 0x26aa1cfc4d104ee 0x13444cb839f0b6a))) (q (q (w 0xe7c4c389f6873f 0x37f44d78277136a 0x184044859109a2 0x14e40594037806e) (w 0x9ec17b8a55018a 0x1cc2030c07303be 0x9bc0c140898daa 0x9be2e089d083bf)) (q (w 0x1cc213bca5f09f9 0x16bc4d542f78a2a 0x1ce43a99060873f 0x24cc34a85171982) (w 0x1f7c2a68d8f1882 0x2f2433143b98dea 0x10c421787530b3e 0x131c42390611416))))))) (q (q (q (q (q (q (w 0x266a1f6c7df0dea 0x33044bc839f873e 0x1bd41dc854d07da 0x29c21dcc6e50fbe) (w 0x26aa1f6cceb0982 0x125e44a84718b66 0x13463de8f2f16ad 0x266a133c39904cd)) (q (w 0x1a147c489c9148e 0x3302280c9cf0cda 0xe546004503950a 0xbe4155450b825a) (w 0x6bc13188d68a73 0x388463a89c484c7 0xd841198b1c8a8b 0x23722bac3930632))) (q (q (w 0x20f22c6c8991856 0x30ac1ca88d50b5e 0x163e1a38edd0202 0x91a2d2cd611761) (w 0x10d40d3827b014a 0xda45d885ad887e 0x2ec22eac43f0632 0xe4c2ea85db8272)) (q (w 0x2b4442b8f510b4a 0x6e40d981bf0b1e 0x22fc1b4458f8352 0xc6421f85db1bbe) (w 0x338c49a45a58352 0x7cc02b8cb70f4e 0x227c16f825304ae 0x1f043a587930fba)))) (q (q (q (w 0x39a40c184451af6 0xb1c1628fb30446 0xda46ea824704f6 0x21f478980430632) (w 0x63c2e387c28bab 0x158c71887070022 0x303405e82fb0ab2 0x171e0268047012a)) (q (w 0x2d342b58ae90021 0x30c2ac80108bb7 0x5bc2ed83030f4e 0x171c580828704aa) (w 0x11c026823f163a 0xc642ea804306d2 0x2ec20b7c87d088a 0x6c442b816f0276))) (q (q (w 0x169443f81ab1276 0x8fe0d4858f112a 0x100404a902718a1 0x1e4c6bd45c784fa) (w 0xb042ac85631cb6 0xc0a160c0bb017a 0x2ec05e82c10ad6 0x22340998bb08177)) (q (w 0x2ee05d80910583 0x1b9c47e8b33112d 0xd0c58e8d41113e 0x227a2eac88f0f32) (w 0x1efc44b87dd11fa 0x22442ea874b0ef2 0x1dc0128027111e 0x2ec16080911872))))) (q (q (q (q (w 0x2a4c44a88990632 0x2b472d40bb8b8e 0xb066bd87931602 0x25c16045d59872) (w 0xb342ea888d01ae 0x8fc78985c70176 0x225422281a902de 0x6ac43e858f1276)) (q (w 0x169443f81b110ae 0x223406b8254812f 0x171c4ff83c3050e 0x24444fe85750466) (w 0xe4c43e8f1314da 0xbcc1048fa48177 0x8e403483611526 0x215c04b83930176))) (q (q (w 0x169443f81ab0362 0x22da034c1a90632 0xe5445a85a31d2e 0x168c74b88d6812f) (w 0x2c9404b81ab11aa 0xe540d4827b0412 0x2e6c468409780fe 0x47c54881a90356)) (q (w 0xe5461580971802 0xb9c09f40bb80d2 0x300408f80bb09fa 0xe5461580970a16) (w 0x4fa04bc0691522 0x3d14096835f0aea 0x83c03c8fdd02ae 0xe540d483190206)))) (q (q (q (w 0x21a40d888d08177 0x47c07d815a82df 0x30ac0d480bb02de 0x216a05dca91072a) (w 0x25c05d81b70356 0x3b1204bc0691856 0x378c12380531852 0x3b1205dcc2b1a46)) (q (w 0x30ac0d580bb025a 0x95a0b7c09700d2 0x58442d805705ba 0x19ac1b082231736) (w 0x35b44fd88db1526 0x404094811f11a2 0x16344518e690176 0xe54615831911b2))) (q (q (w 0x2e6c43640bb8306 0x215211fc39520de 0x8fc2d1886f1736 0x47c094812d072a) (w 0x25c0b780bb0362 0x2ee03481a90b1e 0x55c0808c29027d 0x378c123804700a6)) (q (w 0x25c0b780bb1a46 0x11e0d48069072a 0x69c6ef80a91d59 0x3bd445188f9087e) (w 0x6bc0d48319068e 0x2ee2034c047036a 0x1a2412b88d300ae 0x1f043ee88e305be)))))) (q (q (q (q (q (w 0x10f416282c70cea 0x60c11182471baa 0xc6447088dd1cd2 0x2ee3928192812f) (w 0x2f4392808b1915 0x1672045c0950802 0x235c50d808b0a7a 0x357c46a85590b46)) (q (w 0x25405d85e50bd6 0xda454984370802 0x5f40a181a9012e 0x6bc18c806911c2) (w 0x16c4469408b808e 0x29c051806b012f 0x4446a81890ab2 0x3c2f285eb0b86))) (q (q (w 0x235a051c0950802 0x5e42e285a31c8a 0x254051818f11aa 0x238454984370802) (w 0x235a051c00f0632 0xda446a85a3184a 0x23840be808b0146 0x11c0d781a90632)) (q (w 0x3f4468408b80d2 0x3004536823913f6 0xe4c6ef8a3b06ca 0x6bc18c80690116) (w 0x16b43724069808e 0x236421f82a11bbe 0xc6403488b910e2 0x6bc0de81bb0352)))) (q (q (q (w 0x2d8a034c047036a 0x1b92045c169163a 0x13f2051c8d90272 0x10fc1c9857513fe) (w 0x3e0479f800c814f 0x3207ec7dd169a 0x1c140454157a0e6 0x1efc3e0874b02ae)) (q (w 0x67c047408b820a 0x5a469f80af059e 0xd0c10a80250436 0x6147e14157820a) (w 0x2bc1678b67011e 0x1d2c3db8157163a 0x168c2d88998811f 0x186c2588c8e815f))) (q (q (w 0x26a44d789ad132e 0x1de4351907b015e 0x26410a8193196e 0x2c7437585370a76) (w 0x23c7ab87c302d2 0x22c22281050306 0x6a40a180fd1d42 0x144c04680348117)) (q (w 0x26c0828b030ac6 0xd403b822e811b 0x64c19a808d0942 0x22c0068c5f0136) (w 0x414053831906b6 0x4bc27e80fd1d42 0x1a40518139026a 0x50c0dd81bd035e))))) (q (q (q (q (w 0x22e21f81a9008e 0x69453c819f045d 0x37641a982c50e96 0x22c1b08fa91b8a) (w 0x4bc05384fd020a 0xc6421f8139026a 0x6f40d780690146 0x22e0d480470376)) (q (w 0x4147ff8f711419 0x150404b408d8122 0x302047c0ad0e0a 0x1f0c76782cd0606) (w 0x23c58e8b010312 0x179462f8c4b169a 0x2442e38a93011a 0x4ec46a88d1020a))) (q (q (w 0x22c0be8ec50266 0x6f40d780690146 0x22e22281a9008e 0x22c4518139027d) (w 0x11c0d781b500d2 0x1a60da813e808f 0x113c4b684850cf9 0xf7416f8add03ee)) (q (w 0x227c43e87610d7e 0x225c547889b0816 0x654031834700d2 0x111462a8885184e) (w 0x10fc75a8e690306 0x1d2c5374069808e 0x2cd41a982ad050e 0x25b47aa86eb08b6)))) (q (q (q (w 0xb7c22286bf0cfa 0x28844d681810306 0x309c03186430b46 0x3ad40c1844518aa) (w 0x10fc7fc88850e4a 0x31540318c530632 0x24dc3438885126e 0x10fc75a8f3d0306)) (q (w 0x195a045cc55110a 0x21bc0b8819f00ee 0x1c945d881bb0116 0x4e409784fd00d2) (w 0xc64092843f1ff2 0x3b12045c0470352 0x2365d8808b035e 0x4046bb846d1649))) (q (q (w 0x6a418c808d072a 0x280419d408d808e 0xd6421e8a93163a 0x409c617833a811f) (w 0x18c18c8d77163a 0x1f0a04bc0cf1bf6 0x6343a58f530dfe 0x395c00940a39a7e)) (q (w 0x19743ee86a9097a 0x34643e08793174e 0x100458e87010f86 0x23c04b835b0146) (w 0x23406780d71bf6 0x11c03181a90632 0x6d40d5887e811b 0x23c65e887c811f))))))))) (q (q (q (q (q (q (q (q (w 0x2340d5813e812f 0x3e52046c08b1d8a 0x1f746378bbf0c0a 0xc646bb8dcb163a) (w 0x28e0488dfb00c6 0x170c37f87950f85 0x2442dd818918be 0x2e9c263862c814f)) (q (w 0x2c7438087c30f26 0x28e051835b014e 0x215c61c80430b8e 0x6c4446893b1e26) (w 0x11c0d48445035e 0x23c09d81330bfe 0x22c046812d012e 0x171c54980a2811f))) (q (q (w 0x23440be81051872 0x4ec04b808f10fe 0x22c046812d0266 0x22e02381a9088a) (w 0x2b4446c81af1129 0x23e0968139011b 0x22c04781bd0dc9 0x23e045808f1762)) (q (w 0x62467d84370b85 0x2c941e18c6f185e 0x4046bb8dfb163a 0x30ac1ca811f13d2) (w 0x6a42228319011e 0x23e045804700c6 0x28e0dc81b31145 0x28c4d981ab1171)))) (q (q (q (w 0x22c1a381431856 0x3a3c44a40a3811e 0x23c05180a79ea2 0x37c4447408b8116) (w 0x1a444f87031122 0x6d444b840b07ba 0xc641508f2d00c6 0x29c62a88850116)) (q (w 0x29a047c047012e 0x22ca034c09700d2 0xb7c0348703109e 0x23c43e88c11406) (w 0xa8411180a7110a 0x60c0318319012e 0x1a6023808b1e5a 0xd0c62f874b1d71))) (q (q (w 0x13f404c82150326 0x2c2458e872502ce 0x10fc7fc843b0346 0x1c0c469408f8632) (w 0x23542d185af11ae 0x235c48f88d2812f 0x2c2d185af0956 0x64c2f585c311aa)) (q (w 0x234a005c0630312 0x168c46b85b114a2 0x254005872511aa 0x10dc21e8a93163a) (w 0x3cb418c809706d2 0x6a4045808f02fa 0xfba005c047035e 0x22442d188930e06))))) (q (q (q (q (w 0x24ec18c804306d2 0x2c79685ff02f6 0x2e03480470116 0x23e1a1874b19f5) (w 0x285c668888d042a 0x215c7e3809516da 0x111444a8f13037e 0x2340b481a902f6)) (q (w 0x17bc0474097963a 0x251408285bb042a 0x3f1c04a8cc1142e 0x25c0dd81bd10e2) (w 0x10ec3798169163a 0x2c046843f1ff2 0x6a4222831900d2 0x56a005c0470116))) (q (q (w 0x56a034c3950202 0x6a4045800b072a 0x540d588d0811b 0x1a4046810301f6) (w 0x2c61583951a0e 0x6a418c80470116 0x22c42d1906e8017 0x11e33780d4802b)) (q (w 0x1a620287771bdd 0x293c045c2a31621 0x1f6443b8a931766 0x16cc46a408d8eee) (w 0x2563f1876e811f 0x28fa04bc78d18b1 0x1f7430640998eea 0x29e34f81828147)))) (q (q (q (w 0x27d2057c03719c9 0x1acc4a940c18cce 0x3560ea892c819f 0x3f8207ec12f0d69) (w 0x1dfc35d410586de 0x4ce21882ec825f 0x3b8a09ac4310919 0x1dd436f4157806e)) (q (w 0x5e618c832482df 0x3cd20bec57f1f71 0x1f3433e4181872a 0x67e3ee8ff2830b) (w 0x40720d2c7731671 0x1abc22d41bb8702 0x6fe1ba8670837b 0x2daa10ac4a32001))) (q (q (w 0x1ab4365423f8706 0xab60d7837684ab 0x41fa030c00900c1 0x1e0c50442c186fa) (w 0xb3e2418f30859b 0x332a173c3791aa1 0x76c30842ed8d5e 0xcd61eb8504864b)) (q (w 0x3cfa149c6ad0525 0xdbc06343538856 0xd6639d8832818f 0x11d2184c3790611) (w 0x754663435b8d1e 0x5c60e2817086df 0x32b20e2c7d70e59 0x1f6416b43758702)))))) (q (q (q (q (q (w 0xdde33c84ae85af 0x221a1c0c7851a71 0xeec1e1443b9582 0xeee3ab874b163e) (w 0x60a178c2f10305 0xbd40c142f385e6 0x82e105818285eb 0x60a104c2090305)) (q (w 0xbf40c142e585ca 0x116e34d818285fb 0x60a23ac6910305 0x1a540c144838d3a) (w 0x123634b8182890b 0x60a1cbc3970305 0xbfc0c1439d873a 0xba6174818285ff))) (q (q (w 0x60a12ec25d0305 0x20c0c1407f80fe 0x21604281828107 0x60a03cc0790305) (w 0x1c40c1407580ea 0x83e107818280e3 0x60a1cdc39b0305 0x8cc0c143938726)) (q (w 0x8d611a81828467 0x60a11bc2370305 0x8ec0c1423d847a 0x84e10981828477) (w 0x60a03ec07d0305 0x8e40c1425b84b6 0xe861d081828473 0x60a135c26b0305)))) (q (q (q (w 0x9c40c1426984d2 0x60e136818284e3 0x912124c24d0491 0x9341234245849a) (w 0x87e126821e848f 0xc02110c24d0441 0x9341d5426d849a 0xc1612683048603)) (q (w 0x1a8a181c24d0605 0x9341d643ab849a 0xea612683a8875b 0x9c2126c24d0749) (w 0x21427443a585fa 0x250411c884c8957 0x21405384e8895f 0x5440a9827289d3))) (q (q (w 0x54e60a836082a3 0x2cc2282c2c30489 0xe5c1d245138b96 0xe6c04281de874b) (w 0x15661cd8df68a83 0xa8421f8e171cd9 0x1d406242a18272 0x13f22b1c09305e6)) (q (w 0x1d5c52145758472 0x16366948ac7169e 0x10fc1b4875d0b31 0x13042dc89a68b1f) (w 0x16722d2c8a1209e 0x16943aa87c30cb2 0x30a22d2c58f087e 0x33e42d6c7c30cb2))))) (q (q (q (q (w 0x163e21f858f0b4a 0x196c33182450909 0x91670886f50ea6 0x11da2d2cf5702d1) (w 0xba414345c5873a 0x8e46d245d585ea 0x151e2a385f68bb7 0x3d0a2f7c3d71ca1)) (q (w 0x13aa2f9c2130946 0x101a2fbc085014e 0x29412344078fae 0x1f0483c87be814b) (w 0x1494015863e8c23 0x57c09484fc8057 0x139c27e452588ca 0x1b427e44e78a4a))) (q (q (w 0x3e427e46198a4a 0x75c6c18ba919ce 0x22d231fc12d0732 0x257a32bc8b30b5e) (w 0x39dc4434659924a 0xe1e1c388f08cb7 0x1f2c4e783b912c9 0xe8c0b0465d8f8e)) (q (w 0x394a333c9651536 0xb9c22a88710352 0x2dcc46c8cc1083a 0x297c2608a6508c6) (w 0x253416f81bf1392 0xdac1ca83a103e6 0xdc4b2833f0686 0x6a40ea8fd88cd7)))) (q (q (q (w 0xc744e7833308da 0x259418c894d06f2 0x2a1c80a446d806e 0xc2443881d5158a) (w 0x1074236833b0742 0xc64509894d11b2 0x3edc4e7866b0eba 0x2b12335c03712ca)) (q (w 0xc2443881d51cd6 0x1074236833b0742 0x253446c877f06f2 0xc343ae83191426) (w 0x11b601b89651f6e 0x271c743837713a1 0x27241118a4714ca 0x1a1c16f81bf04a6))) (q (q (w 0xe541d081f3129a 0x11b419f834306d6 0x25944e7866b0b96 0x49c6f5433f806e) (w 0x6a46ba841d11b2 0x3edc4e782df08ae 0x27b454e437786f2 0xddc1d088530352)) (q (w 0x1fac285894d06f2 0x3edc1e284050802 0xe821bbc03712ca 0x2b14429810b0236) (w 0xde4173887103aa 0x13544e5897f0efe 0xdc4b28fb7139e 0xcec12382088237))))))) (q (q (q (q (q (q (w 0xe542858bed1d12 0x253467f812d1686 0x271c7c488d90236 0x1ddc3bc8a1313a2) (w 0x46e1bb833f0e9e 0x32fc1b1843d048d 0x1bc27e8a5f0642 0x4b40ae807b010a)) (q (w 0xf5c66289d080df 0x15c0ac81a908ae 0x287c1238257058e 0xe0c16f812d0446) (w 0x273c037839b0d0e 0xcfe31f89651f6e 0xf5c0c88e8713a1 0x26c22b8035078a))) (q (q (w 0x33040d481550942 0x326c5098a0f128a 0x10f4806875d0642 0xe0c0968e7f0502) (w 0x1bc1cd82df1f6e 0xcfc31f8965139e 0x33047438a9e8137 0x1d7418f8c9b050e)) (q (w 0x10544e8900d0ea2 0x115c22a83c507ae 0x3edc1c1812d1cfe 0x11a0aac63f12ca) (w 0x283c562857f01fa 0x55207ec12d0352 0xe6c16f900f0136 0x259407e89cf00de)))) (q (q (q (w 0xfcc6c3409b8c7e 0x1ef44a187eb0a2a 0x330432a84a109fe 0x1d3c494836f0ade) (w 0x299412089450eaa 0xcfc52f8b430982 0x39fc31f809b06ae 0x26e6ae806f025a)) (q (w 0x2a6c0ea82e710e1 0x1ae446c40fd953a 0x111442e810b024e 0xa444084155929a) (w 0xcb4082858b0d6e 0x10844e48a47138e 0x1aac08a8229044a 0x1d944e5897f06a2))) (q (q (w 0x199c1b9830f0efe 0x554085901500f6 0x14044e7894d01fa 0x27dc4d5811b0136) (w 0x380a082c471112a 0x297c43889c905c2 0x283c56283a300ae 0x15e4e7815b02b2)) (q (w 0x15c093810511b1 0x273c07e815512ca 0x26ac08d809b129a 0x416238889513ee) (w 0x15c120c10b025d 0x273c07e815512ca 0x15e111809b129a 0x41204dcb730a05))))) (q (q (q (q (w 0x27dc4d5811b00ae 0x3bda02bc471112a 0x11c444a80571cb2 0x3a0427e405793ee) (w 0x130c27684a1202a 0x29c0428a850aba 0x39fc6868bf881fb 0x17da082d01509fa)) (q (w 0xe8208dcd0d1ff6 0xcc0ef81558d56 0x1c842a642818216 0x55413842918e52) (w 0x107414084ed0522 0x42c09688d9129a 0x46c2be8e7f1426 0x21477b8667020a))) (q (q (w 0x27dc02b80fd014e 0x3302082c471112a 0x130c73f85f70aa6 0x225407e81050256) (w 0x41602b89f708e2 0xcc5068aad1731 0x3bdc34c8493005a 0x2f5c27584e5128a)) (q (w 0x154c5fc89290be2 0x118c64d8a651272 0x2532019ccc11a1a 0x42c09689c90582) (w 0x2dcc73f84ad0982 0x12b430d8d3c8237 0x13cc4e38a571392 0x1ec2508215160e)))) (q (q (q (w 0x46c0969015129a 0x11bc4e341558aba 0xdf433a86d1042b 0xcc412b42818452) (w 0x259418482dd153a 0xdf433a87c51dda 0x12b438482810452 0x13044e484c309ee)) (q (w 0x22540aa8ea510e2 0x11c6cb8a128503 0xf5c16e87cb08ae 0x378c4b2836b13a2) (w 0x253431f806f080e 0x3a9427b88710502 0x167444a81550986 0x41408d803302aa))) (q (q (w 0x15c4fb8471112a 0x3f40aa859c820b 0x6a415080468503 0xf5c16e87cb08ae) (w 0xdac1aa896513a2 0x1bc31f84071a46 0x13dc124824710e2 0xa0426184c11d4a)) (q (w 0x3302023c0fd02aa 0x3f65098f290afa 0x330468685530bed 0x1bf43e140338066) (w 0x1304096824b08d2 0x2dcc73f879304fe 0x41402380330afa 0x11c444a89f700ae)))))) (q (q (q (q (q (w 0x1d3c4e04033873e 0x11e3218b43025a 0x359c01b8e0d12c9 0x6ac1ba405786fa) (w 0x2d3c6758965139e 0x11c3ae875907c6 0x15c4a68b43025a 0x30c44e340578cba)) (q (w 0x2594347810587aa 0x24a40788b4f150a 0x2d0c09680470eba 0x46c5328cc114be) (w 0xb7c75340478982 0xf543bb8455012e 0x6ac1be8c47078a 0x1bd46664155883a))) (q (q (w 0x5543e28fb70d26 0x2c547df89428493 0x9244b28ebf1f06 0x15c4e88047129a) (w 0x1304660846311b2 0x16bc4cd811b14ca 0x26ac01988b913ee 0x1dd45ad8096808f)) (q (w 0x15e187837d1d7e 0x1d9402b86c313a1 0xdc0788a45138e 0x9047c8405792ca) (w 0x266c4b2803700ae 0xd202bc9c90452 0x40c10a802b0436 0x1e4425684a11c52)))) (q (q (q (w 0x1d3c3ac857f1252 0x284c09b846301fa 0x1b5c515402b8452 0x1f147db80970aba) (w 0x3f63bb878d02aa 0x24e44e78fb715f9 0x274471480fd1982 0x23640d5841d02fe)) (q (w 0x27241be80570056 0x91a015c99b0236 0x30ac6918b591a4e 0x4b47c884f51bc6) (w 0x2640824057929a 0xc346d840998eb2 0x146c04c8d9881fb 0x1b5c45c80f10f56))) (q (q (w 0x2663c6812d1f22 0x3edc04c874f1b31 0xf541c584510f8a 0x91c80641059172) (w 0x1b5c04c8e670ea2 0x4b47c887d70aba 0x3edc63f411b8f1a 0x33fa0aac38b139e)) (q (w 0x1f5c04c811b0e9e 0xf540aa8105082a 0x330c78840999172 0x6a40d588d9087e) (w 0x416c4e8878d0132 0x253445c838b00ae 0x1f142ee876c80af 0xb1c46287bd13a2))))) (q (q (q (q (w 0x1bc3ab8b5d048e 0x2b1c5a780f1070a 0x259401b8399085e 0xac4a6812d00ae) (w 0x22e44fb85af1336 0xae02389ab0066 0x1bac3a28cdf0f85 0x8a43c1845f1a7a)) (q (w 0x253406f8fda808f 0x49c697815d062a 0x253202bca130eba 0x26607883d512ba) (w 0x29ac02b83a10736 0x16bc4cd80851e52 0x1b9450984630afe 0x190c01580331172))) (q (q (w 0x198202bc8d91356 0x266a082c4c5047a 0x27dc2d784630982 0x236402b89c91356) (w 0x46e168826880af 0x5740ad807f03d1 0x266096809880ff 0x13b45ac851f017d)) (q (w 0x13d405382ff04e2 0x3f41b140bf8abe 0x3edc1c18451082a 0x3f4727894c81fb) (w 0x3e440af81e9017e 0xac2d7899b010a 0x1dcc0d58195088a 0x15c4d5809901e2)))) (q (q (q (w 0x253204cc0331172 0x3c404c839b1c0a 0xcc45c802b0ee6 0x2fc0f440999356) (w 0x2fe0428f9102be 0x7a407ec2ff04e5 0x2fc80a8d8b041e 0x16bc4cd8085014e)) (q (w 0x15c0ca84450066 0x2fe01583a11356 0x25120aacfb7188d 0x3a2408180fb0472) (w 0x5544a6812d00de 0x26405f8fdf0742 0x15c01580331172 0x1d740e540999356))) (q (q (w 0xcec19e8103028a 0x84463e40bf8142 0x13fc2af87b309ca 0x4054535807f1f22) (w 0x214c0f480bf041e 0x2842d7899b010a 0x27441d0878d0eee 0x2641e283dd07aa)) (q (w 0x111401580331172 0x27dc4d58057032a 0x4a411c8ac680af 0x11ac0958f9080ff) (w 0x10bc21584310496 0x347204cc7df0772 0x9cc04c8477053e 0xbf404280a704e2)))))))) (q (q (q (q (q (w 0xac1cf83a30fbe 0x2664fb805712ca 0x5560158085073d 0x266c24684c10135) (w 0xac71c89ab0b5e 0x140a04dc15513ee 0x266c24684c114ca 0x26c2be89ab0b5e)) (q (w 0x26e0aa89f70056 0x14dc018846702c1 0x13ac7c88cc1202a 0x1d541d184ab150a) (w 0x11cc0a841cb8afa 0x5740af8e4d005e 0x72c2ca84bb14d6 0x72e2bf87550746))) (q (q (w 0x119c2398abf04d1 0x5740af8e4d005e 0xe8c2ca84bb14d6 0x1e92017c57f0eaa) (w 0x9064e887c70bba 0x25347268ebf04dd 0x1d544b28037025a 0x22e44d580f10b3a)) (q (w 0xbe4b2802f006e 0x25341208ebf1775 0x13d414d8f91025a 0x1d3c0e58483005e) (w 0xdc45c897f0eaa 0x26ac4e489cf12ca 0x9cc2418214805f 0x12b40698c0b05e2)))) (q (q (q (w 0x166c5a782230466 0x4b4037807f158e 0x27441f1895d129a 0x22e44d580f10746) (w 0x10ac63a40d3806e 0x266c01780d31d7e 0x26c4e489ab0b5e 0x25944fb809902aa)) (q (w 0x72e02b80330056 0x10bc0f98a411299 0x1b8c63a85230556 0x72c178819b07fa) (w 0x34c75f86291982 0x16bc4cd802f1936 0xcc45c89ab01e2 0x5544fb80370056))) (q (q (w 0x259404c809b1392 0x10bc4dc402b80ae 0xae0158496805f 0x176a019c0f11315) (w 0x934081405794d6 0x33c204cc15902be 0xe840b0833b0352 0x3c2204dc103041e)) (q (w 0x83c19d40d38222 0x15fc53541558206 0x57c0368ef68337 0x3d9c0ef41cb82b6) (w 0x132c138421584e6 0xa1a120c36706ca 0x2a4c18f83670466 0xbd41394249986a))))) (q (q (q (q (w 0x9fe1ac87a084df 0x9c2140c2111305 0x182148c23b090a 0xc845a740618126) (w 0xa7e1e78fd08537 0xa6a0dec1bd1c4d 0x200c0e0429b823e 0x3f2150c3dd0796)) (q (w 0x13c123407580ea 0x34cc17c85731816 0x10bc23b813305fa 0x1be4119817881fb) (w 0x1454733417987ea 0x1b5c04b87ab15b2 0x40f218fc7770f1a 0x179c56f8c431f26))) (q (q (w 0xcb6703861e8643 0x2124198c5ab12c1 0xe5c07e433f9c0e 0x1bd40538ed681fb) (w 0xd5617e87310e6a 0x88429c85ab0899 0x1ec428a852306aa 0xcfc36b83f9012e)) (q (w 0x16da1aac3311092 0x14e404f8569050a 0x2242142c2f90442 0x16ac45a89492042) (w 0x14e40f98e7f0242 0x29c39a8569013e 0x1b642f38f71050a 0x2de447b840905f2)))) (q (q (q (w 0x4c63a90611a3a 0x4d442480b306aa 0x1e3427e8331192a 0x1aaa009c33f1272) (w 0x1f140858c75082a 0x259c6ad8968813f 0x343a780971092 0x24e43c68e7f0b32)) (q (w 0x347fd8d42812f 0x1e44f980a71cfe 0x27c2db8939012e 0x2d41778013067e) (w 0x1f1401587d30f9e 0x366204bc02b051e 0x342c198409f8afa 0x25e01587d3012e))) (q (q (w 0x342c18d1d1d8d 0x35e43bb8d13063e 0xcfc49c861f012e 0x1f3c05a82ef0026) (w 0x25e3e2802b0fa6 0x21246c782f70f61 0x153400686d70662 0x1f3c00980970dea)) (w 0x1f4c05a82ef1272 0x9c7c50056 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,9683563503006389360226722564636575695824484450308),(3,723417223406470028341888600786827444459196550931682623492),(5,100609676443681),(6,119860593524869),(8,119860593524871),(9,1139543211909365889),(10,100615582834820),(12,3837174995301750185989),(21,1835104),(23,968380035038740532),(25,3726625144595340927005),(27,12953264180),(28,31434137561511938664620039),(30,2393537284609615510740887507550229),(31,31435871780643096209276935),(33,860288144343277592),(35,75561701112590903290552361),(36,64986699608804486940778548),(37,8449572657244570042420),(40,896320791733747847),(42,64987179143083960426365063),(43,4361215772298241763754104604098600),(45,1182081065117144116862471870495795931863203844),(48,7121222422059109458053),(49,127008962437172),(51,14362001472),(52,139103321694260),(54,84121834545192),(55,7933005276387560595604),(56,110510113611816),(58,72846340749784110129520680),(60,84121834528808),(62,110510113595432),(63,869295343665209384),(65,110510650499112),(66,110511187370024),(67,105563317280792),(68,77380144857962414540718253),(69,73753219599961215282290740),(70,1139534413132390452),(71,10603446297),(74,1139543211977056444),(76,475423987114025727991257014313),(77,3103545429250897359736056110809128),(79,120410953146521),(80,9002857885865545457716),(81,132506252443856),(82,69519654846967387146805289),(83,132506789158952),(87,139101173350424),(90,16979599447),(93,66497856775238580838645812),(95,4949440318263359537120668953026612),(96,508963389520404559),(99,35062759942494163139207209),(100,968384430870773892),(103,864761505588797493),(105,144290691023950803611259265665017258754052),(106,707149264204210309),(109,14363025563),(110,968358592548855860),(115,292764215905853465),(116,1013416031312281672),(118,5192853996539906666244936764457016),(119,3726494533608875991045),(125,84122639949876),(126,77380144821913824970334248),(128,86321931657268),(129,84122639835188),(130,8781695141206379520040),(131,1085498367583903945),(132,702643465285042229),(134,3800277006303482863641),(135,1153054009650938015),(137,391847256200241171),(138,35665377961693286171402247),(140,3209985700644520271879),(141,6789149506832339181608),(142,60755311558117602966560820),(145,131954348261448),(151,30240126844950),(152,7933005262641920245812),(153,1085473625686343855),(154,137455128289455),(155,118210990170247),(159,14362574876),(160,3732416506929425307239957278457912),(163,1491011),(168,70124191530241297738801192),(169,9445804926916558774438),(170,6936804518167793008680),(171,1085473616692674584),(180,783720903834050612),(182,140754468741339),(183,9335137995816192155848),(184,5866771765253463220276),(187,981889732597473426),(188,869298644212678696),(190,8486470661089399333011),(191,4611978786491785797661),(192,896316941429547060),(193,8560081975006121230376),(194,4612194985665198825513),(195,968374536943902772),(197,5111761502976050173704969630416949),(200,544759510679549850211432243333),(205,968389931851899012),(207,132506252140716),(208,64985666478546918411731078),(210,3136216739298283003933),(221,4612194960923569856553),(222,1427417854162500325329893025598483199431131180),(223,4169428067157797052452),(226,9335137999664952705213),(228,4722929496601989185587),(229,554652754091217888948104462376),(231,8301940153461960220805),(239,8560118003803140194344),(245,548888),(246,138554573168781),(247,626470203914094998882981691544),(248,77380144857964063808282807),(250,4611938249146934599721),(252,382836208453361669),(257,10773132750418941878276),(258,138548934877277),(259,10773348927599370608644),(260,95118829191208),(261,95118829854760),(262,6428518513115074081136790220041037025819552384250838971170860),(263,90718635196456),(264,125905154768936),(265,125905155432488),(266,574473698252265853157117050920),(267,43525941701098019421093917),(269,125905155432500),(270,77380144848955216427032752),(271,1026915284114505769),(272,1026911433608568873),(277,4706086063828043109901937246928949),(279,14362476560),(280,10847144912193109417990),(281,100617059360808),(282,96218475716648),(283,127005338427432),(284,100616522227752),(285,127005875298344),(286,127004801294376),(287,292763116192899092),(288,574459795568374739730846253096),(289,37783101119884783947874329),(290,77380144826420172974047366),(291,1035923583015108649),(292,828762948294066216),(294,864792845494951977),(295,2596440618177932288820118603341865),(296,26587663490833593170085259791365873673),(298,33853944789819433645621292),(301,128104313167912),(302,101716705206312),(303,117653516066873),(304,70125372288514442816274564),(305,633900865873871284634629971993),(306,76473450493253093336817872),(307,7932969250889076621465),(308,6789194543930004275240),(309,8560118009300832780328),(310,7084346957107567919145),(311,72846340749789059206938664),(312,8560118009300832550952),(313,8560118009300698333224),(314,9445818460806728720560),(315,8523364146484884848772),(316,32038858770779428822024222),(319,3853974775127086413913606515638332),(320,8449437548705657290792),(321,1013430872974753937),(323,12483674284),(326,138548733771828),(328,72846303856306410151280680),(329,309519165997400627436425879556),(333,106115154256019),(335,4612208468423514431508),(336,170158797678685654460486787048509582540816),(340,138554371768461),(342,4722659247085215539225),(343,2596440614552556958168967318724640),(345,9335138000213970231380),(346,17614360195764928077464281604348329988),(347,1139544861982859484),(348,139103322218702),(351,515045321926098099812703469702),(352,463909248217456662),(356,292185283408942786960655982628),(358,31435871654542306642804758),(359,262470492258846274375459053572),(362,287229897544312133290786463773),(363,76473450448213247832621108),(364,9335137994716412035158),(370,106114751782952),(371,508942495712010257),(372,132503030849576),(373,8855450571411964747933),(374,274853519207739438184538759212),(375,14362353750),(376,106114751766568),(377,97318390079528),(378,132503030833192),(382,132504104607784),(383,132503030603816),(384,864792845495762985),(385,8855301943827497320489),(386,8855234388183684874281),(388,4722659247084745777169),(389,576529479968325724),(393,36876591452319023966363667),(394,569517405434966517594215981108),(396,12282388532),(397,12550823988),(398,12013690932),(399,1153060609002676276),(400,77380587494244092994830493),(401,9003029034749436321939),(402,1153045214430208145),(403,37782658488096809248170013),(406,1139543212312780988),(407,1139543210634780829),(408,12885696576),(409,101716839407668),(410,38690238400111058620948500),(411,4722929492202399170589),(412,132505044263071),(413,846777896022474804),(414,9002857885867223318580),(415,1139543212244607040),(416,9002839868169239298100),(417,9002857882567748780084),(418,563003283292266521),(421,279253966913847318),(425,140752186777772),(429,623995533130305763731834478725),(430,968382783818195111),(438,4722659247085551083549),(440,391847256133115929),(445,4888630234908134133606983519248409),(447,633901769394864573678958665757),(448,2150192940043835355005619037085725),(451,4722929483404158410777),(452,1080969473349263401),(456,15436791927),(457,101717106917416),(458,101717107744820),(459,106115288719400),(461,101717107744808),(462,106115287646248),(464,101715093651496),(465,106115288473640),(466,72846340790326953545629736),(467,864792845495762997),(468,833265996822650921),(469,1080992019110461481),(470,864792843481686057),(472,59380540940356),(473,445108944398547324652849686289373655826470),(475,76473450434696397474938945),(477,1130504673217904692),(479,1153054010858741905),(480,17181401243),(481,1130506872912248884),(484,1130504672546816052),(488,4722929496600915435549),(489,3726535067654991265837),(492,576529479028670515),(495,14905446626656480772125),(498,4722929494951647879197),(500,35727221625628917193072515927422074932),(501,139104060448925),(502,132506655056073),(503,1638552),(504,139100906020916),(506,106115557072948),(507,106115556941876),(509,1753113),(511,33249297426071185527218198),(513,139100905906228),(514,139100905775156),(517,138546787024920),(518,4612194980716792520733),(519,1085491219952541841),(520,1135011021691519029),(521,1153045213624377377),(530,2596457948433226941124874688987189),(531,12819341489),(532,123709421002838),(533,12953575596),(534,39881464619502530320583041452637585449),(538,7932924204995587580049),(540,8302003217600840179862),(541,900819991233470518),(544,4612235519710038859805),(547,132506252443855),(550,106114415722580),(553,6789122480837670002741),(556,1139534415212847257),(557,132506789388328),(561,118210788843673),(562,828750302635253896),(565,77380144830927622167339181),(567,56631627399206),(570,128108608659496),(576,4612194980714980483113),(577,128108474212392),(578,132506789404712),(579,8560316185279173566662),(580,139104396026076),(581,108311694327940),(582,128108608430120),(583,116008275722372),(584,42539920811642829751302501847222395016),(586,14342679847187922611951129221282189888400902160408),(590,11953868503918762827780),(595,38688024556629534756306975),(596,112163609419908),(599,58034601211620937035071528),(603,12027664488512367419398),(604,12027736546106405347334),(607,139103321989175),(614,131954818023509),(615,1035941177416278150),(616,42540367064277259432560734177015037984),(617,1035945575865442438),(619,1031427681042202664),(620,1153054010859241632),(622,123709756547255),(623,1245257),(624,532371647621369681289438625895),(627,57430765657760713921413252),(628,8892235975917911089192),(635,923324245542609030),(637,127008022667396),(638,9798992004),(642,860287595594170409),(643,1085494519158644788),(645,968374536742576180),(646,174243349399718715085775684997939405914156),(649,66797874463174074076405780),(652,123708816752781),(658,6789226065828122787972),(659,38690238206451325834862609),(661,4722875449008145948743),(662,4722875446808518713392),(663,11693407049047375738404850135859177904093666836521),(665,508942496181723153),(666,9002857885867222401061),(668,72846488364282292471103628),(672,70125113953016125653721128),(674,77379148526595407398748221),(675,38689795628728538640941087),(676,671110017394835484),(677,4612194980715517452305),(678,17181819099),(680,77380587633869975967047837),(682,8560329695528098078856),(684,7932924208294592192552),(689,7674624745369370665000),(698,824250550828695592),(704,109964048375872),(705,9335151503865624060082),(710,69823399051995723915796630),(711,76170849999858227689472124),(720,15099961385),(722,9224304376546313084980),(726,75566387090054763003568281),(731,1245281),(733,66497856775238581174181940),(734,7099160311711353645711970716319774),(736,562980193548083220),(737,995397782834733202),(738,77378373754336014173110312),(739,428375616455404435738861903924),(740,9224385467181551575197),(745,85770296369245),(746,132503634845736),(748,7933005276387560652953),(759,562985691240636436),(761,5111761501465224981105808101122088),(763,8892267502764704342056),(764,122407650373614628820762655),(766,1085494518890438832),(769,2150098843603716459575852614696964),(772,139103322210505),(776,140752992059564),(780,55617339931263982550155304),(783,15436906723),(785,5940428088225068154928),(787,4280113056093489889316),(788,140753596367067),(789,1103508366973059272),(790,14631420108),(791,117657945423957),(792,123709689569481),(797,1062977070777794724),(799,968380035038945433),(800,1071984270166614182),(806,122407539720160235898421252),(807,4612194960923569881133),(808,7181353014),(809,1153060607592603709),(811,13423050780),(812,13423345728),(813,9335065917326264549400),(825,109408320004134),(827,720660062951104521),(829,9261130317296189997108),(831,131956697792617),(833,3800484189480675614761),(850,1049465172316979241),(853,34088551882774),(859,14647097636781151133702),(864,35063018201414797586178116),(865,562996686356914205),(868,292764214899236889),(870,37480832969660160073408558),(871,13429788191944442740780),(872,5192893614852330425111442339733542),(883,1135039063399170220),(884,1135037413527748780),(888,529899092125700871961054986292),(889,8080529676185585819798),(891,7932757550916841160728),(892,106115557081140),(899,1080995317645164718),(902,562980193548083225),(911,1085494518890438849),(913,8560302678328783478967),(914,86321663098932),(915,1753240),(919,680079281552269343),(923,576529479028670524),(924,1044962122311327951),(941,6715326495144419696774),(945,1085491218744598681),(948,77380144767882725345034441),(949,532375879525924735474849742900),(952,1013429776952729684),(955,16980549684),(956,16443547700),(965,37783470270965980770877486),(967,119861130412236),(971,846777894947946533),(974,1153058959533727916),(977,170159961016855766687563384671111456374790),(978,21270183513564692538113102577437835293),(983,633901773896676373164203671724),(984,1153060608667254972),(986,382838957366747161),(988,131955757547605),(1002,4169450606599229415441),(1010,14362542167),(1011,13422460953),(1012,1085491218744877215),(1014,1787965337157812228),(1015,3732416506929019379756508645818400),(1016,14352044306644888641580),(1017,1823994134176776196),(1018,139103590686877),(1019,7748326147773932134452),(1022,77380144830940816575168676),(1023,3318043),(1028,8032151153479330467182651615068192),(1029,3252519),(1030,68009087836734262797844625),(1031,14352044320389790793794),(1032,1783483730447679532),(1034,1819512527466643500),(1038,17181425787),(1039,6612323053149102333850735174090793),(1041,279808000370424893023302664236),(1043,1085494519158989001),(1044,3318087),(1047,3318111),(1048,14610298737421724516418),(1050,37388878215768879168136834541095936048),(1055,1013420427614232669),(1056,38689795484595756835479569),(1057,3285357),(1058,576529477887762492),(1059,132506654875838),(1060,139104395731133),(1065,7933005276386017091636),(1068,1013398437112283152),(1070,497709930947399875603196969013),(1071,123709421002837),(1072,139101174472756),(1083,16980385982),(1088,14362542165),(1089,21269676334469964804663786143102418950),(1093,495452590638030889),(1102,4612194981816908029993),(1107,37783101119882585729998880),(1111,9445872506202152755387),(1123,5111761489373125333297985935900696),(1124,887259709831790612),(1127,120960977617050),(1139,3210026233591258038303),(1140,869295340913229876),(1141,4353724365611158724633),(1142,4722659249834464370713),(1143,9298244508218461790415),(1146,1031444175261311109),(1149,1013416031312650393),(1151,131948912115776),(1152,38690238400132502117711932),(1153,4722929490004449828941),(1154,4612194960923167137824),(1155,968374535467466804),(1171,2393586795259642097729233456644100),(1172,950370032562618505),(1173,123709823779009),(1176,71334925360480721946460306),(1180,16980517071),(1181,5608368697541545656344),(1182,2535563674272599466825920662413334),(1183,131951596798037),(1185,8523364150336397279385),(1194,8302030241949530955840),(1197,118209782145156),(1198,32989040254996),(1206,4722929496601989226555),(1212,1085494517548261569),(1214,391848905400557599),(1216,31435797858561011640344617),(1218,8560316181430479790216),(1220,106115288719412),(1221,3726535066004918345748),(1222,1134992872366907445),(1224,125357748199465),(1225,950360687451996212),(1226,157908631861047200754963323571790759903236),(1254,7379386719812851236894),(1258,4612194981816908029988),(1259,131956832239721),(1261,1085494519158989007),(1262,5192853989889966067631084611747868),(1266,8194410426681397315248929192206368),(1270,38688024574644483491364895),(1271,38688024574644483491356701),(1272,73752924452052735045443636),(1273,1638497),(1275,1835222),(1277,828757449729155124),(1278,855785096552300596),(1282,1013430876397641881),(1285,17181819091),(1286,544759509646406076895413289100),(1287,60754426100887967289737362),(1288,3210012722792375951391),(1289,118211594150041),(1290,64684320570944889677881477),(1292,689133764974641182),(1293,118211393167510),(1294,4611938249146934468633),(1296,131948576514089),(1297,8301863582922177691784),(1298,833201118925619224),(1299,126459138875433),(1300,4353927054535982620742),(1302,17181941998),(1303,1427417852666915983691998123186600310598909996),(1305,123708817023129),(1306,1153054011261550751),(1307,4722875450107590475824),(1308,828762947891486870),(1310,8597047484457519939624),(1312,30240126828564),(1313,75566387090065758589608086),(1314,454893802491289620),(1319,1153060609204256956),(1321,8523409190179820527769),(1328,9445818456959310438560),(1329,1153060608666992819),(1330,127008023109833),(1331,262470492037476332793191841836),(1333,968384434159108228),(1337,9445602261634255151257),(1338,157908631861047200754963323571792169304070),(1339,4722929499900859555885),(1342,981897982156251301),(1343,7047232732647238533152),(1344,689132662241525788),(1345,16980418753),(1346,1044947826982305928),(1348,16443433158),(1353,12819292332),(1355,725163659089313856),(1356,100065759141941),(1360,7121289987050045800602),(1361,968375087236694166),(1362,1139534415481462938),(1364,9335137992516113596488),(1365,1153045213624918169),(1367,9445872513899069415476),(1368,633901471333153050184327495877),(1369,1080969473886789656),(1370,567041223198826935265331978373),(1373,968358042658701342),(1374,689133764974657566),(1380,1080934286494597168),(1381,828746453202690069),(1382,6789122481387425824901),(1383,4280018456858795089940),(1385,35667111960142564081082390),(1386,1153060607928901792),(1387,140753931919567),(1388,139100905914420),(1389,4279914871868275204132),(1390,38690238422650500254498852),(1393,9335097462319832735945),(1394,4353710855362368151590),(1395,576529479028662357),(1397,1099002568590901426),(1398,864776898751397949),(1399,31435797804513967284232230),(1400,869296436532379672),(1402,1130533264211607716),(1403,8855464076159572877366),(1404,633898146676441616215547707565),(1405,9445818464106941382829),(1407,1135037413527888044),(1408,16845750444),(1410,5192893617572524087132008326529116),(1413,4538430497678596292630),(1415,8892362091551219843205),(1416,9002857885867558862900),(1417,9445867996554339098780),(1419,292187098568775819360322641958),(1420,70126220915305778919956615),(1421,10470227996),(1422,103915527053364),(1423,9002839868169843277876),(1424,123709018349721),(1425,9003051565391755378821),(1426,6789185535630768283700),(1427,15973703870),(1428,68009604521225754697244822),(1429,3210026233591257939999),(1430,855785096552300595),(1431,316950432715576974580040245289),(1432,38690238328050715803951124),(1434,15973441695),(1435,62870046267194771252543621),(1438,4353724365611360108575),(1439,9335065932723656401095),(1440,391843405895991315),(1442,7674552683927042113669),(1444,113260906021007),(1446,132506252337342),(1447,869295345343078550),(1448,38690238206451326304624665),(1450,38690238206451326304649245),(1451,9445818464106941358256),(1456,120410953269398),(1458,4722929499900859949116),(1460,140752992264399),(1463,70126220789195642498285734),(1465,14698602694),(1466,633896635039470614642577350709),(1469,106115557081245),(1470,391843957598109715),(1471,77379554359465331444269213),(1472,896317493198864519),(1473,7895895596213285339188),(1474,77380550740381280470048924),(1475,9002839870917078843444),(1476,16912679036),(1478,828754151395762311),(1479,73751264200040209642987572),(1480,4353854987593880854550),(1481,14315123789751604518916),(1482,7342335626572550955106),(1483,15089999660526313381934),(1484,64987068453618366966562868),(1486,1153054010859184288),(1487,109964048924736),(1489,7416419867934143488133),(1490,77380144857964065217847501),(1492,828750302635278469),(1494,14362787959),(1496,14362542104),(1497,9445872480361213517876),(1498,9445818459157327061168),(1499,869295895434641574),(1502,126457259827241),(1504,2854838430085475524699910278713606360611479653),(1505,137454054547639),(1506,2064501),(1510,1013423728565346464),(1511,463904850171043881),(1512,8560302679977648242821),(1514,1013428127551463577),(1515,118211392774279),(1516,73753035317191153793925269),(1518,137454457053343),(1519,1135012671898640540),(1520,316946804609808439997322485789),(1522,109963377287222),(1523,14362787894),(1524,1076461478293684399),(1525,1013430875927601297),(1528,14362869824),(1529,16778772591),(1530,4353927054535982620710),(1531,5903674262249337397300),(1534,828762948696850495),(1535,9445818456958303469725),(1536,828762948294066228),(1537,137454054547615),(1538,547208187602506664617863192617),(1539,623986464415239727803475075113),(1540,1080943081043664937),(1543,1153059506068365489),(1544,1152989128330502166),(1545,9003074083390563582116),(1547,574474001627545014367587459225),(1548,623969538125739141482160586782),(1549,9297978754048064987190),(1550,140753663148204),(1551,9298194926832661831741),(1552,7379400259749999550525),(1553,9298059818841827450941),(1555,138554572800129),(1556,118210789040281),(1557,100615985504308),(1558,140753663000735),(1562,828762948696899734),(1563,4722659245985703919645),(1565,1638487),(1566,1867893),(1567,6789226065828122886289),(1569,9445872482010615169182),(1570,4169256928722756567057),(1571,4722659249834464370717),(1572,127008291610825),(1574,131956697014356),(1575,132506655170695),(1578,139103321907359),(1579,7379517371482253041727),(1582,38690238206451326774403101),(1583,1013431426018943109),(1584,123708011643039),(1585,3726512549656854413353),(1586,9445602261634255134873),(1587,7047444454062500708488),(1588,9002857885867223064628),(1589,138551887888469),(1590,14315051745353585434628),(1593,8301863579623105798196),(1594,17181941950),(1595,9445818460806795747517),(1596,463926292258414633),(1597,8892362091551219982469),(1599,38689795484595756835610656),(1600,14430027955),(1601,16980385855),(1606,8818120190114856042544),(1607,495452590436827177),(1608,307041168527758110209454997532),(1609,7010483411371250819207),(1610,16980123807),(1612,77379665184062005885182087),(1613,118211594543305),(1614,981897982156210240),(1615,262463237633904823839481896966),(1616,1182079702824743913664042263677468453510365188),(1617,16980123838),(1618,4169216384779895840776),(1620,8892393620597372362928),(1621,71939646596753318401589398),(1622,37783101119884784954581024),(1623,968386083560874137),(1625,4722929496600915484731),(1628,64683028866459183354388530),(1629,127008023134409),(1633,16980517054),(1636,77379554359468630516023453),(1641,38688024574644482551832593),(1642,4280131070491999150116),(1644,328789163828871193),(1645,562985691240636452),(1646,138547122937940),(1648,8892375605649107067056),(1652,140752992198846),(1653,1085494518957662409),(1654,14429905043),(1655,1135012121739755550),(1658,108312969494662),(1659,38690238206452976108961823),(1662,134698496589876),(1663,968389382095954055),(1664,14352044306644888551455),(1666,139104395993295),(1668,77379554418016523102191644),(1669,16980123831),(1670,981902929958609095),(1671,13423018069),(1672,85765463941141),(1675,4219251282054889266484086431613062),(1676,15973769406),(1677,139104395649076),(1678,16174817452),(1679,9445818456958035304601),(1680,14698602631),(1681,824254949345116212),(1682,968361891083747463),(1683,968384431072067719),(1684,7933050317332106633369),(1685,1153052362061701318),(1686,139103724904655),(1687,968375087236792479),(1689,132504104681649),(1690,68010010381126072934850713),(1691,7933005276386017091719),(1693,118211594076231),(1694,3837386691973973729321),(1699,127008023060630),(1700,8560329696077853892743),(1701,8560316181430479683716),(1703,1044949476249747589),(1707,1153060608935772366),(1708,680077632351952934),(1710,118210990366855),(1712,968375087236636724),(1715,4722929479556069236765),(1716,14646949005897947717636),(1719,6612357717889013334045957464637512),(1720,3800322043949963690031),(1721,8302030241950000717958),(1722,38689795484596856615796777),(1724,139104395452468),(1725,137454926880940),(1726,4722929499900524109877),(1727,1076486768202145926),(1730,1153045213155156113),(1732,31132238184038101944623126),(1733,7416419867933874888756),(1735,132506654875825),(1738,9003096602489420095689),(1740,118211594346649),(1743,139104194404542),(1744,77375089842012847052611625),(1745,6789122481387425898629),(1747,14905446628856175190060),(1748,65894390205809871298265224),(1750,828746454008922135),(1752,3136239257296285614109),(1753,4612194960922965811241),(1757,510088726582195969156782882950),(1761,270246217769000979),(1764,563012082741321796),(1765,1153022671958982828),(1766,1753288),(1771,77380144848956865694474416),(1773,4280153591239049781284),(1774,1153054010859135136),(1776,309519165997544756919495245870),(1777,824250001542791220),(1778,132506655170726),(1780,140753663148207),(1782,316950431387249268937386623007),(1786,1044962122311262409),(1788,1153054010859290825),(1790,689132665597231156),(1792,531488534885449778),(1793,463901001410486280),(1797,14429626515),(1800,140754267545831),(1801,4612194960923167006737),(1802,138003139313814),(1803,7933032301282316247190),(1804,72241878047169870420320452),(1807,1013430876330598560),(1808,7896071240446439505981),(1812,382841706145816605),(1813,8449545644995674964101),(1814,1013398437112299536),(1815,66497856775238581711192197),(1816,123709890871453),(1817,7416307274094698725521),(1818,4353710854812477939737),(1820,127008023134415),(1821,38688024583651681806557201),(1822,596755108945682171909834072162),(1823,123705796304977),(1825,140754468790479),(1826,14430126215),(1827,8892402627247341117606),(1828,38689205188783199039651871),(1829,968389381894496391),(1830,1153058959668330702),(1834,16846086279),(1835,1013422629590401181),(1836,118210990121095),(1838,16980386011),(1839,132506655170758),(1840,38689795687281930933903401),(1848,139104395993293),(1850,38689205188786497910145053),(1851,139103321989303),(1852,9445818460806795878576),(1855,14698602646),(1857,131956832010345),(1858,8892375602350102446216),(1860,828762947891413044),(1861,7416419880578728534151),(1862,16980492513),(1864,1085491218744877209),(1865,14429659283),(1866,9335047906772287815708),(1867,7932928714642595979400),(1868,38690238328048516579344429),(1869,131957436235919),(1870,7674566190327542120497),(1871,12027736547755672788998),(1873,14610298723676822274079),(1876,77379554359468630516039833),(1877,1139534415548571846),(1879,132506655138011),(1880,38688024583651682611879965),(1883,38688024583651682276335641),(1885,725163659088871452),(1886,1153027619761152153),(1889,626470203914094998882981716151),(1891,9445872482010145210420),(1893,1153058959735447742),(1894,633883332685959260610618425368),(1896,9445746396065931976861),(1897,80273342496865),(1898,9335092956520645230704),(1899,1153056210218049736),(1901,2596457948433226941124874353442869),(1903,38689795678274731679162409),(1904,9335137994716411772982),(1906,1130507972356915350),(1907,1135026966690889852),(1908,1139537164662710374),(1909,5192893615759504418732463919136792),(1911,9445867996554406256793),(1912,4722929492202868973621),(1913,9445602263833815384224),(1919,1080990364607520792),(1920,12819202207),(1921,702645110458195989),(1922,4169432591651031146543),(1926,9445836479604828332233),(1927,1153060607257886927),(1928,75566719198998234351788185),(1930,9445867996554338762908),(1932,539804123523457941504101761078),(1933,576529479968194620),(1934,5608458752490387791896),(1935,2150183025642303247206571399487492),(1936,1013398437112578076),(1939,9445858992104333172870),(1940,968387732828315801),(1945,117661166649429),(1947,7379400237759766896661),(1948,1393950400152108764687549958031664988304031776),(1949,38688024583651682276335633),(1950,16913186940),(1951,17181663422),(1955,8301958181607116439685),(1956,671105067646361629),(1957,8892375605650314879142),(1962,4722875449008145948720),(1965,1085493418036633764),(1968,70126184003803232857030790),(1969,75566719199002082642485398),(1970,7342632904285098229892),(1974,828750302635278345),(1976,126458535796936),(1977,17614360195764928077432756408097587204),(1979,8818399452329718177942),(1980,5192923322689463487415883728756756),(1981,574473094674898860917516206212),(1982,8560320698774203703348),(1983,1139543212782575799),(1984,9445818456958303461533),(1989,1035953271506542656),(1990,9261337509272361509036),(1991,123709018349728),(1995,9003096601389707141321),(1996,1139543212245458996),(1997,9445746396615687774361),(1998,1044962122512392367),(1999,132506251894929),(2000,1013430875927552145),(2001,5866753748655930482821),(2003,968387732828446879),(2005,17181876462),(2006,72544367756486159990448306),(2007,8486204891529061244949),(2010,1085491219214360729),(2013,1035953268822188056),(2014,1153045214095024288),(2018,968374537145335967),(2021,168799330070611756824142206481096799272996),(2022,1139534415614607388),(2023,5756068733878962397208),(2025,10201260116),(2026,1245271),(2033,8412183728603288600612),(2034,391847256133115935),(2035,7084369465202650300469),(2036,14362542164),(2037,864796144030818462),(2038,4353900032385777819695),(2040,55616491349509744446046260),(2041,140753663090860),(2043,1080990367291875392),(2045,1085487370991116421),(2046,4722659250933841764377),(2047,1013430875927584913),(2049,1080995317645107374),(2050,9445813947860111515798),(2051,16846086342),(2052,1013428126947483831),(2054,7932955736241568268441),(2055,1040449724912951449),(2056,1139542662556950734),(2057,1135012122142826652),(2058,8265109703064537825376),(2065,131406069620886),(2066,20439172605000955516624356598647980070),(2069,6789122481387425824820),(2071,7933005261542140330129),(2072,38688024583651681806573585),(2073,8892375605650248040624),(2074,15436791910),(2075,1040449725315604633),(2077,4612194984565083217980),(2078,140754468896988),(2079,77380513756812893495156941),(2082,3800358072196757004305),(2085,77378373754329416970010781),(2093,4612068860133600829469),(2095,8301958157964865118341),(2097,1153045214095073440),(2098,140751918473423),(2100,8657731649),(2102,83023128240212),(2103,824242854582845524),(2104,7932991764487489126534),(2105,140752589529248),(2106,8560329705973458854023),(2107,76170628395718464313466933),(2109,8560316192426267582662),(2110,1130504673821974678),(2112,68010121102123462600949917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2081033 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88439a80a713e5 0x148c550853905f2 0x1ec453181730a2a 0x13e436b831f065e) (w 0x1e3409a8c95067e 0x348400840979092 0x240078939012e 0x1f4c05a82ef0026)) (q (w 0x1f4c19887c50056 0x82421540138056 0x11436a8f7a812f 0x29ac0088b611a3a) (w 0x1c6c38c800f0012 0x462d5802a801f 0x1c405382390749 0x29c37a810482e7))) (q (q (w 0x4c0088cdc820b 0x1bd412340138056 0x2d3c3ab81350f7a 0x4d62178267025a) (w 0x54e37e823302a5 0x3d2a110c4110265 0x23fa11bc485046e 0xac3e787d30b6a)) (q (w 0x2344ab40138026 0xa161b583790706 0x122a147c7d10999 0x138c5e8857f008a) (w 0x326c50d848309d6 0x18b429d8537051e 0x1dd481e85e90bc6 0x2d41778e8d0f8a)))) (q (q (q (w 0xed43d742f78026 0x2aca197c4431fd6 0xcbc61483318b66 0x2cfc2ce8a89033a) (w 0xbdc1478ad50c12 0x1e344da84450f8a 0x1f4443b8e8d0596 0xa3e00980b505de)) (q (w 0x2aca17bc229162d 0xbdc4ab8c290b72 0x19d43bd87d1088a 0x24a471584fc867f) (w 0xcc41aac57f1a4e 0x14dc19f89a50b2e 0x18b44ef8e9b0a76 0x40f42f485e31daa))) (q (q (w 0x105422287c50eea 0xa1474686eb10ee 0x4c05a82ef0fa2 0x121c76a83aa850b) (w 0x2cfc30385e90bc6 0x16bc4d28ad50c12 0x1f144da828f050a 0x1f4405a82ef0026)) (q (w 0x37e4315903c850b 0xa3e49c8e110572 0xbbc00987c50f1a 0x241a142c285016a) (w 0x12fc44343318302 0xcfe0098ab3085e 0x40441428bd50cb1 0xfbc00980b505de))))) (q (q (q (q (w 0x12fc73b894886af 0x145c457435992c2 0x5b4306800d1886 0x116427d8a131b32) (w 0xae481e874f10ee 0xd5c1f7800d9c86 0x4c05a82ef0f8a 0x30a41aa832e86af)) (q (w 0x4194165878d17aa 0x3a3415c853f1e1e 0x2cfc2ce819d1512 0x6767de88770c12) (w 0xd5c0ce85b3067d 0x21dc14283590f8a 0xa3c00980b505de 0x2d417787c50f1a))) (q (q (w 0x158464e40b58026 0x1b5417a8734850b 0x31ac834428f88b6 0xa12165c0b50f96) (w 0xa167b880a3088e 0x3bba165c2cb0cb1 0x396427e42f58aae 0x53410a433f98f6)) (q (w 0x12842fa809f1cfe 0x130c5358e8519ea 0x159405385f7010a 0x276204fc1d91d26) (w 0xa3446180f11316 0xcfc0ec87cb20d2 0x3ef46fc809f1d26 0x2d461382cb0f8a)))) (q (q (q (w 0x1684193414d8026 0xc9e749833f12ce 0xfa44a084ad1b41 0x38f40a2814b025a) (w 0x186c2d08fbd0aca 0xd56749833f12ce 0x5140a584ad07d1 0x52e2b28e3d1a7a)) (q (w 0xd5e0818c9909f9 0x259c30d814b1281 0xcfc7de8f21064e 0xc9c1ab89071d26) (w 0x25c44b48f210ef6 0x27c0a68f8b12c2 0x37e47de8e93067e 0x2d461387c50596))) (q (q (w 0x1f2c5c4414b8026 0x22220a6c14b016a 0xd5e4b083278b66 0x2fc20a5c14b029a) (w 0x2d40a58f3d0f96 0x276c5d28ee68297 0x3e343dd414d8d1a 0x159434985fd15f6)) (q (w 0xdbe3468ba486cb 0x40cc1bacafb1f19 0xd9416543778dea 0x1f14613814b0dea) (w 0x18b20a5c0b50026 0x26d2165c6291466 0xbbc79e85a30f8e 0xb2c1f74365816a)))))) (q (q (q (q (q (w 0xe7e3e280130296 0xffc6d0810b1a75 0xe7c5ea83ee874b 0xe7e00983650296) (w 0x1e5438082f1050d 0xee63df87c108f6 0x3cfc1a9843300c1 0x28cc27d862d0ada)) (q (w 0xfbc030cbd51642 0x4c0a58365073e 0x129457a43538f8a 0xb2a10cc6e10432) (w 0x3cfc316439f97aa 0x3aa21fccce907e7 0x7745ff43fd8746 0xbf41fe83ee8803))) (q (q (w 0x1f14009814b06a6 0x2f547b8862c87fb 0x4c0a583ef080f 0x102451983ee8813) (w 0x2352204c0130296 0xbbc5f385a31fca 0x11665198406888f 0x10542198409088d)) (q (w 0xfca1fec14b07fa 0x2dfc43e445f969a 0x22844488d330d86 0x52c05a80130f8a) (w 0x1d542d083a488cf 0x4c3e086eb0f7e 0x36821d2c4150f8a 0x2f9c2d189970962)))) (q (q (q (w 0x2ef420482ef206a 0x4c3e283fd0b42 0x1ccc04486a487fb 0x167a044c5570df6) (w 0x12b4375810b1416 0x8a46d082f70696 0xdc1f744098b42 0x412a1fec14b07fa)) (q (w 0x155c316446983ba 0x121417e8ce116ae 0xff2236c6f51d5e 0x11c60a58353108e) (w 0x282c1228e4b0cc5 0x91670887530dea 0x18b42b086db0e61 0x91612284c708e7))) (q (q (w 0x10cc21882f9088e 0x1f1423884150856 0x1bd40098eaf0296 0x1852223c35307fa) (w 0xa8c3ab833d08c2 0x155c56b87311c22 0x11cc1fa82f90dea 0x111c238842b05f2)) (q (w 0x4c757814b0f8a 0xff61a983fd0dea 0x2d3431685611641 0x52c1fe84dd085e) (w 0x167a1a9c3530026 0x86427e813b00a2 0x67c36d8ca90d4a 0x2f0c0be87550eae))))) (q (q (q (q (w 0x10bc5a6862d0ac2 0xd4c1f7417d89ba 0x6961f181a48433 0xd92052c0a90149) (w 0x8643e28fbd1bba 0x2f3431640a98026 0x1d5c7d6435389ba 0xe5c5e187c10982)) (q (w 0x2e221b2c42f2012 0x111405a88ff0f8e 0x2a40f1821909aa 0x25221fec0130296) (w 0x9aa223c8870b66 0x3c22f824b08c2 0x1c7c68e846b0546 0x1ccc37e82751bae))) (q (q (w 0x11c6053856505fa 0x3a423887e505dd 0x13543e283fd0e12 0x52c05481e30432) (w 0x78c22342ef8026 0xff438480e90152 0x52c10c84d50026 0x3a41d4846688e7)) (q (w 0x78c10c84d50e12 0x119e05480130296 0x16cc46a810d135d 0x347413e847308ce) (w 0xea4110871f03a6 0x86426a870901d2 0x2a40ee82ef03c6 0xff405a814b0026)))) (q (q (q (w 0x1f141d284088153 0x43633a877f0026 0x1d743df8461163d 0x32647228e550e9e) (w 0x43444c42219f7a 0x1c2407483ed088e 0x4c10c84d507fa 0x52c054803705de)) (q (w 0x2d408689e0874b 0x1c2407483ed088e 0x4c10c84d507fa 0x52c054803705de) (w 0x8843399070821b 0x2a401b87c51a3a 0x1fa426a870901d2 0x86434c80130296))) (q (q (w 0x16cc4d789ad0452 0x3a41f684470d32 0x86426a83fd0e12 0x2a401b82ef0026) (w 0xcea230c3a50296 0x3c1518e7f0eb6 0x11ac57d8dd70bea 0x11341bd82f907ea)) (q (w 0xe9408684610b66 0x28c1f681dd1626 0x2d43e28fbd0fd2 0x159417780a9006e) (w 0x4c1fe870901d2 0x1c9c0a5821909aa 0x3e0a580a9006e 0x1b4009c07909f9))))))) (q (q (q (q (q (q (w 0xa74151827280db 0xae4f9802a8153 0x2d6120820b0ae9 0x2c42086c4151659) (w 0x300456c814b8412 0xe843bb812d1a46 0x47c07d8b868417 0xe845c786188433)) (q (w 0x40c2ba42418632 0xe8410c8b871bc6 0xe9621f8f6285df 0xe4c11c813b1d11) (w 0xe4c201814a87fb 0x135c3d7414b8eee 0x9ca201cbb30296 0x13f403c81550532))) (q (q (w 0x2c94350817501ba 0xbbc13e82090ef2 0x4b4285818707fa 0x401203cc3a11856) (w 0x100a06ec43f0272 0x5d61c9878d0eee 0x165a043c38d010d 0x1f043aa8e551afe)) (q (w 0xfc419641878f7e 0x15f47638c430ebe 0x1f5c6bc831f0c5a 0x1e3449c87770416) (w 0x8640a282408417 0xe6c3bc828105de 0x33e06789e68483 0x358213ec31f0c59)))) (q (q (q (w 0x193415a42818726 0xbbe20b8da71e3e 0x2cf420e822d1105 0x3f9a196c77b001e) (w 0x408c0d48451025a 0x3a343fa9063082a 0x3c3ec901110ee 0x2634228438d8706)) (q (w 0xd8c0d481d9082a 0xe6c096875d02be 0xe0c00789591b32 0xcba1f8ce9300da) (w 0x1c148118aab025a 0x3a341c68ed720ca 0x1f643c6901110ee 0x734197438d87e2))) (q (q (w 0x3a3476b870520c6 0x1f643c6901110ee 0xfc61cd8e96865f 0x100e4ab8edb129d) (w 0x1136788812520f9 0x3a342f685370c25 0x22f2230c7d92022 0x17b419244679dd2)) (q (w 0x38a474a43258fb2 0x257c2ff838d1d56 0x269c8088e8d0a76 0x11821c6c5a31332) (w 0x14cc459886b03b6 0x3c1c6888f1ffa 0x21dc20a89a512be 0x12d4324438d934e))))) (q (q (q (q (w 0x834362882288d7 0x16246598ef11d32 0x251c18785ef1ae2 0x3a4c0ec806d07e2) (w 0xf5c45988451a1e 0xe0c3bd838d1ace 0x26844cf89a51332 0x3c2d7897312be)) (q (w 0x1d9401585a31d06 0x8440a28b98841b 0xcbc831853b2046 0x1e43ec90111d1a) (w 0x12a197cf71051a 0x4c0b0438d8742 0xe8408081d91a4a 0x76c0e3885a8027))) (q (q (w 0x2ea45eb84fc88e7 0x234c0e681271a6a 0x1e44598947188e 0x3a4c7b883a10026) (w 0xfbc4cc895f001e 0x16bc01585a3041a 0xcbc0098c2088f7 0x11ec1f7895f1d26)) (q (w 0x168c10685af1332 0x1d740a0420d8056 0xe6c0968d9907e2 0x21da0a0c383001e) (w 0x3b63ec901101da 0x1aac23dc41d11a9 0x1142245c10b024e 0x6a40e6849788f6)))) (q (q (q (w 0x257406f848b02b2 0x3a4c03681411292 0xfbc252c00f0706 0x76c622886c8957) (w 0x21dc23084150352 0xf5c1ea89b7116a 0x12ae4da83830956 0x49c69a84c91fe1)) (q (w 0x311c46a8463039a 0x4c03c88b51292 0x3c7498f710742 0xac10689610956) (w 0x12c656e89ac80f3 0x2bb203cc07907dd 0xfbc749832f0026 0x258401584ab00f2))) (q (q (w 0xe6c2264079841a 0x1e46e6420d839a 0xcbe738862c80f3 0x506749806d0281) (w 0x21fc1f58eb110f9 0x21dc62a86d9082a 0xae21f5c19f1142 0x12ae81e844d9a0a)) (q (w 0x16bc4d38d051551 0x1ec225ac02b00f2 0x1f7449c86d90572 0xa1c1de8aa48993) (w 0x25426486fd0c5a 0x25643b8e8d1272 0xbd40ec90730c59 0x133a264c7dd1ee2)))))) (q (q (q (q (q (w 0xbd4265c75d1702 0x13361cd8d991852 0x223c2648f370655 0xe0c3b2830f0f6a) (w 0x251c26683ee899f 0x1e43ee85af099e 0x12d41eb87990056 0x1efc3c9878e896b)) (q (w 0x3cca267c7dd169a 0xa3225ac5a3096a 0x3b8416b420b8416 0x1f7422f42d792b2) (w 0x1e410583ee89c7 0x16bc611420b896a 0x6a45f2837908a2 0xbd420a862d20e6))) (q (q (w 0x3dc426484cd030e 0xac03c87dd001e 0xaaa105c20b0f32 0x1e4c31686db013a) (w 0x2d3460e87bf0412 0xf04221409d8fba 0x17942a688cf0dfa 0x39e2155c7dd0afa)) (q (w 0x8443fe862d0aae 0x1cc21e0c7dd08b6 0x18b42b586e90df6 0xaac5ff88570782) (w 0x21f40d481b105a2 0x10546238451089e 0x3c6168c1d10fe 0x110e1a380870fba)))) (q (q (q (w 0xb4417f8f1d08a9 0xaac1e0445b801e 0x21fc20e845b013a 0x172204ec347010e) (w 0xfba22dc7930afa 0x132a105cdcd0416 0x13346cc8c291272 0x40f225ac7dd0736)) (q (w 0x1f7425544cb8572 0x22d40db84508957 0x26dc264837915da 0x21b425584151292) (w 0xefc76b8187096a 0x1e43ee800f09be 0x373410589970056 0xbc477940798cb2))) (q (q (w 0x92405a8272836f 0x12ae32d88a08417 0x7741fb81b708fd 0x20720dbc39d0fc2) (w 0xf141fa87a10856 0x212404a447f801e 0xac22c83ee896b 0x8143d2407980f2)) (q (w 0x26dc4bb800f116a 0x11660eb8acc840b 0xbc4172842b1991 0xb961d187e118ca) (w 0x3b4a03cc0791b99 0x13365d184651a6e 0x24e419085510c59 0x3b4a190c78d0fae))))) (q (q (q (q (w 0x1bc07c80ff00ae 0x3fc06440578736 0x18b207cc14901f2 0x49c42e8e7f09ee) (w 0xad2279cf29026e 0x88c13444f78216 0x10547808ae505e6 0x6763ec819c85e7)) (q (w 0x120c37b80ff0be5 0x50c45584031cb2 0x42c81740ff810a 0x107417386ab10f6) (w 0x27ac0ec84f311ca 0xd1c4ae85ef131a 0x1cbc4724403833a 0x230c0ec84f310ba))) (q (q (w 0x13f227cc19d068e 0x128c11544ff8be6 0x13f4241807d0be6 0x10946ae8ced112e) (w 0x3c44f88871142 0x15dc066422b8706 0x29ac0b18017056a 0x39fc5b988cf0216)) (q (w 0xc3c70f862d0afa 0x50483b83f0819b 0x38a406f84f882c7 0x2140b189590806) (w 0xfc407f4163833a 0x214007817b03b2 0xe0c82d88aa81ff 0xf5c1c180ff0807)))) (q (q (q (w 0xad420e88dc81ff 0x24c4279810b0d56 0x1e8a279ce9303b2 0x13cc7d788c1007e) (w 0x32cc778873f0d7a 0x16247008e990f42 0x416c07280f30b0a 0x3fc3bf830f12ba)) (q (w 0x3c0b183d70282 0xe0c2d981eb0ece 0x2a207fc19d1d26 0x156c3738e7f0292) (w 0x84c276863b0c62 0x396427e85f30946 0x67407f866513ae 0x3b2054c0851d26))) (q (q (w 0x3fe30485ed1f9e 0xcb474c8f1f0079 0x2b6c07280f30b12 0xf5c212830f12ba) (w 0x1dec07f88a10456 0x226c44c8eff113e 0x16443b3800f0152 0x185201ec3830b66)) (q (w 0x37e42268565013e 0x1794775409f8fba 0x115c78182d10bd6 0x172c1c1800f1662) (w 0x6a404f88a107ae 0x1f746fc8615089a 0x4401e8565014e 0x28f201ec5b300f2)))))))) (q (q (q (q (q (q (q (w 0x18c411184ed08de 0x2a8c2568a6b0062 0x4b4614806f1cfe 0x13541b583731282) (w 0x13fa018ce93010a 0x259c51e80df1cb2 0x25bc26a8edb12ba 0x359c79083f11282)) (q (w 0x2a6042800f12e2 0x12ec2b888c909c9 0x172c30289551936 0x395c7de896b019a) (w 0x3cc27b885c819b 0xf3c06680df01ca 0xfc44a080a907c2 0xc46b388ad1e42))) (q (q (w 0x27c7fb819d12e2 0x25a444480851d26 0x16cc0f5803d12d6 0xc603c800f0022) (w 0xf5411f810d1ce9 0x15c03788b501be 0xe0c007839b025a 0x6a40e18496807b)) (q (w 0x122c4ae80df10ba 0x25841c1800f1292 0x57c07c885c8153 0x21b417388d4819b) (w 0x3340ea81c301f3 0x3364a489b512c2 0xb8c06f8e3310d9 0x27bc61b823f11aa)))) (q (q (q (w 0xe0c00781b907aa 0xf5c4db410d861e 0x43406688b48283 0x21401e89490916) (w 0x16dc4b089b51356 0x33601889ab00f2 0xf544db83211169 0xbba086c96107ae)) (q (w 0x30dc73a80e30516 0x2a400e88b50372 0x2524086895d15b6 0x1d9c4bb89b1007a) (w 0x16dc4b08383001e 0x26bc03c89ab019a 0x504252403d8062 0x10d446a40a9833a))) (q (q (w 0x6d40d78563116a 0x11ac6f040cd8352 0x17442ef87451046 0x287414f8335132a) (w 0x73c45a8d11070e 0x115c15882d105b6 0x13f400b80cd08a2 0x25dc4d88d5d19da)) (q (w 0x19b4420886d0ace 0x3c1c1877b0ece 0x32cc74c82b4819b 0xbcc40685cb0216) (w 0x3ac07081f31ffe 0x2b6c45a88d508e6 0xc3c07388eb12ba 0x20c0668949074e))))) (q (q (q (q (w 0x3b442089b710da 0x3c3b389771362 0x26d405488910706 0x25844d7877b007a) (w 0x1822054c03100f2 0xf5c1ea89b71f9a 0xc44b080790152 0x17ac22f40a9807a)) (q (w 0xe1c22888b5082a 0x172c3ee8383001e 0x6a422689b707ae 0x27c0518fbd1122) (w 0xf405485650fba 0xc603c803112c2 0x76409f403d93ee 0xe6c5d185248153))) (q (q (w 0xcb455e40cd810a 0x32e407285f302b2 0x3865f3830f12ba 0x4fa066c1d90199) (w 0x3c075c0cd06fe 0x18c455588d70706 0x168c3ec80791cba 0x4fc192822e81db)) (q (w 0x3b45f38e2905ce 0x39743188aab11ae 0x1f642d189c300f2 0x33424180e081db) (w 0x109409f89bb03b2 0x3b479e83d720b6 0x270c1fd8bb1010a 0x3c2d1903500f2)))) (q (q (q (w 0x416c05440e18706 0xe0c1db8f3d1bba 0x3843ee862f0b46 0xb52054c5a300f2) (w 0x764306813f0b96 0x2147428ddd0926 0x1f742b283830ece 0x199433689c30c5e)) (q (w 0xf481a85a30152 0xc45f8803100f2 0x38683782488153 0x23544be80eb1291) (w 0x1f6472e86311556 0x3ae1c1800f1352 0x149461b80291d39 0x159c0f08c3f0356))) (q (q (w 0x384c106886d11aa 0x2141c1800f0e12 0x1ba2014c39b00f2 0x9cc151851d0c6a) (w 0x6ac61b82d10e6a 0x1f747da8e8511aa 0xa44da8565014e 0x3c1cd80cd027e)) (q (w 0x1e407589b7010a 0xcac7f682788053 0x73c45a40cd853e 0xb8c3f9886d01c6) (w 0x26c422b89e505a2 0x3c56d801d12ee 0x1432076c3830ece 0x1afc5b28ef10f12)))))) (q (q (q (q (q (w 0x43620b83d71e3e 0xf4c4d684830be5 0x8b4076844b021a 0x42c50c86ab025e) (w 0x7343b1885d136a 0x2b6c06f88d5003a 0xf5c18785ef12fa 0x3ac01489b71292)) (q (w 0xf41fd8bb1010a 0x26c43b38079001e 0xc44d489af12ee 0xa605489610706) (w 0xf624482b304c9 0x15943ee828f1fe5 0x18b47688d1081db 0x23543b1810f1122))) (q (q (w 0x7cc7ad897d0bde 0x25243ee856519b6 0xa3c01e89b701da 0x26b44fb85650fba) (w 0x19943368669136a 0x25844d789a90052 0xa603c80310152 0x2fc0ef82bb15b1)) (q (w 0x1ddc241821104e6 0x2b62018c3a1010a 0x256c1b08c690466 0xe4c0a58c351526) (w 0x160a01ec7770632 0xc7c30f862d1d8e 0x1ddc49c87d71f32 0x83c27e40a99af2)))) (q (q (q (w 0xe840958121042a 0x1bc0c0898481db 0x4361c980850482 0x12ba087c20904dd) (w 0x1bc2ac810301f6 0x3ee4a083930632 0x118c50983150335 0x214a0a0cf29024e)) (q (w 0x1b02018c3a10062 0xf40f7414b8932 0x30a20afc079033a 0xcdc45541638662) (w 0x3a4c00981631836 0x13ac2f290808303 0x159c0418fff03b6 0x1c9403e85f28337))) (q (q (w 0x21fc0dcc1370262 0x1c240cd885705ce 0x396410a41c38906 0x21424182410422) (w 0x2bdc0c0420d8742 0x102c384820d02c6 0x1c8c3838d188303 0xd8411984831efa)) (q (w 0x3ce2115c3190726 0x11bc573814b0a56 0x225c35f861b055e 0xd8467b82230456) (w 0x10c67684fd10fe 0xc6414083930016 0x21c443889907fa 0x1d9400786510302))))) (q (q (q (q (w 0x102c0f587090b46 0x22ec62e88da8303 0x20244828d68845b 0xabc6ed85870936) (w 0x2372119c6bf1b92 0x8b41198c1f13da 0x50410680130352 0xde474983a110a6)) (q (w 0x13aa116c00f0eca 0x159c0418823172a 0x1cdc42b873f0d8a 0x11041e883e5108a) (w 0x2c6c2ee83dd1c26 0x102c0f584830386 0x70e007876506f2 0xf6c1ee84951635))) (q (q (w 0x25b40a585870e6e 0x1afc30d8dc915ce 0x8b444c81c3112e 0x1d9403c800f0302) (w 0x44384815f0816 0x58c44c414b8052 0x52c3bd877f12a2 0x109c139414b8052)) (q (w 0xe4c24184d70456 0x143203ec20f00fa 0x2c720c0c5cf0f36 0xf2419d8d7b17d2) (w 0x70e18c872513f6 0x6e2115c83f0e6d 0x1afc11541b98906 0xd0a115c8db10b6)))) (q (q (q (w 0x32047d3822d963a 0x4204316820f1512 0x4dc22d81310e4a 0x21042398e570456) (w 0x2a2464083428457 0x4c43929081041e 0x4de09b845b038e 0xc9a0a5c5b30295)) (q (w 0x51406440fb81f6 0x9a2064ce930206 0xd412582a5060e 0x83c0aa84db17be) (w 0x3b430584fd07d2 0x19ec0ae8b850256 0x214c00981e10192 0x222451280851d26))) (q (q (w 0x16cc014815f00f2 0x1c240a580fb068e 0x32603c80110052 0xa403c80a902bd) (w 0x255c0b1889e81db 0x35cc03a81e681f7 0x29c477907b1eca 0x33b4104828f0aca)) (q (w 0xc64140819f0726 0x37e44438fbd07fa 0x3ec04f85650fba 0x238c62e88c081f7) (w 0x3a4c1d081410026 0x27443e4145913e 0x110c61683c507ba 0x2763ee840b051e))))))) (q (q (q (q (q (q (w 0x21f460883dd1e35 0x130c71e8d730216 0x225c477907b0c36 0x3c1bc840b013a) (w 0x172c2b280a70efe 0x27c44c87dd1bf2 0x102c0078379028a 0x1e401480ed01f6)) (q (w 0x25bc04f8888813b 0x70a04ec079013a 0xe4c67684fd041e 0x1da431640fb87fa) (w 0x1f746fc85eb0bca 0x82403a84fc828b 0x67c1c98ced03ce 0x27203ac3fd0502))) (q (q (w 0x27600880c90b66 0xf143d78feb0a89 0x4fc55588d713de 0x39745578be70c62) (w 0x1f643c6877702ea 0xe345f8825f001e 0x4fc71083368193 0x764815414b801e)) (q (w 0x3cf435f814a82eb 0xe344dd87090192 0x2141d081750b46 0x3a145e084ea8193) (w 0x29c2b287dd076e 0xe344dd80c91386 0x18bc2d18bf1010a 0x4404e8391137a)))) (q (q (q (w 0x27601480790b46 0x275c10685b31dfd 0x39fc3ad83428387 0x1dac2fa8c771a42) (w 0xa3c7ad8c2d183a 0x5142b282110ef2 0x3eea106c7dd1bf2 0x3ef403a820d0b66)) (q (w 0x70c04f87dd028a 0x1e404e86650052 0x8520e1c01101da 0xe8459281df046a) (w 0xe344404233810a 0x168c81a86691376 0x276014809d0386 0x120c10882330b6d))) (q (q (w 0x2744d5802900f2 0x28402484fc8387 0x1ddc1d0810102aa 0x12601485b7080a) (w 0x16dc1d081d510a5 0x26dc35f87d510da 0x1e40e189ad0092 0x26d433689610052)) (q (w 0x12604e89ab135e 0x1e402480570b6d 0x16da024c09d1356 0x2e427240318062) (w 0x3f8c12d849300aa 0x29ac0f9812b1a96 0xf1405080bf09fa 0x235420e8c470136))))) (q (q (q (q (w 0xe84429814103d2 0x22d40188777010a 0xde403c89ab0092 0x2584014803d1292) (w 0x26bc4da866d001e 0x2744d585b7013a 0xff46fe806e8063 0x50446a8c471292)) (q (w 0x26dc57685b70742 0x26ac02488b50062 0x25840148079001e 0xb9c4364031813a) (w 0x58c0f088d51292 0xa41d088530282 0x1e404e89b512c2 0x66c07c403d8062))) (q (q (w 0x1264da84830372 0x1b241ed83171ee5 0x4da02ac8ed11d6 0x15446a822b078a) (w 0x3c14312896d003e 0x26b430d86bf1b92 0x26c407d89490092 0x3c5e289b712ee)) (q (w 0x7e4da866d0ef6 0x146474d8b270be9 0x7445f580c50186 0x80c25840498ace) (w 0x33b427e801700fa 0x34044a4880507fa 0x20c02488d5188e 0xb4416d886d082a)))) (q (q (q (w 0x6d45a88e1308a2 0x21c00f88b515da 0x3b44db803d1122 0x3c4da866d0062) (w 0x26c44b0802900f2 0x13f200fc09d135e 0x574107812b0242 0xe8402b81010466)) (q (w 0x7c05385b7010a 0x2522018c0790052 0x50408688d5188e 0x22d457685b70742) (w 0x29c4b0800f0062 0xa400f80a9136e 0x2744d5809d00f2 0x114420a827e8063))) (q (q (w 0x26b483d8669095a 0x172c0d48075041a 0x21c0518fbd15da 0x27c2b287dd028a) (w 0x2a45e289b70062 0x1e4007801f014e 0x2744d789610052 0x5d2018c9f7003f)) (q (w 0x3f4c01ec0850742 0x26a401480790062 0x8ba024c09d003e 0x288c0f088d505ce) (w 0x77c10a804f171a 0x7c4b084830422 0x1e401483a1010a 0x288a027c09d1292)))))) (q (q (q (q (q (w 0x1eba02ac1cd023a 0xcf43ec878d0412 0xc341e289b719fa 0x10744738c4702fe) (w 0x3c4a48379009e 0x26d400f89a912c2 0x15446a8049116a 0xa404283a10062)) (q (w 0x382027c09d00f2 0x15e1d08209041e 0x378c0ae82391bf9 0x109c13440758742) (w 0x2fcc325407d86be 0x19ec03e83610446 0x4a48378dfd02aa 0x26b430d805700ea))) (q (q (w 0xe8402783190482 0x1dec0148079010a 0x2744d789b50cda 0x7c4d48fd30092) (w 0x14c10a4049813a 0x19a4313404f83be 0x7cc1088c3d135a 0x3a142fb8493009e)) (q (w 0x2744d780310aca 0x1e40428049014e 0x17da018c0290742 0x27dc2b287dd1e4e) (w 0x4a41748dfd0776 0xc402b824904e6 0xa404283a1021e 0x124053801f013a)))) (q (q (q (w 0x7c4d48fd300f2 0x40540e5401f813a 0x2140eb8459099a 0xe7c21440298746) (w 0x7c00887e10b46 0x12624186368063 0x16cc4508d6710f9 0x10a40f78fbd03ba)) (q (w 0x2a6400887e10b46 0x7c03c800f0062 0x2d417881508063 0x4b42ec806f0492) (w 0x13e1cb80850536 0x1f8480484bb06c9 0xc400f80790022 0x14e2518f608063))) (q (q (w 0xc402bc85f0021 0x1dfc4a84031803e 0x28a44ec40758ef6 0x1f04375847f13c2) (w 0x382c4eb83c308ba 0x146c256813d0092 0x166403a85cb0a42 0xd94316860d0b2e)) (q (w 0x18c43a987551caa 0x3ef45c28f0d1626 0x6dc0af8c610c52 0x1d9403c80110fc2) (w 0x7c018839d006e 0x16da018c01f00ae 0x26ac54182050052 0x48c01889af1292))))) (q (q (q (q (w 0x27dc03c84d5003e 0x7c02785b68093 0xc44d589f700f2 0x13c02984fc80af) (w 0x120c042829b00fe 0x120c02b8048809f 0x3d2445a404980f2 0xe8c0f182e502c2)) (q (w 0x11141ac89b7010a 0x14e03c801f0062 0x22d40ee8fbd07f5 0xc3c0298891143a) (w 0x1f8403c805386e6 0x11140248359136e 0xd9202bc031003e 0x22442d484290e46))) (q (q (w 0x1f8402b8949009e 0x7c01884830092 0xa44fb404980f2 0x1fb2014c079003e) (w 0x299c41883cd1b86 0x28dc111811a809f 0x180402786ed17ea 0x7cc07785d70b9a)) (q (w 0xfc7828c9f03fe 0x1dec336830f0c36 0x367a027c373001e 0x444375834f082a) (w 0xfc41487f31ade 0x37c6d686aa80af 0xf7c40a895d0842 0x6b4027854700ae)))) (q (q (q (w 0x2142c88c9511aa 0x327c0ff80ef0746 0xfc4d88f0512ee 0x48c336830f0c36) (w 0x1dec03c84d5003e 0x26b41b9800f135e 0x8144fb80310092 0x13540918029116a)) (q (w 0xc44d589af00f2 0x88c3394029803e 0x4b469482670b36 0xa44a4842f13ee) (w 0x1244d689af003e 0xc44d585b70062 0x26dc3f080528053 0xc4222802906b2))) (q (q (w 0x134a01fc079003e 0x78c03f84911e2a 0xbac3f08085073e 0x13e26e8631072e) (w 0x14a406083650851 0x177c2e88201059e 0x22441c383b113aa 0xe5c17588b5009e)) (q (w 0x26dc35f803f1292 0x26b401487e106b2 0x26c4222800f0092 0x7c0918031135e) (w 0x26aa014c07909aa 0x7c01480370b6e 0x382c1e1403f8062 0x16642e5813d08fe))))))))) (q (q (q (q (q (q (q (q (w 0x18b43aa8e55207e 0x31845898629170a 0xfec5e287e1006e 0xfc0db8359136e) (w 0x22441ce8079088a 0xc400f8029006e 0x12601b85b6807f 0x1f8423b82f11b95)) (q (w 0xc640bc80491356 0xa41ce803f085e 0xd42014c01f0062 0x7cc1118a411596) (w 0xdcc042827304e2 0x1c41254031861e 0x29c099827304d6 0x4b4105403f85fa))) (q (q (w 0x1261cb80850536 0xa6c1398cf509d1 0xbf40b980a7010a 0x11c47de404f872e) (w 0x4442f80e900a7 0x1f7c384807909aa 0xc202bc01f0052 0xbf403c80a70746)) (q (w 0x26bc3bd801f0052 0x26ac4a485b700ae 0x11a445a403180ae 0x22441b8870d082a) (w 0x26dc4d486fd1a3e 0x15941ac80530e66 0x29c22289490062 0xa43ef82fd00f2)))) (q (q (q (w 0x13a018c057003e 0xd14448804909a6 0x26ac5bd89b7116a 0x3a407e884902a6) (w 0xc4217839702e6 0x9d438484d500ae 0x1f7c03c80a705fa 0xfa018c01f0052)) (q (w 0x1f7c17e85c5012e 0x135438488e9073a 0x1be48098de8807f 0xfc1fb88610fbe) (w 0x1e400f80290062 0x1d3c47a863c803f 0x32014c5991cfe 0x315c355400d8fb2))) (q (q (w 0xa6014810b024e 0xa2018c41d11c5 0x187423a82130e72 0x2672014c947003e) (w 0xf5c014867f1db6 0x13ec00689a5134e 0x7c0078d0f0b5e 0x37342c0802b0706)) (q (w 0x4b41cd8aa28053 0x7c11d803f87de 0x18b2014cdcd0052 0x2145b98a65150a) (w 0x2dba024c4c1091a 0x150413882971526 0x8ec24680850736 0x15fc58c848e809f))))) (q (q (q (q (w 0x130465d859d17a2 0x2b8c3c740539892 0x233c3c740579cba 0x18ec06c80d7093e) (w 0x17cc0c5815909fa 0x37c0f98e3103b2 0x36c42f78329027e 0xc3c04283830eca)) (q (w 0x3cf41eb804f17ce 0x14c30e8df500ae 0x7c014848d0022 0x187432f84c500af) (w 0x1c6014801f091a 0x7c038823d00ad 0x764318861680af 0x1f6469682b91cba))) (q (q (w 0x10946d88f3d027e 0xc3c02b89bb0cf2 0x270c007804f17ce 0x7c014848d00a6) (w 0x18bc1c180110b46 0x7c014848d00a6 0x14c5f880110b46 0x7c014848d0022)) (q (w 0x15e0b784888053 0x1f5c7bf81c5149d 0x2dcc7fd40718dea 0x4142428c1704ee) (w 0x1d6426086f51c8e 0x1754148407599d6 0xd8408f843700da 0x8ec320839b1956)))) (q (q (q (w 0x18b2036c6f5090a 0x1d4c1bb87390ac2 0x1e675787dd1c22 0x3cec46b407d9b9a) (w 0x1ef4780886f082a 0xddc57d82d105fe 0xe0c03e85650bfa 0x168c3ee86f5001e)) (q (w 0xa4242801100f2 0x4403c8bf1003e 0xa600f8029090a 0x1f84236804900c1) (w 0x1fe2d9888680fb 0xfbc041c48d00a5 0x4442f807d010f 0x18b2014c01f0052))) (q (q (w 0xc6c1a040978a9a 0x1de411b8bd9050e 0x121430e85070422 0xa1c19184fc8137) (w 0x365459182371bea 0x187428382110ef2 0x132a04ec105090a 0x34b4265409f8fb2)) (q (w 0x31aa050c7d90eee 0xa400880a10106 0x3a4c00940a7803e 0x16bc0b189468027) (w 0x4404180291a1e 0x42c52140a9803e 0x88c1a68351082a 0xc343ab875d06d6)))))) (q (q (q (q (q (w 0x9c1a1833b0306 0x1b9c14e82a70952 0x18e431e8bd90a3a 0x187423a82110ef2) (w 0x234a013c77f003e 0x195c1bc8c5702fe 0xe84009895f14a6 0x2a41a38d0f0b5e)) (q (w 0xa400f8083014e 0x32444940138022 0x4c4e183fb1b9a 0x4e00885a30052) (w 0x29e3ee8d0504f9 0xf0404e825d0135 0x52a04dceaf1bca 0x3c26881a9031e))) (q (q (w 0x1af42d18bf104be 0xed43ee85610e56 0x2bfc76582a9077a 0x2bec1bb872b0baa) (w 0x23bc316856116ae 0x1e40538f3d0136 0x1bd42428eaf0fba 0x44014801f0026)) (q (w 0xdc043885e8027 0x7c01480110026 0x16dc02489f28027 0x4c4d589f7003e) (w 0x16dc03a89f28053 0x25841eb84a48093 0xa4009801f00fa 0x29cc60783b880eb)))) (q (q (q (w 0xe8c3f084331806 0x8ec041803e80fb 0x13c448403f803e 0x7c01f83fb1b9a) (w 0x1d44db403f8026 0x7c04183ef001a 0xd62027c0130052 0xfec448802901d6)) (q (w 0x1d60278dcd0026 0x159c2aa8e310c1d 0x6c40d488b510da 0xdcc0078ded06da) (w 0x1234014803f1292 0x22446e68085003e 0x1d44db804f07f6 0x144463640878026))) (q (q (w 0x24043558ef10fe2 0x26b462686bf07a6 0x5640858a190be6 0x17bc56d80df003a) (w 0x26d43b389b1001e 0xf5c042830f06e6 0x21c46a81cd136e 0x169c014803f1292)) (q (w 0x373400f848d1352 0x1d402783fb1122 0x2854084401d8026 0xb9403e846502c2) (w 0x744b08a970746 0xfec6e68891010a 0x4c00f803f009e 0x2be200ec0290bfe))))) (q (q (q (q (w 0x2cd451a8d2b0baa 0x1f7475784850dea 0x25240368fd4809f 0x121403c89a912fa) (w 0x23543ee846d12c2 0x7c014801d009e 0xfc014401d8026 0xe8463984fa807f)) (q (w 0x26b42a5886d09be 0x2844cb89b7004e 0x26d400e801f0106 0x4c01f89490052) (w 0x74050801e804f 0x5fc4db404f8052 0x4fc46a841d009e 0xe84042803d00aa))) (q (q (w 0x9c1fd8dcd1122 0x2524014801d06f2 0x1f9a013c013007e 0xdc448801f0106) (w 0x7401389610052 0xdc44883fb0026 0x74009802712c2 0x1e402489aa804f)) (q (w 0x7c01384850026 0x29c55884ec8053 0x26c4488565010a 0xfec6e68eaf0fba) (w 0x1bd4242802913ee 0x7c009801d004e 0x10f47bb8d7a8027 0x400c1ae401d84f6)))) (q (q (q (w 0x741b383630f86 0x12b470a87be803b 0x2b4c6d084150216 0x14dc243401f979e) (w 0x28b41d584f50976 0x9e3ed8a831aae 0x1dc0358ced09f9 0x3b940528b488053)) (q (w 0x4e41d28e17034e 0x1d542568046807b 0x30da01fc5990b3a 0x10fc01e40478356) (w 0xda416382468093 0xb2a027c0510f86 0x122028cbd50fc2 0x42c01f4055838e))) (q (q (w 0xf54233406b95a6 0x10540dd8d7513c2 0x1d745e1804f12d2 0x30a46cc812d0eaa) (w 0x56c09388dc80db 0x17bc0dd80df083a 0x22f40ec8ee913c2 0x25444b4824d1c52)) (q (w 0xe14007806d00a2 0x1af45ba405193be 0x1bac20a87131aea 0x1f6416f8e8d18ea) (w 0x258c4e18385001e 0x1d600990350cea 0x256203ec2c5048d 0x4042041c947033a))))))) (q (q (q (q (q (q (w 0x2632042c7d920c6 0x6a404289a72102 0x21e16f8d7508aa 0x21c32c819d12e1) (w 0x1d742be804f082a 0x3664614812d0eaa 0x4c1c2800f0106 0x34dc5d184fc8107)) (q (w 0x21e12689470806 0x1d5404dc75d009d 0x21c6cc8c29025a 0x6ec65684150352) (w 0x21e749838507ae 0x3664614857d1a19 0x22b4790809d9cae 0x359c04386591282))) (q (q (w 0x4c1c2800f0106 0x2f2041c0110b5e 0x24471884e50a7a 0x215c14185670052) (w 0xf4251887f19a6 0xf5c0d48b1b112e 0x231c6b3889d0086 0x357407f84fd1142)) (q (w 0x221c1f7888919da 0x16cc1c2800f0106 0x2542014c0130022 0x2c6a01ec89900da) (w 0x12ac7de8d6703ba 0xa43f0839f07de 0x16cc1c2800f007a 0x2262014c0130022)))) (q (q (q (w 0xa43bf806b00a2 0x16cc00983850d0e 0x2744ab40298022 0x359c460806b03b2) (w 0x1dec33a819d13d6 0xa44ef889f134a 0x16cc0098385001e 0x3782014c0110b5e)) (q (w 0x172c7188ef10a52 0x1064669822f1f42 0xf5c1c2800f083e 0x59c507403d8376) (w 0x33409281a301be 0xf5c4df803d11ae 0x19d40dd84151b66 0x21140ec89c3070a))) (q (q (w 0x3cf46b383d7027e 0x37340f58be700ea 0x217c4b185b31126 0xe4400890350b46) (w 0x4c1c2800f0052 0x42c7b6403d8eca 0x2b4c7018835049a 0x258c16f803d068e)) (q (w 0x217c81a89c31126 0x168c00880290722 0x4c1c2800f0b66 0x4b4217858c8053) (w 0x14635b8994807b 0x1b651c875d1485 0x89435580d3049d 0x4540078b3d083a))))) (q (q (q (q (w 0x1d63bf830f070a 0x417c461898d17c1 0xf473f89710c5a 0x20e0ca9037025a) (w 0x1f840f18fbd00c1 0xe14007808280c3 0x20c03a89588107 0x7ac3b289e712e2)) (q (w 0x218a041c0170286 0x21e12688ab1b46 0x1d7404ec5ad2019 0x6a40438d990eaa) (w 0x6ec63f8cd3082a 0xf5c1c2800f1ace 0x1a3c02940878106 0x21e0438012814b))) (q (q (w 0x18b46b3905f1159 0x250481b812d1cfe 0x6541c2800f010e 0x22b2043c0130106) (w 0x1d432c8f211746 0xd1c1268d67019e 0x1d940078083010e 0x50c0f58013070a)) (q (w 0x163c1264083802e 0x21e4728a53024e 0x29e1268a531195 0x10fc82f8d671145) (w 0x1d543ae862d013a 0x40dc0968d991cfe 0x16c62b40a9801e 0x2e8c07284170836)))) (q (q (q (w 0x3aec451895d049e 0x416c16f83d71b66 0x294c3bf88cd11be 0x21c054824d014e) (w 0x13ec00b80610106 0xe143b2800f001a 0x1a1c00885ff0052 0x194c389405b8026)) (q (w 0x10ea041c2df1aea 0x20c5cf8bc3097e 0xae437584150c12 0x1e346968e8d10ee) (w 0xa41c2800f0fb2 0x16c00986870022 0x225a043c05b1712 0x12042d983ef014a))) (q (q (w 0x16c00980110052 0x38c449540a5810e 0x22246248a650c62 0x359c2d983ef1636) (w 0xe140078087014a 0x16c00980110052 0x4e43ab806c80b7 0xe4097406d9a5e)) (q (w 0x18242d889a48073 0x34b400682b9113e 0x417c6b388c0801b 0x2a473f81950c5a) (w 0x27ac0079037025a 0x1d4471408789f6 0x255c126801714a6 0x18404384fb12de)))))) (q (q (q (q (q (w 0x278c4c783850eca 0x44009805b001a 0x3602d893f0052 0x16e3ba86dd056d) (w 0x26ec09f80f11ef1 0x1e3c30b805b03b2 0xe146e68e5d0c62 0x168c15c87d90d0e)) (q (w 0x8ba02dcd2d0026 0x4fc0d88e311ffe 0x1a3c6fa905b08ae 0xb7c1c2800f1b9a) (w 0x18744b18f3d07ae 0x217c02d8c071376 0x3400985a30022 0x2ad427e40878052))) (q (q (w 0x159c04080d109d6 0x37d483a80b11c66 0x69c6e6868f1f3a 0x734092843f0346) (w 0x26ec30e808711ae 0x4442f805b180e 0xa400680130b46 0x204401c80508103)) (q (w 0x93c20b841b0c06 0x257407280f31b66 0xf5c0408be7175a 0x1d94007805b1e7a) (w 0x25ec3438029070a 0x217c4b182df137e 0x4c00685a30022 0x1ee400685a30c5e)))) (q (q (q (w 0x4b43f7400d801a 0xa618c83950016 0x35d40d484151ec5 0xecc25b403998fe) (w 0x7f478280070076 0x7dc30d8c7908de 0x236c0df8e030452 0x7ac343876511ba)) (q (w 0x10545f9400785be 0x146114834b07fe 0xabc40c88430d9d 0x143c14a8c9107ce) (w 0x1f0c3758a370e26 0x31fc22a8415075e 0xb7c1c58687001e 0x40c247405b8ef6))) (q (q (w 0x36640378ced1aba 0x10543114081872a 0xa340508877010a 0x58c01b8941001e) (w 0xafc0568302810f 0x2d1404881cf0b8e 0x22aa052c8630ace 0xd0a053cc1b17c2)) (q (w 0xc6c54484e519ea 0x179430285c31a1a 0x3982054c1930312 0x3c642a1879317e6) (w 0x36a2056ce1f0c1e 0xb405685e50c0a 0x334c20a83c50152 0x1a1c00781b1188a))))) (q (q (q (q (w 0x250474980130b42 0x4046928163006e 0x1ec7de819520be 0x251c507807b014a) (w 0x3a4c69285af09fa 0x1e640538101032a 0xdc4a082df010e 0x4c00885a102c6)) (q (w 0x29c0ec800d001e 0xb7c0438799001e 0x16840b180371282 0xb600680110026) (w 0x1bfc3ca83bd0f85 0x2ec0c48c5f0b86 0x18b2043c0910012 0x2963aa87931c72))) (q (q (w 0x2c743808c670f85 0x3a4c0398091010e 0x1ce82f80a50206 0x21e6248a650c59) (w 0x2734535807b0131 0x118c0e681270b5e 0xdc009802d1196 0x3400881631d26)) (q (w 0x2160508084805b 0xb844b4904512bd 0x401a048c00f0612 0xb040288099895a) (w 0x131c62f40518b42 0xf140858e2f0b3a 0x10743278d75124e 0xfa053c0170b42)))) (q (q (q (w 0x315c054c2291ab2 0x2b63438659133e 0x1074510864f124d 0x1d545f940b58efe) (w 0x10543a285970c96 0xb341a58351095a 0x42c05a89690452 0x168434380ad141e)) (q (w 0x13f400b81950efe 0x196205cce931a4a 0xe2456480a7010e 0x417c2d780b900e6) (w 0xdc0808d2509fa 0xb43bf81631d26 0x654009800f0d0e 0x3400880850816))) (q (q (w 0x42c02840a78286 0x18b2028c5a1007e 0x3124532807b1e8e 0x311a05cc4fb0982) (w 0x3c32c86571846 0x5fc05488bc8177 0xec70140a9883a 0x204432587ed0e16)) (q (w 0x1d1418b83d9002e 0xb341a884fd0846 0xf94085812b0696 0x8a401f85dd07a2) (w 0x2a44b4896b115a 0x1a1c3bf814303d6 0x2e405ec765001e 0x102c05385af0176)))))))) (q (q (q (w 0x50c00985a1010a 0x44749800d006e 0xbdc43a40a7805a 0x67404886eb082a) (w 0xdc0508e8d10ee 0x1a1c016877f001a 0x29c0f080130b42 0x16bc05d40918022)) (q (w 0x18c41f440bb83b2 0x13046248d4700f6 0x2f427d81030176 0x29c0ec80910816) (w 0xdc0a180130b42 0xb40088e93001a 0x29e093803e8123 0xb42d788d3133e))) (q (q (w 0x4c00885a10d0e 0x2f7458e40bb8122 0x847188343141a 0x1d3c3ae84c7004a) (w 0x39fc2ce81590eaa 0x40469284fd0b32 0x16bc46940219d26 0x24405d8021024e)) (w 0x5dc011001a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,9683563503006389360226722564636575695824484450308),(3,1410066521885397776407362178063687851941754753411686055960),(5,100609676443681),(6,16106823733),(7,129),(8,1835093),(9,40),(10,100615582834820),(12,3837174995301750185989),(14,619042563678337667492277051542),(15,5192829208418869407349146829365289),(16,571996308160019623851890753588),(19,76473413563726801170604073),(20,532369530894241070536678866992),(21,1835208),(22,8855405513420692955190),(23,968380035038740532),(24,8855148785698723061815),(25,3726625144595340927005),(27,12953264180),(28,340322248426159930051379781052822083534889),(30,1040449724376080537),(31,64985297295939420859850793),(33,860288144343277592),(35,4722659245985703911453),(36,72544035647526192813432873),(37,8449572657244570042420),(39,619039540219977904509970202665),(40,8302003164270700191785),(41,1044962122244219081),(42,594280740393613580834293653545),(43,1139543212379906248),(45,41540890166875963048414311643252785180),(48,8855477610603995472025),(49,127008962437172),(51,14362001472),(52,139103321694260),(53,532349884041778818650500145193),(54,8523364140439651672223),(55,7933005276387560595604),(56,9335151512112833814711),(57,38386022452812847211319196926832844852),(58,2353021977261596617894242703106052),(60,1085495069049102551),(62,1035919733113798697),(63,100065759371318),(64,968384433085423668),(65,348491185024854744160613887746771295600681),(66,9335133488917089878068),(67,127008023085257),(68,5192893615155299776852430391975977),(69,73753219599961215282290740),(70,1139534413132390452),(71,10603446297),(72,8855405513420692955167),(74,1139543211977138364),(75,140753461952716),(76,16846086215),(77,619039540662740298524272017449),(78,75566387090054763003658393),(79,139104597319886),(80,139103724904500),(81,132506252443856),(82,138004213194956),(83,532362277339215317261294690345),(84,38219665983156191481242736669705445407),(86,313095504626607450717763072006247047159849),(87,139101173350424),(90,39879375454542028635264941843156221956),(92,1040455223410761881),(93,594276205999205110015851372629),(99,35062759942494163139207209),(106,707149264204210309),(109,14363025563),(110,1153053460432085151),(115,292764215905853465),(116,1013416031312281672),(128,86321931657268),(129,84122639835188),(131,1085498367583903945),(137,391847256200241171),(140,3209985700644520271879),(152,7933005262641920245812),(154,633898145827715729194900045865),(162,1085491219684466845),(163,1491011),(165,64684615601737233909596245),(166,42540407629096466699116233651738304636),(171,1085473616692674584),(177,118209782161460),(180,783720903834050612),(182,140754468741339),(184,5866771765253463220276),(187,981889732597473426),(190,4888630234908134201198367970033705),(191,4611978786491785797661),(192,1427417852666875416394492889581716663641178156),(194,4612194985665198825513),(195,1153047962874085566),(200,544759510679549850211432243333),(207,132506252140716),(208,64985666478546918411731078),(210,4612068855185731395613),(221,4612194960923569856553),(222,1427417854162500325329893025598483199431131180),(223,4169428067157797052452),(228,4722929496601989185587),(246,138554573168781),(247,626470203914094998882981691544),(248,77380144857964063808282807),(250,4611938249146934599721),(252,382836208453361669),(259,10773348927599370608644),(267,43525941701098019421093917),(268,9002839870917280161844),(269,125905155432500),(270,77380144848955216427032752),(271,1026915284114505769),(272,5192861427202752120540076098773044),(278,73751042821099125910700084),(279,14362476560),(280,10847144912193109417990),(289,37783101119884783947874329),(290,348489191548199489154535333897286492471469),(291,1035923583015108649),(294,864792845494951977),(296,26587663490833593170085259791365873673),(298,33853944789819433645621292),(304,70125372288514442816274564),(305,633900865873871284634629971993),(310,7084346957107567919145),(322,596756620472206876977166549056),(326,138548733771828),(329,309519165997400627436425879556),(333,106115154256019),(336,170158797678685654460486787048509582540816),(341,4888617853694352581943778618884253),(342,4722659247085215539225),(343,2596440614552556958168967318724640),(348,139103322218702),(351,515045321926098099812703469702),(356,292185283408942786960655982628),(358,31435871654542306642804758),(363,596755108945871358279897497652),(364,9335137994716412035158),(374,274853519207739438184538759212),(378,9445868005351640129689),(379,292187098568775819360322641961),(384,864792845495762985),(386,8855234388183684874281),(388,4722659247084745777169),(389,576529479968325724),(393,36876591452319023966363667),(396,12282388532),(398,12013690932),(400,76473450389653256993685661),(403,105563317510208),(407,1139543211977162958),(409,101716839407668),(412,132505044263071),(414,9002857885867223318580),(415,72846230253995293899169938),(416,9002839868169239298100),(417,9002857882567748780084),(421,279253966913847318),(425,1013422079297904800),(426,23386713743380726939818594663471660476303365537833),(427,12886147136),(428,139103321096256),(429,623995533130305763731834478725),(439,77380144857963515462033613),(442,633901169101698146527235145905),(445,4888630234908134133606983519248409),(448,2150192940043835355005619037085725),(451,4722929483404158410777),(458,101717107744820),(468,833265996822650921),(469,1080992019110461481),(470,864792843481686057),(475,76473450434696397474938945),(479,1153054010858741905),(488,4722929496600915435549),(489,3726535067654991265837),(492,576529479028670515),(501,40047557368313410579592077305528623128),(502,132506655056073),(503,1638552),(505,140751314452670),(506,106115557072948),(508,140752992174270),(509,1753113),(512,9445818456958303740061),(515,69521536631060430337876121),(516,5192853996536622753972904786321449),(517,138546787024920),(518,4612194980716792520733),(519,1085491219952541841),(520,1135011021691519029),(521,1153045213624377377),(533,12953575596),(534,39881464619502530320583041452637585449),(540,8302003217600840179862),(544,4612235519710038859805),(547,12215058486),(550,139104395993309),(553,6789122480837670002741),(557,1013430327111311517),(560,9335133491666540036253),(561,118210788843673),(573,711614924975497271),(576,4612194980714980483113),(580,139104396026076),(590,11953868503918762827780),(595,38688024556629534756306975),(602,1139543211977138369),(604,12027736546106405347334),(612,623994626066979141990409805977),(615,1085491219617382590),(620,1153054010859241632),(622,123709756547255),(623,1245257),(624,532371647621369681289438625895),(625,132506252312766),(627,57430765657760713921413252),(637,127008022667396),(638,9798992004),(642,860287595594170409),(649,66797874463174074076405780),(659,38690238206451325834862609),(662,4722875446808518713392),(663,11693407049047375738404850135859177904093666836521),(666,9002857885867222401061),(676,671110017394835484),(704,109964048375872),(720,15099961385),(722,9224304376546313084980),(731,1245281),(733,66497856775238581174181940),(734,7099160311711353645711970716319774),(736,562980193548083220),(745,85770296369245),(759,562985691240636436),(764,122407650373614628820762655),(766,1085494518890438832),(769,2150098843603716459575852614696964),(772,139103322210505),(776,140752992059564),(790,14631420108),(791,117657945423957),(792,123709689569481),(799,968380035038945433),(807,4612194960923569881133),(808,7181353014),(811,13423050780),(827,720660062951104521),(833,3800484189480675614761),(853,34088551882774),(870,37480832969660160073408558),(872,5192893614852330425111442339733542),(888,529899092125700871961054986292),(889,8080529676185585819798),(911,1085494518890438849),(914,86321663098932),(923,576529479028670524),(945,1085491218744598681),(952,1013429776952729684),(955,16980549684),(956,16443547700),(965,37783470270965980770877486),(967,119861130412236),(971,846777894947946533),(974,1153058959533727916),(983,633901773896676373164203671724),(988,131955757547605),(1014,1787965337157812228),(1016,14352044306644888641580),(1017,1823994134176776196),(1019,7748326147773932134452),(1023,3318043),(1029,3252519),(1031,14352044320389790793794),(1034,1819512527466643500),(1039,6612323053149102333850735174090793),(1043,1085494519158989001),(1044,3318087),(1047,3318111),(1050,37388878215768879168136834541095936048),(1058,576529477887762492),(1065,7933005276386017091636),(1068,1013398437112283152),(1070,497709930947399875603196969013),(1071,123709421002837),(1083,16980385982),(1093,495452590638030889),(1107,37783101119882585729998880),(1139,3210026233591258038303),(1149,1013416031312650393),(1153,4722929490004449828941),(1181,5608368697541545656344),(1182,2535563674272599466825920662413334),(1183,131951596798037),(1185,8523364150336397279385),(1197,118209782145156),(1212,1085494517548261569),(1216,31435797858561011640344617),(1220,106115288719412),(1224,125357748199465),(1225,950360687451996212),(1262,5192853989889966067631084611747868),(1272,73752924452052735045443636),(1273,1638497),(1275,1835222),(1277,828757449729155124),(1278,855785096552300596),(1282,1013430876397641881),(1285,17181819091),(1287,60754426100887967289737362),(1288,3210012722792375951391),(1289,118211594150041),(1292,689133764974641182),(1299,126459138875433),(1303,1427417852666915983691998123186600310598909996),(1305,123708817023129),(1314,454893802491289620),(1319,1153060609204256956),(1321,8523409190179820527769),(1328,9445818456959310438560),(1330,127008023109833),(1338,157908631861047200754963323571792169304070),(1339,4722929499900859555885),(1342,981897982156251301),(1343,7047232732647238533152),(1344,689132662241525788),(1348,16443433158),(1355,725163659089313856),(1365,1153045213624918169),(1373,968358042658701342),(1374,689133764974657566),(1383,4280018456858795089940),(1385,35667111960142564081082390),(1386,1153060607928901792),(1390,38690238422650500254498852),(1395,576529479028662357),(1397,1099002568590901426),(1398,864776898751397949),(1399,31435797804513967284232230),(1400,869296436532379672),(1405,9445818464106941382829),(1408,16845750444),(1410,5192893617572524087132008326529116),(1413,4538430497678596292630),(1415,8892362091551219843205),(1416,9002857885867558862900),(1417,9445867996554339098780),(1428,68009604521225754697244822),(1429,3210026233591257939999),(1431,316950432715576974580040245289),(1432,38690238328050715803951124),(1435,62870046267194771252543621),(1439,9335065932723656401095),(1440,391843405895991315),(1442,7674552683927042113669),(1446,132506252337342),(1447,869295345343078550),(1448,38690238206451326304624665),(1450,38690238206451326304649245),(1460,140752992264399),(1465,14698602694),(1470,391843957598109715),(1473,7895895596213285339188),(1474,77380550740381280470048924),(1476,16912679036),(1480,4353854987593880854550),(1481,14315123789751604518916),(1483,15089999660526313381934),(1486,1153054010859184288),(1487,109964048924736),(1489,7416419867934143488133),(1497,9445872480361213517876),(1498,9445818459157327061168),(1499,869295895434641574),(1502,126457259827241),(1505,137454054547639),(1510,1013423728565346464),(1511,463904850171043881),(1518,137454457053343),(1523,14362787894),(1531,5903674262249337397300),(1534,828762948696850495),(1535,9445818456958303469725),(1538,547208187602506664617863192617),(1540,1080943081043664937),(1545,9003074083390563582116),(1547,574474001627545014367587459225),(1548,623969538125739141482160586782),(1549,9297978754048064987190),(1550,140753663148204),(1551,9298194926832661831741),(1557,100615985504308),(1565,1638487),(1571,4722659249834464370717),(1572,127008291610825),(1575,132506655170695),(1578,139103321907359),(1585,3726512549656854413353),(1588,9002857885867223064628),(1589,138551887888469),(1599,38689795484595756835610656),(1600,14430027955),(1601,16980385855),(1606,8818120190114856042544),(1607,495452590436827177),(1609,7010483411371250819207),(1613,118211594543305),(1615,262463237633904823839481896966),(1616,1182079702824743913664042263677468453510365188),(1617,16980123838),(1618,4169216384779895840776),(1622,37783101119884784954581024),(1623,968386083560874137),(1629,127008023134409),(1633,16980517054),(1641,38688024574644482551832593),(1642,4280131070491999150116),(1644,328789163828871193),(1652,140752992198846),(1653,1085494518957662409),(1654,14429905043),(1655,1135012121739755550),(1662,134698496589876),(1663,968389382095954055),(1664,14352044306644888551455),(1666,139104395993295),(1668,77379554418016523102191644),(1669,16980123831),(1670,981902929958609095),(1671,13423018069),(1672,85765463941141),(1675,4219251282054889266484086431613062),(1677,139104395649076),(1678,16174817452),(1682,968361891083747463),(1684,7933050317332106633369),(1686,139103724904655),(1699,127008023060630),(1700,8560329696077853892743),(1703,1044949476249747589),(1710,118210990366855),(1715,4722929479556069236765),(1722,38689795484596856615796777),(1726,4722929499900524109877),(1730,1153045213155156113),(1732,31132238184038101944623126),(1733,7416419867933874888756),(1735,132506654875825),(1740,118211594346649),(1744,77375089842012847052611625),(1747,14905446628856175190060),(1753,4612194960922965811241),(1757,510088726582195969156782882950),(1764,563012082741321796),(1765,1153022671958982828),(1766,1753288),(1774,1153054010859135136),(1778,132506655170726),(1786,1044962122311262409),(1788,1153054010859290825),(1793,463901001410486280),(1800,140754267545831),(1801,4612194960923167006737),(1804,72241878047169870420320452),(1808,7896071240446439505981),(1813,8449545644995674964101),(1814,1013398437112299536),(1816,123709890871453),(1817,7416307274094698725521),(1818,4353710854812477939737),(1821,38688024583651681806557201),(1823,123705796304977),(1827,8892402627247341117606),(1828,38689205188783199039651871),(1830,1153058959668330702),(1834,16846086279),(1835,1013422629590401181),(1838,16980386011),(1839,132506655170758),(1840,38689795687281930933903401),(1855,14698602646),(1861,7416419880578728534151),(1862,16980492513),(1864,1085491218744877209),(1865,14429659283),(1871,12027736547755672788998),(1873,14610298723676822274079),(1879,132506655138011),(1883,38688024583651682276335641),(1885,725163659088871452),(1886,1153027619761152153),(1889,626470203914094998882981716151),(1893,1153058959735447742),(1894,633883332685959260610618425368),(1903,38689795678274731679162409),(1904,9335137994716411772982),(1906,1130507972356915350),(1928,75566719198998234351788185),(1936,1013398437112578076),(1950,16913186940),(1951,17181663422),(1955,8301958181607116439685),(1962,4722875449008145948720),(1982,8560320698774203703348),(1984,9445818456958303461533),(1991,123709018349728),(1995,9003096601389707141321),(1997,9445746396615687774361),(1998,1044962122512392367),(1999,132506251894929),(2000,1013430875927552145),(2001,5866753748655930482821),(2003,968387732828446879),(2005,17181876462),(2014,1153045214095024288),(2018,968374537145335967),(2021,168799330070611756824142206481096799272996),(2022,1139534415614607388),(2036,14362542164),(2051,16846086342),(2052,1013428126947483831),(2055,1040449724912951449),(2065,131406069620886),(2066,20439172605000955516624356598647980070),(2072,38688024583651681806573585),(2074,15436791910),(2077,4612194984565083217980),(2102,83023128240212),(2103,824242854582845524),(2104,7932991764487489126534),(2105,140752589529248),(2106,8560329705973458854023),(2112,68010121102123462600949917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2081033 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x12b40f68c130b2d 0x128c10d82cd006a 0x237400382290ef2 0x1684343877f0b22) (w 0x21c003c8df09aa 0x1ec657810b119a 0x13f405d8e57141e 0x50c00981011a4a)) (q (w 0x2440168e93006e 0xd60068011010a 0x307c46e87550071 0xe62d0803f0b32) (w 0x29e4b480a71199 0xe409385af0159 0x16840078687014e 0x49c7d1886a815b))) (q (q (w 0x16bc32b88d30a4e 0x13ec08185a1001e 0x50c2058035015a 0x58c0168091010a) (w 0x340088013006e 0x5dc5ee8dba8177 0x68426387550afa 0x118c50981271f46)) (q (w 0x2408180bb119a 0xdc00980ad09f6 0x24401681631d26 0xd40068011010a) (w 0x53c0a480068013 0xe408581271576 0x1a1c01b8143014e 0x214c05c85a1001e)))) (q (q (q (w 0x4c04280350012 0x2440168011001a 0x38ec6418c18800f 0x38b40ec8ebb119a) (w 0x1c0d481e1039a 0x3400780370122 0x4c00885a10bfe 0x263bc89f0800f)) (q (w 0x165a016c0071a1d 0xd63aa87932102 0x25c44f081af00b5 0x225a01cc0130816) (w 0xf1437581850012 0x256c22b87250f86 0xc640058d5d0086 0x3c16f85b3110e))) (q (q (w 0x10e419380098b42 0x3ef43f080350072 0x4c0068461005a 0x164432880070022) (w 0x10ac308403982f6 0xb472b808680b7 0x2d5201cc0110072 0x222443e800b05be)) (q (w 0x21e00788871142 0x3ef404287e10b66 0x4c2d0800d005a 0xe601c80070022) (w 0x4c431689fb0b49 0x23c43f408588b6 0x1fc00380130092 0x2392024c039000e))))) (q (q (q (q (w 0x4e4005887f0486 0xd041a18301078a 0x11427e8023004a 0xd5c307851b09ca) (w 0x2a242bf86310c5a 0x29943f08c810b3a 0x3ef42608cbb1892 0xe402480a1005a)) (q (w 0x1c008800d0026 0x22646c488888073 0x2372024c5a10b66 0xc040248051010a) (w 0xd421c87e10216 0x340168fbd1cae 0x1a1c01c8347000e 0x2c2a01ac0130022))) (q (q (w 0x8a401f84410216 0x226443e88891142 0x3ef40f787e10b66 0xd1c0038035005a) (w 0x168434380390efe 0x264a01ac0130022 0x11427e8023004a 0xc04307851b09ca)) (q (w 0x16742bf86310c5a 0x32ec6248a650fc2 0xd40168fbd0982 0x340098039068e) (w 0x13a011c0070022 0xd62cc859d0eaa 0xd0c64d8e310321 0x1d2c3aa87930f2a)))) (q (q (q (w 0x115c1e280350012 0xc6416f85a1001e 0x17fc0bd893b0086 0x33b46ae84fd0e4a) (w 0x941164009910e 0x18b43e18f470e02 0x31245328a890eaa 0x13f400484c11976)) (q (w 0x35740218ced0e4a 0x215c18488870632 0x71c0ed893b10fe 0x4c006800f02f6) (w 0x8c0d480070bfe 0x232004c011005a 0x168400680871d86 0x2401680130022))) (q (q (w 0xe600388871112 0x228444b85dd0819 0x221c01c80a100c6 0x2443e8011001a) (w 0x7ba01cc0071112 0x115c1ee840b0142 0x2443e8039068e 0x34007888905be)) (q (w 0x1c00980110b42 0x16cc01680230352 0x1d2c1fa8c688013 0xc645e1802f1b96) (w 0xbe3f0888715e2 0x226472680991b41 0x1a3c11040398b42 0x14c02d8043a0e2)))))) (q (q (q (q (q (w 0xbc1a380390982 0x1a1c00680af1626 0x1f8401680070026 0x8c00481d303ba) (w 0x9ec12340078022 0x39544c48bb71b96 0x9c5c284470eae 0x10a004c7e10026)) (q (w 0x1304029805b2012 0x16cc00340238fc2 0x9e1848878800f 0x13ec5b984a10c59) (w 0xb62608a651286 0x1c0068163127d 0x49c018834a805f 0x8a42d0803f0216))) (q (q (w 0xe633a80508063 0x277c33a8031127d 0x238c03980268063 0x3c0ec8021024e) (w 0xbc4ab803109f6 0x4c00680070022 0x10e0938fa2804f 0x21e40218c4711c5)) (q (w 0x9c46083dd0a4e 0x2844f584fb0206 0xbc4ab800d0062 0x442d0800f000e) (w 0x1c4b7893f0026 0x9c01b893e804f 0x94a003c00d000e 0x4a41118b830f2e)))) (q (q (q (w 0xc641ca89fd06c2 0x2e8c00a86f0804f 0x1eba00ac39503b2 0x1ddc5d98a4f0116) (w 0x40ea017c7d90f1a 0x3cf471086bf0bba 0x26ec00a88b7005e 0x373444983950096)) (q (w 0x258c006894b0b66 0x1c2d1801110be 0x1e3c55e86f2802b 0x18743478df51efa) (w 0x7dc56e403191ae 0x395c01889bb0a5e 0x211420a8417083a 0x20d44df897b1aea))) (q (q (w 0xb7c2d0800f0d0e 0x4c2d1885f12c6 0x29f2022c0691e7a 0x18dc199849f15d6) (w 0x6340f680db0c72 0x1a3c6fa8e310326 0x1a43bc804b0c3a 0x2dc2a740498202)) (q (w 0x12e112883704ae 0xf62028c7d915a9 0x60400d82510526 0x1dfc16f81bf1c06) (w 0xf2c1ed800f0d0e 0x1afc573852e80b7 0x16c4de80311376 0x106c20e81011cae))))) (q (q (q (q (w 0x38841ed83cb082a 0x26fc4bd845708aa 0x1a1c41a80511e7a 0x258c16f85a1001e) (w 0xc600985a310be 0x6c12882930391 0x106c81a81bf1c06 0x3cf46ba8045082e)) (q (w 0x1d943bf883500a2 0x258c16f85a1001e 0x40400985a310be 0xbdc377805a808b) (w 0x28ba02dc6870efe 0x3d54481880f0096 0x26ec35f8ae71dbe 0xf2c02d89bd0092))) (q (q (w 0x1141e2844907b6 0x17fc4df897b0202 0x20d40288f3d0b5e 0xb7c2d0800f0d0e) (w 0x3734018885f12c6 0x5400985a31126 0x11600680070022 0x38ca024c2292049)) (q (w 0x3df46a48abd1706 0x1244de861d0d1e 0x8bc46b89bb0ace 0x1b1435f86c707a2) (w 0x110470981ab108a 0x22dc710814b0bba 0x14479e8031008a 0x3444988351b9a)))) (q (q (q (w 0x217c4b182df12f6 0x1a1c00a80070b46 0x4c00885a1001e 0x14c4730400d8eca) (w 0x1ee42d9800c802b 0x3c4446a4007800e 0x1672006c1a90366 0x10540968d990136)) (q (w 0xe2c007800d08aa 0x4c00389b505be 0x16dc4f9900f0f1a 0x1c4d58949136e) (w 0x256c2a489f0801b 0xc63bc83190276 0x16dc014838b114d 0x1fac06e88d50366))) (q (q (w 0xe2c16f800d0f32 0x26d4009800f088a 0x3600389ab1292 0xe64217803d0039) (w 0x760968b4f0eae 0x1bc1f180df1661 0xe6445a85d3070a 0x16dc4f9863f006e)) (q (w 0x344b08d0b136e 0x2524009800f1356 0x408c04f400d800e 0x27401a40299d1a) (w 0xa44db81bb082a 0x25843aa874f0eba 0x58c096801d1b32 0x3adc46a4029936a))))))) (q (q (q (q (q (q (w 0x21dc62a82df082a 0x15201ec5a106b2 0x31fc0d788d500da 0xeb40dd83d7082a) (w 0x26dc5a888b5088a 0x22442d0800f007a 0xb7c4a4800d0052 0xf60038013136a)) (q (w 0x4c00380291291 0x1dc7154029801a 0x353c69681e70756 0x18c415c85ed167e) (w 0x315472e80510c12 0x1166768d5d09fa 0x16742608a7f0069 0x26d416f85a1001e))) (q (q (w 0x4c006802907de 0x252401e800b0632 0x13bc24e4035800e 0x34042978dc91042) (w 0xf2c0188455135a 0x115c1e283dd07b6 0x1a1c4bb89b1001e 0x235400589b505be)) (q (w 0xf1463f40318272 0x3d1c83680250686 0x1304624874f0c5a 0xc44d78cbb14ca) (w 0xf418c800b006a 0x13f400b8045136e 0xa41f784df1aba 0x16844da800f088a)))) (q (q (q (w 0x25240068ced0026 0x172c1c34025800e 0x77430688b50012 0xfbc65d8fbd0c62) (w 0x744db87551122 0xd643f08bc309ba 0x2524006802512c2 0x26ba004c007001e)) (q (w 0x26d43438d47007e 0x4c004837d000e 0x49c72488d4801b 0xdf44f9800d001e) (w 0x26d416f89ab0012 0x26ac2db80070026 0x351c015400d800e 0x10544d786ab0216))) (q (q (w 0x1a1c3ed8ca3003e 0x4c3bf837d136a 0x1c0068961006e 0xb2464f401d8012) (w 0x963bf837d061e 0x1c4d5801d0b6d 0x18b42af842c803b 0x13ec5448b7306b6)) (q (w 0x26bc01684c114ca 0x27cc4db89b500d6 0x344b080371356 0x1c4da8687003a) (w 0x1dfc009837d001e 0x1c4d585b70012 0x294c03a88d4801b 0x13ec4b0824d002e))))) (q (q (q (q (w 0x26c403589af00c2 0x1d9c006834712ee 0xdf400389b50d0e 0x76004877f0026) (w 0x1bac20a8fcd0105 0xd64746887701ce 0x26d4343800d0fb2 0x24009837d001e)) (q (w 0xa6003801d1122 0x1a3c085893d1359 0x26bc26080530b3a 0xa44db83ef00d6) (w 0x25dc4d8801d1122 0x1dfc00389b50d0e 0x34009800906fa 0x105417b89ae803b))) (q (q (w 0x3a3443b80a10dd6 0x1c4da8687136e 0x4c004837d0efe 0x22d2014c01d001a) (w 0x840818043042e 0x49c01f89af09f6 0xdc4b089b5039a 0x35408580b48043)) (q (w 0x2a0469284fd002e 0x21b40bf81e1116a 0x8446a8309083a 0x3c749803712c2) (w 0xa400e800d0d0e 0x1c4da800906fa 0xb7c15640218026 0x302402f8e02805b)))) (q (q (q (w 0x3ef44d781e510da 0xb44b087e10046 0x74006800f032a 0x224400989b50012) (w 0x8e01083ef000e 0x27ec3168fa702d1 0x116c0e381311cae 0xb7c5a88301116a)) (q (w 0x341a3800f088a 0x241be8029003a 0xfbc4488013136a 0x1c01188d50042) (w 0x1f840e98fbc8013 0x8c46a800912c2 0x1c006802107de 0x360b581708013))) (q (q (w 0x11a00ec00913ed 0x3f347cd4021801e 0x18d41304023916a 0x2c4463487ad0c66) (w 0xe5401782191766 0x18c43c687d90632 0x129c4a440299cba 0x840d58cfd0052)) (q (w 0x18c455588d50046 0xfec61d8e5d1122 0x26dc3ec835905be 0x244d489b5001e) (w 0x4c00e85a1000e 0x3b94026807c8047 0xa609281a71e22 0x5c32f8a191651)))))) (q (q (q (q (q (w 0x26b4103861d0d1e 0x3d54176402d91aa 0x26bc01686bf030a 0x105c16f82230452) (w 0x25844d887f1100a 0x2d04301402d806e 0x324c27e402f81ee 0x38c2018c8d51432)) (q (w 0xc45a285bb0156 0x346568771078a 0x22d454081c117ee 0x25842d085ff136a) (w 0x224446a81cd006e 0x14b42de400d90da 0xc4c3c587128063 0x164c32284b30c8e))) (q (q (w 0xd6001857b0462 0x1fb419580411721 0x6453a403d81ea 0xd401e40018002) (w 0x2b3c2c940199016 0x194001803b01ea 0x664000801904ae 0x8463f8cd3032e)) (q (w 0x1d84343800f07ae 0x1fe4751841f0efa 0x362a001cd010ff6 0x32b48378aed03b2) (w 0xc1ca800b13fa 0x16844bb89b1088a 0xe20a89491122 0x1ec1828523057d)))) (q (q (q (w 0x13f414c8411140a 0x11f423c8e8b0c62 0x23ec1a98bcd0732 0x1f8401b84dd0536) (w 0x6540018961152e 0x742ff89b50026 0x30ec2d380230f32 0x241fd88911352)) (q (w 0xe20a80071292 0x38cc7d080df0a25 0x41d47ce8df50162 0x12044d6861d0d1e) (w 0x49461585a107ae 0x25843f08ebc8033 0x49401481a70032 0x31fa00cc9b5039a))) (q (q (w 0x866d983db0016 0xdc3ce878714ed 0x1bac01089610fc2 0x168414486c70e26) (w 0xc00c88d48043 0x25240108c3b082a 0x244d483fb1122 0x26d4343801d0046)) (q (w 0xe0078013000e 0x6ec010c00b08a9 0x2cdc00c80b28053 0xa642088523060a) (w 0x114c23e8479140a 0x2f341cc863109ce 0x10bc14d88fb06a6 0x2a5c3f0803709ba))))) (q (q (q (q (w 0x663cc85ff12c2 0x6416f80030051 0x1684011800f1292 0x30ec00989b5003a) (w 0x241fd88911352 0x1ec50c4003800e 0x93406f885d02c2 0x6622283470bde)) (q (w 0x13c42df881f0b25 0xbc30181650196 0x34016825900ba 0x25dc57683dd1cae) (w 0x111420a85a1136a 0x107446a81cd082e 0x1fc440087fb1122 0x26c46d388290ffe))) (q (q (w 0x12e2006c3490452 0x178200ace9f002a 0x172c3628fa1042e 0x1d042bc87a10f3e) (w 0x3401880150b26 0x26d411482270692 0x107444885a10bfe 0x20bc41487f11076)) (q (w 0x153a006c9b11b4e 0x1647aa87171206 0x6c3f98293040e 0x345be825304ae) (w 0x1fc46d38805106e 0x17fc4da89771362 0x3620d84170b42 0xf6c38b8e3f0e6d)))) (q (q (q (w 0x73400c800d0d8e 0x1a1c007841d11aa 0x1df400e80230ec2 0x30ec2d38013136a) (w 0x241fd88911352 0x12006c003000e 0xe04012800101c6 0x38c445a83e30b82)) (q (w 0x3cfc6748631140a 0x108c2108ad3135e 0x1a1c4bb89b1022e 0x1f8420a8c3b0ec2) (w 0xc18781f50232 0x16844da89a90efa 0xdc0098023003a 0xfec448800d12c2))) (q (q (w 0x3232000c0070012 0x235455587c10a86 0x344b087e10002 0x74343800f082a) (w 0xfec4488013136a 0x17e2000c0070012 0x542c985fb037a 0x89c5cb88151056)) (q (w 0x1d0c3a382250452 0xf2c08b88e71656 0xd0c3a787f6800b 0x283c0f9831d02ce) (w 0x5c02e8a19194a 0x26c411286030542 0xf140d489b512ee 0x111457681010796)))))))) (q (q (q (q (q (q (q (w 0x95a006c8d51122 0x14006834b0cee 0x113c0d48aed0202 0x111432781bb08aa) (w 0x1a1c4bb89b1001e 0x1df408988910ec2 0x41cc1fc4005936a 0x28444d788d50866)) (q (w 0x2a5c3f08037179e 0x17fc000800512c2 0x4c00e85a10046 0x22444d48c3b0b4e) (w 0xc003800907f6 0x2a5c2b38f8e8003 0x416f8c0912c2 0x17fc1fd8c3b1122))) (q (q (w 0x26d400489a9003a 0x253a000c013000e 0xe4a38951104e 0x221a002cf970c59) (w 0x180a003c941006e 0x291457783d301ca 0x7e41be8347028e 0x1fc45c94009861e)) (q (w 0x1d546cc8b88801b 0x1f7443b87bf12b2 0x4420a80158002 0x3cf41db862e802f) (w 0x168c00080170033 0x104c3d040178022 0x4b44a7401d88ae 0x61c2cc8f97112e)))) (q (q (q (w 0x1d543a9874b0b66 0x1e4c31687c10dea 0x445a687dd0f7e 0x2262011c4150002) (w 0x2372012c9511b32 0x323a014cc1f1f02 0x165c01284ad0c36 0x1bac37a80230b66)) (q (w 0x1f743df87c10eaa 0x105400080110026 0x127c37a8e188047 0x15943ee84cf0f82) (w 0x26ec6e680010d32 0xb600885a3082a 0x6a40058c0514c1 0xbe2d0800f08ae))) (q (q (w 0x3b2c2fe869306e9 0xc62b287dd0dea 0xbc1e283d7004d 0xb42d98dcd1126) (w 0x105400b80231296 0x4c2d080010fba 0x5f200bc0110b46 0x25c407482f909aa)) (q (w 0x4384801312b2 0x9e200887c8047 0x259a016c5cb0c19 0x323c30d88971466) (w 0x165c0128f97095a 0x1e4c31685b3030e 0x1bd43a587530eaa 0x963e087bf0dd6))))) (q (q (q (q (w 0x1f742d1801700ce 0x40088b4d0026 0xe44f04017882a 0x954016830a805f) (w 0x15842848709001e 0xb44458028805b 0x15842d0800f003a 0x1e1c3c9862d005e)) (q (w 0x1f043df86eb0dea 0x45a687dd10ee 0x17bc79e401d8026 0x6c65082d9001a) (w 0x94c01d87451376 0x8a46d0864b1116 0x1bac37a90351c06 0x106c00e89bf0f82))) (q (q (w 0x1f7420a841d082e 0x1dfc1a381470002 0x61a006c0130b42 0x28cc7498967067e) (w 0x1e4c31687c10dea 0x6e5a687dd0f7e 0x28cc00ec5b31131 0x1bac009888b12d2)) (q (w 0x1e4c31687c10dea 0x45a687dd0f7e 0x16cc7cb88968053 0x18b4014801b07de) (w 0x1efc3a587530f26 0x1d9400b800d00ce 0x445a687dd0b46 0x12006c4150002)))) (q (q (q (w 0x2ef43a587530f26 0x4c03c87bf144e 0x19940008b4d0fba 0x40d40188998800b) (w 0x4c33a868b000a 0x1f7460e40058002 0x140068289002f 0x420a80110b46)) (q (w 0xb66778958801b 0xbe4ac842f12e1 0xd66f28c4f0a09 0xfaa004c3c70011) (w 0x40c40d7887b1f3e 0xf1404a8959005a 0xb62d08455089e 0x1f74682816d065d))) (q (q (w 0x3c01680148073 0x4c008800d0002 0x5401082d6802b 0x16840068001001e) (w 0x5622280130022 0xedc449826308a9 0x5479e8be70f1a 0x1f742d1800d001e)) (q (w 0x4c00885a10002 0x3c1eb844e802b 0xee22d82aa805b 0x138c01d8b9d0c59) (w 0x6a40058c1b17fe 0x1f740078455089e 0x111400985a10002 0x168400a802d0f32)))))) (q (q (q (q (q (w 0x2e00680130022 0xb4005802117cd 0x1684006800f002a 0x14d2005c0130022) (w 0x102c1468cd90602 0x3eac4ec87570012 0x1bd4757814d1c22 0x11144f089a713ce)) (q (w 0x6a47de8409068e 0xf1404a87dd08aa 0x1684005877f089e 0x4007800d0026) (w 0x41cc05240098022 0x863ee8e11002b 0x8445e84c907dd 0x3ef404a800907ba))) (q (q (w 0x6a400087dd0812 0x1dfc22783c508aa 0x4c00885a10016 0x6a426c800f001a) (w 0x1f74006800f08aa 0x4c00885a10002 0x1f0437a80228013 0x43ee8cc3002e)) (q (w 0x38446fc82848017 0x1f743c684b5089a 0x84017800a8043 0x28cc684400b8002) (w 0x50c0b180068047 0x1f745a68024800f 0x400480670026 0x101a012c0110b46)))) (q (q (q (w 0x8c7908d091f7a 0x2772016c7dd05ea 0x10c417c802f8752 0xb4193842f0856) (w 0x4c00080210fba 0xbd401180a48077 0xba011c7dd1c22 0x2e7c2178d8f0862)) (q (w 0xec37a81070046 0x16843ee800f1ace 0x2c00980010042 0x1c0ab88888047) (w 0x942d98023000f 0x168c000800900ce 0x2ed468740258022 0x25a44e9801b05f2))) (q (q (w 0x1f0427186f50052 0x168c0338409002e 0x43ee80130efe 0x38d40168898802f) (w 0x7200dc9e1034a 0x10cc46e801b006e 0x401085a112d2 0x160200dc77f0026)) (q (w 0x4017c6f5020e 0x5c017801a8077 0x94009877f0812 0x168c0048067001a) (w 0xbe00080110fba 0x10ac6c784310489 0x6c37a8eaf005e 0xd1c3bf8409002e))))) (q (q (q (q (w 0x1f740048067004a 0x400985a30022 0x15c4d34009801a 0x1d34038400d904e) (w 0x344c889d919d6 0x1a0434586650002 0xd44a7400d8026 0x6e01b8896802f)) (q (w 0x13f40f38077161d 0x10fc6ae8ced067e 0x25440a28fbd01d2 0x1c2481a8a27177a) (w 0x1f74009868b0cea 0x242d180050002 0x18c40f840258022 0x1e475780171332))) (q (q (w 0x1a2c33280250dea 0x43ee80130d02 0x4400485a3000a 0x74749833e802f) (w 0x19d481a8a27177a 0x4400480130002 0x1e401a89ba804b 0x1400b8347004a)) (q (w 0x199434080110b46 0x1600080130012 0x22ac3418321128d 0x264a8894f12b2) (w 0x1d1418884991f95 0x5e0fd8c631302 0x259a012c77500e1 0x1574316401b8036)))) (q (q (q (w 0xa017cb73182e 0x1a2c3218001001a 0x26ea001c0130d02 0xc4a58f3d004a) (w 0x4c34086650002 0x2564770894e8007 0x269c19f89d8801b 0x16bc01c8ced1142)) (q (w 0x44000800d0b66 0x26ec16c8f3c801b 0x442d18001001a 0xb5c0198008801b) (w 0x269a004c621088a 0x230c4f081450d06 0x5c1e283d5012a 0x5e16985a10e12))) (q (q (w 0x346c012c5b30815 0x43b28009002e 0x4400680050026 0x17f47468c6a8013) (w 0x4416880090dea 0x400c80050002 0x19a004c0110b46 0x2e00885a30016)) (q (w 0x27844e9844d0911 0x2433a86810006 0x168c00080130016 0x3e7c43d40038022) (w 0xb742d980391142 0x400880050026 0x1f7400f80248013 0x400480670042))))))) (q (q (q (q (q (q (w 0x1684001877f0b46 0x912005c0130022 0x9ec3ee86f51d5e 0x278433a800a801b) (w 0x844b88d1d001a 0xc1a3800900ce 0x1416880010026 0x872001c0110b46)) (q (w 0x3e7c44340098daa 0x3e7c435400b90c6 0x225a00bc00107de 0x5c00488731f3e) (w 0x16cc2d7800b033e 0x400887dd05a2 0x66002801305ba 0x8604980771a2d))) (q (q (w 0x168400783d7165d 0x37e42e580190006 0x4c16e85af002e 0x400887dd000a) (w 0x215c7e280208033 0x13f400c81630632 0x357413d8b13048e 0x67c67681450aca)) (q (w 0x16cc2d7800b002e 0x1e6400087dd05a2 0x1400982dd0006 0x16bc00b400b8022) (w 0xb44000800b0bfa 0x1400982dd0022 0x21fc6c288568017 0x5147de80a91c5a)))) (q (q (q (w 0x1f742d985af002e 0x1416e80030002 0x4c00885a10016 0xcf4634821e802f) (w 0x184c42c83c50602 0x14842ee8d7d0f3e 0x15843988b050d7a 0xb0c33184c70c5a)) (q (w 0x1d4c3ab87871602 0x347d587c10d1a 0x1bd403c8eaf1c22 0xb443b2800f002e) (w 0x111400180010fba 0x44002801305ba 0x72005c00b068e 0x19d403c88751f3e))) (q (q (w 0x44000800b0cca 0x2e002801305ba 0x168c2d983bf1125 0xb74005822f0fba) (w 0x400880050026 0xb40138ecc8017 0x1c0118d6709c6 0x16843ee85ff001e)) (q (w 0x19c00187990026 0x168c00087090016 0xe2d785b30022 0x105401b8355030d) (w 0x16843ee8409003e 0x25a4748899e800f 0xa400d4007800e 0x102400f8009082a))))) (q (q (q (q (w 0x343c44488991a3a 0x16bc001877f000e 0x1f7400282d10b66 0x2c03380130b42) (w 0xe00885a30002 0x1f04217800d1a39 0xec003c7dd0dea 0x2c033800505a2)) (q (w 0x3600885a30002 0x2ef44b480091a39 0x340018675144e 0xb4400887dd0016) (w 0xe0008013000a 0xabc1e383d70d99 0x6cc66a845508a2 0x14244d688d503f6))) (q (q (w 0x1d9c7cb8415087e 0x1d743ac804f1a1a 0x167404087550e9e 0x4384800f0b32) (w 0x26bc3bd80130716 0x27cc0968e7f0006 0xc4d589490b6e 0x49c23d834a800b)) (q (w 0x8a41c5803f0216 0x16dc0098003135e 0x27dc00189ab000a 0x13043ac802e800b) (w 0x29943498e4719d6 0x1bd42db89f313ee 0xc00089ab000a 0x2ffc044862c800b)))) (q (q (q (w 0x1f740a281db081e 0x10244d4400985f6 0x2e114841d1656 0x3600080390009) (w 0x172c4488d111661 0x67c0518f9f0012 0x15ac0018013001e 0xefc44840098002)) (q (w 0x334c436800907f6 0x400287dd07ae 0xe2c007800d136e 0x5fa004c0030026) (w 0x357445a824717fa 0x22441f7837b028a 0x40cf816304f6 0x26dc00280130716))) (q (q (w 0x2418c8003001a 0x76429388b48013 0x22441df8ddd10da 0x1f7400483fb1b9a) (w 0x344db8001000a 0xc009838b001e 0x13845558fe88013 0x1f0427186eb0ac2)) (q (w 0x1dec00488d5087e 0x143ee8003135e 0x36641f740098002 0x1bd43ee83ed1416) (w 0x7c4018400d8002 0x346e685650d26 0x143ee80090dea 0x401c3df40098002)))))) (q (q (q (q (w 0x10246d08415095a 0x1dfc00087dd0026 0x1d8c00588d4801b 0x341fd8dcd1122) (w 0x143ee80130716 0x244a4877f0002 0x2bb422840098006 0x5420a81a903b2)) (q (w 0x38443e089b707de 0x1114007803907da 0x143ee80130716 0xc00489af0dea) (w 0x7846ee400b8002 0xc415e8afb04da 0x22442b285fd0d26 0x1bd400583fb1b9a))) (q (q (w 0x143ee8009135e 0x111400180010026 0x3abc1b7862c800b 0x12f44fb86f50fba) (w 0x265c4d68e5f104e 0x19d43458681135e 0xc0008013000a 0xe3c01b8890800b)) (q (w 0x7c01b4009870a 0x19d43bd80090fbe 0xc00289610026 0xce41f9400b8002) (w 0x26b408b86d111aa 0x2f3c0638ad3082a 0x1f7c4d880370ece 0x144b080090002)))) (q (q (q (w 0x8a433a877b0006 0xbe40be400f8026 0x34a467f4011833e 0x563ef842f026a) (w 0x16dc00a800b1291 0x25844fb802b1356 0xc0098001000a 0x2da44bc80968017)) (q (w 0xac00589af0dea 0x144b087df13ee 0x2242005c0010006 0x26a46e683fb001e) (w 0x240058675001a 0x4c001800512c2 0x13540088dcc8013 0x26bc004894901d2))) (q (w 0x258400087090026 0x260058003000a 0x1c7c6c780071b99 0x144b0800b0012) (w 0x10006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h44 h60 h81 h106 h111 h123 h127 h188
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2081033 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3469,(R u1 Z3 1),(R u1 Z3 1)⟩,Z903,Z1543,(R u44 Z2446 44)⟩,⟨⟨Z185,Z3920,Z185,Z185⟩,(R u85 Z1066 85),Z1659,(R u60 Z2662 60)⟩,⟨⟨Z497,Z4006,Z497,Z497⟩,Z1229,(R u101 Z1896 101),(R u127 Z2850 127)⟩,⟨⟨Z704,Z4086,Z704,Z704⟩,Z1405,(R u121 Z2109 121),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z933 u81 81),Z1565,Z2541⟩,⟨⟨(R Z297 u69 69),Z3938,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1108 85),Z1751,(R Z2694 u124 124)⟩,⟨⟨Z542,Z4030,Z542,Z542⟩,(R u121 Z1277 121),(R u101 Z1939 101),Z2895⟩,⟨⟨(R Z772 u111 111),Z4108,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1434,(R u44 Z2225 44),(R Z3181 u190 190)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,Z980,(R u127 Z1599 127),Z2593⟩,⟨⟨Z403,Z3957,Z403,Z403⟩,(R u85 Z1159 85),Z1799,Z2765⟩,⟨⟨Z564,Z4050,Z564,Z564⟩,Z1338,(R Z2009 u111 111),(R u57 Z2924 57)⟩,⟨⟨Z799,Z4128,Z799,Z799⟩,(R u85 Z1493 85),(R u101 Z2310 101),(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩⟩,⟨⟨⟨Z160,Z3901,Z160,Z160⟩,Z1026,Z1638,(R Z2645 u123 123)⟩,⟨⟨Z462,Z3976,Z462,Z462⟩,Z1201,Z1854,Z2798⟩,⟨⟨(R Z617 u108 108),(R Z4068 u106 106),(R Z617 u108 108),(R Z617 u108 108)⟩,(R Z1389 u123 123),Z2051,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z821,Z4152,Z821,Z821⟩,Z1518,Z2351,(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R u65 Z19 65),(R u65 Z19 65)⟩,Z920,Z1547,Z2477⟩,⟨⟨Z190,Z3925,Z190,Z190⟩,Z1076,(R u37 (R u1 Z1678 1) 37),Z2666⟩,⟨⟨(R Z510 u106 106),Z4018,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1233,Z1905,Z2859⟩,⟨⟨Z718,Z4091,Z718,Z718⟩,Z1411,(R u44 Z2130 44),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R u65 Z66 65),(R u65 Z66 65)⟩,Z945,Z1580,(R Z2567 u178 178)⟩,⟨⟨Z334,Z3944,Z334,Z334⟩,(R u85 Z1112 85),(R Z1760 u106 106),(R Z2699 u124 124)⟩,⟨⟨Z546,Z4036,Z546,Z546⟩,(R Z1310 u154 154),Z1958,Z2905⟩,⟨⟨Z777,(R Z4114 u106 106),Z777,Z777⟩,(R Z1444 u124 124),(R u60 (R u44 Z2233 44) 60),Z3199⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3820,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z986 u81 81),Z1609,(R Z2615 u179 179)⟩,⟨⟨(R u1 Z420 1),Z3964,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1169 85),Z1809,Z2770⟩,⟨⟨Z594,(R Z4054 u106 106),Z594,Z594⟩,Z1358,Z2025,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z808,Z4134,Z808,Z808⟩,Z1503,(R Z2325 u111 111),(R u60 Z3276 60)⟩⟩,⟨⟨⟨Z173,Z3905,Z173,Z173⟩,Z1036,Z1643,(R u60 Z2649 60)⟩,⟨⟨Z472,Z3983,Z472,Z472⟩,Z1215,(R Z1868 u108 108),Z2804⟩,⟨⟨Z647,Z4072,Z647,Z647⟩,(R Z1393 u123 123),Z2056,(R u57 Z2951 57)⟩,⟨⟨Z827,Z4159,Z827,Z827⟩,Z1527,Z2369,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R u65 Z27 65),(R u65 Z27 65)⟩,Z924,Z1551,(R (R Z2484 u108 108) u111 111)⟩,⟨⟨Z284,(R Z3929 u106 106),Z284,Z284⟩,(R u21 Z1081 21),(R u101 (R u65 Z1704 65) 101),Z2677⟩,⟨⟨Z524,Z4022,Z524,Z524⟩,(R u57 Z1242 57),(R u37 Z1910 37),(R Z2880 u184 184)⟩,⟨⟨Z722,Z4096,Z722,Z722⟩,Z1421,Z2170,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R u65 Z70 65),(R u65 Z70 65)⟩,Z962,(R u127 Z1588 127),Z2579⟩,⟨⟨(R Z349 u69 69),Z3948,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1131 21),Z1773,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z551,Z4040,Z551,Z551⟩,(R Z1314 u154 154),(R u37 Z1970 37),Z2909⟩,⟨⟨Z785,(R Z4118 u106 106),Z785,Z785⟩,(R u21 Z1452 21),(R u44 Z2238 44),Z3208⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,Z992,(R Z1629 u160 160),(R Z2620 u179 179)⟩,⟨⟨(R u65 Z437 65),Z3968,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1182,Z1815,Z2790⟩,⟨⟨Z602,Z4058,Z602,Z602⟩,(R Z1365 u155 155),Z2042,(R u121 Z2934 121)⟩,⟨⟨Z812,Z4139,Z812,Z812⟩,Z1510,Z2339,(R u60 Z3282 60)⟩⟩,⟨⟨⟨Z177,Z3909,Z177,Z177⟩,Z1040,Z1648,Z2654⟩,⟨⟨Z478,Z3990,Z478,Z478⟩,Z1219,(R u37 Z1879 37),(R Z2830 u63 63)⟩,⟨⟨(R Z665 u69 69),Z4077,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1397,Z2064,(R u57 Z2955 57)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1533,(R Z2376 u106 106),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3602,(R u1 Z37 1),(R u1 Z37 1)⟩,Z928,Z1556,Z2488⟩,⟨⟨Z290,Z3933,Z290,Z290⟩,(R u85 Z1104 85),Z1729,Z2685⟩,⟨⟨Z532,Z4026,Z532,Z532⟩,(R u121 Z1265 121),(R u101 Z1935 101),Z2886⟩,⟨⟨Z734,Z4104,Z734,Z734⟩,Z1426,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3158⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,(R u1 Z90 1),(R u1 Z90 1)⟩,Z970,(R u127 Z1595 127),Z2589⟩,⟨⟨Z388,Z3952,Z388,Z388⟩,(R u21 Z1144 21),Z1788,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z557,Z4044,Z557,Z557⟩,Z1331,(R u101 Z1988 101),(R u57 Z2918 57)⟩,⟨⟨Z793,Z4124,Z793,Z793⟩,(R u85 Z1481 85),(R u60 (R u44 Z2243 44) 60),(R u127 Z3252 127)⟩⟩,⟨⟨⟨Z147,Z3896,Z147,Z147⟩,(R Z1015 u148 148),Z1633,Z2639⟩,⟨⟨(R u65 Z447 65),Z3972,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1196,Z1845,Z2794⟩,⟨⟨(R Z613 u108 108),Z4063,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1373,Z2046,(R u121 Z2942 121)⟩,⟨⟨Z816,Z4146,Z816,Z816⟩,Z1514,Z2345,(R u127 Z3293 127)⟩⟩,⟨⟨⟨Z181,Z3914,Z181,Z181⟩,(R u21 (R Z1059 u5 5) 21),Z1655,(R u60 Z2658 60)⟩,⟨⟨Z486,Z3999,Z486,Z486⟩,Z1223,(R u101 Z1891 101),Z2839⟩,⟨⟨(R Z670 u69 69),(R Z4082 u106 106),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u60 Z1401 60),(R u57 Z2076 57),(R u121 Z2981 121)⟩,⟨Z897,Z1539,Z2395,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3473,(R u1 Z9 1),(R u1 Z9 1)⟩,Z904,Z1544,(R Z2459 u176 176)⟩,⟨⟨Z186,Z3922,Z186,Z186⟩,(R u85 Z1068 85),(R u37 (R u1 Z1666 1) 37),Z2663⟩,⟨⟨Z499,Z4009,Z499,Z499⟩,Z1230,(R u101 Z1898 101),Z2851⟩,⟨⟨Z705,Z4087,Z705,Z705⟩,(R u60 Z1407 60),(R Z2112 u106 106),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R u65 Z63 65),(R u65 Z63 65)⟩,Z936,Z1570,(R Z2562 u178 178)⟩,⟨⟨(R Z298 u69 69),Z3940,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1109 85),Z1754,(R Z2695 u124 124)⟩,⟨⟨Z543,Z4032,Z543,Z543⟩,(R u121 Z1280 121),(R u101 Z1940 101),Z2897⟩,⟨⟨(R Z773 u111 111),Z4109,(R Z773 u111 111),(R Z773 u111 111)⟩,Z1437,(R u60 (R u44 Z2226 44) 60),(R Z3182 u190 190)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3814,(R u65 Z115 65),(R u65 Z115 65)⟩,Z982,Z1600,Z2594⟩,⟨⟨Z404,Z3959,Z404,Z404⟩,(R u85 Z1166 85),Z1800,Z2766⟩,⟨⟨Z565,Z4051,Z565,Z565⟩,Z1339,Z2011,(R u57 Z2925 57)⟩,⟨⟨Z804,Z4129,Z804,Z804⟩,Z1496,(R u101 Z2311 101),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩⟩,⟨⟨⟨Z161,Z3902,Z161,Z161⟩,Z1028,Z1640,(R Z2646 u123 123)⟩,⟨⟨Z465,Z3977,Z465,Z465⟩,Z1202,(R Z1865 u108 108),Z2799⟩,⟨⟨Z618,Z4069,Z618,Z618⟩,(R Z1390 u123 123),Z2052,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z822,Z4154,Z822,Z822⟩,Z1519,Z2358,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,Z1548,Z2481⟩,⟨⟨Z191,Z3926,Z191,Z191⟩,(R u21 Z1077 21),(R u101 (R u65 Z1692 65) 101),(R u60 Z2667 60)⟩,⟨⟨Z512,Z4019,Z512,Z512⟩,Z1234,(R u37 Z1906 37),Z2863⟩,⟨⟨Z719,Z4092,Z719,Z719⟩,(R u60 Z1412 60),(R u44 Z2132 44),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R u65 Z67 65),(R u65 Z67 65)⟩,Z954,(R u127 Z1583 127),Z2568⟩,⟨⟨Z335,Z3945,Z335,Z335⟩,Z1128,(R Z1763 u106 106),Z2700⟩,⟨⟨Z547,Z4037,Z547,Z547⟩,(R Z1311 u154 154),(R u37 Z1959 37),Z2906⟩,⟨⟨Z780,(R Z4115 u106 106),Z780,Z780⟩,(R Z1445 u124 124),(R u60 (R u44 Z2235 44) 60),Z3205⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3821,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z988 u81 81),Z1614,(R Z2616 u179 179)⟩,⟨⟨(R u1 Z424 1),Z3965,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u85 Z1170 85),Z1811,Z2776⟩,⟨⟨Z596,Z4055,Z596,Z596⟩,(R Z1362 u155 155),Z2030,(R u121 Z2931 121)⟩,⟨⟨Z809,Z4135,Z809,Z809⟩,Z1504,Z2329,(R u60 Z3277 60)⟩⟩,⟨⟨⟨Z174,Z3906,Z174,Z174⟩,Z1037,Z1644,Z2651⟩,⟨⟨Z473,Z3985,Z473,Z473⟩,Z1216,(R Z1869 u108 108),Z2806⟩,⟨⟨Z648,Z4073,Z648,Z648⟩,Z1394,Z2057,(R u57 Z2952 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4163,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1529,Z2370,(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3522,(R u65 Z32 65),(R u65 Z32 65)⟩,Z925,Z1552,(R Z2485 u111 111)⟩,⟨⟨Z285,Z3930,Z285,Z285⟩,(R u21 Z1083 21),Z1712,Z2679⟩,⟨⟨Z528,(R Z4023 u106 106),Z528,Z528⟩,(R u57 Z1245 57),(R u101 Z1932 101),(R Z2881 u184 184)⟩,⟨⟨Z723,Z4099,Z723,Z723⟩,Z1422,(R Z2196 u171 171),(R u127 (R u121 Z3143 121) 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,(R u65 Z71 65),(R u65 Z71 65)⟩,Z967,(R u127 Z1589 127),Z2580⟩,⟨⟨(R Z352 u69 69),Z3949,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1133 21),Z1782,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z554,Z4041,Z554,Z554⟩,Z1316,(R u37 Z1972 37),Z2910⟩,⟨⟨Z787,(R Z4119 u106 106),Z787,Z787⟩,(R u21 Z1462 21),(R u60 (R u44 Z2239 44) 60),Z3209⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1011 u148 148),(R Z1630 u160 160),Z2626⟩,⟨⟨(R u65 Z440 65),Z3969,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1187,Z1817,Z2791⟩,⟨⟨Z603,Z4059,Z603,Z603⟩,(R Z1366 u155 155),Z2043,(R u121 Z2939 121)⟩,⟨⟨Z813,Z4141,Z813,Z813⟩,Z1511,Z2341,(R u60 Z3283 60)⟩⟩,⟨⟨⟨Z178,Z3910,Z178,Z178⟩,Z1041,Z1652,(R u60 Z2655 60)⟩,⟨⟨Z479,Z3993,Z479,Z479⟩,Z1220,(R u37 (R Z1888 u5 5) 37),(R Z2832 u63 63)⟩,⟨⟨(R Z666 u69 69),Z4079,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u60 Z1398 60),(R u57 Z2067 57),(R u57 Z2956 57)⟩,⟨Z883,Z1536,(R Z2377 u106 106),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3610,(R u1 Z38 1),(R u1 Z38 1)⟩,Z929,Z1558,(R u57 Z2490 57)⟩,⟨⟨Z291,Z3934,Z291,Z291⟩,(R u85 Z1105 85),Z1732,Z2686⟩,⟨⟨Z534,Z4027,Z534,Z534⟩,(R u121 Z1268 121),(R u101 Z1936 101),Z2888⟩,⟨⟨Z751,Z4105,Z751,Z751⟩,Z1428,(R (R Z2220 u108 108) u123 123),Z3178⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3742,(R u1 Z92 1),(R u1 Z92 1)⟩,Z971,Z1596,Z2590⟩,⟨⟨Z400,Z3953,Z400,Z400⟩,(R u85 Z1156 85),Z1796,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z558,Z4045,Z558,Z558⟩,Z1335,(R u101 Z1996 101),(R u57 Z2919 57)⟩,⟨⟨Z794,Z4125,Z794,Z794⟩,(R u85 Z1482 85),Z2276,(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩⟩,⟨⟨⟨Z151,Z3897,Z151,Z151⟩,Z1019,Z1634,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z450 65),Z3973,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1197,Z1847,Z2795⟩,⟨⟨(R Z614 u108 108),Z4065,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1375,Z2048,(R u121 Z2943 121)⟩,⟨⟨Z818,Z4148,Z818,Z818⟩,Z1515,Z2346,(R u127 Z3294 127)⟩⟩,⟨⟨⟨Z182,Z3916,Z182,Z182⟩,(R u85 Z1060 85),Z1656,Z2659⟩,⟨⟨Z488,Z4001,Z488,Z488⟩,Z1224,(R u101 Z1892 101),(R u127 Z2840 127)⟩,⟨⟨Z671,Z4083,Z671,Z671⟩,Z1402,(R u57 Z2080 57),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z898,Z1540,Z2400,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3488,(R u1 Z10 1),(R u1 Z10 1)⟩,Z906,Z1545,Z2475⟩,⟨⟨Z187,Z3923,Z187,Z187⟩,(R u85 Z1073 85),(R u37 (R u1 Z1672 1) 37),(R u60 Z2664 60)⟩,⟨⟨Z502,Z4013,Z502,Z502⟩,Z1231,(R u101 Z1901 101),(R u127 Z2852 127)⟩,⟨⟨Z707,Z4089,Z707,Z707⟩,(R u60 Z1409 60),(R u44 Z2121 44),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R u65 Z64 65),(R u65 Z64 65)⟩,Z941,(R Z1577 u63 63),(R Z2563 u178 178)⟩,⟨⟨Z331,Z3941,Z331,Z331⟩,(R u85 Z1110 85),Z1757,(R Z2697 u124 124)⟩,⟨⟨Z544,Z4034,Z544,Z544⟩,Z1288,(R u101 Z1941 101),Z2901⟩,⟨⟨(R Z774 u111 111),Z4110,(R Z774 u111 111),(R Z774 u111 111)⟩,(R Z1442 u124 124),(R u60 (R u44 Z2229 44) 60),(R Z3184 u190 190)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z983 u81 81),Z1606,Z2610⟩,⟨⟨Z405,Z3961,Z405,Z405⟩,(R u85 Z1167 85),Z1801,Z2767⟩,⟨⟨Z592,Z4052,Z592,Z592⟩,Z1340,Z2017,(R u57 Z2927 57)⟩,⟨⟨Z805,Z4131,Z805,Z805⟩,Z1500,(R u101 Z2320 101),Z3264⟩⟩,⟨⟨⟨Z163,Z3903,Z163,Z163⟩,Z1033,Z1641,Z2647⟩,⟨⟨Z469,Z3979,Z469,Z469⟩,Z1213,(R Z1866 u108 108),Z2802⟩,⟨⟨(R Z642 u5 5),Z4070,(R Z642 u5 5),(R Z642 u5 5)⟩,(R Z1391 u123 123),Z2054,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z823,Z4155,Z823,Z823⟩,Z1520,Z2359,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R u65 Z23 65),(R u65 Z23 65)⟩,Z922,Z1549,(R (R Z2482 u108 108) u111 111)⟩,⟨⟨Z192,Z3927,Z192,Z192⟩,(R u21 Z1078 21),(R u101 (R u65 Z1698 65) 101),Z2674⟩,⟨⟨Z518,Z4020,Z518,Z518⟩,Z1235,(R u37 Z1907 37),Z2874⟩,⟨⟨Z720,Z4094,Z720,Z720⟩,(R u60 Z1413 60),Z2135,(R u127 (R u121 Z3132 121) 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R u65 Z68 65),(R u65 Z68 65)⟩,Z956,Z1584,Z2573⟩,⟨⟨Z336,Z3946,Z336,Z336⟩,Z1129,Z1765,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z548,Z4038,Z548,Z548⟩,(R Z1312 u154 154),(R u37 Z1960 37),Z2907⟩,⟨⟨Z781,(R Z4116 u106 106),Z781,Z781⟩,(R Z1446 u124 124),(R u44 Z2236 44),Z3206⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,Z989,(R Z1627 u160 160),(R Z2618 u179 179)⟩,⟨⟨(R Z429 u137 137),Z3966,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u85 Z1171 85),Z1813,Z2777⟩,⟨⟨Z597,Z4056,Z597,Z597⟩,(R Z1363 u155 155),Z2031,(R u121 Z2932 121)⟩,⟨⟨Z810,Z4136,Z810,Z810⟩,Z1506,Z2333,Z3279⟩⟩,⟨⟨⟨Z175,(R Z3907 u106 106),Z175,Z175⟩,Z1038,Z1646,(R u60 Z2652 60)⟩,⟨⟨Z475,Z3987,Z475,Z475⟩,Z1217,(R Z1870 u108 108),Z2812⟩,⟨⟨Z651,Z4074,Z651,Z651⟩,Z1395,Z2060,(R u57 Z2953 57)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1530,Z2371,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3524,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z926,Z1553,(R (R Z2486 u108 108) u111 111)⟩,⟨⟨Z287,Z3931,Z287,Z287⟩,(R u21 Z1085 21),Z1726,Z2680⟩,⟨⟨Z529,Z4024,Z529,Z529⟩,(R u57 Z1248 57),(R u101 Z1933 101),(R Z2884 u184 184)⟩,⟨⟨Z724,Z4100,Z724,Z724⟩,Z1423,Z2211,(R u127 (R u121 Z3144 121) 127)⟩⟩,⟨⟨⟨Z87,Z3670,Z87,Z87⟩,Z968,Z1591,Z2586⟩,⟨⟨Z353,(R Z3950 u106 106),Z353,Z353⟩,(R u21 Z1140 21),Z1784,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z555,Z4042,Z555,Z555⟩,Z1325,(R u101 Z1985 101),Z2911⟩,⟨⟨Z789,(R Z4120 u106 106),Z789,Z789⟩,(R u85 Z1475 85),(R u60 (R u44 Z2240 44) 60),Z3210⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,(R Z1013 u148 148),(R Z1631 u160 160),Z2627⟩,⟨⟨(R u65 Z441 65),(R Z3970 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1191,Z1818,Z2792⟩,⟨⟨Z608,Z4060,Z608,Z608⟩,Z1369,Z2044,(R u121 Z2940 121)⟩,⟨⟨Z814,Z4143,Z814,Z814⟩,Z1512,Z2342,Z3284⟩⟩,⟨⟨⟨Z179,Z3911,Z179,Z179⟩,(R u21 Z1049 21),Z1653,(R u60 Z2656 60)⟩,⟨⟨Z481,(R Z3995 u106 106),Z481,Z481⟩,Z1221,(R u101 Z1889 101),(R u127 Z2837 127)⟩,⟨⟨(R Z668 u69 69),Z4080,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1399,(R u57 Z2070 57),(R u121 Z2977 121)⟩,⟨Z894,Z1537,(R Z2380 u106 106),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3612,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z930 u81 81),Z1559,(R u121 Z2516 121)⟩,⟨⟨Z293,Z3935,Z293,Z293⟩,(R u85 Z1106 85),Z1734,Z2689⟩,⟨⟨Z539,Z4028,Z539,Z539⟩,(R u121 Z1271 121),(R u101 Z1937 101),Z2889⟩,⟨⟨Z756,Z4106,Z756,Z756⟩,Z1431,(R (R (R Z2221 u108 108) u111 111) u123 123),(R Z3179 u190 190)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3755,(R u1 Z102 1),(R u1 Z102 1)⟩,Z972,(R u127 Z1597 127),Z2591⟩,⟨⟨Z401,Z3954,Z401,Z401⟩,(R u85 Z1157 85),Z1797,Z2753⟩,⟨⟨Z559,Z4046,Z559,Z559⟩,Z1336,(R u101 Z1997 101),(R u57 Z2922 57)⟩,⟨⟨Z796,Z4126,Z796,Z796⟩,(R u85 Z1487 85),(R u37 Z2278 37),(R u127 (R Z3259 u123 123) 127)⟩⟩,⟨⟨⟨Z153,Z3898,Z153,Z153⟩,Z1020,Z1635,(R Z2642 u123 123)⟩,⟨⟨Z455,Z3974,Z455,Z455⟩,Z1199,Z1848,Z2796⟩,⟨⟨(R Z615 u108 108),Z4066,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1381,Z2049,(R u121 Z2944 121)⟩,⟨⟨Z819,Z4149,Z819,Z819⟩,Z1516,Z2348,(R u127 Z3298 127)⟩⟩,⟨⟨⟨Z183,Z3918,Z183,Z183⟩,(R u85 Z1062 85),Z1657,Z2660⟩,⟨⟨Z491,Z4003,Z491,Z491⟩,Z1226,(R u101 Z1894 101),(R u127 Z2841 127)⟩,⟨⟨Z698,Z4084,Z698,Z698⟩,(R u60 Z1403 60),(R u121 Z2102 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z899,Z1541,(R Z2406 u63 63),Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3491,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z908,Z1546,Z2476⟩,⟨⟨Z189,Z3924,Z189,Z189⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 (R u1 Z1677 1) 37),(R u60 Z2665 60)⟩,⟨⟨(R Z507 u106 106),Z4017,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1232,(R u101 (R Z1904 u69 69) 101),Z2855⟩,⟨⟨Z715,Z4090,Z715,Z715⟩,(R u60 Z1410 60),(R u44 Z2128 44),Z3105⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R u65 Z65 65),(R u65 Z65 65)⟩,Z944,(R Z1579 u63 63),(R Z2565 u178 178)⟩,⟨⟨Z333,Z3943,Z333,Z333⟩,(R u85 Z1111 85),(R Z1759 u106 106),(R Z2698 u124 124)⟩,⟨⟨Z545,Z4035,Z545,Z545⟩,(R Z1309 u154 154),Z1957,Z2903⟩,⟨⟨(R Z775 u111 111),Z4112,(R Z775 u111 111),(R Z775 u111 111)⟩,(R Z1443 u124 124),(R u60 (R u44 Z2231 44) 60),Z3193⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z985 u81 81),Z1608,Z2613⟩,⟨⟨(R u1 Z408 1),Z3963,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1168 85),Z1808,Z2768⟩,⟨⟨Z593,Z4053,Z593,Z593⟩,Z1341,Z2019,(R u57 Z2928 57)⟩,⟨⟨Z807,Z4133,Z807,Z807⟩,Z1501,(R u101 Z2322 101),(R u60 Z3275 60)⟩⟩,⟨⟨⟨Z172,Z3904,Z172,Z172⟩,Z1034,Z1642,Z2648⟩,⟨⟨Z471,Z3981,Z471,Z471⟩,Z1214,Z1867,Z2803⟩,⟨⟨Z645,Z4071,Z645,Z645⟩,(R Z1392 u123 123),Z2055,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z824,Z4158,Z824,Z824⟩,Z1525,Z2365,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,Z923,Z1550,(R (R Z2483 u108 108) u111 111)⟩,⟨⟨Z193,Z3928,Z193,Z193⟩,(R u21 Z1080 21),(R u101 (R u65 Z1703 65) 101),Z2676⟩,⟨⟨Z522,Z4021,Z522,Z522⟩,(R u57 Z1239 57),(R u37 Z1908 37),Z2875⟩,⟨⟨Z721,Z4095,Z721,Z721⟩,(R u60 Z1414 60),(R Z2142 u170 170),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R u65 Z69 65),(R u65 Z69 65)⟩,Z957,(R u127 Z1586 127),Z2574⟩,⟨⟨Z346,Z3947,Z346,Z346⟩,(R u21 Z1130 21),Z1771,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z550,(R Z4039 u106 106),Z550,Z550⟩,(R Z1313 u154 154),(R u37 Z1961 37),Z2908⟩,⟨⟨Z783,(R Z4117 u106 106),Z783,Z783⟩,(R u21 Z1449 21),(R u60 (R u44 Z2237 44) 60),Z3207⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R u65 Z128 65),(R u65 Z128 65)⟩,Z990,(R Z1628 u160 160),(R Z2619 u179 179)⟩,⟨⟨(R u65 Z434 65),Z3967,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1180,Z1814,Z2778⟩,⟨⟨Z599,Z4057,Z599,Z599⟩,(R Z1364 u155 155),Z2033,(R u121 Z2933 121)⟩,⟨⟨Z811,Z4137,Z811,Z811⟩,Z1507,Z2335,(R u60 Z3281 60)⟩⟩,⟨⟨⟨Z176,Z3908,Z176,Z176⟩,Z1039,Z1647,Z2653⟩,⟨⟨Z476,Z3989,Z476,Z476⟩,Z1218,(R u37 Z1875 37),Z2813⟩,⟨⟨Z654,Z4075,Z654,Z654⟩,Z1396,Z2061,(R u57 Z2954 57)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1532,Z2375,Z3322⟩⟩⟩,⟨⟨⟨⟨Z35,Z3525,Z35,Z35⟩,Z927,Z1554,(R Z2487 u108 108)⟩,⟨⟨Z288,Z3932,Z288,Z288⟩,(R u85 Z1103 85),Z1727,Z2683⟩,⟨⟨Z531,Z4025,Z531,Z531⟩,(R u57 Z1251 57),(R u101 Z1934 101),(R Z2885 u184 184)⟩,⟨⟨Z730,(R Z4103 u106 106),Z730,Z730⟩,Z1425,(R (R (R Z2217 u108 108) u111 111) u123 123),(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,Z969,(R u127 Z1592 127),Z2588⟩,⟨⟨Z371,Z3951,Z371,Z371⟩,(R u21 Z1142 21),Z1787,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z556,Z4043,Z556,Z556⟩,Z1326,(R u101 Z1987 101),(R u57 Z2915 57)⟩,⟨⟨Z791,(R Z4122 u106 106),Z791,Z791⟩,(R u85 Z1478 85),(R u60 (R u44 Z2242 44) 60),(R u127 Z3239 127)⟩⟩,⟨⟨⟨Z141,Z3895,Z141,Z141⟩,(R Z1014 u148 148),(R Z1632 u160 160),Z2630⟩,⟨⟨(R u65 Z443 65),Z3971,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1193,(R u44 Z1836 44),Z2793⟩,⟨⟨Z612,Z4061,Z612,Z612⟩,Z1372,Z2045,(R u121 Z2941 121)⟩,⟨⟨Z815,Z4144,Z815,Z815⟩,Z1513,Z2344,(R u127 Z3292 127)⟩⟩,⟨⟨⟨Z180,Z3913,Z180,Z180⟩,(R u21 Z1053 21),Z1654,Z2657⟩,⟨⟨Z485,Z3997,Z485,Z485⟩,Z1222,(R u101 Z1890 101),Z2838⟩,⟨⟨(R Z669 u69 69),(R Z4081 u106 106),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1400,(R u57 Z2074 57),(R u121 Z2979 121)⟩,⟨Z896,Z1538,Z2391,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z932 u81 81),Z1561,(R Z2537 u81 81)⟩,⟨⟨(R Z295 u69 69),Z3936,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1107 85),Z1750,Z2692⟩,⟨⟨Z541,Z4029,Z541,Z541⟩,(R u121 Z1274 121),(R u101 Z1938 101),Z2892⟩,⟨⟨Z761,Z4107,Z761,Z761⟩,Z1432,(R (R Z2222 u111 111) u123 123),(R Z3180 u190 190)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,Z979,(R u127 Z1598 127),Z2592⟩,⟨⟨Z402,Z3956,Z402,Z402⟩,(R u85 Z1158 85),Z1798,Z2764⟩,⟨⟨Z560,Z4048,Z560,Z560⟩,Z1337,(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨⟨Z797,Z4127,Z797,Z797⟩,(R u85 Z1488 85),(R u37 Z2291 37),(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩⟩,⟨⟨⟨Z158,Z3900,Z158,Z158⟩,Z1022,Z1637,(R Z2644 u123 123)⟩,⟨⟨Z459,Z3975,Z459,Z459⟩,Z1200,Z1851,Z2797⟩,⟨⟨(R Z616 u108 108),Z4067,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1384,Z2050,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z820,Z4150,Z820,Z820⟩,Z1517,Z2349,(R u127 Z3299 127)⟩⟩,⟨⟨⟨Z184,Z3919,Z184,Z184⟩,(R u85 Z1064 85),Z1658,(R u60 Z2661 60)⟩,⟨⟨Z496,Z4005,Z496,Z496⟩,Z1227,(R u101 Z1895 101),(R u127 Z2849 127)⟩,⟨⟨Z700,Z4085,Z700,Z700⟩,(R u60 Z1404 60),(R u121 Z2106 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z901,Z1542,Z2435,Z3447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

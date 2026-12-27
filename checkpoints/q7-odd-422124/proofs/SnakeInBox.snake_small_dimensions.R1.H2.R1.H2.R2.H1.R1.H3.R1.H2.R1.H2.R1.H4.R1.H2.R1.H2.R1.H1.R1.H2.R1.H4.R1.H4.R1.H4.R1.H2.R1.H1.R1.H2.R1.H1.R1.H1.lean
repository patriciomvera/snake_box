import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2042006 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 57349) (lf 57349)) (lf 303139) (lf 56629748359175) (lf 9445746396616225063072)) (node (node (lf 92919001391241) (lf 86871619387416) (lf 92919001391241) (lf 92919001391241)) (lf 4094042157) (lf 14832738501) (lf 1080992019110461608)) (node (node (lf 83417800140907063963435012) (lf 1925155) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661720085) (lf 14698602707) (lf 132507192107185)) (node (node (lf 981886983952621714) (lf 15033983072) (lf 981886983952621714) (lf 981886983952621714)) (lf 9298023808194401697948) (lf 139103322218715) (lf 16980598971))) (node (node (node (lf 4630814725) (lf 3178813) (lf 4630814725) (lf 4630814725)) (lf 125906229436549) (lf 8486466157489772093634) (lf 9003074085041039229092)) (node (node (lf 918828892453707908) (lf 131951596797976) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488437388) (lf 14966989007) (lf 62129722662957)) (node (node (lf 47832446984211) (lf 131952670539816) (lf 47832446984211) (lf 47832446984211)) (lf 3691323417) (lf 119311441748167) (lf 1007699)) (node (node (lf 88521357615255) (lf 13422649416) (lf 88521357615255) (lf 88521357615255)) (lf 4722659250934311682080) (lf 53332690001999) (lf 9445872513900345131196))) (node (node (node (lf 2617434119) (lf 3318163) (lf 2617434119) (lf 2617434119)) (lf 127005338427527) (lf 114912455614601) (lf 9076843046387410583718)) (node (node (lf 97316511015049) (lf 10469859356) (lf 97316511015049) (lf 97316511015049)) (lf 8781505959783715618958) (lf 62128917192777) (lf 9298240007368016167084)) (node (node (lf 18143619751945) (lf 12885426230) (lf 18143619751945) (lf 18143619751945)) (lf 16845889723) (lf 9076798001593970114710) (lf 1859795)) (node (node (lf 53330676293663) (lf 15772336214) (lf 53330676293663) (lf 53330676293663)) (lf 1153027620096835744) (lf 14967070935) (lf 2105473))) (node (node (node (lf 40134925950983) (lf 92368640737296) (lf 40134925950983) (lf 40134925950983)) (lf 8560081976655523119240) (lf 1794253) (lf 7047258153)) (node (node (lf 12013707411) (lf 15771877406) (lf 12013707411) (lf 12013707411)) (lf 132503030833321) (lf 132505178579089) (lf 16040911055)) (node (node (lf 972865490711134356) (lf 12885590080) (lf 972865490711134356) (lf 972865490711134356)) (lf 139101174472891) (lf 14832853147) (lf 2023543)) (node (node (lf 106113677910161) (lf 131956831289446) (lf 106113677910161) (lf 106113677910161)) (lf 55531042086981) (lf 4722803383716721328160) (lf 17248952513)))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 98531217785703672605851654) (lf 15504023779)) (node (node (lf 7379382255801213173892) (lf 10200989720) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094009357) (lf 14832738445) (lf 1925227)) (node (node (lf 86321931657349) (lf 11274731560) (lf 86321931657349) (lf 86321931657349)) (lf 846776247694688404) (lf 522468140014780484) (lf 132507057660081)) (node (node (lf 88521223397525) (lf 15436636262) (lf 88521223397525) (lf 88521223397525)) (lf 1564735) (lf 123709890863261) (lf 2072701))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (lf 1026919682631049348) (lf 1646665) (lf 9003074085041038983332)) (node (node (lf 113809185431687) (lf 92369446043676) (lf 113809185431687) (lf 113809185431687)) (lf 7449468967) (lf 16040714439) (lf 68726792429613)) (node (node (lf 84022336846697872777953286) (lf 12080144436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 434217) (lf 135804250415303) (lf 2023669)) (node (node (lf 122606218076311) (lf 14362001492) (lf 122606218076311) (lf 122606218076311)) (lf 106115691323553) (lf 52232641437727) (lf 9445872510601273245884))) (node (node (node (lf 11208302727) (lf 3162479) (lf 11208302727) (lf 11208302727)) (lf 3288670245) (lf 119310502109321) (lf 62129454243941)) (node (node (lf 114910844559497) (lf 92369580261406) (lf 114910844559497) (lf 114910844559497)) (lf 62125695688721) (lf 101553901283135817486237712) (lf 1957999)) (node (node (lf 88520954929301) (lf 688182) (lf 88520954929301) (lf 88520954929301)) (lf 1548349) (lf 123709622395033) (lf 2007157)) (node (node (lf 53330676293661) (lf 126458870415456) (lf 53330676293661) (lf 53330676293661)) (lf 680003) (lf 122609976598687) (lf 70926889525345))) (node (node (node (lf 40134926082057) (lf 9664225296) (lf 40134926082057) (lf 40134926082057)) (lf 385069) (lf 1925327) (lf 7047028777)) (node (node (lf 14161240211) (lf 12080021539) (lf 14161240211) (lf 14161240211)) (lf 132504104607913) (lf 132506252353681) (lf 8855513644349823500462)) (node (node (lf 87421711769747) (lf 126456722931776) (lf 87421711769747) (lf 87421711769747)) (lf 106115557138605) (lf 9224371956933029675162) (lf 7986798679)) (node (node (lf 106113677893785) (lf 16912449643) (lf 106113677893785) (lf 106113677893785)) (lf 112713432342661) (lf 123709890961617) (lf 141304224555201)))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1597575) (lf 1597575)) (lf 99517413531813) (lf 113812943986823) (lf 59930162274341)) (node (node (lf 95118293082253) (lf 109961363914776) (lf 95118293082253) (lf 95118293082253)) (lf 11879686285) (lf 5436465223) (lf 1007723)) (node (node (lf 702645114753925252) (lf 109962437656616) (lf 702645114753925252) (lf 702645114753925252)) (lf 9002857884217955877012) (lf 1761367) (lf 9445818464107209818288)) (node (node (lf 121506840682645) (lf 16107724912) (lf 121506840682645) (lf 121506840682645)) (lf 12953575611) (lf 1008927827197264028) (lf 4722929499901061201980))) (node (node (node (lf 13221666949) (lf 3227975) (lf 13221666949) (lf 13221666949)) (lf 56628540153895) (lf 360328107062231048) (lf 4353900032388126785574)) (node (node (lf 113810124955783) (lf 10469531676) (lf 113810124955783) (lf 113810124955783)) (lf 11879702671) (lf 16040714383) (lf 132507057823949)) (node (node (lf 118208171548823) (lf 117659824472116) (lf 118208171548823) (lf 118208171548823)) (lf 335897) (lf 118211661586583) (lf 2007219)) (node (node (lf 8191210140627843104918) (lf 876628) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197728433) (lf 15101321435) (lf 16577847487))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (lf 92919941079177) (lf 7969930299079227113608) (lf 7584161895)) (node (node (lf 7674638256168252850316) (lf 10603749406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446929) (lf 132506252353743) (lf 13503521126143666798638)) (node (node (lf 119307817394327) (lf 15435874358) (lf 119307817394327) (lf 119307817394327)) (lf 35738221912093) (lf 123159866572952) (lf 958517)) (node (node (lf 87045020344130017658339344) (lf 138553498501216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1728707) (lf 1843297) (lf 8657969217))) (node (node (node (lf 92919001325703) (lf 117657408552976) (lf 92919001325703) (lf 92919001325703)) (lf 1433773) (lf 5436448837) (lf 132506789404873)) (node (node (lf 46731190509587) (lf 1597475) (lf 46731190509587) (lf 46731190509587)) (lf 8855301943827497320592) (lf 8855446076609906966672) (lf 62129856716849)) (node (node (lf 120407060603027) (lf 138551351017536) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472877) (lf 51133398294557) (lf 2023639)) (node (lf 123708011454621) (lf 918844288368394372) (lf 123709622460577) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 3162411) (lf 1409359877) (lf 1409359877)) (lf 125906229469349) (lf 127008023109831) (lf 4280131071041755185188)) (node (node (lf 774704907479523460) (lf 125354526933016) (lf 774704907479523460) (lf 774704907479523460)) (lf 15906218149) (lf 7449731143) (lf 2056427)) (node (node (lf 47830433718291) (lf 125355600674856) (lf 47830433718291) (lf 47830433718291)) (lf 3691421721) (lf 531476438915366934) (lf 958563)) (node (node (lf 8117414157133615939732) (lf 117661166649416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819325087) (lf 1135030266232406172) (lf 141304224653501))) (node (node (node (lf 1543577607) (lf 3293515) (lf 1543577607) (lf 1543577607)) (lf 88859811120685952352403462) (lf 114912455614661) (lf 131407143526599)) (node (node (lf 927837191354310790) (lf 117658213859356) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452263) (lf 62128917192783) (lf 132507057627309)) (node (node (lf 711652314142883974) (lf 12080472116) (lf 711652314142883974) (lf 711652314142883974)) (lf 12685107355) (lf 8191327264458147414166) (lf 2023603)) (node (node (lf 1318945) (lf 123159664394326) (lf 1318945) (lf 1318945)) (lf 1153027620231151792) (lf 123710025162911) (lf 1153058960070918334))) (node (node (node (lf 7305658333200028598407) (lf 3211649) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121808009) (lf 8560262142083443753096) (lf 7047274537)) (node (node (lf 1543675923) (lf 117658348077086) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 132505178579145) (lf 132507192058031)) (node (node (lf 119307280490633) (lf 16912449590) (lf 119307280490633) (lf 119307280490633)) (lf 68723570745373) (lf 8255168603) (lf 7852433461)) (node (node (lf 123705863954589) (lf 131956697071716) (lf 123705863954589) (lf 123705863954589)) (lf 55530505183301) (lf 70925010329633) (lf 17249050865))) (node (node (node (lf 110510650499205) (lf 15771762704) (lf 110510650499205) (lf 110510650499205)) (lf 1925295) (lf 14027432133) (lf 132506789388457)) (node (node (lf 46732801155093) (lf 15033172003) (lf 46732801155093) (lf 46732801155093)) (lf 12148170899) (lf 5839167571) (lf 4722875450107657584688)) (node (node (lf 837756402579759250) (lf 1597524) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905971869) (lf 68725987057693) (lf 8389615707)) (node (lf 123708011454609) (lf 47834058006599) (lf 8302034753247350751392) (lf 3260675))))) (node (node (node (node (node (lf 155655) (lf 3326223) (lf 155655) (lf 155655)) (lf 319523) (lf 56630687948871) (lf 1859683)) (node (node (lf 110511187435657) (lf 10200834072) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 15906480325) (lf 1049465172316979368)) (node (node (lf 86321931657363) (lf 16107044899) (lf 86321931657363) (lf 86321931657363)) (lf 4279914870218672078868) (lf 14430134419) (lf 132507191877809)) (node (node (lf 1286173) (lf 15301640259) (lf 1286173) (lf 1286173)) (lf 9298023808194401632412) (lf 123709890977949) (lf 2056411))) (node (node (node (lf 9463472261) (lf 3326269) (lf 9463472261) (lf 9463472261)) (lf 810742502202318980) (lf 7896134315035445444742) (lf 8707908163813707907236)) (node (node (lf 9961593105864873598982) (lf 138548666662936) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1433647) (lf 16040730831) (lf 68727060930637)) (node (node (lf 47830836371463) (lf 138549740404776) (lf 47830836371463) (lf 47830836371463)) (lf 450601) (lf 119311441748119) (lf 1007667)) (node (node (lf 88521357615247) (lf 15772221512) (lf 88521357615247) (lf 88521357615247)) (lf 106115691421873) (lf 53332690001951) (lf 9445872513900345000124))) (node (node (node (lf 4764917767) (lf 3228003) (lf 4764917767) (lf 4764917767)) (lf 95668787273862) (lf 128107668906183) (lf 9076870068535266164902)) (node (node (lf 114908697059465) (lf 15771861020) (lf 114908697059465) (lf 114908697059465)) (lf 1450033) (lf 53331750363153) (lf 8855504637150434525356)) (node (node (lf 2214797333) (lf 548918) (lf 2214797333) (lf 2214797333)) (lf 12550824091) (lf 123709622509769) (lf 1859763)) (node (node (lf 18143888220177) (lf 131955757547606) (lf 18143888220177) (lf 18143888220177)) (lf 1597507) (lf 122610245099679) (lf 8658067569))) (node (node (node (lf 40133852209157) (lf 98965710602256) (lf 40133852209157) (lf 40133852209157)) (lf 1044928033423917192) (lf 1925325) (lf 7584161865)) (node (node (lf 14161191059) (lf 131951999451166) (lf 14161191059) (lf 14161191059)) (lf 106114751766673) (lf 132506252353737) (lf 16040911023)) (node (node (lf 972861642219094152) (lf 117660629778496) (lf 972861642219094152) (lf 972861642219094152)) (lf 103916399665309) (lf 14967070875) (lf 974951)) (node (node (lf 123705863954577) (lf 138553901154406) (lf 123705863954577) (lf 123705863954577)) (lf 55531042021381) (lf 576514084926259232) (lf 17248821441)))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 1204357) (lf 1204357)) (lf 55528088969221) (lf 98531217821735768159698950) (lf 1053968771944571074)) (node (node (lf 7379454313395251101828) (lf 105563317338136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315365933) (lf 15906480269) (lf 893035)) (node (node (lf 99516339658901) (lf 105564391079976) (lf 99516339658901) (lf 99516339658901)) (lf 1098981675319574692) (lf 522468140014780436) (lf 9445818464107210014928)) (node (node (lf 103914654638235) (lf 1925187) (lf 103914654638235) (lf 103914654638235)) (lf 11732417495893935570974) (lf 139103322218653) (lf 68726792364093))) (node (node (node (lf 10000375941) (lf 3178821) (lf 10000375941) (lf 10000375941)) (lf 1368103) (lf 44535120453701) (lf 1892455)) (node (node (lf 96217938927759) (lf 98966515908636) (lf 96217938927759) (lf 96217938927759)) (lf 4058562945784431820814) (lf 13893165199) (lf 110016382146554406048989228)) (node (node (lf 87421443301523) (lf 13087703092) (lf 87421443301523) (lf 87421443301523)) (lf 434201) (lf 119311441649815) (lf 2056437)) (node (node (lf 105014031999119) (lf 15033172052) (lf 105014031999119) (lf 105014031999119)) (lf 141300197744817) (lf 12913153249393756454942) (lf 17248936127))) (node (node (node (lf 13355786375) (lf 3211631) (lf 13355786375) (lf 13355786375)) (lf 7046832169) (lf 119311039013001) (lf 7047274597)) (node (node (lf 6493974569610265067656) (lf 98966650126366) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695672337) (lf 123709085573321) (lf 62129856897103)) (node (node (lf 84122774184073) (lf 14362001462) (lf 84122774184073) (lf 84122774184073)) (lf 35738222026781) (lf 123159866687688) (lf 1024117)) (node (node (lf 53328528744465) (lf 15033262176) (lf 53328528744465) (lf 53328528744465)) (lf 811075) (lf 14967038111) (lf 70926889525313))) (node (node (node (lf 79790579942186610048679940) (lf 13087408144) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 385059) (lf 1794243) (lf 132506789404901)) (node (node (lf 7748434236364146507923) (lf 442403) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030800529) (lf 8855446076609906966728) (lf 1974385)) (node (node (lf 102815008792731) (lf 12885778496) (lf 102815008792731) (lf 102815008792731)) (lf 106115557138589) (lf 1810525) (lf 7986798647)) (node (node (lf 123705863938201) (lf 16913358972) (lf 123705863938201) (lf 123705863938201)) (lf 125907571875973) (lf 123709890961569) (lf 141303419248833)))) (node (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (lf 95119098552453) (lf 127008023060679) (lf 4280131071041755430980)) (node (node (lf 112710479126669) (lf 10201235480) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 6376005711) (lf 1941739)) (node (node (lf 810731505810817156) (lf 11274977320) (lf 810731505810817156) (lf 810731505810817156)) (lf 1098981675319459988) (lf 52232641372183) (lf 9445818464106941382832)) (node (node (lf 121506572181645) (lf 16912449603) (lf 121506572181645) (lf 121506572181645)) (lf 106115691307167) (lf 1135030266232520860) (lf 4722929499900524331068))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (lf 56627600613383) (lf 468414498119122952) (lf 4353927054535982366758)) (node (node (lf 113811198828687) (lf 13087506460) (lf 113811198828687) (lf 113811198828687)) (lf 16040468655) (lf 1712209) (lf 132507057823917)) (node (node (lf 118207768879239) (lf 123157382692916) (lf 118207768879239) (lf 118207768879239)) (lf 1531963) (lf 122609976533143) (lf 2056439)) (node (node (lf 8191210140627843104910) (lf 1925204) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 141300197728417) (lf 123710025195679) (lf 16040845503))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (lf 128104447402149) (lf 8560226109437932765320) (lf 62129454243913)) (node (node (lf 7674638256168252850312) (lf 13087522846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783081) (lf 123709085573265) (lf 13503516619794991923246)) (node (node (lf 119307280507017) (lf 876598) (lf 119307280507017) (lf 119307280507017)) (lf 68723839311917) (lf 1794139) (lf 8389566565)) (node (node (lf 88521357631641) (lf 126459138850916) (lf 88521357631641) (lf 88521357631641)) (lf 1859779) (lf 53332690051153) (lf 8657838145))) (node (node (node (lf 110511187370119) (lf 123154966773776) (lf 110511187370119) (lf 110511187370119)) (lf 1532077) (lf 7315529805) (lf 132506789404841)) (node (node (lf 46732801122323) (lf 13422362659) (lf 46732801122323) (lf 46732801122323)) (lf 1466419) (lf 8855446076609906933904) (lf 62129722499121)) (node (node (lf 120409073885339) (lf 13422362691) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472861) (lf 53332555767885) (lf 16577781975)) (node (lf 106113677861009) (lf 1026930679425286276) (lf 141302345441441) (lf 3195139)))) (node (node (node (node (lf 2483101701) (lf 3244331) (lf 2483101701) (lf 2483101701)) (lf 125905424130181) (lf 118211393151111) (lf 130307497681061)) (node (node (lf 918820095555379332) (lf 126454038577176) (lf 918820095555379332) (lf 918820095555379332)) (lf 12684992653) (lf 7449862223) (lf 1941613)) (node (node (lf 47830836387863) (lf 126455112319016) (lf 47830836387863) (lf 47830836387863)) (lf 450613) (lf 531472590289027094) (lf 958547)) (node (node (lf 8117414157133615939724) (lf 123158724870216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12819226783) (lf 1826911) (lf 139104664527069))) (node (node (node (lf 2617319431) (lf 3342667) (lf 2617319431) (lf 2617319431)) (lf 96218610196615) (lf 128106595147973) (lf 135805189808295)) (node (node (lf 1771031555610981269512) (lf 123155772080156) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 12819226767) (lf 53331750395977) (lf 139104127590605)) (node (node (lf 963857191810515078) (lf 15772057652) (lf 963857191810515078) (lf 963857191810515078)) (lf 16845873339) (lf 9076798002144061571222) (lf 2056419)) (node (node (lf 53328528793629) (lf 125358687682646) (lf 53328528793629) (lf 53328528793629)) (lf 1153027620231151776) (lf 15101321423) (lf 1153058959534047422))) (node (node (node (lf 1122313) (lf 83572547584016) (lf 1122313) (lf 1122313)) (lf 128104984289445) (lf 12175328519692063703106) (lf 7584161893)) (node (node (lf 3422724115) (lf 123155906297886) (lf 3422724115) (lf 3422724115)) (lf 132504104607919) (lf 114912724066449) (lf 16175194319)) (node (node (lf 119307817394313) (lf 12885450816) (lf 119307817394313) (lf 119307817394313)) (lf 95507501207548606221221916) (lf 14967087323) (lf 16980549861)) (node (node (lf 88521357598865) (lf 138553766936676) (lf 88521357598865) (lf 88521357598865)) (lf 55531042054213) (lf 576514084926357584) (lf 17249050849))) (node (node (node (lf 92919001325701) (lf 131951059927056) (lf 92919001325701) (lf 92919001325701)) (lf 1925307) (lf 14832771277) (lf 128108474212521)) (node (node (lf 46731190509573) (lf 15301640227) (lf 46731190509573) (lf 46731190509573)) (lf 12550824083) (lf 6107603027) (lf 4722875449008145956912)) (node (node (lf 981871590655615122) (lf 14362001475) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905906333) (lf 68725718556749) (lf 8389615675)) (node (lf 7084274890716363292816) (lf 56630151028807) (lf 9445746397716005191840) (lf 3293443))))) (node (node (node (node (node (lf 286727) (lf 3178773) (lf 286727) (lf 286727)) (lf 417827) (lf 56630687883271) (lf 6913040483)) (node (node (lf 110512261177481) (lf 92369177608216) (lf 110512261177481) (lf 110512261177481)) (lf 4094009381) (lf 13758931085) (lf 1080992019110232232)) (node (node (lf 99516071190675) (lf 16912449571) (lf 99516071190675) (lf 99516071190675)) (lf 103915996881045) (lf 14698569875) (lf 132507057856721)) (node (node (lf 33537319477269) (lf 15302418532) (lf 33537319477269) (lf 33537319477269)) (lf 9298010295745849426076) (lf 139103053766813) (lf 2056379))) (node (node (node (lf 10000343173) (lf 3277119) (lf 10000343173) (lf 10000343173)) (lf 1026915284316102788) (lf 8486430125394151096454) (lf 9003056068993060733092)) (node (node (lf 87420906365063) (lf 86871887822876) (lf 87420906365063) (lf 87420906365063)) (lf 3288719399) (lf 14027448463) (lf 68727060930605)) (node (node (lf 47832447049751) (lf 12080037940) (lf 47832447049751) (lf 47832447049751)) (lf 450585) (lf 122610110881991) (lf 811091)) (node (node (lf 105014166282395) (lf 131954818023496) (lf 105014166282395) (lf 105014166282395)) (lf 106115691421857) (lf 53332689936415) (lf 9445872513899808129212))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (lf 126455515504774) (lf 119310502125705) (lf 9076870067985174806694)) (node (node (lf 114910844559503) (lf 131951865233436) (lf 114910844559503) (lf 114910844559503)) (lf 26941189333009) (lf 62127843385361) (lf 9298240007368015970476)) (node (node (lf 2214797321) (lf 1597494) (lf 2214797321) (lf 2214797321)) (lf 16845856923) (lf 123709622509721) (lf 1728691)) (node (node (lf 53328528777241) (lf 138552827412566) (lf 53328528777241) (lf 53328528777241)) (lf 565315) (lf 14967070879) (lf 8658067553))) (node (node (node (lf 40133852274697) (lf 9664118800) (lf 40133852274697) (lf 40133852274697)) (lf 1044931881915957384) (lf 1695939) (lf 7584161833)) (node (node (lf 10403111059) (lf 138549069316126) (lf 10403111059) (lf 10403111059)) (lf 132504104607917) (lf 123709085524113) (lf 131407143362735)) (node (node (lf 972865490711134344) (lf 123158187999296) (lf 972865490711134344) (lf 972865490711134344)) (lf 139100906021045) (lf 14698569883) (lf 974935)) (node (node (lf 123708011454623) (lf 16107044971) (lf 123708011454623) (lf 123708011454623)) (lf 97926681079912863791333380) (lf 576514084792041504) (lf 141304224686305)))) (node (node (node (node (lf 1597573) (lf 3326241) (lf 1597573) (lf 1597573)) (lf 88253503491431971867082756) (lf 118211393167559) (lf 1876069)) (node (node (lf 86321394720901) (lf 10201096216) (lf 86321394720901) (lf 86321394720901)) (lf 11879686309) (lf 8707854109071898083468) (lf 909419)) (node (node (lf 99516071190661) (lf 11274838056) (lf 99516071190661) (lf 99516071190661)) (lf 1098981675319574676) (lf 522464291522641940) (lf 9445818464107210014896)) (node (node (lf 103914386186389) (lf 1925315) (lf 103914386186389) (lf 103914386186389)) (lf 11732417495893667069982) (lf 139103053652125) (lf 4722929499901061333084))) (node (node (node (lf 11074117765) (lf 3227973) (lf 11074117765) (lf 11074117765)) (lf 25841275035655) (lf 40136939708425) (lf 4353927054535982596166)) (node (node (lf 113810124972175) (lf 10469425180) (lf 113810124972175) (lf 113810124972175)) (lf 11879702695) (lf 16040845519) (lf 110016824881924623630434348)) (node (node (lf 118207768879251) (lf 109963242962996) (lf 118207768879251) (lf 118207768879251)) (lf 532521) (lf 122609976631495) (lf 2007267)) (node (node (lf 7010483411371519295630) (lf 15301640276) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 141300197744801) (lf 12913148743045081579550) (lf 17248805055))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (lf 3837138962656239321096) (lf 128107668906121) (lf 57731273498697)) (node (node (lf 7674566190327676371080) (lf 10603642910) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446953) (lf 132505178595529) (lf 62129856897071)) (node (node (lf 119307280507029) (lf 15033172022) (lf 119307280507029) (lf 119307280507029)) (lf 68723570860061) (lf 123159866687640) (lf 958565)) (node (node (lf 53330676293657) (lf 15772418144) (lf 53330676293657) (lf 53330676293657)) (lf 1614019) (lf 14966972575) (lf 70926889394241))) (node (node (node (lf 84122371432583) (lf 109960827043856) (lf 84122371432583) (lf 84122371432583)) (lf 483375) (lf 1925339) (lf 128108608659657)) (node (node (lf 1220629) (lf 12885426211) (lf 1220629) (lf 1220629)) (lf 132504104607889) (lf 8265082710607389065360) (lf 70926084202605)) (node (node (lf 120407194837147) (lf 15772155968) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472885) (lf 53332555817045) (lf 7986667575)) (node (node (lf 106113677893777) (lf 138554572243056) (lf 106113677893777) (lf 106113677893777)) (lf 125907840311429) (lf 141302345474257) (lf 1157563658807279808)))) (node (node (node (node (lf 106662426886276) (lf 3326245) (lf 106662426886276) (lf 106662426886276)) (lf 125905692598437) (lf 118210990497927) (lf 4280131071041755430948)) (node (node (lf 112711552868493) (lf 117657945423896) (lf 112711552868493) (lf 112711552868493)) (lf 12684992677) (lf 7449747535) (lf 1958123)) (node (node (lf 810733704834072708) (lf 117659019165736) (lf 810733704834072708) (lf 810733704834072708)) (lf 3691405335) (lf 531476438915366982) (lf 9445818463007429755056)) (node (node (lf 6936696433977169445004) (lf 16913031292) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12953575599) (lf 9298167940976811278492) (lf 4612235521360850026556))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 468418346611163144) (lf 131407277777095)) (node (node (lf 927837190414786694) (lf 109961632350236) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226791) (lf 53331750412361) (lf 139104396091597)) (node (node (lf 118208171532435) (lf 125356405981236) (lf 118208171532435) (lf 118208171532435)) (lf 8254890043) (lf 135804116066455) (lf 2023651)) (node (node (lf 8191210140627843072142) (lf 16107044948) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 141300197630113) (lf 123710025162959) (lf 1153058960071049438))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (lf 97318121824393) (lf 8560262138234951729288) (lf 62129454243881)) (node (node (lf 7674638256168252833928) (lf 109961766567966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 132505178595473) (lf 16175194343)) (node (node (lf 88520954912905) (lf 1925174) (lf 88520954912905) (lf 88520954912905)) (lf 68723839311901) (lf 6376104027) (lf 8389566549)) (node (node (lf 88521357631633) (lf 15301697636) (lf 88521357631633) (lf 88521357631633)) (lf 1613893) (lf 53332690051105) (lf 70926084087873))) (node (node (node (lf 110512261111943) (lf 125353990062096) (lf 110512261111943) (lf 110512261111943)) (lf 1925293) (lf 6241755205) (lf 128108608430249)) (node (node (lf 46731190542357) (lf 688163) (lf 46731190542357) (lf 46731190542357)) (lf 3691421747) (lf 8855446076609772716176) (lf 4722875450107926216784)) (node (node (lf 120407194820755) (lf 13423370312) (lf 120407194820755) (lf 120407194820755)) (lf 103915996946589) (lf 68725987057749) (lf 1056873)) (node (lf 123705863905425) (lf 1026932878448541828) (lf 141302345375905) (lf 3227907)))) (node (node (node (node (lf 2483200005) (lf 3309867) (lf 2483200005) (lf 2483200005)) (lf 99517413499013) (lf 127007486173319) (lf 130307766132933)) (node (node (lf 918828891648401540) (lf 10201423896) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906349229) (lf 6375989263) (lf 68727060930661)) (node (node (lf 47830433718279) (lf 11275165736) (lf 47830433718279) (lf 47830433718279)) (lf 4362526745) (lf 531476438915268630) (lf 974931)) (node (node (lf 8117414157133615890572) (lf 125357748158536) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 864796144299262110) (lf 53332690034775) (lf 139104127525053))) (node (node (node (lf 4764803079) (lf 3178833) (lf 4764803079) (lf 4764803079)) (lf 127005338443943) (lf 119311039013063) (lf 9076870068535266394310)) (node (node (lf 2951695233922430500872) (lf 125354795368476) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 16040583343) (lf 62128917192781) (lf 139104127590573)) (node (node (lf 1253401) (lf 131953475846196) (lf 1253401) (lf 1253401)) (lf 12819325107) (lf 9076770979996205891734) (lf 2056403)) (node (node (lf 53328528793625) (lf 126458199326806) (lf 53328528793625) (lf 53328528793625)) (lf 9445602264933595480224) (lf 123710025097375) (lf 1153056760510791870))) (node (node (node (lf 40133315338247) (lf 85771570872336) (lf 40133315338247) (lf 40133315338247)) (lf 792726454291169416) (lf 1695949) (lf 62129454227529)) (node (node (lf 10134659219) (lf 125354929586206) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 132506252353741) (lf 16175194287)) (node (node (lf 720660063086346376) (lf 13087801408) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115557187765) (lf 14832853203) (lf 16980549813)) (node (node (lf 106113677910169) (lf 15435915366) (lf 106113677910169) (lf 106113677910169)) (lf 46734143692805) (lf 436900847076114464) (lf 17249050817))) (node (node (node (lf 110511187370117) (lf 138548129792016) (lf 110511187370117) (lf 110511187370117)) (lf 128655344124076) (lf 15906513101) (lf 132506789159081)) (node (node (lf 46732801187861) (lf 15435874339) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 5704933395) (lf 132507192107241)) (node (node (lf 981886983952629915) (lf 14362894422) (lf 981886983952629915) (lf 981886983952629915)) (lf 7084401006900703232156) (lf 51132995575837) (lf 2072827)) (node (lf 8264866511433774596240) (lf 56630687899719) (lf 9445746397716005126304) (lf 3326211))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227925) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 811043) (lf 98530627489893313900199942) (lf 106993846205060452603936802)) (node (node (lf 110512261243017) (lf 98966247473176) (lf 110512261243017) (lf 110512261243017)) (lf 7315234853) (lf 15906611405) (lf 1080992018976014504)) (node (node (lf 99516339626131) (lf 98967321215016) (lf 99516339626131) (lf 99516339626131)) (lf 134702322458773) (lf 51132995510293) (lf 141303419347153)) (node (node (lf 33537050976269) (lf 15435874371) (lf 33537050976269) (lf 33537050976269)) (lf 9298023808193998979228) (lf 139103322218701) (lf 16846119099))) (node (node (node (lf 11074084997) (lf 3326271) (lf 11074084997) (lf 11074084997)) (lf 1026919682362613892) (lf 8486466157489704943750) (lf 9003074083391570215076)) (node (node (lf 96216999387271) (lf 10469269532) (lf 96216999387271) (lf 96216999387271)) (lf 7449485359) (lf 14966972615) (lf 68726792429645)) (node (node (lf 47832446984199) (lf 105565196386356) (lf 47832446984199) (lf 47832446984199)) (lf 532533) (lf 122610110881943) (lf 4501537042519412064306)) (node (node (lf 105014166282391) (lf 138551887888456) (lf 105014166282391) (lf 105014166282391)) (lf 141300197744829) (lf 52232909938719) (lf 9335178535360133824700))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 114912455598217) (lf 1908841)) (node (node (lf 114909770817673) (lf 138548935098396) (lf 114909770817673) (lf 114909770817673)) (lf 62125695688745) (lf 62128917192721) (lf 9298226494919463764140)) (node (node (lf 144128933447761928) (lf 13422362678) (lf 144128933447761928) (lf 144128933447761928)) (lf 9224227824150620029082) (lf 119311441666201) (lf 9224480056518695862450)) (node (node (lf 53328528777233) (lf 125359358771296) (lf 53328528777233) (lf 53328528777233)) (lf 581699) (lf 14967038159) (lf 8658067521))) (node (node (node (lf 40134926016521) (lf 105562780467216) (lf 40134926016521) (lf 40134926016521)) (lf 1044931881915941000) (lf 1794255) (lf 62129453998121)) (node (node (lf 12013723795) (lf 11274616867) (lf 12013723795) (lf 12013723795)) (lf 106114751733905) (lf 132505178546321) (lf 16040714415)) (node (node (lf 972865490711117960) (lf 125357211287616) (lf 972865490711117960) (lf 972865490711117960)) (lf 139100906021021) (lf 16846119067) (lf 974903)) (node (node (lf 88521223381137) (lf 16108052592) (lf 88521223381137) (lf 88521223381137)) (lf 125907840344261) (lf 123710025212113) (lf 141304224686273)))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1204359) (lf 1204359)) (lf 88255274414894044026257412) (lf 127007486189767) (lf 59930430971973)) (node (node (lf 95117487743109) (lf 13087473688) (lf 95117487743109) (lf 95117487743109)) (lf 12685025453) (lf 1695823) (lf 876643)) (node (node (lf 99516339626117) (lf 13087604776) (lf 99516339626117) (lf 99516339626117)) (lf 1098977826827436180) (lf 522468140014665748) (lf 8892402629997261095088)) (node (node (lf 103914386186381) (lf 16107044931) (lf 103914386186381) (lf 103914386186381)) (lf 106115691405471) (lf 1135030266232520908) (lf 4722929499901061333052))) (node (node (node (lf 11074183301) (lf 3211591) (lf 11074183301) (lf 11074183301)) (lf 56628003282983) (lf 468418346611163204) (lf 4353927054535982596134)) (node (node (lf 96217938911367) (lf 105563585773596) (lf 96217938911367) (lf 96217938911367)) (lf 12819243183) (lf 14966972559) (lf 139104396091621)) (node (node (lf 87421443301511) (lf 12080283700) (lf 87421443301511) (lf 87421443301511)) (lf 532505) (lf 122609976631447) (lf 2007251)) (node (node (lf 8191075032088930599054) (lf 15435874388) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557105825) (lf 123710025195735) (lf 16846282943))) (node (node (node (lf 11208351879) (lf 3309935) (lf 11208351879) (lf 11208351879)) (lf 97318121824421) (lf 8560262142083443769540) (lf 57731273498665)) (node (node (lf 7674638247921714299016) (lf 105563719991326) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695639569) (lf 114912858284177) (lf 13503521126143666995278)) (node (node (lf 88520954929289) (lf 15301640246) (lf 88520954929289) (lf 88520954929289)) (lf 68723839311925) (lf 119311374549144) (lf 958549)) (node (node (lf 53330676293649) (lf 131956428636256) (lf 53330676293649) (lf 53330676293649)) (lf 1630403) (lf 8265145767599913156766) (lf 8657969249))) (node (node (node (lf 92918464454791) (lf 9664364560) (lf 92918464454791) (lf 92918464454791)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 128108608659625)) (node (node (lf 46730922074131) (lf 548899) (lf 46730922074131) (lf 46730922074131)) (lf 8855234388183685070992) (lf 8855378520966094717072) (lf 62129856946257)) (node (node (lf 102814874558611) (lf 131954281152576) (lf 102814874558611) (lf 102814874558611)) (lf 106115557073053) (lf 68725718605909) (lf 2023655)) (node (lf 123705863938193) (lf 1026932878649893058) (lf 123709890896033) (lf 3162371)))) (node (node (node (node (lf 1089541) (lf 3326247) (lf 1089541) (lf 1089541)) (lf 99517145063557) (lf 127007083520135) (lf 4280113054993776934948)) (node (node (lf 95118293049477) (lf 123155503644696) (lf 95118293049477) (lf 95118293049477)) (lf 11611185293) (lf 6375989319) (lf 1925347)) (node (node (lf 1237015) (lf 123156577386536) (lf 1237015) (lf 1237015)) (lf 3691421737) (lf 423386199232135190) (lf 1007733)) (node (node (lf 8117288054694580748428) (lf 13422461000) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953575583) (lf 1135028616763637916) (lf 4722929496601989447740))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (lf 56628540137479) (lf 468418346611146760) (lf 131407277777063)) (node (node (lf 927837191354318991) (lf 10469670940) (lf 927837191354318991) (lf 927837191354318991)) (lf 11745419407) (lf 62127843434569) (lf 139104396091565)) (node (node (lf 118208171532423) (lf 126455917625396) (lf 118208171532423) (lf 118208171532423)) (lf 12819341499) (lf 9076798002144061571270) (lf 2023635)) (node (node (lf 8191210140077751713934) (lf 16912449620) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 869299194305052832) (lf 15101321431) (lf 1153058960071049406))) (node (node (node (lf 13356032135) (lf 3178881) (lf 13356032135) (lf 13356032135)) (lf 128104984289447) (lf 8560262142083443769480) (lf 7047274569)) (node (node (lf 1204243) (lf 10603888670) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 123709085556937) (lf 132507192058063)) (node (node (lf 119307817394325) (lf 16107044918) (lf 119307817394325) (lf 119307817394325)) (lf 68723570810909) (lf 6376087635) (lf 7852564565)) (node (node (lf 106113677910173) (lf 15772450916) (lf 106113677910173) (lf 106113677910173)) (lf 46734412161093) (lf 53332689952801) (lf 14167680481138104336448))) (node (node (node (lf 84122371432581) (lf 126453501706256) (lf 84122371432581) (lf 84122371432581)) (lf 1532079) (lf 7315497029) (lf 132506789388489)) (node (node (lf 46730922074117) (lf 14362001443) (lf 46730922074117) (lf 46730922074117)) (lf 12550840499) (lf 1728595) (lf 4722875450107926216752)) (node (node (lf 120409073901723) (lf 688195) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971885) (lf 53332555767837) (lf 2056315)) (node (lf 123708011454617) (lf 1630279) (lf 9445746397716005191888) (lf 3252619)))) (node (node (node (node (lf 4630683653) (lf 3326251) (lf 4630683653) (lf 4630683653)) (lf 125906229502117) (lf 127008023044231) (lf 9003074085041039229124)) (node (node (lf 918828892453732493) (lf 15771828248) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906218125) (lf 14027448519) (lf 62129722662989)) (node (node (lf 47832447000599) (lf 15771959336) (lf 47832447000599) (lf 47832447000599)) (lf 532535) (lf 122610110882003) (lf 1007715)) (node (node (lf 1302559) (lf 126457259802696) (lf 1302559) (lf 1302559)) (lf 1581121) (lf 53332690034719) (lf 9445872513900345131228))) (node (node (node (lf 1543626759) (lf 3211615) (lf 1543626759) (lf 1543626759)) (lf 127004935774343) (lf 128107132035271) (lf 9076870068535266394278)) (node (node (lf 114908697059469) (lf 126454307012636) (lf 114908697059469) (lf 114908697059469)) (lf 16040452239) (lf 53331750395921) (lf 139104127393965)) (node (node (lf 18143619768341) (lf 138550545711156) (lf 18143619768341) (lf 18143619768341)) (lf 12819325083) (lf 9076798002144061472918) (lf 2056371)) (node (node (lf 53328528793617) (lf 14362173526) (lf 53328528793617) (lf 53328528793617)) (lf 1153027620231053472) (lf 15101321375) (lf 1126035162746568894))) (node (node (node (lf 40133852209159) (lf 86871082516496) (lf 40133852209159) (lf 40133852209159)) (lf 1044931881915957412) (lf 1679555) (lf 7047258185)) (node (node (lf 10403094675) (lf 126454441230366) (lf 10403094675) (lf 10403094675)) (lf 97318390276241) (lf 123709085556881) (lf 132507191861423)) (node (node (lf 7969714099905612644488) (lf 109964048269376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557187741) (lf 16846135515) (lf 16443547829)) (node (node (lf 123705863954585) (lf 15772467302) (lf 123705863954585) (lf 123705863954585)) (lf 55530236715013) (lf 576514084926357536) (lf 17248952545))) (node (node (node (lf 110512261111941) (lf 85772107743256) (lf 110512261111941) (lf 110512261111941)) (lf 1417261) (lf 14027432077) (lf 1080992019110461640)) (node (node (lf 46732801122309) (lf 876579) (lf 46732801122309) (lf 46732801122309)) (lf 4094074901) (lf 5839151123) (lf 132507192107217)) (node (node (lf 981886983818403986) (lf 15033172035) (lf 981886983818403986) (lf 981886983818403986)) (lf 9298023808194401697964) (lf 68725718556701) (lf 16980599003)) (node (lf 8265006124671624773776) (lf 47833655336967) (lf 9445746397715736690848) (lf 3350935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27be196831f1211 0x14524f8c3fd0a29 0x255a4f9c4030b42 0x524fac9510ca2) (w 0xc4a4fbc06d00ee 0x85c184c3090e62 0x13e428c49f9821e 0xa5414b819493f7)) (q (w 0x1e34390850893fb 0xe441ca827c93ff 0x280e33a84529403 0x2816039807d0029) (w 0x145e28e871d0a2d 0x14763d4872b0f49 0x14da3d2c36b0619 0x145a3d4c7710b8e))) (q (q (w 0x1cb4314451787fa 0xafc05a46238c46 0x1cdc39e87b48c53 0x62406f8178940f) (w 0x282e3be879e9413 0x14ea506c4f90a15 0x28460988a0f8ee2 0x284e082810d0029)) (q (w 0x2856095812f0029 0x1db450bc1250a35 0x1cdc29f4a1989f2 0x16d420685398a72) (w 0x286e394830c8a7f 0x24f449f86af1269 0x26dc35789ac943b 0x77c0b24a1f936a)))) (q (q (q (w 0xe3c1c9827c9443 0x288e0ee8164871f 0x1e8a512c6050c59 0x20d2513c77d0fba) (w 0x77446d4a2990aa 0xe5c0d64a2b83ee 0x28be3be87a2945b 0x28c61b6875d144d)) (q (w 0x178a519c7e30bf5 0xddc3d14a358fa6 0x9f251bc7db0efa 0x15244cb4a398736) (w 0x194437c4a3b9356 0x266c2a389b8947b 0x15142a48998947f 0x105402c4a3f947e))) (q (q (w 0x290e39286169483 0x242c4af867b12cd 0x291e209853c948b 0x28b2524c5b90a75) (w 0x1d3c2874a2d83ba 0x257c2a489649497 0x23542a488da949b 0x29463be87a0949f)) (q (w 0x84410c89d704f9 0x295620a853894a7 0x1f6c5174a578b6e 0x296e0f488a494b3) (w 0x6b2094c80b0251 0xb7413e41ad83a6 0x29764d98a009017 0x6ba52fc2e90781))))) (q (q (q (q (w 0x122c3d34a6183a6 0x22d42a488ba94c7 0x299e357851c94cb 0x29a6398873f0f41) (w 0x20e2535c75d125d 0x9bc22d881d1082 0x1a5436e827c94db 0x1c341b0837114df)) (q (w 0xbe41864a718f42 0x29d617483b894e7 0xc2253bc4150029 0x1b743864a798422) (w 0x1e8a53ec6af14f7 0xefa53fc75d06da 0x207a540c1dd072e 0x98a40fc26f0ffe))) (q (q (w 0x40c0ae4a8380ae 0x2a1e50083b8950b 0x1e8a544c36d0422 0x9f2545c3790eba) (w 0x172c5084a8d8f02 0x2a3e0e9815e9423 0x2a4645b810b125d 0x2a4e22a847908ad)) (q (w 0x1e8a54ac28d04f9 0x147254bc53d0e5e 0x143254cc58d0d6a 0x196c44c4a9b89f2) (w 0x7dc4934a9d9142 0xf3c53b4a9f9266 0x26ac0fb896094ef 0x26e40fb89629543)))) (q (q (q (w 0x2a9617482669547 0x7a44b24aa78432 0x74c46d4aa983d6 0x1d3c54d4aab83d6) (w 0x2ab62d78a549537 0xc2a557c77f0ad1 0x20741374ab18e8a 0x77c2df85fe903b)) (q (w 0x19d411f82649567 0x2ade2c58a8a956b 0x129c2ad848108dd 0x15a255cc5ff0c02) (w 0x228255dc50502e2 0x8441334abd8fa2 0xba41df4abf85ba 0x1adc17087149583))) (q (q (w 0x4cc09680149587 0x7a40858166958b 0x234e4698014958f 0x2b260988133025a) (w 0x2b244be8a1511b1 0x99c14c870c942b 0xba41324acb8cfa 0xdcc1e04acd8cfa)) (q (w 0x1a743cb4acf83d2 0x2b4e069887095a3 0x5922f0c1c70bc1 0x4c40da4ad58106) (w 0x2b66084816695af 0x212a3c3c7870e8d 0x1ed2425c45b1452 0x21443fa4adb8efa)))))) (q (q (q (q (q (w 0x2b7e003881b15bb 0x187c31282990d89 0xa4c14c826695c3 0xddc13e4ae38d8a) (w 0x2b7441b4ae586ca 0x20da56ec45b000e 0x1c7c30a4ae790a2 0x2bae0e785e495d3)) (q (w 0x2bb60b685850ad1 0x1882577c6bb0c3d 0x1e043a34af18d76 0xd241864af385f6) (w 0xd9c1bd827c95eb 0x1ff63ff87fc86f7 0x184a3ffc2f901d5 0x2be62848af78e4a))) (q (q (w 0x1d1a539c10714e5 0x3f42854afb8efe 0x2bfe3ac857715fb 0x2c064b383db12bd) (w 0x255a581c76d0a29 0x2c0a582c94f0d3a 0x13042f24b0389f2 0x127c35c846e960f)) (q (w 0x2c261e787130e1a 0x2c2e38982930e15 0x9f2586c70b0d8e 0xdbc1c74b0f8f0a) (w 0x2c460eb83c1077e 0x1422589c4c70bc5 0x3d44554b1587b6 0x2c6625985e4962f)))) (q (q (q (w 0x188458dc69b0f19 0x75c1dd4b1d8eaa 0x1fdc3fa8006963f 0xad415683b88feb) (w 0x1c4c23e86c68fef 0x5ac0d84b218e1a 0x24b41ed89349647 0x253c1ed8946964b)) (q (w 0x2ca623b878c964f 0x292a595c03307e5 0xbe400a4b2d81da 0x2cc611e827c965f) (w 0x199e26086670869 0x9ba599c2e7076d 0x13044904adf95be 0x2cde260842e966b))) (q (q (w 0x1e3240dc81b04dd 0x184a59cc50b0e42 0x20dc22d4b3b8e3e 0x2cf61ae827c906f) (w 0x2cfe1ba836304f9 0x1e425a0c96d115e 0x2d162848b438e42 0x2d1e1ed865d085d)) (q (w 0x1e0c2e2816d0ad1 0x2bce2818af29693 0x2c5a5a5c2950619 0x131c4364b1781f2) (w 0x2340ce4b4d8982 0x2d4635e8620969f 0x1fbe3f887ef000d 0xeda3f8c5770a15))))) (q (q (q (q (w 0x15dc2ef4b538692 0x2d5e08f851a96ab 0x1efa587c699161d 0x166c2ef4b598b8a) (w 0x2d761ea850896b7 0x1eda5afc1e1076d 0x15dc4564b618efa 0x2d9604880d096c7)) (q (w 0x283a391c7230f21 0x45c0da4b678b36 0x2dae1cc87be96d3 0x32c069809309d5) (w 0x15dc4544b6d83ce 0x2dc62bb88c696df 0x5725b9c0770199 0x2040694b75822e))) (q (q (w 0x2de63b6851a96ef 0x142a5bdc4f915fd 0x6ec2ef4b7d81da 0x2e06580850896ff) (w 0x1d1a5c1c69d0f19 0x5721a1c3450686 0x20fa5c2c11700b6 0x16b62d6845b1452)) (q (w 0xdfa514c08d16e5 0x1e145b54b738672 0x2e1e15b80b496d7 0x146a5c4c08702cd) (w 0xda459e4b8b822e 0x2e3614a8382967b 0xe1a5bbc2eb16ed 0x1c321c0c38104e6)))) (q (q (q (w 0x2e21c3c71308fa 0xa3411242b7856e 0xeec16c8b3c971f 0x3d44564b91877e) (w 0xeec35e8a009727 0x2e563be836d0f42 0xeec1e082e31401 0xc2a5ccc36b172f)) (q (w 0xa4c3d0873f051a 0x2e7626284349737 0x34a5cfc0b30365 0x15fc2854ba18156) (w 0x2e96371827c9747 0x2e9e28085af0a6d 0x1d5c1ed8a430a19 0xf0414683089753))) (q (q (w 0xdb44f58b3c9757 0xd7c1b7827c975b 0x2ec62df87b8975f 0xc2a5d9c7570a19) (w 0x2ed613982f7044a 0xc225dbc1f10781 0x165c2fb4bb98412 0x2ef639286309777)) (q (w 0xc3a5dfc04902c9 0x2f060868167004e 0x1e525e1c2db077d 0x1802376c7910dda) (w 0xe3a5e2c58709ae 0x2f1e1dd83c105ca 0x10a427c8b250a19 0x13442da85fe9793))))))) (q (q (q (q (q (q (w 0x2f3603e8ad89797 0x5825e7c69d0f1d 0x2e325e8c165004a 0x2e36187830d066e) (w 0x27da5e9c10b0611 0x7d40b28161020a 0x2f56262843693ef 0x2cf41c782ad077d)) (q (w 0xb8c1c74bd786d2 0xb025ecc3bb0782 0x2f5c1c782d90156 0x2f5e5ec8369167a) (w 0x280459e82e30781 0x2f6e0fc8b91072a 0xf025eec73f0619 0x121c2f586c30526))) (q (q (w 0x146a5efc7a10f46 0x5ac1a34be1977a 0x94013830897c7 0x2f9e2db853697cb) (w 0x22225f4c0ed1771 0xeea5f5c3310646 0x2fbe0fb8bed8fc6 0x2cf45f8c32312a9)) (q (w 0x7dc3f183bf055a 0x2fd63f183be97e7 0x267a5f7cbf317dd 0x90a5f9c6690cb2) (w 0x90a5fbc15d0092 0x28325fcc2b500a6 0x2ff63a78bfb8afe 0x2e543be82e517bd)))) (q (q (q (w 0x1e825ffc3c11402 0x2ffc4ac4c018d5e 0x22b44a587e317fa 0x3b408589490a8a) (w 0x2cf40248bf702ca 0xad40fb89550486 0x2fbc191824717f2 0x2fde191894a97df)) (q (w 0xc22601c3fd0a35 0xf045fe828d01da 0x30163f18a0106d2 0x2ffa603c94903ee) (w 0x301c4ac87e906da 0x2ada5ffc1f7115a 0xabc54a4c078fd2 0x2a543f183c0952b))) (q (q (w 0x42c186831305ee 0x7dc1918bff06d6 0xf04146831297ff 0xbdc54a4c0986d2) (w 0xc4e1e0830d0626 0x572605cbf117fd 0x1914211804b00aa 0x1edc3de873b0b76)) (q (w 0x30362a485450ede 0x2fb60fb8b3d17d9 0x1914607c3f70869 0x304618687390e86) (w 0x7dc60883b11819 0x30362a48947128a 0x5645098c0f00b1 0x19c2628c0d029a))))) (q (q (q (q (w 0xac416d886512ae 0x25145f682d90566 0x2fd42a489470cd2 0x2fbc0fb8c0b0646) (w 0x7dc5fa4bef97e2 0x302e1b6895897eb 0x21944ab80671739 0x2fd45f682d905b6)) (q (w 0x2ffc4a3895107fa 0x2fbc2a4832317e6 0x2e762a28bf717e2 0x3325f6c76513f5) (w 0x13435782ef09a6 0x284c112846f0142 0x160415782930296 0xeec189830b0b0e))) (q (q (w 0x301c3d187a10782 0x2fbe0fb87e906da 0xc2c1e0828d1401 0xda45004c078e72) (w 0x30343f18c06981b 0x166c3dd4c0783ee 0xefc59e82b317da 0x252c60387e30776)) (q (w 0x1ccc4a28117158a 0x2f060fb87391782 0x1e8435789f705dd 0xbdc1a08bb517de) (w 0x4341578b9b04fa 0xdb41dd83130782 0xc8c0fb894512b2 0x27de5f88b9d048e)))) (q (q (q (w 0x1fa45f7c32312b1 0x2f9459749f793ee 0x2b1c0238b2f861a 0x2e82603c36b0216) (w 0x1cec3db4ba18762 0xc2a606c76f0c8a 0x1902608c72d0e86 0xf5421b4c138ede)) (q (w 0x2e3e5c78308982b 0x305e3968743061d 0x2e3a60cc2b30f6d 0x165a5c7c3c117ca) (w 0x1c142ff86010ab6 0x11f430047058d62 0x189438286c5090e 0x9c0148c170c4e))) (q (q (w 0x138c38947058ebe 0x122c0504c1b8cee 0x1ff63fe8006983b 0x14e260fc76f0c7d) (w 0x1dcc3204c218b6e 0x252a611c6090cd6 0x4344a48ac517f6 0x2b1c0b388ad01da)) (q (w 0x25143a581f702ca 0x2c143e1879697f7 0x28041df82db12ae 0xda459e88ad0afe) (w 0x2e3c3a5834906d6 0x2c9c2874b8f83ee 0x4144568a050afe 0x1d2c5c780ed0216)))))) (q (q (q (q (q (w 0x2fec1238949128a 0x2fb42cd87bc940b 0xacc4a481171782 0x2cf44a58a01077e) (w 0x301c3828b2f158a 0x7dc0b08c09008e 0x1d7c5fd89450f12 0x28344a54705940a)) (q (w 0x22b42bf804b1842 0x42c4a48a130296 0x1d2c5fd870501da 0xacc5fa414b928a) (w 0x2cf44568c050f6e 0x252c4a481f706d6 0x131437d47058a8a 0x2c1443287c3140b))) (q (q (w 0x280417282e312ae 0x19a438283bb0782 0x251c394872b0ebe 0xc8c0a58549173a) (w 0x1c165f881f70fc6 0x1c144fb875d17dd 0x199433089d88e0b 0x255c09288e293ef)) (q (w 0xf040a58c0a9427 0x52e16187e303ee 0xf043f58b050c31 0x253c5938a0106d2) (w 0x2ffc3ae875f12b2 0x2fd44a4894b0e9e 0x2fc40a585450a92 0xb0c124824b0646)))) (q (q (q (w 0xe0a0a5c1f70e0a 0x884187424984ee 0x166c5f6424b8ebe 0x2b16302862e8e0b) (w 0x283a597cb4b061d 0x2409d4b4b8b6e 0xd245dc4b8f8016 0x2ee636487be973b)) (q (w 0xcb45e0c3231281 0x2fee1fe896897eb 0x18c20a5c14b17e9 0x30161fe8bff8c0a) (w 0x3012603c57f0a11 0x52c5f54c058ed2 0x302658787b68297 0x302e43782cf1369))) (q (q (w 0x3096271867108ad 0x309e024804f0195 0x30a600780090221 0x17ea615c2b3161d) (w 0xd8413e4c2d8b36 0x3f45d14c2f86e2 0x9dc1c24c318eb2 0x182431e4c3384e2)) (q (w 0xca41918924986b 0x221a0a5c14b186f 0x309261cc3290662 0xd544564c25882e) (w 0x1b745874c3b92b2 0x11ba61ec7bd0f72 0x1cec3c186451312 0x20b261fc7b50d32))))) (q (q (q (q (w 0x20b61f2845b15ce 0x27b2573c69d0d46 0x2692620c7c70fa2 0x30f2621c6690cca) (w 0x1dbc36a8b6b1472 0x239409289589473 0xda417283c0988b 0x1e7c39d8626988f)) (q (w 0x9f41cc87b89893 0x1a4c3d04c4b961e 0xeec18683130e7e 0x1ccc3de431386da) (w 0x4944a847bb8f76 0x2a343d147bd91be 0xf6c4ed4c4d9736 0xa5c1124c4f934e))) (q (q (w 0x12c43144c51805a 0xade02782b68c53 0x109a5c3c04f170d 0x1a543744427879e) (w 0x10861e784208dd3 0x182a212c3cf0849 0xf3c211460b87a6 0xfbe1e683ee8847)) (q (w 0xfc21fac3cd07e9 0xf341f943f1879a 0x14fe2a1853e87e7 0x1b12361c6930d85) (w 0x1a4c36046c58d26 0x1b1e34986c68d83 0x1e92595c3cd1655 0x1a2c35647a58216)))) (q (q (q (w 0x1aae34586aa8d5b 0x8e250dc7391435 0xf141f242398406 0x101e1e3840687cb) (w 0x1022205c3c70815 0x8041064409878e 0x1b4634686d0841b 0x1b3a369c68d0da5)) (q (w 0x1a3c30346cf8d1a 0x83e100820e8c0f 0x295a51bc75d146d 0x1d455a4a578a86) (w 0x2bc63ad8af0956b 0x28a25a8c75b16a1 0x19346024a2983ce 0x27c63b489f0980b))) (q (q (w 0x31224f9c76913e5 0x1d545d14c498eb6 0x2e6e1bb8b9a9747 0x2ae2565c2e11595) (w 0x9d45844ab9879a 0x2b8e3498ae29613 0x2f625edc7e317b5 0x1a2c5734bd983c2)) (q (w 0x2f5e0f08bd695cf 0x2f7a5cac75b1729 0x1da46014bdf8fd2 0x1fee3fd80069807) (w 0x1a3f9c7f3000d 0x206413740078ff2 0x1fe6419845a84df 0x116a40cc83508b5)))))))) (q (q (q (q (q (q (q (w 0x20ec22d48339072 0x181e421860688b7 0x9ba41ac8531091 0x214c3fc426f90a6) (w 0x1fce42a87f28ff3 0x201a40cc8551031 0x2144408480790a2 0x20c642888309023)) (q (w 0x1a303c8510c0d 0x21043fd4007909a 0x20ce42088328ff7 0x200a413c829104d) (w 0x20a440a48039052 0x205e4148816902b 0x208a404c8291011 0x20a440648239052))) (q (q (w 0x20a64c68014901b 0x52232c4650029 0xf3400a43d187a2 0x20e64788014879b) (w 0x521e1c3c30029 0xf4c00a43cf879e 0x117e22f801487a7 0x52235c46b0029)) (q (w 0x261400a483b921e 0x210e4ba80149083 0x52424c9790029 0x265400a484d92ba) (w 0x214e4c8801490a3 0x5242ac97d0029 0x262400a48f1928a 0x223e4478014921f)))) (q (q (q (w 0x524a2c9810029 0x21ac00a492b9256 0x56459801490d7 0x11ba009c01308dd) (w 0x44237400d801a 0x11be10386068023 0x2b9a303c75d1735 0x1f745ca48b3878a)) (q (w 0x25d634d862692bb 0x1cc61249798f2e 0x2cbc013822492fb 0xfac22c4981861e) (w 0x26263a98bce930b 0x1c543c082e106f9 0x1d6c357851d0f3e 0x1acc1c1498d8cf2))) (q (q (w 0xc24187862105ee 0x19e410c875f182e 0x1ac426e870a9323 0x16c42dd8010932b) (w 0x1b0c14e87a295cf 0x98c1468228972b 0x2e6e11f8675156a 0x1e1459783830619)) (q (w 0xbe41874bcf8e7e 0x1a745024c258432 0x19f422b4c5385a2 0xc9c4924c5589c6) (w 0xff449b4c57863e 0x1b543864c59925a 0xaf41ce4c5b8ce6 0x31763be8adb0f72))))) (q (q (q (q (w 0x317e2d485a71065 0x318649e865b1269 0x318e4a7865b12ad 0x319632d86631339) (w 0x319e4a7865f128d 0x31a64d6865f132d 0x31ae4ed865b13d9 0x26d25e7c72b179d)) (q (w 0x2782636c9ad0cb6 0x22aa637c64b0cb6 0x1e7a1a7c34f06aa 0x13442fb4b95972a) (w 0x1d4449a4c718b76 0x197c49a4c738e9a 0x197c4d34c75925a 0x198c5024c7793b6))) (q (q (w 0x1acc11e8b0e940b 0x1b5462d87b70c7e 0x31e633c86090ede 0x1ee43dd828f1855) (w 0x172c1cb83bf0776 0xe541df4c2b8ee2 0x1f540e68b0698f7 0x31fe017830a98fb)) (q (w 0x9f45dacbb505ee 0xf041dd8607055e 0x31440ce4c818626 0x1c7c3c64c838612) (w 0x2b72642c7530c2a 0x292a643c4fd09f6 0x12f42f24c8981ea 0x323610486169917)))) (q (q (q (w 0x142407687250612 0x1b0a647c7571496 0xc2c648c4870532 0x1ccc39c87a10f46) (w 0x32562cd85409927 0x14743d182931519 0x325e3be87b8951b 0x32061b6875d1901)) (q (w 0x2ed617b8bb50619 0x326617182d904f9 0x12f625c84bd08b5 0x2b1264dc73d0a79) (w 0x167c2ef4c9d8462 0x328624083f4993f 0xbdc5f14ca38062 0x170c2808aec994b))) (q (q (w 0x4d407545c38efe 0x41c0b482f90a06 0x329e07a850a95db 0x1422654c0ed0a19) (w 0x1dc464b4cab8ada 0xe2c136838c995b 0xe2e1cb88cc84db 0x1b0a1c6c56d193d)) (q (w 0x1b2437c456d890e 0x32be3c087a2993f 0x32b2645c5731915 0x32c63ee85cb072e) (w 0x1e8a659c2310c61 0x10343d44cb5890e 0x44009884c996f 0xf6c21b4cb9801a)))))) (q (q (q (q (q (w 0x23403c80d49977 0x32fe3ee8c96997b 0xef2660c69b0de9 0x2440654cc3872e) (w 0x185447d4cc5814a 0x1bd2663c201040e 0x4dc52a4cc98936 0x333634e86129997)) (q (w 0xd6a667c5750bc9 0xcd413788219042 0x1a742ba8c84866b 0x1e34348833499a3) (w 0x1a443c643358f2e 0x33562e4853899a7 0x335e1a6877b0f21 0x142266cc7710f7d))) (q (q (w 0x294266dc3c9078a 0x21143564cdd8fba 0xa0c2398cdf8ff2 0x1a2c66f4ce18d16) (w 0x330e3f08cc299bf 0x132626487f91079 0x32b241ec7d915b5 0xae45724ce38fb2)) (q (w 0x1a2c6694ce58d2a 0xa06140879699a7 0x339e35383e115f1 0x330a674c1e11985) (w 0x172c4674cc383ae 0x33b6021863099d7 0x33be3a686050c29 0x142c52583e1190d)))) (q (q (q (w 0x126c3164cf199b6 0x231a67ac49719e7 0x33b267bc36d06d6 0x1f144db40418082) (w 0x33e636a871299db 0x294267dc6050c25 0x256a67ec75d06da 0x33fe4c9898f0fce)) (q (w 0x34064f48a3112d5 0x340e3ec87dd12dd 0x340c4f687e112e1 0x3416209863c9a07) (w 0x102683c6d50ce2 0x2332684c7630c0a 0x1d8c5ff4d0b8b96 0x1e3e59d878e97ff))) (q (q (w 0xf32686c5cb11ad 0x1e2c30c4d0f8066 0x344e35b82249a23 0x3400980111081) (w 0xa0614182809a2b 0x1ee43df86d50fd9 0x345e3ae89b68507 0x34663b886d50c85)) (q (w 0x186265cc96d1971 0x1f144b84d1b8412 0x1a3c3094d1d8fa6 0x1f4c4b04d1f8d16) (w 0x348e36d8ada9a43 0x2942692c55b0b21 0x1d741bb8d278d6e 0x1d743ec8a2e9a53))))) (q (q (q (q (w 0x34ae00983ce945f 0x34b6238847313fd 0x34be41988470d55 0x1c52698c00d1081) (w 0x15d42ef4d338d36 0x34de3bc87909a6b 0x34e633886d50c7d 0x215269dc7d91a51)) (q (w 0x2704009800d0022 0x15043a0863c9a7b 0x34fe33884130daa 0x18f45fc873b0f7d) (w 0x1dcc36a8d191a7e 0x280461e4d198826 0x28046044d3f8fc2 0x30263f082e505b6))) (q (q (w 0x14da68cc6711a31 0x12643184d41940e 0x1dac302864f193a 0x1b541c34c9d8462) (w 0xcec5da4d438ce2 0x35163c087a08677 0x32b456d82bd1895 0x1b643214d479a52)) (q (w 0x2b9435b87a09a93 0x140c2a04d4b84fa 0x14dc02a81389a9b 0x35460088d0e9a9f) (w 0x32aa6a9c39b1879 0x446984cab89f6 0x172c46a4d3193ae 0x355e34e86fa9aab)))) (q (q (q (w 0x2f5c5c882bd1679 0x177a5ebc1e117b2 0xb6c13e4bd98af2 0x1a643da4d5985ca) (w 0x34a45004d5b8d2a 0x357e39f830e9abb 0xee26b0c1910221 0x1b8c3dd4d639ab2)) (q (w 0x35961b48b3d1402 0x2d126b3c57512b1 0x2be26b4cc8f0692 0x35ae3ab85750d3a) (w 0x21ba6b6c36b0611 0x35be4d988d717ae 0x23844528b9910bd 0x103420a8d2a9733))) (q (q (w 0x35c625e85e49a57 0x11526b9c3e908b1 0x90a6baca9307ea 0x35de320863d0572) (w 0x113a305c6970c15 0xc326bcc4570052 0xaf43744c7f98fe 0x35f66568adb1af7)) (q (w 0x11426bfcd4f141d 0x360603c83e909b6 0xf426c1c6c91589 0x1b6c5864d858a06) (w 0x361e36e87b6961b 0x362636e839b0f6d 0xc2a6b1cbb51ac5 0x1ce43d08c7f1a26))))))) (q (q (q (q (q (q (w 0x125c2f14d138e66 0x1b5448d4d8b885e 0x362e25a8d8a9b1b 0x33ca6c7c5751225) (w 0x1a9c3094cf387f6 0x25da6c8c75307b2 0xb5c13e4d9399b6 0x36563878b6b05c2)) (q (w 0x365267accf50bc5 0x1142034d958daa 0x365e20a83d0808b 0x1d4c35383e113fd) (w 0x1254248862c9b33 0x365267accf5092b 0xfdc2174d958ce6 0xf1421789729b37))) (q (q (w 0x1d4c6b44d9d878e 0x19cc36a870e9ad3 0x36862d285e29b3f 0x22da6d1c69b0f2d) (w 0x14da6d2c5750af2 0xa1c1064da78b82 0x1b54338863c9b53 0x341e3b88d069b57)) (q (w 0x36b61f180f71495 0x1c7c3df86c90c5d 0x36be3b187910eee 0x18d46d8c4a90849) (w 0x129c29984228c6b 0x3940c04db380aa 0x166423085929b6b 0x16662d188c88b27)))) (q (q (q (w 0x36de2d187711229 0x34406980230141 0x36ee0e48b549b73 0x17fa6dec10b0619) (w 0x16f62de8dbf8996 0x6c40d782bb0169 0x135c00985b31b83 0x13405c45b38996)) (q (w 0x2826e1c4af0576 0xa4401584890326 0x370c0c9c0cd01a6 0x17fc300816702ca) (w 0xa462a484e50106 0x241c6e1c31b1211 0x371e48f8c811b8b 0x59408280731075))) (q (q (w 0xd043d04dc982c2 0x181c177827d0d5e 0x247c1b683c1055e 0xa446e283418eb6) (w 0x27bc48587e91b8e 0x1f408681668523 0x24526e4cdc91b8f 0x22a441d813317fa)) (q (w 0x244c08581051b97 0x241c6e38dc901da 0xda45d54dcd8a92 0x37345d5c7e31402) (w 0x370c48389ef1216 0xa4648f82911246 0x1fa4189c75d0625 0xacc38287ba9b9b))))) (q (q (q (q (w 0x1f8c1dd83bf167a 0x242c48a89071226 0x24244f7812d0636 0x45c03e80731076) (w 0x152448f816102ce 0xacc59e47058522 0x1f8c3dd83bb077e 0x242c48a89fb0b36)) (q (w 0x24244f781330ece 0x372408281171076 0x247c48389131b8e 0x370c38282910a92) (w 0x4ac097883a8523 0xc6c4838dc71b92 0xa462a482911212 0x7dc382c9ef1215))) (q (q (w 0x1e7a148c2911b93 0x3c0454dcf8d5e 0x2f440b08165022a 0x2a426981929ba3) (w 0x20ec1a0801100da 0x3204082810d0776 0x1fa448f8dcd06da 0x241a0c9c5870b02)) (q (w 0x24240c983418636 0xf041578c4c8327 0x241c3ae836d0776 0x242448f81930636) (w 0x64e6e487050fd2 0x35a23e5c7cb18a5 0x189c48c4c4d87b6 0x372a629c69b0d3a)))) (q (q (q (w 0xc6c4838ac7021a 0x64c49189ef1216 0x37240b280dd01da 0x42c6e24dcb9212) (w 0x151448a8bfd1152 0x64c49180ed1b96 0x2eac6b283ba9b97 0x242418d89070fc6)) (q (w 0x166c28d83fd1236 0x24545f6876509f2 0x59c0ae8545022e 0x244448f89131b96) (w 0x27bc4858dc90522 0xefc3598a009b97 0x1b546044dcd8e1a 0x2cf46e24c098ede))) (q (q (w 0x35641c883bb1ba7 0x242c16d87eb1b92 0x374a6eac91f13de 0x374e1df83c1072a) (w 0x29226ebc3db0865 0x1c52524c5450262 0x1b546e64dd98d62 0x248448d89191baa)) (q (w 0x191c33186570cbe 0x37241488911123e 0x37364f7890b0fc6 0x2b7a6e9c91f1ba5) (w 0x1a9407880fb07fe 0x2ff42bf8cd7086a 0xa8c45484c5140a 0x2f6c59e836b10c2)))))) (q (q (q (q (q (w 0x247448688e7123e 0xb0c6e287550f86 0x188a56fc7e31ba6 0xa3414984c5182a) (w 0xeec5cb8a0110c2 0x374c6ea892115be 0x372c02d8dc9123e 0x242c3f181931246)) (q (w 0xa444888dcd13de 0xf543af8c5297b7 0x281418d8437120e 0x2184484828d098a) (w 0xeec5cb86091402 0x1f0c56f86850586 0x24443f1891f1ba6 0x2f6c6e98dd51242))) (q (q (w 0x37240c989230522 0x242c3f18dcb00b6 0x21825edcdcd13de 0x2b7c34e8b97140a) (w 0xb0c6ea89210f86 0x16c6e4891f1ba6 0x1f8c0c989231b96 0x24446e689ef1216)) (q (w 0x64e5ed89190522 0x13bc24f84a31a81 0x11ec6e98dd50192 0x1dc42db85ff0bf6) (w 0x1f8c0c989150a8a 0x27bc4858dc90522 0x3441d40c99b96 0x32606489128327)))) (q (q (q (w 0x1462148c69b0c25 0x248256fc7650b46 0x24425edc9190cb6 0x1c0466e4c158986) (w 0x2d8436e8c2f0772 0x16662cc891498a7 0x178a6a0c7dd16c1 0x1dc0b34dc98982)) (q (w 0x37363e48cd09b97 0xf426eac4c70df5 0x1d7c1124ddb80e6 0xbe407287a513fa) (w 0x11c5f283091076 0x7a4563836b02c2 0x168c2ef4ddd8216 0x1c126f0c8c91bbf))) (q (q (w 0x37766e189071bba 0x166c2d1853b1229 0x379626385e49bc7 0x36dc6f185031229) (w 0x1dc41d4db78b46 0x5840b3812b025e 0x4bc0b24de383b6 0x18b26f3c06d03b6)) (q (w 0x20ea6f4c6cb07f6 0x379c6f1810d020a 0x33743578d629bc7 0x24843ae836d1aba) (w 0x1f143e78deb9246 0xbba6f6c91f0f82 0xee43dd8def8566 0x1abc4ae8a0103e6))))) (q (q (q (q (w 0xdb466e891f0d7a 0x24826f8c7dd0eba 0x35746b14df39bca 0x6e40f988611be6) (w 0x16442ad8df11902 0x33743ee8a31090e 0x15dc48f875d06da 0x37c648989171152)) (q (w 0x15a4558c72f1561 0x9cc14c83091412 0x37ce23087830d8e 0x20ec3da86db0021) (w 0x43408287390e7e 0xa6435c83090616 0x37d648f8d631402 0x1ae400980110325))) (q (q (w 0x1cac3da8d3f0db6 0x247c6f98df50e52 0x166c5aa419383ba 0x64e0dc81931be7) (w 0x37d66238a010775 0x1ca43958df30f71 0x247c6fa81b91ac6 0x192c6c6870c9bef)) (q (w 0x8d45624d8d8c8e 0x1c4468c86c91236 0x1694259891514da 0x17941c689110b46) (w 0x35a466b83db16aa 0x1d9c6f98d8d1b32 0xea4500890904fe 0x7740c988c91bee)))) (q (q (q (w 0x239c48f8df50372 0x1d3c2bb891d121a 0x2d6a0c9c9191246 0xe546e987bb0372) (w 0x64c59e82db0dba 0x32448b8577123e 0x23246f188608327 0x2fb268cc1bb038e)) (q (w 0x232448a8d8d8b46 0x45c095812d1bc7 0x37e60928bec9bef 0xc2431083491b45) (w 0x1d7c12582210e86 0x4bc0998de29bf7 0x195c48d4de3822e 0x29544884dfd9222))) (q (q (w 0x21842d184c3122a 0x59451181f31192 0x30544304a558b36 0x29540368073182b) (w 0x7744644a559bc6 0x36de0828db702c2 0x58c0f9807d1829 0x36dc41d810d17a2)) (q (w 0xfac33b84589b6f 0x248448887e10326 0x53c43084c70986 0x12cc6f8859303e6) (w 0x29546db8df71076 0x34645aa85770bca 0x241c6f68ddd1152 0x244c4f7890b1b86))))))))) (q (q (q (q (q (q (q (q (w 0x30520a7c0c9122e 0x53c0b38dc700ee 0x36dc6fb883b021a 0x15dc2f28b5514aa) (w 0x244c6ee88a91a32 0x241c4f7890b1bda 0x53e06489171b86 0x166252ac10d1bf5)) (q (w 0x324a2ccc12b025a 0x11c0b34c159a26 0xecc1844d1382c2 0x3466014803302ce) (w 0x244c3a78ad11231 0x32448b89230f8a 0x189c24586c495a3 0x8841f58c17006a))) (q (q (w 0x1f44908ad10ebe 0x242c1b683690692 0x1f845404ad193de 0x247c59e8ad105b6) (w 0x168c46489ef1216 0x151c0648917122a 0x196c6684ad1829e 0x1f7448c89211246)) (q (w 0x82411087c10fc2 0xe5c56883090776 0x168c46489ef1216 0x245448980c9122e) (w 0x1892568c14f0a8e 0x2b445f64cd1982e 0x2454489815d022e 0x2b4603e814f0a8e)))) (q (q (q (w 0x1f3c3e28deb1215 0x36de48f87c10fa6 0x32448b8ddd8bbe 0x1c126f5cad10372) (w 0x37ac2d188c903ba 0x2454064891715a2 0x320a568c14f0a8e 0xc24485822103d2)) (q (w 0x248c454837913de 0x2b442b585750aee 0x2b4648980c9122e 0x248c4f78a311215) (w 0x245c489856b0aea 0x378c0ae4deb8192 0x20ac1f24ded80e6 0x71c2ef4df18fde))) (q (q (w 0x45c0ae808310c2 0x12326fbcdb717da 0x5d404c80131b46 0x112422580830166) (w 0x23240ae81b50362 0x166c2d185991402 0x22a449185931bee 0x2cbc1a4836d167a)) (q (w 0x247c3af830d0f4a 0x37b441d82f90e9e 0x244c2a389151b6e 0x18a43df40b3922e) (w 0x26040da87290e56 0x23240ae83970106 0x24542cd85a30b32 0x1de456e444b85f2))))) (q (q (q (q (w 0x35a439383e313e6 0x2fb409383151b32 0x13e43a7864b0c0a 0x11146bb43158eca) (w 0x45c5f64445889a 0xc5448d844502ba 0x1ca4396875d1246 0x35c48e890d11ce)) (q (w 0x2424059844b1232 0x37ac6f68ad11076 0x151c48989151b6e 0xc560648917029e) (w 0xc541878b2f0449 0x37b441d82f90166 0x245c0a789131bd6 0x3782059cad10192))) (q (q (w 0x245405981b903ba 0x245c0a78db70a8e 0x2ce3828deb0192 0x42c45485771419) (w 0x32448b80b301da 0x151c48a89130e9e 0x3b450640b3829e 0x111604880d4862b)) (q (w 0xeea225c74f0629 0x2cc6e2444d8fba 0x16662d185da8167 0x152a4c0cbbd13e1) (w 0x27c6064814f0166 0x22a42c9821f0325 0x34a40ab81e90612 0x241c6e98db7167a)))) (q (q (q (w 0x34fc18d827105ca 0x245c48f87711226 0x1f84484814f0192 0xb6c59e89068327) (w 0x774540831b178e 0x64c48a85a31192 0x32448b891f0fc2 0x2b5a0c9c59b1212)) (q (w 0x6ec3df88c9057e 0x1e442f287770372 0x248c50088a90aea 0xdb41b4836b167a) (w 0x2b463b8891f0692 0x17943d281c71151 0x21842ba872b0e7e 0xacc16c89230f7e))) (q (q (w 0xe541dd83b70fba 0x7a45b785e495af 0x1b245b54add8372 0xedc1618c990df2) (w 0x6ec43088c9072e 0x247c2bb85e5038e 0x1be45878bb8965f 0x2dbe1db82c3051a)) (q (w 0x320c1ed856b191d 0x2dbc500821f1232 0x2cbc454810b0612 0x241c5688add15ae) (w 0x1d3c3e786630636 0x13044f887711226 0x245c48f81931242 0x242405989110192)))))) (q (q (q (q (q (w 0x87c31041938b36 0x14940da49f18d66 0x2b5e331892095a3 0x2cbe2ed87e11669) (w 0x177c0e388611722 0x22a42bc8a011b6e 0xdb41b4836b1246 0x24440648917123e)) (q (w 0x24241a081930166 0x248c2bc85dc966b 0x130c6e1890706da 0x7a40f988a910c2) (w 0x32448b8b350372 0x17760c980b31222 0xe5c43081bf1191 0x6e448f83bb172e))) (q (q (w 0x2dbe26085da966b 0x37746db8b2f1669 0x245c05989110326 0x2720c9c5dd0192) (w 0x378c0ae848b00da 0x674110821f1076 0x2b7408583091906 0x1e9439f82f90f4e)) (q (w 0x130448985771152 0x248c3ae87e71242 0x15ac48887c11b1e 0x15dc3d288a895bb) (w 0x1d743d189130e7e 0x363c4914b2f8ad6 0x245c0c98add165e 0xd042ee80b30192)))) (q (q (q (w 0x178a059c7051212 0x1d5c58a40c98b46 0x177630486208327 0x32a382c65f1899) (w 0x2b7612180ab055a 0x3222597cd5d18a5 0xc944844b3587b6 0x2f1e26086fa977b)) (q (w 0x2ef60598bbd1109 0x3332626c28719bd 0xacc5d74c538ea6 0x75c1cb83bb0f76) (w 0x32641db4b119622 0x28c44914c8983c2 0x34a61048c84999b 0x2cd26c7c4e30e29))) (q (q (w 0xf6c5254b358afe 0x181432486149b33 0x36de27185fe9b47 0x155c2854dc38a86) (w 0xf1c5ab45578aaa 0x14326e9c7650792 0xf141e4874f01f2 0xeec19f8a949bbb)) (q (w 0xc944a14de18782 0x37ae03d8ad89bc7 0x37b62ba875519b5 0xc2418682f91a1d) (w 0x37ee0b688d09bef 0x3d46ffc5771495 0x1d542bf8cda9c03 0x381636e87ba9c07))))) (q (q (q (q (w 0x381e3dd82bf0369 0xdcc4588aff12ed 0x264c2b08a270792 0xf0c11086c29c13) (w 0xc3418482f90532 0x383608683c29c17 0x1e9c3f38e0b020a 0x3824494836d0f46)) (q (w 0x264c2b0856708c2 0xf141e4850c9c13 0x1b0c6ac83c09c17 0x25c3ee898b0a3a) (w 0x5cc1b9819d0786 0x3f445881e902e2 0x25dc4948e0b01da 0x38243a4875b0eba))) (q (q (w 0x25e2b084611326 0x25c704cded12ed 0x383e2d18b7e812f 0x3f44588a191bf5) (w 0x25dc1e283c71536 0x7dc519854512f6 0x158c2b0809712fe 0x2a9c4c74dfb9286)) (q (w 0x198c02d890d1306 0x10c432386690cbe 0x25cc1e283c7085e 0x17f42fd84b30a92) (w 0x1f8c0fb85610ac6 0x25c4bf8dfb1252 0x2a9e6f1888c812f 0x150c2fb4097812e)))) (q (q (q (w 0x198c59b4dfb89c6 0x1e7a59bc3c5078e 0x197c3094e118fb2 0x1a6c35789830e9a) (w 0x25da709c3cb078a 0xc7c4ad4e158e9e 0x25ca70cc9431c2f 0xc7c4a14e1b8cbe)) (q (w 0x25e04b8e189c3b 0x285a70dce1b1b39 0x25fa50bc3c9078e 0x103c31e4e1f9c12) (w 0xc22207c76f0dc2 0x1b543da4e218432 0x285c4684e238ede 0x389e709879e9c4b))) (q (q (w 0x38a60f581df02f5 0x3892682c7731a09 0x16c2184e258ece 0xf1c54d80ed02be) (w 0x1dbc6ca4e2b878a 0x25dc3a78cda9b2b 0x93c31f4e2d8ad6 0x4c00683c29c5f)) (q (w 0x336a719c4d11c63 0xfac2284e358ad6 0x38e671a89769c6f 0x25ea71ac74f1c69) (w 0x1d7c6124e259c4a 0xce41b5817e9c77 0x7a40ee817a9c7b 0xf1c33484329c7f))))))) (q (q (q (q (q (q (w 0x1f8c2fe4e41878a 0x25ec2a585150b36 0x390e1e48767078e 0x384c722c3730a39) (w 0x264c4c78cff1162 0x25fc6f68b370aee 0x21a40f98e430a8a 0x10bc21984b300ce)) (q (w 0xf141e384290cd2 0x384e6c98977073e 0x325c1b987290f45 0x166c3ee877d072e) (w 0x14544c988b111a2 0x25ec6f68577142e 0x25cc2a4854712fe 0xf1c4bb8d931c26))) (q (q (w 0x2c42709c7670792 0x22c4468859b0fba 0x15dc50b85151326 0x151c4bf897b1bda) (w 0xf244c583c70a92 0x263c3f585fc9c87 0x10cc21886630966 0x45c2cd815d00b6)) (q (w 0x152c28d851503ee 0xf141e483c712f6 0xba4567443192e6 0x33fc4c788b10867) (w 0x37b459b85771326 0x25cc218854512fe 0x364c28680ed1c86 0x1d9c1e283c912ee)))) (q (q (q (w 0x10c6709890d073e 0x58259bc2e91501 0x39471f4cff83ba 0x58a709c16302ce) (w 0x21c7094e43810e 0x391e2bb8d929c27 0x7dc0f4897f1162 0x1dcc5234e4992ee)) (q (w 0xf2c1e38cb2948f 0x38ce26e8e329967 0xc22706c0df1c19 0x309471e4de19bc2) (w 0x22c271ece210ebe 0x3892725c36b1c06 0x384c0ae854703ba 0x197c30b4e13810e))) (q (q (w 0xf0c0728e1312e6 0x392c1848209042e 0x260c4bb83cb078a 0xf0a709ce0d1c7a) (w 0xc3418482f9042e 0x384c4c9875d06da 0x2cc18d89291c1a 0x386404b89430646)) (q (w 0xc9444640979c2a 0x25e4a180970167 0x25da706c33902f9 0x1e82709c0ed0a1a) (w 0x1af43ad877d06e2 0x38963ef85fc9c33 0x22341e28e0112ed 0x22c41bc8a589c7b))))) (q (q (q (q (w 0x14346c980f50ad6 0xf246ee89290eba 0x22344bb874f078a 0x39363be8d889c97) (w 0x393e29d84a70a79 0x39461e483c716f1 0x572729c39b0369 0x2c1a72ac1db0102)) (q (w 0x7042ef4e578f92 0x38ca72dc7cd1cb3 0xcfc3dc4e339316 0xe5c0c04345868a) (w 0xd1439e85010f72 0x14dc02a853a9cbb 0x398620d85389cbf 0x161c0bd8011026e))) (q (q (w 0x14f2731c00f0b16 0x35ec3dc4e6580a6 0x1c41324d7b8f6a 0x382670489929ccf) (w 0x250c18f895b0fba 0xf24654815e9cd3 0xeda654c74f078a 0x12c54b4e6b871e)) (q (w 0x10c4458815f06e6 0x39242b5857701da 0x264c3be8cdb0a1a 0x4cc1e283c91bda) (w 0x385c4bb874f0ee2 0x2a5e7348943012e 0x1d3c18f843112b5 0x25ca6f6c74f1c72)))) (q (q (q (w 0x74c6548e2b00e6 0x234408b85d31162 0x285c72885150aee 0xf1c3a78ded19b6) (w 0x25dc4bd87670792 0x174e4a18097152e 0x2a5e2e98e3d1161 0x37744948e391515)) (q (w 0x1df454b89770e9e 0x382473485d3111a 0x2a5e3ad8dce8ba7 0x158c0ef812f1ca5) (w 0x2b940bf8179015e 0x24a4007898b0672 0x2964458897701fa 0x38d407e89290eba))) (q (q (w 0x25dc4588dd3111a 0x25dc3a7850d12fe 0x250c04b83c50792 0x152470d4ca98ba6) (w 0x166c2fe85fb0966 0xf1c3ad89830a2a 0x7ac2c587670792 0x250c2e9897f1952)) (q (w 0x1df4713898e9b9f 0x15244b98d9d0cc6 0x166c2fe85fb0966 0x1d9c1e483c70a2a) (w 0x7ac2c58dcf12fe 0x250c2e9897f1952 0x32a62e9897f0fb6 0x105c304823f1825)))))) (q (q (q (q (q (w 0x32a46e9888c9827 0x15945a54ca99286 0x174c725897e9b9f 0x1ccc39e8e5e9ba7) (w 0x398c3ed85fa9bbb 0x1514007898b1c52 0x1fa40fb85fa9bdb 0x16dc6e78dec9c13)) (q (w 0x25ec6e985450266 0x174c4bf80971952 0x332e2dc8cca9953 0x45c0998e5112f5) (w 0x1c4720890c9b9f 0x384c0af4dd380b6 0x10c26f6c3c50792 0x373c6f684319c72))) (q (q (w 0x374e6e981f70e96 0x1cc2a48dcf02c9 0x374e0fb8dd312e6 0x37b626b83e708a1) (w 0x38744ad8dd30165 0x174c4bf8ca91326 0x388204bc943012e 0xba438a40b386d6)) (q (w 0x25dc3a784308ba7 0x32a610c830e8863 0x282e3ad86af1415 0x378c44684311c2d) (w 0x7dc70b44319286 0x17ea6e9caa71286 0x447194e138b6e 0x17ec26e84d10b62)))) (q (q (q (w 0x374c3ef898b0c02 0x32cc4864dd38862 0x1d9c6594e1b930e 0xbe428180ea9967) (w 0x4270ec12d020a 0x17da29fc53f155a 0x77c4684aad8b6e 0xf1c5ab8a17111a)) (q (w 0x7dc4464b578792 0x389e18f832512b6 0x38c26e9ce2d1ba5 0x32cc4864e298022) (w 0xad41df490d930e 0x1abc6a2498784be 0x35164c58e289967 0x3982714c2af0e21))) (q (q (w 0x37b429f4e2b8266 0x14fe0398133082a 0x191c336867b1219 0x373c076815e921b) (w 0xf141e4850d16ae 0x25ec03987670e9e 0x373e4bb898b0a7e 0x386a6f6c29f0d89)) (q (w 0x386e323866d0cf6 0x38c63b38ded0c46 0x38ce265890d08b1 0x15a2486c90d1285) (w 0x1894718873b0b02 0xf0c0868221006a 0x25c70e85010b5e 0x373c7198d450ebe))))) (q (q (q (q (w 0x24344a184311ba6 0x14143b787469c63 0x8843bf83c305f2 0x109c304862515c2) (w 0x351448684551c62 0x373c719875f1316 0x109e4a184311ba6 0x109c26b8e1b08b1)) (q (w 0x109e21889430ece 0x2d5c0af81171ca1 0xf0c0828e1d12f6 0x1d9c04b842707d6) (w 0x109e4a184311b9e 0x45c46885b30bf1 0x394450b856b0b36 0x1d3c6c98b571606))) (q (q (w 0xf0c70e897b12ee 0x373c213808300fa 0x1d9c04b898b078e 0x18921e1c4311286) (w 0xf0c55343c78c12 0x3740718b4a8787 0x109e2d78aae81c7 0xf0c4c1874d1c15)) (q (w 0x2e221e1c0ed12ee 0x250c191814f1c4e 0x53e55383c30862 0x24c2d885bb1a89) (w 0x7ac0cb88690bf2 0x15ac45884b3098a 0x25c6c98e031b3a 0x374c4c786630862)))) (q (q (q (w 0x25dc3a78de3111a 0x18021e1c14f12e6 0x131443481f50fb6 0x364c6ce856b0966) (w 0x25cc4bb874f0cc6 0x263c21883c31326 0x378c446814f1ba6 0x25dc3a7850c829f)) (q (w 0xf141e4814f01da 0xf0e3ad8c00829f 0x250c0a7831b1251 0x16c43c18568829f) (w 0x128425187ba8793 0x16ce3be87a68863 0x21a63b984130c85 0x397a468c29d0d89))) (q (q (w 0x140c523490d8a02 0x1df41bc83c292e7 0x263e26687129307 0x351a50bc7d91c99) (w 0x166c72f4aa78fb2 0x30060a78e1e96af 0x1c2a6a2c6df0e19 0x12842284d478db6)) (q (w 0x367621285369b27 0x373e0f4810b0331 0x264a6e9c23f04c5 0x15d428449939802) (w 0x380e18d89429803 0x22c40a78e4712fd 0x25dc04b836d1b9e 0x264c70a8de3111a)))))))) (q (q (q (q (q (q (q (w 0x380c4948e171c5a 0x170429d40979286 0x140429d414f8a02 0x1d7c0828c24911b) (w 0x25fe27184589287 0x38424c9c07302c9 0x378e3ad877d0d5e 0x380e014803102c5)) (q (w 0x2d2a705c3370a39 0x21c0b24e118a06 0x1ed270bc5491c2b 0x16ec6914e1b8b6e) (w 0x387e0b783469a47 0x2c32458c36b1161 0x2c363ef845d09a2 0x4400680131091))) (q (q (w 0xe646524e279366 0x4140868848994b 0x14ec20f8d849c5b 0xc2a6c2c7730a72) (w 0x202a718c21905ee 0xb5c386480b85a6 0x38ce28e837b0db2 0x38d611e82d704c9)) (q (w 0x18f271cc4f90a35 0x1dbc3214e3d8ede 0x88a720c6d50c87 0xde44574e478066) (w 0x194e3298de89c93 0x30ae3f181e51855 0x37a607980ff0ff9 0x223a725c5751689)))) (q (q (q (w 0x227c00680110026 0x160428084269c9b 0x394619f817e884f 0x1cf439b87db1761) (w 0x132c26b80109cc3 0x195c33189e09cc7 0x39b619b827c9cd3 0x39be3d1879f053a)) (q (w 0x39c618481910781 0x972739c7d30bbd 0x369a011c02d0046 0x2a3a6d3c7710a02) (w 0x39440d74a8f825e 0x130c0df85e29ca3 0x584041854a9ceb 0x12c43744e7782ba))) (q (q (w 0x309441c4e79857e 0x300a612c07100f6 0x12cc0674e7b89f2 0x1da41fe86309cfb) (w 0x23d273fc2070406 0x81c100861707b6 0x3a0e34e8cc69d03 0x81c10083db0c2d)) (q (w 0x3a1e3e285de9d0b 0x3a26082810d1071 0x3a2e47d869d1909 0x1462746c0f517f9) (w 0x3a3e3b287bf0b36 0x1772748c74f11e9 0x23ec47e82190d5e 0x191c3ae865f0cae))))) (q (q (q (q (w 0x3a563a2830e9d27 0x3a5e475832311cd 0x1e8274cc31f11d9 0x37da74dc5870d86) (w 0x8f411f8ae51d12 0x37de30482630c4a 0x240a74ec32311d5 0x239a749c6631d26)) (q (w 0x23aa749ce930cd2 0x2d4274fc883064a 0x7741dd4ea1843e 0x1b543b78b609d47) (w 0xf0c1748d629d4b 0x1d74480836d0772 0x3a643be89011aba 0x8646fb4d6391d6))) (q (q (w 0x239c47e88fb010e 0x1994328865b11e6 0x1d7448086471d26 0x28326b1cd631206) (w 0x202c5434df78e9e 0x1a6c6638e311c32 0xdb46b18e9114a2 0xc8c476888311ce)) (q (w 0x23ac480831f064a 0x18e42a04a878eba 0x1f7474c46398e8e 0xfc2543ca8711d6) (w 0x1cf42a04d638906 0x13e43934e918f7e 0x3a4e10382050eaa 0x3a6626185790bc9)))) (q (q (q (w 0x23d2753c5751419 0x2ff44534e939d26 0x2414076810b11ea 0x1dbc3dc4ea9950e) (w 0x3ab618f88ea9d57 0x59c096807b1071 0x3abe2a281f702c2 0x3094131823d1679)) (q (w 0x1d7c3378e210432 0x23d42ba870511f6 0x240475788f90f8a 0x3ab44768a87120a) (w 0x107c744841311e6 0x1ac41f84eaf9d2e 0x130431086251206 0x19bc304821914aa))) (q (q (w 0x15d447d85db0ebe 0x24143a588f51d0a 0x239c2cd8429150e 0x19bc52a4eb19d3a) (w 0x23d4742857511f6 0x1504099812d1072 0x2a1c482874b1d62 0x1dcc7578e9d11ce)) (q (w 0x2f9e2a28be694ab 0x1dcc5f38a5511f1 0x7dc6fa4a559d5e 0x23e448185b71aca) (w 0x24043e087c50f86 0x3ab44768a87120a 0x309252aca551acb 0x99c11f8e859d12)))))) (q (q (q (q (q (w 0xba4611875f0432 0x198c32f890311f6 0x3a744738a550c8e 0x29567578ead11da) (w 0x7dc4538b5511f1 0x371c56388f50372 0x4b42cd883900fa 0x151c52385370266)) (q (w 0x1dcc7578a5511e6 0x20e66b28ead11da 0x14e454984ad0021 0xc34744813300e6) (w 0x18f432082b9167a 0x3ab447687731202 0x14043a087450e5e 0x295620985471072))) (q (q (w 0x19c43368e8b1205 0x35941008a550c8e 0x1d143d288a70afe 0x23d475688ed0e5e) (w 0x295654389051072 0xc3c74e821911cd 0x1c1447d8ba301da 0x23b43d288a70afe)) (q (w 0x23cc54389051d5a 0x1d1427b88f514aa 0x20e66b288390e5e 0x295659e8e3104f9) (w 0x97c310823d0d66 0xba43af86090432 0x19a448188fb11ce 0x240432386630cbe)))) (q (q (q (w 0x2952611cead11da 0xba4359825f047a 0x188475688ed1202 0x19bc304875f0432) (w 0x359626185e494ab 0x3a0a6a4c23d1a91 0x3a2e3a588fb0cb6 0x20e474ec3251105)) (q (w 0x1b54590483991d6 0x3ac62418ae29d5f 0x30963108625184a 0x3ac63108eb10c49) (w 0x182433782191849 0xc944418a870ebe 0x3096475832311ce 0x3aa46128e8311f5))) (q (q (w 0x2a1c482874b1206 0x23dc47583251106 0x3a0241ccc231072 0x308c54389050e96) (w 0x239c41c8a5511f6 0x3aba41cc8eb0646 0x7747354c238fc2 0xba452a8c22984b)) (q (w 0x21c55f8a871202 0x23cc33a83251106 0x239c75688ed1072 0x240a52ac8eb0646) (w 0x2a1c4828a551d16 0x182410c8eb09cd7 0x21c52a8e6b0ebe 0x239c41c88f30cea))))) (q (q (q (q (w 0x23ac19283231106 0xd747184839950e 0x21c74e48838ebe 0x864475867b04ce) (w 0x3ab447688831016 0x15e42ed48e79202 0x1efc47c859b0982 0x18c447b83f717ce)) (q (w 0x1d9c10382031cfe 0x2a1c48287c311d6 0x229c41c88fd0ca2 0xdac39c873f0e8a) (w 0xae47448e21061e 0x3ab4476875f0476 0x295647388f30432 0x39ae3af80711d09))) (q (q (w 0x39ac12e82b514a9 0x23b4441880b0432 0x176a52ac9011d5a 0x18c447c859b0856) (w 0x23dc5f385411496 0x23d44538bfd0afe 0x3b408587390e8a 0x3884185805300ae)) (q (w 0x97452a8b3d048a 0x1d9c10382031cd6 0x202c10c875f11d6 0x240475688ed1106) (w 0x194454389050f86 0x239c479883911fa 0x3a7a453c8eb1d3a 0x240c33c82671cd6)))) (q (q (q (w 0x864441880b114e 0x229e75688ed1202 0x3a5a473c59b1d0d 0x28045e148a7914e) (w 0x23b66fa8c47167a 0x20643bc84fb0e4d 0x23d41ed8407105e 0x23bc00282050a22)) (q (w 0x185c66386a711fe 0x2a1c482874b0402 0x81c318862f0932 0x23ec32588eb0ece) (w 0x80c41c88fd114e 0x1de442586d0800b 0x1a9c47f88ef04d6 0x24143a58cc70d3a))) (q (q (w 0x18c43178499150e 0x192c4758767040e 0x20e447e88a711f6 0x1447b8e930406) (w 0x23ac54389050ece 0xba43398264800b 0x80e36486f48403 0x263a102c1bd1bbd)) (q (w 0x105c32042078db6 0x11f430f426b847e 0x1418d88e8880f 0x15ac5ae400591d6) (w 0x122c14f86c28933 0x20e62a48b888d4f 0x5840ae80870a95 0x229e36e8c2e9097))))))) (q (q (q (q (q (q (w 0x1b0a474c08702bd 0x1ec0b348eb8526 0x23ce096897291df 0x1c5247ac03307e1) (w 0x2a6247bc6b509ba 0x1ddc3dc48f986e6 0x11be1e5846e91f7 0x332a47ec48b1bd9)) (q (w 0x1f7470c48ff8a86 0x240e3ec8ea49203 0x23e2479c54711e5 0x15244be48f98fce) (w 0x25ce3ef8c70920b 0x34224bec64b17fd 0xbb4674498f8c96 0x2a1e3ad8cb294ab))) (q (q (w 0x38d24c1c7d91305 0xdac6e74b5d8ce6 0x2f0e3af8e309713 0x1f2a5f3c6731a91) (w 0x1df45e747cb8cba 0x2ffe3258cee979f 0x14fa379c6f319c1 0x11a4586453f8a8e)) (q (w 0x2a263ee8a88961b 0x324a5cdc0091735 0x1d545a24c478e52 0x2be63ab8af8968b) (w 0x2d0a638c75519cd 0x1dc46be4c938e36 0x30563948c149967 0x23b2663c0311a31)))) (q (q (q (w 0x1f846ae48ed8fc2 0x338639b8e5c9997 0x314a4c3c2d3130d 0x1d9471c4c538cb6) (w 0x33a61b58e7099cf 0x1e3a677c75d1a95 0x1d54696478f8ea6 0x18e63b986389a13)) (q (w 0x2cba141c76f0505 0x19cc7194b2f8fc2 0x34b63a58dae9a33 0x13ce27a845d09e5) (w 0x31c227ac0751735 0x3a46704b9b8af6 0x31c62bd8d0881d3 0x2a9a670c7cf1b91))) (q (q (w 0x1d745974aa78ee2 0x11540188d74965f 0x196433089d29a13 0x240078d609a93) (w 0x35460098d509a97 0x6725f9cbf31bf9 0x357628e86a78d4e 0x358607f80fb06b5)) (q (w 0x2b6a6bec0051be1 0x162c4574daf8fb6 0x373e241851c9b93 0x153a6f6c48111e9) (w 0x37c62fd85fd09c6 0x18146fac3fd0c59 0x34564eb8d149bfb 0x386635b83770a39))))) (q (q (q (q (w 0x142a718c7dd1c89 0x1b0a38cc7250e32 0x2408a4e3388fa 0x20fc2d54e35801e) (w 0x1a7c30945ab9032 0xf66392871b07b2 0x20fe3b885010a81 0x6d40db81d302fd)) (q (w 0x15ec59485089c73 0x1fbc40281009653 0x124c21a4805800a 0x372a72ec3f91606) (w 0x4140b04dcb821a 0xae412e4e6b825a 0x276432f89a49ce3 0x1b8c3214c6598ca))) (q (q (w 0x3a0637187be9cff 0x25124c4cae91311 0x1f3c4f64ae98256 0x71c4524e838f8a) (w 0x6fc42e485f90be 0x2e9242fc85f0376 0x2e963b786450d2a 0x131c4d18c9910d9)) (q (w 0x130c4d2486d8982 0xa1c3564e85898e 0x1c9438d86170c26 0x34009886a8d5b) (w 0x201238dc8790022 0x3a2608f8121024e 0x3a2e3b885b70a81 0x3a4e26e85890bf9)))) (q (q (q (w 0xa9615282a90df1 0x2e7a74bc3971761 0xa6c7364b9f8736 0x29840cb81990576) (w 0x15c29c4a618362 0x12c29c4e6d80a6 0x104c5d34e9d808e 0x134c0064ba78ee6)) (q (w 0x1af43cf44df89be 0x143f74e9f972a 0x1e00280068fdf 0x321a3f9c0050fe5) (w 0x143fe4c87800a 0x1fd600287f48ffb 0x20723fdc0050ff5 0x1440f481d800a))) (q (q (w 0x206e002881a903f 0x33c2137c00504dd 0x1419a4cf1800a 0x29b60028a6c866b) (w 0x173a002c0051bd1 0x2044324de98ab6 0x253c32589509d4b 0x269c261887c9d53)) (q (w 0x3400889449d5b 0x1c2a757c9cd0026 0x116a758c6b509b2 0x7245ec4eb38ffa) (w 0x2f9417c888e97b3 0x2ebc5db4eb58616 0x3ade53a8884976f 0x3ae62ad84ad1c99)))))) (q (q (q (q (q (w 0x28c42438d3f1a82 0x332c1b6875d19ba 0x224a75dcd3b113e 0x3274318840519e2) (w 0x824105831101da 0x22543a6823117fe 0x1ce43b087711112 0x226c32786051d76)) (q (w 0x227c66589031d6e 0x28c42b587dd113a 0xdb43ae8cdd0d36 0x3ae464b420b9132) (w 0x28c424387dd1a82 0x193e1b6875d19ba 0x82a3b0c4c11059 0xdb43be87dd0786))) (q (q (w 0x2ffe0f683bc8417 0x15ac6fb80ed0619 0x224c39c836d0eba 0x193c5188771112a) (w 0x168c5f688928c9f 0xe5c4408889024a 0x2df41884c9d8c9e 0x33c627c875d0e72)) (q (w 0x160456d85bb1c99 0x327444b889319e2 0x28c4243856b0fba 0xdb43ae8cdd0532) (w 0x280448088990e9a 0x393264ec89f0c9e 0x1dc456d855b0b8e 0x33c464e889499e3)))) (q (q (q (w 0x337451884870fba 0xc2264ec36d0eba 0x224c2b5836d062a 0x337414c8a310e9a) (w 0x240444c836d0eba 0x33c6327889f1402 0x2e475a8e7d0bc9 0x16446a587cf08ce)) (q (w 0x35fc5ef889703fa 0xc240dc874505f2 0x1f741e0830b19d2 0x28c4243856b0efa) (w 0x33c444a829f072a 0xa6464e87b10f66 0xdb43ae8cdd0526 0x240410588a1072e))) (q (q (w 0x82e44f864f1402 0x373a327c1bb16a9 0x1dfc2c847b18902 0x350244fc7a10a3a) (w 0x189c44c48a7914e 0x1d0c398869b0d3a 0x994013825e97bf 0x30e661c8bbc993b)) (q (w 0x33a614f829d0339 0x57a678cb310c85 0x29026bfc1331d3a 0x29060998e6d1d3a) (w 0x1dc64c808f0195 0x4a63f981289b9f 0x39f6138827706f9 0x1dcc11f841f0c81))))) (q (q (q (q (w 0x3ae606c88049d6b 0x179428584b5190d 0x20da643c3d707ba 0x27a75dc5a10b3a) (w 0x1f0c4b84ebd853e 0x1dc46ad4ebf8fa2 0xf5c7594ec1801a 0x142407d80f11d87)) (q (w 0xfe427c874b17fa 0xc40b34ec587fe 0x3b261f880291d8f 0x270272dc5751cb5) (w 0x90c3224ecb941a 0x279c174891e9d9b 0x187c47a86209d9f 0x23d634b869308c6))) (q (q (w 0x3b4633486631d9d 0x27aa769c5750a15 0x1a4c2b585750a3a 0x3b5e18d89549dab) (w 0x3b6643c82ed13cd 0x186276dc04b0845 0x19ac31f46198d3a 0x1a5412d8e2e9dbb)) (q (w 0x15c31e4e2f8d2e 0x1a5c34a8edf8c7e 0x3b8e5f8891e9dc3 0x166c6ad425784ae) (w 0x20dc41884089dcb 0x3b9e5fe88c28813 0x59c717852b1d99 0x1a54086830902ba)))) (q (q (q (w 0x14ae5f2869704f2 0x31fa717cee517d9 0x26ca63fc7290e72 0x1ed2766cc7f1c5e) (w 0x31fc7668d3d0a4e 0x4340ae8167022e 0x118c34a869917ca 0x3b8a766c46d08d2)) (q (w 0x275c3af86270432 0x1a5c34987c50e0a 0x268c1d583a31daa 0x1a643ae87a09dab) (w 0xfc476a4ee58d26 0x15142a389b31d5e 0x3b34236846908c6 0xe8c77289eb0752))) (q (q (w 0x1d547654ed58756 0x3b44d9857f1366 0x1ce43d2830d1186 0x42c77389b29d97) (w 0x37e44704ee781da 0x25546ad83970b36 0x27ac76a89c11d96 0x26cc1d183ab1dca)) (q (w 0x38bc12c8b749ab7 0x26cc7738309044a 0x27046ad87290ebe 0xea476682751daa) (w 0xeac1d18ee513d6 0x59c12c822496eb 0x3b3413a8ee70612 0x2dd41d58ee513d6)))))))))) (w 0x6adc3a90746 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(17,792726454290980997),(32,4353900032388126400519),(34,12027664488512367419431),(75,67),(89,8449478080004202143892),(100,4722803379867624931359),(113,1013428677843787923),(116,9445732883068228214939),(148,163424406791147737239764647940),(165,1843241),(167,1108005919353659542),(201,454914145604223049),(214,57429843203460139597349006),(256,8892371081156141301896),(257,8818120190115124674640),(258,4722803382616873754649),(259,9445818460806728720560),(261,1139516820744765464),(262,10773132750418941878276),(263,10773348927599370608644),(284,10847144912193109417990),(292,9298023808193663434908),(293,1031423832416747653),(299,129208254079143),(309,74357498236005667703169159),(310,1432179870104207390),(311,1751958533056086060),(320,4722929496600915353645),(321,76171551048213166906933438),(328,8744279165676485886020),(338,4722875446807511818279),(347,113260906135695),(388,103366241058964),(393,9445872482560035258516),(394,671100122327343189),(410,21270183520993843931090893664309051420),(413,9261364528668149719208),(416,98967321239592),(417,9076897086833086128283),(418,1153056759436763291),(423,810733703222796349),(445,1139539361270186141),(448,1135012671898681500),(451,9445818464106941358256),(453,106115690315806),(454,4722803382066983731231),(455,1053948428495978655),(481,9445872513900143747260),(483,9003056070092773687460),(484,1013430877135978650),(486,108311694327940),(487,109411205955716),(488,116008275722372),(489,124804368744580),(492,4169432590550513066057),(498,11953940561512800755716),(503,125358017413317),(504,112163609419908),(505,125357748953220),(506,125358017388676),(515,73753035317191154398240964),(516,2150187984958800258232302042628102),(517,12027736550504854511622),(519,1044962122311262409),(528,1035945575865450695),(529,963883583378350214),(530,1035941177416278150),(531,1139534415481462938),(536,140751515803838),(537,77380587593311188625367193),(546,62870636653085369849487496),(549,81919790997589),(550,1139516821349040288),(557,15053020595190753755202),(559,112709740839044),(562,113809252466820),(565,120406322233476),(567,218259904036963),(586,4353900032388126875727),(588,995403827329540178),(606,123314603042287727034376258),(612,2271892346101135253292025345753104),(623,8634089656273022886021),(633,1080987069898621072),(634,8523422693281852891271),(651,463922444504735766),(654,1153060608667254972),(661,334876899808348619438347784962636638109829),(668,999917878962077846),(671,70730610069669692843434119),(683,522469789684899860),(694,1080994217999442092),(713,138553499295900),(716,4722803382616874156063),(725,262472306053458110236139733022),(726,262472003637517751443241058334),(729,1139544861982818492),(734,77379554463060768935116959),(737,1139531116677685405),(745,77380144848956864553558185),(750,9003074085041173471396),(752,38689205319407381120262161),(771,1153060604975915181),(773,15436906723),(780,37783212016546201601605668),(785,1062977070777794724),(788,131401304367238),(794,1076488417469587590),(796,5071206587893929989214439466221718),(801,1071984270166769830),(807,4722803383716251164701),(809,4353940564784773193801),(819,4169401049959085973512),(851,594282856124500891624589729940),(853,13429734148748914294828),(854,901257829432703996034072281156),(864,1135039063399366828),(865,1080994217999302828),(866,1135039063399170220),(867,1135037413527748780),(871,1648379043718676558),(872,1648379043718479918),(873,1648378493358686254),(884,1080995317645164718),(886,37783433390990833471946812),(889,37480722203630075017445425),(898,54708616267050324733894729),(908,54432000286740),(909,981897982155816976),(913,4722929496600915443763),(944,153825244147689483557369369362417890902020),(963,74357940935341590908985522),(967,38690238400132502117711932),(978,9002880402216092672153),(980,972895731106570438),(984,1153060606586691772),(989,140753462083774),(990,1035914782559625239),(997,4612194980715517452305),(1015,1751936540138848260),(1016,4280081520999218257940),(1017,1769950938648330244),(1018,1787965337157812228),(1019,1153027620096827559),(1020,14352044320389790793794),(1021,1823994134176776196),(1022,1842008532686258180),(1023,7748447747163028619411),(1025,3350799),(1026,163423802254450952530827460612),(1027,3252501),(1028,3350805),(1029,1053948428160475305),(1030,3350817),(1032,3252517),(1034,3350821),(1035,3350823),(1036,14499618272979467206722),(1037,1783483730447679532),(1038,1819512527466643500),(1039,1842030525603495980),(1040,117268165960611931365933084),(1041,3350845),(1043,3350847),(1044,129202415255684),(1046,2150183033198643116711202311913476),(1048,3252551),(1049,14942340130748496445506),(1050,3187055),(1051,14610298737421724516418),(1052,8301940149613870915732),(1053,756685010740740136),(1054,1139545961830138078),(1055,999919528229519510),(1056,1026900988382969956),(1057,900800198816596040),(1060,80273342496852),(1061,67707741866079089696358548),(1062,864771401797632064),(1064,1134987379439861884),(1065,1080944183911415920),(1066,963850593599782998),(1071,711654512695975969),(1076,8781695141207319584934),(1077,657604719426961424),(1078,60453412261710755676299345),(1089,1031430430090764457),(1094,9076798003793396162710),(1095,684627416702812184),(1103,633901773675279406684966453404),(1107,76473634974205726409867453),(1112,869298644078583836),(1113,309519165997544756919897989124),(1128,1135039063399170237),(1129,711649014467035166),(1139,1004371442890670112),(1140,65289410611503914898604180),(1141,1080994217999302833),(1142,1085496166010232992),(1143,7969754636150751002757),(1144,80273342496822),(1145,1040449724912705683),(1146,1099007517265797320),(1147,77380587593332632860598448),(1148,1139543210634780829),(1149,1153056759436787835),(1150,138554573168781),(1151,1013428127148531847),(1152,139103590424749),(1153,139104396042430),(1154,8892371098750474723463),(1158,9076798003793396162695),(1159,1035908187637710950),(1173,810728206269186100),(1185,1031423831812808851),(1186,1008886589873487968),(1198,9335106469516872687776),(1209,1085491220020134095),(1210,9003042556542897651821),(1212,40546099102847311529354785999358230588),(1214,56631627399206),(1215,72846340934460285912645768),(1216,292185285143112390617531465766),(1217,1139543212245295261),(1218,70126147119326133318910085),(1219,77379812613877415105822880),(1220,2596457949340253378764818509955108),(1222,42540427911503349861769561325069213852),(1223,56631627014151),(1224,623994626029937016361509421204),(1225,7969898751338826875015),(1226,77380144857964065217847501),(1271,1376321),(1272,73753367372096930460377261),(1273,463924093772251215),(1274,131956831232054),(1275,131956697014313),(1276,846776247090651269),(1277,531476438915391510),(1278,6383316631413488566420),(1279,38690238436163497556090948),(1280,128655814025388),(1281,69823140833611887920095368),(1282,4722875449006065319953),(1283,140753462083795),(1284,837758051981418645),(1285,1153060609002873052),(1286,522468140149022740),(1287,999917878962176150),(1288,972895731106177177),(1289,1080950779504418839),(1290,689133764974657566),(1291,1139545961829621919),(1292,391859901523484703),(1293,135802303979668),(1294,8744567407048492089396),(1295,1067421288924741716),(1296,8302007698110253547656),(1297,7969862721992052097160),(1298,4353927054535982620742),(1299,1139544860908855484),(1300,7674552683927042113669),(1301,869283249036984350),(1302,7121159369465303056526),(1303,1139543211641372853),(1304,139102986444981),(1305,8302034753247350628512),(1306,436900846270685216),(1307,1139534415548293293),(1308,77380144839949116482355359),(1309,977365238222061640),(1310,4722875450107590475824),(1311,977365238222078024),(1312,67103352950436192794558599),(1313,4280113054992770301988),(1314,8597047484457519939624),(1315,8523368657784919367830),(1316,9076811512392851906713),(1317,50583239688212),(1318,8006751703237483102272),(1319,8006598580850152505374),(1320,1153060609204256956),(1321,6863004042621361627236),(1322,1085473625686139025),(1323,1013428127148458119),(1324,1139544861244620988),(1325,7121168378863580069916),(1326,106115691282516),(1327,9445818439364976648352),(1328,38884422116382780138394144179387285652),(1329,76473782561661419192287373),(1330,8006589573650897764380),(1331,9445872508951536042172),(1332,1153060608666992819),(1333,139104663273524),(1334,262470492037476332793191841836),(1335,132507191689388),(1336,5192923331761572853469157105606832),(1337,1098981675319402643),(1338,9445818439365111021737),(1339,968384434159108228),(1340,846776247359185044),(1341,9445818463007429492911),(1342,77380587593332633128796335),(1343,9445872513898734166197),(1344,1153027619291390105),(1345,8560185559446818193543),(1346,5903665252851260743816),(1347,9445872508951535780027),(1348,76473192036146037067686053),(1349,9445872513898734067869),(1350,633901773675270397285614624942),(1351,65287861030954679141466247),(1352,689132662241525788),(1353,8560262140434176327816),(1354,1053947328648847525),(1355,9445872513900143747292),(1356,9445872508949925167261),(1357,47834460618772),(1358,1080989265095893016),(1359,6641553030194527731764),(1360,725163659089313856),(1361,7895931627206777421888),(1362,8892375584755768656008),(1363,76473450475233196329312415),(1364,725165861937872960),(1365,725165861937872926),(1366,9445746396616225120464),(1367,9335052421375286984858),(1368,116011094679716),(1369,9445746394416664535193),(1370,1040442026653720711),(1371,9445872513899069612189),(1372,633896030576569881606447734944),(1373,9224371956933029240979),(1374,1080947482110205976),(1375,8560158544446727987336),(1376,9445818439365110866080),(1377,77380587593332631719485609),(1378,4353927054535982620710),(1379,7969862734086948462728),(1380,968358042658701342),(1381,77380144857947019029061768),(1382,8892235973167320187016),(1383,9445872482559699689625),(1384,537330964155319238861564067982),(1385,529901207450737286334504419344),(1386,7969898751338826875025),(1387,1080956276592681000),(1388,7969714102104837128325),(1389,1153060609338491102),(1390,415998331756530938785947517062),(1391,436896998113927190),(1392,5111771407403575510474127448834244),(1393,76171182140357687318487176),(1394,1139539361270243502),(1395,1053966022829768839),(1396,67705712652168438530211936),(1397,4722803382616404271121),(1398,968373436358566035),(1399,76473561146694288360972484),(1400,9335097462319832735908),(1401,76473634987712128721838227),(1402,1098977826827305021),(1403,4280131071041755308100),(1404,3984965149814021595204),(1405,76473634987712128990462130),(1406,4280059003001081602077),(1407,436895898602479645),(1408,8412616123095850721344),(1409,423386199433461815),(1410,1080989263283986486),(1411,4722875442960026640416),(1412,633898146676441616215547707565),(1413,9445818464106941382829),(1414,9298244508218461790415),(1415,16845750444),(1416,9445786930110839120029),(1417,4722875442960160522257),(1418,4280099539246220197961),(1419,810733700538114069),(1420,941322697374924832),(1421,8744333220418295857244),(1422,40546159957512829663725449209719783509),(1423,9445602264933595340957),(1424,5192920853161189796119410466226348),(1425,67102393593621030745907350),(1426,8412616116498780954676),(1427,1026930671908069430),(1428,38690238463189492897038413),(1429,125357748953253),(1430,81919790981188),(1431,9335160519312222462133),(1432,8634116660276118233255),(1433,7121298999746523037841),(1434,4612140928723895689241),(1435,9445818439363701498009),(1436,38690238436163497556090900),(1437,4538421519069932724292),(1438,1053948428361834670),(1439,1053946228801650845),(1440,7084401004151520624668),(1441,4722929496600915632188),(1442,4722929483406306213948),(1443,4169419070955336572998),(1444,990912328638914717),(1445,1013428677844287638),(1446,900799097895395409),(1447,66497856775238581375606917),(1448,9335097462319832473764),(1449,869299193499615293),(1450,4722803383716251172893),(1451,9076770979996205375583),(1452,9224480053219691053215),(1453,1004373092158111776),(1454,1085494515534733448),(1455,7121298999746992791697),(1456,1153060609338491070),(1457,702614874425565238),(1458,62870636653085369849487502),(1459,972895731106103391),(1460,8191210140627843006487),(1461,1108016365116547231),(1462,39881383643390443131807643919503704200),(1463,4722875442960161013833),(1464,9297861642867715055701),(1465,9298023808193998979227),(1466,71032398658587197550502041),(1467,72845455238512379174199438),(1468,391858252256043030),(1469,436896998315434013),(1470,671100122327326802),(1471,4722803383716720926749),(1472,564561111289186329257218555968),(1473,38690238463189494776242268),(1474,720660062951104521),(1475,113260906021007),(1476,8117436686676624883865),(1477,680108420758126662),(1478,623995531359238162279860240532),(1479,117658348609669),(1480,77379886400861957086511249),(1481,702608274738061333),(1482,633901773896676373164203933900),(1483,9445786914167584981137),(1484,633883637463353124092700229648),(1485,563007134804648013),(1486,99515734925349),(1487,8191286710067912761498),(1488,5213094309532466471032427897823368),(1489,562996688168656916),(1490,8523413684433733386406),(1491,8523409192380991725769),(1492,3837377677628094578708),(1493,70730462351588719609512084),(1494,869298644079460476),(1495,1053948428361777309),(1496,9445859000901164318879),(1497,454910297112084500),(1498,9003038032051945513128),(1499,77379886544978794094379165),(1500,1126035161672564847),(1501,5192920848324896149784143588851868),(1502,1376296),(1503,7969745628951496278151),(1504,12885426217),(1505,1031427681311695017),(1506,77380587521266241387438240),(1507,38689795678274732820078640),(1508,564555063856052548669203185684),(1509,77380144799408473029337248),(1510,7969898751339095335045),(1511,1130509071734243476),(1512,972865490711134341),(1513,846776246755106969),(1514,4169432575156343152648),(1515,9445786914167115210897),(1516,4722929486155689238557),(1517,1080989266169634856),(1518,1130537659506532500),(1519,485326600881513494463178973208),(1520,35667149065317487313469462),(1521,75564874335441879278280861),(1522,103366240837765),(1523,9076883578782177681577),(1524,103366240018453),(1525,1245225),(1526,51682885672982),(1527,16912449577),(1528,1925161),(1529,126457260343401),(1530,1572905),(1531,14362001449),(1532,105014636109975),(1533,8486367012868504215616),(1534,562997787881611284),(1535,77378373754336014173970577),(1536,4612208489316181753924),(1537,463918595878494230),(1538,463926292795432998),(1539,4612208482718910545949),(1540,1085496168560468145),(1541,1080943081043664937),(1542,9445804949457486725286),(1543,896273505820680200),(1544,124807187701924),(1545,8560329707622726180999),(1546,77380587620352029118341288),(1547,124806717800596),(1548,9445859000898815402159),(1549,77380144857962415681773744),(1550,1067447680156934276),(1551,1071984270166999206),(1552,1013428677844189334),(1553,5111763977949877277290087855816876),(1554,70729281737441757120159897),(1555,6494006103054195196039),(1556,85772108734599),(1557,123709488111775),(1558,9445746396616224669791),(1559,1139539361538744494),(1560,562996688168853533),(1561,1135011022027219100),(1562,9076870068535266418886),(1563,1474601),(1564,12080971928),(1565,1134992872366907446),(1566,9445840983753674440876),(1567,5192905996973433584918596347543654),(1568,138554572283969),(1569,131954817966121),(1570,1134993975838171159),(1571,77380587620358628872519861),(1572,77380587570812985120686244),(1573,77380329307384902554321055),(1574,307042983687519092713074475045),(1575,9298185943824139460677),(1576,125355601207437),(1577,563012082607079492),(1578,72846082639502610793832584),(1579,1474625),(1580,8486403092793753395252),(1581,9445818463007362384041),(1582,77380587615845131224563870),(1583,122407650373614628820762655),(1584,1080989266974941236),(1585,131956697014326),(1586,131956697792617),(1587,125357748199478),(1588,125357748199508),(1589,1135039062794535017),(1590,131956697014356),(1591,131956831232101),(1592,576529477485076557),(1593,15302295669),(1594,1026930678283706420),(1595,1135032463845720169),(1596,77380144826437215941165225),(1597,1153027619291521184),(1598,4169401060404647960601),(1599,135802303979653),(1600,633901773306308479369782558880),(1601,564567155771003225575670390932),(1602,38690238400132502117908516),(1603,1427405601338449762193682098986110782237999110),(1604,70729281746455554384191633),(1605,4722875442959556911136),(1606,6087948019062310453316),(1607,56826191711672146827321412),(1608,1080994217999442085),(1609,576529477954854972),(1610,9076766473646993752159),(1611,1153060609338359998),(1612,1053948428160475281),(1613,9261373529272213880982),(1614,1044931881915957381),(1615,8818120190114856042544),(1616,125359158239364),(1617,125359158239381),(1618,9224218816401206665373),(1619,4280059003001081405465),(1620,9003042531802678108308),(1621,522470889196527684),(1622,1153060607727689918),(1623,9445872510600199241915),(1624,139102650900639),(1625,77380587588827933520355534),(1626,77380587633871627382005948),(1627,972895731106570441),(1628,981897982156210240),(1629,3837377677628564643848),(1630,62871559003799854209179781),(1631,1139545960554700990),(1632,8744333213820420685904),(1633,8892199941621991858333),(1634,435807185773826451725500874887),(1635,77681453790995008613195909),(1636,38689795678274732685918287),(1637,9335137997463043432629),(1638,8117436686677362835496),(1639,4722929486155085381664),(1640,73753035317174659844440212),(1641,576529479565664348),(1642,7969961827575153287318),(1643,4722929496600915435549),(1644,1126030763626258622),(1645,63777849122883),(1646,1139544861982597308),(1647,307042983687519092713074475052),(1648,508960090515644448),(1649,1139543211775811774),(1650,1139542110049312935),(1651,47834460635158),(1652,8744747577974843482260),(1653,1004420927289032734),(1654,138547122937940),(1655,633901773896662859063968047278),(1656,589330189420618157237992784041),(1657,35667149065323536305479753),(1658,316948317206122673910615498784),(1659,869298644079050780),(1660,9445818460808339390640),(1661,4280131071041889673284),(1662,1153060608667033781),(1663,7969862721992052097172),(1664,990891432146198592),(1665,141295566585920),(1666,8781695141208057897161),(1667,1085494518957662409),(1668,70126110225834137407889544),(1669,122609975345182),(1670,122609975590942),(1671,108312969494662),(1672,309520072507491574996653285412),(1673,972865490711117959),(1674,1026940575633997924),(1675,134702322122836),(1676,5192923329041194579903115133526173),(1677,6087948021261535060036),(1678,138551351058529),(1679,522476387627212868),(1680,105561774104660),(1681,9445872511701120458959),(1682,1008928926910218396),(1683,9445872510601608528045),(1684,49872912988595657131204700),(1685,70730204196258027646017668),(1686,40878264035774078929452805408321667110),(1687,2271899778577775274351287710793772),(1688,8412697195593711370340),(1689,9445818460806795624557),(1690,4722929486155689402400),(1691,4722929496600915697724),(1692,9076883578784056942758),(1693,139104395632813),(1694,981902380337037398),(1695,9076883580433055883436),(1696,1139545961628442814),(1697,9445818460256838688944),(1698,77380144848956864486310063),(1699,9445818463007429755087),(1700,126459138875433),(1701,995384038536683655),(1702,9076798001593164415123),(1703,4990022473165680938117542937026706),(1704,8634058124478226407589),(1705,77380329338910100013023391),(1706,1004420927825969182),(1707,38690238422650500254662704),(1708,1085496166010273969),(1709,581900734357150262563943161943),(1710,5192923328738667914020240177209492),(1711,1130537659036631188),(1712,782403796863485137507091390469),(1713,130305551278212),(1714,4722803382615934238737),(1715,1134960438653132854),(1716,448172984459689775967219916868),(1717,37783101295547713162223684),(1718,869294244891959444),(1719,9445602259978812637200),(1720,8275540065096004141077500741042208),(1721,70125667467949770584162437),(1722,70126110225834137407783044),(1723,74357498236005667501834374),(1724,8560262142083443769477),(1725,77380476935390587122335950),(1726,247610980104290664207699984388),(1727,67103352950413652806238343),(1728,7969916788280344584325),(1729,8818075149170713075750),(1730,8523395679932774531204),(1731,9445859000902238060719),(1732,9445859000902237937823),(1733,38689463587328064641073184),(1734,436896998315253782),(1735,77380144848956865694474416),(1736,4612154448320548937801),(1737,67405584369311056089612424),(1738,596758434193027235692428992671),(1739,7933050321730756821124),(1740,454914145604149268),(1741,896273505820680260),(1742,4990042282019735149658621567631494),(1743,8892393620047616409769),(1744,4722803376019267125279),(1745,4280153591239049781284),(1746,85770296369245),(1747,120411020517574),(1748,10773389459995748507652),(1749,9076883578784056942790),(1750,454914145603756037),(1751,1139545961628704990),(1752,1076486768202145926),(1753,122608969900183),(1754,981886983952621719),(1755,77380144799411771631280288),(1756,515044718053547161499015979150),(1757,4722803383716251443229),(1758,9002857884217955819673),(1759,77379554490087314904653984),(1760,549707643026093256057979797638),(1761,77380144799411771564171424),(1762,12080971816),(1763,7969898762884168753285),(1764,9335065932722111774748),(1765,7969808679346279424133),(1766,37783101295547713162223652),(1767,4746561748331088942179590742327429),(1768,4381495704812335673011357753720976),(1769,8560329674634894049415),(1770,38689795678274732819873809),(1771,3837377677628094857224),(1772,77380144830940816776732848),(1773,7785431306752970793092),(1774,1130525566757953671),(1775,4722803382616873762847),(1776,633896029395852145253445492884),(1777,139104396026076),(1778,4722875442960026304529),(1779,972864940955279495),(1780,8265145769249180598430),(1781,7969754636151019479173),(1782,121509458256037),(1783,8855513613009849483408),(1784,633898146196781235403343790232),(1785,8227824370958781906973),(1786,35667370430758769427931209),(1787,50583374045204),(1788,423386199433338911),(1789,77380144799411771899830473),(1790,35667370430758769629257801),(1791,436895897662758932),(1792,436895897662758937),(1793,972885831676248197),(1794,1153054010657718447),(1795,77379443665485141428658326),(1796,76472860125378542650794137),(1797,9445872506202152755387),(1798,981888633220071579),(1799,4722803382616873754653),(1800,1013428677843796115),(1801,9445746396616225120416),(1802,7969898756287098986646),(1803,8301940149613870915734),(1804,9445872508950931742893),(1805,9445859000902037020887),(1806,968373436022988947),(1807,75564874335441879278264467),(1808,1031427680908943508),(1809,1153058959735447774),(1810,8892344075504718577824),(1811,119860593524820),(1812,77380144857966262831538351),(1813,8191327264457945718919),(1814,815235655193903188),(1816,1139540462862344349),(1817,1080994217999343788),(1818,98966516703367),(1819,69218973103236599478550661),(1820,4503234731298638596562915014361230),(1821,1031423831812767891),(1822,1071984270166999238),(1823,8043649699386536173714),(1824,1085495069048881318),(1825,7969898756286629200020),(1826,9445872506202152771741),(1827,887308094182588581),(1828,9334917296341484306460),(1829,38690238436157449772236860),(1830,981897982155882520),(1831,9076770979996205965462),(1832,4503234731599910820776388678795406),(1833,8191142586633432514702),(1834,6235715653377287422097),(1835,4612194978517769330720),(1836,4722803383716721205279),(1837,4612122919273994133535),(1838,31435281426298587939528712),(1839,9076798002144061571207),(1840,1139534414944387231),(1841,8634089656273023344775),(1842,74356907868128918665224327),(1843,8560081976655523029127),(1844,131956831232073),(1845,7969961813278951940243),(1846,999917878961823879),(1847,633901773896676369865131942062),(1848,8818336396986193051784),(1849,436900847075991584),(1850,4722803383715445858321),(1851,67707741825542844557983889),(1852,131957436235919),(1853,463918596079820822),(1854,864795044384989340),(1855,1044962120431952038),(1856,9224480049371601682607),(1857,138554572284001),(1858,1080973868241920017),(1859,563003286044246048),(1860,215421516141055859897210675204),(1861,1013428127752831126),(1862,562997787881611289),(1863,75566940595959759276490774),(1864,74357719556396108056346774),(1865,77380144799411770892746909),(1866,1098994319703179412),(1867,9445859000901164343455),(1868,38690238350575859155574801),(1869,42540427933790804778689814218281549996),(1870,999917878961578119),(1871,633901773896676373163666931885),(1872,9335097462319832539309),(1873,9445602264933595340953),(1874,761192458859495440),(1875,4612208489316315996180),(1876,126459138875446),(1877,1153058959064285374),(1878,9298059812248247607377),(1879,1008926177124515936),(1880,77380587593335931865243849),(1881,262470492037476332790507159556),(1882,8560329705974398263431),(1883,633898145016045481901508853784),(1884,163423802254450953630540414980),(1885,119687567288493311217205314),(1886,1067465272343003277),(1887,138551351058545),(1888,77379443791607924314964101),(1889,17614096571487847391846150224063021060),(1890,20771337597365468860754538394114605085),(1891,7969880736940317278341),(1892,7969912284130894413977),(1894,77379923271827157157093509),(1895,1058452027183333416),(1896,1058452027183276105),(1897,4612208489316181753876),(1899,1925173),(1900,1058452027183333392),(1901,963883583378350217),(1902,74357830308926942525276326),(1903,9076870068535266394247),(1904,1108014716520554631),(1905,1925288),(1906,1153060608599883957),(1907,8670784950298683088983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2042006,get4 s2042006 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2042006 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58418680e71051 0x356c3af8ee71a26 0xeac77289eb1d9a 0x39e1d483a316ea) (w 0x4cc0b280711dc5 0x39c69e8e6b1052 0x11a42318ecd16ea 0xe8c1d583a908da)) (q (w 0xe8e76b893a81cf 0x3740b340e781ce 0x19647674b7582ca 0xc944aa4d5b8ca2) (w 0x11b40738e2f9c9a 0x27aa073c46308d2 0x15dc3cf85e50f8a 0x1a644618591038e))) (q (q (w 0x118c2348eaf0d26 0x292a765c9b308da 0x4cc4144ecd87aa 0x29b2767cb7502ca) (w 0x1a746ea4ed58d4a 0x1f8c6ea8eae9dd3 0x11a4173871b0586 0x1f0c6ad846308da)) (q (w 0x3b8c17489e70d3a 0x3abc2638eca9ab7 0x3b2e236846908c6 0x23840928bed1365) (w 0x27044aa8ecb0b7e 0x1ce43b8859b0f4a 0x356c3db87bb0e52 0x11b423482e70e36)))) (q (q (q (w 0x3b8c17489e708c6 0x24ec34c869501ce 0x1f747724d5b9dae 0x3b2e13c89eb175a) (w 0x24ec7658d5b1c5d 0x11b423484631dae 0x19ec01883f09ab7 0x86418786210c4e)) (q (w 0x3bae34b869308c6 0x3bac776c31b1275 0x1edc394873912aa 0x3bae34c869513ae) (w 0x176c777c5751365 0x11b423184691d5e 0x5fc6de8eec9de3 0x6c40da80b5001e))) (q (q (w 0x11b4234827b04f2 0x20a463f8eec9b7b 0x1ce46de812b025e 0x168c3df88e10e52) (w 0x1a543e18ef10b36 0x1f8c75784c70d32 0x11b4234871b1dd6 0x26147674c7f88c6)) (q (w 0x268c33d80870a8e 0x172c47081bf19c2 0x1a643b887bf0b36 0x31fc4aa49858d2a) (w 0x3abc4eb89851382 0x11a438d8eeb0fc6 0x17924c2c46308da 0x261472681cb1dde))))) (q (q (q (q (w 0x1f8c75784f1098e 0x1f0c77583b1076a 0x11b423482e70e36 0x3b8c17489e708c6) (w 0xe8a38dcd5b01ce 0x1eda38dc71b1d96 0x130c76c49858ede 0x21b64d1827b10da)) (q (w 0x118c234846d1c5d 0x356e68289a298ff 0x27ac13c8bad1dc9 0x1884723861e9b7b) (w 0x1a5434b8c1e9c5f 0x350260fc71b13be 0x48428c4ed98ede 0x1efc3f185ce9dcb))) (q (q (w 0x1a640cf876f0f6e 0x3bae23684690d2a 0x2da428d4eef8a22 0x26cc58184f90b36) (w 0xfdc12182e7170e 0x9e431f863d1dc2 0x1d9c77788e103ba 0x255434a84690d2e)) (q (w 0x31fc073871b13be 0x414086882896d3 0x1540288e389dc3 0x4ac0b04e39801e) (w 0x52c5de4eef820a 0x371c77783ce9de3 0x104c5b489c09ddf 0x1c6c4ef8c1f0c76)))) (q (q (q (w 0x2d456881648c77 0x4c412182e704aa 0x9e460f863b0846 0x31fc0ee80e708d2) (w 0x42c082817e8c77 0x6d405a80c102ba 0x11a413d82790362 0x31fc0ee80e708da)) (q (w 0x2f4473583ce8183 0x77409880c10a4a 0x110c77740c198fe 0x11a431d80c10846) (w 0x3061d18c7f03ba 0x1c6c4ef80e71dd5 0x17ea060c0c111c2 0xdac1d88db30b2e))) (q (q (w 0xf3c2958bd106da 0x118c2a281f71cd6 0x3043b9841308da 0x3b5c49d871b13be) (w 0x4140ae444398fe 0xbbc1e781f3025a 0x19ac313866f0442 0xf6c4eb875f11ea)) (q (w 0x10d4217805b07aa 0x9d422189cd10da 0xfdc34b869304f2 0x3b4463f8ed71276) (w 0x277c06084131346 0x2382060c9b30e36 0x2c0c50c859b1c72 0x39c236827b12aa)))))) (q (q (q (q (q (w 0x107c4e083f718fe 0x26cc38d89df0182 0x39e1ed89d68183 0x1dbc32282570c79) (w 0x1c6c4ef86970d2a 0x14c5df40c18182 0x110e18f895484af 0x1882295c3f7168d)) (q (w 0x9ec13c89d714a6 0x25b231dc6970d26 0x24ea060c0c1063e 0x3044aa471b864e) (w 0x21b62b585088183 0x18ea47ac44312d9 0x185231dc9d70ebe 0x386a568c2850516))) (q (q (w 0x2c0e34a86990ee2 0x26025b4ce5f1b39 0x49c5f0498187fa 0x40c4144bbf880a) (w 0x834408881a97c3 0x1de42b7878c9037 0x36ce0988538983f 0x386e39487390615)) (q (w 0xe8271cc0571cc9 0x15c2124e658712 0x3b5e3668a6c9da3 0x372c414806d1d9d) (w 0x230a767c1f31cd6 0x2f446c24eeb86d6 0x5925e8c1df0262 0x1442124eef80da)))) (q (q (q (w 0x3bd631d891e9de7 0x184a77bc5750e09 0x25f2309c6171b52 0x27ea119c233080a) (w 0x15543c6497d823e 0x4fc6fb49fb8ef2 0x4743fe413f97da 0x47c5f641198232)) (q (w 0x18141ed8c52823b 0x194468289de9b53 0x3be634b86950c8e 0x179277dc3d51535) (w 0x13e459445738ae6 0x3b9e7738c7e9653 0x39163f4858b1c89 0x5840b280711dc1))) (q (q (w 0x3b1428d4efd98fe 0x262c3448bed0b4e 0x26cc2bf84f90eca 0x49476585491346) (w 0x230c4aa8a8111c2 0x3043f183c106d6 0x30b277fcc7f03ee 0x11b42318bed0b2e)) (q (w 0xf041b587891366 0x3bfc63f81f70182 0x255454088e1024a 0x30447a8ecb0fc6) (w 0x30b61d189cd18fe 0x270458187e311e9 0x3bd24e6c9cd185a 0x2c0e32386690cbe))))) (q (q (q (q (w 0x212a616c4c310f1 0x1f9c4f54ef58216 0x42c08b884a9dff 0x7242f24f0197da) (w 0x97433982449e07 0x16844594f0584ce 0x146428d87791d8a 0x279c3c887971186)) (q (w 0x1f841a4836b022e 0x77454083b71096 0x3044c58689072e 0x14243e287650a22) (w 0x17444d9857509f2 0x2734765874b18fe 0x36360928d8c8a33 0x142400f851911c2))) (q (q (w 0x26cc27c85751bee 0x1d2c7738bf1123e 0x273449d88f51d96 0x8dc5df451992aa) (w 0x255418d851897e3 0x71c77583b68a33 0x3b2e4e680c10372 0x26cc38885751dfd)) (q (w 0x178c25984c713ce 0x1a4c34a8ecb0bbe 0x2382765c9cd0182 0x1dc43df85cb0376) (w 0xdac4d988c316aa 0x3b2c43c81f3076e 0x273406086950d32 0x3b2e63f85191382)))) (q (q (q (w 0x36f63e087c51b79 0x390a765c9cd1d96 0x3b2c47a4e438a8e 0x20a40be8e1c9d97) (w 0x1cc03e81dd03d2 0x11b413d816302c2 0x2d52773cc7f0a8e 0x42c4d988c3038e)) (q (w 0x151c76788791dce 0x2732767cc7f139a 0x36645294dbd9b7a 0x564461825d0aee) (w 0x9ec13c80ed0216 0x294e4e68c7f0182 0x6e40f48b551185 0x10da775c9cd18fe))) (q (q (w 0x20a4261894301ce 0x1ec040807110f2 0x39e4e68c7f00b6 0x2d5461381c710f1) (w 0x3b8452988c30142 0x39c0ae810d0216 0x9d476789a31dfa 0x14644e080c108c6)) (q (w 0x31fc4e689b31dd6 0xe9c3da4ecf9b7a 0x85c0b383090a4e 0x3b84414877100f6) (w 0x3bac7678133025a 0x3b2c6de8ee31366 0x270463f86950d32 0x385247ac8f50a32))))))) (q (q (q (q (q (q (w 0x23d41d14ecb8a8e 0x3b3e1ed8c8e91eb 0x2f82521c3db1485 0x17925f0cc7f0212) (w 0x31fc0dc81f3185a 0x1a6466c4c2d939a 0x166c28c89c10d2a 0x3bae1ce869991ea)) (q (w 0x268c073815d03a6 0x9ec13c810b1c86 0x3b8c28c89c118fe 0x3c1e2b585e49dff) (w 0x3bae13d82791dd5 0x1c6a784c54711d1 0x114277fc96d1dfe 0x321c4d18547082a))) (q (q (w 0x292c01b807107aa 0x262c34480ed1dc2 0x1d3c28c89c118fe 0x21143564f0b939a) (w 0xf6c0c987f91ad2 0x19e447089d70b3e 0x279c43c870f1caa 0x268c25d84c10986)) (q (w 0x12cc2498f0b1c86 0x1a4c34486950bca 0x270463f80c11316 0x1f4c77188f50a32) (w 0x230c2bb896d0392 0x25b438d89cd1dfe 0x39e073815c8d5b 0x7a476589a30216)))) (q (q (q (w 0x14644e08ee30d5a 0x217a38dc3a318fe 0x321c0278c27035e 0x3b2c77e89a314a6) (w 0x2704060898b0d12 0x3b8c47a859b0a32 0x230c2bb80ed1496 0x1ab46de89cd0e9e)) (q (w 0x4340508ee1006e 0x4140bf827508c6 0x1c6c236827b18fe 0x2840ab8a0e8143) (w 0x31fc076850b09ee 0x23d42cd85191382 0x230c4e6874f0aee 0x30b407340a18e36))) (q (q (w 0x36f40508ee71346 0x31fc35685191382 0x1c6c46185771dc6 0x26cc4aa8eed139a) (w 0x36d45f081988143 0x3b041d683a704f6 0x4cc09688290b36 0x3bac236846308d2)) (q (w 0x270405081310d32 0x39e47a8c7f0a32 0x12cc26380d310f1 0x39c46181bb0bca) (w 0x15d42c78ee300f6 0x9e405c85d10182 0x279c34c83ad0f82 0x3b043ee89eb0fc2))))) (q (q (q (q (w 0x4cc09688290b36 0x2384236846308d2 0x4c477589cd11ea 0x14644e08c7f0142) (w 0x3fc3fa40a19366 0x279c3f0870c81cf 0x1a4c34a866504eb 0x9ee05086470182)) (q (w 0x27342e88ef518fd 0x9ec48f81e90746 0x11b6221896d18fe 0x1a5431d865b04e9) (w 0x28432380c10d26 0x110c4b6827b123e 0x230c57f893a84f7 0x11b413d89cd09f2))) (q (q (w 0x1c3c4f3427b9382 0x21c4d184ed0cc6 0x356c4ef446d8102 0x1a5c34a86590cd2) (w 0x9d228cc0a10c8e 0x30434986951df2 0xe8a13ac0a10c8e 0x9ec13a89a31606)) (q (w 0x9d6050844312da 0x9145bc83f71c79 0x1a54132805312aa 0x191c060869704f2) (w 0x13e413a81170142 0x1a54771846d1dc6 0x304349846908c6 0x191c4e685d118fe)))) (q (q (q (w 0x197c4d1427b8142 0x91410d8d0513ae 0x20a403d8c9d04ce 0x1464099812d123e) (w 0x1a5413a827b1382 0x31fc060869704f2 0x2864d980a10c8e 0x30624d84930df1)) (q (w 0x145413ac0431d71 0x25c27c876517da 0x9ee204851a84f3 0x146a1d1c7db192d) (w 0x110e08c87fd080a 0x118e63886a30df5 0x34da234c7d112ad 0x3922236c74f0ade))) (q (q (w 0x162465c451986da 0x22c4184463b8b06 0x185c07680f50412 0xf141e5895b0a1a) (w 0x162c6f88d5c8797 0x2ef2344c1f10fd2 0x1f8c4a646938662 0x1a5e37a89e48d2b)) (q (w 0x1a660eb81f111b5 0x276a101c2030f7d 0x1ab645e89c70d12 0xcd238dca3112b1) (w 0x1f0c37d82c70502 0x21e623885e49053 0x272344c3730d11 0x153c26584e5001a)))))) (q (q (q (q (q (w 0x17ec14f86bb0efe 0x1d6c3d185fd033a 0x1fa42c58e4506e6 0x289a2a7c0a103e2) (w 0x230e3ad88b186e6 0x152433884e3089d 0x1a7475f86f491c3 0x82c45148f58f12)) (q (w 0xdac641491f910e 0x16c4726493b8216 0xf741fc8eb292ab 0xdb43f483c092db) (w 0x23943f18a809317 0x37824d1c1f71316 0x42c5c4836b0d2a 0x2841cf88ad1552))) (q (q (w 0x8bc5364695924a 0x7a449d422f8806 0x24ec51888c69277 0x230e46188aa9367) (w 0x247a4e0c93f126a 0x15dc61b89411366 0x1a4c2b585751367 0x52c4f78323129a)) (q (w 0x25024e6cdf70c1a 0x275e2ba856b0e36 0x52c4f78323129a 0x277c4e0892693bf) (w 0x25342b585750aee 0x27060a589ef0646 0x3aca4e6cdf7139a 0x277e07d85710afa)))) (q (q (q (w 0x17ec25984371499 0x2ada4f3c9650bfa 0x1df44a688ad0fb6 0x1a44347872693d7) (w 0x2c0e2a489a694a7 0x189a5bcc1f71315 0x6ec0944be18d7a 0x36404b8b5501f6)) (q (w 0x1b543048e3c984f 0x1d6c5134c2d8cd6 0x22b41b9894098e3 0x321e6e4896498ff) (w 0x24f459288e1126d 0x2532470c3d51266 0x30bc6384d378296 0x3b12638c0a11146))) (q (q (w 0x347c4ef4d5b8ef2 0x24e26b4c3db0326 0xfe46b44d019a02 0xc8c69b4d6989f2) (w 0x259c505896e9b7b 0x17346984a0b92e2 0x6640d882fb0b0a 0xef46ac816b068e)) (q (w 0x23744b3877d06e6 0x34c605089d9117a 0x9e24e0c3291381 0x1424739801f0392) (w 0x1a4c13cc4f90e9e 0x145400f82749b93 0x1d943a78bed0a12 0x255a13ac09709f2))))) (q (q (q (q (w 0x30dc4a7836d0786 0x340c5fa89590efa 0x14540218c269c8b 0x309e27c876517da) (w 0x309c3e287cf1c89 0x27046e4832304ea 0x36f43498329139a 0x37260e081289383)) (q (w 0x26ca722cbad0611 0x305459749b38ad6 0x30dc4ac836d12ae 0x18340508d0317ea) (w 0x309e61382749c93 0x1a4c4d98e490f9e 0x27344e0860d1b7a 0x26ce19189ef0652))) (q (q (w 0x26cc2ba87c5184d 0x36f419489cd0646 0xffc4b649b38d26 0x48c00249c187ae) (w 0xf5c4e0845b0a36 0x36da4e6c0f309f2 0x169c4e64db78a92 0x77c4524e498b52)) (q (w 0x21fc2a788989d67 0x3b8623b86fa9d83 0x304724882d08e2 0x116a771c5a701fe) (w 0x259225ec4bd1dc2 0x225a770c7dd0fb6 0x1b544c24ec19d82 0x182436a8edc9dcf)))) (q (q (q (w 0x1c6c4924edd8ede 0x225c6f888a09dd7 0x259451889329be3 0x1f9449e4eed93a2) (w 0x1cec30f4ef99266 0x277e07889de9dfb 0xe2c1b681dd0899 0x24945fa8889119a)) (q (w 0x1a4c69b85a312b2 0x36ba226c3291366 0x3bfe572876f0dc6 0x25a2785c66b0c3d) (w 0x1d745188a591dfe 0x3b7449e4eff8142 0xeea786c935126e 0x3c3e05081f71756))) (q (q (w 0x3c2a788c6bd0445 0x2845004f0b8c12 0x9f6050827c9403 0xe3a55cc0a11571) (w 0x284544438f8142 0x2c860508b209513 0x2cfa1bdc0a106f5 0x2845704b3f8142)) (q (w 0x2cf60508b3c95c3 0x25725d7c0a1175d 0x28451c495d8142 0x2a560508a949473) (w 0x2b92617c0a1185d 0x2846254ae58142 0x2e460508b909897 0x3202006c0a10019)))))))) (q (q (q (q (q (q (q (w 0x2845cb4c818142 0x2a360508a8c972f 0x4264cc0a11931 0x28400940118142) (w 0x2b9e0508ae68027 0x33ba553c0a1154d 0x28469f4cef8142 0x2eae0508baa9a7f)) (q (w 0x3652597c0a1165d 0x2845eb4d958142 0x35660508d5897af 0x332a476c0a111d9) (w 0x2846044ccb8142 0x34ae0508d2a9813 0x322229fc0a10a7d 0x2846f04c898142))) (q (q (w 0x2c460508b109bc3 0x202a737c0a11cdd 0x28468c480b8142 0x398e0508e629a33) (w 0x298226fc0a109bd 0x2846124a618142 0x35460508d50984b 0x2eda611c0a11845)) (q (w 0x2846784bb78142 0x373e0508dce99e3 0x229a598c0a11661 0x36dc49e40a18142) (w 0x72443c845a914f 0x7c04b88050ffa 0x36de191844c90f3 0x334a789c2470f12)))) (q (q (q (w 0x255a78ac9e90f8a 0x1f8449e4f1791da 0x2fd41c583bb1e2e 0x61441483490b46) (w 0x11dc2f287970372 0x91c4d9832908e2 0x1d3c3e283230a0e 0xa2405180bc9e33)) (q (w 0x28e1ad82690502 0x1aaa05ec287041d 0x1aaa107c2cf0502 0x93411c8269054a) (w 0x28c3cb80bd041e 0x10b43bd85e503a2 0x36c28d87270856 0x13e43fe80d901e2))) (q (q (w 0x7c41685a30652 0x208c40b88151006 0x3aec237845b101a 0x3c5478c8833108e) (w 0x1d94191844d0f8a 0x16743a78f130a0e 0x1a4c04b89b30b42 0x1f844ab40a3848e)) (q (w 0x21940f98160817b 0x45c2618bf51112 0xffc030851b086a 0x20b4214854b0146) (w 0xc8c2268f151e32 0x13e42888507003e 0x1a4c04b87650e9e 0x16842e880ed1e26))))) (q (q (q (q (w 0x28e12389b30b3a 0x36dc107c74f1801 0x28e12384f90146 0x4a604b80d90251) (w 0x2142051c0a31a6d 0xacc59e42398256 0x1f8c0fb8f0f077e 0xbcc3af8af484d3)) (q (w 0x24e452989d50f2a 0x28a143c68b0d22 0xd6435540a38646 0x199c38f878d0f22) (w 0xff403088450082 0x20b43fc87fd1806 0x6143cb406188b6 0x18423884770bca))) (q (q (w 0x16742d0809701e2 0x7c2ba82471366 0x1d3c3e284f9041e 0x36408040618eca) (w 0x116c41688091806 0x2fd2144c01f012e 0x20a40dc8c371e2e 0xa2423884770bca)) (q (w 0x1f14107828700c2 0x13e4191844d0aea 0xca434987650e9e 0x16742d080a301da) (w 0x2532030c2471366 0x1846de40a38646 0x225c0f2888080c3 0x7dc45d42879456)))) (q (q (q (w 0x9a43dd428983d2 0x300a216cbab059f 0x59c0ae8a4d022e 0x16c21a8a4c889b) (w 0x37da237c15d02c2 0x42c45647958aea 0x15ac34a88889007 0x1d3c27c850b17fa)) (q (w 0x2f0412383290d26 0x2c42030c0610f2a 0x3449546958fc6 0x36dc19180609013) (w 0x1d7c3d24061848e 0xb3616686fa8f4b 0x18612389ef00c1 0xb1616382c50991))) (q (q (w 0x232c43181dd1ced 0x8241848887124e 0xfc01c824d0176 0xc244924039822e) (w 0x146c01e824d0412 0x179411682c50072 0xd640c2818714da 0x3b404b85110692)) (q (w 0x2f41df40398ba2 0x17940dc8bf50716 0xfc15582c3058a 0x1b3c22d882704da) (w 0x8b404b8833109e 0xe2c59e83b6807f 0x17940dc89251282 0xf412682c3058a)))))) (q (q (q (q (q (w 0xa8c116803f0a36 0x1844354869d14da 0x335c04b80390f2e 0x167475d87f50466) (w 0x1d9404b85a30b42 0x32145ce87968073 0x34da01fc69d007b 0x26cc34983290072)) (q (w 0x2e6c07d80f1048e 0x13e428480610326 0x2a7c45340398e9e 0x253205dc887164a) (w 0x91c01c87c51de2 0x61e568835a8073 0xe2c05ec0bd0f75 0x2b14364859b17ea))) (q (q (w 0x1e5c354869d045e 0x1814393877b030e 0x36406d851b0812 0x201c41181010006) (w 0xf6c1f08ebb08b6 0x16743e2820f07c6 0x1d3c27c85a30b42 0x1a4c04b83290eca)) (q (w 0xe403082471366 0x1d3c27c850b1a6e 0x259449d88ba8007 0x208201cc8971266) (w 0x1fac05d40db84de 0xdac1dd40bb924e 0x15fc7788038830f 0x1834001856b0aea)))) (q (q (q (w 0x18412386930652 0x1f7c6f8400392a6 0x27bc00140399142 0x325a001c323048e) (w 0x2fd41c5836d182a 0x91c2d18959124a 0x1f745fa422d8b36 0x26cc194822d12b2)) (q (w 0xc030860d048e 0xe191814b129a 0x2332030c9df0a19 0x33a4361422d83a6) (w 0x28bc117c7a70916 0x135c3614233833a 0x28dc2fb879f09c6 0x9363ae87db0efa))) (q (q (w 0x9be006801311e1 0x672162c01310a1 0x1d74119422f845e 0x74c119c3790efa) (w 0xe6c572435b8216 0x11f45ca86ff0f76 0x1e7c52c81df0bfa 0x10263be875d0fb6)) (q (w 0x116a264c0031779 0x336c07783e10886 0x13e46d6850b0a12 0x257a221c7650e9e) (w 0x179425987e1089e 0x1cec3da46118f82 0x19cc36a8e3d0c22 0x18464a889570ede))))) (q (q (q (q (w 0x267c43b808508a1 0x251c33a844e8d27 0x179425984c70d26 0x50e0a186110f9e) (w 0x37343cb82850419 0xfdc0a142858d3a 0xf8422d81190a36 0x64c284844307aa)) (q (w 0x13e41e58dad0a16 0x16842cd87650e9e 0x153426488890b3a 0x2cf208cc5110ba2) (w 0x1eec75b81438dba 0x204414288a10fc2 0x83c1f183e1106e 0x228c44083970f8a))) (q (q (w 0xc9417e874f1116 0x16842ce8119012e 0x4662cd800309f2 0x61a1e5cb3d0775) (w 0x110e0ec87e3072e 0x1f8c1c58699030d 0x3d4456894d1282 0x61e3a784f90a16)) (q (w 0x18461dd82d31759 0x35b2349c7c31705 0x61c44446cf8412 0xd7440541878232) (w 0x1f8c1df83bb102f 0x220444b8287072e 0x110c46348219116 0x273a221c8e513a2)))) (q (q (q (w 0x25c2413c7e30fc2 0xc9441044438886 0x4662648119030e 0x3ec07884050fe9) (w 0x2e6c28588370a36 0x61e3b2874f09f2 0x3932414c125012e 0x2c343da83870f06)) (q (w 0x226c3b786730daa 0x23b40f8887f1052 0x2224451860d05d2 0xf2414c4c90fc6) (w 0x1f0c34e8df701da 0x228c44b88291142 0x297a01ec74f1116 0x22b2414c36b03e2))) (q (q (w 0x209c4ab8829194e 0x211e3a784f9129a 0x3d464286cf1159 0x2c143e18df701da) (w 0x183442386eb12b2 0xc944a084c9007a 0x16a42d1859b007a 0x146a01ec1190b4e)) (q (w 0xc043cb411987ee 0x211e6e6869d0d9f 0xa1243bc7e11581 0x1a5449948a79022) (w 0x142c07c8b171196 0x24ee3a784f91112 0x3a4c36d85831c99 0xe644b88a10072))))))) (q (q (q (q (q (q (w 0x221c4d9c31b1111 0x2b1607c89249583 0xf456083250a16 0x23b201ec74f09f2) (w 0x144c0c388ad03d2 0x1b543648951144a 0x20441428957017a 0x83c1f183e11d76)) (q (w 0x13e41c589590f8a 0x25c2cd87650e9e 0x168401e800305fa 0x229c49040bd8b3a) (w 0xf8c1f088ed1d76 0x23243e2820f03ba 0xc3a784f91246 0x207a0c3c2fd012e))) (q (q (w 0x1e4415186a90ef6 0xc241a48b3d0f2e 0x4ac0978853042e 0x144e47181dd1096) (w 0x8ac5908d8311bd 0x19f45668abf1846 0xba454088d5010e 0xf8422d85130fc2)) (q (w 0x14443e2820f1dee 0x18343b2874f09f2 0x27b2289c5d1012e 0x144c4728d03166e) (w 0x1fd45df89e28a27 0x974078822b047a 0x391418482d319ee 0x4ac0978851042e)))) (q (q (q (w 0x269c0ee80871096 0x3aec408828511ca 0x64c28483e307c2 0x144407685130f9e) (w 0x25c3b2874f09f2 0x16742d085d105fa 0xf40018187017a 0x1f8c16740bd9bee)) (q (w 0x273a0c3c9171756 0xe5c167451391da 0x209c28988ed11c6 0xfa167c13d050e) (w 0x1f8c308403f8f86 0x23944e889a3072e 0xa1c0c382cf007e 0x205c75142cf827a))) (q (q (w 0x184647183971502 0x13e405e8b7d059d 0xf42cd80030e9e 0x1f844238920817b) (w 0x1f1407e88a91622 0x1d3c49188c9120e 0xc6c4ab42cf8006 0x205e3f0893d0d53)) (q (w 0x238c07e8b111189 0xc6c1c5481f927a 0x22940f483bf108f 0x2a0446588a781fa) (w 0x166c40b881f05d2 0x37343678284902f 0xc6c4ac42858d3a 0x2044142893f1347))))) (q (q (q (q (w 0x14241f183e11d76 0x13e416788170f9e 0x25c2cd80030e9e 0xb3e6fb80bd007a) (w 0x1f8c07e8b111151 0x205e4648917120e 0x236c41c819311a9 0x209c40f82e91502)) (q (w 0x2bd6076813d050e 0x27ec2d584931991 0x269a4fdc7c30d3a 0x27ec586c9d11072) (w 0x1d3c0c9850907c2 0x13e440b8af5012e 0xa1c05e859b0006 0x3b401e813d059e))) (q (q (w 0x232c59b893c817b 0x13e405e850a850f 0x49c28d40bd8e9e 0x3c422987f507ee) (w 0x74c2f288af0966 0x21c04b84f90372 0xb3e3b280031216 0x139c16b8b3f013d)) (q (w 0xc24133829b09b2 0xfdc10b803508a6 0x4ac097851b109a 0x2504167884b022e) (w 0x174446784f90a22 0x19f43b2808701da 0x2502167c0031216 0x27ee49388178636)))) (q (q (q (w 0x2044142896f059e 0xf8c1f08b011d76 0x3474107879507aa 0x25c306874f09f2) (w 0xa164b88003007a 0xb3e24b8493085d 0x13e441c819312bd 0x77c001890b07c7)) (q (w 0x142c467896501da 0x1d3c27c80bd050a 0x2df40c340bd807a 0x1d3c27c891703ee) (w 0x1b7412241878006 0x2afc5668b211846 0x1ff4043867d006e 0x2e6c0c9845b1336))) (q (q (w 0xa1617480970c1a 0xa120a1c1430771 0xa244e780fb01e2 0x209c0c384f903ee) (w 0x61e3a780ed007e 0x209c0c3842d0a25 0x61e076874f007e 0xa163f181f70859)) (q (w 0x61e076818713a2 0xf04216c3691401 0x28041dd4513877e 0xb4c16e8b3d1023) (w 0x61c6fb45138a26 0x2bd60018dc4830f 0x13e454f8c310511 0xdbc5004b118b46)))))) (q (q (q (q (q (w 0x273c17483bf0782 0x1b3c6424b9b904e 0x22ec5cd87c30d3a 0x24cc285874f01fa) (w 0x2692367c74f09f2 0x2ec2844bbf8326 0x22d205dc74f09f2 0x2edc05d80fd0326)) (q (w 0xba43f1860d09f2 0x2efc17483bf072a 0x2ee36787e309f2 0x2be43cb83011649) (w 0x2ec3e1869d190a 0x18343a780ed1072 0x2c4428586cf027a 0x168c2cd874f09f2))) (q (q (w 0x20e40c989a68177 0x7dc28589d101da 0x1d3c27c80bb13a2 0x169c2cd818715ea) (w 0xf405e85a30b52 0x21c33e897e8177 0x257c52683d5030f 0x1b3e4b281930a12)) (q (w 0x31540b183f71715 0x25ba57ac549010e 0x1d3c27c803f0d9e 0x2df400189711216) (w 0xf8a367c74f09f2 0x3b407e88af1552 0x142c4b280031216 0x168c05d86cf124e)))) (q (q (q (w 0x1d3c27c803d017a 0x3d41b588c4807b 0x3b44ec88a11c42 0x179464587608177) (w 0x61419a40bd878a 0x1e5c37a8281054e 0xf1441688b308c6 0x270421a4335803e)) (q (w 0xf8e1e280ef0282 0xd241878bdf0f2d 0x226471082190ebe 0x175c19a83e30d9f) (w 0x168426482fd017a 0x7c1ea80ed0b3a 0x1d3c3e284f9041e 0x19e43af8cd08ec3))) (q (q (w 0x75c45e4b118432 0x226446e80f50a26 0x1d8405d87e11622 0x132427c820f07aa) (w 0x33da3b0c0ed0b46 0x276c4518e2101ea 0x132407687611717 0xf43a784f90a16)) (q (w 0x22ec0f288a48ec3 0x2cc45d46998d32 0x1f8c28940b3938e 0x3d434c80b3177f) (w 0x2ca34cc0ed1042 0x2f06076889701ea 0xa04153877b01b5 0x118c59487970dea))))) (q (q (q (q (w 0x270441688b308e2 0x46c07a80ef0a36 0x336c1ea801f0d9e 0x1d3c27c87c30a12) (w 0x3b417e84c90eca 0xda439c8d3e81b7 0x8643af8e21061e 0x22f2238c899054f)) (q (w 0x20a423880f5054e 0x169c3f180db0176 0x3b42cd86990b52 0x3b45c584c91782) (w 0x142c3b084c9007a 0x2eba05dc74f09f2 0xba43dd8cc30dba 0x3b5206dc3970fc2))) (q (q (w 0x1e5c151877b08ee 0x11c61a48baf0f22 0x2f42eb83e30669 0x1f1410780db127a) (w 0x3dc07c893f1196 0x16842ce8ac1162e 0x166c3a784f90b46 0x1acc50040db8992)) (q (w 0x19e43dd870d07c7 0x1f8c450803905d2 0x24ea01cc89703e2 0xf0234cc8870636) (w 0x3b8c23887618586 0x142434c85a90b4e 0x21fc0f880390f86 0x225c44387e301fa)))) (q (q (q (w 0x144404b88a31132 0x36c264859b0e9e 0xf405d84f90eca 0x36e00888088073) (w 0xb7450046998026 0x2b12404c3bb0782 0x142c05d8039064a 0x10d201cc74f09f2)) (q (w 0x144e081d100ba 0x118c25e882d101a 0x3cc07e801f012e 0x4bc03d885280bb) (w 0x168c425825d11c6 0x1f8c41383b30572 0x1cfc50087b90f7e 0xc3c1b48b3d0e72))) (q (q (w 0x8643af8e211016 0x14444ec89431106 0xf5458840bb8b36 0x168c47288dd041e) (w 0xa9c4e3446389f2 0x22f2153c8ed03ee 0x3b14420854b1bd6 0xcd4095812f0852)) (q (w 0x25c28889db11ba 0x45c28d81b90a12 0x12f627c87650e9e 0x1ce439f869b0405) (w 0x305c1878627074e 0x12f410c875f1c42 0x6e42eb884b0a26 0x14241ea801f017a))))))))) (q (q (q (q (q (q (q (q (w 0x168c2d0859d0f9e 0x1d3c27c85110ba2 0x80e07682fd0b36 0xd2428483d512f1) (w 0x1d7c71087c3182e 0x80c4e389d10432 0x3b4142874f09f2 0x2a0423142038b36)) (q (w 0x2ec3f082e9054e 0x2ee076859b0406 0x4bc39c86291d1d 0x6c40d98347022e) (w 0xb744058b0f02d6 0x7a41db82d305ce 0x45c0b04203872e 0x10a44e0854b0a36))) (q (q (w 0xd243cb8477105a 0x3a0c10788e30406 0x17442d185a10b3a 0x1d943a784f90a22) (w 0x7a44f680970b36 0x26947248508854f 0x209c4e7881f1072 0x3cc46281e9054e)) (q (w 0x13e449e80fd01fe 0x25c2cd87650e9e 0x229c14342a781da 0xa22231ca810b46) (w 0x91225eca9f01fa 0x99c12f8c5b00e2 0x280410a86b30c53 0xba43f089350cf2)))) (q (q (q (w 0x19e4314481f872a 0x280445e82150d66 0xe5417487e1175e 0xf041df881f01fa) (w 0x1f841748463097a 0xe426480bb054e 0x1ec49542a7807a 0x5840b38d130256)) (q (w 0x232c19a84290a96 0xcd60dc80ed127e 0xedc46382c300b9 0x4f427c83970406) (w 0x118e07e81b90f9e 0x1741618847076d 0x6e409e846311ca 0x1f3c284801f017a))) (q (q (w 0x742231c74f09f2 0x116c536880d0592 0x1e5c140877b08ee 0x2f404b805d0f22) (w 0x13e43e78509003e 0xd244d180fd0e9e 0x175c19a813d08c6 0x1f3c284801f017a)) (q (w 0x17442d185a10b3a 0x166c3a784f90a22 0xf401c84c90176 0xb0c060405d854e) (w 0x25c46585ab1502 0x22aa0e8c9330fc6 0x16a450c84711d8a 0xf5c2ac892503a2))))) (q (q (q (q (w 0x24b41a48b450f22 0x1f0c3f188391012 0x25c3a7893f1266 0x236c10188ba83a3) (w 0x2992140c8090fc6 0x10d42a58a4f0d2a 0x5840ae805b010e 0x125c249851b022e)) (q (w 0x1e5c2ac84770b56 0x14443e185090f22 0xa041a480970eca 0xa0627c874f0b36) (w 0x27444728695118d 0x1e5a140c59b0502 0x14244e688b305fe 0x1d943a784f90f86))) (q (q (w 0x3fe2d385a901fe 0x20e44d389cd0a11 0x16a42d380ff13a2 0x1d943a784f90502) (w 0x12f40e880fd012e 0xf405d82a700ba 0xe601c84c901da 0x188a02ec31b11e1)) (q (w 0x2ee33c82150d66 0x3fe10c89871679 0x74660b834912f1 0xc2201cc0391bed) (w 0x25a20e8c75f03a2 0x291433782819806 0x2502153c9671216 0x118e4458335864a)))) (q (q (q (w 0x8640e844718072 0x15661ea89fb03a3 0x1d3c485896701da 0xc27c8d1d041e) (w 0xcdc1bf45a792e2 0x2740b481b1032a 0x2040388117109a 0x25a42268c0300f6)) (q (w 0x233c0e98e931472 0x257c07e8e49115e 0x13e45888af5124e 0x3b44ad859b0eca) (w 0xf5405d89650fbe 0x242c3a784f90a12 0x169c4b789670006 0xdfe01c803d08e2))) (q (q (w 0x11361f8807b04cd 0x3afc27c85590a11 0x25c44b380ed06fe 0xe43a780031216) (w 0x1d3c27c850b007a 0x233463f8b1e8073 0xc9401ec8ad0716 0x1e2448f80f50fba)) (q (w 0xdfc07c89b286ff 0x1d3c27c85a30a16 0x27ac562437f8072 0x1e2448f832501ea) (w 0x225c344887e88e3 0x3b423880f901fa 0x142c306859b0a22 0xe43a784f906fe)))))) (q (q (q (q (q (w 0xe3c40583b688e3 0x3b0407e891e8ab3 0x2c5a2d3c0ed0f12 0x3b449a89330a9e) (w 0x3884356454f81f2 0x169c07a854f06da 0xdfc285878901da 0x166c3a784f90a22)) (q (w 0xdfe23884c90072 0x116c0028313120d 0x246c51283e1080a 0x1eec3b786c90a12) (w 0x23240ee8397197e 0xc3b2874f09f2 0x168c3ee80970b36 0x16076859d0b42))) (q (q (w 0xc3454482f71015 0x11c63ae836d0612 0x2a0440483611015 0x1f74465854f83ba) (w 0x3f418d803c8b4f 0x3b400284710b4e 0x168c01c87dd06fe 0xf66658a74800b)) (q (w 0x18463ee836d0c22 0x1d3c27c80050a15 0x34009883a800b 0x160426586299cc6) (w 0x15247048bc50bfe 0x245c0fb81931222 0xefa344c00309f2 0xd8434aca011016)))) (q (q (q (w 0x1ab63ee880906e2 0x3b423884bd897a 0xdb43ee803c901b 0x1ba431b825c807b) (w 0x9c416e8211157e 0xf462386c30f6a 0x7dc0aa859108ce 0x33740858809090e)) (q (w 0x1d741b68a3108e2 0x1ab231bc7dd0efa 0x7dc3564829953e 0x1a24406850a908f) (w 0xdfc3a784f9000a 0x162cd80390fba 0x142c07683130681 0x13e448488c903ba))) (q (q (w 0x168c3ee80030e9e 0x1a2622584708683 0x1ab4406c1dd14b5 0x1a242d38aff114f) (w 0xdfc27c85a30682 0x162c51343418072 0x3f4454868986e6 0x142c0768269120e)) (q (w 0x1d6c4808a010f76 0x1d3c27c8919122e 0xee2134c7dd0006 0x220c480880b1402) (w 0x18de3ee836d0c6e 0x9a431b84bd0a15 0x1d3c27c80050682 0x161bf80390b36))))) (q (q (q (q (w 0x2a3444187811d35 0x297c16986071016 0x9a63ae836d1316 0x340a1a0c00508c5) (w 0x312a1bfc7c11bca 0xe6c70244bd9b12 0x1ce4186893b95ca 0x1d743be8d3b097a)) (q (w 0x25bc3e78de492b7 0x76c433837f12b6 0x9721bfc7890372 0xe6c74782b319ca) (w 0xc241878ae50e72 0x4bc426807b042e 0xdfc42581170256 0x17443be85110eba))) (q (q (w 0x242c27c80ed13f6 0x1d3c27c850b0006 0xe6c13e4979919e 0x166c2d18978930f) (w 0x25e61a080050072 0x262e39c82f718b9 0xfd408cc11908a1 0x21c12685870bde)) (q (w 0x25a473d895f149a 0x85c1b28c5d0ede 0x262c187830d0432 0x13e40ef88cf024a) (w 0x1d744b2859b0eca 0x26ce001890b1282 0x121c3618a171895 0x1e8c39c898b0422)))) (q (q (q (w 0x3884186830914a2 0x39ea4e6c75d0efa 0xafc4b481b5022e 0xe6c64b87bb0ede) (w 0x1dbc73d8968942f 0x285c4678c5d024a 0x257c4e6836515ca 0x166c4a089b31072)) (q (w 0x3b44b280031216 0x36bc37f8d5c9367 0x1e8c28e87290eb6 0x1e7a50bc5fd0efa) (w 0x2d243948cb908fa 0xe6c7308c970862 0x1dbc1404a198efa 0x233c4a08c5d024a))) (q (q (w 0x285c1b3837b1432 0x2aa42fe85fb149a 0x249c07e88af190e 0x166c27c80ed1366) (w 0x39440da428192ca 0x142a058c12f0162 0xd043a784f90502 0x144bc80391dc2)) (q (w 0xbdc53787be800b 0xcbc44440398e7e 0x36521a0c31f0503 0xd544a887970d36) (w 0x3640948101131e 0x19f422983f70a36 0x25644a78b27010e 0x1d943a784f9119a))))))) (q (q (q (q (q (q (w 0xc7c09e801f07aa 0x3b43e98bbd1622 0x25e640382fd07aa 0x263e10b808d0069) (w 0x2f24d9c3410009 0x12cc4bc8957007e 0x7c07680030bca 0x37dc3a784f90a12)) (q (w 0x23c24bcc9590fa6 0x4ac0978081131e 0x73c42588ad10ca 0x23344bc81b90392) (w 0x37dc07685d10a22 0x1d3c27c850907aa 0x168c2cd8ebb063e 0x1d3c66d859d0b42))) (q (q (w 0x25e64d984c9000a 0x7464ac81d1129d 0x3b44bc83e1063e 0x1f4c28483d51bee) (w 0x13243a784f9000a 0x228a4bcc00518ae 0x2bd44ab498f865e 0x744306803f164e)) (q (w 0x3b40018909129a 0x1d9428483d51bee 0xc7c0e8c74f09f2 0x269a4bcc979000a) (w 0x57441c805b1cba 0x146c472811703be 0x1d9427c84970b52 0x256250cc0031246)))) (q (q (q (w 0x26cc4bc8a39863e 0x19bc1e34979800a 0x3400882c4948b 0x293e3e38a38858b) (w 0x23a24bcc00512f2 0x25e462b48e98a92 0x7ac41c4979800a 0x15240438c5494b7)) (q (w 0x19e4357862294df 0x2a3618f80049513 0x23c2560c6bb1c99 0x35c4fc884b025e) (w 0x22b40808379045a 0x2334076813d05fa 0x101450189508203 0x1f644ad440587ee))) (q (q (w 0x395443284c712ae 0x12cc202851b022e 0x72407885e510f2 0x23344a380870202) (w 0x174409e82fd0a22 0x142400f83d501da 0x1f4c27c81931bee 0x132454687650e9e)) (q (w 0x166c1f08ebb100e 0x168c4d9809712f2 0x14284859d0b42 0x2f2080c74f09f2) (w 0xde44ab88ad0392 0x1f4c4a78e211622 0xde471040bd87aa 0x132418f80bc880b))))) (q (q (q (q (w 0x3b4284801f0202 0x13e42d0859d1bee 0x2f64bc80050e9e 0x77c55985bd0c51) (w 0x45c08c41018a92 0x20e412681630bde 0x25345938549010e 0x4661ea876509f2)) (q (w 0x395406082d110e5 0x20e22cec8db139e 0x16f645288b503be 0x166c076831f0231) (w 0x132405e8979000a 0x61a314c9b30c1a 0x18a428541878a92 0x185a314c74f09f2))) (q (q (w 0x18a428448078c0a 0x325a314c74f09f2 0x1ce44c588798736 0x1d74710830f15ca) (w 0x1f6c22589b38432 0xc484894d129e 0x39e40da4a03873e 0x9f43b783990f76)) (q (w 0xe6c7034a8d9896 0x2a3435e87a0958b 0x1d740ef8ac515ca 0x280a57ac7db0efa) (w 0x166c05e8629063e 0x221a05ec979000a 0x18a658b887f01fa 0x1600280bd18ad)))) (q (q (q (w 0x1e9c04880930d85 0xe6c74040bd833a 0xb4403549798ede 0x1f4400180c11cba) (w 0x280e5628a8c80d7 0x2a365558eb31175 0x2c462f284c710b5 0x147258fcde510c5)) (q (w 0xb0c64f4b2986f6 0x2f0619288a29717 0xc944454bdf92b2 0x28c41a0846297fb) (w 0x142ba856b17be 0xdac18f8970988f 0x4ac097885113f2 0x231c4ac81d31096))) (q (q (w 0x3b428888e51246 0x22bc710835a990f 0x28c428c890b119e 0x8b618f822c86b7) (w 0x8b464fc31f1159 0x38845de4ca786b6 0x329c1bc8cc38466 0xd6c64f85a301da)) (q (w 0xc0768c47190e 0x15d42d185d10ad6 0x8a643c0050aee 0x2e7c0d982b1170e) (w 0x2cfc0c7808d0736 0x1ec10b89f9006a 0x212c095812f10a2 0x248c463810b03a6)))))) (q (q (q (q (q (w 0x42c1ad402391ca 0x330a0c7ca31115e 0x8b61bc810b045a 0xd6e3ec893b145d) (w 0x8c0c7822d193d 0x321c28683d5188e 0x166c00184f90a22 0x15d42d185d10ad6)) (q (w 0x8e3a780050aee 0x8b63f181f10a25 0x13244a683411282 0x2e1e1a0888a9277) (w 0x1f8c4044b9f83e2 0x2e7c18f888b06d6 0x132449d8325112e 0x22b4192887e9277))) (q (q (w 0x15fc5ef493b9276 0x250249dc0051276 0x24ec5188b9f8682 0x2e1a623c0050ad6) (w 0x24ec5188c47064a 0x24ee01180050ad6 0x124c28d8b850869 0x20e42d58947092e)) (q (w 0x22b44ac810b0af6 0x15543b284f913d6 0xc4848097000a 0x24ec4a688cd03be) (w 0x33044ab4b858046 0x124c24d879f08d2 0x1d744a087db06b6 0x256438d85ab0efa)))) (q (q (q (w 0x23345c2857f0afa 0x15542b5859b129a 0x11a604b8023000a 0x248a221c18f0885) (w 0x10141194b0d961a 0x15ec18f84428467 0x15542b580030b56 0x8c2348097000a)) (q (w 0xdac10144059276 0x80e48b88db12ca 0x2e241b587e31bc1 0x45c23744438216) (w 0x80c221846f8a36 0x15ac3b284f90216 0x22ba101c003151a 0x80c45488bb177e))) (q (q (w 0x245a101ca8d0006 0x1cc5474b859096 0x5c488883b0a92 0xc2838e89085e) (w 0x398c03e883a951f 0x311e2a485f902be 0x3a4c008800d1075 0x200403589210fbe)) (q (w 0x311c48883dd0fe6 0x5a40b68a8f1536 0x166c00188c914c2 0x124c247813d0ad6) (w 0x339c0908127022e 0x5a46e04a8f892e 0x1c472e884311aa 0x57402d807b0102))))) (q (q (q (q (w 0x42c5c28a8f1072 0x123c54680030a22 0x124c1018ce7022e 0x3972547c59b092e) (w 0x311e2de815d00b6 0x17f413387090c45 0x2314643c7df0cf2 0x22f4400821900d6)) (q (w 0x29941ee83db0fe6 0x541ea80711442 0x3b4082810d1536 0x22a445d88a5188e) (w 0x45c0938121151e 0x166c001820319ce 0x125c546813d0ad6 0x8c00284050926))) (q (q (w 0x80e234893b012e 0x76c0528e5315c9 0x43443987a7128a 0x1674168869b020a) (w 0x339c08b80c10dea 0x1df43ae89cf0fa2 0x274477688db06b6 0x125c2cd8003122e)) (q (w 0x233a060c49b0926 0x10160fb81df063e 0x25c22cecccd1215 0x2b145724285850a) (w 0x28c43ed87a3119e 0x45c142877d0eba 0xa163b284f90a36 0x2b1246dcbbf12e1)))) (q (q (q (w 0x233c4268ae5025e 0x1d7451887db0f46 0x41408688db0efa 0xa16001859d050a) (w 0xd6c3ed8a371405 0x23522cec9231192 0x296472e8ae5158a 0x5743ae87db00b6)) (q (w 0x45c2ce88391432 0x13e43b284970a36 0x27b246dc0030b36 0x1fcc400806b190e) (w 0x269c62783dd0432 0x21440388a210a92 0x484093813d11ca 0x125c28d81170b3a))) (q (q (w 0x414001859b0eca 0x3b428683d5021a 0x1ae3a784f911b6 0x317400887370791) (w 0x2b9456288d302f2 0x1e8c2fe847d06ca 0x1df43ae87db0f3e 0x236c082810d00d6)) (q (w 0xa141cf851b022e 0x123c24b80c1080a 0x60c2bf857d0b56 0x1d9427c84690406) (w 0x142aa856b0b36 0x1ae49d80970046 0x9ea060c31f1551 0x344c2a584291b46)))))))) (q (q (q (q (q (w 0x1a744a28209006e 0x2cc5cd80e50612 0x1d942888b8906d6 0x22ec085823313a2) (w 0x80e18f89648167 0x27445c7857b0166 0x42c0608233170a 0x1d3c27c85111176)) (q (w 0x67c04b85550ad6 0x49400189170b52 0xc7c77640b3929a 0x15ac4a680b30afe) (w 0x1ac49d8023000a 0x253c5828d1a8167 0x1efa060ce210612 0x2e94069873b0576))) (q (q (w 0x2cfc59882d50dc6 0x54c060836306ea 0x131421585f910ca 0x42c41c89470966) (w 0x255c3b783f703d6 0x388459380c084f7 0x19bc47a894e8183 0x2cc41518e7f0da6)) (q (w 0x3041b18375167e 0x110c3a7895704f6 0xfdc0f5810b1072 0xcfc1ce40c192a2) (w 0x1b5459f87bb0332 0x1dbc06087df17ce 0x146c60183f712a2 0x20e44a384f9022e)))) (q (q (q (w 0x110c00189090216 0x3892060c76503d6 0x10dc4ab827b8966 0x250c4a78b270f96) (w 0x204038886511e2 0x3040ae805b00f6 0x110c41c8941128e 0x2424456810b03d6)) (q (w 0xc7c45740c18006 0x15fc0fb81eb050b 0x259c1048618867f 0x314a202ce210612) (w 0x39fc5d282a70c06 0xd8c1ba8b411662 0x146c1fb810b080a 0x86452242a78eca))) (q (q (w 0xf5458083758ebe 0x300c4b482a7080b 0x1d3c27c87df12de 0x2132234c95f0006) (w 0x2e3c06b8c3f00a6 0x201474984d10daa 0x16c00c896f02ba 0x101428689e7054e)) (q (w 0xffc1fe89690ede 0x13e4288846f07ee 0x25c00187650e9e 0x17f4259895f027a) (w 0x110c085883908d2 0x49418f856b0afe 0x30419f80230992 0x15fc2bd8c5f109e))))) (q (q (q (q (w 0x166c2b5819f0b52 0x25c49d806b0166 0x2efc14240d7800a 0x304264833f01ae) (w 0x15fc2bd8c5f109e 0x25c002856b0b36 0x1ac2d4819f1276 0xabc21840c18166)) (q (w 0x11f412e801101af 0x17dc142c3c90476 0x55c1828a0911e2 0xa9e082810d02aa) (w 0x46419fc209100d 0x1d3c4d9830f129e 0x25444c580031212 0x29641b28c5d0ede))) (q (q (w 0x67c002856b0eba 0xa1208cc7db0b36 0x23c40bc85fd00e2 0x4140868305054e) (w 0x2b9462e87370232 0x29640c1879f06ca 0x1df43ae89eb0fb6 0xc48489590e36)) (q (w 0x8c002856b0b36 0x2cc035819f1276 0x293412641198182 0x3bfc4d98e7b12be) (w 0x35c12e424d8fb6 0x8ec23e80d79972 0x282442685f70792 0x434182815502ae)))) (q (q (q (w 0x317439b824d020a 0x29643cf836515ca 0x25c43be875d0fb6 0x15ac2cd831f03ee) (w 0x1324092819f000a 0x110c1198970850b 0x28c445742338216 0x15ac18f8233118e)) (q (w 0xf2411d80d68467 0x56439b8179109a 0x3174082810d060a 0x11f41b28ae5049a) (w 0x1e7c52c85fd0bf6 0x25c43be875d0fb6 0x8cc0c1831f177e 0x46409284c9050a))) (w 0x1ac0cf80b30182 0x142b5859b1276 0x238046 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,57180443811881),(2,3911178170220648521813),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(17,54707804515732190468415540),(28,74357830236846805277368492),(30,1139543209829376169),(31,448179029088841898906497097820),(32,4353900032388126400519),(34,12027664488512367419431),(46,80273342496821),(48,19275956104581807240535029031027056646),(75,67),(80,9335160519309470974141),(81,15033172009),(88,4503234736435614099234905578946695),(93,1085493417432424617),(94,344407298648360227072717044857660658319505),(100,4722803379867624931359),(109,8043708269822869651508),(113,1013428677843787923),(115,119989023840511190087385094),(116,9445732883068228214939),(127,633895426261130433643538620576),(128,5192853997446490395549459203432488),(142,423386199433338905),(148,16321605477540953281576964),(159,3468402264857574121497),(161,77380144862446221750870192),(165,1843241),(167,1108005919353659542),(195,8892344063958235553945),(199,626464157476891664316467757084),(201,454914145604223049),(214,57429843203460139597349006),(232,343034702743236224684237903260905720422454),(256,8892371081156141301896),(257,123158187999287),(258,4722803382616873754649),(259,9445818460806728720560),(261,1139516820744765464),(262,10773132750418941878276),(263,563003285440184388),(278,1013416031178530973),(279,42041906573286160531337529889851154580),(284,76168193389470842753155196),(292,9298023808193663434908),(293,1031423832416747653),(299,972869339471618183),(308,77380587521253595392843936),(309,74357498236005667703169159),(310,1432179870104207390),(311,981897982155735094),(314,232760535889618931535023636501),(316,1967626492090101650061566834573333),(317,8892344075504718184529),(318,12483674284),(320,10201079862),(321,76171551048213166906933438),(323,633883637426500165598651514910),(324,869283249036984348),(328,8744279165676485886020),(338,4722875446807511818279),(347,113260906135695),(354,1135026966690889852),(358,38689795678274731679162409),(359,468426593351049284),(388,103366241058964),(393,9445872482560035258516),(394,671100122327343189),(410,12885426201),(413,9261364528668149719208),(415,6087948019062444695620),(416,1245249),(417,9076897086833086128283),(418,1153056759436763291),(423,810733703222796349),(429,9335137990867785523359),(442,1040457421158785193),(445,139100905914525),(447,344402645295543583300881205660635217231936),(448,1135012671898681500),(451,9445818464106941358256),(453,106115690315806),(454,4722803382066983731231),(455,106115691282591),(465,1139545960756265150),(481,9445872513900143747260),(483,9003056070092773687460),(485,9445602264933125701792),(486,108311694327940),(487,109411205955716),(488,116008275722372),(489,124804368744580),(492,4169432590550513066057),(497,1085497817693692095),(498,11953940561512800755716),(503,125358017413317),(504,112163609419908),(505,125357748953220),(506,125358017388676),(514,571988751525191387213589946432),(515,73753035317191154398240964),(516,626466576952155206206916649113),(517,12027736550504854511622),(519,1044962122311262409),(528,1035945575865450695),(529,963883583378350214),(530,1035941177416278150),(531,1139534415481462938),(534,106115691421877),(536,140751515803838),(537,77380587593311188625367193),(546,62870636653085369849487496),(549,81919790997589),(550,574465840824801729019882274969),(557,15053020595190753755202),(559,112709740839044),(561,12886147136),(562,113809252466820),(565,120406322233476),(566,576529477887762492),(568,1139516820744904852),(586,4353900032388126875727),(588,995403827329540178),(606,77380476935391136340869279),(612,92365956767829),(623,1013429776952729733),(633,1080987069898621072),(634,8523422693281852891271),(649,1153027619627016352),(651,463922444504735766),(652,1139514621720789020),(654,1153060608667254972),(661,7342313103625336520777),(668,999917878962077846),(671,8449622213886123122823),(679,9445872482559229943961),(683,522469789684899860),(684,58337607609941672504590495),(694,1080994217999442092),(697,4722803378768113672224),(713,138553499295900),(716,4722803382616874156063),(718,37389040621131096973985239964422832158),(723,76471679344578599114407966),(726,262472003637517751443241058334),(729,1139544861982818492),(734,557124100550373124896297566236),(737,1139531116677685405),(745,77380144848956864553558185),(750,9003074085041173471396),(752,38689205319407381120262161),(771,1153060604975915181),(773,15436906723),(776,76471679349082198742269982),(777,5922750837791199965689772211765252),(780,37783212016546201601605668),(785,1062977070777794724),(788,810733705034899477),(794,1076488417469587590),(795,9335052406529329537177),(796,5071206587893929989214439466221718),(797,8302030241949530955840),(801,1071984270166769830),(807,4722803383716251164701),(809,4353940564784773193801),(819,4169401049959085973512),(836,1139544861244399773),(841,4612235521361185644636),(842,9445602262733498425504),(843,72540272038815959947739216),(844,981897982156111924),(851,594282856124500891624589729940),(852,16107044917),(853,13429734148748914294828),(854,139101174309024),(864,1135039063399366828),(865,1080994217999302828),(866,1135039063399170220),(867,1135037413527748780),(871,2185719421972676531003092609841411775401787416),(872,1648379043718479918),(884,1080995317645164718),(886,37783433390990833471946812),(889,37480722203630075017445425),(898,54708616267050324733894729),(908,54432000286740),(913,4722929496600915443763),(944,1153027620096704561),(963,74357940935341590908985522),(967,38690238400132502117711932),(970,563003285574426644),(978,8449478080004806123673),(980,972895731106570438),(984,1153060606586691772),(989,140753462083774),(990,1035914782559625239),(1015,1751936540138848260),(1016,4280081520999218257940),(1017,1769950938648330244),(1018,1787965337157812228),(1019,1153027620096827559),(1020,14352044320389790793794),(1021,1823994134176776196),(1022,1842008532686258180),(1023,7748447747163028619411),(1025,815235655193247772),(1027,4280113056093489889316),(1028,1153027620096778400),(1029,106115355779241),(1030,869283249036443676),(1032,1153027620096802976),(1034,3350821),(1035,12885426229),(1036,14499618272979467206722),(1037,262460819671553603842240454660),(1038,1819512527466643500),(1039,596745436653816675368033878068),(1040,54710129021658808197562392),(1041,3350845),(1043,141300197097568),(1044,626455997190787883948183126068),(1046,2150183033198643116711202311913476),(1048,3252551),(1049,14942340130748496445506),(1050,3187055),(1051,14610298737421724516418),(1052,8301940149613870915732),(1053,756685010740740136),(1054,1139545961830138078),(1055,999919528229519510),(1056,1026900988382969956),(1057,900800198816596040),(1059,1139534413736255641),(1060,80273342496852),(1061,67707741866079089696358548),(1062,864771401797632064),(1064,1134987379439861884),(1065,1080944183911415920),(1066,963850593599782998),(1071,711654512695975969),(1076,8781695141207319584934),(1077,657604719426961424),(1078,995359295028215876),(1083,1085473625820438688),(1084,9445872511699844980895),(1089,1031430430090764457),(1094,9076798003793396162710),(1095,684627416702812184),(1103,633901773675279406684966453404),(1107,9334921788944116072476),(1112,1139544860908855453),(1113,309519165997544756919897989124),(1121,76473007690309087248416796),(1128,1135039063399170237),(1129,711649014467035166),(1136,37887014242676285096369693758555988020),(1139,1004371442890670112),(1140,68009493705636830541693076),(1141,1080994217999302833),(1142,132504104640672),(1143,7969754636150751002757),(1144,80273342496822),(1145,1040449724912705683),(1147,77380587593332632860598448),(1148,1139543210634780829),(1149,1153056759436787835),(1150,138554573168781),(1151,1013428127148531847),(1152,139103590424749),(1153,139104396042430),(1154,8892371098750474723463),(1158,9076798003793396162695),(1159,1035908187637710950),(1167,869278299288141848),(1173,810728206269186100),(1185,1031423831812808851),(1186,1008886589873487968),(1194,8302039249149590962200),(1197,77380587593327132349292692),(1198,1139536612759609504),(1206,144294679154210597108698960016868626284550),(1209,1085491220020134095),(1210,9003042556542897651821),(1212,1126026915335233695),(1214,4353854987594887520281),(1215,72846340934460285912645768),(1216,35667149065321336745304102),(1217,1139543212245295261),(1218,1153058959534121150),(1219,105015844110495),(1220,2596457949340253378764818509955108),(1221,77380587507742246755000478),(1222,42540427911503349861769561325069213852),(1223,138548666662977),(1224,623994626029937016361509421204),(1225,7969898751338826875015),(1226,77380144857964065217847501),(1233,16912449589),(1248,2150158273491421285300415744196626),(1254,633901772863424489265388920980),(1259,6678158254979708092470),(1263,262471398990104467994314973190),(1269,1139510217969942556),(1271,1376321),(1272,73753367372096930460377261),(1273,463924093772251215),(1274,131956831232054),(1275,131956697014313),(1276,846776247090651269),(1277,12886376512),(1278,6383316631413488566420),(1279,38690238436163497556090948),(1280,12953575596),(1281,77380107892385333780930710),(1282,4722875449006065319953),(1283,140753462083795),(1284,837758051981418645),(1285,77379369887488005076975680),(1286,522468140149022740),(1287,999917878962176150),(1288,972895731106177177),(1289,1080950779504418839),(1290,689133764974657566),(1291,5192923324204974729536496257441940),(1293,135802303979668),(1294,8744567407048492089396),(1295,1067421288924741716),(1296,8302007698110253547656),(1297,7969862721992052097160),(1298,4353927054535982620742),(1299,1139544860908855484),(1300,7674552683927042113669),(1301,869283249036984350),(1302,7121159369465303056526),(1303,1139543211641372853),(1304,139102986444981),(1305,8302034753247350628512),(1306,436900846270685216),(1307,1139534415548293293),(1308,16912449601),(1309,977365238222061640),(1310,4722875450107590475824),(1311,977365238222078024),(1312,67103352950436192794558599),(1313,35062686146501874832449572),(1314,9003051565391419875492),(1315,8523368657784919367830),(1316,9076811512392851906713),(1317,50583239688212),(1318,8006751703237483102272),(1319,16912490561),(1320,1153060609204256956),(1321,531488534885449778),(1322,1085473625686139025),(1323,1013428127148458119),(1324,1139544861244620988),(1325,8301940149613669589140),(1326,106115691282516),(1327,9445818439364976648352),(1328,4503239673990855957787666187206804),(1329,76473782561661419192287373),(1331,9445872508951536042172),(1332,1153060608666992819),(1333,139104663273524),(1334,262470492037476332793191841836),(1335,8892344063958369771673),(1336,5192923331761572853469157105606832),(1337,1098981675319402643),(1338,9445818439365111021737),(1339,968384434159108228),(1340,846776247359185044),(1341,9445818463007429492911),(1342,77380587593332633128796335),(1343,9445872513898734166197),(1344,1153027619291390105),(1345,8560185559446818193543),(1346,5903665252851260743816),(1347,9445872508951535780027),(1348,9335137994714465509540),(1349,9445872513898734067869),(1352,689132662241525788),(1353,8560262140434176327816),(1354,105015844151461),(1355,9445872513900143747292),(1356,9445872508949925167261),(1358,1080989265095893016),(1359,6641553030194527731764),(1360,725163659089313856),(1361,7895931627206777421888),(1362,8892375584755768656008),(1363,9335137990867449979039),(1364,725165861937872960),(1365,725165861937872926),(1366,9445746396616225120464),(1367,9335052421375286984858),(1368,116011094679716),(1369,9445746394416664535193),(1370,1040442026653720711),(1371,9445872513899069612189),(1372,77379554463061318557016224),(1373,9224371956933029240979),(1374,1080947482110205976),(1375,8560158544446727987336),(1376,76473302878760408888573976),(1377,77380587593332631719485609),(1378,9445732861074572828822),(1379,7969862734086948462728),(1380,968358042658701342),(1381,77380144857947019029061768),(1382,8892235973167320187016),(1383,9445872482559699689625),(1384,4280113054993776877613),(1385,529901207450737286334504419344),(1386,7969898751338826875025),(1387,1080956276592681000),(1388,7969714102104837128325),(1389,1153060609338491102),(1390,415998331756530938785947517062),(1391,436896998113927190),(1392,623995533130310267332200071364),(1393,76171182140357687318487176),(1394,139100905971886),(1395,123710025072775),(1396,67705712652168438530211936),(1397,4722803382616404271121),(1398,968373436358566035),(1399,76473561146694288360972484),(1400,9335097462319832735908),(1401,76473634987712128721838227),(1402,5132043910162034807459929455272086),(1403,4280131071041755308100),(1404,3984965149814021595204),(1405,76473634987712128990462130),(1406,4280059003001081602077),(1407,436895898602479645),(1408,8412616123095850721344),(1409,9298172442373052661832),(1410,1080989263283986486),(1411,4722875442960026640416),(1412,633898146676441616215547707565),(1413,9445818464106941382829),(1414,623970142477986531192284446760),(1415,16845750444),(1416,376377297995137173179649490968),(1417,4722875442960160522257),(1418,4280099539246220197961),(1419,810733700538114069),(1420,941322697374924832),(1421,8744333220418295857244),(1422,40546159957512829663725449209719783509),(1423,445701940195118468574000611360),(1424,633901471333153050184327233708),(1425,67102393593621030745907350),(1426,8412616116498780954676),(1427,1026930671908069430),(1428,9445872506202152616093),(1429,125357748953253),(1430,81919790981188),(1431,1139545961829769397),(1432,1040433780048076967),(1433,7121298999746523037841),(1434,4612140928723895689241),(1435,9445818439363701498009),(1436,38690238436163497556090900),(1437,4538421519069932724292),(1438,106115557138606),(1439,103915996954781),(1441,4722929496600915632188),(1442,4722929483406306213948),(1443,4169419070955336572998),(1444,990912328638914717),(1445,1013428677844287638),(1446,900799097895395409),(1447,66497856775238581375606917),(1448,9335097462319832473764),(1449,869299193499615293),(1450,4722803383716251172893),(1451,9076770979996205375583),(1452,9224480053219691053215),(1453,1004373092158111776),(1454,1085494515534733448),(1455,7121298999746992791697),(1456,1153060609338491070),(1457,702614874425565238),(1458,62870636653085369849487502),(1459,972895731106103391),(1460,609136020754362200886062203080),(1461,1108016365116547231),(1462,39881383643390443131807643919503704200),(1463,4722875442960161013833),(1464,9297861642867715055701),(1465,9298023808193998979227),(1466,972865490711109768),(1467,72845455238512379174199438),(1468,9335065917328211706009),(1469,436896998315434013),(1470,671100122327326802),(1471,4722803383716720926749),(1472,564561111289186329257218555968),(1473,38690238463189494776242268),(1475,12886147096),(1477,8818340874743538581584),(1478,623995531359238162279860240532),(1479,117658348609669),(1480,9445602264933125587089),(1481,702608274738061333),(1482,633901773896676373164203933900),(1483,1153027620096704657),(1484,633883637463353124092700229648),(1486,99515734925349),(1487,12886147126),(1488,5213094309532466471032427897823368),(1489,562996688168656916),(1490,8523413684433733386406),(1491,8523409192380991725769),(1492,3837377677628094578708),(1493,8301904132912889200788),(1494,869298644079460476),(1495,106115557081245),(1496,9445859000901164318879),(1497,454910297112084500),(1498,9003038032051945513128),(1499,9445746381770133455005),(1500,1126035161672564847),(1501,5192920848324896149784143588851868),(1502,1376296),(1503,1013416031178530976),(1504,138548666662967),(1505,1031427681311695017),(1506,77380587521266241387438240),(1507,38689795678274732820078640),(1508,564555063856052548669203185684),(1509,77380144799408473029337248),(1510,7969898751339095335045),(1511,1130509071734243476),(1512,69823768117495883099267225),(1513,846776246755106969),(1514,4169432575156343152648),(1515,1153027619626934417),(1516,4722929486155689238557),(1517,1080989266169634856),(1518,1130537659506532500),(1519,16912679036),(1520,76473561133181838197891236),(1521,75564874335441879278280861),(1522,103366240837765),(1523,9076883578782177681577),(1524,103366240018453),(1525,1245225),(1526,51682885672982),(1527,16912449577),(1528,4353900032387388465159),(1529,126457260343401),(1530,1572905),(1531,14362001449),(1532,105014636109975),(1533,8486367012868504215616),(1534,105563317338167),(1535,77378373754336014173970577),(1536,4612208489316181753924),(1538,463926292795432998),(1539,4612208482718910545949),(1540,132506654875825),(1541,1080943081043664937),(1542,9445804949457486725286),(1543,896273505820680200),(1544,124807187701924),(1545,8560329707622726180999),(1546,77380587620352029118341288),(1547,124806717800596),(1548,9445859000898815402159),(1549,77380144857962415681773744),(1550,1067447680156934276),(1551,4722929496601989439573),(1552,1013428677844189334),(1553,623994626140793147029368209580),(1554,7121289985950399848601),(1555,21269615559050744068110968484006133781),(1556,85772108734599),(1557,123709488111775),(1558,132506655170758),(1559,139101174472878),(1560,562996688168853533),(1561,1135011022027219100),(1562,9076870068535266418886),(1563,1474601),(1564,12080971928),(1565,1134992872366907446),(1566,9445840983753674440876),(1568,138554572283969),(1569,131954817966121),(1570,1134993975838171159),(1572,77380587570812985120686244),(1573,9445840973305092604063),(1574,307042983687519092713074475045),(1575,9298185943824139460677),(1576,125355601207437),(1577,563012082607079492),(1578,72846082639502610793832584),(1579,1474625),(1580,8486403092793753395252),(1581,9445818463007362384041),(1582,77380587615845131224563870),(1584,1080989266974941236),(1585,131956697014326),(1586,131956697792617),(1587,125357748199478),(1588,125357748199508),(1589,1135039062794535017),(1590,131956697014356),(1591,131956831232101),(1592,69219120609620348250325016),(1593,15302295669),(1594,1026930678283706420),(1595,1135032463845720169),(1596,77380144826437215941165225),(1597,1153027619291521184),(1598,4169401060404647960601),(1599,1139514613868970012),(1600,77380587534764394274947232),(1601,564567155771003225575670390932),(1602,38690238400132502117908516),(1604,7121298999747663880337),(1605,4722875442959556911136),(1606,6087948019062310453316),(1607,56826191711672146827321412),(1608,1080994217999442085),(1609,576529477954854972),(1610,9076766473646993752159),(1611,1153060609338359998),(1612,106115355779217),(1613,9261373529272213880982),(1614,1044931881915957381),(1616,125359158239364),(1617,125359158239381),(1618,9224218816401206665373),(1620,9003042531802678108308),(1621,522470889196527684),(1622,1153060607727689918),(1623,9445872510600199241915),(1624,139102650900639),(1625,77380587588827933520355534),(1626,77380587633871627382005948),(1627,972895731106570441),(1628,981897982156210240),(1629,3837377677628564643848),(1630,62871559003799854209179781),(1631,1139545960554700990),(1634,435807185773826451725500874887),(1635,77681453790995008613195909),(1637,1139543209829458101),(1639,4722929486155085381664),(1641,576529479565664348),(1642,7969961827575153287318),(1643,4722929496600915435549),(1644,1126030763626258622),(1645,63777849122883),(1646,1139544861982597308),(1647,307042983687519092713074475052),(1648,508960090515644448),(1649,1139543211775811774),(1650,1139542110049312935),(1651,47834460635158),(1653,1004420927289032734),(1654,138547122937940),(1655,77380587633869974691815598),(1656,71939646596761015184359593),(1657,35667149065323536305479753),(1658,316948317206122673910615498784),(1659,869298644079050780),(1660,9445818460808339390640),(1661,4280131071041889673284),(1662,1153060608667033781),(1663,7969862721992052097172),(1664,990860094923604020),(1665,141295566585920),(1666,8781695141208057897161),(1667,1085494518957662409),(1668,70126110225834137407889544),(1669,122609975345182),(1670,122609975590942),(1671,108312969494662),(1672,309520072507491574996653285412),(1673,972865490711117959),(1674,1026940575633997924),(1675,134702322122836),(1676,633901773564598946092073427101),(1678,138551351058529),(1679,522476387627212868),(1680,105561774104660),(1681,9445872511701120458959),(1682,1008928926910218396),(1683,9445872510601608528045),(1684,49872912988595657131204700),(1685,8043748802220925706372),(1686,40878264035774078929452805408321667110),(1687,2271899778577775274351287710793772),(1688,23386847551933478614928766471746385880530869796892),(1689,9445818460806795624557),(1690,4722929486155689402400),(1692,9076883578784056942758),(1693,139104395632813),(1694,981902380337037398),(1695,1108018014384038060),(1696,1139545961628442814),(1697,9445818460256838688944),(1698,77380144848956864486310063),(1699,9445818463007429755087),(1700,126459138875433),(1701,995384038536683655),(1702,9076798001593164415123),(1703,4990022473165680938117542937026706),(1704,981897982156251301),(1705,77380329338910100013023391),(1706,1004420927825969182),(1707,38690238422650500254662704),(1708,132504104681649),(1709,20771682432991656502052200509149298717),(1711,1130537659036631188),(1712,782403796863485137507091390469),(1713,130305551278212),(1714,4722803382615934238737),(1715,1134960438653132854),(1716,1293584795762683479501825208845269831604387846),(1717,37783101295547713162223684),(1719,9445602259978812637200),(1720,8275540065096004141077500741042208),(1721,70125667467949770584162437),(1722,70126110225834137407783044),(1723,74357498236005667501834374),(1724,8560262142083443769477),(1725,77380476935390587122335950),(1726,247610980104290664207699984388),(1727,67103352950413652806238343),(1728,7969916788280344584325),(1730,8523395679932774531204),(1731,9445859000902238060719),(1733,38689463587328064641073184),(1734,436896998315450399),(1735,77380144848956865694474416),(1736,4612154448320548937801),(1737,67405584369311056089612424),(1739,7933050321730756821124),(1740,454914145604149268),(1741,896273505820680260),(1742,4990042282019735149658621567631494),(1743,8892393620047616409769),(1744,4722803376019267125279),(1745,4280153591239049781284),(1746,85770296369245),(1747,120411020517574),(1748,4612194981816908292169),(1749,9076883578784056942790),(1751,1139545961628704990),(1752,1076486768202145926),(1753,8191327264457341788313),(1754,981886983952621719),(1756,515044718053547161499015979150),(1757,4722803383716251443229),(1759,77379554490087314904653984),(1761,77380144799411771564171424),(1763,7969898762884168753285),(1764,16118228248874472792464082256707764228),(1765,7969808679346279424133),(1766,37783101295547713162223652),(1767,477901076598062975933941399685),(1768,4381495704812335673011357753720976),(1769,8560329674634894049415),(1770,38689795678274732819873809),(1771,3837377677628094857224),(1772,77380144830940816776732848),(1773,7785431306752970793092),(1774,1130525566757953671),(1775,4722803382616873762847),(1776,77378373745324965554774164),(1777,139104396026076),(1778,4722875442960026304529),(1779,972864940955279495),(1780,8265145769249180598430),(1782,121509458256037),(1783,8855513613009849483408),(1785,8227824370958781906973),(1786,35667370430758769427931209),(1787,50583374045204),(1788,423386199433338911),(1789,77380144799411771899830473),(1790,35667370430758769629257801),(1791,436895897662758932),(1792,436895897662758937),(1793,972885831676248197),(1794,1153054010657718447),(1796,76472860125378542650794137),(1797,9445872506202152755387),(1798,981888633220071579),(1799,4722803382616873754653),(1800,1013428677843796115),(1801,9445746396616225120416),(1802,7969898756287098986646),(1803,8301940149613870915734),(1804,9445872508950931742893),(1805,135802303979684),(1806,968373436022988947),(1807,75564874335441879278264467),(1808,1031427680908943508),(1809,1153058959735447774),(1811,119860593524820),(1812,77380144857966262831538351),(1813,8191327264457945718919),(1814,815235655193903188),(1815,604186074354943536044875022504),(1816,1139540462862344349),(1817,1080994217999343788),(1818,98966516703367),(1819,69218973103236599478550661),(1820,9076770979996205637767),(1821,1031423831812767891),(1822,1071984270166999238),(1823,8043649699386536173714),(1824,1085495069048881318),(1825,7933005268139210096788),(1826,7121258459652959666300),(1827,887308094182588581),(1829,38690238436157449772236860),(1830,981897982155882520),(1831,9076770979996205965462),(1834,6235715653377287422097),(1835,4612194978517769330720),(1836,4722803383716721205279),(1837,4612122919273994133535),(1839,9076798002144061571207),(1840,1139534414944387231),(1841,1013429776953188487),(1842,7047232732647506968608),(1843,8560081976655523029127),(1844,131956831232073),(1845,7969961813278951940243),(1846,999917878961823879),(1847,77380587633871626241040558),(1848,8818336396986193051784),(1849,436900847075991584),(1850,4722803383715445858321),(1851,67707741825542844557983889),(1852,131957436235919),(1854,864795044384989340),(1855,1044962120431952038),(1857,138554572284001),(1858,1080973868241920017),(1859,563003286044246048),(1860,215421516141055859897210675204),(1861,1013428127752831126),(1862,562997787881611289),(1864,74357719556396108056346774),(1865,77380144799411770892746909),(1866,1098994319703179412),(1867,9445859000901164343455),(1868,38690238350575859155574801),(1870,999917878961578119),(1871,633901773896676373163666931885),(1872,9335097462319832539309),(1874,761192458859495440),(1875,4612208489316315996180),(1876,126459138875446),(1877,1153058959064285374),(1878,9298059812248247607377),(1879,1008926177124515936),(1880,77380587593335931865243849),(1882,8560329705974398263431),(1884,163423802254450953630540414980),(1886,1067465272343003277),(1887,138551351058545),(1889,17614096571487847391846150224063021060),(1891,7969880736940317278341),(1892,7969912284130894413977),(1893,7933005268139679883414),(1894,108308070047764),(1895,56826191711672146827321417),(1896,1035941177416278183),(1897,4612208489316181753876),(1898,20771479616327491572077834781940203566),(1899,18777597050402363529304283675741339692),(1900,1139541563112169662),(1901,963883583378350217),(1902,132506655170726),(1903,9076870068535266394247),(1906,4353854987594686193683),(1907,1153058959735447742),(1908,316950433158352898087337721873),(1909,990898029215531060),(1911,7969714099905612619911),(1912,1843368),(1913,1035941177416278159),(1914,554661821809682296807005298838),(1915,54708616267050325069439049),(1916,9482765963555997745204),(1917,108307734503444),(1918,9261364533069216522436),(1919,76472860125378540301238336),(1920,37222724765818203139628952843241316437),(1921,4722803382616404271133),(1922,72844274669414608440197254),(1923,995365892903272480),(1924,64987179156600257604927636),(1925,9003096605238333579460),(1926,6641575525653079162932),(1927,77379554359467530802897044),(1928,76473302878739515617616004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2042006 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae043854902c5 0x2ce0118325110d 0x20241af836f0d29 0xc7c49340c18fc6) (w 0xc48380c101af 0x2cc2bf88ab03d6 0x8c00285751266 0x168c2d380d68233)) (q (w 0x46449f8003120e 0x8ce01189330166 0x285a126c829124d 0x932142c7db06f6) (w 0xc48385d1063e 0x8cc0598119127e 0x1d6c5e440b38046 0xcbc493411981da))) (q (q (w 0x8c05989248467 0x40c08489448047 0x93618d894c8167 0xa9e00285750046) (w 0x9f21afc32712c9 0x9841e4c2d705c2 0xcac44443ff8cfa 0x8c234c31b0887)) (q (w 0x125e193894088df 0xc4ac8909114e 0x20340e988ce8a37 0xc6c153851a8b4f) (w 0x142d1857708de 0x8c18d894d0046 0x11be0f880c0854f 0x8a28dc1e51199)))) (q (q (q (w 0x3044a045a98886 0x22b45548909115a 0x38544af45ab8ba2 0xc2d545f9949a) (w 0xc9c2d482a70b57 0x7dc4a046958046 0xc9c2d482a70da7 0x1ab44ac42a78046)) (q (w 0x242438dc9410b53 0x1a542bf87cb8006 0x8c19382a7000a 0x2f2002c0230636) (w 0xc34184873f0432 0x34d2011c75d06f2 0x11c44a042a78f8a 0x222a225c9590896))) (q (q (w 0x112c2644695923e 0x39cc49281b9054e 0x4fc613444b8372 0x20063e28795054e) (w 0x1f2a402c6ad127d 0x3722225c8010896 0x39cc00f8043027e 0x3642848cdb0a2a)) (q (w 0x13e42258bed1bee 0x249209fc7650e9e 0x14140813f13ae 0xfc367413f8886) (w 0xf540dc88ed1142 0x1e5410782a701da 0x222c34a85750f8a 0x13243a784f9110e))))) (q (q (q (q (w 0xa063988be2841f 0x83e08e831b041d 0x1d3c27c82790a15 0x4fc18f820e84f3) (w 0xc484413f800a 0xa9e0f488ac841f 0x25042d4c5a91282 0x83c22585750aee)) (q (w 0x16a63e285a88897 0x212a367c4a90f69 0x37dc07685df0372 0x16a23e5c5d10a22) (w 0x173a2d4c4f915fe 0x200664b8b61095a 0x2502427c5851971 0x45c10787cb0b52))) (q (q (w 0xa9c35645a997da 0x2504001890912b2 0x112c2d485750aee 0x12bc15880b4854f) (w 0x1f8451681b11502 0x131c454892102d2 0x1f4430883b038e 0x17440ae8e7700e6)) (q (w 0x2d2225c1dd072e 0x244205ac4af0022 0x177c2ed842b0896 0x242c46485150a22) (w 0x13e4285850901da 0x6c42a980b48857 0xf840b58837145a 0xf0c69882db1ab2)))) (q (q (q (w 0xdcc47c8a55077a 0x246c57f89f31152 0x1df41898903120e 0x1f143e789231242) (w 0x7c3fa842b0f82 0x13e4285850901da 0xe5c04b87650e9e 0x2d648588c903ba)) (q (w 0x1c0449087cf0ded 0xb0c3948d410d92 0x38c41de8a270d36 0x248c45487dd06e6) (w 0x2d42b585750aee 0x49c464839703ba 0x2fb408b81250242 0x4fc15380031216))) (q (q (w 0x45c3e540b5800a 0x2cdc62243bd97da 0xf863e287c11d06 0x18444538aff050d) (w 0x1f3c5f6812507c2 0xf8627c83bd0f82 0x3bd4215c31b127d 0x494453880d118e)) (q (w 0x17442888bed022e 0x2d41f085770aea 0x112e002813f054e 0x3bd2257c6c91449) (w 0x2b922d4c8af0b4e 0x3ac43d087150566 0x18463ae86b509b2 0x17362e285cd1971)))))) (q (q (q (q (q (w 0x13e42e68b7d06fd 0xef468e88cf0e9e 0x141538bed024a 0xdfe09f80b50896) (w 0x2b941e486dd0e21 0x1e7c3d0847b06ca 0x1f2e3ae877d0d6a 0x9f42b08399068d)) (q (w 0x2b142c8873915ca 0x17341bf835b097a 0x34ec2d481830f96 0x25bc3e085d10a22) (w 0xef468e877d0f9e 0x2fb409288cf022e 0x1409f82a7016a 0x169c425437f8896))) (q (q (w 0x142c57f80ed115e 0x13e4288837f124e 0x49408b85d10e9e 0xa9c05a844b17da) (w 0x63a05ac005027e 0x249a0c7c0031bf2 0x15dc4b8818f0636 0x112c05a856b0aea)) (q (w 0x2d609f8005054e 0x21920c7c32704f1 0x79c4ab8a35098e 0x2a2c77a87d90372) (w 0x24943be85d10a22 0x256448488ad022e 0x4c008801484f3 0xc7c13c42a7801a)))) (q (q (q (w 0x15d42b58bed0006 0x4f405a818f0aee 0x2d41938005027e 0x4fe5c98888816b) (w 0x146a0c7c00517d9 0x25044928bbf0236 0x2d40c7894d1112 0x37e441042798992)) (q (w 0x132413c811d110e 0x2efa13cc0b5000a 0x2504492837f83ee 0xf2a1dec20f129a) (w 0x23242df8397158a 0x7dc3f18117024a 0x245c485890717da 0x2efc42543cb8006))) (q (q (w 0x28ac2888df701da 0x14542028bfa8897 0x1d943a784f90a12 0x233c0ef85f90852) (w 0x45c092844b12ca 0x3c0445d444b97da 0xdfc4e8857f0512 0xdfe2b585111462)) (q (w 0x5c03881691099 0x22bc744815d14c2 0x25c4286857f01da 0xff44b48eff080a) (w 0x1d943a784f90a2a 0x16fc08b856b012e 0x10a409288cf03be 0x10160b48a60802f))))) (q (q (q (q (w 0x12f63ae8ae50f45 0x233c0ef80170bf1 0x25940c78117024a 0xef41e5844b06fe) (w 0x5e00280b504f2 0x1e4428a8d5b1259 0x13e46fb80ed1072 0x15fc04b87650e9e)) (q (w 0x1f0c6fc8286831f 0x22ac4048349031e 0x20a406087e3127e 0x5c54f89271266) (w 0x1413c83bd0796 0x3061a08017816a 0x25320c7c5bf12b5 0x1e240e84279863e))) (q (q (w 0x100c470831f0f8e 0x35f422d860d0d3a 0x1e4423b877912da 0x3ec1aa87fd0f2e) (w 0x142c28480d904ea 0x10c1fb813d012e 0x13e43b2874f0a2a 0x253206cc7c717da)) (q (w 0x22ec77a8aab1bf2 0x1c4a0e8c511122e 0x19cc36a8e4104aa 0x7ac4a884b302ba) (w 0x251c45683fd086e 0xd563ef806b07ee 0x255c0ae84c51d49 0x22b41aa843703d6)))) (q (q (q (w 0x64484806b128e 0x25c07685071d72 0xc2bf8043027a 0x19bc31e4019822e) (w 0x305c59f876f0dc6 0xff410c8e2112a2 0x1ac4a38b27115a 0x200c001890907ee)) (q (w 0x1d3c27c80190a1a 0x101200cc57f022e 0x284c42983558b7e 0xd5446a437f822e) (w 0x94460b43559086 0x19cc36a8e3d1c82 0x12cc2fe85bf11be 0x1f7c1aa83fd086e))) (q (q (w 0x16c03583f706fe 0x45c0ae807100f6 0x10dc2df827a84a3 0x9442de88a5118a) (w 0x94608b815d00b6 0x1ec43a894310d5 0x6213dc0710102 0x45c00181d1063e)) (q (w 0x2fb427c87650a2a 0x24aa00cc0d90afe 0x298403d807102d2 0x152451041d182ba) (w 0x24ac4b68071125a 0x3b408181090a1a 0x25c3a784f903a2 0x48446585bf03d6))))))) (q (q (q (q (q (q (w 0x24cc4558925024a 0x15ec2b78019120e 0x10c06c856b0afe 0x13e45f681170a2a) (w 0x189200cc0030eca 0x74660b80d98cde 0x1d741fe821912a2 0xf546228947164e)) (q (w 0x10c094819f06ab 0x9d407d85090a2a 0x10e3b2874f09f2 0x348c2d88ae704dd) (w 0x1f2c4a8876f1c46 0x251c4ab877d07fa 0x10c6fb412992b2 0x10e08b813d00d6))) (q (q (w 0xfdc4ab8a6f0251 0x83c5be80428253 0x10e5f6874f09f2 0x64c48c86af15e9) (w 0x161c52881011222 0x2b142ce8ae50b02 0x1d743ed85bf03be 0x2372080c9231192)) (q (w 0x278a13ac8d50326 0x8641fe8c1701b2 0xf5462789a70ebe 0x27341bb8a0281b3) (w 0xdfe3ed85bf03be 0xff410c81d10f79 0x74627c88d504ea 0x7442df895b06fd)))) (q (q (q (w 0x1ac06c875d0fb6 0x145407683d50202 0x10c092850b0a12 0x13e413c8bed022e) (w 0xe7c00187650e9e 0x2d400b80c10032 0x316428a4043800a 0x1d6c35e86270c12)) (q (w 0x14241ea8b25042a 0x241c3b2874f09f2 0x1dbc625893f0006 0x3b456288e918b2) (w 0x142c28a85bf03be 0x2fb408b81251196 0x24cc49f87db124a 0x1d3c27c8043120e))) (q (q (w 0x30400c80030eca 0x10e00280b5002e 0x406271867d0e25 0x1d9427c81290a29) (w 0x182094c7db041e 0x48c28a83f906aa 0x4a4375837f119a 0x1ac4ac89eb128e)) (q (w 0xe7c3b2874f09f2 0x2fb408b820f012e 0x5c00c804304f2 0x48e0608005016a) (w 0x164094c3f70a29 0x1c411d825d0562 0x29641828ae511e2 0x41408689590eba))))) (q (q (q (q (w 0x83c5f681170246 0x9e42b5876509f2 0x5c06080190086 0x280a091c005016a) (w 0x28dc2df81df06b6 0x74649188c90fb6 0xfe45ea89df04a1 0x2c3443e850d00b6)) (q (w 0x1ac72a80d902ba 0x74404b874f09f2 0x77c001856b022e 0x2c0c51040d9988a) (w 0x11d42b8807112da 0x43428688c710a2 0x364076810b020a 0x25c3a784f9188a))) (q (q (w 0xc2b5811703a2 0x63e3ed818e81b3 0x23741ed8d690a19 0x2a5c0c788a511aa) (w 0x1df455b874f09f2 0x25b4030418f8fb6 0x23542be857107f2 0x1ac0c7837f114a)) (q (w 0x15ac04b874f09f2 0x63e3ed877d156e 0x1df454b85bf0811 0x2702107c56b0fb6) (w 0x94645288d50ae2 0x2adc04b8187041e 0x83e1ea87db0efa 0x1154228867b1c65)))) (q (q (q (w 0x280a13ac0870a92 0x9d412885bf03be 0x3b428683d5041e 0x28dc3cf8ab7031e) (w 0x3643be875d0fb6 0x49c28a83f703a2 0x2fb408b81250242 0x1d3c27c82790246)) (q (w 0x25c1cf80030eca 0x2d400b80c10032 0x366021856b000a 0x13e41fc89c100c1) (w 0x2492030c5710e9e 0x464737412381b2 0x1dbc4558bb1050a 0x15244968c5900c2))) (q (q (w 0x77c2fd8ac50a2a 0x48409388cb0b7e 0x2fb408b8123024a 0x24cc49f877d0fb6) (w 0x64021856b01b2 0x13e400b80c1012e 0x2d400287650e9e 0x1405a824c800b)) (q (w 0xc6c2218004802f 0x30c42d54019800a 0x6400b800509f2 0x1c6a021c0050636) (w 0xc6c00189090da6 0x6400b80050086 0x66008826e802f 0x160028327002d)))))) (q (q (q (q (q (w 0x84404e873f14c5 0xc240ce830d0046 0x6c200bc9f90eba 0x1562011c1b3009a) (w 0xe3c011404382d6 0x10c0cc40238086 0x1224173809c809b 0xe3c0268195076e)) (q (w 0x146c4a640438086 0x1863f48268809b 0x29fa05ac0df0361 0x3063ae836d17ba) (w 0x220c33d880b04cd 0x4bc0ae40d98432 0x4ac202411980e2 0x8ec038825c8243))) (q (q (w 0x99433c82288247 0xf74761412784ba 0x66610c83c6831f 0x25ba0e8cbe71cdd) (w 0x10ca107c95f030e 0x269c4d288b50fce 0x12cc2f1425192be 0x9be4a9800484d3)) (q (w 0x32a213ac10b14b5 0x347c28689d501da 0xa143af89d4850b 0xc7c13742859a3e) (w 0x230411689ca86ab 0x1a2c3c6857f0aea 0x2df4238435b8d22 0x34044f4837f8ad6)))) (q (q (q (w 0x13e41aa896b06b6 0x24e4001891d0e9e 0xc9444e435b800a 0x272c28981f7077b) (w 0x24743e387c512d6 0x9bc00289390006 0x61c1de43c78f82 0x37d414289a107aa)) (q (w 0x388c39389dd05e6 0x1f443e989e51396 0x1a443b2874f09f2 0xc48e868f0d1a) (w 0x27a43be87c104de 0xa160028939078e 0xa144b586370779 0x24741ad83c713d2))) (q (q (w 0x9bc00289390006 0xf8422542858b36 0xd544b58d010ad6 0x47444e835b078e) (w 0x247449c826f050a 0x294a001c003000a 0x1d94001895305ea 0xe00284f90e9e)) (q (w 0x188c002c8fd0069 0x22ec07a889684df 0xbce2cd8bb8850b 0x2d4217ace790365) (w 0x29e40214355842a 0x18fa021c36b13f2 0x2c3c652435b8db2 0x168c72c43bd84fa))))) (q (q (q (q (w 0xba40a187ba878f 0x1bc66241438fc2 0xf2e3f28a9680df 0xf8635786790c41) (w 0x9f21fcc37917a5 0x19f4541440396a2 0x374a202c08714de 0x7dc03044098cea)) (q (w 0x19d420b8d0880c3 0x2f0c60884028867 0x98c13382ad15ca 0x864043867b0807) (w 0x2b9439c88788897 0xeda23ac309061e 0x2cec5c144c983da 0x1ec03888508a0f))) (q (q (w 0x146e6b186208a1b 0x15660858b3f0611 0xd941b6847518b9 0x11d618787390612) (w 0x358a201c2190805 0xc631286210062 0x15be39a8739061e 0x9f2204c0750811)) (q (w 0xc3418482f70422 0x1ba2cecb3f0afb 0x1d54769406f85be 0x1b3411a862e8b4f) (w 0x16a63518ed4846b 0x4a2d5c12b1255 0x249a2dec5830b12 0x24aa2dfc8ab06e6)))) (q (q (q (w 0x312a2f1cbcd16ea 0x2e3c70145f99aa6 0x1b843b78dae8bfb 0x1b7416b8c1a8d1f) (w 0x1ac41f386228d23 0x1b4e2438d248d7b 0x1c6e7108c110061 0x2022393c2191c35)) (q (w 0x1ef61b6847102ae 0x36a3e5c6dd1641 0xd6a06dc5830b7a 0x1cec3c0827d1662) (w 0x16042c386988b7b 0x1ff625986fa8feb 0x1efa11cc12f0471 0x188a401c1b51cf2))) (q (q (w 0x203633d821b07d6 0x1610d83eb000a 0x1892414c07111e1 0x91239ac7290e6a) (w 0x99c1318861855a 0x2296255845090f3 0x229e173866f04cd 0x61a460c1cb1bc9)) (q (w 0x61e2718a6f1572 0x1c52464c3991645 0x1d6450648d589b2 0x2ebc40440f981f2) (w 0x7a45d783c091b7 0x236e0f488da91c3 0x236c1ca82d3077d 0x19ec60948db83d2)))))))) (q (q (q (q (q (q (q (w 0xb7c16a827c91d3 0x1f541688dd485ab 0x162c1bd8a588fab 0xdec1e48d4491eb) (w 0x3bf43cf436786ce 0x23f63ad86bb07ce 0x2802427c58d109d 0x24ee3dc891d9202)) (q (w 0x1df43db84ad192d 0x63e1e2818e92b7 0x28024b6c55b0031 0x2b3c52883bb0526) (w 0x1ba24d9c37303d2 0xfd422949c18572 0x275e35b8a00939b 0x1c4a4eec90314a2))) (q (q (w 0xdc43d849df8dae 0x18840198e4707e2 0x1d6c357866b0c3e 0x42c18949e78c12) (w 0x1cc0ae431383d2 0x27ae156864293d3 0x18924f9c4b90bb5 0x28363ad861f1e22)) (q (w 0x1b5448189d70e19 0x21c55f49d79812 0xfac1108624942f 0x288602986409433) (w 0x884515c7b107e1 0x156c5608a50946b 0x256c3718c71185e 0x24045008c971db2)))) (q (q (q (w 0x228432d88990eb6 0x1e2444d876f13ae 0x1c52480c0030c8e 0x35641f38d51099a) (w 0x28de310861f0efe 0x293648b8661138d 0x2f6a529c3291779 0x310c4884a5593ee)) (q (w 0x296e405826494b3 0xf0c543873b146d 0x275a51bc6af0eb6 0xf345064a618c8e) (w 0x156c0088013001a 0x121c48e8c9712b6 0x18243b78a2714a2 0x191c5308a550eb6))) (q (q (w 0x298e3718ed8941b 0x298452a891d185e 0x2bfc4624a0d941a 0x2bfc45e4a6589f2) (w 0x299627c8a650cb6 0x29be4e7865b138d 0x236c35681f714ca 0x325c2ad880094cb)) (q (w 0x1d6c3b7891d144e 0x29e642389ce9003 0x153c35681f71001 0x275c2888a651003) (w 0x1b8c31f4a658c8e 0x8a4304876f1507 0x202c5988c9d04be 0x29941b88361185e))))) (q (q (q (q (w 0x299617e8647141a 0xd846178d5914f5 0x19944f086af0786 0x29ee3be86471a92) (w 0x22fc0fb8aff1391 0x29ec48d88db0d5a 0xc27c890114ca 0x24d433089069203)) (q (w 0x24f4332890694cb 0x202c598825e951b 0x1824441821906aa 0x7dc0ee8de8951f) (w 0x28c44ae8c9712b6 0x298452a891d0ede 0x29ec48d4a9b941a 0x318254dca9b14f7))) (q (q (w 0x1b4c5284aab9002 0x1841898a310c6e 0x14444eb8aab0eba 0x31bc4e943138c8e) (w 0x267c49b844b007a 0x24b404382648c6f 0xd841b6880b1662 0x2a6c31b831306e2)) (q (w 0x1e2428889010d2a 0x28d2189c0030c8e 0x279c310861f06da 0x24643ad86090d5e) (w 0x18de3238bf31242 0x1abc10d8a2b0c3d 0x24063ad860907c2 0x298463288011141)))) (q (q (q (w 0x128c27648018a22 0x1c340fb81f308f6 0x1abc53383c10e2a 0x39a444d89d305d2) (w 0x197c31b86471002 0x200621486690cc6 0x127c44c8e670845 0x1c4c3868cf10d5e)) (q (w 0x2cc41748c2f0db2 0x29e24f3c36106e2 0x2284462893d15fe 0xdcc27c851113ce) (w 0x29f461749e786da 0x279c73489d305d2 0x198c32f86371002 0x191c18984290cd2))) (q (q (w 0x19944f043138006 0x86c52248019236 0x2cc452d49e187d6 0xc4e3ee831293cf) (w 0x1ba24f3c08713cd 0x28dc44c4a2b8566 0x246251ac8911142 0x24464888921146e)) (q (w 0x299c44f847b0e29 0x253a44fc75b0d5e 0x332c40f8a458636 0xf041dc81f7113e) (w 0x2fb240fc2e9159e 0x238c53c85a31426 0x24442a7881f113f 0x340c0018647146a)))))) (q (q (q (q (q (w 0xc32c86510c96 0x1c3240fc3130f12 0x1abc509ca5b0572 0x22f44058087185e) (w 0x1e2445488c504a2 0x271a128c37306c2 0xae4080870d0d5e 0x29f2454c08714b6)) (q (w 0x228444c8c2f1016 0x246251ac361110a 0x211c4cd4a6794fa 0x35645338b7b1152) (w 0xc32586590c8e 0x24842a7889e9153 0x19641b08c2f1152 0x28d412880030ca2))) (q (q (w 0x194432c8647103e 0x94618980030c96 0x21c617880b1425 0x221c483893d143a) (w 0xd843c48251125a 0x1964323881f06da 0xc4c001864b0ca2 0x1e2400186511a06)) (q (w 0x195c00142518626 0x275a128c31304a2 0x280453143138ce2 0x28da40fcc2f06e2) (w 0x255c4a7889f8cee 0x2fb408f88a9928e 0x284e00186650cc2 0x27643b7891d192d)))) (q (q (q (w 0x284c2cd8a7b14c2 0x19643328661048e 0x283453d4a138006 0x91c32c8a1306da) (w 0x444214a0d8006 0x132509c013001a 0x29ea026c11f0236 0x191c4888a610c96)) (q (w 0x28de4eb8936946b 0xc4e4a3831312a1 0x191c325832b146d 0x25f44544a618006) (w 0x28d401e876514c2 0x25f44ab4a618006 0x25b24bec76514c2 0x29443dc895b090e))) (q (q (w 0x1dbc3ad891d144e 0x25b64fa8c630efa 0xc4be86eb023a 0x1ca469f411d941a) (w 0x15ac28e86b7144e 0x3e62cd8a3701f2 0x191c07c831918c1 0x192c3068251023a)) (q (w 0xc4c63140f98006 0x183432580f90627 0xc9412840f98006 0x22a4375896c92fb) (w 0x3e600180f912fa 0x196c3068a3514a9 0xdfe1bf8a309153 0xc454874f09f2))))) (q (q (q (q (w 0x247475588009153 0x24643be86eb0ca2 0x22a41bf86471222 0x166c3a7800309f2) (w 0x944506811d01f2 0x47618c893481f3 0x18343238a3718c1 0xc64189437f8c96)) (q (w 0xc306864b06fe 0x1944348893c8627 0x207c3f889371266 0xc64483892d1156) (w 0x1d3c00184f9023a 0xdcc58b8c2f0626 0x207c4fa411d86da 0x2424405894f14fa))) (q (q (w 0x191c6178313023a 0xdb41b08a0d0006 0x274a07cc25101f2 0x3e208ec9d90ca2) (w 0x1b6461740f98fba 0x287417489010e1a 0x1e2463a893d126e 0x2a1c6ac43138c8e)) (q (w 0xd8610c871a8633 0x195c128832b0625 0x1e24681865f0c6e 0x3e421486630cd2) (w 0xf44ec42518006 0x9443ae836d06c2 0x197c3238d030c6e 0x10a400186690cc6)))) (q (q (q (w 0x32e207cc78901f2 0xf0c386877f0dae 0x187c14a828d0f62 0x1abc30486211c5e) (w 0x259c4b789690eb6 0x91c33086650cb2 0x34644c642518c8e 0x86c1f884790902)) (q (w 0x1d6c30483e10c3e 0x25bc4b389690d5e 0x10a4331865f0cae 0xc4e128890b0c8e) (w 0x17344678df91281 0x1b542cd8eb106ff 0x257c3be86471c46 0xf8607c80030626))) (q (q (w 0x22ba1b3c367109d 0xf0c2b5836715fa 0x192c4b38a0b0d5e 0x1e2427c83e112d2) (w 0x242c49386470e9e 0x3e4001877d04a2 0x2cc454143678dd6 0x2bba1f0c76f04fa)) (q (w 0x1d1c2828cb907ce 0x103c1f083f185f6 0x18244f0884d06aa 0x25a43ad88e90ede) (w 0x25bc32d865112ce 0xc4c4af877d06ce 0xc32382511216 0x13344ef425181f2))))))) (q (q (q (q (q (q (w 0x136435a87148627 0x1e041e483131972 0x166c1bf43138efe 0x25a418986111c46) (w 0x197c325890b12be 0x3e400186470cc2 0x1334385431384a2 0x1dfc13e8cb90db2)) (q (w 0xd9e35783c3150e 0x1c2c386843913d5 0xf9c1b38ae50db2 0x25a43048ea10c3e) (w 0x191c334865912be 0xffa1b3c6af0eba 0x1c3438a8ce5088e 0xd9432b82d712be))) (q (q (w 0x18241e1896915ca 0x86454486210e76 0x259c35783671216 0x3e400186470626) (w 0x18fa189c2510eba 0x32e413e8b310dca 0xd9e399877f0f02 0xdfe485844b1115)) (q (w 0xf543a7886d0f45 0x2d441b3875d0332 0x666304821915e2 0x2d440cc836507c1) (w 0x259c4b482190c12 0x199432d86511216 0x13e4128831312de 0x66607c80030c8e)))) (q (q (q (w 0xc3c4865b1a05 0x1bac68142518332 0x21320ccc1990f12 0x23a420783e107e2) (w 0x27841aa877d0ede 0x242c4af89690c12 0x25bc33286630ca2 0x9444b3875b0332)) (q (w 0x3e607c80030c8e 0x9f20ccc0750865 0x5cc2b442518d6e 0x261a0b9c72f0e56) (w 0x19ac2ee43138732 0xd9e14f819486cb 0x2d82066c4cf0199 0x16343cf43998dd2))) (q (q (w 0x11f45ca43f18d76 0xe664ad839887ff 0x3b5a1ffc3ff0f3d 0x4245a744338d96) (w 0x17762b18180888f 0x2e9a31bc48b1d79 0x170441f46918a86 0x1af633b86bc8dcb)) (q (w 0xf6238dc7db1a45 0x1f8c74b43d98cba 0x1f963f288f6907f 0x2862436c5471481) (w 0x1d6c1f848a98ebe 0x23de2e58aa687e3 0x2f62480c7691bf9 0x1d3434947cd8f9a))))) (q (q (q (q (w 0x18663a986188d27 0x8d21decb3f0779 0x1fc00242358ed6 0x61e2a48186800b) (w 0x279a3b5c7e113ad 0x1d5472549098cea 0x1da63b489809223 0x2fc21e2c3c51059)) (q (w 0x16e45e8476d8eda 0x20b63f18f0e8b73 0x2c201cc7390071 0x208444240b1801e) (w 0x22163ee89b29043 0x16a22b7c7290add 0x19bc54745a98d16 0xd863af836092db))) (q (q (w 0x185a219c68d0865 0x1f1477b46178eae 0x5e1bc801692fb 0x29ca01fc74d007d) (w 0x24024c0c75d06f2 0x75403749018c9a 0x7560f98dce80df 0x2c22dcc5450b71)) (q (w 0x40c09040b188ce 0x10e0eb80428243 0x8a3dec7dd0f79 0x196c01f402383ae) (w 0x75e2bb85e4807f 0x9424c3c3db1765 0x1e063d1851d0f02 0x1b7c389498d86f6)))) (q (q (q (w 0x23ac1e046df899a 0x132c00648eb8f42 0x32d452849b389ae 0x5b60b681b093af) (w 0x11420c6c18d0359 0x36fa0d6c1671946 0x156c3dd49df8b76 0x18443868591055e)) (q (w 0x260c54b86af0cee 0x1df41e18ae50dba 0x2b406646118fb2 0x260e07e88ac819b) (w 0x39f41cc83370739 0x27ae0fb8c8093cf 0x246a2becae50af9 0x24666a489190c96))) (q (q (w 0x246e48b86591391 0x282e32886591241 0x245e48b8665139d 0x28366218ad714b1) (w 0x138c57286dd0e15 0x1df43ec86110786 0x27bc07c46118d5e 0xf2458483e09433)) (q (w 0x24d432589368793 0x14242b58de2943b 0x325a51ac74f09f2 0x315c07c4a37866e) (w 0x15ac1fb81d09483 0x1d9427c850b0a2a 0x29043ae8a190e9e 0x388c2cd876f1206)))))) (q (q (q (q (q (w 0x3e20e8c77d0fb2 0x1d742be49038682 0x21c2538eda8afb 0x240c2be8b5d17ce) (w 0x3b45208a190a22 0x1dbc3be87d91c46 0x192c44d41d183a2 0xc7c75444a79132)) (q (w 0x3e400181d10afb 0x2a241ea8a3483a3 0x28640e88a410432 0x2b94657827c83a3) (w 0x192c4cf49038eba 0x195c4e94a358cbe 0x33c24ceca35133a 0x9dc36c8b5d1db6))) (q (q (w 0x476637811c946b 0xc0e8831f18c5 0x196c4624a5981f2 0x1f4c4e74a61917a) (w 0x194449b4a638fa2 0xbec1a34a67927a 0x16ae09785aa94f3 0x29645208efb06e9)) (q (w 0x21c4d24a7b9432 0xc7c4fa4a7d9142 0xc07c8a7b1507 0xa44144a7b83a2) (w 0xc7c1a084031c76 0xc32380f906ea 0x29645208a7b01da 0xc07c8a831432)))) (q (q (q (w 0x19444cf40f983a2 0x1dfc3cf41d1934a 0x20a640f8a268807 0x389a4cfc751125d) (w 0x34a50cc5810b0e 0x290605681b50942 0x207252cc2af04f9 0x25221a5c34b06a2)) (q (w 0x29ee192835181f2 0xaaa543c95b1431 0x29ec44942a5854a 0x11842e742ab81f2) (w 0x13fc7724a8988ba 0x1914258805889ff 0x128c008441d883a 0x1d6c1b24a8f88f2))) (q (q (w 0x277640f89dc86cb 0x1fca54dc0871599 0x84418543df87be 0xdc450080a08fe7) (w 0x2a9e26388748143 0x2aae13882730739 0x2ade3be839b1cdd 0x388a55cc77f152d)) (q (w 0x8c46024ac18b62 0x1e066178780959f 0x8ca56bc4cd08ad 0xdb439342338656) (w 0x74673481d08e4f 0x29fc10c873f0615 0x2af44454ae786da 0x2bbe26585f6957b))))) (q (q (q (q (w 0x27744d78acf1291 0x2bd607c89130f82 0x3e457a8a5314d5 0x2bf618d892e95eb) (w 0x1f3c4da8af5007a 0x252407c87d312c2 0x19cc3b54af581f2 0x2bd44d54b03935e)) (q (w 0x2bd607c89ad132e 0x2bd2347c5bb0d1d 0xf7c2174b0d9de2 0x1b44679849509fe) (w 0x2404602876d0552 0x20d458183fd0c0a 0xe7c3eb885910ae 0x1d9407c89770f12))) (q (q (w 0x2582154c6eb0cbe 0x174407c82a9063e 0x224a154c0f91292 0x3e403083df864a) (w 0x1f444b08afd07fb 0x2bd458682a9136a 0xaa607c8997135a 0x252224ac32b125d)) (q (w 0x240a154c0f90552 0x166c3b444ff9c32 0x1b744a487bb0462 0x27741e189af185e) (w 0x25844da877d123a 0x1f043e987cf0cd2 0x3e44cb82a90eb6 0x8c607c89ab1226)))) (q (q (q (w 0xba43be867914e1 0x1f3c4b089b5143e 0x18343e087890fa6 0x3e44d582310eb6) (w 0x1b4677882318552 0x1d6c5738727150d 0x211c4498495123a 0x8c415480f90f82)) (q (w 0x13446a347278da2 0x287c6f186791432 0x1c9c4b087d1136a 0x18343e080f90f12) (w 0x8c636882310552 0xaa607c83231225 0x2522368c0f91292 0xf449787278636))) (q (q (w 0x1b444d587cf136a 0x3e44d58d2101f2 0x1ee23b4cef10da3 0x389c3c085b10e52) (w 0x1f9410386dd1432 0x1df41748a5d0202 0x40633e84e31586 0x25843b6c31f1291)) (q (w 0x8c43e081010f03 0x40607c87690da2 0x1b443b483fd1291 0x211c449849501f2) (w 0x4044da87d112c2 0x40607c87690da2 0x224a0c3c1f7030d 0xa6c6dc4231892a))))))))) (q (q (q (q (q (q (q (q (w 0x71c42d40d181a2 0x14642df43fd90fe 0x146633e8266892b 0x1a5a2dfc7e70ba5) (w 0x153a2e9c68b0d1a 0x1b9c160454f8fba 0x1a5e32f89668d1b 0x1b464ab8663128d)) (q (w 0x1da644d86511141 0x1f5e4b4864b12cd 0x1f9649b86571259 0x20d644d86571121) (w 0x215e4b7865112d1 0x21664b7865b12cd 0x3982111c02d0445 0x3242dc7db156e))) (q (q (w 0x2d7a266c4cd09b2 0x1c44a2490185ce 0x19741ed8d6a9207 0x16dc2a1853692ef) (w 0x104c33a864093bb 0x279426085d294e3 0x185e1ed86168ba7 0x30d24f2c3db1a3d)) (q (w 0x1cbc29b46d78dae 0x2ade6bc83cc950f 0x2b0e1dc83471ab1 0xa0223bc4770d55) (w 0x15c12142818e56 0x32ca355c63f0c7a 0x62c0bc4ae78fb6 0x2bd60d080e50672)))) (q (q (q (w 0xa7c14c8a090069 0x10e422083cf04e6 0x1d6c29b8e5f0d86 0x2bd43d1851d0e52) (w 0x258257ec0e50342 0x3e4581c893065e 0x2c5e1978894961b 0x223439a822108d5)) (q (w 0x23fc29c8439087e 0x10fe58b89628873 0x2c3427183ff0872 0x6840ba85f703be) (w 0x7940ec817706fa 0x1e8c3cf829d0bf6 0x9f20ecc77f0b02 0x14e43b98ed10582))) (q (q (w 0x1bfc21f8467111a 0x68c0ec84ef0e12 0x119c0bb81a1034a 0x7940ef8b0d08c2) (w 0xa742fb85fb03c6 0x1dfc2c0879f0f46 0x5dc42d856882ef 0x10fa0bbc5810efe)) (q (w 0x1cbc2b481a10a76 0x77c58681770e52 0x16042fd877f03ca 0x1f4432d86fa82ef) (w 0x6864dd89c305a2 0x1a6c0d08afd1119 0x1cbc2b4818b0a3a 0x12cc2308b950e52))))) (q (q (q (q (w 0x2c5a0d0c77f01f2 0x1d6c3d1818b084e 0x138c07c877f0342 0xe7c2fb84e503f6) (w 0x6860bb85810bf6 0x1e8c19c8a0902c5 0x14ec29c87290882 0x1184280842715fa)) (q (w 0x17dc27181770efe 0x3bc20d1c5810bf6 0xce40bc837d1286 0x1ca43d183ff1d3e) (w 0x186c60b41a5873e 0xffc74f874706fa 0x1dfc23087a30f3e 0x1d74193893083b3))) (q (q (w 0xbe40ec41e381f2 0xce41be8a0902f2 0x1dfc23087a31d3e 0x11840d281e30aca) (w 0x7ac1cf85810efe 0x112c77841a589c6 0x3a7c0ecca3706fa 0x1cdc39787a307fe)) (q (w 0x7ac0d181a50ad2 0x1dfc230839f0342 0x17dc27181770bf6 0x68c55141a18b02) (w 0x68e2c085fb0ba2 0x24c20d2c3a5192d 0x22543bf8a7f0656 0x78e07c858112c6)))) (q (q (q (w 0x79644383251249 0x1a4465942d188d2 0x6840d181e306fb 0x17dc27180f908ce) (w 0xdf443841a18b02 0x119c27184e50342 0x68607c85810bee 0x5e429c800f0849)) (q (w 0x10920d1c33915ea 0x1ca45b441e39cbe 0x388c0d1c1a30f46 0x7ac0bb8501084e) (w 0x17dc2fd81f509de 0x11842c0877f08ce 0x33ec4de437d8342 0x1a6c1e589bb1c46))) (q (q (w 0xc9c498875d0f3e 0x26644dd865f07b6 0x13bc1e5837d12c6 0x11842338e0903ea) (w 0x16042fd85f70efe 0xdf60d0874f01f2 0x1e8c3948d4f1119 0x17ec28084270316)) (q (w 0x16043bf8abb02ee 0x10fe07c843e8873 0x5dc2fd81fb0872 0x16042fb84e906fa) (w 0x1dcc6cd85368897 0x109c32f83db0346 0x224444a88990a02 0x5dc2fb84b308ce)))))) (q (q (q (q (q (w 0x1dfc1e581a101f2 0x16042fd844b03e2 0x39409c456586fa 0x68c3b9888d1cbe) (w 0x1dfc2338501084e 0x16042fd81f102ee 0x19432f8cba8c37 0x186c43889bb1332)) (q (w 0xf2c274844b0aca 0x16042fb84b30efe 0xf2e0d0837d01f2 0x1474139875b0d85) (w 0x39457a81790f46 0x109c0d18773111a 0x7e40f7843f0a02 0x6841be83cb09de))) (q (q (w 0x17dc3bf846108ce 0x6860bb85810bf6 0x1b0c274861b03f5 0x1e8c28e82730eb6) (w 0x22340728af502f2 0x118423381a30ee6 0x16042fb85fb0efe 0x10e4213850102ee)) (q (w 0x68c71184ee82f3 0x109c0bc81eb03ea 0x1dfc23084670a02 0x5dc2c085fb0bee) (w 0x1604704878082f3 0x30449741a38342 0xcbc19580ed12c2 0x265c08d8065028e)))) (q (q (q (w 0x235c449886f1352 0x7e458140c18b02 0x6e40bb81a30182 0x6840bc85810bf6) (w 0x46e19588928183 0x3bc20bcc3391411 0x8c2035c1fb00d6 0x5e40358a7f1c12)) (q (w 0x17ec2b48af50316 0x3040d084e502ee 0x1dfc2c087a30bee 0x5e60d281fa80d7) (w 0x5e40f88a8b0465 0x7ac0ec41799126 0x1ac39b81791c12 0x11843d183ff1d3e))) (q (q (w 0x13940bb85fb0efe 0x16042fb80c109c6 0x68c08d406b8342 0x1ae0d0806b14d6) (w 0x3bc2060c771107d 0xcbc19a411b993a 0x1adc1b8851c82ef 0x24bc07c893082f3)) (q (w 0x68e07c88488343 0x147462483710445 0x135c1f386bb091a 0x16d457741a58fd2) (w 0x7be1ed8cfa83b3 0x36fa0d2c5870349 0x389a0fdc5430b6a 0x59a111cd3d01f2))))) (q (q (q (q (w 0x1912118c1150116 0xdf63b985370e82 0x128c1e5c7711b5d 0x8c400685b50bfe) (w 0x1fa46e88133025a 0x162c2c3854503ee 0x4421242318b02 0x8c470943ff893e)) (q (w 0x8c63f4854503ee 0x1fa42a281f71c25 0xf443b88536884f 0x440098439879e) (w 0x151426985e709be 0x17fa21fc5810b0e 0x1fa42a281f70b6e 0x109c21f82308897))) (q (q (w 0x25744f542318896 0x8c63f481f70462 0x8c2213c5af00d5 0x1ca45434231908e) (w 0x112e169825c887f 0x34ac26fc77113b9 0x34009801107a2 0x109c1188bc503f6)) (q (w 0x7ee3f481f70a8a 0x326a118c74f133d 0x1c5c3cb45658e66 0x106471e458b8f26) (w 0xc54845e78dc2 0x33844b7461b9262 0x24f235dc95f12ca 0x16dc1d146c399c2)))) (q (q (q (w 0x20c49643a38ee2 0x15c76e470990c6 0x19cc2de4793985a 0x20fe34d858a8b7b) (w 0x216e39c87450a6d 0x23fe1e783d10a6d 0x252a4cfc5751091 0xc4b1435186a2)) (q (w 0x1de42d449dd92c2 0x15e466b87910b53 0x16a63bd85a893d7 0x28263e48101136d) (w 0x240a51bcd9114d9 0x3e44d5490380f6 0x202c441867e94d7 0x29b612e826305d2))) (q (q (w 0x2a1e2e385c10d31 0x151c2278e39156d 0x2a2e209877311e6 0x17fa1b2c6af06c9) (w 0xc4244ab78a8a 0x2bbe2db83ca9577 0xf0a3f8c74f0fe1 0x3a4257ac77d0fb2)) (q (w 0x6d43b884ab0962 0x39e07980e695fb 0x1502079c5c915f9 0x1eec39e86db084a) (w 0x10922e4c7710f72 0x3b40b34afd893e 0x2c36649850a9607 0x2ada58bc5a50bb5))))))) (q (q (q (q (q (q (w 0x27fa55bc7e30b6e 0x18b21ebc3d70d46 0x23c2022c62f008a 0x1d2c59c462f8646) (w 0x2e8a591c57513ff 0x2c3259bc57f1926 0xf6c3c74b0d8e9e 0x2cee3e18b398d3a)) (q (w 0x9a25a0c5cb0a81 0x9a629b84510b36 0x35c25a7c31f11e1 0x15ec1eb4b51871a) (w 0x3bc07b87fa96bb 0x3de1b582a681df 0xa9e1dd8a950781 0x191c32d8ae11a29))) (q (q (w 0x1d7c68a4b5f8dd6 0x176a5afc65b16be 0x267c4284b698aea 0x20ec26087bd0bb6) (w 0x23c42a383231086 0x32e41e883cf0a7a 0x1f3c2cd8771169e 0x16dc757805d1256)) (q (w 0x2dee235846508be 0x6e44cf86ad10a1 0x32e42608ce10bb6 0x3abc3e7859b169e) (w 0x11ac232845f0b6e 0x9a40dd8014933f 0x267c5098087158e 0x149c47883231076)))) (q (q (q (w 0xf3402e892b16f6 0x234c3b883d1079e 0x16dc75787cf0b96 0x11ac2328b4f1972) (w 0x3dc710426988be 0xfc2f28d150376 0x20ec23888510aea 0x130418d83231256)) (q (w 0x210c42488f10f9e 0x151c50a814d1d5e 0x9a429b85410a8a 0x32e428883d1079e) (w 0x117c2358465169e 0xc9447840f78ee2 0x3dc134c88f029b 0x20ee658813881ef))) (q (q (w 0x2aea4cfc3971201 0xf341e981a316be 0x119423580f71a7a 0x3de02e892b08be) (w 0x397a0d1c7550f19 0x16bc72f45b58b6a 0x28ce0fb8a329427 0x1e0c3c283c91c79)) (q (w 0x388c36a86730e76 0xe541c143c98fbe 0x1aa55dc33704e2 0x101c570406b8fb6) (w 0x13744aa4407889e 0x1c5c58a49558942 0x43442a47178e42 0x15fc3824ae1820a))))) (q (q (q (q (w 0x2d7e18f894a962b 0x2dee038807b10a9 0xc0e3aa87230605 0x1c8e3ab8a430a11) (w 0x32a20cc4190dad 0x7b436bc0d5094a 0x145e2d185169487 0x14e25c1cd930a71)) (q (w 0x35da256c4a9095a 0x1f142f24a219442 0x6062b08180970b 0x1a961ac86a50b15) (w 0x672090c1d30241 0x23ba0cbc19716e6 0x71c74c4b73805e 0x16bc4464b898f8a))) (q (q (w 0x2e3e174825e8b5f 0x203422c84d715c5 0x3fc1b04ae387d6 0x2e4e1b688d081ff) (w 0x23525cac7df19f1 0x4b429e46b98d72 0x34ac206800c91ab 0x24ac5798b309737)) (q (w 0x3ad43b9835514e2 0x299c3ad860913c2 0x29c63238c61151a 0x156c250847b0d31) (w 0x4cc096892a8ab7 0x133c4528a2895e7 0xaf413e48a580fa 0x2e9e0d385fe9453)))) (q (q (q (w 0x23fa295c52b1269 0x4d66c28137026a 0x23fe26884dd0d31 0x2f2c74980db0bf5) (w 0x10342098d7a81b7 0x2ece1fb8a249763 0x1c54389829d1451 0xb74114429d866e)) (q (w 0x2ee60ec86989453 0xee25e4c575125d 0x2382515c7b71456 0x68a5e5c1e918f6) (w 0x6ec45541a38e2e 0x138627086988e2f 0x1a641ca87830f6d 0x103c6a186d50486))) (q (q (w 0x3c343b78c090f26 0x196449689370c12 0x191c3308a650cd2 0x90e12386eb0006) (w 0x1a0e38a86d50d05 0x3762532c85f1d0d 0x30bc18c4bd189b2 0x1dcc20c431985b6)) (q (w 0x2f4e3588f0a8833 0x10925eaca87141d 0x299a486cda7121a 0x24f25ecc7e509c6) (w 0x13a45edc92d0cc6 0xc49744e589ca 0x2fc62a28bdd9262 0x361429c844115f9)))))) (q (q (q (q (q (w 0x1652220c00f0016 0x16ac0d7817502d2 0x1dc063806d1256 0x30e23d855b0186) (w 0x3ac39c8c0f0a81 0x5642c9858f02e2 0x24c457985030882 0x232c3e286690b32)) (q (w 0x1b406189071256 0x15ac259808100ee 0x24b402d847b0ab6 0x2b6a061c93f1266) (w 0x1f043e2893f0ee2 0x232c2a38db2818f 0x3ae0e581bf110e 0x32c40accc57124d))) (q (q (w 0x156c1e541698342 0x17920b8c1a10946 0x2b6c3ee89270382 0x31c2b584b30ee2) (w 0x68425181711266 0x5a446541718ab6 0x32c4493416982e2 0x17940dd81c91196)) (q (w 0x22ac0d0856b0966 0x24cc23d86990b0a 0x2a6a0b8c1690fea 0x13b405b886d048a) (w 0x30dc48383c103e6 0x1dc436a80a11962 0x24f449387030dba 0x1f043e787d3018e)))) (q (q (q (w 0x24cc23d81a10ab6 0x1792063c1690fea 0x31c0b84169838e 0x6f42f240c783ca) (w 0x1c1c37f87b482e3 0x299c32c8907101a 0x2bcc2098937143a 0x1dc42a3853b1b4e)) (q (w 0x388c3f081588797 0x156c1e584eb0fca 0x119c2af855d03ca 0xf2e063847b0b1e) (w 0x31d461687930845 0x241a220c4eb0fca 0x249c3f0824311b6 0x12cc273886315d6))) (q (q (w 0x3dc5d78a788487 0x86c11e89091402 0xb9c1338265042a 0x188a2cac8e9010a) (w 0x3b41ea819511a2 0x142c2848091042a 0x1ed446582bd1896 0x249c3f68283078e)) (q (w 0x31840f3876f0b2a 0x24f42788a8d14ce 0x24c427c84410486 0x157c2b081e50796) (w 0x163c2c987c508ce 0x11ec2ad856b1266 0x191c063893f0e96 0xf2449e4243925e))))) (q (q (q (q (w 0x24b43348663120e 0xcdc05d83848507 0xba41e08ec9077e 0x24921c2c927120e) (w 0x70c0328147023e 0x22ac1c288870c52 0x198c49e88ff0b06 0x11ec4968c750cd2)) (q (w 0x17bc2f485ed018e 0x24c412184e510c6 0x221a1c2cc57125e 0x20e21e5c8ab1d1a) (w 0x21c5718b75022a 0x2a3463085830796 0xe1426584e30d32 0x31c49f847b1262))) (q (q (w 0x17bc2f4892f0c8e 0x1a4434c43858486 0xe1414184418996 0x11ec2ad824317b2) (w 0x2ebc06283b68487 0x7b41cb89790366 0x164c2ad85610abe 0x31c2c7846709e2)) (q (w 0x24bc00189310882 0x1792062c47b0486 0x31449341b38f86 0x6cc0de81cd1196) (w 0x157429b8547110e 0x110420989330b1e 0x24bc00189310ee6 0x11ec2ad856b0966)))) (q (q (q (w 0x24f412180c7127e 0x6ce233858e818b 0x2dcc453428389d6 0x2d1c49a8ef100ee) (w 0x24941fb831f124e 0x1dcc446853715e6 0x157449780031262 0x156c259869909de)) (q (w 0x24b449e824308f6 0x17bc2f481e5018a 0xb241658a36870b 0x1bec38f87790ef6) (w 0xb263e1869d0d26 0x24d4304866f1c79 0x12cc49c89290592 0x218c24f84a3091e))) (q (q (w 0x15ac1c28ef109a6 0x31c49f893d0486 0x11ec14180c5125a 0x388a062c0c5018e) (w 0x156c2f688ff0abe 0x1f8449342c9818a 0x232c2f281c11c46 0x1792165c7c50262)) (q (w 0x388a0e6c927039a 0x221c0e683858fc2 0x1dcc3e2888d0596 0x3c3405d8adc8597) (w 0x10bc1ea83db164a 0x9f41fb841f017e 0x2dac4bc86e5035e 0x17940e088cb0262)))))))) (q (q (q (q (q (q (w 0x1dcc3e286eb0c56 0x79c061892d0ac2 0x24cc49782cb0aa2 0x12cc2b5893f0486) (w 0x1b542c9846709da 0x163c2af8385124e 0x314063847b0592 0x3ac2f240bf8ab6)) (q (w 0x2fc273841310c6 0x3142ad856b0966 0x24fc16489330f8a 0x2fe1218bdd018e) (w 0x2f52061c5351af5 0x6fc5c240c58a8e 0x139c27188631266 0x6e45e642c98966))) (q (q (w 0x12cc49985e50b26 0x24f43e18af30a8e 0x31409888cb0592 0x15ac23d8b9b0aba) (w 0x30a165c0c7127e 0x232c16482cb0bda 0x157c2ae80c50262 0x156c2b5849f1736)) (q (w 0x2fc063893f08f6 0x132c6d386988187 0x3162a380c308f6 0x218c6d384cf0d31) (w 0x31449985e5037e 0x232c164893d0f86 0x151c06185390262 0x11ec2ad856b0966)))) (q (q (q (w 0x1efa061c0c7127e 0x15843b8839705ea 0x232c26786990abe 0x23040dc81bd10c6) (w 0x15ac25985e5039a 0x30c443847b0ab6 0x31c49f893d0f86 0x1d8437c40c5817e)) (q (w 0x1e3449386a30866 0x2c343908349069e 0x18a466b86a50a16 0x154c2c1892f1156) (w 0x17b42f784cb0d32 0x24f43e180c51266 0x11ec2b584b31252 0x90c063893f0e96))) (q (q (w 0x31606180bf126e 0x218c49981cb1709 0x221c06284e709c6 0x24fc2b584b30186) (w 0x2940d740c3818e 0x369c02acafd00aa 0x135434c85610aa2 0x72c0de88631196)) (q (w 0x30c23d855b027a 0x2fc2f281b90ba2 0x1b92062c56b0966 0x156465813100aa) (w 0xbb444387e11795 0x17440638592839b 0x249c0e080548593 0x1a642b082c9039a))))) (q (q (q (q (w 0x30c23d855b09aa 0x12cc05f85e50372 0x15606288870ad6 0x174402a81b309d9) (w 0x15606180c708f6 0x369a062ce351afd 0x23fc06180c515fa 0x17bc2ad85e901b6)) (q (w 0x2fc02a89330bda 0x7361fd818e8367 0x292c21a84fd0802 0x221c31480650a16) (w 0x218c2a9892f0366 0x17bc27488ff01b6 0x15449985ed0bd2 0x156c2b584b31272))) (q (q (w 0x90c063893f0e96 0x30c49680bf126e 0x15745098afc80ab 0x17a447f87711b4e) (w 0x24fc02a87c51266 0x15606180bf018e 0x18b406286290e31 0x369c3b183f715fa)) (q (w 0xf5c66b86a50866 0x154c2c1892f1156 0x1d2c2ad856b1252 0x15449e87c30486) (w 0x2fc49b80c3125a 0x3162f780c7127e 0x128c06dca070f51 0x17b4062869907fe)))) (q (q (q (w 0x2fc061847b0ab6 0x30c02a847b0506 0x17a414140bf818e 0x11ec0618055017e) (w 0x1561218bdd018e 0x2fe251849f01b5 0x1782061c4c11e05 0x2a1c71140c5898e)) (q (w 0x1f9c617889e818f 0x1b5475880c68367 0x29c4323877d0fb2 0x1a62063ca1d0342) (w 0x1c5436f80551572 0x1f9c18c81b317a2 0x29c406386af0c8e 0x562063c1590342))) (q (q (w 0x1f9c18c424385d2 0x249c12189ee8507 0x7c1e242438506 0x1a6402a84028593) (w 0x6cc5e887150dbe 0x90c62b89270fce 0x6ce3ad86af0cee 0x249c3bf87dd0f3d)) (q (w 0x38c4455424380aa 0x1f3c07585e50aee 0x133c26588631266 0x24f434c8b9b0942) (w 0x15449784b30366 0x71c0eb42cb8342 0xc663ee88fc85eb 0x249c3ad82430596)))))) (q (q (q (q (q (w 0x22c4455424380aa 0x3ac2f285770597 0x132c43189330f9e 0x1a645cd84a1099e) (w 0x12cc0d9893d0eb6 0xd3e0d08055125e 0x232a1e2c8c3124d 0x17940dd83d79962)) (q (w 0x15dc49e87cf0342 0x249c49781b3078a 0x150c3f4842687f7 0x11f41a783fb1266) (w 0x68425980550486 0x23f45dc4243924e 0x6842a187e9084e 0x1dc448e895a869f))) (q (q (w 0x1f7449381a107f7 0x3421ffc9270d32 0x34616c81e10156 0x2d542cd88291965) (w 0x1f7406888cb0376 0x1f3c1b98c2f092a 0x68449781b3127a 0x249c513875b124e)) (q (w 0xf12068c4670eb6 0x34443184c705ea 0x24cc3e7831907fe 0x6cc49e892f069e) (w 0x24ea068c243124e 0x22aa0f0c7dd0ee2 0x2a1c2c682438c9e 0x32c40f088cb0b36)))) (q (q (q (w 0x6843e7892f0efa 0x34449381b3127a 0xbd60fd81e481a3 0x68406883199266) (w 0xfec34c40d1924e 0x150c3f481a5084e 0x34433d89270342 0x6963ee83fa81a3)) (q (w 0x2a1c1f88243125d 0x32c40f088cb0b36 0x249c0d087dd0efa 0x24f406889330f9e) (w 0x18b2068cc570366 0x13dc392853707ee 0x90e68784548367 0x1fc21a7c5b715cd))) (q (q (w 0x376a1e2c8ab0c52 0x15ac16543f180fa 0x57c076850b0fe2 0x249c0688c7307e2) (w 0x140c27b872f18ae 0xb2e0dc81a1125e 0xb2c44381bd07ad 0xb2e0d08c57124e)) (q (w 0x5ac0898c991979 0x163426d819b017a 0x32645b240bd8126 0x6bc0da816b071e) (w 0x2f434c84cf015a 0x218c45584951196 0x221c07581c5037a 0xb2c2a385210a3e))))) (q (q (q (w 0x315c49386eb01a2 0x1404281872f0e7a 0x332089c1b90342 0x3dc34c8079011a) (w 0x12544658137017a 0x221c0e281bd1156 0x315c49386eb01a2 0x1404281872f0e7a)) (q (w 0x14bc07588630372 0x1e60d081130a62 0x12544528499088d 0x36040dd86991156) (w 0x1e40988af31196 0x14c429780eb10c6 0x31cc0dc81130a46 0x140427b8c5701a2))) (q (q (w 0xfd203cc1a1125e 0x7a42678451179a 0x344783822e817b 0x2e0a066c72f0e7a) (w 0x33408483f515e6 0x2e6c05e8863098e 0x140437580d10d32 0xfc42a380790f9e)) (w 0x7a41b981a10a06 0x5ecc57124e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,6980034645),(2,76171182104311845520310405),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,626470203544961933733667250324),(12,119860593524790),(17,549703715050255731682994004103),(24,73753035317191153793925269),(28,8892330547111032938668),(30,1139543209829376169),(31,6678387956154769383516),(32,4353900032388126400519),(33,7121258456903845126292),(34,6612357717889013334045957464637512),(38,7121168344774290382871),(42,121510062096436),(46,80273342496821),(48,9335065917328211648665),(53,1139534415682822360),(55,6383334645262242160775),(60,626461438131788918481006002209),(75,67),(80,1139545961829769405),(81,15033172009),(88,67103020661321796974485639),(89,8264848494286016135264),(90,67102393472023290447044755),(93,1085493417432424617),(94,42041115460264626175448154223418286132),(95,9445732883618252595407),(96,1126023616330735775),(97,38689795628728538238558237),(98,38689795628729639024959505),(99,1139521218723782708),(100,4722803379867624931359),(104,1139536613296472116),(107,105565196312628),(108,8449514115399096279176),(109,77380034105433231889916102),(113,1013428677843787923),(115,14647097636781151133702),(116,9445732883068228214939),(119,14942245541958624911366),(121,7933032301282316247190),(123,80273342496881),(124,16979255381),(127,633895426261161961039953469600),(128,16979599447),(140,6235720160275651002503),(141,1044958820420599941),(142,131956832239721),(144,8191345248066774179987),(145,6494042136800291659911),(147,596741507091464576815783280772),(148,896281203341713490),(154,74357461301979627019034756),(159,702645110458204181),(161,8892330548760904376489),(165,1843241),(166,80273342496793),(167,1108005919353659542),(172,12886376500),(180,4722803382616403976209),(182,67103463518288104782012566),(184,4722803382616403992601),(185,9039904516195933970589),(187,1572889),(188,9445872508950931841197),(192,995397782834733202),(195,77380144799400225215422617),(198,470474342540193060394013728910),(199,262470492295739760873408970758),(201,454914145604223049),(203,5111711971772587458231506138464396),(204,69823878770930478168055943),(208,139102583685172),(209,38690238400130852246429769),(210,1139536614236217537),(214,4624936624419614004798504805015688),(217,4990022473165680523759985718255699),(230,2150190460839137069898535002062854),(232,131956832010345),(234,58337533764408135539343493),(235,4722803378768113303581),(236,77379554481080116186833097),(240,9335178527112857051329),(241,4990042282019735149658621567631559),(242,12080840756),(247,35062833733975160203681865),(253,1139534415212847257),(256,8892371081156141301896),(257,123158187999287),(258,4722803382616873754649),(259,9445818460806728720560),(261,1139516820744765464),(262,10773132750418941878276),(263,557132262127893157295816245312),(273,1139530566855147724),(278,1013416031178530973),(280,1474677),(281,12886376473),(282,4169432591651031146543),(284,9297875169613139968124),(289,574469467639158558605595181190),(292,9298023808193663434908),(293,1031423832416747653),(294,15033172021),(296,1139543212782207150),(299,972869339471618183),(308,83572682702980),(309,74357498236005667703169159),(310,1432179870104207390),(311,5111761501465224958596606862622853),(314,8301940156211544694937),(316,15033172033),(317,6678482547141717557264),(318,12483674284),(320,9039760383413524357277),(321,1139543212245393585),(322,8264843990133075779605),(323,633883637426500165598651514910),(324,869283249036984348),(328,8744279165676485886020),(334,77380144830929270763659440),(338,2596428236965589632699067529551886),(339,9445602263833949544608),(340,139099495915575),(341,16979787863),(347,113260906135695),(354,1135026966690889852),(356,262473514794756239832910438421),(358,38689795678274731679162409),(359,468426593351049284),(360,1474712),(362,102266461036689),(377,1126035159524434015),(378,9335065929423644950580),(385,316950432383504056055675256852),(388,103366241058964),(393,12819202207),(394,671100122327343189),(396,9335020881331870236724),(410,12885426201),(413,9261364528668149719208),(415,6087948019062444695620),(416,1245249),(417,9076897086833086128283),(418,1153056759436763291),(421,14905446628856040898589),(423,9335133491666540486862),(424,16980295734),(426,9335097462319832473769),(429,74357830281905344559308966),(431,123158187999285),(432,8560320684479680520361),(434,1139543212379906212),(435,71635791567149200395419796),(442,1040457421158785193),(445,139100905914525),(446,71939609662750368669941926),(447,626466878298031264889001279512),(448,1135012671898681500),(450,1126032413497737409),(451,9445818464106941358256),(453,106115690315806),(454,4722803382066983731231),(455,106115691282591),(460,77380587615855029379383470),(465,139103322169534),(478,815247201609703581),(481,9445872513900143747260),(482,54407417951409785621069876),(483,4722803382616874033183),(484,1085494518890610857),(485,54407417951425178918101044),(486,108311694327940),(487,109411205955716),(488,116008275722372),(489,124804368744580),(491,9335020881331869876254),(492,508962288800735305),(495,10201235511),(496,8560329705972452130985),(497,1085497817693692095),(498,11953940561512800755716),(503,125358017413317),(504,950370032562618505),(505,125357748953220),(506,125358017388676),(508,1139510222534189209),(509,9445872502353526644929),(510,5756068777312087449624),(514,72846082571931021915398279),(515,41875631369449486008200264007363903684),(516,1040442026183917703),(517,12027736550504854511622),(519,1044962122311262409),(524,8892375605650516533455),(526,609136323133350497794323972231),(528,1035945575865450695),(529,963883583378350214),(530,1035941177416278150),(531,9445872500154771898583),(533,138550545711159),(534,106115691421877),(536,140751515803838),(537,279808000370424893023302664236),(540,8191327264453851922564),(543,1103503968993730758),(545,10200989749),(546,62870636653085369849487496),(549,7121231435306550722696),(550,574465840824801729019882274969),(557,15053020595190753755202),(559,112709740839044),(561,12886147136),(562,113809252466820),(564,1245237),(565,120406322233476),(566,576529477887762492),(567,123708011520157),(568,1139516820744904852),(570,77380587606837931231445140),(571,13429734148748914237484),(586,1139514613868953628),(587,12885344309),(595,1035953268822188056),(598,1076479072627450006),(599,8818075149170713075782),(606,9445872513898734067886),(612,7121298999746992775313),(614,1085487370991116421),(623,1013428127752855750),(624,72845824353563129039429684),(633,1080987069898621072),(634,8523422693281852891271),(639,9445872508950931742894),(643,2596457949340253378764818510217284),(646,9297920205609078169724),(649,1153027619627016352),(651,3800466176181677580310),(652,8892235963821471334536),(653,604184865318429931882050519172),(654,1153060608667254972),(661,564560808614996053183387213876),(668,999917878962077846),(671,8449622213886123122823),(679,1139516819939516569),(683,522469789684899860),(684,815247201072816281),(690,1130522268155822230),(694,1080994217999442092),(695,9113736533433573089444),(697,4722803378768113672224),(702,126459138875457),(709,576529479028670524),(713,138553499295900),(718,9002826355171669549204),(723,563003285440184340),(724,37783470270965980770877486),(725,6641544022998964535348),(726,262472003637517751443241058334),(727,9076811514592278274198),(729,1139544861982818492),(730,74357239914028594649227399),(732,1040455223410417817),(734,76473819464168312482922665),(735,76473450484245892672528553),(737,1139531116677685405),(740,5192893615155189132416786092966022),(742,1004414879975858240),(745,8855013674963740401737),(750,1004404982089474194),(753,4381498180692119082354278908608564),(755,1044962122311327951),(764,9445840983753674293407),(766,7969957318475283374213),(771,1153060604975915181),(773,15436906723),(776,9335137996365947805877),(777,5922750837791199965689772211765252),(779,3837377684775725768740),(780,4612194982366663966756),(781,64684172866381859869065244),(785,1062977070777794724),(788,810733705034899477),(791,80273342496809),(794,1076488417469587590),(795,130302598054029),(796,5071206587893929989214439466221718),(797,8302030241949530955840),(801,1071984270166769830),(809,4353940564784773193801),(819,4169401049959085973512),(833,5192893617875788793934959477129384),(836,1139544861244399773),(838,7637807827213723418766),(839,139103724904655),(840,1040455223679312073),(841,563017031214735452),(842,684615317376630808),(843,1026926275203768384),(844,981897982156111924),(850,4722929494951647879197),(851,594282856124500891624589729940),(852,16107044917),(853,74357719601440902301991080),(854,139101174309024),(860,77380144830927622167199917),(861,72543814219048257260617760),(862,1085493418036633764),(864,1135039063399366828),(865,72542190441645131721768992),(866,1135039063399170220),(867,1135037413527748780),(871,9445859000900963131591),(872,131954817966134),(873,1067476271956205724),(875,7637744768020833730696),(882,120410953269398),(884,1080995317645164718),(886,37783433390990833471946812),(889,37480722203630075017445425),(898,54708616267050324733894729),(900,6641516992599805034512),(907,6641530481407112257567),(908,54432000286740),(909,1139545961830031567),(913,31435797966661147733557284),(915,688181),(922,1112516666678870180),(948,1080990364607520792),(949,1139543212447031489),(950,688193),(960,1572948),(963,74357940935341590908985522),(967,38690238400132502117711932),(970,563003285574426644),(978,8449478080004806123673),(980,972895731106570438),(984,1153060606586691772),(989,140753462083774),(990,9335029888531192684697),(997,633901471333126026384050086060),(998,563003286044024861),(1002,4169450606599229415441),(1003,1035953271506542656),(1010,1035937877538447412),(1015,1751936540138848260),(1016,436895898602283028),(1017,9002857884217955950761),(1018,9335065932723052249140),(1019,1153027620096827559),(1020,14352044320389790793794),(1021,1823994134176776196),(1022,7711315545692551577648),(1023,7748447747163028619411),(1024,1080990365681262694),(1025,5071211539956281692137301686345878),(1026,7121253953304284594228),(1027,4280113056093489889316),(1028,1153027620096778400),(1029,106115355779241),(1032,1153027620096802976),(1034,3350821),(1035,12885426229),(1036,14499618272979467206722),(1037,262460819671553603842240454660),(1038,1819512527466643500),(1039,139103724642493),(1040,54709501580141129143402520),(1041,3350845),(1043,141300197097568),(1044,1139544861647274177),(1046,8301904131263621701780),(1048,3252551),(1049,14942340130748496445506),(1050,1035937875659399192),(1051,14610298737421724516418),(1052,8301940149613870915732),(1053,76472491059855291508211846),(1054,1139545961830138078),(1055,1067423488820346940),(1056,1026900988382969956),(1057,900800198816596040),(1059,1139534413736255641),(1060,80273342496852),(1061,67707741866079089696358548),(1062,864771401797632064),(1063,9335047910077265846336),(1064,1134987379439861884),(1065,1080944183911415920),(1066,963850593599782998),(1067,1080990367291875392),(1068,1080989267780247616),(1069,999917878962077875),(1071,711654512695975969),(1072,126455716831366),(1076,8781695141207319584934),(1077,657604719426961424),(1078,8191322753158112985223),(1083,1085473625820438688),(1084,8560325171035266678918),(1089,1031430430090764457),(1090,1139544859096621209),(1094,9076798003793396162710),(1095,684627416702812184),(1103,77380587593330981982445756),(1108,8560320698774204096645),(1112,1139544860908855453),(1113,309519165997544756919897989124),(1120,4722875442960026247185),(1124,8191196629828961018006),(1128,1135039063399170237),(1129,711649014467035166),(1130,74356907868128918665109651),(1133,1153027618821611673),(1136,9445602257236074406041),(1139,1004371442890670112),(1140,1040457421494231175),(1141,42540427933790804778689802671530410144),(1142,132504104640672),(1143,7969754636150751002757),(1144,80273342496822),(1145,1040449724912705683),(1146,1139544861244244125),(1147,1139543211305771167),(1148,1139543210634780829),(1149,1153056759436787835),(1151,8892344073304956895284),(1152,7121298999746523029649),(1153,8264902537481343279200),(1154,8892371098750474723463),(1156,69822882543159460287029401),(1158,609136020754375712235035672776),(1159,1035908187637710950),(1160,4722929486155085283388),(1163,1080987067146379360),(1164,126459139391593),(1165,1035951070872674400),(1166,139103590424767),(1167,869278299288141848),(1173,810728206269186100),(1185,1031423831812808851),(1186,1008886589873487968),(1194,8892344076053735735320),(1198,1139536612759609504),(1206,9335092958717990576297),(1209,1085491220020134095),(1210,9003042556542897651821),(1211,4612194980717128228937),(1212,1126026915335233695),(1214,6678284360168126455881),(1215,72846340934460285912645768),(1216,139100368904339),(1217,702608274738290709),(1218,1153058959534121150),(1219,454910297112125460),(1220,2596457949340253378764818509955108),(1221,77380587507742246755000478),(1222,77380587606848379209236637),(1223,138548666662977),(1224,623994626029937016361509421204),(1225,7969898751338826875015),(1226,77380144857964065217847501),(1230,126459139653737),(1231,869298093518217361),(1233,16912449589),(1241,1013429776953188485),(1248,1080995317645164711),(1254,574473094674898860917516206212),(1259,9445872513900344877244),(1262,117660629925952),(1263,9445746394416597770400),(1264,9003051565391755419781),(1266,4280126567442127953993),(1267,42540427923886075169490126535176470684),(1268,7416311777694326096007),(1269,174245343403993954023041790276394065182749),(1271,1376321),(1272,73753367372096930460377261),(1273,4722875442960161013839),(1274,131956831232054),(1275,131956697014313),(1276,846776247090651269),(1277,12886376512),(1278,6383316631413488566420),(1279,4722929492202869137428),(1280,12953575596),(1281,77380107892385333780930710),(1282,4722875449006065319953),(1283,140753462083795),(1284,581026480848035924),(1285,131952670482535),(1286,131954818482281),(1287,999917878962176150),(1288,972895731106177177),(1289,74357239927539943622721671),(1290,689133764974657566),(1291,70125113998060368868745369),(1292,1139534415615606868),(1293,135802303979668),(1295,1067421288924741716),(1296,74357498236005667501834391),(1297,7969862721992052097160),(1298,4353927054535982620742),(1300,68915892971991565893673092),(1301,5192915902912263698064197666980028),(1302,7121159369465303056526),(1303,1139543211641372853),(1304,139102986444981),(1305,8302034753247350628505),(1306,4888635188481643205678709427503273),(1308,16912449601),(1309,977365238222061640),(1310,4722875450107590475824),(1311,977365238222078024),(1312,512564606734553706001419346056),(1313,62569032400989367489888392),(1314,15301640245),(1315,8523368657784919367830),(1316,9076811512392851906713),(1317,50583239688212),(1318,1026943871617933408),(1319,16912490561),(1320,1153060609204256956),(1321,1376309),(1322,131956697530473),(1323,1013428127148458119),(1324,105015844151468),(1325,8560158547195238596744),(1326,106115691282516),(1327,9445818439364976648352),(1328,1080989265364328476),(1329,131956428775489),(1330,47758325907515922109415516),(1331,1080990366486569012),(1332,1153060608666992819),(1333,139103254085719),(1334,569512871483514114816647397512),(1335,1080989269927731296),(1337,1098981675319402643),(1338,9445818439365111021737),(1339,968384434159108228),(1341,16979255321),(1342,8855198339041673674776),(1343,9445872513898734166197),(1344,1153027619291390105),(1345,131956831232065),(1346,5903665252851260743816),(1347,1004420928095289396),(1348,1008928926440464542),(1349,574474001627545014367587459225),(1351,1076480171736342663),(1352,689132662241525788),(1353,8560262140434176327816),(1354,105015844151461),(1355,9445872513900143747292),(1356,9445872508949925167261),(1357,8892235973167320187033),(1358,1080989265095893016),(1359,6641553030194527731764),(1360,725163659089313856),(1361,7895931627206777421888),(1362,8892375584755768656008),(1363,8412363878087015538769),(1364,725165861937872960),(1365,105565935476894),(1366,9445746396616225120464),(1367,9335052421375286984858),(1368,116011094679716),(1369,9445746394416664535193),(1370,1040442026653720711),(1371,8302003221451345494169),(1373,1135012122142826652),(1374,1080969473886789656),(1375,8560158544446727987336),(1376,9445858998152788189403),(1377,633900866870040557794079686810),(1378,9445732861074572828822),(1379,7969862734086948462728),(1380,968358042658701342),(1381,77380144857947019029061768),(1382,8892235973167320187016),(1383,3800484190580187258921),(1384,4280113054993776877613),(1385,529901207450737286334504419344),(1386,7969898751338826875025),(1387,72846340893922941464002696),(1388,7969714102104837128325),(1389,1153060609338491102),(1391,436896998113927190),(1392,7896021699202881994838),(1393,41875550220003123930968776013656424581),(1394,139100905971886),(1396,67705712652168438530211936),(1398,968373436358566035),(1399,139104194666711),(1400,9335097462319832735908),(1401,7932910683750807928884),(1402,139104396026044),(1403,4280131071041755308100),(1404,3984965149814021595204),(1405,76473634987712128990462130),(1407,436895898602479645),(1408,8412616123095850721344),(1409,972865490711019541),(1410,1080989263283986486),(1411,4722875442960026640416),(1412,633898146676441616215547707565),(1413,9445818464106941382829),(1414,4722929483406306148372),(1415,16845750444),(1416,376377297995137173179649490968),(1417,4722875442960160522257),(1418,54708616267050324264034333),(1419,4722803382616404385823),(1420,941322697374924832),(1421,8744333220418295857244),(1422,40546159957512829663725449209719783509),(1423,445701940195118468574000611360),(1424,633901471333153050184327233708),(1425,4722929492203204681748),(1426,8412616116498780954676),(1427,1026930671908069430),(1428,9445872506202152616093),(1429,125357748953253),(1430,81919790981188),(1431,1139545961829769397),(1432,1040433780048076967),(1433,7121298999746523037841),(1434,4612140928723895689241),(1435,4722929479556337475604),(1436,316950433158352898086532620348),(1437,37783101295547712356819004),(1438,106115557138606),(1439,103915996954781),(1440,9076766473646993825942),(1441,4722929496600915632188),(1442,4722929483406306213948),(1443,4169419070955336572998),(1444,990912328638914717),(1445,1013428677844287638),(1446,900799097895395409),(1447,80273342496833),(1448,67793224213266465923706883321838698527),(1449,869299193499615293),(1450,4722803383716251172893),(1451,9076770979996205375583),(1452,9224480053219691053215),(1453,1004373092158111776),(1454,38690238436166245865332809),(1455,14362001473),(1456,1153060609338491070),(1457,702614874425565238),(1459,972895731106103391),(1460,4722929486155689402448),(1461,1108016365116547231),(1462,39881383643390443131807643919503704200),(1463,4722875442960161013833),(1464,9297861642867715055701),(1466,972865490711109768),(1467,72845455238512379174199438),(1468,9335065917328211706009),(1469,7895967656007152246870),(1470,671100122327326802),(1471,4722803383716720926749),(1472,564561111289186329257218555968),(1474,563003285909930016),(1475,12886147096),(1476,563003284634443793),(1477,8818340874743538581584),(1478,623995531359238162279860240532),(1479,8892375584755768672420),(1480,9445602264933125587089),(1481,8855504620655411175605),(1482,8892375605650248040624),(1483,1153027620096704657),(1484,633883637463353124092700229648),(1485,981902929958609095),(1486,99515734925349),(1487,12886147126),(1488,5213094309532466471032427897823368),(1489,562996688168656916),(1490,8523413684433733386406),(1491,633893310382795284248010154135),(1492,3837377677628094578708),(1493,8301904132912889200788),(1494,869298644079460476),(1495,106115557081245),(1496,633900867054719685307659788487),(1497,7342335626572550955109),(1498,9003038032051945513128),(1499,9445746381770133455005),(1501,5192920848324896149784143588851868),(1502,1376296),(1503,1013416031178530976),(1504,138548666662967),(1505,1031427681311695017),(1506,77380587521266241387438240),(1507,38689795678274732820078640),(1508,810716658913746996),(1509,1153027619291373721),(1510,7969898751339095335045),(1511,1130509071734243476),(1513,9003096602489420095684),(1515,1153027619626934417),(1517,1080973873812152372),(1518,117659824619572),(1519,16912679036),(1520,76473561133181838197891236),(1521,75564874335441879278280861),(1522,103366240837765),(1523,9076883578782177681577),(1524,103366240018453),(1525,1245225),(1526,51682885672982),(1527,16912449577),(1528,8302012213254752632884),(1529,126457260343401),(1530,1572905),(1531,14362001449),(1532,105014636109975),(1534,105563317338167),(1535,77378373754336014173970577),(1536,4612208489316181753924),(1538,463926292795432998),(1539,4612208482718910545949),(1540,132506654875825),(1541,1080943081043664937),(1542,9445804949457486725286),(1544,124807187701924),(1546,77380587620352029118341288),(1547,124806717800596),(1548,9445859000898815402159),(1549,77380144857962415681773744),(1550,1067447680156934276),(1551,4722929496601989439573),(1552,1013428677844189334),(1553,623994626140793147029368209580),(1554,7121289985950399848601),(1556,85772108734599),(1557,123709488111775),(1558,132506655170758),(1559,139101174472878),(1561,1135011022027219100),(1563,1474601),(1564,12080971928),(1565,1134992872366907446),(1566,9445840983753674440876),(1568,138554572283969),(1574,307042983687519092713074475045),(1575,9298185943824139460677),(1576,125355601207437),(1577,563012082607079492),(1578,72846082639502610793832584),(1579,1474625),(1581,9445818463007362384041),(1582,77380587615845131224563870),(1584,1080989266974941236),(1585,131956697014326),(1586,131956697792617),(1587,125357748199478),(1588,125357748199508),(1589,1135039062794535017),(1590,131956697014356),(1593,15302295669),(1594,1026930678283706420),(1595,1135032463845720169),(1596,77380144826437215941165225),(1598,4169401060404647960601),(1599,1139514613868970012),(1601,564567155771003225575670390932),(1602,38690238400132502117908516),(1604,7121298999747663880337),(1605,4722875442959556911136),(1606,6087948019062310453316),(1607,56826191711672146827321412),(1608,1080994217999442085),(1610,9076766473646993752159),(1612,106115355779217),(1616,125359158239364),(1621,522470889196527684),(1622,1153060607727689918),(1624,139102650900639),(1625,77380587588827933520355534),(1627,972895731106570441),(1628,981897982156210240),(1631,1139545960554700990),(1635,77681453790995008613195909),(1637,1139543209829458101),(1639,4722929486155085381664),(1641,576529479565664348),(1642,7969961827575153287318),(1643,4722929496600915435549),(1644,1126030763626258622),(1646,1139544861982597308),(1647,307042983687519092713074475052),(1648,508960090515644448),(1649,1139543211775811774),(1651,47834460635158),(1653,1004420927289032734),(1654,138547122937940),(1655,77380587633869974691815598),(1658,316948317206122673910615498784),(1659,869298644079050780),(1660,9445818460808339390640),(1662,1153060608667033781),(1663,7969862721992052097172),(1665,141295566585920),(1666,8781695141208057897161),(1667,1085494518957662409),(1668,70126110225834137407889544),(1669,122609975345182),(1670,122609975590942),(1671,108312969494662),(1672,309520072507491574996653285412),(1673,972865490711117959),(1675,134702322122836),(1678,138551351058529),(1682,1008928926910218396),(1683,9445872510601608528045),(1684,49872912988595657131204700),(1686,40878264035774078929452805408321667110),(1687,2271899778577775274351287710793772),(1689,9445818460806795624557),(1690,4722929486155689402400),(1692,9076883578784056942758),(1693,139104395632813),(1694,981902380337037398),(1695,1108018014384038060),(1696,1139545961628442814),(1701,995384038536683655),(1702,9076798001593164415123),(1706,1004420927825969182),(1707,38690238422650500254662704),(1708,132504104681649),(1711,1130537659036631188),(1712,782403796863485137507091390469),(1714,4722803382615934238737),(1715,1134960438653132854),(1719,9445602259978812637200),(1721,70125667467949770584162437),(1722,70126110225834137407783044),(1723,74357498236005667501834374),(1724,8560262142083443769477),(1725,77380476935390587122335950),(1727,67103352950413652806238343),(1730,8523395679932774531204),(1731,9445859000902238060719),(1733,38689463587328064641073184),(1734,436896998315450399),(1735,77380144848956865694474416),(1739,7933050321730756821124),(1740,454914145604149268),(1742,4990042282019735149658621567631494),(1743,8892393620047616409769),(1744,4722803376019267125279),(1745,4280153591239049781284),(1746,85770296369245),(1747,120411020517574),(1748,4612194981816908292169),(1749,9076883578784056942790),(1752,1076486768202145926),(1753,8191327264457341788313),(1754,981886983952621719),(1757,4722803383716251443229),(1761,77380144799411771564171424),(1763,7969898762884168753285),(1765,7969808679346279424133),(1766,37783101295547713162223652),(1771,3837377677628094857224),(1774,1130525566757953671),(1775,4722803382616873762847),(1776,77378373745324965554774164),(1777,139104396026076),(1779,972864940955279495),(1782,121509458256037),(1783,8855513613009849483408),(1785,8227824370958781906973),(1788,423386199433338911),(1789,77380144799411771899830473),(1791,436895897662758932),(1792,436895897662758937),(1794,1153054010657718447),(1797,9445872506202152755387),(1798,981888633220071579),(1799,4722803382616873754653),(1800,1013428677843796115),(1803,8301940149613870915734),(1805,135802303979684),(1806,968373436022988947),(1807,75564874335441879278264467),(1808,1031427680908943508),(1809,1153058959735447774),(1811,119860593524820),(1812,77380144857966262831538351),(1813,8191327264457945718919),(1814,815235655193903188),(1818,98966516703367),(1819,69218973103236599478550661),(1820,9076770979996205637767),(1821,1031423831812767891),(1823,8043649699386536173714),(1825,7933005268139210096788),(1826,7121258459652959666300),(1830,981897982155882520),(1831,9076770979996205965462),(1834,6235715653377287422097),(1835,4612194978517769330720),(1837,4612122919273994133535),(1839,9076798002144061571207),(1841,1013429776953188487),(1842,7047232732647506968608),(1845,7969961813278951940243),(1846,999917878961823879),(1847,77380587633871626241040558),(1848,8818336396986193051784),(1850,4722803383715445858321),(1851,67707741825542844557983889),(1852,131957436235919),(1855,1044962120431952038),(1857,138554572284001),(1858,1080973868241920017),(1861,1013428127752831126),(1866,1098994319703179412),(1870,999917878961578119),(1875,4612208489316315996180),(1876,126459138875446),(1878,9298059812248247607377),(1879,1008926177124515936),(1880,77380587593335931865243849),(1882,8560329705974398263431),(1887,138551351058545),(1891,7969880736940317278341),(1893,7933005268139679883414),(1894,108308070047764),(1895,56826191711672146827321417),(1900,1139541563112169662),(1901,963883583378350217),(1903,9076870068535266394247),(1907,1153058959735447742),(1908,316950433158352898087337721873),(1909,990898029215531060),(1911,7969714099905612619911),(1912,1843368),(1913,1035941177416278159),(1916,9482765963555997745204),(1922,72844274669414608440197254),(1924,64987179156600257604927636),(1925,9003096605238333579460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2042006 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f40848d9708a1 0x16343d386a70906 0x3441b981e9017a 0x1cf462b89270dd6) (w 0x140c1f885470e5e 0x2bcc0b240bd8342 0x57c07687f0819b 0x12cc763845081d7)) (q (w 0x33407585310bca 0x151c03c87cf09ee 0x22ac2bb850307e2 0x3360d0892f017a) (w 0x15dc06681f3163d 0x315c49380bd1156 0x2f603c892f0f9e 0x33649784f70789))) (q (q (w 0x337407483671401 0x3b42cd87dd197e 0x218c28585df03da 0x1cdc63985e5098e) (w 0x334493837309ee 0x1cbc3e78079017a 0x68449780d118ae 0x1e42b588b080f3)) (q (w 0x315c49380bd019a 0x249c0d083190e5e 0xbd40d0407998ae 0x33665b8698817b) (w 0x2f662b80bd124d 0x33603c80cd0341 0x2d52074cda70341 0x2a1c6bd40eb8f9e)))) (q (q (q (w 0x3a437584130ee2 0x3343bf84670342 0x163438b85de819b 0xdc435f851d0ad6) (w 0x32cc4658a010b36 0x1b243b88cb116c2 0x104c49b8763144a 0x34449a80c707ee)) (q (w 0x1f3c62b89270dd6 0x2f449981a108ba 0x44e2cd8cb281d3 0x6ec075415f8342) (w 0x218c0de8b1282d7 0x1a040438085110e 0x147423e844f08a2 0x22ac24a858d0f62))) (q (q (w 0x315c375815f02d6 0x344074845d0f9e 0x2f449980cd125e 0x68462b892707ae) (w 0x291c09881e482bf 0x66e0d0807902be 0x131c1618bff10c5 0x350436486f50dee)) (q (w 0x147434d86bf1402 0x5ac40f88ab0b1a 0x14dc2cd819b1196 0x249c063815f0ee6) (w 0x24bc3e7807918ae 0x3a405e89330342 0x315c49387dd019a 0x2f62a381e480f3))))) (q (q (q (q (w 0x1a6203cc1a100f2 0x1dc441e40cd815a 0x150c3fa85f681d3 0x6844998ef909c6) (w 0x3a20afc079127a 0x34449a80c7095e 0x1d8c1fb8079127a 0x3ac20b5c413126e)) (q (w 0x24d4063867d095e 0x24dc3b183f701a2 0x1e449e81a10826 0x34661b8906818f) (w 0x1e449e87d9018e 0x6840b581a1150e 0x241c33e85be818f 0x1c6c2db815e82d7))) (q (q (w 0x24f40d089330ee2 0x19f461c415f80f2 0x1204228844f07e2 0x369c29b86990a06) (w 0x24f40d08771018e 0x68405e805500f2 0x39bc05e843e8337 0x338c15e80c70336)) (q (w 0x1f643be81a101d2 0x94205ec079127a 0x16144c6851d02e6 0x31e1bd8a990d32) (w 0x1e449e8c3702d5 0x15ac59488aa82d7 0x3ac415985df16aa 0x1ad426c87d90e2a)))) (q (q (q (w 0x57c4978079127a 0x5cc33e89ee82e7 0x5ac49387d30382 0x2a1c46584d90d6a) (w 0x68405e859b0b96 0x2f60af8079127a 0x2f40d086db01d1 0x6842e38079127a)) (q (w 0x171c0744079817a 0x19ac20c40bd8db6 0x1ac47f85f682bf 0x6845f887f50b6e) (w 0x337c57c416b8fb2 0x7242f284bb096a 0x147405089270fa6 0xd1413e827f0d6e))) (q (q (w 0x197c4948553155e 0x1e449687710dd6 0x1b746718e6f0e5e 0x1f643be81a101d2) (w 0x1bca0b9c5770f12 0x12d457c83a11956 0x249c3e981c90bca 0x1ad428e83490142)) (q (w 0x22ac2bb81730d32 0x338c36e8389018e 0x1dc432f892901d2 0x1e449687d90342) (w 0x2840ac41738f12 0x5cc54386b50a3a 0x1dc4639892f164a 0x5ac49987d90342)))))) (q (q (q (q (q (w 0x24d403c892d0cbe 0xba43d987108337 0x30dc050890714ea 0x6ec2ef87d3124e) (w 0x232c35a858d1156 0x1dc42cd85cb150e 0x1542b587d90342 0x15040a8853683cb)) (q (w 0x20243978bb303db 0x28469f89071a4e 0x1dc432f8927186e 0x3a43648079125a) (w 0x388c49b87630342 0x3132117c7d90efa 0x12ec57c87231956 0x7242ef85e50926))) (q (q (w 0x31c455822f0fa6 0x2c940f280e90dba 0x24cc0cd856b125e 0x197c49487d902d6) (w 0x68449a8079125a 0x5ae375878918e6 0x1b740638e011155 0x221c0d087d901d2)) (q (w 0x1fd4499892f164a 0x5ca063c07902d6 0x1e46398935164a 0x1f945f840c7818e) (w 0x24cc54f8e1704ae 0x3a6029823f073e 0x2400788db0229 0x5ce029807102ba)))) (q (q (q (w 0x2400781830229 0x66e029807102ba 0x151c30d87e114cd 0x13f427d81cc83cb) (w 0x1c642858a4b0c62 0x15d440241cd8e9e 0x79449687e5039a 0x95c0ae80ed1522)) (q (w 0xdc49c88ab03d2 0x24dc029822b00e2 0x3a44928767047e 0x7963ee893e839b) (w 0x383a117c92d1712 0x151c49789310aee 0x58a117c7c1045e 0x232c1178251822a))) (q (q (w 0x66c0f9886303ba 0x24029807101d2 0x7360e68183001e 0x130c2f28577125d) (w 0x6ec03c822f925a 0x9fe5c4892c84af 0x24fc13f81151c85 0x66c0f9886304ae)) (q (w 0x60c0298009001e 0xf0c0b5419b81d2 0x24fc05e8c2f0efa 0x66c3e787c5127a) (w 0x66e0e680e90476 0x95e3e285791c1d 0x66c49881a1127e 0x7740b940e981d2))))) (q (q (q (q (w 0x3a44654173839a 0x236c45540e982e6 0x2db2074c1cd01d2 0x1792053c0a70d1a) (w 0x29c43181bf1792 0x13043e085d1072a 0x22ac0f2893d125a 0x2bc0c68c24814f)) (q (w 0x232c2d581190726 0x49c114867b014e 0x9dc169812314b6 0x3a4038800904e2) (w 0x29e45588db03d2 0x46401185cb0c35 0x2ebc0f483b705ba 0x15d40f240239156))) (q (q (w 0x24bc26087c10bca 0x218c01188cb037e 0xedc17482e7127a 0x29c5d788db03d2) (w 0x8e3f2892d1156 0xeac12e82151401 0x236c07480710046 0x28a413140239156)) (q (w 0x1f8433f40a784ca 0x1c40048023014e 0x8e45588db01d2 0xc49881331d95) (w 0x8c5668a67125e 0x22ac0f480e900e2 0x8c47484f48047 0x18243378eb4815f)))) (q (q (q (w 0x24b44bb880482e7 0xc4988173126a 0x7a4057892d0cc6 0x8c100893d1156) (w 0x8e497807101d2 0x22ac011846f1265 0x198c474892c8047 0x29c174893d14ce)) (q (w 0x1c4004864704ca 0x2e2449f40a781d2 0x4540ae40af8342 0x636004800f0266) (w 0x66e2ff80550bf5 0x1c4053818d17b9 0x24f2053c0230306 0x15e456685e5098e))) (q (q (w 0x2bc49f892d0f8a 0x63628880af8342 0x24007813304a1 0x2bc011818300e2) (w 0x6e401180e900e2 0x7cc431839f153e 0x2f40b540af814e 0x8545c4893f039b)) (q (w 0x24b4174812704ba 0x24c42a3822e824f 0x49c49e41e5831a 0x79449887cf0a8e) (w 0x7cc43180af031a 0x8c05381b9153e 0x241cf807101d2 0x29e3b88d3e8047))))))) (q (q (q (q (q (q (w 0x1dc405380a11a4d 0x15d410240af8fce 0x16dc3f1819a81d3 0x1f3c05e893c824f) (w 0x66e568881a831b 0x2b6a0f2c7831af5 0x1df43dc8e6f057a 0x8a615d80b88403)) (q (w 0x8be29285290f7d 0xd52128c1dd1095 0x224215dc6090cde 0xb2e49688b50216) (w 0xf6c34e8af7130d 0x23cc209824285eb 0x4c451142438a8e 0xcdc1478a588633))) (q (q (w 0x30842818138851f 0xd563b885b70a6e 0xd9e39687291a71 0x1e1a1b8c6090d0d) (w 0x1d7c4f843898a0a 0xe8607b88528727 0x2bea1e1c3311141 0xfb431343c58a02)) (q (w 0x25ba1ebc75f0442 0x2c321ffcebf1882 0xe82201c57f01ea 0x2f82083c107021e) (w 0x24ba20cc75f043e 0x2be21e5c93f0796 0x19c422a442f87b6 0x11061e783cd0742)))) (q (q (q (w 0xeda223c4d908b1 0x37b41b2444f83ba 0x2cfa1b2c6af1e16 0x38844c8863f047a) (w 0x1d7c10c80310ade 0xf82247c6730c12 0x242a24cc73b0f0a 0x127e4b2896f0792)) (q (w 0x1fbc07784fd130d 0x17c031880f1026 0x18e212853c80bf 0x2002077c5031255) (w 0x16c403544af9416 0x75613981d480d7 0x462267c3690fe5 0x1fac0c3411983ba))) (q (q (w 0x134e3ab89e4830f 0x2ada272c7d91a4d 0x150c0ec44e983ee 0x13c62808a1283b3) (w 0xcea27ac50311a9 0x171c05f433b8e56 0x14163aa8c1e817f 0x375a28fc7e7113d)) (q (w 0x1d5c0f745238cbe 0x149639985bc83df 0xa7209ac7730269 0x171c06d429d851e) (w 0x14a633b861081b7 0x1c8a297c65b1675 0x1d7423a453587b6 0x154e1388a3488eb))))) (q (q (q (q (w 0x2b8a0d9c71d0365 0x279c1c0455b80fe 0x15763e489ea8703 0x157e4d3865713c5) (w 0x18242ac80311321 0x15bc4a8895717ce 0x1d7c10c86570cc6 0x191c4928c67128e)) (q (w 0x249410c8c668ac3 0x3b6c11f82630adf 0x191c2b084210846 0x640948a928843) (w 0x108404385490b62 0x13e407c87650a22 0xc7c0018ef10c8e 0x16ec2cd839f064e))) (q (q (w 0x16744c840198682 0x182424780310db2 0x198c4a889570253 0x251c2b7875f0cae) (w 0xc7c323892518ce 0x1102210c39f064e 0x1586474842393c2 0x1584122840513e9)) (q (w 0x8641318267055a 0x21c32389430ebe 0x3aa22b7c5491de2 0x24942b78c630792) (w 0x108400c8327063e 0x6600180f91de2 0x10864f1864b13b5 0x53200cc0190681)))) (q (q (q (w 0xc241858be501c2 0x306c4a340e18ebe 0x25444fa86570fd6 0xda459e8b310572) (w 0x97c133804901c2 0xc9432388831016 0x51a070cef10432 0x2e52026c1b9009a)) (q (w 0x2a720a6c3c912aa 0x133c026814d0ebe 0x444076824505f2 0xc2412f805b0092) (w 0xea41088abf17ca 0x2efc5008395074a 0x6423185d1045a 0x13677880030c8e))) (q (q (w 0x8643dc87771639 0x2a74304876f0ebe 0x2fb42cd81430ed2 0x4942bf80030c8e) (w 0x1a54410888910fe 0xbf43ba814b0ba2 0x1f8c778822d009a 0x136001801908c6)) (q (w 0xba4088c4e31729 0x3846338c631d52 0x64231804d064a 0x13677880030c8e) (w 0x11bc3148ba310fd 0x13427c80f91146 0x11bc1e540e19de2 0x3bc407c80e10656)))))) (q (q (q (q (q (w 0x8cc44540e1809a 0x13600c804d01c2 0x25ba070c01913f5 0x195c33189690252) (w 0x8643af864712be 0x4a62048422824b 0x4a4122840510ad 0x15241338263055a)) (q (w 0x1d7c10c8125010e 0x22ba092c6471286 0x257c1ea8275180e 0x259c375865f041e) (w 0x25c4070812510b2 0x13e43a780f90006 0x6602680191de2 0x371c630831b18c5))) (q (q (w 0x2dd40cc8d09079e 0x21c2a48839023a 0x3bc432381f7030e 0x31d418d8c6681c3) (w 0xa742688553167a 0x1fac17483bf0782 0x7dc070899d18ca 0x2ea070cef10c8e)) (q (w 0x254205dc215089a 0xc6c092c9470cae 0x9f42a987e50253 0xcdc26884dd0176) (w 0xba41df83c1053a 0x3bc432381f70fd6 0xc6c36840bb81c2 0x74205dc0bb17b6)))) (q (q (q (w 0x2cf43f5825f047a 0x220c1b080ff1016 0x191c0fb80bb0432 0x45205dc0e11de2) (w 0x156c06c8b7508de 0x61c04385491072 0x640fb80e10176 0x3e42888ef1009a)) (q (w 0x27b200cc0030c8e 0x278a026c9230cca 0xc944ac40bb8ca2 0x228c3e188a081c3) (w 0x2ee05d89ec81ff 0x8644418b31171d 0xb220a6c6090726 0x83e284850b19a6))) (q (q (w 0x2b02116c3e717a5 0x248a119c7df0f06 0x2e5213ac9db0cc2 0xab431f42c99812) (w 0xd063b7873b161e 0xf264d3866313d9 0x146a1e5c00d0741 0x18243af83750432)) (q (w 0x269c3348922880b 0xa438082668813 0x864202848f0c42 0x534304875f06ea) (w 0x92613882488053 0x16dc3ed843f0401 0x108e25d857286eb 0x65c0ce82950069))))) (q (q (q (q (w 0x258a0cbc47b08f2 0x23ba14ac9610032 0x10140e8444d821a 0x21c2237c64718ca) (w 0x26e44cc88b91712 0x21ec33c8360891f 0x1c145c484c110ea 0x13dc71c44bb8bca)) (q (w 0x8640b9850b14da 0x1d544a28705138e 0x12ec6b2885c82e7 0x13dc5ab417382e6) (w 0x210c4cd87f116aa 0x4f417e81730596 0x123c082810d01da 0x133a0b9c10b0006))) (q (q (w 0x97471c872f0e8a 0xba453a8a010422 0x1f143e18945139e 0x123c3b881730f82) (w 0x414085810d0006 0x5540f981f70372 0x280453a417382ae 0x11bc55f848f8fc2)) (q (w 0x55408681730c8e 0x19b41f5862482e7 0x4b4099894488df 0x146e08683088977) (w 0x154e3b885b71cbd 0x156e4de80f9135d 0x32626381bf0191 0x1cac3c1822d0589)))) (q (q (q (w 0x17140e9816c8adf 0x26dc00c89c48ae7 0x2fc2ff458f8a8a 0x17ec23d85fe8b2b) (w 0x78e0f1843e8b33 0xb122cecc4f086d 0x202c12f45b189ba 0x25c22ddc2191106)) (q (w 0x16fe0fb85bd9472 0x163e2c7810d02ce 0x231a215c10b0855 0x274427c842b0fe2) (w 0x3b407088a30032 0x30cc3fb442b92b2 0x1f8402982451796 0x21c54d80d905d2))) (q (q (w 0x2ee2af80bb0842 0x1f8462d83e318f1 0x363447243e385d2 0xf2400282390843) (w 0x10ac00c89d107c6 0x228c2de80bb12b2 0x308a11cc00301c2 0x1f8436a80871596)) (q (w 0x8e46358c7705d2 0x228c00186470176 0x108205dc5bd01c2 0x16f44ac80bb04a2) (w 0x644e885110856 0x1aaa05dc0e11146 0x168c472856f12f2 0x103c1fb85150b36)))))))) (q (q (q (q (q (q (q (w 0x1dbc36a8609185a 0x9d4204865913c6 0x191c05d8923009a 0x274427c87650006) (w 0x5bc0ca404d8032 0x171423f82c48177 0x290406581b501a6 0x8e63f08cf882df)) (q (w 0x9d64e2804d136d 0xf8e099812d10a1 0x390a204c8ed1d05 0x271408589f907c6) (w 0x157a210c9b7009a 0x191c1e48c770052 0xf2652b89d08053 0x342433e89ed01d6))) (q (q (w 0x3b2c0dc80870432 0x214420a85390b36 0x27141f18547020a 0x3ae08689b7009a) (w 0x3ac70d8ab10a79 0x4141f18851082a 0x1344e28547021a 0x108621088c7136e)) (q (w 0x390c184821707c5 0x26dc02689c50842 0x99c3818d048843 0x10ae33e88791af2) (w 0x25c426381f310f9 0x27b4741831f0bca 0x104c43c45158372 0x25c2215c67d0856)))) (q (q (q (w 0x145418f857719ee 0x85c4e88c170856 0x4cc1f1858f12b2 0x27142a38e4302ce) (w 0x108404389b7009a 0x231c2bb85148843 0xf8c4ac8ecb0216 0x4344db804d138a)) (q (w 0xf8c08288510792 0x26dc02689c5021a 0x12cc68e85da8793 0x99c22b857705d2) (w 0xf2462a867d13a2 0x166c08588c7010e 0x41442884150a72 0x271408683e30a8e))) (q (q (w 0x231c07589b7009a 0x357a075c4210216 0x6ec67043c98e56 0x16f41cf8cf71a06) (w 0x1efc2cd85b713a2 0x1dc407589a70f6e 0x10864db804d138a 0x144a215c3a70b79)) (q (w 0x108421585bd074a 0x1344e28a1111ca 0x1cbc74a442b936e 0x2eb41d78e708a2b) (w 0x10ac28681670b7a 0x10ae28a83090792 0xce40c5856302f9 0x4b43ff8e6b141e))))) (q (q (q (q (w 0x1344e28a110856 0x62e28a8309136e 0x3952204c4091a39 0x6ec43e88e50262) (w 0x15dc26085e5038e 0xe7c2898cf71a06 0x269c02689c50b7a 0x102620489b701d6)) (q (w 0x143475689430b39 0x269c014805b0102 0x231a215c9b701d6 0x74c2afcead03ae) (w 0x10822b7c1b91caa 0x2eb41d283af1ce2 0x3ac2b788e50b7a 0xc2420483c9136e))) (q (q (w 0x1b7421088e48adf 0x3a0c5d683a503ba 0x5440ad856f1a3a 0x62c2a289d10812) (w 0x1344e283090792 0x7a42af4151936e 0x3ac2de81b903e6 0x383453a418b936e)) (q (w 0x7a40538a010b82 0x1f0468e8e8303ba 0xf8c3ff82110316 0x54410b88510a06) (w 0x10264db804d138a 0xf8c204842b02b9 0x85c4db804d138a 0x15145a5440982a2)))) (q (q (q (w 0x2144281840913a2 0x27140a8821707c6 0x2dc20a8c9b7009a 0x276c2de853503d2) (w 0xa42b782090432 0x27440ae80eb134e 0x4cc03881630a8a 0x26dc02689c502a2)) (q (w 0x86429a89da8813 0x48c72244218412 0xba446385770842 0x102468e8e8303d2) (w 0x58c0ae854513a2 0xa40a8813300e2 0x269c4db804d138a 0x3a0c583415181d6))) (q (q (w 0x292a204c9a713da 0x10841338679189e 0x10240c58d1d05d2 0x42c46380ed0aee) (w 0xa40a881050a1a 0x26dc07589a70372 0xa42df89d08053 0x2941cb816e8053)) (q (w 0x6ec43e88e505ce 0x16f44768409038e 0x42c463857710a2 0xa40b2854513a2) (w 0x414286810d07c6 0x26dc02689c502a2 0x13f40c7402981d6 0x3ae525850b09f6)))))) (q (q (q (q (q (w 0x54609985471325 0x5be2a2812d1c21 0xa60148bef1245 0x1b1a0c5c41108ad) (w 0x1b0a1f1c29f0916 0x22ac2cd80a10376 0x1df445882010f46 0x102603c892d0fba)) (q (w 0x2bc66e8487150d 0x2be2057c7710142 0x2a1c0f08935164a 0x1e4497869b090e) (w 0x1792208c56b0efa 0x294424a84218376 0x2f6c3e784c10822 0x10242b580af127a))) (q (q (w 0x1f74658892d1196 0x2be3b8839f00f2 0x162c2d485a513e5 0x6fc2f244098f22) (w 0x1be2215c4c70823 0x178a179c5db05e6 0x22ac384854702a2 0x24b40de81bb110e)) (q (w 0x64497448b8372 0x7cc56a450d9262 0x15be5e489328abf 0x35ca0f1c72f03c5) (w 0x10545cd892b09b2 0x14e4446850307e2 0x378c0b5458f8a76 0x19f42c7416b817a)))) (q (q (q (w 0x1676542892a8b1f 0x1382057c75b015d 0x24c06644d589aa 0xbac04080d501a6) (w 0x1f8446d409383a6 0x24e26a8092819b 0x14440d0856f127d 0xa1c70788aa89ab)) (q (w 0x1f1406887e1019a 0x24cc28881a1127e 0x56437584d505a2 0x57418a892e89c3) (w 0x14440d0893f0e96 0xb44068808709aa 0x31840768004862b 0x24bc5ee84f90a16))) (q (q (w 0x68449f874b01a2 0x16ac27084d50a22 0x315c49381dd062a 0x198c5ee41a185a2) (w 0xc56270893d0a22 0x16ac49580b502b9 0x168c0d088ca816b 0x135618a892d1266)) (q (w 0x68618a81a11259 0x232c4928df9125d 0x122a0d0c4d50342 0x6844988933037e) (w 0x13dc5be8f08862b 0xc544658a110262 0x8c406885df0372 0x15d43e285470852))))) (q (q (q (q (w 0x24bc4998079127e 0x22aa245c1a11262 0x13040dd893d019a 0x24fc2ba85db0bbe) (w 0x39d443181f30d5a 0x122c496892f01a2 0x135662b89271266 0x21dc2ba8b6f1279)) (q (w 0x32c40ee8397127e 0x315c49384d51196 0x24c449780d11266 0x122e245892d0342) (w 0x24fc49e80af0399 0x1f4c3e287cf124e 0x68449889330916 0x2f3457940af85a2))) (q (q (w 0x68449885471d96 0x73616881e901a2 0x15d40e68b071259 0x24f435687c1127e) (w 0x24cc06681e911b6 0x736168892f01a2 0x1cbc3ad852b0a81 0x24bc057859b0ee2)) (q (w 0x24cc26081a11262 0x14e425586988917 0x6844988771111a 0x150226ac0af0b36) (w 0x1dc425580a901de 0x24c457980af0b36 0x562054c2d10342 0x3072077c8ab039a)))) (q (q (q (w 0x3bcc37241cd853e 0x24c426a86990a8e 0x35a14fc2d10342 0x367c14f8095014e) (w 0x166c49280a9039a 0x24c40778183015e 0xbac06a8b770342 0x25616880d10102)) (q (w 0x35404a802b02b9 0x34417582d10102 0x2540f98158812b 0x151c2c7409585a2) (w 0x684498877101a2 0x2a616880af0b36 0x35e17486730471 0x24742f2818d018d))) (q (q (w 0x35c13f85c9127e 0x166c04a88630986 0x24bc0778577015e 0x8c49981a11262) (w 0x249c3f080d105a2 0x256054892d18ae 0x1540b58b85127d 0x3bc2bb80950966)) (q (w 0x68449882d1125e 0x84c78240959266 0x9c404a8af300f6 0x249c01182e9014e) (w 0x68449880d118ae 0x25616880af0b36 0x59c06a802b1255 0x151c0f982e716ea))))))) (q (q (q (q (q (q (w 0x131c49688630e12 0x24c449984b30982 0x34416880230342 0x23cc21f85608153) (w 0x318404385470826 0x24c40688bdb14ce 0xb44057859b0342 0x17940548158818f)) (q (w 0x15dc04a893d0f9e 0x256497893301de 0x14e43f6873d1761 0x232c0988a231422) (w 0x1e40438547062a 0x24c43b880d10852 0xb44057859b0342 0x4240cb4079812a))) (q (q (w 0x129409084eb1256 0x1bc06a80cb00aa 0x1e43f68a030122 0x4c446482d50102) (w 0x166c16881a11262 0x232c0e488ab015e 0x73c43181b90382 0x34404a8933124e)) (q (w 0xdec35f85b280df 0x1a64055858d04fa 0x232416a808116da 0x73c43181b90b36) (w 0x24b4098848b01a2 0xb44057893d00f2 0x704465806f0b86 0x72445581a11262)))) (q (q (q (w 0x1be4998095124e 0x3cc06580910625 0x232416a806f015a 0x22ac46580810262) (w 0x73c0e481c110c6 0x24c40688933124e 0xb44057859b0342 0x3ca037c0950372)) (q (w 0x1672048c131072e 0xb9c521808d15e6 0x10ac0dd88631156 0x17540dc80911196) (w 0x2bc04a85d9127a 0x8c0d089311266 0x23606882d100de 0xa8c1ca8b530811))) (q (q (w 0x22ac1738b6d0172 0x232c21581bb10c6 0x176449e85d51252 0x1e41188933015e) (w 0x1bc356893f0046 0x34416880950372 0x267c431408d811a 0x2c344558349038e)) (q (w 0x57405a80ed0212 0x166c0468131072e 0x17640d08931125e 0x8c05789330baa) (w 0x6e403786ad127e 0x23606882d1012a 0x2bcc49583f71a99 0x23402d807b086a))))) (q (q (q (q (w 0x1e4496806f0046 0x166c3b880d1018e 0x175c0d0893105a2 0x8e49980af012a) (w 0x1f8445581bb050d 0xb440688933019a 0x1be01186eb012a 0x2d2418980550889)) (q (w 0x24c09885010ae6 0x22ac465808105d6 0x73c0e481c110c6 0x6e4011806f124e) (w 0x68449882d1012a 0x1432011c93301a2 0x143202ac0230a8a 0x2a7c02a8927024e))) (q (q (w 0x174449282d1063e 0x119c0f240238046 0x1be3a5850880ab 0x228203cc4ab1de5) (w 0x2152046c8c501ea 0x23c049ce77020a 0x34c06a81ab014a 0x2565eb83ab071e)) (q (w 0x2404054c3231229 0x13044cc8083012a 0xdb45eb87e71386 0x12cc0dc8dbb12c6) (w 0x21c40e288950bb6 0x26e42bb85df038e 0x34c17380a88157 0x4140868855014a)))) (q (q (q (w 0x2cf2056c0830966 0xfc4e140af9742 0xedc11082ed1376 0x39dc50a80af0612) (w 0x2f5c2598083015a 0x285404940ad91b2 0x24e46c8dcb1bce 0x152c04180950159)) (q (w 0x252c05580290126 0x12cc44a887111b2 0x6e40e281c70376 0x36ec2ef85db12c6) (w 0x20e4dc88b90aee 0x11fc27584a10161 0x29403680d30196 0xa0c5da8d588127))) (q (q (w 0x256174836d0eba 0x1f9c04a8ccb0771 0x14640b9409586da 0x2804108830902aa) (w 0xe7c551857905d2 0x7a445c80950052 0x2ae53a8a5f1352 0x26a40a1859b0105)) (q (w 0x7dc55183a50f8a 0xa4055836b073e 0x2563f088ed012a 0x2f1403589df0445) (w 0x2b619288948157 0x28c4057c31b0045 0x252c35680a88163 0x31e5af8962816b)))))) (q (q (q (q (q (w 0x23b401140d1816a 0x3be18d894a81af 0x1f0477885130046 0x3444e287c712c6) (w 0x3ce29a8a3e81a3 0x245207acb3d0045 0x2d44e2410997ee 0x26e43e987c512c6)) (q (w 0x2c44a540b581a2 0x1f0467e80ae8163 0xc8c53a8914815f 0x2bc35b879d1402) (w 0x2be4a587c10162 0x2c644a83251295 0x2bc4e187cf1546 0xb22057c39f016a))) (q (q (w 0x8a068c4e30ce2 0x2a8c05641219106 0x271405a839f0f8a 0x2be063894b015e) (w 0x33b205ac36d0045 0x16d400841278202 0x107c5d2415989e2 0x1824335839282d7)) (q (w 0x1dbc3c187b882e7 0x6362bb89b68307 0x8a0cbc2fb17c5 0x4ac1d041a1979e) (w 0x7262e08054838f 0x26d20e6c2b50489 0x644da41e581f2 0x1dc40a742319386)))) (q (q (q (w 0x39ac0a883a0829f 0x1524118827f9b8e 0x2282118c02303ee 0xc6c1188283864a) (w 0x4640e34231934a 0x2ccc43d428784a2 0x177c0dc81bf1402 0x15d474188e30b46)) (q (w 0xa1a14fc1e513da 0x3a9a164c309042e 0xd7414f82c901da 0x36455f811d1212) (w 0x4f4191892114fa 0x1d2c18d8023134a 0x7944f68231139e 0xa7e4e180030c8e))) (q (q (w 0x12bc3af8609080d 0x3b4046804314aa 0x238c1ea83f71d4e 0x47c074806f19ce) (w 0x191c14f88a10a9a 0x26942ba800309f2 0x273c741831b0046 0x7944f6874b0462)) (q (w 0x9fa046c9b51386 0x2694141854703ba 0x3a6046831b0046 0xa0c08fc54704fd) (w 0x23418d8023134a 0x2804587834683cb 0x4b4721427f84fa 0x1b4c67e429f820a))))) (q (q (q (q (w 0x2d543e08e8314fe 0x4cc29c85650b36 0x1eda168c547082a 0x2cf41d282b90ee2) (w 0xc241e4825d0766 0xb441d0810d042e 0x7a446289b5053e 0x8c14181b9139e)) (q (w 0xb541928a7c85ab 0x234118831b134a 0x158c44642d583ca 0x37c0bd85470292) (w 0xc941a388a10312 0xc2470d830b0e56 0xb441d040df85ee 0x7a414f88c5136a))) (q (q (w 0x85c14181b9139e 0xea41d7880b01be 0xc6c01189a505aa 0x794074808d0462) (w 0x37e1918920811b 0x33745188c910611 0x23406f40e986da 0x37e04380d8811b)) (q (w 0xa046c08d12ad 0x165c0ec4189895e 0x1ae20ecc45d08ce 0x6444a41e585ca) (w 0x6471342319126 0x644d742839a7a 0xd5c58642d1937a 0xbb6677802285ab)))) (q (q (q (w 0x146a18ac0291145 0x19f450b436d843a 0xe4e00189aa871f 0x2a5a203ca6b1371) (w 0xaee15d852506ca 0x13aa1b2c3890025 0x17140b643898946 0xfb61f6800c82db)) (q (w 0x26221c4c47f0711 0x652204c69d0ea6 0x1e5402644458302 0x1d4c283448b81f2) (w 0x331c01144a18d3a 0x190c54784568957 0x197476744af88aa 0x1386096853a89ab))) (q (q (w 0x3614275c1330741 0x141c0968d848a0f 0x14360988cd48a0f 0x10b65cb842d1721) (w 0x1a746e68b9d0b15 0xd2448845198aea 0x14ae2ba8c8f0a4b 0xf4229dc9b31af1)) (q (w 0x14c257454d801a 0x441e544af808e 0x3e44b143cb8026 0x180c646456192c2) (w 0x15be11f8eb504c6 0xbd430c834917d1 0x19741ed87571672 0x1b842e38ada8ae7))))))))) (q (q (q (q (q (q (q (q (w 0x1676742887a8b1f 0xf2a2a6c0110a99 0xf2a2c6c5850b1a 0xbec1b245a99b4e) (w 0x16ae2bc88b886cb 0x12b226bc4d70795 0xd3c57780bf174e 0x1b3c0f145b58b6e)) (q (w 0x16dc2dec72b087e 0x11742518bba8b7f 0x170e02a8d7b0f6a 0x17dc2ff81eb0b2d) (w 0x62a2e4c46708ba 0x30020c5c3cb1cc6 0x1dc402a45d589f2 0xdae1b580228baf))) (q (q (w 0x1cac65b85b71af5 0xda418545d98e5e 0x12a456d45e1843e 0x178e3b885c70f52) (w 0x168625c85a10bb5 0x10462ba84c30821 0x1ed438887771635 0x17b600189128bd3)) (q (w 0x21a2286c40d0a19 0x19c408845ef8ce2 0x1b7471487b68223 0x17e62e585f88bf7) (w 0x2432085c10b0045 0x8a308c4670b82 0x211c15542f985f2 0x39d230cc511080e)))) (q (q (q (w 0x7cc46b886f0b46 0x404155854f0d5a 0xc19185ed0c32 0x5e63f381788bdb) (w 0x2fa1b0c66f06c1 0x8a30cc4e90fc6 0x844011421d843a 0xc2e18580228423)) (q (w 0x8a187c30f0045 0xd74011430d861a 0xda61b4802286bb 0x8a188c3110045) (w 0x43c01143098612 0x45617e8114821f 0x8a082c1050045 0x1d74011410d821a))) (q (q (w 0x18a63af80228c37 0x8a183c3070045 0xbdc0114217842e 0xd8e1b1802285ef) (w 0x8a10cc2190045 0x884011421f843e 0x89e17e82268443 0x8a182c3050045)) (q (w 0xddc011437986f2 0x18b6563802286ef 0x8a327cabf0045 0x2f94011465d92ba) (w 0x181e30380228d03 0x8a343cb8d0045 0x92c011468d95ca 0x1a6660880228497))))) (q (q (q (q (w 0x30ca351cc170045 0x2bb401146a785fa 0x1abe71d80228d57 0x8a35ccd170045) (w 0x23dc01146bf9a76 0x1b1e51780228d87 0x8a367ca310045 0x2eac01146d39ade)) (q (w 0x1bce59780228dbf 0x8a37bcb990045 0x320c01146fb982a 0x1c0e6e380228e03) (w 0x8a384cccb0045 0x378401147179c42 0x1c8e70e80228e3b 0x8a399ce2d0045))) (q (q (w 0x39ac01147379786 0x1c1638280228ebb 0x8a3afc2fd1c69 0x386c011420b8416) (w 0x1d964be80228ec3 0x8a3bacb790045 0xfc0114779905a 0x50e0a18022807f)) (q (w 0x8a3bfc98b0045 0x1e9401140398072 0x36606c80228f0f 0x8a1dec3bd0045) (w 0x144c0114793977e 0x5e00b80228a27 0x8a13dc27b0045 0x11c401147959436)))) (q (q (q (w 0xf601e802288e3 0x8a021c0430045 0x1ef4011406180c2 0x15662ac80228f3b) (w 0x8a23ac4750045 0x29cc01143f987f2 0xdfe1bf80228f4b 0x8a3d4c96d0045)) (q (w 0x22a401147b19302 0xbf617e83808f7b 0x8a1c0c5290045 0x13fc01144cf899e) (w 0x14a6536802289ff 0x8a25ec4bd0045 0xcec01147e59726 0x5360a680228677))) (q (q (w 0x8a1ebc3d70045 0x41c0114405880a 0x106620c8022820f 0x8a226c44d0045) (w 0xa401145bb8b76 0xf261e480228053 0x8a28ac5150045 0x2c54011451b8a36)) (q (w 0xb2616480228fd7 0x8a08fc11f0045 0xc5401140838106 0x1fc65708022862b) (w 0x8a04ac0950045 0xa7c011436d86da 0xe3e1c78022853f 0x8a06fc0df0045)))))) (q (q (q (q (q (w 0x3a4011417382e6 0x135626a802281d3 0x8a216c42d0045 0x14ac01145198a32) (w 0x15ce2b980228a57 0x8a2f0c5e10045 0x1514308402386c2 0x6ae0d5822886c3)) (q (w 0x11ba114c75f1a25 0x7dc058446f8c12 0xb562bf82d48ebf 0x3bc44a5831b0f25) (w 0x11e4311475f8ebe 0x7ba23cc6b10e2a 0x26ea358c7a10d36 0x199432d89150432))) (q (q (w 0x294417e868c8fe7 0x11441fa861d07f6 0xd540048e9d0316 0x11742da84270b6e) (w 0x23d41a784a90996 0x1f6c3b885430bb2 0x62e1d18aef057a 0xbf63c282f70e8d)) (q (w 0x34a21aac4cb09ad 0xfd638083090ad6 0x1a741fa83490811 0xbdc1b1831087eb) (w 0xd5434885d686c7 0xfee2db85ff1b86 0xb02204c6a30c49 0x9dc1c18abb075e)))) (q (q (q (w 0xb062e58db284ef 0x19d41be8bf90f7d 0x1cf429c840f0dc2 0x104c3b985370e82) (w 0x18243b78a2086fb 0x132e06e81388707 0x4e42d78b9b0a79 0x25ba0acc54302b2)) (q (w 0x161c5cd44d7811a 0x61c15445af8b02 0x4520c3ca7b1126 0x21c41c868916ea) (w 0x1ea41558aa11476 0x19943ad891313c2 0x10a40c389b518da 0x4561cf89af0ba2))) (q (q (w 0x1d6c4da82bb1225 0x265c63486630cd2 0x4563f489af022a 0xaac5508a3b0155) (w 0x26a408a85ed132e 0x2ae3f4839f0ba2 0x104c3478a1906e9 0x2ac4d787730a86)) (q (w 0x32606489b48157 0x1b3a08ac1f30d59 0x45444982050ad6 0x26a408080c910de) (w 0x224c1928948822b 0x1864d58061030f 0x2524192854f1125 0xf4030811511ae))))) (q (q (q (q (w 0xf437d86f280c3 0x45605a87e70a3e 0x128466b80211035 0x1efa102c69d190a) (w 0x27a154c7b5075a 0x7cc1b4863707ae 0xc2401a86a303d2 0x884381807d07d6)) (q (w 0xaee0f980d68557 0x1dc43c185c10f69 0x1d1417c815886eb 0x3e402641598e72) (w 0x10fc42d830e809b 0x1ca439c830e875b 0x12862db859487af 0x147e5cd8ad71971))) (q (q (w 0x9cc1b784450339 0x13a423d8a3286df 0x344429a44458b6e 0x36d22a7c3db0ea6) (w 0xd0e1a185410262 0xeda04ec02d0139 0xee216cc2d903e6 0x21c216dc7e105b6)) (q (w 0x6e40f985e50986 0xc0e10483028b2b 0x16d65b0828f0e19 0x175e1bc810b0619) (w 0x1a741fa85ab1909 0xf044dd87dd138a 0x84454a821f0fe6 0xc244e189b90412)))) (q (q (q (w 0x280405780d70dbe 0x2b4a2d5c31b0722 0x13c2f284b3098e 0x84416e8b7b04ba) (w 0x15dc0dd80a9015e 0x1fc408288b91386 0x26e418d810b01ae 0x28042d589a90ebe)) (q (w 0x3d22d5c39711b2 0xe542d585ff8636 0x1cdc6ab89ba8b57 0x26e443884c70636) (w 0x1f8c16182e71016 0x2bc2ff83bb076e 0x27142d588771386 0x3b458645ff8d5a))) (q (q (w 0x36944d489bb007e 0xd24057836b01be 0x2c0a30ec31b1372 0x2e243f58b0d04f6) (w 0x22e46d289a90a96 0x18744cc831b06d6 0xedc3f183491372 0x2bc2ff82d3077e)) (q (w 0x21dc4e186ad138a 0xc6c06f427b8b56 0x198c32d89991376 0x16ac43b89c304f6) (w 0xbe418640a98152 0x16ae054894a84f7 0x17fe5af896303e6 0x18765af80a912c5))))))) (q (q (q (q (q (q (w 0x1e443c683591a5d 0xe044e2820f0e42 0x16944cc84bf1386 0x16542f2838d0856) (w 0x22e446c85770106 0x18740dc81e903ba 0x26e42ff88711296 0x1d3c5af89630ebe)) (q (w 0x2bc4bd89bf1352 0xc6c04a40838c1a 0x270c4a5810912c6 0xd5c4ac40958162) (w 0x20fc31140b1915a 0x83e3a5878c8213 0x1eda1abc7e11b0d 0x19b41c144bf9402))) (q (q (w 0x78e39481e28707 0x2da22cac3550bed 0x12dc37a45a58982 0x1b4099815c896f) (w 0x183611083108bff 0x3aa30ec03701d5 0xc42073c75901ce 0x1b6c06d4637965a)) (q (w 0x102c29140db9736 0x20bc30980010036 0x1d5c22d8819102a 0x6392861709f6) (w 0x6e21b84910a45 0x16dc3ed806b0b29 0x3e43af406b8a86 0x116e3b9858e8817)))) (q (q (q (w 0x1fa42db8a011959 0x268426989d48923 0xeec3038a5c89a7 0x7ec0fb840b0eea) (w 0x102e18d80b50fd2 0x148e30d80b50619 0x247a2c7c2170611 0x102c18d8789064a)) (q (w 0x1e842b687a28817 0x16562bf858a8adb 0x7ba303c3490d31 0x2c3c17941ef8c9a) (w 0x126417d8e1e8c27 0x16ea1f0ca0107c2 0x126633781211662 0x231a2ddcd671291))) (q (q (w 0x25220c6cda5031a 0x131c0b4461796c6 0x83a336c86f02d3 0x252a037c06f0e42) (w 0x1a264a689490032 0x127e4b285b7093d 0x9ba370c41309bd 0x119c2c8426f87da)) (q (w 0x75c4d443ed88ba 0x7cc45c8871098e 0x2bc0dc8aa303d2 0x258a0ebc963012a) (w 0x75e1cf81d70b56 0xfbe1f78cb71d5d 0xfa44e7852f1335 0x1edc2e083ef0dba))))) (q (q (q (q (w 0xa43dc89c71356 0x97415c87b687d3 0x3d41d283e887df 0xf241eb8349016a) (w 0xcc25583090a2a 0x3a2019c10d02ce 0x32121f4c61b0de6 0x1142233c69d0f86)) (q (w 0x14d44cd44ab899a 0x29c29985c10956 0x271c5268467139e 0x876104821d042e) (w 0x27242288da91335 0x1ee437189cf0a66 0xecc3b887b70dba 0x3d41d2809f08fe))) (q (q (w 0xc241e4803506d2 0xfa4014857f043a 0x26ac4e380330ee2 0x59c14481f30c5a) (w 0x9ba019c10d02c6 0x1b742e0825d0d0a 0x1ee437382b90dc6 0x99c5de409f8f6e)) (q (w 0xe941d9809e843b 0xc2405a80f5075e 0x92c11087390e7e 0x4340b380330556) (w 0x27e0518bbc8067 0xce00580331206 0x28e1048535138d 0x1efc1d9852702b9)))) (q (q (q (w 0x9741e482b90f6e 0x27c10b807b05a6 0x4341b480f51402 0x1f042b9409f8ee2) (w 0x280406b83bb139e 0xc2411089c706da 0x15fc29a426f821a 0x271c526826f0512)) (q (w 0xc242c782090442 0x27e0868029013e 0x2d41f482210611 0x28fc0868771013e) (w 0xce0eb89ab0066 0x16dc3f186df0f71 0x59c01383c907ae 0x43401981f70a8a))) (q (q (w 0x534420403383ae 0x19a432f890f177a 0x27e1d086470cae 0x7dc3ae80d70741) (w 0x15cc413414d8a8a 0xc343e08629138e 0xa439189ab0e3a 0x1d7451f82f90a46)) (q (w 0xcc0a68945020a 0xc8c5de426f83ae 0xfc4e386af07af 0x15fc06b894d139e) (w 0xa4137836b1176 0x251408282f90a46 0x75c019814d1356 0x29c0c1805484df)))))) (q (q (q (q (q (w 0x5f42b180558ee2 0xda41ae83a50766 0x273c3e187048307 0x894721848f1336) (w 0x119e4e383090976 0x5f452680f3029d 0x271c23382730422 0xc2418682090c52)) (q (w 0x774144857f0306 0x12ec1cf826f1552 0x148c01487231356 0x5344a2810505f2) (w 0x14a2019c03303ae 0x271c0338bbd0432 0x12c02b8b47086a 0x198c26283f7083e))) (q (q (w 0x121c66e40679336 0x162079c0b50d9e 0xe943db82b9057e 0xc2c0aa80f50766) (w 0x5363a2872f0a2a 0x58c0aac07107ad 0x2df41864183860a 0xa42bf814d0306)) (q (w 0x1d1427b854d01e6 0x159429e85c70e5e 0x1dc4144874f0a72 0x26ac0078133029e) (w 0x9fc16983d6829b 0x19c4134183851a 0x60c1854067882a 0x35620c1c72b0e7e)))) (q (q (q (w 0x60c5158ac305ee 0x1f0c4e741838772 0xa413b8b370dba 0xd2405a836901ea) (w 0x9be144839f1552 0x972079c61b01e5 0xea41918bbd0422 0x19c13781831402)) (q (w 0x15c028816301da 0x53420d841f0096 0x1dc40a7894d1c7e 0x75c0198133001e) (w 0x1460f988731356 0xc24033c2111401 0xf5a0a6c3d7074a 0x8c4e34183847e))) (q (q (w 0x19a432f89c9177a 0x5344a6426f8cae 0x201a0a6c05102ae 0x82432b874f07b6) (w 0x8641eb42778612 0xc2413b83a9938e 0x48c10c80a284ef 0xa42bf8323177a)) (q (w 0x9dc05a80f5075e 0x253414489c90cae 0x16415f8c0c8147 0x9de07a83b30482) (w 0xa2639687430619 0x107432282bf016d 0x9dc144818300b2 0x1dcc20f81f303ba))))) (q (q (q (q (w 0x56c0a6894d0146 0x4cc0288a3f02ae 0x1460eb80331356 0x35c73f83711749) (w 0x28e1b4835d01ea 0x271a05bc15502b9 0x186c31480290fd6 0xc2c12d856e829b)) (q (w 0x202c4e382f707b6 0x5540a683d70046 0x9bc1dd83b70f82 0x42c45d899b0e9e) (w 0x26ac0a8894d016e 0x1c422541838266 0x3d418282410146 0x54420f80b70306))) (q (q (w 0x2072051c133129a 0x3c43fd8cd70d4a 0x1f0c59b80fb016f 0xa8c2bf80d7139e) (w 0xdac07a80291176 0x272c04b8349016a 0x15c421940f18e9e 0x135437c86a10d3e)) (q (w 0x271c2628a051176 0xccc09088730216 0x202c173815d139e 0xc8c5de807105d2) (w 0xeec1db87c10586 0x28c4e4865701e2 0x4cc01b8097129a 0x28e4d581511336)))) (q (q (q (w 0xcfa078c3ab1011 0xbdc4e3830b07b6 0x1eb42a041838242 0x1d84294874500ae) (w 0x60c13e8211099e 0x3c41e087c1029a 0x1c40ae810b1176 0x5444cd874f0266)) (q (w 0x9720a6c3d70c56 0x1c4033823f01e2 0x5344e48323177a 0x5444cd826f0146) (w 0x8645de40679356 0x3b45d483a881e3 0x536104815502ba 0xabc0a6812307ad))) (q (q (w 0x9bc051813300ce 0x25344d581511336 0x19e0eb803300a2 0x28c03383691401) (w 0x14601981d700a2 0x15140b285b71d39 0xcc099805103ee 0x1d14186403383ae)) (q (w 0x140c64a40518e5e 0x3dc2ed83f7025a 0xc22033c4c10cce 0xc3a051c10b06d6) (w 0x22a07bc10505f2 0x19a44a3408b8576 0x21945c488ac829b 0x55601380770146)))))))) (q (q (q (q (q (q (w 0x16ec4ab877100cd 0x1e244a381550116 0x16e5de805b0f8a 0x19e4a38705129d) (w 0x176c3ca87451929 0x2e24456810b0f0e 0x22b2045c4c30f8a 0x19c0458b8906d6)) (q (w 0x251c2dd894910ca 0x16c099806d0096 0x2d5202dc7c50f12 0x6e40f488ad16ce) (w 0x252409685030eba 0x1f42a387c511e2 0x75c1eb805b00e6 0xda41b6405b8066))) (q (q (w 0xeb4687845080cf 0x1b6099812d0a8e 0x21bc6058ee91359 0x146455385e48117) (w 0x1f145de808d0116 0x22c03380a68117 0x246438181b903e6 0x151c155862d1b4a)) (q (w 0x10a40eb805b021a 0x36940dc88e70066 0x16c2a3862d0e06 0x11420aac1d70066) (w 0xf346d281bb1632 0x5545648015079e 0x16c2a3862d0f8a 0x75c099812d0066)))) (q (q (q (w 0x35dc12186a282ab 0x22a0c1c4130ee6 0x7cc0c186470ce2 0xaac3818da50372) (w 0x4cc0aa8441021a 0x151c3168429025a 0x22e0eb803300b6 0x14e2062c7c50189)) (q (w 0x4146d28a7711ce 0x157c0b1885f021a 0x151c31683190116 0x22e02d803303ae) (w 0x55616581bb1aa9 0x1f142ef81bb1a19 0x36940eb8a910b36 0x34ba0c1c0330216))) (q (q (w 0x5542d28d99096a 0x11cc145850b09f6 0x1d2c04b89ff0d16 0x2c342cd85db0bbe) (w 0x23c20aac0ed0f8a 0x60a120c105021a 0x22c0eb813d02aa 0x556019810b1b4a)) (q (w 0x11dc13682c70549 0x20740dd849d0936 0x17942ed8845104a 0x1fbc00387fb041e) (w 0xf7439084fd096a 0x292c2858d9901d6 0x2c341ac834d0e96 0x25c01b88ad0f8a))))) (q (q (q (q (w 0x36940768953073e 0x9044a380330216 0x6d2003c323029a 0x1b4c05280930756) (w 0x13042f281bb11ae 0x7cc4cb85d1136a 0x21bc0f980d710de 0x42c6d287c51712)) (q (w 0x4cc4cb87331522 0x75c0aa80070e66 0x1e0458bbd0066 0x2ef401bc3231291) (w 0x130419d82f28127 0x6540ce89d90302 0xedc01682210586 0x280406b836b0146))) (q (q (w 0x2d342ce402d80ce 0x87c14c8682814b 0xda417283090bd2 0x166c25980a70fc2) (w 0x35c0dc85df0bca 0x13044ab41558ee2 0xb44564181928e 0x255c47881bb12ee)) (q (w 0x4b40998947119a 0x17940dc815d0262 0x1dc42ba81550302 0x534049874b0f8a) (w 0x22c0038bbd07ae 0x1e01981d700b6 0x141a016c2210a35 0xfa4475806702ae)))) (q (q (q (w 0x72465681e11402 0x22141f683cb1a4a 0x1f74367877d01e6 0x186c05a87710de6) (w 0x17440eb80070052 0x349444640078066 0x22140a483ed0796 0x1ab43ce86cf01e6)) (q (w 0x16e3b8861b08e2 0xd1c0ae80e509d5 0x202c12c82f70f0a 0x163c1088a01076e) (w 0x42c1b581e90146 0xec473887be8117 0x28041e4852701ea 0x85c03d88ef0b1e))) (q (q (w 0x4b409983a100ce 0x1092049c5130ee2 0x1efc2a086e30dce 0x172c53240e58ee2) (w 0x2441e5414d8b36 0x534072856702fa 0xe9c04c86c1091a 0xa41b4835d01ea)) (q (w 0x1c8c28185d109e6 0xeda048c11f0742 0xc2410882591402 0xe8435783f30122) (w 0x574038807b0102 0x22c6d285930126 0x47c289805b0052 0x18e430540918ba2)))))) (q (q (q (q (q (w 0x1e1417b877105fa 0x3ad473c80588127 0x1efc04987410a42 0x5ea02cc7850ee2) (w 0x162049c5cb0b82 0xbdc185824f04b6 0x106c20f86e880b3 0x1efc02c872f0a82)) (q (w 0xbdc3c283470126 0xedc40582d30242 0x1d142f040598ee2 0x15c33f85410c52) (w 0x844327825d047e 0x1dc450087ad0756 0xc141d8812280af 0x59402b805901ea))) (q (q (w 0x4141d0813300e2 0x47c2898091021a 0x2d6c29c40578116 0x2942f2405994ee) (w 0x52402c40918372 0x844033830900b3 0xa7c0dc8a01074a 0x15c0f980910a8e)) (q (w 0xa4741808b1b4a 0x162049c5d100b6 0x151c14f81b9021a 0xecc1d783ee80b3) (w 0x85c2c783c901ea 0x16472181330742 0x24414f80870126 0x22c6d2805703e6)))) (q (q (q (w 0x174402d80291d06 0x29dc6ba40578ee2 0x19f455280d9042e 0x16614f8547010e) (w 0x3340538da50299 0xa4108805b8576 0x39b2045c057007a 0xe940e6830902ae)) (q (w 0x6e42ef859b0286 0x9743398da501ae 0xba40458aa50146 0x15c01e80290f8a) (w 0x22e019800703ae 0x2124435841111a5 0x3b9a048c7c51086 0x5f421283910f0a))) (q (q (w 0x56c27a814f1c9e 0x140c39180d7019a 0x1c40408091025a 0xba454087710116) (w 0x16401e80290fc2 0x75c003803300ae 0x164033805a80b3 0x75c02b803d0052)) (q (w 0x5a003c033000e 0x41413d40178216 0xf653b853c8067 0x17fa02bc7450615) (w 0x145403140598216 0x240b1802700fa 0x7cc7774027821a 0x12c028853c80b7))))) (q (w 0x132025c13302c6 0x1d5405b40518baa 0x19e09789e880c7 0x84416482e91849) (w 0x1f618480070a22 0x22e395873f0619 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,79328117759340907537941711575931007920335086705606696),(1,6980034645),(2,76171182104311845520310405),(3,106113140441140),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,626470203544907885590135119924),(12,15100207189),(13,31435797935132651807080456),(17,8523427196332261318708),(19,4990042280206309486184793900097588),(20,138548733771828),(22,1031427679029600308),(24,73753035317191153793925269),(25,1098981673440272436),(27,688169),(28,8892330547110898663476),(30,609131789255712103353644368004),(31,5460799257900634308660),(32,4353900032388126400519),(33,7121204408210624249908),(34,6612357717889013334045957464637512),(37,609131789255612997773428842548),(38,8322211925),(40,522470888928092228),(42,77379443796111523069804716),(43,1098994320172941364),(44,64985666469539169065558068),(45,7969862718693315846279),(46,80273342496821),(47,88557542911920581306949641),(48,9335016377731504570420),(49,1427417852666915953976600775938604863833817092),(51,7416311780993062305927),(53,9335133488917425873097),(54,36890438116140012752975411010901966900),(55,4722929492202869137476),(60,126457260597391),(62,554655475207383736485747523636),(65,1031441972680376372),(69,138001326964788),(70,131954348261448),(74,117655261069376),(75,67),(78,918828893057712269),(79,58336057849230305750753332),(80,1139545961829769405),(83,1085489570416959660),(84,7896075746246969180215),(85,76472860030788099417735223),(86,117657945423927),(87,14362353750),(88,1134992872098414645),(89,8264848494286016135264),(90,139101174472756),(93,56826413324833400558870668),(94,139104395911375),(95,1153040266292764879),(96,1126023616330735775),(97,38689795628728538238558237),(98,37783101264018667143929873),(99,14362869846),(100,72540271980257618375729169),(104,1085494518890438849),(107,132504104468532),(109,633898145938499794024397373641),(111,8449514115398290841652),(112,16912449561),(113,1013428677843787923),(115,8052379083746471807875246555832326),(116,76473561182722533409062964),(117,287234129043011769866463117318),(119,14362001461),(120,125905154768936),(121,139101979811892),(122,106115557081140),(123,1098968479300739124),(124,16979255381),(127,1135039057694302232),(128,16979599447),(130,84122639949876),(131,1080950232232017972),(132,574473396463451722683612102716),(133,86321931657268),(134,84122639835188),(135,86321663090740),(136,1085494518890438832),(137,77380587588827933050519647),(138,1139543210366345268),(140,7121204408210355814535),(141,1044958820420599941),(142,131956832239721),(143,8855405539812126695476),(145,6494042136800291659911),(146,126457259827254),(147,70925010264148),(148,126457259827253),(154,8523395679932774604932),(159,702645110458204181),(165,1843241),(167,120411020517526),(168,968384431541919879),(172,557138004968402314038240018484),(175,1085494519158989007),(180,4722875442960026279953),(181,69823804979442337566736519),(182,8080529676185585819798),(183,123709487784083),(184,4722803382616403992601),(185,1085494519158644788),(187,1572889),(188,1139543211641413805),(195,1245268),(196,1080990365681115221),(197,76473413563732299668332696),(198,138548934877277),(199,262470492295739760873408970758),(201,454914145604223049),(203,75564874335441878003196051),(204,69823878770930478168055943),(205,1293587518520363331346141255849648490618855428),(208,1130509070056456244),(209,38690238400130852246429769),(210,1139536614236217537),(213,927846536733384838),(214,4624936624419614004798504805015688),(217,609133602681357481412095959123),(227,8855153311844110745732),(228,9445840983204455735511),(230,126456656355462),(232,131956832010345),(234,7121222419309793493125),(236,77380550627777544346738844),(240,9335178527112857051329),(241,74055192953587822306640072),(242,77380144830927622167339181),(246,74357129229057803179794585),(247,486445391383535689),(253,1139534415212847257),(256,9445872511701321760988),(257,123158187999287),(258,11693407053131927256524673671852693229917710909469),(259,9445818460806728720560),(261,1139516818797789208),(262,10773132750418941878276),(263,576529479968325724),(264,95119098552372),(267,92919806599220),(268,125905424130100),(270,1044931881580167208),(271,125905692565556),(272,125905155432500),(273,1139530566855147724),(275,1026913085091250229),(276,7969714101555081306165),(278,9003096602489420095689),(279,9224444012877531635902),(280,123709420666904),(281,132506655138011),(282,4169432591651031146543),(284,8892375605649107067056),(292,1135012671898640540),(293,1031422181135917108),(294,15033172021),(296,554661822252404154026010263700),(299,563003285573984285),(308,83572682702980),(309,74357498236005667703169159),(314,16913186940),(316,15033172033),(318,12483674284),(319,7121289987050045800602),(320,9039760383413524357277),(321,1013429777288773836),(322,8264843990133075779605),(323,4868332966698653305901366318891140),(324,124807187431476),(327,12819341489),(328,8744279165676485886020),(330,123709420994624),(334,9445818460806795747517),(339,9445602263833949544608),(340,9224480053219892404385),(347,113260906135695),(349,1085473623337214004),(352,972895730300870809),(354,1135026966690889852),(357,7379368705414207340568),(358,38689795678274731679162409),(359,468426593351049284),(360,126458938441830),(362,4722929479555867713556),(364,7121298999746925633681),(365,1085473625820594351),(374,77380587633869974691758132),(378,309520072839546483521494786068),(379,12550823988),(380,12013690932),(382,9076897086833086128180),(385,408558903202503555176678727700),(386,103914923008052),(387,134701248585780),(388,103365100077108),(389,1098981675118133300),(390,1098981675118002228),(391,1098976176620339252),(392,9002857882567748780084),(393,12819202207),(394,138546787024920),(396,7969961819875954598024),(410,12885426201),(416,9261337509272361509036),(417,40878710337945455283104811925793628313),(418,1153056759436763291),(421,14905446628856040898589),(423,9335133491666540486862),(424,16980295734),(426,1080987620258488521),(427,9224480054867213664431),(429,74357830281905344559308966),(430,106115557187636),(431,123158187999285),(432,74357424422003927749820569),(433,9002853371271070253108),(434,74357940935334443680751763),(435,1103514415360712870),(436,106115557072948),(437,106115556941876),(439,477897147109524877472645136524),(442,140753462059223),(443,139100905906228),(444,139100905775156),(445,139100905914525),(446,8523395679932774998217),(447,626466878298031200566765748248),(448,1139543212245458996),(449,8523427196882688213143),(450,1126032413497737409),(451,9445818464106941358256),(452,8855513638850856026253),(453,106115690315806),(454,4722803382066983731231),(455,72845197092188886196756532),(457,123152282419287),(460,77380587615855029379383470),(464,131951194325124),(465,139103322169534),(470,67103352950434544265363508),(478,783720903834050612),(481,131951596797993),(482,76473634987712128990503090),(483,4722803382616874033183),(484,137999716352052),(485,131956026753228),(486,108311694327940),(487,109411205955716),(488,116008275722372),(489,124804368744580),(492,508962288800735305),(495,10201235511),(496,4706091024656767482253065239896211),(497,138554371768461),(498,11953940561512800755716),(500,9335160512162645049396),(504,950370032562618505),(506,2542513648970806529257551908046020154373865508),(508,1139500876215558196),(509,9445746394417134641312),(510,5756068777312087449624),(511,138554572800129),(513,4722929479556337475609),(514,70126220964844823118905396),(515,139103255052384),(516,73753035317174658703458356),(517,139103321989175),(519,1044962122311262409),(524,9335083949869669654580),(528,4722803382616403992605),(529,4722803378767912312864),(530,1035941177416278150),(531,9445872500154771898583),(533,4722875442960026296337),(534,1153027618217533492),(535,3984965149814021595209),(536,140751515803838),(537,279808000370424893023302664236),(540,8191327264453851922564),(543,1103503968993730758),(544,69823435981488475943780484),(545,10200989749),(546,8302007728900069138585),(547,72846340893921841952358536),(550,7969754636150750879796),(551,7121298999746992791705),(557,1153060608331669711),(559,112709740839044),(561,12886147136),(562,113809252466820),(564,1245237),(565,120406322233476),(566,576529477887762492),(567,9003051565391755378821),(570,9445872498501812912180),(572,77380144830940816575168676),(581,53332153114644),(583,1085473625686245545),(584,1139534415212847276),(586,1139514613868953628),(587,12885344309),(588,8523427192482896879668),(591,69823399047449237495742504),(592,9445746394417134690464),(595,1035953268822188056),(598,1076479072627450006),(599,574474001738252496559116836999),(603,38689795687284131567886409),(605,8265109703064537825376),(606,9445872513898734010420),(607,9445859000902036758700),(612,7121298999746992775313),(613,711652314142908550),(614,1085487370991116421),(617,1026930673384751189),(618,56823682940962375174004788),(619,131948912115776),(623,1013428127752855750),(624,74357129233564152391475347),(626,1139544862318100653),(628,1013428127618572441),(632,9076811514592278274183),(634,9076770979995400216723),(639,9445872508950931685428),(642,576529479028662357),(643,72544072572557683256926340),(646,7969961827575354613913),(649,1153027618821636148),(651,3800466176181677580310),(652,3002113571773605575642280528355380),(654,1153060608667254972),(655,40047699431855784914469329817591414848),(657,1139516820543406132),(658,6973445789340500926532),(660,569512871483460069971717062708),(661,316950432826297991761855283252),(666,3837377681477190885412),(668,999917878962077846),(669,70125999554385140944257157),(671,8449622213886123122823),(679,37782769240634789804351524),(681,1013428677844287623),(683,522469789684899860),(684,783716505653289012),(685,139103657705574),(686,20771540473460729793991271328740917277),(688,139102583783488),(694,633901773896676373164203671724),(697,38690238422648849913421876),(702,126459138875457),(709,576529479028670524),(710,1139542661952815261),(711,846769648611401780),(714,4722929492202399170589),(716,9445746397715736666272),(720,4722875442960026755151),(722,38690238422646651494244425),(723,563003285440184340),(724,8855410051111422886086),(726,262472003637517751443241058334),(727,9335065932723656401095),(728,76171218979794942963597436),(729,1139544861982818492),(730,633901773749088908676670750909),(732,1040455223410417817),(733,138544975421494),(734,633899658091961546534859497672),(735,633899658091961548184126939336),(737,42540407651381805589938204784939696284),(740,633901470742785173434148708505),(742,1004414879975858240),(745,8855013674963740401737),(747,9335151477473183735860),(748,5192905999089717960128788084482249),(750,1004404982089474194),(752,9003042538399747907636),(753,9445872495206701088975),(755,1044962122311327951),(758,9334921753205559337015),(759,8892402627247341117606),(764,9445840983753204531359),(765,77380476935391137280688303),(766,7969957318475283374213),(771,124805576106036),(773,15436906723),(774,73752924452052735045443636),(776,9076834032590415126728),(777,334869421744668500898642563968414285168688),(779,85768417288246),(780,8302007728900203356313),(781,16980549684),(782,334278873366945619995452317716),(785,1062977070777794724),(788,16443547700),(791,80273342496809),(794,1076488417469587590),(795,604171565252566992884712636468),(797,8302030241949530955840),(801,1071984270166769830),(807,8560158540048412770356),(809,4353940564784773193801),(814,1139536612759437364),(822,43526052381569610316152861),(832,103363288014900),(835,623995531359238160629116338228),(836,14362083382),(838,139100905914420),(839,139103724904655),(840,1040455223679312073),(841,563017031214735452),(842,684615317376630808),(843,1026926275203768384),(844,124807187562548),(849,124805576818740),(850,4722929494951647879197),(851,1135011021691519029),(852,16107044917),(853,968361341596360756),(854,139101174309024),(855,1031417233333706804),(856,42540427933790802859669917120431038537),(860,134698496589876),(861,72543814219048257260617760),(862,1085493418036633764),(863,139104395567156),(864,1135039063399366828),(865,1139543211305590836),(866,1135039063399170220),(867,1139543211641372724),(871,139102986444852),(872,131954817966134),(875,7637744768020833730696),(880,1040455223410835657),(882,120410953269398),(884,1080995317645164718),(886,37783433390990833471946812),(889,1139545961829769268),(891,633883636688580807523528048656),(900,1139543209829457972),(907,1031427680103465012),(908,54432000286740),(909,1139545961830031567),(915,688181),(921,689132665597231156),(922,1112516666678870180),(943,123709421002838),(946,4612140935321771122740),(948,1080990364607520792),(949,1139543212447031489),(950,688193),(956,8301904131261742612532),(959,77380587507742246620610612),(960,1572948),(967,38690238400132502117711932),(969,1013416030373150772),(970,135802303709236),(978,1098981673708707892),(984,139098758209588),(989,140753462083774),(990,8560320698774203703348),(997,633901471333126026384050086060),(998,563003286044024861),(1002,4169450606599229415441),(1003,1035953271506542656),(1010,8855504620655411175476),(1020,14352044320389790793794),(1022,7711315545692551577648),(1025,5071211539956281692137301686345878),(1032,1153027620096802976),(1035,12885426229),(1039,139103724642493),(1041,3350845),(1043,141300197097568),(1044,1139544861647274177),(1048,3252551),(1049,14942340130748496445506),(1050,1035937875659399192),(1051,14610298737421724516418),(1053,76472491059855291508211846),(1056,1026900988382969956),(1057,900800198816596040),(1060,80273342496852),(1061,67707741866079089696358548),(1062,864771401797632064),(1063,9335047910077265846336),(1064,1134987379439861884),(1066,963850593599782998),(1067,1080990367291875392),(1068,1080989267780247616),(1069,999917878962077875),(1071,711654512695975969),(1072,126455716831366),(1078,8191322753158112985223),(1095,684627416702812184),(1113,309519165997544756919897989124),(1120,4722875442960026247185),(1128,1135039063399170237),(1129,711649014467035166),(1133,1153027618821611673),(1136,9445602257236074406041),(1141,42540427933790804778689802671530410144),(1144,80273342496822),(1145,1040449724912705683),(1148,1139543210634780829),(1149,1153056759436787835),(1153,8264902537481343279200),(1154,8892371098750474723463),(1156,69822882543159460287029401),(1159,1035908187637710950),(1160,4722929486155085283388),(1163,1080987067146379360),(1165,1035951070872674400),(1166,139103590424767),(1167,869278299288141848),(1186,1008886589873487968),(1209,1085491220020134095),(1210,9003042556542897651821),(1211,4612194980717128228937),(1215,72846340934460285912645768),(1217,702608274738290709),(1218,1153058959534121150),(1223,138548666662977),(1226,77380144857964065217847501),(1230,126459139653737),(1233,16912449589),(1248,1080995317645164711),(1254,574473094674898860917516206212),(1259,9445872513900344877244),(1262,117660629925952),(1274,131956831232054),(1275,131956697014313),(1278,6383316631413488566420),(1279,4722929492202869137428),(1280,12953575596),(1281,77380107892385333780930710),(1283,140753462083795),(1284,581026480848035924),(1286,131954818482281),(1287,999917878962176150),(1288,972895731106177177),(1295,1067421288924741716),(1298,4353927054535982620742),(1302,7121159369465303056526),(1310,4722875450107590475824),(1314,15301640245),(1316,9076811512392851906713),(1317,50583239688212),(1318,1026943871617933408),(1319,16912490561),(1320,1153060609204256956),(1321,1376309),(1322,131956697530473),(1323,1013428127148458119),(1328,1080989265364328476),(1329,131956428775489),(1330,47758325907515922109415516),(1332,1153060608666992819),(1335,1080989269927731296),(1339,968384434159108228),(1344,1153027619291390105),(1345,131956831232065),(1348,1008928926440464542),(1349,574474001627545014367587459225),(1352,689132662241525788),(1353,8560262140434176327816),(1354,105015844151461),(1357,8892235973167320187033),(1360,725163659089313856),(1362,8892375584755768656008),(1365,105565935476894),(1366,9445746396616225120464),(1369,9445746394416664535193),(1370,1040442026653720711),(1373,1135012122142826652),(1374,1080969473886789656),(1378,9445732861074572828822),(1383,3800484190580187258921),(1388,7969714102104837128325),(1391,436896998113927190),(1396,67705712652168438530211936),(1399,139104194666711),(1400,9335097462319832735908),(1402,139104396026044),(1404,3984965149814021595204),(1407,436895898602479645),(1408,8412616123095850721344),(1410,1080989263283986486),(1412,633898146676441616215547707565),(1413,9445818464106941382829),(1414,4722929483406306148372),(1415,16845750444),(1416,376377297995137173179649490968),(1419,4722803382616404385823),(1424,633901471333153050184327233708),(1425,4722929492203204681748),(1427,1026930671908069430),(1429,125357748953253),(1434,4612140928723895689241),(1435,4722929479556337475604),(1440,9076766473646993825942),(1441,4722929496600915632188),(1442,4722929483406306213948),(1445,1013428677844287638),(1447,80273342496833),(1448,67793224213266465923706883321838698527),(1450,4722803383716251172893),(1452,9224480053219691053215),(1454,38690238436166245865332809),(1455,14362001473),(1461,1108016365116547231),(1466,972865490711109768),(1471,4722803383716720926749),(1472,564561111289186329257218555968),(1475,12886147096),(1476,563003284634443793),(1477,8818340874743538581584),(1482,8892375605650248040624),(1485,981902929958609095),(1487,12886147126),(1489,562996688168656916),(1495,106115557081245),(1499,9445746381770133455005),(1502,1376296),(1504,138548666662967),(1507,38689795678274732820078640),(1509,1153027619291373721),(1510,7969898751339095335045),(1519,16912679036),(1521,75564874335441879278280861),(1525,1245225),(1529,126457260343401),(1530,1572905),(1534,105563317338167),(1538,463926292795432998),(1540,132506654875825),(1541,1080943081043664937),(1548,9445859000898815402159),(1549,77380144857962415681773744),(1552,1013428677844189334),(1554,7121289985950399848601),(1556,85772108734599),(1557,123709488111775),(1558,132506655170758),(1565,1134992872366907446),(1566,9445840983753674440876),(1575,9298185943824139460677),(1576,125355601207437),(1577,563012082607079492),(1582,77380587615845131224563870),(1585,131956697014326),(1586,131956697792617),(1587,125357748199478),(1595,1135032463845720169),(1598,4169401060404647960601),(1599,1139514613868970012),(1604,7121298999747663880337),(1605,4722875442959556911136),(1612,106115355779217),(1616,125359158239364),(1621,522470889196527684),(1622,1153060607727689918),(1624,139102650900639),(1627,972895731106570441),(1628,981897982156210240),(1639,4722929486155085381664),(1643,4722929496600915435549),(1644,1126030763626258622),(1646,1139544861982597308),(1653,1004420927289032734),(1658,316948317206122673910615498784),(1663,7969862721992052097172),(1667,1085494518957662409),(1669,122609975345182),(1671,108312969494662),(1673,972865490711117959),(1682,1008928926910218396),(1686,40878264035774078929452805408321667110),(1689,9445818460806795624557),(1690,4722929486155689402400),(1695,1108018014384038060),(1696,1139545961628442814),(1701,995384038536683655),(1708,132504104681649),(1712,782403796863485137507091390469),(1725,77380476935390587122335950),(1727,67103352950413652806238343),(1733,38689463587328064641073184),(1735,77380144848956865694474416),(1740,454914145604149268),(1742,4990042282019735149658621567631494),(1744,4722803376019267125279),(1745,4280153591239049781284),(1746,85770296369245),(1747,120411020517574),(1748,4612194981816908292169),(1749,9076883578784056942790),(1752,1076486768202145926),(1757,4722803383716251443229),(1766,37783101295547713162223652),(1774,1130525566757953671),(1775,4722803382616873762847),(1779,972864940955279495),(1783,8855513613009849483408),(1785,8227824370958781906973),(1789,77380144799411771899830473),(1791,436895897662758932),(1794,1153054010657718447),(1797,9445872506202152755387),(1799,4722803382616873754653),(1809,1153058959735447774),(1813,8191327264457945718919),(1819,69218973103236599478550661),(1830,981897982155882520),(1835,4612194978517769330720),(1837,4612122919273994133535),(1842,7047232732647506968608),(1852,131957436235919),(1861,1013428127752831126),(1876,126459138875446),(1879,1008926177124515936),(1887,138551351058545),(1894,108308070047764),(1900,1139541563112169662),(1903,9076870068535266394247),(1909,990898029215531060),(1912,1843368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2042006 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26b44da818d007d 0xfc46e40919356 0x6342148e0f09ae 0xc5378c6514c2) (w 0x2b7a049c39f0122 0x185446b81170e4a 0x15d41fa80431096 0x82401f865b0d3a)) (q (w 0x1f0c0f480070a22 0xf8413588408087 0x319452a82110b1e 0x26b40018647023a) (w 0x196c02183928147 0x1d940464043800e 0x28c02189cf136a 0xa243ca81e901ae))) (q (q (w 0x148c01483090ef2 0x1c18686290e92 0x28e108848e8087 0x1d9433084d7177a) (w 0x235a052c39f0006 0x35c0dc81dd1bbe 0x1f1400380a5136a 0x77470788dc814b)) (q (w 0x2944ec88bd01ae 0xa4003818d0f8a 0xc0518a4c814b 0x1c05289cf1356) (w 0xc03e8a548147 0x1bac3e180910126 0x1de400380430146 0x18a429180290612)))) (q (q (q (w 0x30641dc4043861a 0x28a052ca0104fa 0x1f840f480a5043e 0x1e5437586f301ae) (w 0xbdc18487790116 0x95c47140b78086 0x24a066c9cf118a 0x1e2410f80cd0f86)) (q (w 0x1e2438b809281b3 0x2dc06c80a50f82 0x10c17b80070ef2 0x3963ca808b0612) (w 0x1e244d5818d14c9 0xb6433280030243 0x2dc06c8a0104fa 0x10c17b80070ef2))) (q (q (w 0x50e0728bbd0612 0x28043df859b019a 0x22c3ca800701b2 0x53605b83090ef2) (w 0x6544fe8c990139 0x1eb454485dd076e 0xa5c1b7409d854e 0x7a404e87bf1402)) (q (w 0x22c3ca80070a22 0xbe417b83090ef2 0x24746a0409d8086 0x27406c40e981d2) (w 0x1de40038a01072e 0x1cc405b80e90052 0x5563ca83090086 0x3a4014809d0299))))) (q (q (q (q (w 0x1e540218731016e 0x2460018090813b 0x4bc1d0802d13ee 0xbe4003817f145a) (w 0x2d6439880e90052 0xac45de808b0f2a 0x1de403e828d05de 0xbdc1848c89016e)) (q (w 0x55404e844f0086 0x6540d4815c81d3 0x4be1128c510d02 0xe84033854b1a25) (w 0xa34074812f005a 0x2740ee807d089e 0x1c28881550f7e 0xc243bc808b0f2a))) (q (q (w 0xb605b804305f2 0x113c644828d1bdd 0xc243bc807d072e 0xb405b804305ee) (w 0x2334215886480cf 0x168c46b407d929a 0x3340a1809d9356 0xa40f480e50312)) (q (w 0x1b8c15987dd076e 0x22c3ca827d014a 0x10c17b80070ef2 0x296033802d016e) (w 0xedc01481e901b1 0x29410f828d07d2 0xc243bc8795000e 0xa2052c067016e)))) (q (q (q (w 0x87c47083e901b2 0x28041ca8a950f56 0x2dc0168067014a 0x1c3bc804305ee) (w 0x3bc2016c3090f2a 0x210a021c1f70f26 0x1f2c6324067813e 0x48c03340a58c8e)) (q (w 0x86435784090bfa 0xc32380a50c52 0xda405a80070a22 0x7741d780f5005a) (w 0x10c2a5802d0a26 0x13b2033c0070a22 0x1b741c387130862 0x191c50682bb1ab2))) (q (q (w 0x19c0018a0101ea 0xb41ae8369000e 0x47400140678086 0xda400380df1212) (w 0x199400140a586ba 0x135c0528bbd016f 0x2960038429073e 0x246c6d287c50f2d)) (q (w 0x37c34d8783130a 0x3814590870d0b9e 0xdac1a480f50dba 0x1c28880b50052) (w 0x280432382071502 0x2940018d5906d2 0xd74003875500ce 0x10c01680b50052)))))) (q (q (q (q (q (w 0x38142cd812080cf 0xdac07a8a010576 0xb405a802906d2 0x356454080670086) (w 0x177a052c02d06ba 0x2744da8da50f92 0xa41b580071356 0x2a041df81b9016a)) (q (w 0x2941b48a010086 0x157206cc02d00ce 0x3962bc858b0b42 0x21bc4da8da50189) (w 0x1eec2cd89ab116e 0x29406c8c990566 0xdac03380f51402 0x2d4014835d06d2))) (q (q (w 0x2722033c043005a 0xc32889170932 0x1f8441389ab0126 0xa41b4836b000e) (w 0x1f04021802d016a 0x48c09d40a580ce 0x212c04982190d5e 0xa41b580070a22)) (q (w 0xec43e08043016a 0x19c3f080f50766 0x39445b4093805a 0x3343a58097016e) (w 0xdac1a48093177a 0x1f0402180b50052 0x3d41518007014a 0x24e01680670fc2)))) (q (q (q (w 0xecc67f844d038d 0x24c08c802d00ce 0x31610b8266814b 0x33609581530742) (w 0x33400286470121 0xdac05282870a96 0x19c1d880b50052 0x24c1288119005a)) (q (w 0x1f8402180070a22 0x199426b400580ce 0xe7c3f08a0d0852 0xc0028bbd00ce) (w 0x3944da4005800e 0x3d43a587e10546 0x1c04b8005116e 0x2d4014836b0692))) (q (q (w 0x1603387c1005a 0x312048c7e1122d 0xec400580911206 0x2ba4128400b8c8e) (w 0xc00580910232 0x19c04980051356 0xb400385110086 0x19540018006800b)) (q (w 0xa005cbbd006e 0xb65de80070cb2 0x235c033c1dd01ad 0x26ac08a802904ae) (w 0x135c0168a910123 0x14003839f0016 0x2dfa005c4290086 0x235c04e8127031a))))) (q (q (q (q (w 0x144454889ab00c2 0x3094021810b000e 0x21c33e8aa5060a 0x135c1c782e9000a) (w 0xb6005839f0852 0xc1401680f90145 0xe7c26b867d154a 0x10c002810b000e)) (q (w 0x2c06f80870852 0x24e3288002805b 0x2522051c02d000e 0x18143528205046a) (w 0x63401487530c92 0x26c403089ad1412 0xb40518a911356 0x1444005824701be))) (q (q (w 0x10c00380050216 0x337434e80288017 0x1854247869b136a 0x82418283070422) (w 0x2ef411580710a52 0x18143a68acf180a 0x265c32b80070c56 0x1439989490016)) (q (w 0x287c1618bc6805b 0x337448e83b90d36 0x49c01480b50fba 0x195c00380431356) (w 0x26b4314800b132e 0x235c08b851680c3 0x2e244378de700b6 0x1ccc548802d00c2)))) (q (q (q (w 0x10c4d585110a96 0x140058997000e 0x1c410c8aa4805b 0x191c0e8899d17e6) (w 0x43400388430006 0x2c3158005020a 0xb40018657005a 0x8fc4e9400b800e)) (q (w 0xba455282650432 0x3192016c0710016 0x2ef401681d1080a 0x10a432f8669013e) (w 0x191c0028105021a 0x12645d188bc805b 0x13e4002810b01da 0x2ef4038864f009a))) (q (q (w 0x274a02dc007016e 0x2ef402d81d101be 0xe8404680b70cb6 0x2c0028105021a) (w 0x16e01680070c8e 0x1f14707806711bd 0x42c4e488bf1b4a 0x64026800b000a)) (q (w 0x8fc54d4061800e 0x122c6168a4c80cf 0x14076841700ce 0x16c03080070032) (w 0x1860388bbc80b7 0x4f402d8ba30595 0x13427c800501da 0x251202dc007005a))))))) (q (q (q (q (q (q (w 0x3b400c805b0916 0x1c0028105021a 0x15240d6860080b7 0x1c02d800280cf) (w 0x1ccc06f819880b7 0x1c60058005135e 0x19c605869d0ff9 0x1f8c1c1842d135a)) (q (w 0x1f0c0388bbd0cca 0x2ac2a4802902ca 0x105c03986eb1292 0x2c00289af0e66) (w 0xde02d803680cf 0x2ef455a82e70cd9 0x2a440858da5006e 0x282400589af0e66))) (q (q (w 0x14003805b1356 0x3cc32e88ea806f 0x1ae405a87dd0efa 0x16c03380370052) (w 0x282406440378dd6 0x7cc55088d710de 0x1c1cf803703ba 0x27201bc6eb00b6)) (q (w 0x6342ed886f1bce 0x152c4d584c11712 0xa402185110f86 0xdc4cb86630bda) (w 0x25240038a910216 0xde002805b0e66 0x26ac5c482bb10dd 0xb42f680290086)))) (q (q (q (w 0x25240038a91132e 0x16c0028037136a 0xb44828090805b 0x1ccc4d78037136a) (w 0x14003805b1522 0x129405c40058016 0x9c417181d501aa 0xeda003c07703e6)) (q (w 0x12940d580b90d4e 0x2ef2005c0cb01aa 0x23cc220402d84c6 0x11ec38840378a8e) (w 0x179c39d83848087 0xc9444b405b8b8e 0xc6c038c00500cf 0x11ec3854073929a))) (q (q (w 0x24617282a080ef 0x275a04ec5450c31 0x16ec72b409f8efa 0x43c30640a38f12) (w 0xfdc2cd885b026a 0x2ef403484350bb6 0x10a4314836b0046 0x13044bb894f08d2)) (q (w 0x252433180031296 0x16ec09e8c7d1282 0x22b40de88cd0f12 0x11a2011c0a3038a) (w 0x8844784069827a 0x216c29c8311026e 0x3b40a0843507ee 0x100421a40a38c52))))) (q (q (q (q (w 0x194c27e818f028a 0x1c642858a4b0aae 0x2963b1874f0cc6 0x5040518b27086d) (w 0x1a4355836b014a 0x233445685db0b36 0x254c2f281bd038a 0xc4a584c10852)) (q (w 0x28e63e89410cc6 0x256465881711199 0x250405189510046 0xc4a584c118fa) (w 0x5da011c9490cc6 0x15ac2ba80691dd6 0x174409e85510046 0x5a011c9490852))) (q (q (w 0x1f545de886503ce 0x25042d9869b059a 0x1bac002861b06f2 0x1a608180ba802f) (w 0x2ab2051c40b11e1 0x19f45de40a58fbe 0x7b46f980148157 0xf3c35688db0372)) (q (w 0xe843ec884907a2 0x214423582230ee2 0x2d0200ac46508be 0x213205bc7710262) (w 0x294c00a80b9864e 0x117c235832b1c9a 0x16440bc401588ca 0x28452988db091e)))) (q (q (q (w 0x1f043e9884d0ee2 0x17441958e4d002a 0x214423582230742 0x2e200ac46508be) (w 0x214400a89450146 0x28e2718354802b 0x247a05cc0050415 0x151c28640bb800a)) (q (w 0x3263b881c8818b 0x1782066c7710c21 0x171c1be40d58c52 0x37e2a183fa81b3) (w 0x1112072c61b0bad 0xe5416d40e98a8a 0x4161ca83568207 0x36ea087c77d03c1))) (q (q (w 0x1dc41b041158fa6 0x4663b885f8822f 0x1a090c6290811 0x197c21740078012) (w 0x49e39485bc8247 0x152095c7710b7d 0x1d545ae40559402 0x4d63ab82f4825f)) (q (w 0x6a09bc7d90b69 0x1f2428c401b8cbe 0x4f616e8bbc8277 0x2ef20a0c2df1779) (w 0x84c5de414385c2 0x5361088bbc828b 0x2ef20a9c2d31779 0xba45de415585ce)))))) (q (q (q (q (q (w 0x56e33c8bbc82af 0x2ef20aec66f1779 0x19cc5de41718cf6 0x60633a8bbc82fb) (w 0x2ef20c1c2eb1779 0xb5c5de4189849e 0x65612a8bbc831f 0x2ef2040c0811779)) (q (w 0x21c5de4085810a 0x1ee03d8bbc810f 0x2ef203ac0751779 0x8ec5de4199842e) (w 0x6a611e8bbc833b 0x2ef20d5c23f1779 0x86c5de41ad842a 0x1fe03f8bbc838f))) (q (q (w 0x2ef20e4c2531779 0x9745de41d584be 0x7761328bbc83af 0x89a0f0c2611779) (w 0x19343584205848e 0x1418f884c8417 0x2132108c8f1002a 0xbf41768105063a)) (q (w 0xf4c3b8877d0fb2 0xf4400a861b0742 0x117c232846b0446 0x23c4108888f10a2) (w 0x8462cd8e5a802b 0x84e1d0862f02b5 0x85631480f10c49 0x85210bcc2d121d)))) (q (q (q (w 0xf341e983310656 0x85210cc88f0426 0xf341e9821b80ba 0x1442642138426) (w 0x84c10fc329065a 0x21c22a42138432 0xe8405582690a8e 0x8661e683cf1086)) (q (w 0x191c325821b1081 0x36aa10dc3d3079a 0xc42a42218ede 0x2104102864b0432) (w 0x88e42484290426 0x2dc29b821111a5 0xc42a87710a8e 0x84c420864b0423))) (q (q (w 0x21241118005109a 0x88448783d1002a 0x88e1d083d3079e 0xf3c1e882110029) (w 0x196410a88408423 0x213410886470c96 0x88448783cd000a 0x8461d083d3079e)) (q (w 0x1acc38386ff097d 0x1cd4229884d0e56 0x21c19386250c46 0x191c32586591082) (w 0xf3c110890f079a 0x84411183a107a6 0x86418b88f08447 0x844111800310aa))))) (q (q (q (q (w 0x1852108c8490852 0x84442142238e4a 0x145a7884c844b 0x8ae2db8438844f) (w 0x14d448883011b31 0x210432f83db0aea 0x543e282190426 0xc32f8224802b)) (q (w 0x89c10f801510aa 0x86c10b42139092 0x215400182131082 0xf3c1138849002a) (w 0x8aa00ac3a1043e 0x544a282830a8a 0x5622f846b08ca 0xe8436a83cf0c79))) (q (q (w 0x1f14591421387a6 0xe840be8212842f 0x5413442138ede 0x86e111850a802b) (w 0x87e0a1818f04f9 0x1cec39e80790685 0x200c0da81b10e56 0x4c43b885cb02da)) (q (w 0x2ac22b416d83a6 0x1b2c25b41b1810e 0xedc2f983b8836b 0x88e23d851c83a7) (w 0x89620b81ab0c85 0x116415b8485019d 0x1174055818303ba 0x89e0ff80cf89b6)))) (q (q (q (w 0x4340a487450079 0xf601983090616 0xaa41da89c103ad 0x58c0b28d7b005e) (w 0x14c42068a770a5a 0xbe281873d0ee2 0x111a115c24d0009 0x92a11dc3e70cee)) (q (w 0x664184423d821a 0x140c53b423f821a 0x59403080b28483 0x2184016406182c2) (w 0x50c10e40b3843a 0xc6c002896482c3 0x91e4a68243863e 0x12003c08f000d))) (q (q (w 0x4dc111408f8636 0x170475786b50e16 0x1df43b78e230daa 0xc9405c422388b6) (w 0x298c4b2894d049a 0x2e64e787c313a2 0x17ea050c7710141 0x27c3cf868d08f6)) (q (w 0x92e30d877d0d6a 0x88a126c32d12c9 0x2bd4305422382fa 0x1dfc62e8747066e) (w 0x93e28085c1195a 0x1b0c30d824b1d5e 0x1dc4126822306be 0x2744203877d017a)))))))) (q (q (q (q (q (q (q (w 0x2e403989650f8e 0x1b741ba40b98f82 0x1dc4125868d1972 0x205a111c0a1017a) (w 0x93657a82230142 0x10942a8812d0dc9 0x4b45074251819a 0x9440bb888b0a8e)) (q (w 0x18ac129c5030b82 0x1094043845884ab 0x2c04525425789ea 0x118c12b854704b3) (w 0x22bc07e862b0ee2 0x36644af425792c2 0x258407e82570156 0x95465c824b08f6))) (q (q (w 0x15ac12689670ee2 0x95605e884f115e 0xdd465c86b500ed 0x9544b486d502fa) (w 0x5412680bd1942 0x1ad409b851c80ef 0x1b540be83751972 0x95a12ac0bd0ee2)) (q (w 0x15dc07e80151d9a 0x96212bc961115e 0x3f42bb825709b2 0x4dc36e837b115e) (w 0x92c35a8969017a 0x37fa09bc9610ee2 0xc6c63f425781fa 0x4dc0558b0104ae)))) (q (q (q (w 0x1ad412589610a3a 0xe7209bc2550ee2 0x15a436e834502ea 0x32e42e08375195a) (w 0x1dc43be8077026e 0x93400a8503017a 0x1704711825280ef 0x92a09bc0bd0efa)) (q (w 0x1dc09b8cb90652 0x1de00a80bd0ee2 0xf043d981ed08d1 0x154209bc7710772) (w 0xf043d9812703da 0x18d40bac7710772 0x1c4438a86d50156 0xca407941ed82ae))) (q (q (w 0x27c28e847b03da 0x28400a85030d6a 0x10f4372425380ee 0x7f41534255829e) (w 0x26c0488255025a 0xca4055871509ce 0xb9435b858504a2 0x29c384839102f2)) (q (w 0x4c2e08cad070a 0x1dc65880a104a6 0x1de05e877d002a 0x1474397847b03d9) (w 0x26e35a80a119ba 0x29c0ab814503c1 0x26a0a2c07f0156 0x10940ba409b8652))))) (q (q (q (q (w 0x5120f0c3750a02 0xb9427281e10652 0x26c00685c1014e 0x250408280a1048a) (w 0x2f43b8877d0636 0x1f4c08080af00ee 0x222a04dc7c10172 0x29c3bf41458656)) (q (w 0x92c00685c1078a 0x26c361861b0d7e 0x93405e87710c16 0x1f4c08080af00ee) (w 0x92a04dc7c10172 0x14720f0c771102e 0x7840508c090086 0xdd400680438d6a))) (q (q (w 0x2f403b809b0daa 0x2e43e98101015e 0x10c00840778f82 0x10e05e86d506ea) (w 0xc6c4c18d99128d 0x1d9c512409b948a 0x26c4a489af135a 0x191c055817507ee)) (q (w 0x81438887150d92 0x122413f809105ca 0x5ec397856b08f6 0x23e404f851d14d2) (w 0x93423086b50496 0x1dc43be81051962 0x29dc04d40918142 0x284004800f026e)))) (q (q (q (w 0x32b438483750a02 0x5e42c2856b05ca 0x1c2439385c1014e 0x24400885c1195a) (w 0x10c004800f017a 0x404057824d00ee 0x2463e080b90fa6 0xf14656833d18b9)) (q (w 0x1e6c08c80111a4a 0x2f43b886b70d6a 0x88c3638a51109e 0x182c04888170c36) (w 0x2f412680770086 0x1f4c3e08101015e 0x53450040438172 0x11c35989cc80ef))) (q (q (w 0x442e086e5014e 0x1bf4007800914ee 0xc9418a40098dfe 0x1f144ac831b001f) (w 0x892021c0b90086 0x872023c0ab0daa 0x674024827d029a 0x81c2a880be8093)) (q (w 0x8e41ba8387058a 0x9d40ab86d502fa 0x28040a681d48123 0x55c07a83b9048a) (w 0xda40a6830a8137 0x29c093873f020b 0x1dc436d85c70552 0x1dc184413781ae)))))) (q (q (q (q (q (w 0x6a41ad41758772 0xc944ab417b82fa 0x2e43e7819d9142 0x1aa400241e18086) (w 0x1f4c021896f03c2 0x255a021c0b90f9e 0x15b205cc7d1063e 0x7861ce8aab066e)) (q (w 0x21b41f88e370029 0x4c00a41ed8a06 0x1604102c00d0022 0xc9c27f42238b0e) (w 0x1f041118aef0dba 0x4040578043017a 0xa4438640b98172 0x1b640bd818f0c06))) (q (q (w 0x102c4a7422582fa 0x102c444424d92ce 0x11a2128c043157a 0x1f042fb84bd0a8a) (w 0x2bbc15e877d0b6e 0x10c08080af0746 0x78418d823c84a7 0x4ac42d8941109a)) (q (w 0x2742a28ab31c56 0x1df42db87c102de 0x12a405c83a3057a 0x2bc577834f0946) (w 0x10211ec0430202 0x69419a40418e4a 0x4040578251069e 0x102c4a342518086)))) (q (q (q (w 0x1a6c57c8b0107b6 0x11a430d868d14a2 0xaf43e08251049a 0x128c05c82530ad6) (w 0x8f40e88aef069e 0x10c08080af0746 0x25842058948847b 0x317423e8e0a84a3)) (q (w 0x292421385f7001a 0xe8c2a281fb0a0e 0x116c11182010e5e 0x12f423485b70ee2) (w 0x1f0411e845b0446 0xaf43be80b904a2 0x40405783a315de 0x7b40f041fb8086))) (q (q (w 0x2fc15e877d013a 0x2bbc11184b10bc6 0x30840d385b7087e 0xe8c03585af0a86) (w 0x1a3c0c580bf81be 0x1f040fd806b0446 0x1ae0218101015e 0x15140a281790921)) (q (w 0x37ec10084ff03c6 0x1ac05e8e230446 0x1df43b88aef057a 0x2bc3e083a30b6e) (w 0x1ae02180b90202 0x123205cc4dd1971 0xcc42640998132 0x1040754033847e))))) (q (q (q (q (w 0x25cc2d840418a16 0x3ae2a28117014a 0x56c35981430e29 0x1f1c075898e8203) (w 0x3ae035804307fe 0x45c05289730171 0x3ac23180a58a8a 0x2e6035804307fe)) (q (w 0x1722075c06b149d 0x3c4311414389a2 0xbdc343414582b6 0x6843dc85fb073a) (w 0x5145808a4b01da 0x2acc3b885b70296 0x36720bcc5450f82 0x69e3b885b70aa6))) (q (q (w 0x1374240848702f1 0x50c31d8cb9102e 0x1f042a281170256 0x15ac02185b707fe) (w 0x3ac4b0806b0172 0x2ca05cc0eb08c6 0x21c20a897f1a1e 0x138c2a180ab0362)) (q (w 0x2e40a580eb82de 0x2e6021806b07fe 0x2e403587c7131d 0xa5205cc0b908c6) (w 0x10c05c82750f8e 0x265416240b980d6 0x2c3a095c66b02be 0x89410f863d1612)))) (q (q (q (w 0x1cec3b786d502fa 0x276c63b814b0f0a 0x388c36a812b189e 0x26dc3a782750b6e) (w 0x2e402182330f8e 0x4ae3e0806b07fe 0xd043da85b704e9 0x138c33881111616)) (q (w 0x10c3e087c70256 0x2e43b783ff0daa 0x52c24f411180d6 0x44414a8ebf0ba2) (w 0x2e603580b90086 0x1b545ca8b0b0681 0x9601280888223 0xefc61481d703f2))) (q (q (w 0x1eec0a9836b0572 0x2804587830b0792 0x1f0423480d501e2 0x1cfc39580b90086) (w 0x32407483ca8257 0x643e189b482bf 0x1ac02180af04ea 0x2e40af812a82f3)) (q (w 0x5e42db87711af6 0x262095c7c10086 0x17ac2f881f91656 0xefc0ea811b06d6) (w 0x54c15c86c103a6 0x2663d786e904e2 0x2643dd81051401 0xf2c05c815f08d2))))))) (q (q (q (q (q (q (w 0x69c39f872b0192 0x16dc3b88d7b0e7a 0x10c03581790f82 0x10a04cc12b0cfe) (w 0xc844ac41058296 0x1f0c1e1411b9146 0x57c04c806b0236 0x1f040bc80430172)) (q (w 0x10c04e8bde8133 0x1ac04c80b902f2 0x4ae3e1819c8237 0x10c04c809d0236) (w 0x15204cc0b902f2 0x141c1e584ef000e 0x151427480e90b72 0x10b2003c5b7013a))) (q (q (w 0x1c5ef405583f2 0x2e403581790132 0x1c09587c10086 0x10c05c81790132) (w 0x1ac07f40998f82 0x46e04e815e81ff 0x34009801100b9 0x11a4006c09d022e)) (q (w 0x11a2008c0430172 0x10c05c801101d2 0x174418d86888023 0x3202ec0430027) (w 0x4402e400d81d2 0x381407a83b88023 0x75c340808880bb 0x2edc1848c29048a)))) (q (q (q (w 0xe540a6836900aa 0x1402187c11402 0x4405c809902ae 0x2643e0815700ba) (w 0x10c2db80b90022 0x641ef405d820a 0x1402e80af0d12 0x2e402185d10022)) (q (w 0x12602481d48023 0x8e41c384d10409 0x1b54119817d02ae 0x264008814b00bb) (w 0x4602187c10172 0x4a044c4790409 0x10c00887c101be 0x3fc3e180e08027))) (q (q (w 0x9140ea409989ae 0x29c0f282990012 0x81c6c780d10b6e 0x138c0ab87130dba) (w 0x7dc23440098156 0x4e02180b90026 0x44214839f0131 0x1ac05c8013000a)) (q (w 0x5d4614809a80d7 0x1c4c36e80f5176e 0x138c055815700ba 0x4402187c100d6) (w 0x52c05c8013000a 0xe2406540118086 0x39e451e82c301a6 0x22ba009c0110d92))))) (q (q (q (q (w 0x15ac2bb87a706f6 0x185c06188ac8087 0x25344a0894712ae 0xa6410e406b8022) (w 0xadc06540998526 0x8740ee82970dae 0x253a04dc0810282 0x5c078856b09aa)) (q (w 0x1304035837907f2 0x25344a3894912ae 0x5e24b81d10022 0x8c444409d8fda) (w 0x444a6894712ae 0x2e62e989a0815f 0x2b1204ec09d015d 0x233468585590262))) (q (q (w 0x1ac0dc81c101e2 0x25dc26085e5129e 0x251c4a489570b76 0xa404e80111282) (w 0x5e4a68497002e 0x2764a480031295 0x2e1a00bc1d1002e 0x5c05740c3865e)) (q (w 0xe6c3ad8042802f 0x6d40b68b010d36 0x15dc2d688af1b16 0x1aec21185e50aaa) (w 0x440e880b90a22 0x25bc26089690efa 0x5a021c8cf12be 0xf243da40cb8636)))) (q (q (q (w 0x34e0a6855881a3 0x259a074c31f002d 0xfe434d80f103de 0x15dc24a88af0f4e) (w 0xca07fc61b0ad6 0x219c24a88af00b2 0x179421581b90376 0x13043be861b01fe)) (q (w 0x42c06840598022 0x3c445780810026 0x166c0dc81bb10ce 0x16942f2842b12ce) (w 0x1fb401485750eca 0x25bc260896900b2 0x4e008895f0ee2 0x259c0768ecd0831))) (q (q (w 0x53426a83090d32 0x6e4401831306ee 0x25a43be804301fe 0x33ac4af877112de) (w 0x10e00988cf0262 0x39e403c8a07016d 0x3dc139817f035e 0x3c45018ac50ab2)) (q (w 0x17944b381b90c52 0xa406485750eca 0x33ac09880430fda 0x27742608013119e) (w 0x3a44b0895f12de 0x32c04b81d10022 0x118a009c0170486 0x14da009c01301d2)))))) (q (q (q (q (q (w 0x1eec39e8ddd1b62 0x81200bc7710f72 0x1f64361824b049e 0x1dc43be80bd0c36) (w 0x60c040821c8087 0x253c432815b01e2 0x1d942f284c300b3 0x10c01485750022)) (q (w 0x1e6193800316be 0x251a040c76312a1 0x10c1a8407980f2 0x1e603c8012816f) (w 0x251c014876500b1 0x1e40e78327016e 0x149202cc1250026 0x3c4090830907aa))) (q (q (w 0xc7c02c407982b6 0x334125820480b3 0x2de3ec8771017a 0x5202cc0590185) (w 0x12410e807b80f6 0x42c2ac8363031e 0x3c431480f702b6 0x16602c876c8093)) (q (w 0x277400988170085 0x1644af89690cae 0x34625a8b168197 0x2cda074c059102d) (w 0x22bc07680310c0e 0x3c4314804900f2 0x3a43b2896702b6 0x257c4b080110026)))) (q (q (q (w 0x118c02c80cb12e2 0x9e44b2401380b2 0x782009c01300b3 0x49c37384a103be) (w 0x1df41a783a315de 0x1e62a285b70fb6 0x1c62065c327102d 0x4432981b50f16)) (q (w 0x5241d640e98ec6 0x128425484ad01e2 0x1f6c1a78aef00f2 0x1e62db85450052) (w 0x4c00c8b5f0186 0x1ec0b340f78196 0x151408581eb1afe 0x1a8c4ba858a80f7))) (q (q (w 0x3b4078862907aa 0x15fc59b894f168a 0x254461d88ad1b52 0xc7c3c4801112ae) (w 0x3dc065816f00f6 0x2d7c06180130b6e 0x189a07bc0130032 0x3b41ea869b0d46)) (q (w 0x15fc59b8b450b16 0x259c45780f10c52 0x5bc03c857300f6 0x442db896f1116) (w 0x18a402b40ff82ee 0x544b3855301e2 0x151403c823f0ae6 0x444b7888b02de))))) (q (q (q (q (w 0xa540bb80ff0692 0x15e065801301ee 0x15c4af831f128d 0x1c6c11140578f02) (w 0x166410240798402 0x151408b814303d6 0xa207bc5b70fbe 0x15c021c0c30086)) (q (w 0x30ec59b40ff864e 0xc7c3c48011115a 0x69c3a2868701da 0x3dc09380170286) (w 0xc9c02b87df0a8a 0x3fc3c480130b6e 0xc9444840ff8186 0x3fc00c8b5e820b))) (q (q (w 0x80207fc9490026 0x1f7c03c41218446 0x3fa03cc7710b6e 0x34c1de40ff863e) (w 0x13dc0a28b8081a7 0x69c24084870636 0x1e407b81430b2e 0x294093856b1282)) (q (w 0x15c3ef8545022e 0x4c14a85b70e9e 0x3fc23180ff12c2 0x15e09e88108027) (w 0x1f745e5837303d2 0x185c21088ac80f3 0x25344ab88cd0982 0x256465880790022)))) (q (q (q (w 0x1418d89470026 0xbfc37640a58026 0x18c4319871f0e32 0x39c20084350076) (w 0x4bc068859f106e 0x255c2ba84c10b4a 0x1d3c0088763129a 0x4407e82d48077)) (q (w 0x1404b803a81cf 0x5b4466403b92a6 0x254207bc8ad0716 0x39c07b89470076) (w 0x184a01dc1d1000a 0xedc161813d02a6 0x294047803a81ef 0x23e057803b8026))) (q (q (w 0x11a4052c3250175 0x3f601d8013011e 0xc24076861d020d 0x17940dd887f06d6) (w 0x228444c84c101e2 0xc94008874f01a2 0x4405c85750eca 0x346234810500ce)) (q (w 0xa8c07d823700c5 0x3d45868d2d10fe 0x6e407b834906d6 0x13041cb85cb0bca) (w 0x25c3b888a11102 0x2e419285750022 0x41406880670022 0xc9444d406388d2))))))))) (q (q (q (q (q (q (q (q (w 0xec07e808f00c6 0x253a01dc01303a2 0x25644c1891d1b32 0x1f845e580050772) (w 0x18c05089a280c7 0x55c5e580050c2e 0x251c009803b0fc2 0x4c002831b129a)) (q (w 0x1407388ac80c7 0xc6c3f081571796 0x18c009803b000a 0xcac05b895880c7) (w 0x172c00b40679112 0xc6c052408f872e 0xc944a3406780ce 0x2804080894e8143))) (q (q (w 0x333c2cd84b3002e 0x5e3f080111a6a 0x72c0de81c50ded 0x1d9444480170372) (w 0x5e3f0808f0886 0x18c2a880670636 0x222047c0130076 0x226409b815b01e2)) (q (w 0xc9406687e102ae 0x19c00b808f0eca 0x4c01d80630aa2 0xee0508890802f) (w 0x4c0398063002e 0x1f8c08d8442802f 0x186c105824c80c7 0x1df41d1891d016a)))) (q (q (q (w 0x1f8c1cf895912a2 0xdac02b83c080cf 0x10202bc7e303e2 0x15fc0e1814701d2) (w 0x22b409f80650806 0x1d8c3a7895710ca 0x15c4a888890022 0x254c031805500ce)) (q (w 0x1063f1811b03a2 0x102c3f1811b1781 0x4e431a8e8a80c7 0xbe461480310f6a) (w 0x1a64184873f0e8a 0x18a42db87710616 0x1e4450088fa80cb 0x19e008834906d2))) (q (q (w 0xc2c032873f0181 0x2264078862900ce 0x226c43f8da90afe 0xc6c02b874f1142) (w 0x1f8c08d804100c6 0x4c00b87710b6e 0x4c00b8041064a 0x4c3f1811b0076)) (q (w 0x34221403b802e 0x3618d8013002e 0x30a40e6802503ad 0x53402a83b902ea) (w 0x1f8c002805706d2 0x29c006801302ae 0x4c00b85b70076 0x61a00bc727001b))))) (q (q (q (q (w 0x4c00b8025800a 0x7a456c400d801a 0x74418d809c802f 0x4a4001403b801a) (w 0xe7c01d86eb012a 0xee393800d0026 0xc44a83250139 0xec002800d03a2)) (q (w 0xc9409240418026 0x1bac04a8003106a 0x14006839f0082 0x140c380130076) (w 0x842006c0130076 0x151c5e68b7502a2 0xee25c8da08027 0x1a32020c7db017d))) (q (q (w 0x87401e802d055a 0x21c30d817101e2 0x12c00a40558a8e 0x42c1bc87b1047e) (w 0x33641a58e648097 0x11436486cd0de2 0xe3441988371062 0x166c43281db119a)) (q (w 0x185c08a81690bca 0x181467a804b115a 0x6e46458055129e 0x151c04b811f129a) (w 0xc4a987710852 0x1563be80110dd6 0x30a031c5c10795 0x156065800d00aa)))) (q (q (q (w 0x154032c0290185 0x7c45940558196 0x24442368b370b16 0x21940f38c3b115a) (w 0x177c2f28493098e 0x1e24008894d0b76 0x1bac214811f0372 0x32c00680550186)) (q (w 0xf1200fc08112a2 0x182c10285c10efe 0x2f43ec83810496 0x1563b886c30c36) (w 0x7c065804312ad 0x2cc0cc80148087 0x2c32040c133025a 0x58c076810b1876))) (q (q (w 0x4404385470102 0x16ec06180898f12 0x582047c789129a 0x2ac04740a1829a) (w 0x32c006804312ae 0x90200fc941003e 0x4c41608a11004e 0x9e2a38771018a)) (q (w 0x314c01082350335 0xc7c00f40218c0a 0x151c04081648087 0xad40eb408f810e) (w 0x82401e868d051e 0x1b243778cd91b46 0x17942cd8831008a 0xe342bb8b55106e)))))) (q (q (q (q (q (w 0x18144578c8b19ea 0x259c02581b9119e 0x21c2a3811f004e 0xc214869506fe) (w 0x25ac3a780110ee2 0x186c3be86eb12d2 0x1d9c04b817712e2 0x35841f2403d92ca)) (q (w 0x18142d385090f22 0x10cc02281b30e3e 0x79c45786a519ae 0x219c411882b1062) (w 0x2d443fc88370b36 0x177c1c6803b0856 0x9c0dc88cf1916 0x10a44458547023e))) (q (q (w 0x1bac4b4896b0ee2 0x1dec010403b8aea 0x373434e86930b16 0xf40bb803a8043) (w 0x443b380970006 0x147a01dc9650e9e 0x58c0a7810b044e 0x151c0478081004e)) (q (w 0x5dc055888b010e 0x7c021803b12de 0x85a00fc0cb001a 0x2d7c4ee403b81da) (w 0x7e001801f007b 0x10600680410315 0x22b40b8857f0111 0x22240b7807b129e)))) (q (q (q (w 0x22b2021c3150b6e 0x1ec022cc3b0b2a 0x1a7444485b702de 0xc7c18a80110086) (w 0x3c429f80b28087 0x32025c08702e2 0x7c37580410086 0x1d0c31b40438196)) (q (w 0x18a4311862107aa 0xcbc02140898d36 0x52452b80148087 0x75a053c16f021a) (w 0xd4122829b05e2 0x66411f843b0492 0x2042fa821900da 0x6840b185c30266))) (q (q (w 0x47c03d81f5014e 0x10a4445808702de 0x342a185b70ee2 0x10c0bb80cb0082) (w 0x10201ac01f0dd6 0x10e065800d00aa 0xc7c4ab80eb1111 0x3ac4454055801a)) (q (w 0x156006805512de 0x16242c180db0409 0x16dc3ef8dfb0a86 0xd40bb805480db) (w 0x264362401f803e 0x85431083e70892 0xd631480f102e2 0x7e001801f0079))))) (q (q (q (q (w 0xf600f8a8310ad 0x151c085808102c5 0x7c3238b87010e 0x6c202ac0cb001a) (w 0x7fc27380cf1736 0x9c0478081029e 0x1545c380870a8e 0x3401e801f0c8e)) (q (w 0xf619780278196 0x1562ba8b430b4d 0x9e013803d0669 0xf63b4832513e9) (w 0xc42040c11d0096 0xa74278814f0996 0x46461e81590b2e 0x3c431481010d7a))) (q (q (w 0x1b427185430ee2 0x1b62db87df1bf6 0x1b4253831d1d51 0x191c065808101d6) (w 0x9c021800d003e 0x215c025806c8103 0x9c02180810fae 0x7c32380cb001a)) (q (w 0x2d141ea8108804f 0x2a0c00f40438022 0x1b632589ba8097 0x32c2be80490185) (w 0x1b2040c04b003e 0x1b607c855b0702 0xbdc18583490085 0x91c10e818d043e)))) (q (q (q (w 0x18a40788275010e 0x1b42be86470186 0x32c006804b0102 0x118a021c027003e) (w 0xce418540498092 0x13c10f81b70072 0xb410e80530626 0x21c05985cd0142)) (q (w 0xc94707888b119e 0x12445780111282 0x15d407886290d7a 0x25944b887d710ae) (w 0x34021856112c6 0x9c00f86470196 0x1a2418e82308073 0xb4432589bb0106))) (q (q (w 0xe42e88019052a 0x1e04065801f004e 0x4c25d8060803f 0x151c04381e9002e) (w 0x54c15c81dc8027 0x1df448e83990f6e 0x138453b40178fba 0x116422b83eb005e)) (q (w 0x17942ef84b30b36 0x5c2a38011031a 0x3404381710ee2 0xac00a4027803e) (w 0x5945ba81550016 0x6e442f822902ce 0x4c00b822b004e 0x21c3b885470632))))))) (q (q (q (q (q (q (w 0x2e006801f02e2 0x22e4438857702d1 0x27405481e903e6 0x24c0058015848e) (w 0x10a404680110ca2 0x2542005c01f001a 0x44a005c00b0636 0x13dc2ef87dd196e)) (q (w 0x39c57f81bb12b2 0x22b44a68617119a 0x151c18c831b0022 0x3400f8013010e) (w 0x2c08e8003002a 0x34214808d0022 0x46c3af400b803e 0x7c00587e30032))) (q (q (w 0x32404f82048017 0x4e3ee81a50eb6 0x187a00ac9f50139 0x2c234401782e2) (w 0x9e0aa84c88017 0x4a015c0190ebd 0x32dc2d44013816a 0xd43a283e714ee)) (q (w 0x1e9418582150f7a 0x3c40b8836b0d32 0x21410e402f8c52 0xff4588403982aa) (w 0xc9443240438022 0x2542024c0111182 0x10a025c7630ece 0x222021c18d0092)))) (q (q (q (w 0x15fc20189ff0692 0x22ec44b828513a2 0x4c01780390086 0x10a4046817101e2) (w 0x7c0058005001a 0x6442c840138022 0x186c1f480c911d6 0x1df407986cf016a)) (q (w 0x82017c7710fba 0x226c44e88990aea 0x4400280bb1112 0x3b42d340218e9e) (w 0x253c107813b0e42 0xe62ba8011160a 0x23401080e1064a 0x7c005800d0852))) (q (q (w 0x10e038894c8043 0x2c009802f0042 0xc943b44013803e 0x1401e80128043) (w 0x276a009c01f0016 0x1b2403389e3144a 0x47404583a50f76 0xfdc09c801701c6)) (q (w 0x12c2b584870902 0xf2c2fb84df1696 0x28c39d873d1bba 0x37c2e185d903b2) (w 0x150c0208c2b0192 0x4c3f180570b6e 0x143a7800d0ee2 0x2b2009c01f0016))))) (q (q (q (q (w 0x5401080050006 0x7c009800b000a 0x7c01287270017 0x170469f400b8016) (w 0x81c11d81ad040a 0x1dc43f080ab02ae 0x12cc699821a8027 0x4c754894f0bca)) (q (w 0x185c46682090376 0x151c10e8983115a 0x25340438bcb1502 0x3405580111112) (w 0x7c00587e102ae 0xc0a009c31b0ea2 0x2f2c10e89830162 0x22244a685bb010e))) (q (q (w 0x25402680f90636 0x1bac1cf80110026 0x1f840ab800d0156 0x912009c01f0016) (w 0x40c10e81d500ea 0x4a00ac1570156 0x2401540138656 0x2c3f0800d0026)) (q (w 0x52004c727003e 0x1f840ab83b900ee 0x139c2e281fc8027 0xe1c3898c1b040a) (w 0x2aec36e8e051642 0x1f8410380d701ea 0xda41b580b5000a 0x2405581570026)))) (q (q (q (w 0x26006801f0016 0xf2a005c6d10139 0x151c6d380d91526 0x362098181010e) (w 0x14ec28184af07a1 0x1a4420986e11842 0x369c26640138a86 0x21c2a38a8b006e)) (q (w 0x1b542f7804702fa 0x5668387410826 0x4442f384dd0409 0x1f7c2db8e230e76) (w 0x185c28740178466 0x22244ac80791306 0x8c065874f164e 0x7e0088957128e))) (q (q (w 0x207c76c8b8b0771 0x7c26087dd123a 0x255c4a386d112b2 0x253406580090022) (w 0x2c14091894e803f 0x592010c9470aea 0x2c3c3df822f0a66 0x8e1db813d032a)) (q (w 0x28041cb809b00f9 0x5740f485750022 0x2ebc01140258012 0x1dbc31f863d0352) (w 0x2ebc07b402383d2 0x57401280230dc6 0x22b40f480210c12 0x1b4405784c101ce)))))) (q (q (q (q (q (w 0x1dbc0088957128e 0x7c2ba80cb0012 0x22844bb8898803f 0x7c4a640219122) (w 0x17042c68590803f 0x1d6c0878829013e 0x8e3ee845b103e 0x11a200fc31b003d)) (q (w 0x7e004801f001a 0x9600f804d01dd 0x2194017c1bf0bbd 0xde2d181dd02aa) (w 0x2802017c5a3005d 0xbc43280270136 0x67c01b81a9175e 0x84a013c1e90022))) (q (q (w 0x2c3c13e8baf032e 0x4f40a981c7082e 0x1dbc0ee802d0c82 0x11bc109402d8c12) (w 0x9f45f1828105f6 0xedc09e8189161e 0xb40d581a9175e 0x7a4013838b119a)) (q (w 0x2c402a4027810e 0x191c63180271306 0x252c04e800b0aea 0x1d3c0048011048e) (w 0x943c4801f0196 0x812005c31b08d2 0x1b543f0837500b6 0x1ddc2cd8384803f)))) (q (q (q (w 0x9d42ba878d0bb6 0x1dac259869b003e 0x1cc11c870d070e 0x55c3f086d502fa) (w 0x1d3c00480110016 0x34003400b8196 0xac23487e300ba 0x1e00480cb0016)) (q (w 0x84a005c1810025 0xbdc0a681c902d6 0x1ec41fc823f0512 0x4e1bc810b01ca) (w 0x96003800900d6 0x188401887990611 0x9e30d860901e2 0x84c13e86e31dbd))) (q (q (w 0x8fc14482f7029a 0x42c07287b107f2 0x1ac016c76f06f2 0x1c0048029004a) (w 0x345cf4025815e 0x960048025005f 0x251c01bc765129d 0x2344184403d929a)) (q (w 0x188431280310906 0x18240ae80f10c52 0x243c4803d0083 0x1ba012c025000e) (w 0x1884312869b07aa 0x182401ec0f10c52 0xbc01240498022 0xdd410240258012))))) (q (q (q (q (w 0xbe05e87d90496 0xc413e82f7061d 0x5cc078862902f6 0x251c01b817d0c12) (w 0xbc4ac8015129a 0x1c012876f0daa 0x11d2012cb9f0012 0x179c0188af100c6)) (q (w 0x18240ae80f1004e 0xc7c01240278c36 0xf640dd85ac806f 0x176c0c985e5059e) (w 0x22bc2608cab0aee 0x25bc4af89671602 0x134c04b8511006e 0x9c632874f0022))) (q (q (w 0x1c0148013001a 0x4e01282430012 0x176c1ec82cf0001 0x22bc26085770326) (w 0x25bc4af89671602 0x25c288862b063e 0x9c632801109a6 0x24003802d001a)) (q (w 0x1c01480130486 0x5dc34a4001804a 0x600380010186 0x4e03a807f0425) (w 0xf2013c15d0091 0x25dc4b3860902ba 0x2ff2014c5750022 0x25bc014895f001a)))) (q (q (q (w 0x940038009063e 0x601282030002 0x1dbc36a802f001d 0x9c3b28966801b) (w 0x2ff2007c57512be 0x3418f800f002a 0x240008025000e 0x63c0d481dc8003)) (q (w 0x4101400d82fa 0x1340634001804a 0x318c04e400f8002 0xfa012c027002b) (w 0xa62ba869d0076 0xc7c4ee802710b1 0x240078575004a 0x9602c8001000e))) (q (q (w 0x14aa016cc670005 0x26644dd83db0cbe 0x15d40138011005a 0x84a016c009000e) (w 0x5ec207827d06ca 0x3c4314822d08de 0x5f43b7860902e6 0x1f34456402f808e)) (q (w 0x23345b580d30b36 0x3413e8575078e 0x1dbc00880870142 0x252c061817d0daa) (w 0x40038009005a 0xb618f800f004a 0x9e4af80270d2d 0x166c2d18b6b119d)))))))) (q (q (q (q (q (w 0x1a41f1870e806f 0x6140b388af087a 0x8840c485df0372 0xc24144821306ce) (w 0x162c1a4823f0066 0x144245860f01da 0x11c2ba878902fa 0x1b5401b808712ce)) (q (w 0x284006827d0ede 0x118c017817d010e 0xb44b189dd004e 0x24008800f0aea) (w 0x9400080070e9e 0x294057400180b2 0x360038001000a 0xc424187e50611))) (q (q (w 0x3c431486210c4a 0x82007c60902ba 0x2bc006800f064a 0x240038001000a) (w 0x2401180e0801b 0x8600380010176 0x352c37280dd1075 0xfa4475845b040a)) (q (w 0x1df407980b50c36 0x1dbc4ac8eeb0fba 0x2ec0108325000a 0x340048413000e) (w 0x120c2d440218002 0x18843128035081e 0x60430480f10c52 0x318c01c40238826)))) (q (q (q (w 0x9e1928898804b 0x1e2401180250052 0x34214808d0042 0x240038001000a) (w 0x5f41c3801e8043 0x7e0ab87e10daa 0x400f80210085 0xd4200fc009000e)) (q (w 0x8613a80bb064a 0x35404c82f90025 0x188431284830d8a 0x60430480f10c52) (w 0x4c01380148027 0x23401087890052 0x4002800d0852 0x3600f8009000e))) (q (q (w 0xc5378013001d 0x2400689b9080e 0xe00f8001000e 0x6e404884b3199d) (w 0x1cc06b86f30472 0xc0ab87e102fa 0x1dbc0088001000a 0x25c2000c0070012)) (q (w 0x1a3c090400380ca 0x16dc3b787db0c36 0x1c0008003001b 0x2c02040038012) (w 0x240038001001a 0x16dc0b7807a8027 0x17c00d87f8802b 0x4d400e820d101e))))) (q (q (q (w 0x22243c783530a9e 0x1140d1857b002a 0x251c582894f0a0a 0x25c4ab8941164e) (w 0x3463289530022 0x400380130016 0x22009c0030012 0xc7c4b340158082)) (q (w 0x15cc18f896e8037 0xc7c4af401d8022 0x54005801b003a 0x2c00680030026) (w 0xe00080070012 0xc009cb5f0529 0x4a001c0010032 0xc0be80170032))) (w 0x1c0010012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,15033081896),(1,12885598248),(2,12953264180),(3,5704687656),(4,1884200),(5,1040455223410761768),(6,1139537714418999348),(7,72544072604074083078275112),(8,129),(21,123709421002837),(43,1013416029566959656),(46,9445818460258180800552),(93,106111194005528),(112,16912449561),(495,10201235511),(697,38690238422648849913421876),(915,688181),(950,688193),(1434,4612140928723895689241),(1525,1245225),(1530,1572905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2042006 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x253a009c0e10175 0x22244a388ad166a 0x22642b98890802b 0x4c00a83251142) (w 0x174005800d001e 0x143f180570056 0x4400380010006 0xe39380018012)) (q (w 0x1e4b0800507bd 0x252400380010ed9 0xca4000c0030002 0x145fa80008007) (w 0x8beb0006 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h28 h44 h60 h81 h91 h106 h127 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2042006 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R u1 Z836 1) 21),Z1775,Z2487⟩,⟨⟨Z184,Z3919,Z184,Z184⟩,(R u21 Z1078 21),(R u101 Z1936 101),(R Z2695 u124 124)⟩,⟨⟨Z480,Z4006,Z480,Z480⟩,Z1305,(R u121 Z2102 121),Z2889⟩,⟨⟨(R Z670 u69 69),Z4086,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1549,Z2358,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3598,(R u1 Z45 1),(R u1 Z45 1)⟩,Z929,Z1812,Z2589⟩,⟨⟨(R Z298 u69 69),Z3936,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1128,(R u101 Z1986 101),Z2766⟩,⟨⟨Z528,Z4030,Z528,Z528⟩,(R u28 Z1402 28),Z2198,(R u57 Z2924 57)⟩,⟨⟨Z751,Z4108,Z751,Z751⟩,(R Z1630 u160 160),Z2387,Z3206⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R u1 Z102 1),(R u1 Z102 1)⟩,Z981,Z1851,Z2644⟩,⟨⟨Z385,Z3955,Z385,Z385⟩,Z1180,Z2028,Z2801⟩,⟨⟨Z576,(R Z4050 u91 91),Z576,Z576⟩,(R u85 Z1488 85),Z2222,(R u121 Z2942 121)⟩,⟨⟨Z787,Z4128,Z787,Z787⟩,(R Z1658 u92 92),(R u127 Z2420 127),Z3264⟩⟩,⟨⟨⟨Z151,Z3900,Z151,Z151⟩,Z1038,(R u101 Z1891 101),(R u60 Z2662 60)⟩,⟨⟨(R u65 Z440 65),Z3976,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1221,Z2053,(R u127 Z2849 127)⟩,⟨⟨(R Z614 u92 92),(R Z4068 u106 106),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1530,(R u101 Z2311 101),Z2999⟩,⟨⟨Z811,Z4150,Z811,Z811⟩,Z1729,(R Z2459 u176 176),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,(R u65 Z19 65),(R u65 Z19 65)⟩,Z883,Z1788,(R u121 Z2516 121)⟩,⟨⟨Z189,(R Z3924 u91 91),Z189,Z189⟩,(R u21 Z1084 21),(R u101 Z1940 101),Z2700⟩,⟨⟨Z496,(R Z4018 u91 91),Z496,Z496⟩,(R Z1335 u92 92),(R (R Z2138 u44 44) u170 170),Z2901⟩,⟨⟨Z698,Z4090,Z698,Z698⟩,Z1553,Z2370,Z3158⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z934 u81 81),Z1818,Z2593⟩,⟨⟨Z333,Z3943,Z333,Z333⟩,(R u21 Z1142 21),(R u101 Z1996 101),Z2771⟩,⟨⟨Z533,Z4036,Z533,Z533⟩,(R u60 (R u28 Z1409 28) 60),Z2204,(R u121 Z2930 121)⟩,⟨⟨Z763,(R Z4114 u106 106),Z763,Z763⟩,Z1640,Z2400,Z3210⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3818,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u28 Z1000 28),Z1859,Z2648⟩,⟨⟨Z398,Z3963,Z398,Z398⟩,Z1192,Z2034,Z2806⟩,⟨⟨Z592,(R (R Z4054 u91 91) u106 106),Z592,Z592⟩,Z1500,Z2267,Z2946⟩,⟨⟨Z793,Z4134,Z793,Z793⟩,(R u37 (R u1 Z1677 1) 37),Z2426,Z3278⟩⟩,⟨⟨⟨Z161,Z3904,Z161,Z161⟩,(R u21 Z1044 21),(R u101 Z1896 101),(R u60 Z2667 60)⟩,⟨⟨(R u65 Z450 65),Z3983,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1226,Z2057,Z2855⟩,⟨⟨Z645,Z4072,Z645,Z645⟩,Z1537,Z2325,(R u57 Z3013 57)⟩,⟨⟨Z815,Z4158,Z815,Z815⟩,Z1751,Z2472,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R u65 Z27 65),(R u65 Z27 65)⟩,Z920,Z1798,Z2560⟩,⟨⟨Z287,Z3928,Z287,Z287⟩,(R u85 Z1105 85),(R u37 Z1959 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z507 u106 106),Z4022,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1339,Z2170,Z2909⟩,⟨⟨Z710,Z4096,Z710,Z710⟩,(R u127 Z1583 127),(R Z2377 u106 106),(R Z3181 u190 190)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R u65 Z70 65),(R u65 Z70 65)⟩,Z945,(R (R Z1840 u44 44) u164 164),(R Z2618 u179 179)⟩,⟨⟨Z344,Z3947,Z344,Z344⟩,(R u85 Z1158 85),(R u101 Z2000 101),Z2791⟩,⟨⟨Z545,Z4040,Z545,Z545⟩,(R u60 (R u28 Z1414 28) 60),Z2211,(R u121 Z2934 121)⟩,⟨⟨Z773,(R Z4118 u106 106),Z773,Z773⟩,Z1647,(R u127 Z2411 127),(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1018,Z1866,(R u60 Z2652 60)⟩,⟨⟨Z403,Z3967,Z403,Z403⟩,Z1202,Z2045,(R Z2830 u63 63)⟩,⟨⟨Z598,(R Z4058 u91 91),Z598,Z598⟩,Z1514,(R (R Z2275 u106 106) u124 124),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z798,Z4139,Z798,Z798⟩,(R u101 (R u65 Z1703 65) 101),Z2435,(R u60 Z3282 60)⟩⟩,⟨⟨⟨Z175,Z3908,Z175,Z175⟩,(R u85 Z1060 85),(R u37 Z1906 37),Z2679⟩,⟨⟨Z466,Z3990,Z466,Z466⟩,Z1232,Z2061,Z2869⟩,⟨⟨Z651,Z4077,Z651,Z651⟩,Z1541,Z2336,(R u127 (R u121 Z3037 121) 127)⟩,⟨Z819,(R Z1760 u106 106),Z2479,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3517,(R u1 Z37 1),(R u1 Z37 1)⟩,Z924,Z1808,(R Z2567 u178 178)⟩,⟨⟨(R Z294 u69 69),Z3932,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1109 85),(R u37 Z1970 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z516,Z4026,Z516,Z516⟩,(R u28 Z1397 28),(R (R Z2193 u44 44) u171 171),(R u57 Z2916 57)⟩,⟨⟨Z720,Z4104,Z720,Z720⟩,(R u127 Z1595 127),(R Z2381 u106 106),Z3199⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3668,(R u1 Z90 1),(R u1 Z90 1)⟩,Z962,Z1845,Z2632⟩,⟨⟨(R Z352 u69 69),Z3951,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1168 85),Z2019,Z2795⟩,⟨⟨(R Z559 u91 91),Z4044,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u85 Z1481 85),Z2218,(R u121 Z2938 121)⟩,⟨⟨Z777,Z4124,Z777,Z777⟩,(R Z1654 u92 92),Z2415,(R u127 Z3260 127)⟩⟩,⟨⟨⟨Z139,Z3888,Z139,Z139⟩,Z1027,Z1870,(R u60 Z2656 60)⟩,⟨⟨(R u1 Z408 1),Z3971,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,Z2049,Z2839⟩,⟨⟨Z606,(R Z4063 u91 91),Z606,Z606⟩,Z1520,(R u37 Z2290 37),(R u57 Z2956 57)⟩,⟨⟨Z807,Z4144,Z807,Z807⟩,Z1724,Z2445,(R u127 Z3292 127)⟩⟩,⟨⟨⟨Z180,Z3913,Z180,Z180⟩,(R u85 Z1068 85),(R u101 Z1932 101),Z2686⟩,⟨⟨Z475,Z3999,Z475,Z475⟩,(R u121 Z1271 121),(R u57 Z2067 57),(R Z2884 u184 184)⟩,⟨⟨(R Z665 u69 69),(R Z4082 u106 106),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1545,Z2345,(R u57 Z3111 57)⟩,⟨Z823,Z1770,Z2483,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3390,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z842 1) 21),Z1782,Z2488⟩,⟨⟨Z185,Z3920,Z185,Z185⟩,(R u21 Z1080 21),(R u101 Z1937 101),(R Z2697 u124 124)⟩,⟨⟨Z486,Z4009,Z486,Z486⟩,(R Z1313 u154 154),(R u121 Z2106 121),Z2895⟩,⟨⟨Z671,Z4087,Z671,Z671⟩,Z1550,Z2359,(R u127 (R u121 Z3143 121) 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3604,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z930 u81 81),Z1813,Z2590⟩,⟨⟨(R Z326 u5 5),Z3938,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1129,(R u101 Z1987 101),Z2767⟩,⟨⟨Z530,Z4032,Z530,Z530⟩,(R u60 (R u28 Z1403 28) 60),Z2200,(R u57 Z2925 57)⟩,⟨⟨Z752,Z4109,Z752,Z752⟩,Z1634,Z2389,Z3207⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3769,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z983 u81 81) u91 91),Z1852,Z2645⟩,⟨⟨Z386,Z3956,Z386,Z386⟩,Z1182,Z2029,Z2802⟩,⟨⟨(R u28 Z577 28),(R Z4051 u91 91),(R u28 Z577 28),(R u28 Z577 28)⟩,(R u85 Z1490 85),Z2254,(R u121 Z2943 121)⟩,⟨⟨Z788,Z4129,Z788,Z788⟩,Z1659,Z2421,(R u60 Z3275 60)⟩⟩,⟨⟨⟨Z156,Z3901,Z156,Z156⟩,(R Z1039 u92 92),(R u101 Z1892 101),(R u60 Z2664 60)⟩,⟨⟨(R u65 Z441 65),Z3977,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1222,Z2054,(R u127 Z2850 127)⟩,⟨⟨(R Z615 u92 92),Z4069,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1532,(R u101 Z2317 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z812,Z4152,Z812,Z812⟩,Z1732,(R (R Z2460 u44 44) u176 176),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R u65 Z21 65),(R u65 Z21 65)⟩,Z899,Z1791,(R Z2537 u81 81)⟩,⟨⟨Z190,Z3925,Z190,Z190⟩,(R u21 Z1085 21),(R u101 Z1941 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z497,Z4019,Z497,Z497⟩,(R Z1336 u92 92),(R (R Z2140 u44 44) u170 170),Z2906⟩,⟨⟨Z700,Z4092,Z700,Z700⟩,(R Z1576 u63 63),Z2371,Z3178⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R u65 Z66 65),(R u65 Z66 65)⟩,Z936,Z1819,Z2594⟩,⟨⟨Z334,Z3944,Z334,Z334⟩,(R Z1154 u151 151),(R u101 Z1997 101),Z2776⟩,⟨⟨Z539,Z4037,Z539,Z539⟩,(R u60 (R u28 Z1410 28) 60),Z2205,(R u121 Z2931 121)⟩,⟨⟨Z767,(R Z4115 u106 106),Z767,Z767⟩,Z1641,(R Z2406 u63 63),(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3820,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u28 Z1007 28),Z1862,(R u60 Z2649 60)⟩,⟨⟨Z400,Z3964,Z400,Z400⟩,Z1198,Z2042,Z2812⟩,⟨⟨Z593,(R Z4055 u91 91),Z593,Z593⟩,Z1503,(R (R Z2270 u106 106) u124 124),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z795,Z4135,Z795,Z795⟩,(R u37 (R u1 Z1678 1) 37),(R u127 Z2427 127),Z3279⟩⟩,⟨⟨⟨Z162,Z3905,Z162,Z162⟩,(R u21 Z1049 21),(R u101 Z1898 101),Z2674⟩,⟨⟨Z455,(R Z3985 u91 91),Z455,Z455⟩,Z1227,Z2058,Z2859⟩,⟨⟨Z647,Z4073,Z647,Z647⟩,Z1538,Z2329,(R u57 Z3014 57)⟩,⟨⟨Z816,Z4159,Z816,Z816⟩,Z1754,Z2474,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,Z921,Z1799,(R Z2562 u178 178)⟩,⟨⟨Z288,(R Z3929 u106 106),Z288,Z288⟩,(R u85 Z1106 85),(R u37 Z1960 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z509 u106 106),(R Z4023 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,(R Z1340 u92 92),Z2188,Z2910⟩,⟨⟨Z715,Z4099,Z715,Z715⟩,Z1587,(R Z2378 u106 106),(R Z3182 u190 190)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,Z946,(R (R Z1842 u44 44) u164 164),(R Z2619 u179 179)⟩,⟨⟨Z346,Z3948,Z346,Z346⟩,(R u85 Z1159 85),Z2011,Z2792⟩,⟨⟨Z547,Z4041,Z547,Z547⟩,Z1447,Z2214,(R u121 Z2935 121)⟩,⟨⟨Z774,(R Z4119 u106 106),Z774,Z774⟩,Z1648,Z2412,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1019,Z1867,Z2653⟩,⟨⟨Z404,Z3968,Z404,Z404⟩,Z1213,Z2046,(R Z2832 u63 63)⟩,⟨⟨Z600,(R Z4059 u91 91),Z600,Z600⟩,Z1515,Z2276,(R u57 Z2951 57)⟩,⟨⟨Z804,Z4141,Z804,Z804⟩,(R u101 (R u65 Z1704 65) 101),Z2437,(R u60 Z3283 60)⟩⟩,⟨⟨⟨Z176,Z3909,Z176,Z176⟩,(R u85 Z1062 85),(R u37 Z1908 37),Z2680⟩,⟨⟨Z469,Z3993,Z469,Z469⟩,Z1235,Z2062,Z2875⟩,⟨⟨Z654,Z4079,Z654,Z654⟩,Z1542,Z2340,(R u121 Z3039 121)⟩,⟨Z820,(R Z1762 u106 106),Z2480,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3521,(R u1 Z38 1),(R u1 Z38 1)⟩,Z925,Z1809,Z2574⟩,⟨⟨(R Z295 u69 69),Z3933,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1110 85),(R u37 Z1972 37),Z2753⟩,⟨⟨Z519,Z4027,Z519,Z519⟩,(R u60 (R u28 Z1398 28) 60),(R (R Z2194 u44 44) u171 171),(R u57 Z2917 57)⟩,⟨⟨Z721,Z4105,Z721,Z721⟩,(R u127 Z1599 127),Z2382,Z3201⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,(R u1 Z91 1),(R u1 Z91 1)⟩,Z968,Z1847,Z2640⟩,⟨⟨(R Z374 u136 136),Z3952,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u85 Z1169 85),Z2022,Z2796⟩,⟨⟨(R Z564 u91 91),Z4045,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u85 Z1482 85),Z2219,(R u121 Z2939 121)⟩,⟨⟨Z781,Z4125,Z781,Z781⟩,(R Z1655 u92 92),(R u127 Z2416 127),(R u127 Z3261 127)⟩⟩,⟨⟨⟨Z141,Z3895,Z141,Z141⟩,Z1028,(R u37 (R Z1888 u5 5) 37),(R u60 Z2658 60)⟩,⟨⟨(R u1 Z414 1),Z3972,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1217,Z2050,(R u127 Z2840 127)⟩,⟨⟨Z609,Z4065,Z609,Z609⟩,Z1521,(R u101 Z2304 101),(R u121 Z2977 121)⟩,⟨⟨Z808,Z4146,Z808,Z808⟩,Z1726,(R (R Z2456 u44 44) u176 176),(R u127 Z3293 127)⟩⟩,⟨⟨⟨Z181,Z3914,Z181,Z181⟩,(R u85 Z1073 85),(R u101 Z1933 101),Z2689⟩,⟨⟨Z477,Z4001,Z477,Z477⟩,(R u121 Z1280 121),(R u57 Z2070 57),(R Z2885 u184 184)⟩,⟨⟨(R Z666 u69 69),Z4083,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1546,Z2346,(R u57 Z3112 57)⟩,⟨Z824,Z1771,Z2484,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3412,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 (R u1 Z847 1) 21),Z1785,(R u57 Z2490 57)⟩,⟨⟨Z186,Z3922,Z186,Z186⟩,(R u21 Z1081 21),(R u101 Z1938 101),(R Z2698 u124 124)⟩,⟨⟨Z488,Z4013,Z488,Z488⟩,Z1331,(R u121 Z2109 121),Z2897⟩,⟨⟨Z683,Z4088,Z683,Z683⟩,Z1551,Z2365,(R u127 (R u121 Z3144 121) 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3610,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z932 u81 81),Z1814,Z2591⟩,⟨⟨Z331,Z3940,Z331,Z331⟩,(R u21 Z1130 21),(R u101 Z1988 101),Z2768⟩,⟨⟨Z531,(R Z4034 u91 91),Z531,Z531⟩,(R u60 (R u28 Z1404 28) 60),Z2201,(R u57 Z2926 57)⟩,⟨⟨Z753,Z4110,Z753,Z753⟩,Z1635,Z2391,Z3208⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z988 u81 81) u91 91),Z1853,Z2646⟩,⟨⟨Z389,Z3957,Z389,Z389⟩,Z1188,Z2030,Z2803⟩,⟨⟨(R u28 Z582 28),(R Z4052 u91 91),(R u28 Z582 28),(R u28 Z582 28)⟩,(R u85 Z1493 85),Z2256,(R u121 Z2944 121)⟩,⟨⟨Z790,Z4131,Z790,Z790⟩,(R u37 (R u1 Z1666 1) 37),(R u127 Z2424 127),(R u60 Z3276 60)⟩⟩,⟨⟨⟨Z159,(R Z3902 u91 91),Z159,Z159⟩,(R Z1040 u92 92),(R u101 Z1894 101),(R u60 Z2665 60)⟩,⟨⟨(R u65 Z443 65),Z3979,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1223,Z2055,Z2851⟩,⟨⟨(R Z616 u92 92),Z4070,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1533,(R u101 Z2320 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z813,Z4154,Z813,Z813⟩,Z1735,(R (R Z2461 u44 44) u176 176),Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3475,(R u65 Z23 65),(R u65 Z23 65)⟩,Z904,Z1796,Z2541⟩,⟨⟨Z284,Z3926,Z284,Z284⟩,(R u85 Z1103 85),Z1957,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z499,Z4020,Z499,Z499⟩,(R Z1337 u92 92),(R (R Z2141 u44 44) u170 170),Z2907⟩,⟨⟨Z703,Z4094,Z703,Z703⟩,(R Z1578 u63 63),Z2375,(R Z3179 u190 190)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R u65 Z67 65),(R u65 Z67 65)⟩,Z942,Z1822,(R Z2615 u179 179)⟩,⟨⟨Z335,(R Z3945 u91 91),Z335,Z335⟩,(R u85 Z1156 85),(R u101 Z1998 101),Z2777⟩,⟨⟨Z542,Z4038,Z542,Z542⟩,(R u60 (R u28 Z1412 28) 60),Z2207,(R u121 Z2932 121)⟩,⟨⟨Z771,(R Z4116 u106 106),Z771,Z771⟩,Z1642,(R Z2408 u63 63),(R u127 Z3247 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1012 u148 148),Z1864,Z2650⟩,⟨⟨Z401,(R Z3965 u91 91),Z401,Z401⟩,Z1200,Z2043,Z2813⟩,⟨⟨Z595,(R Z4056 u91 91),Z595,Z595⟩,Z1510,(R (R Z2272 u106 106) u124 124),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z796,Z4136,Z796,Z796⟩,(R u101 (R u65 Z1692 65) 101),(R u127 Z2428 127),Z3280⟩⟩,⟨⟨⟨Z172,Z3906,Z172,Z172⟩,(R u21 Z1050 21),(R u101 Z1901 101),Z2676⟩,⟨⟨Z459,Z3987,Z459,Z459⟩,Z1228,Z2059,Z2861⟩,⟨⟨Z648,Z4074,Z648,Z648⟩,Z1539,Z2330,(R u57 Z3015 57)⟩,⟨⟨Z817,Z4163,Z817,Z817⟩,Z1757,Z2475,(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3496,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z922,Z1800,(R Z2563 u178 178)⟩,⟨⟨Z289,Z3930,Z289,Z289⟩,(R u85 Z1107 85),(R u37 Z1961 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z510 u106 106),Z4024,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u28 Z1344 28),(R (R Z2191 u44 44) u171 171),Z2911⟩,⟨⟨Z718,Z4100,Z718,Z718⟩,(R u127 Z1588 127),Z2379,(R Z3183 u190 190)⟩⟩,⟨⟨⟨Z87,Z3663,Z87,Z87⟩,Z954,(R (R Z1843 u44 44) u164 164),Z2626⟩,⟨⟨(R Z349 u69 69),Z3949,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1166 85),Z2016,Z2793⟩,⟨⟨Z551,Z4042,Z551,Z551⟩,(R u21 Z1456 21),Z2216,(R u121 Z2936 121)⟩,⟨⟨Z775,(R Z4120 u106 106),Z775,Z775⟩,Z1652,Z2413,(R u127 Z3258 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1021,Z1868,Z2654⟩,⟨⟨Z405,Z3969,Z405,Z405⟩,Z1214,Z2047,(R u127 Z2837 127)⟩,⟨⟨Z602,(R Z4060 u91 91),Z602,Z602⟩,Z1516,(R u37 Z2278 37),(R u57 Z2952 57)⟩,⟨⟨Z805,Z4142,Z805,Z805⟩,Z1712,Z2439,Z3284⟩⟩,⟨⟨⟨Z177,Z3910,Z177,Z177⟩,(R u85 Z1064 85),(R u37 Z1910 37),Z2683⟩,⟨⟨Z472,(R Z3995 u106 106),Z472,Z472⟩,(R u57 Z1239 57),Z2063,(R Z2880 u184 184)⟩,⟨⟨Z657,Z4080,Z657,Z657⟩,Z1543,Z2341,(R u60 (R u28 Z3070 28) 60)⟩,⟨Z821,(R Z1763 u106 106),Z2481,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3524,(R u1 Z43 1),(R u1 Z43 1)⟩,Z926,Z1810,Z2579⟩,⟨⟨(R Z296 u69 69),Z3934,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1111 85),(R u37 Z1973 37),Z2764⟩,⟨⟨Z521,Z4028,Z521,Z521⟩,(R u28 Z1400 28),(R (R Z2195 u44 44) u171 171),(R u57 Z2921 57)⟩,⟨⟨Z723,Z4106,Z723,Z723⟩,(R Z1600 u91 91),Z2383,Z3204⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3689,(R u1 Z92 1),(R u1 Z92 1)⟩,Z969,Z1849,Z2641⟩,⟨⟨(R Z376 u136 136),Z3953,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1170 85),Z2025,Z2797⟩,⟨⟨Z565,Z4046,Z565,Z565⟩,(R u85 Z1484 85),Z2220,(R u121 Z2940 121)⟩,⟨⟨Z784,Z4126,Z784,Z784⟩,Z1656,Z2417,(R u127 Z3262 127)⟩⟩,⟨⟨⟨Z148,Z3896,Z148,Z148⟩,(R Z1036 u92 92),(R u101 Z1889 101),Z2659⟩,⟨⟨(R u65 Z434 65),Z3973,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1219,Z2051,(R u127 Z2841 127)⟩,⟨⟨(R Z612 u92 92),Z4066,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1527,(R u101 Z2307 101),(R u121 Z2979 121)⟩,⟨⟨Z809,Z4148,Z809,Z809⟩,Z1727,(R (R Z2457 u44 44) u176 176),(R u127 Z3294 127)⟩⟩,⟨⟨⟨Z182,Z3916,Z182,Z182⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1934 101),Z2692⟩,⟨⟨Z478,Z4003,Z478,Z478⟩,Z1288,(R u57 Z2074 57),Z2886⟩,⟨⟨(R Z668 u69 69),Z4084,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1547,Z2347,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z825,Z1773,Z2485,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3415,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z849 1) 21),Z1787,Z2511⟩,⟨⟨Z187,Z3923,Z187,Z187⟩,(R u21 Z1083 21),(R u101 Z1939 101),(R Z2699 u124 124)⟩,⟨⟨Z491,Z4017,Z491,Z491⟩,Z1334,Z2135,Z2899⟩,⟨⟨Z688,Z4089,Z688,Z688⟩,Z1552,Z2369,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3612,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z933 u81 81),Z1817,Z2592⟩,⟨⟨Z332,Z3941,Z332,Z332⟩,(R u21 Z1133 21),(R u101 Z1995 101),Z2770⟩,⟨⟨Z532,Z4035,Z532,Z532⟩,(R u60 (R u28 Z1407 28) 60),Z2203,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z756,Z4112,Z756,Z756⟩,Z1636,Z2395,Z3209⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,Z989,Z1857,Z2647⟩,⟨⟨Z397,Z3959,Z397,Z397⟩,Z1189,Z2031,Z2804⟩,⟨⟨(R (R Z587 u44 44) u140 140),(R Z4053 u91 91),(R (R Z587 u44 44) u140 140),(R (R Z587 u44 44) u140 140)⟩,Z1496,Z2258,(R u121 Z2945 121)⟩,⟨⟨Z792,Z4133,Z792,Z792⟩,(R u37 (R u1 Z1672 1) 37),(R u127 Z2425 127),(R u60 Z3277 60)⟩⟩,⟨⟨⟨Z160,Z3903,Z160,Z160⟩,(R Z1041 u92 92),(R u101 Z1895 101),Z2666⟩,⟨⟨(R u65 Z446 65),Z3981,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1225,Z2056,(R u127 Z2852 127)⟩,⟨⟨(R Z617 u92 92),Z4071,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1536,(R u101 Z2322 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z814,Z4155,Z814,Z814⟩,Z1750,Z2463,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R u65 Z25 65),(R u65 Z25 65)⟩,Z908,Z1797,Z2553⟩,⟨⟨Z285,Z3927,Z285,Z285⟩,(R u85 Z1104 85),Z1958,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z502,Z4021,Z502,Z502⟩,(R Z1338 u92 92),(R (R Z2143 u44 44) u170 170),Z2908⟩,⟨⟨Z705,Z4095,Z705,Z705⟩,Z1582,(R Z2376 u106 106),(R Z3180 u190 190)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,(R u65 Z69 65),(R u65 Z69 65)⟩,Z943,(R (R Z1839 u44 44) u164 164),(R Z2616 u179 179)⟩,⟨⟨Z343,Z3946,Z343,Z343⟩,(R u85 Z1157 85),(R u101 Z1999 101),Z2790⟩,⟨⟨Z543,(R Z4039 u106 106),Z543,Z543⟩,(R u60 (R u28 Z1413 28) 60),Z2209,(R u121 Z2933 121)⟩,⟨⟨Z772,(R Z4117 u106 106),Z772,Z772⟩,Z1646,Z2409,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3824,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1016,Z1865,Z2651⟩,⟨⟨Z402,Z3966,Z402,Z402⟩,Z1201,Z2044,(R Z2827 u63 63)⟩,⟨⟨Z596,(R Z4057 u91 91),Z596,Z596⟩,Z1513,(R (R Z2273 u106 106) u124 124),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z797,Z4137,Z797,Z797⟩,(R u101 (R u65 Z1698 65) 101),Z2430,(R u60 Z3281 60)⟩⟩,⟨⟨⟨Z173,(R Z3907 u106 106),Z173,Z173⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),Z2677⟩,⟨⟨Z463,Z3989,Z463,Z463⟩,Z1231,Z2060,Z2862⟩,⟨⟨Z650,Z4075,Z650,Z650⟩,Z1540,Z2335,(R u127 (R u121 Z3036 121) 127)⟩,⟨Z818,(R Z1759 u106 106),Z2476,Z3317⟩⟩⟩,⟨⟨⟨⟨Z35,Z3506,Z35,Z35⟩,Z923,Z1801,(R Z2565 u178 178)⟩,⟨⟨Z290,Z3931,Z290,Z290⟩,(R u85 Z1108 85),(R u37 Z1969 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z512,Z4025,Z512,Z512⟩,(R u28 Z1396 28),(R (R Z2192 u44 44) u171 171),(R u57 Z2915 57)⟩,⟨⟨Z719,(R Z4103 u106 106),Z719,Z719⟩,(R u127 Z1589 127),(R Z2380 u106 106),(R Z3184 u190 190)⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,Z956,(R (R Z1844 u44 44) u164 164),Z2627⟩,⟨⟨(R Z350 u69 69),(R Z3950 u106 106),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1167 85),Z2017,Z2794⟩,⟨⟨Z556,Z4043,Z556,Z556⟩,(R u85 Z1475 85),Z2217,(R u121 Z2937 121)⟩,⟨⟨Z776,(R Z4122 u106 106),Z776,Z776⟩,(R Z1653 u92 92),(R u127 Z2414 127),(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3887,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1022,Z1869,(R u60 Z2655 60)⟩,⟨⟨Z406,(R Z3970 u106 106),Z406,Z406⟩,Z1215,Z2048,Z2838⟩,⟨⟨Z604,(R Z4061 u91 91),Z604,Z604⟩,Z1519,(R u37 Z2287 37),(R u57 Z2954 57)⟩,⟨⟨Z806,Z4143,Z806,Z806⟩,Z1723,Z2444,(R Z3288 u63 63)⟩⟩,⟨⟨⟨Z178,Z3911,Z178,Z178⟩,(R u85 Z1066 85),(R u37 Z1911 37),Z2685⟩,⟨⟨Z474,Z3997,Z474,Z474⟩,(R u121 Z1268 121),Z2064,(R Z2881 u184 184)⟩,⟨⟨Z660,(R Z4081 u106 106),Z660,Z660⟩,Z1544,Z2342,Z3105⟩,⟨Z822,Z1765,Z2482,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3525,(R u1 Z44 1),(R u1 Z44 1)⟩,Z927,Z1811,Z2588⟩,⟨⟨(R Z297 u69 69),Z3935,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1985 101),Z2765⟩,⟨⟨Z522,Z4029,Z522,Z522⟩,(R u60 (R u28 Z1401 28) 60),Z2197,(R u57 Z2923 57)⟩,⟨⟨Z724,Z4107,Z724,Z724⟩,Z1606,Z2386,Z3205⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3752,(R u1 Z99 1),(R u1 Z99 1)⟩,Z972,Z1850,Z2642⟩,⟨⟨Z383,Z3954,Z383,Z383⟩,(R u85 Z1171 85),Z2026,Z2799⟩,⟨⟨Z566,Z4048,Z566,Z566⟩,(R u85 Z1487 85),Z2221,(R u121 Z2941 121)⟩,⟨⟨Z786,Z4127,Z786,Z786⟩,(R Z1657 u92 92),(R u127 Z2418 127),(R u127 Z3263 127)⟩⟩,⟨⟨⟨Z150,Z3897,Z150,Z150⟩,(R Z1037 u92 92),(R u101 Z1890 101),(R u60 Z2661 60)⟩,⟨⟨(R u65 Z437 65),Z3974,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1220,Z2052,Z2842⟩,⟨⟨Z613,Z4067,Z613,Z613⟩,Z1529,(R u101 Z2310 101),(R u121 Z2981 121)⟩,⟨⟨Z810,Z4149,Z810,Z810⟩,Z1728,(R (R Z2458 u44 44) u176 176),(R u127 Z3298 127)⟩⟩,⟨⟨⟨Z183,Z3918,Z183,Z183⟩,Z1076,(R u101 Z1935 101),(R Z2694 u124 124)⟩,⟨⟨Z479,Z4005,Z479,Z479⟩,(R u28 Z1300 28),(R u57 Z2080 57),Z2888⟩,⟨⟨(R Z669 u69 69),Z4085,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1548,Z2348,(R u121 Z3137 121)⟩,⟨Z827,Z1774,Z2486,Z3328⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)

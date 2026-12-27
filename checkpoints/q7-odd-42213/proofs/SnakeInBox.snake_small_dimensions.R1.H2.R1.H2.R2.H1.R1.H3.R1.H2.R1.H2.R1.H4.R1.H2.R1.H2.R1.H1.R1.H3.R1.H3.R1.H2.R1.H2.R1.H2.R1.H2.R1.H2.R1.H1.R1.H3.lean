import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2508504 : Store4 := (node (node (node (node (node (lf 57349) (lf 565315) (lf 3391797) (lf 57349)) (node (lf 2080563207) (lf 123709085573321) (lf 3441021) (lf 2080563207)) (node (lf 123708011454621) (lf 123710025162959) (lf 1032276) (lf 123708011454621)) (node (lf 12953460911) (lf 8523800679) (lf 12953460911) (lf 12953460911))) (node (node (lf 10000375941) (lf 56630687899719) (lf 3490121) (lf 10000375941)) (node (lf 2214780949) (lf 1531270608053633044) (lf 92369580261406) (lf 2214780949)) (node (lf 1368103) (lf 1892455) (lf 1925246) (lf 1368103)) (node (lf 11437512784544503578646) (lf 8523817025) (lf 11437512784544503578646) (lf 11437512784544503578646))) (node (node (lf 2751602697) (lf 40136939708425) (lf 3473751) (lf 2751602697)) (node (lf 120409073901723) (lf 123709622509769) (lf 1335422) (lf 120409073901723)) (node (lf 10920688686960707141640) (lf 1007723) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 68723570860085) (lf 3358983) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 927837191354310790) (lf 14027432133) (lf 3211625) (lf 927837191354310790)) (node (lf 8191210140627843104918) (lf 68725718556701) (lf 12214845494) (lf 8191210140627843104918)) (node (lf 4094009381) (lf 15973843152) (lf 4094009381) (lf 4094009381)) (node (lf 96114251527134608856825886) (lf 3195173) (lf 96114251527134608856825886) (lf 96114251527134608856825886)))) (node (node (node (lf 1204357) (lf 1614019) (lf 3359031) (lf 1204357)) (node (lf 5838659591) (lf 123709085556937) (lf 3408255) (lf 5838659591)) (node (lf 417827) (lf 53332690051105) (lf 15033262176) (lf 417827)) (node (lf 12953460881) (lf 7986798647) (lf 12953460881) (lf 12953460881))) (node (node (lf 4764803079) (lf 56630687883271) (lf 3244363) (lf 4764803079)) (node (lf 153933104447496) (lf 12618104422856248672326) (lf 10604232734) (lf 153933104447496)) (node (lf 56628540137479) (lf 131407143297191) (lf 56628540137479) (lf 56628540137479)) (node (lf 12819292311) (lf 8120967233) (lf 12819292311) (lf 12819292311))) (node (node (lf 756683911430455428) (lf 12101532530700077023240) (lf 3293533) (lf 756683911430455428)) (node (lf 85837127663781805736230924) (lf 8255152219) (lf 11275165736) (lf 85837127663781805736230924)) (node (lf 385069) (lf 1941709) (lf 385069) (lf 385069)) (node (lf 68723570810909) (lf 3522833) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 7674638256168252833928) (lf 8707854109071898083468) (lf 3482023) (lf 7674638256168252833928)) (node (lf 18144022470673) (lf 121510666272924) (lf 12885934144) (lf 18144022470673)) (node (lf 1433647) (lf 15839396016) (lf 1433647) (lf 1433647)) (node (lf 106115691372703) (lf 3309863) (lf 106115691372703) (lf 106115691372703)))) (node (node (node (lf 1597575) (lf 46734143692805) (lf 3178813) (lf 1597575)) (node (lf 47830836371463) (lf 15101206673) (lf 9664692240) (lf 47830836371463)) (node (lf 1351717) (lf 8302034753247350751392) (lf 15436021862) (lf 1351717)) (node (lf 3691405331) (lf 8389369917) (lf 3691405331) (lf 3691405331))) (node (node (lf 11208351879) (lf 127008023060679) (lf 3375445) (lf 11208351879)) (node (lf 32437673631771) (lf 12618104422856248573974) (lf 14362632278) (lf 32437673631771)) (node (lf 127005875314855) (lf 66527500755017) (lf 127005875314855) (lf 127005875314855)) (node (lf 1491112) (lf 3227907) (lf 1491112) (lf 1491112))) (node (node (lf 95118293082253) (lf 972891882211819656) (lf 3318163) (lf 95118293082253)) (node (lf 34636831121431) (lf 122060556427418) (lf 876596) (lf 34636831121431)) (node (lf 876603) (lf 69826438291535) (lf 876603) (lf 876603)) (node (lf 103916332482716) (lf 3473689) (lf 103916332482716) (lf 103916332482716))) (node (node (lf 3556941829) (lf 7449862223) (lf 3408249) (lf 3556941829)) (node (lf 87046201075363972919820304) (lf 69825498701911) (lf 1597564) (lf 87046201075363972919820304)) (node (lf 7449468943) (lf 1007667) (lf 7449468943) (lf 7449468943)) (node (lf 860289795624386718) (lf 3195179) (lf 860289795624386718) (lf 860289795624386718)))) (node (node (node (lf 4630585349) (lf 918844288368394372) (lf 3547567) (lf 4630585349)) (node (lf 100615985488007) (lf 6107619411) (lf 10469670940) (lf 100615985488007)) (node (lf 10773132750418740527108) (lf 1013430876934635680) (lf 1925240) (lf 10773132750418740527108)) (node (lf 1387141674136010772) (lf 8523849849) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 2751537159) (lf 127008023044231) (lf 3490133) (lf 2751537159)) (node (lf 120407194837147) (lf 122060287959238) (lf 1335416) (lf 120407194837147)) (node (lf 1384489) (lf 1621353597059530792) (lf 1384489) (lf 1384489)) (node (lf 12685107355) (lf 3326211) (lf 12685107355) (lf 12685107355))) (node (node (lf 43432789794823) (lf 1794255) (lf 3342691) (lf 43432789794823)) (node (lf 86441664369572614550798358) (lf 51133398294557) (lf 117659958689846) (lf 86441664369572614550798358)) (node (lf 1532067) (lf 16040911023) (lf 1532067) (lf 1532067)) (node (lf 69823216672815) (lf 3391773) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 1237015) (lf 16040845519) (lf 3187075) (lf 1237015)) (node (lf 123705863954577) (lf 69825364353055) (lf 13422788680) (lf 123705863954577)) (node (lf 16040452263) (lf 8523817079) (lf 16040452263) (lf 16040452263)) (node (lf 12953575585) (lf 3440943) (lf 12953575585) (lf 12953575585))))) (node (node (node (node (lf 548869) (lf 581699) (lf 3424565) (lf 548869)) (node (lf 3691241495) (lf 14027448521) (lf 3539325) (lf 3691241495)) (node (lf 123708011454609) (lf 123710025162911) (lf 14362280022) (lf 123708011454609)) (node (lf 11879686313) (lf 8523800663) (lf 11879686313) (lf 11879686313))) (node (node (lf 11074117765) (lf 47833655336967) (lf 3539273) (lf 11074117765)) (node (lf 1543675913) (lf 1531274456545656852) (lf 10604077086) (lf 1543675913)) (node (lf 56628003282983) (lf 57731273252903) (lf 1015928) (lf 56628003282983)) (node (lf 11437512780695877238806) (lf 8389599329) (lf 11437512780695877238806) (lf 11437512780695877238806))) (node (node (lf 4899086345) (lf 57729259970569) (lf 3490135) (lf 4899086345)) (node (lf 1286173) (lf 14564376776) (lf 11274715176) (lf 1286173)) (node (lf 10920940888539839889416) (lf 1958123) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 35738221977629) (lf 3383707) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 1187857) (lf 14832738501) (lf 3178861) (lf 1187857)) (node (lf 8191210140627843072142) (lf 105181121531399715726917660) (lf 12885778496) (lf 8191210140627843072142)) (node (lf 12684992677) (lf 15973843120) (lf 12684992677) (lf 12684992677)) (node (lf 106115691405495) (lf 3309861) (lf 106115691405495) (lf 106115691405495)))) (node (node (node (lf 1335429) (lf 1630403) (lf 3408183) (lf 1335429)) (node (lf 5838921751) (lf 14027432137) (lf 3506559) (lf 5838921751)) (node (lf 811043) (lf 6510321697) (lf 15033368672) (lf 811043)) (node (lf 3691421747) (lf 7986667575) (lf 3691421747) (lf 3691421747))) (node (node (lf 4765048839) (lf 98531217785703672605851654) (lf 3260747) (lf 4765048839)) (node (lf 153933775552520) (lf 12617996332616565440534) (lf 11275624488) (lf 153933775552520)) (node (lf 88859811084653856798556166) (lf 15973802182) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12282290327) (lf 3162371) (lf 12282290327) (lf 12282290327))) (node (node (lf 15944059559941) (lf 12101532530700077006856) (lf 3342685) (lf 15944059559941)) (node (lf 8117414157133615939732) (lf 6376087635) (lf 11275272232) (lf 8117414157133615939732)) (node (lf 483373) (lf 1941677) (lf 483373) (lf 483373)) (node (lf 95509714830349899919622172) (lf 3375385) (lf 95509714830349899919622172) (lf 95509714830349899919622172))) (node (node (lf 5704425491) (lf 1695823) (lf 3359091) (lf 5704425491)) (node (lf 2214846481) (lf 1826911) (lf 983107) (lf 2214846481)) (node (lf 3288719399) (lf 974931) (lf 3288719399) (lf 3288719399)) (node (lf 106115691307167) (lf 3457321) (lf 106115691307167) (lf 106115691307167)))) (node (node (node (lf 1335443) (lf 11953832472922519257092) (lf 3309885) (lf 1335443)) (node (lf 47832447049751) (lf 5839167571) (lf 9664708624) (lf 47832447049751)) (node (lf 29140078370853) (lf 1013431976714764448) (lf 15436054630) (lf 29140078370853)) (node (lf 92484965266054652776169490) (lf 14020088513050138345532) (lf 92484965266054652776169490) (lf 92484965266054652776169490))) (node (node (lf 13355835527) (lf 118210990497927) (lf 3391829) (lf 13355835527)) (node (lf 50029859676187) (lf 122610110881991) (lf 15436374118) (lf 50029859676187)) (node (lf 127005875364007) (lf 66527500754985) (lf 127005875364007) (lf 127005875364007)) (node (lf 1573032) (lf 3252619) (lf 1573032) (lf 1573032))) (node (node (lf 112710479126669) (lf 876635) (lf 3490145) (lf 112710479126669)) (node (lf 52229017165847) (lf 1810525) (lf 983092) (lf 52229017165847)) (node (lf 10994736881380318609442) (lf 69826438291503) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 1564735) (lf 3490073) (lf 1564735) (lf 1564735))) (node (node (lf 5704425477) (lf 16040730831) (lf 3449251) (lf 5704425477)) (node (lf 106113677910173) (lf 52232909938719) (lf 1032259) (lf 106113677910173)) (node (lf 91277957943850287122137102) (lf 811059) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1581121) (lf 3244331) (lf 1581121) (lf 1581121)))) (node (node (node (lf 4630814725) (lf 1630279) (lf 3178821) (lf 4630814725)) (node (lf 118209782210711) (lf 5839151123) (lf 10469965852) (lf 118209782210711)) (node (lf 11611218085) (lf 13060772241828601151522) (lf 1015915) (lf 11611218085)) (node (lf 1499191) (lf 8523849825) (lf 1499191) (lf 1499191))) (node (node (lf 4899020807) (lf 8486430125394151096454) (lf 3539285) (lf 4899020807)) (node (lf 102814874558611) (lf 999917878962077846) (lf 1015843) (lf 102814874558611)) (node (lf 57727112241189) (lf 893035) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819325083) (lf 3350935) (lf 12819325083) (lf 12819325083))) (node (node (lf 43433863536647) (lf 1053962173398220994) (lf 3359079) (lf 43433863536647)) (node (lf 86441664369572614550765582) (lf 53332555767885) (lf 12214689846) (lf 86441664369572614550765582)) (node (lf 1053944579064430754) (lf 16040714415) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 69823216672799) (lf 3359007) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 2080563219) (lf 14966972559) (lf 3219847) (lf 2080563219)) (node (lf 123708011454623) (lf 105785658228184424664121374) (lf 13422805064) (lf 123708011454623)) (node (lf 16040452239) (lf 8121147495) (lf 16040452239) (lf 16040452239)) (node (lf 12953559217) (lf 3277107) (lf 12953559217) (lf 12953559217))))) (node (node (node (node (lf 9518817198302440767492) (lf 680003) (lf 3506485) (lf 9518817198302440767492)) (node (lf 5838725143) (lf 15101206735) (lf 3359103) (lf 5838725143)) (node (lf 303139) (lf 123710025097375) (lf 14362312790) (lf 303139)) (node (lf 12953460909) (lf 8523800631) (lf 12953460909) (lf 12953460909))) (node (node (lf 13221601413) (lf 56630687948871) (lf 3162443) (lf 13221601413)) (node (lf 1261025489326342152) (lf 1761367) (lf 10604183582) (lf 1261025489326342152)) (node (lf 56627600613383) (lf 108203214782563847118798918) (lf 1032312) (lf 56627600613383)) (node (lf 11437512784544503480342) (lf 8389599297) (lf 11437512784544503480342) (lf 11437512784544503480342))) (node (node (lf 4899282953) (lf 12101424440460528091144) (lf 3539287) (lf 4899282953)) (node (lf 51131384602653) (lf 1794139) (lf 11274838056) (lf 51131384602653)) (node (lf 10920940892388331929608) (lf 1941613) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 33538661785629) (lf 3457287) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 82209907429028706310520840) (lf 13758931085) (lf 3244399) (lf 82209907429028706310520840)) (node (lf 1318945) (lf 123709890977949) (lf 12885884992) (lf 1318945)) (node (lf 11611185293) (lf 130857723101360) (lf 11611185293) (lf 11611185293)) (node (lf 106115691405471) (lf 3162407) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 1597573) (lf 1613893) (lf 3506487) (lf 1597573)) (node (lf 47830836371475) (lf 15101206733) (lf 3539327) (lf 47830836371475)) (node (lf 1351843) (lf 12986944728738600452128) (lf 15033401440) (lf 1351843)) (node (lf 3959857203) (lf 206716307161192) (lf 3959857203) (lf 3959857203))) (node (node (lf 79187223900077411688054791) (lf 118211393167559) (lf 3293515) (lf 79187223900077411688054791)) (node (lf 153933775536136) (lf 12618104422856248672278) (lf 1597603) (lf 153933775536136)) (node (lf 88859811120685952352403462) (lf 15973802150) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 104465886920854) (lf 3187075) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 42333143965709) (lf 972891882211819716) (lf 3211615) (lf 42333143965709)) (node (lf 8117414157133615939724) (lf 14967087323) (lf 11275305000) (lf 8117414157133615939724)) (node (lf 483375) (lf 15906480301) (lf 483375) (lf 483375)) (node (lf 106115557187741) (lf 3408153) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 3557007381) (lf 6376005711) (lf 3252619) (lf 3557007381)) (node (lf 2214830097) (lf 53332690034775) (lf 1597560) (lf 2214830097)) (node (lf 4228243495) (lf 974899) (lf 4228243495) (lf 4228243495)) (node (lf 105015911309471) (lf 3522857) (lf 105015911309471) (lf 105015911309471)))) (node (node (node (lf 1597587) (lf 13758963909) (lf 3211583) (lf 1597587)) (node (lf 100615985488019) (lf 6107603027) (lf 10940022812) (lf 100615985488019)) (node (lf 29139809902597) (lf 1013431976714698912) (lf 15436071014) (lf 29139809902597)) (node (lf 1387141674136125460) (lf 8523604031) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 13356032135) (lf 127007083520135) (lf 3424597) (lf 13356032135)) (node (lf 10404369013426366930962) (lf 122610110881943) (lf 1925283) (lf 10404369013426366930962)) (node (lf 127005875298439) (lf 57731273269289) (lf 127005875298439) (lf 127005875298439)) (node (lf 1531963) (lf 3260675) (lf 1531963) (lf 1531963))) (node (node (lf 17043571204103) (lf 12175328519692063703106) (lf 3514795) (lf 17043571204103)) (node (lf 52231030448159) (lf 53332555817045) (lf 1015860) (lf 52231030448159)) (node (lf 1433773) (lf 13503516619794991923246) (lf 1433773) (lf 1433773)) (node (lf 34638576148511) (lf 3522841) (lf 34638576148511) (lf 34638576148511))) (node (node (lf 5704687637) (lf 14027448463) (lf 3506553) (lf 5704687637)) (node (lf 123705863954589) (lf 69825364418639) (lf 1597566) (lf 123705863954589)) (node (lf 11879702695) (lf 679987) (lf 11879702695) (lf 11879702695)) (node (lf 12953575613) (lf 3260715) (lf 12953575613) (lf 12953575613)))) (node (node (node (lf 11074084997) (lf 47834058006599) (lf 3293511) (lf 11074084997)) (node (lf 118209782145159) (lf 1531274456545771588) (lf 10469998620) (lf 118209782145159)) (node (lf 11611185285) (lf 1941701) (lf 1925244) (lf 11611185285)) (node (lf 11437260579116744491030) (lf 8523849793) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 2751537157) (lf 1646665) (lf 3359063) (lf 2751537157)) (node (lf 120407060603027) (lf 122060287959190) (lf 1335420) (lf 120407060603027)) (node (lf 57727112241161) (lf 909419) (lf 57727112241161) (lf 57727112241161)) (node (lf 104466222637210) (lf 3416479) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 113810124972175) (lf 5436448837) (lf 3408231) (lf 113810124972175)) (node (lf 86441664369572064459407374) (lf 68725987057749) (lf 12214796342) (lf 86441664369572064459407374)) (node (lf 3288703013) (lf 1076488969238724782) (lf 3288703013) (lf 3288703013)) (node (lf 69823216607263) (lf 3490079) (lf 69823216607263) (lf 69823216607263))) (node (node (lf 3691175955) (lf 16040714383) (lf 3391869) (lf 3691175955)) (node (lf 106113677893777) (lf 123710025195735) (lf 983124) (lf 106113677893777)) (node (lf 1450033) (lf 8121147479) (lf 1450033) (lf 1450033)) (node (lf 12953460897) (lf 3309875) (lf 12953460897) (lf 12953460897))))) (node (node (node (node (lf 1106053) (lf 811075) (lf 3522869) (lf 1106053)) (node (lf 3691175943) (lf 123709085573265) (lf 3383707) (lf 3691175943)) (node (lf 319523) (lf 1843297) (lf 14362329174) (lf 319523)) (node (lf 12953460905) (lf 7986798679) (lf 12953460905) (lf 12953460905))) (node (node (lf 2617319431) (lf 47834057990151) (lf 3195211) (lf 2617319431)) (node (lf 153933775552532) (lf 52232641372183) (lf 10604216350) (lf 153933775552532)) (node (lf 56628540203047) (lf 108203214755541699262988326) (lf 1032316) (lf 56628540203047)) (node (lf 12819292327) (lf 8389402689) (lf 12819292327) (lf 12819292327))) (node (node (lf 110512261177481) (lf 12101532526851584983048) (lf 3277149) (lf 110512261177481)) (node (lf 85837127663781805736280084) (lf 6376104027) (lf 123156577386536) (lf 85837127663781805736280084)) (node (lf 10920940892388331913224) (lf 1639370194860736556) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 68723570810925) (lf 3178765) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 7674638256168252850316) (lf 15906611405) (lf 3285391) (lf 7674638256168252850316)) (node (lf 2214846493) (lf 123709890863261) (lf 12885917760) (lf 2214846493)) (node (lf 8707709976289488437388) (lf 15973613744) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 106115691372719) (lf 3211559) (lf 106115691372719) (lf 106115691372719)))) (node (node (node (lf 1335431) (lf 46734412161093) (lf 3522871) (lf 1335431)) (node (lf 47832446984211) (lf 15101206729) (lf 9664659472) (lf 47832446984211)) (node (lf 1368227) (lf 1013431976714764496) (lf 15033417824) (lf 1368227)) (node (lf 3557187603) (lf 8523849851) (lf 3557187603) (lf 3557187603))) (node (node (lf 9597689991) (lf 127007486189767) (lf 3342667) (lf 9597689991)) (node (lf 17044376608787) (lf 12618104419007622332438) (lf 1335380) (lf 17044376608787)) (node (lf 127005338443943) (lf 15503769766) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953510057) (lf 3195139) (lf 12953510057) (lf 12953510057))) (node (node (lf 9887797121271134789636) (lf 936859236700815496) (lf 3277151) (lf 9887797121271134789636)) (node (lf 1302559) (lf 14832853147) (lf 11275321384) (lf 1302559)) (node (lf 876591) (lf 1957999) (lf 876591) (lf 876591)) (node (lf 106115557073053) (lf 3424537) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 5704491029) (lf 6375989319) (lf 3375481) (lf 5704491029)) (node (lf 4362346513) (lf 53332690001999) (lf 1015875) (lf 4362346513)) (node (lf 3154436111) (lf 1007699) (lf 3154436111) (lf 3154436111)) (node (lf 105015642808479) (lf 3162411) (lf 105015642808479) (lf 105015642808479)))) (node (node (node (lf 873787397950718084) (lf 13758931077) (lf 3277119) (lf 873787397950718084)) (node (lf 118209782145171) (lf 5704933395) (lf 10469408796) (lf 118209782145171)) (node (lf 10773096719422698307588) (lf 1013431976446263456) (lf 983147) (lf 10773096719422698307588)) (node (lf 1387137825643986964) (lf 115457101795695841518534718) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 1122313) (lf 127008023109831) (lf 3473749) (lf 1122313)) (node (lf 102815008792731) (lf 122609976533143) (lf 983075) (lf 102815008792731)) (node (lf 8486285992611741450374) (lf 66527500509225) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228358203) (lf 3293443) (lf 4228358203) (lf 4228358203))) (node (node (lf 25840603766799) (lf 1695949) (lf 3309923) (lf 25840603766799)) (node (lf 52231030431767) (lf 68725718605909) (lf 1032244) (lf 52231030431767)) (node (lf 1532079) (lf 16040911055) (lf 1532079) (lf 1532079)) (node (lf 69823216705591) (lf 3244315) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 46732801187861) (lf 13893165199) (lf 3539321) (lf 46732801187861)) (node (lf 106113677910161) (lf 69825364418591) (lf 13422755912) (lf 106113677910161)) (node (lf 11745419407) (lf 13651140118577370775602) (lf 11745419407) (lf 11745419407)) (node (lf 12953575601) (lf 3309867) (lf 12953575601) (lf 12953575601)))) (node (node (node (lf 13221568645) (lf 56630151028807) (lf 3457353) (lf 13221568645)) (node (lf 963857191810515078) (lf 1531274456545771540) (lf 10470015004) (lf 963857191810515078)) (node (lf 774711505958748292) (lf 15839297700) (lf 1032299) (lf 774711505958748292)) (node (lf 11437512784544503578662) (lf 8523817057) (lf 11437512784544503578662) (lf 11437512784544503578662))) (node (node (lf 4899020805) (lf 44535120453701) (lf 3408215) (lf 4899020805)) (node (lf 120409073885339) (lf 122060220711062) (lf 1032227) (lf 120409073885339)) (node (lf 57727112224777) (lf 876643) (lf 57727112224777) (lf 57727112224777)) (node (lf 1548349) (lf 3547567) (lf 1548349) (lf 1548349))) (node (node (lf 927837190414786694) (lf 6241755205) (lf 3178857) (lf 927837190414786694)) (node (lf 7010483411371519295630) (lf 68725718556749) (lf 12214829110) (lf 7010483411371519295630)) (node (lf 4094042157) (lf 16040960177) (lf 4094042157) (lf 4094042157)) (node (lf 96111964126363120197550110) (lf 3211553) (lf 96111964126363120197550110) (lf 96111964126363120197550110))) (node (node (lf 5838659603) (lf 1712209) (lf 3416479) (lf 5838659603)) (node (lf 123705863938193) (lf 123710025195679) (lf 1015892) (lf 123705863938193)) (node (lf 26941189333009) (lf 8121147447) (lf 26941189333009) (lf 26941189333009)) (node (lf 869299194305052832) (lf 3375413) (lf 869299194305052832) (lf 869299194305052832))))))
set_option maxRecDepth 65536 in
private def p2508504 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa2294c2210551 0xab2295c22505de 0xdac155452d8526 0xf0c21e82ab8562) (w 0x14be05582b18796 0x62c298c0750329 0x14d6243843c8a67 0xf2c204c4870811)) (q (w 0x62c05381a10a6f 0x11fc23e453980ea 0x14ee04580a688fb 0xab229ec5350795) (w 0x68229fc36d06ea 0x150e04985418316 0x12122a2c293053d 0x8b415d4485890e))) (q (q (w 0x1b40ca42bb8602 0x139c07d84a68a8f 0x7ac0ad45498a1a 0x11fc1ec41e583ca) (w 0x10f4243843087b3 0x129407d84e4887b 0x11ac1bb454b8a16 0x11cc20143778786)) (q (w 0x100e20483fe8787 0xcba235c47f0865 0x1154229454d8462 0x10d6239843488a7) (w 0x10b22a7c18b032d 0x54c12a83f708a2 0x100423f8470885b 0x154e1c185248aa3)))) (q (q (q (w 0x5a2aac47f0801 0x101225cc4b909da 0x10e2276c43908aa 0x11ac238443988aa) (w 0x116e243845a8aaf 0x54a2acc3750541 0x2f416843f787ee 0x6841de840a817b)) (q (w 0xdfc2a7818b0802 0xf0e1e184808ab7 0xec22aec3750329 0x141f9846d88da) (w 0x1423684288abf 0x62c0cf446d84aa 0xee61dd83b8833f 0x10341ddc4550885))) (q (q (w 0xeb420d82128887 0x158e12a84250ac3 0xaaa2b2c1bf03fd 0xe2c2a144438886) (w 0x108622a84208a87 0x2b41eac3bf07a9 0x125e03784968acf 0x1221ac4350901)) (q (w 0xd1a1d8c3b30762 0x95421283ad08c6 0xfb61df83ec8767 0x153a207c3bf081d) (w 0xefc203442580ea 0x101e2af8152877f 0x91a1f9c3f302a5 0x10a412a4247808a))))) (q (q (q (q (w 0x100423f83cc8853 0x11fe03a81968803 0xe1404181db0a71 0x107e234841e8903) (w 0xf3224bc075092d 0xeac002453988d6 0x10cc14f43ad875a 0x11a41f543bd877a)) (q (w 0xeaa219c3d107d7 0xaba1d5c0050ac2 0x14e4053454f8a7a 0x11cc1e7455f853e) (w 0x6941b6819c879f 0x65e2008196833b 0x17a0d2c05100cd 0xb842a2417782ee))) (q (q (w 0xb8414f447380de 0x24003809e8ac3 0x27e17e82b88013 0x10f6296843d053d) (w 0x7360e681cf02b5 0x73e1a883530859 0xc5a1a8c4350725 0xc4a21ac2850602)) (q (w 0x101a2b4c2fd05ca 0x2c4057805500ae 0x15e07480d901b6 0x141429382f7094d) (w 0x2c629a846e815f 0xa7a06cc28f06cd 0xe6429040db8aae 0x155e1cc84fe81d3)))) (q (q (q (w 0x15ae26f839909c1 0xda21dcc3b90009 0xe64273456d851e 0x15c61cc84d68adf) (w 0x15822b9c39909a9 0x55c0e8456180ee 0xa4c21e415582aa 0x7461be855282af)) (q (w 0xd72018c03102ed 0x82c11d41778686 0x86610482188477 0x4da15dc2c10575) (w 0x43408f4137821e 0x47e19d8346821b 0x4aa096c1070259 0x4240c94107820e))) (q (q (w 0x4ae10082128213 0xd520c9c2030455 0xcfc18d4213867a 0x45e08281168457) (w 0x14a2082c1050231 0xe1c2954119870e 0x73e19e81ce8637 0x121a1c3b70009)) (q (w 0xed40024347875e 0xd561e0802c800b 0x54a016c3c50059 0xfc40a9435d87de) (w 0x54e1fa8152875f 0x4220b9c3f902e5 0xff408443b587f6 0xede21382548213)))))) (q (q (q (q (q (w 0x9521e0c42b04a9 0x11641154255885e 0x8ae22b822a878b 0xd521edc48707b5) (w 0x11a40164355890e 0xf4e22a83d2805b 0xf221eec45507b9 0x11e41f243c98832)) (q (w 0xd7623c835c87cb 0xd1a1f0c47b07c1 0x11ec1d7434788f6 0xede23d83b6875f) (w 0x54a002c4670009 0x119c1e0415388ce 0xfbe228841c8783 0xd0a1f8c4510891))) (q (q (w 0x82400b434388a2 0x82e10580168413 0x5a1fac4f1002d 0x5412d401789ea) (w 0xfe6256825a802b 0x96a006c00d04b5 0x12d41fc40118022 0xf1608583c484b7)) (q (w 0xfd2085c10b0455 0x130400b422b897a 0x63c0c68406802f 0x6640ca811507eb) (w 0x4400a84b887f3 0xcba1fdc519001a 0xa341b043fd8262 0x15440ca44198692)))) (q (q (q (w 0xa6c11183b0883b 0x149a111c2ad0556 0x14b2155c3a50742 0xa54236442786fa) (w 0x14e4151442b852e 0x15640ca442f815a 0x101a21ec55508d6 0xec2203c123024a)) (q (w 0x6440d0444980fa 0xa8a03ec07d0323 0x7a425444518036 0x1ec053445589c2) (w 0x4400b445780d6 0xa7a22cc521001a 0x21c224446785a6 0x11a604181a08893))) (q (q (w 0x6dc0f08153082d 0xf403980ac82a7 0x7861ea8476836f 0x2b220bc0450491) (w 0xfac0a24479808a 0x124a23dc12107a2 0x5410544878312 0xd64099832c895b)) (q (w 0x62407b81fe896b 0x148400a845881ef 0x51421980aa88b3 0x6140c0815a8867) (w 0x8b411984ac89e3 0x94400f824c8467 0x112409481a2803f 0xe241fb83f30686))))) (q (q (q (q (w 0xe2614083168253 0xda21f9c349063d 0xca409b44498692 0xa7a01ac03502f2) (w 0xe1c296417986d6 0x1fc04483b88653 0xdae21482550446 0x4da256c38302ad)) (q (w 0xa04187413782ea 0xa3c18b41758602 0xb2c14f430f8582 0x22c15742cb858e) (w 0x1486204846e89eb 0x652294c06d014d 0xe64279452b89da 0xa4418a455189de))) (q (q (w 0x8be117832a8aa7 0x9d618b827501c5 0x11a2143c287062d 0x15660ed84698316) (w 0xa822bac1010629 0x15de100820500ea 0xe322bcc18b0329 0x1544275457b866e)) (q (w 0x5960b2810c8aa3 0x10b22bec53f0345 0x6820ebc1d703b2 0x1024045838b0a7e) (w 0x39c29441d98a6a 0xfd61fa81948a53 0x15fe05381e10719 0x2b225bc399096d)))) (q (q (q (w 0xb742a2458183c2 0x161607680ac8b07 0xd8c1b4827302ed 0x12fc25b84ba84e7) (w 0x42e103810a86c7 0xe32103c2070789 0xe2c27a43c586fa 0x5d61608174896f)) (q (w 0x15f20abc37d02ad 0xb6c12a44bb8716 0x10741c642d585aa 0xeae1b183aa883b) (w 0x12ea25fc4ed0331 0xb0a25dc4090a6a 0xc4e1898315051e 0x13b6053853d0a59))) (q (q (w 0x13d61be83870a21 0xab22bec08b0151 0x894236458780fe 0xd8c19482a900fe) (w 0xedc22682fa88db 0xe1c11082ae876f 0x5760ae8104889b 0x109c058c0b10789)) (q (w 0x162e1cf85268b13 0x13661be837f09b1 0x136426e838b0a05 0xa34173831489b3) (w 0x163e118809e8b1b 0xbce04282f30559 0x15a298c18d0a61 0xd8c0e7405786c6))))))) (q (q (q (q (q (q (w 0xfe61b183f8839f 0xeb2203c363080d 0xd8c00243ad86c6 0xd1e1b18346800b) (w 0xee2215c3630855 0xd8c1d843b986c6 0xd0e1b183428763 0xd721fbc36307ed)) (q (w 0xd8c1d7435d86c6 0x88e1b18222875f 0x54a216c3630859 0xd8c094415386c6) (w 0xdae1b1836a8253 0xfd20ebc36303ad 0xee412a436386c6 0x3f607e81fe87eb))) (q (q (w 0x14522c8c37f0719 0x12622c9c37906f6 0xc7a2cac07500da 0x214276411d823a) (w 0xfd610783f48b2f 0x62c1c5808b0341 0xbdc04282ac8b33 0x3ac056459b8706)) (q (w 0x147407485188b3b 0x146603a80a881d3 0x12da25dc08b0975 0x32a28ec1a306ea) (w 0x101a010c0cd0042 0x8ea065c18d031e 0xd7423140338066 0x1fc04483b8819b)))) (q (q (q (w 0xa4013851c8477 0x44c1fc40278116 0x101e14883648053 0xe601c80890151) (w 0xd040a883b506ed 0xf0422382e282a3 0x54619f8150876b 0x50c0a3816b0259)) (q (w 0x15fc11d82d4888f 0xa7c1be830905de 0xf14238846b0526 0x4140a5810885df) (w 0xf8c164844706ee 0x11410e836b07ce 0xeac1a38343040e 0x22403f808b0476))) (q (q (w 0x97c29a82a90406 0x1fc045800502a2 0x14d415482030112 0x5140a4812c8213) (w 0x416223815d020a 0x1fc08482210755 0x14d415482030112 0x9b412a410984be)) (q (w 0x141d58151082e 0x1fc04582010476 0xe6417d4005854e 0x4b618483c1089e) (w 0x14220a4c3a509d1 0x9041d5414b8622 0x9042b141518032 0xabc054826f0032))))) (q (q (q (q (w 0xc2400c80ac82bb 0xa7c23b83d505de 0x11c423582930542 0xb2c0ae4207878a) (w 0xa7c150825f0a5a 0xe440cc42418526 0x5140b7806485df 0xddc0c683f702fe)) (q (w 0x13c07882530592 0xe5c28f404f85c6 0xd040a7833d03be 0xb64062836b0a62) (w 0x42c2238113009e 0x2b4110823f043a 0xf5408481510756 0x11dc1e483bf07da))) (q (q (w 0x7cc042808b090a 0xf7c11d844b0686 0xf1c1a3841507ce 0xaa4101807f075a) (w 0x224237853506fa 0xa7c150825f0b12 0xf14238846b0526 0xdac1cc851e809f)) (q (w 0x13c16b83ab043a 0x11ac14f82a104be 0x1624044807f08e2 0xa4c1be82a90406) (w 0x13e1e2846f0a6a 0x1d4032c57109a9 0xb8a027c04f01e3 0x104c1ae83f104a6)))) (q (q (q (w 0x3140af81cb0822 0x135423f8199031a 0xbbc2b840c583e6 0x50c0a3816b018a) (w 0xa7c150825f0036 0x13c039803d036e 0xfb41ea82930366 0x11c42358477077e)) (q (w 0x140ae404f878a 0x80401c853509a2 0xcfc0c78376800b 0x2a412081510682) (w 0x52c12a40c5855e 0x2b413f826d01ca 0x8f402284170586 0x1fc153823b0756))) (q (q (w 0x80401c82eb054a 0xe429a8005018a 0x97c10082d30596 0x16149829f0542) (w 0x12062c2f509ad 0x11ac23b83d506fa 0x11d4210846f08e2 0x16078804f078a)) (q (w 0x134426a80c50259 0x6dc06982cb0006 0x2a414f825f009e 0xa4c03982a107aa) (w 0xf1423b847108d6 0x111a062c005007a 0xebc13883e7064a 0x50c0a3816b085a)))))) (q (q (q (q (q (w 0x128c0f481ac81e3 0x57c0d980f109b6 0x11fc0cc8373031a 0x50c0a38121018a) (w 0x97c00d8079054e 0xb2c2be80a901a6 0xf40db829f0542 0x14001800100e6)) (q (w 0xf54149837d009e 0x11ac23b83bf07da 0xf14237845b08e2 0x11dc1f681088007) (w 0xa842c4846f06fa 0x11c42358293053e 0xc2c0db4005878a 0x11dc1ea829f000a))) (q (q (w 0xf14149847108d6 0xc3412e83aa800b 0x88411282d5053a 0xd0c1f383e3020a) (w 0x284051823b068e 0xfb4268800500e6 0x114c238846b08ee 0x22403f808b08ea)) (q (w 0xdf415482030b12 0xf1423785350526 0xeac10e8254800b 0x80c044807f0476) (w 0x54418580ac809f 0xa7c15082db0143 0x224101800500ea 0xdf42c482a900fe)))) (q (q (q (w 0x11ac23b83d50526 0xf14237853508e2 0x1417884d6800b 0x147c10340a38006) (w 0xbc4051857700ea 0x11c42358003000a 0xb5c2664003878a 0x1612f84c9009e)) (q (w 0x6c0cc83910999 0xdf42c482a9000a 0x11bc29a8477077e 0x130c03a829f0542) (w 0xf14238846b0526 0x3ec18940058006 0x6cc12080850942 0xa94263800505d6))) (q (q (w 0x14d423b83d506fa 0xb4c26484c508de 0xc2618075053e 0xf14238846b0526) (w 0x1fc04480a0800b 0x1410385890552 0x1d414f82a104be 0xc26184c50992)) (q (w 0x11bc1ea846b0a6a 0xdf41e2847708e2 0xa3c12640038526 0x13e1d0851e800b) (w 0xdda050c135065d 0x15ba051c341067e 0xb5c21440c58742 0x97c1d540f185be))))) (q (q (q (q (w 0x143a082c29f0542 0x8c0b241098752 0x44c0e281988047 0x23e04781908217) (w 0x792096c0e902b5 0x3a40e6414381d2 0x36074800c828b 0x52008c0e90021)) (q (w 0x3a4278401581d2 0x3a60748232828f 0xeda0a5c1390005 0x53e0eb842d03aa) (w 0x11620a8c0150455 0xe320adc2890502 0x135c06dc07501b6 0x57e1d1852682bb))) (q (q (w 0x542023c047049d 0x5720a8c00d0022 0x12da0aec29306fa 0xee2058c2930162) (w 0x2ac22b8073004e 0x9e049837d0a76 0xac1d880730481 0x9c06a808f033a)) (q (w 0x103c1ea846b0a6a 0xf1423b847108de 0xedc049837d0162 0xb7416f80f104aa) (w 0x2c4137815d058e 0xdf40458240804f 0x2ae0428528811f 0x2c60f781ed0259)))) (q (q (q (w 0x133c0aec1af09c1 0xff428a41658296 0x9c0b2814882d7 0x6bc274402789e6) (w 0x9e01385268293 0x16220b2c01b08d9 0x6c082416f8116 0x78c096401b8332)) (q (w 0x9c0b7815c8323 0x576274814b099e 0x67610d822102d5 0x2b407780470925) (w 0x56c082820d0032 0x97c10d83b5058a 0xa840ce84fb060e 0x52c267816f09c2))) (q (q (w 0xaa4112807f00ea 0x36c27983a50212 0x14d426b829306fa 0xf54238846b08de) (w 0x162404483c508ee 0x66200cc02702ba 0x640e182d902ca 0x9c2c4808909e6)) (q (w 0x11bc29a8477077e 0xa841be80db04be 0x11ac14984d700ea 0x5ac0ae83c508e2) (w 0x11bc29a82a90436 0xa4c0b784e1078a 0x52c267802706fa 0x9e0b681068033)))))))) (q (q (q (q (q (q (q (w 0x1354023c3990031 0x3be0f3819081b7 0x158a082c21107e9 0x6bc06241078402) (w 0x11c26f80190213 0x56e0b08116808f 0x1662001c0470005 0x164423b840f072a)) (q (w 0x5bc00c800301b6 0x6626880038006 0x62c2c880a308dd 0x13e0278002808f) (w 0x158417081c906a1 0x6bc02784e281b7 0x132400c804709b6 0xa4c1be814b0006))) (q (q (w 0x26404a84b88007 0x11e037849e8033 0xfea027c3590659 0xc141fd409585ca) (w 0x52e1dd82408133 0x102c206846b07a6 0x59605c83fa82bb 0xc7a04ac2e70129)) (q (w 0x2a20b5c349042a 0x5742cc403b8076 0xa241fd416f8116 0xb7c16b842c8323) (w 0x6ce0b68152833b 0x148a066c0cd023d 0xd2c1b2411f873a 0xb84073855e836f)))) (q (q (q (w 0x7160df85328387 0x14b20e5c28b06d1 0x150c17b840d0776 0x93a0e6c08b03b6) (w 0xef201bc0370436 0xd2c1b441d585a6 0x77e175832883af 0x6b20b2c16501c1)) (q (w 0x6c21e40b18162 0x159200dc55508d6 0x2d406e41e583a6 0x3761df81c4816b) (w 0x6620b7c07502dd 0x80408241c5837e 0xbdc07384ec820b 0xfe20f7c383010a))) (q (q (w 0xd5c1b342018216 0xbac1698312840f 0x10940ad8532844b 0x8ce200819882b7) (w 0x28c1e98439011d 0x14cc1ff84050a6a 0x23e1be82930316 0x23a11dc30504e9)) (q (w 0x81a047c0750aa2 0xd5c22c42078506 0x8be1ab822e847f 0x10aa120c2c10b1d) (w 0xa641794253840a 0x7361c181cc84ab 0x15f20f7c06f03dd 0xd6c1b3425d808a))))) (q (q (q (q (w 0xbfc04c426d8506 0x9c603784948133 0x26213ac0f50629 0xccc28a4099851a) (w 0xac40534281899e 0xa261ac83668507 0x176182805d01c5 0x65214cc2ff0625)) (q (w 0x3e42a9418d831a 0x3fe07f8552853b 0x88a05ec0bd0029 0x15e2153c3b10122) (w 0x652158c0a70802 0xf2c2aa85350a7e 0x150a163c0a7079a 0xb260ed80930886))) (q (q (w 0xb2e247804309ed 0x15e2119c2330159 0xbdc16442d580da 0x65e0cb825c8593) (w 0x80e10182050551 0x236111808d054d 0x13ea102c3ef07d1 0x91a111c5150662)) (q (w 0x1b42bf42478442 0xa6e14d8586854f 0xe3216cc1e30379 0xe6428d42db8b02) (w 0xd5c19542e38a2e 0x35406b80a685df 0x35e171851e814f 0xe4a171c55d053d)))) (q (q (q (w 0x1dc17081950786 0xe142ac42f38392 0xf4c21c814a85eb 0x1dc29585608297) (w 0xbee041857e80ef 0x6e1ba818f0035 0xc04160822d0571 0xb041808388831f)) (q (w 0x82407480048573 0xb040088015001a 0x67e290819e8613 0xc3a143c301050d) (w 0x148a185c30301f6 0x25c104430d8736 0x72416a430f813a 0x8c4087832e85ab))) (q (q (w 0xa5c14f43118962 0xca6199838c864b 0xd0a188c3110965 0x1462035c06b00e6) (w 0x72403b433d808a 0xcfe149852700ef 0x65a177c23705dd 0x11416d41978316)) (q (w 0xd1e15584e88683 0x149215ec2fd0579 0x8c40024351874a 0xdc41ba80da800b) (w 0x1dc1b782f281b7 0xd340e5435781b6 0x3a4116800c8397 0x1860bd806081d3)))))) (q (q (q (q (q (w 0x5da1a6c57309a5 0x12b21b5c3610302 0x5140ff42f185e2 0xdae1b5836886df) (w 0x97612e85390a89 0x6b2145c28b0891 0x26c15f437183c6 0x18613e806086ef)) (q (w 0xe0e04d80f301c1 0x101a07ec18901f9 0x99410c43858312 0xc406f4025804a) (w 0xec2018c0b7035a 0x28203dc07b0102 0xcdc27d4219846a 0xe642804235899e))) (q (q (w 0x12e41cc801684cb 0xe261cd850a802f 0x1da050c2390141 0x8c13442398526) (w 0x64c10280268047 0x81608182868327 0x68a134c06d0b09 0x172013c1a1004e)) (q (w 0xb04002405d81f2 0x3e61bd8328800b 0xe0a123c335048d 0xac0c9428783d2) (w 0x64e12d83088057 0x144a046c2030119 0xaa101c4f90662 0x1d426a402b84de)))) (q (q (q (w 0x109c09e802a8613 0xf3421f857d096e 0xae04582930006 0x11ac2998391053d) (w 0x68c0d0802b0aaa 0xdf403a818b02ba 0xaba09ec08b0526 0xa4c1be8519006e)) (q (w 0xd1a01bc43f079a 0x4f42704329818a 0x154426b851f0a4e 0xe5401584ba827b) (w 0x10942ad83ff0aaa 0x137a015c0750116 0x15cc01583318732 0xd440a443838642))) (q (q (w 0x8f409e8527073b 0x57401343a38642 0xe6408b851b0002 0x22c047818b02c2) (w 0xe0c198807506fa 0x11841f085510ae6 0x4e419c845f07ca 0xe8c190823d0006)) (q (w 0x119a000c3a30212 0xbdc2a483130612 0xa4c152830705d6 0xd24011816a804f) (w 0x6f406080088047 0x43407781bf035a 0x4440c281470332 0x7fa004c31f0ada))))) (q (q (q (q (w 0x2a4072813f038a 0x3bc0d680790506 0x544004834b06be 0xa7c10682d30046) (w 0xaa422283d50542 0xa942aa846b004e 0x133425e828f0526 0x75a004c30909aa)) (q (w 0x1e405780b1030a 0x2421f82af0552 0x3141d08399097a 0xa94197832d0436) (w 0x4147829306fa 0x129a004c22f0006 0x146424e80850062 0x12440fe804104d2))) (q (q (w 0x43c07783cd0356 0xc7c00e8048815f 0x11ac150820d049e 0x6140c48147015e) (w 0xd841b48309006a 0x8641478293018a 0x1334004810f045e 0x129a00ec4d50002)) (q (w 0xd618385490532 0x2be0a280bf05b1 0x16c25380910059 0xb441ae844105fe) (w 0x4ac113841b0552 0x45409f801b020e 0x6f40df8199032a 0x6d416284ef0a36)))) (q (q (q (w 0xa7c12f82d30aaa 0x6e23582930542 0x6c06081ef094d 0x9c057849d0216) (w 0x3140f9830901de 0x8f41be855508d6 0x135400084cd0242 0x4b4117834902a2)) (q (w 0xc25a801d0696 0xda00dc009021e 0x3040708079063a 0x2ac2a484a705fe) (w 0xe8407780af093a 0x4b400d83cd018a 0x741a4834b02a2 0x12d4147830709aa))) (q (q (w 0xe64004810f045e 0x57409d81a28013 0xc1be808b0056 0x137c26a83090316) (w 0x8f41cc84cd0a36 0x242a880010642 0xa7c0e484be8013 0x149c26b8047093e)) (q (w 0x44416982e70037 0x116410a816b0046 0x41478293045e 0x36c03b401d8012) (w 0x4b40a381d68047 0xa3c1a884e9015e 0x7425a85270982 0x9a4243401d8012))))))) (q (q (q (q (q (q (w 0xd141ea813f0ada 0x8c274843b0036 0x127c1d2856105c2 0xc14984d7003a) (w 0x242938001099e 0xc8411e813c8003 0x9d2000c0090002 0x55a004c2e505fe)) (q (w 0xbac04780750722 0xa3c172857509ae 0x11c0e1401b8a4e 0xaac274801b093e) (w 0x138404985270526 0xefc16a84d68037 0x2424f84730876 0x6c2548527051e))) (q (q (w 0x76198801b89c2 0x9e1cc81cd09a9 0x5740d083950959 0xd424b818b05a6) (w 0xa941d08009069a 0x146c045828f06fa 0x741cc8027094e 0x15d200dc5510036)) (q (w 0xe64140401d85ca 0xb615581488057 0x400183990502 0x6bc27340358036) (w 0x144c19984cd0556 0x40018035006f 0x401b401b8036 0xc140a840358006)))) (q (q (q (w 0x3140c385750516 0xa7c1698027094e 0x133400d828f0526 0xc00085130666) (w 0x68a023c03509be 0x22c25b818b0646 0x10c4207853509aa 0xdf418480470876)) (q (w 0xc00085130526 0xc52023c03509be 0x54417482790a92 0x61c14580d9004e) (w 0xa3c18380c50742 0x144c19984cd0036 0xd426f80030002 0x54a00dc527008e))) (q (q (w 0x16640d180d5024e 0x71c0ae855f02ae 0x62c04780750722 0x145428f808b09ae) (w 0xa4c1be83a509c2 0xe642a8801b0002 0x428a40278036 0x9c01684ce8003)) (q (w 0xe6400180010666 0x7940d040018036 0x22c0c5808f02ba 0x149c1ce84e08037) (w 0x9c0848330804f 0x5740f28598804f 0x61c184801a805b 0x146c15580c50a92))))) (q (q (q (q (w 0xdf418381cd0732 0xb200dc0270aa2 0x404045808f00ea 0x15441be8347030e) (w 0x62c19f849f0a3e 0x6e03280270036 0x9e27c83370999 0xc000801b0732)) (q (w 0x4001801b046a 0x88c1cc82028007 0x90410a81928037 0x151a016c00505de) (w 0x5b40a740358392 0x16640d182ad04de 0x62c2048535096e 0x2a2023c08b0716))) (q (q (w 0x124201ec03d00e6 0x14f419e405b8086 0xb42039c293089a 0x24605c808f85ca) (w 0x148a049c0030a45 0x24e049850d0b16 0x1432055c0750b2d 0x2c6282802d0b16)) (q (w 0x2c405fc09309fd 0x133401383330a26 0xa5414b8104804f 0x134a058c2a3053e) (w 0xfc125406580ca 0xee043803a8183 0x141a019c2770065 0x1642043c5050732)))) (q (q (q (w 0x2fc28240c5833e 0x28c05381b2817f 0x71c17881a3055a 0x15e4045838b0b32) (w 0x103c14982dd0316 0x14d421d83bf07aa 0x28e03a85830862 0x50c0f5834b04e5)) (q (w 0x100413440a783ee 0x1d425640d5806a 0x24617f809081b3 0x36e070827b01bd) (w 0xd9a06fc231003d 0x41e147818f02ee 0xd92084c2e902e9 0xc640bb800d04ce))) (q (q (w 0x7dc0fc82bb057a 0xb0406f81a903ce 0x37c083410b851e 0x32083c28f0582) (w 0x15a421a831905ce 0x125c2bf410f8202 0xac03282a70932 0xc242bf402b8b26)) (q (w 0x164c015802709fe 0xa2c00682bd00f2 0xb0406f810f035e 0x9a2013c0e5051e) (w 0x9c0ff402b8082 0xa3c160810f02aa 0x422013c10b020e 0x7a083c25704b2)))))) (q (q (q (q (q (w 0x4dc18b8371056e 0x2c01381fd028e 0x41c06f81af000e 0x1e14782c1021e) (w 0x140200fc1850395 0x2fc1cc85070002 0xc1324001800e 0xb3418c4003810e)) (q (w 0xc05f4007862e 0xc3c105824c8007 0x932013c09d012e 0x3a400880150412) (w 0xb040c78027057a 0x96c1028048804f 0x3c160809f04a2 0xccc1bd857e8093))) (q (q (w 0x39403c82710622 0xbf400382bd003a 0x12bc024822d04b6 0xa3c0d780270956) (w 0x400182c1054a 0x7c086816a804f 0x60008027035e 0x9e27c839909f5)) (q (w 0x1d42c140018002 0x21e10b800c8093 0x28a04bc06d0939 0x27e049809d874e) (w 0x44c16f82d7008d 0xcf40cb825d0796 0x22c04982930aa2 0x5ec033404780ea)))) (q (q (q (w 0xbd429b833c8147 0x39c15840df8106 0x41e1f1815a81d3 0xfe01f80710151) (w 0xb52038c37f05f5 0x133a084c4690806 0x42e26584cd0732 0xa2086c1130331)) (q (w 0x9a2014c19902d2 0x98418f410f8086 0x126a089c34906d2 0x64418c41178202) (w 0xae416080950ad2 0x4de23c84f68257 0x163208fc11f0a49 0x1e428c40f581ea))) (q (q (w 0x4f618685248277 0x4fe2aa846b05c5 0x143a0a4c39f02bd 0x5260a4850d0732) (w 0xfea0a7c1230401 0x61c0d8415185fa 0x55e1cd809282a7 0x21e006808707e5)) (q (w 0xe320adc18502cd 0x8aa0aec4690a42 0x11cc0494017802e 0x2be0ac80ae82bf) (w 0x24a0acc37f0a81 0xcec06640498092 0x58619d83b2819b 0x422062c37f0189))))) (q (q (q (q (w 0x7b4018410986fe 0x5a60c1810a8063 0x42a0b5c1870215 0x4bc085416d835e) (w 0x4c6098810a825f 0x6c2085c11b0215 0x5b4194411b8272 0x5d627c83370273)) (q (w 0x5d405f854d006d 0x1bc07682da806f 0xde098803680df 0x1ae03583250685) (w 0x68205fc30102a1 0x5ac1b4413182f2 0x5d6146834902a3 0xbe034802f00cd))) (q (q (w 0x4d409680bb002d 0x7040c640698266 0x8a42a780388177 0xcaa01cc3870112) (w 0x4ce22c823f046e 0x5a027c12f009d 0x360068011002a 0x461a5816906d1)) (q (w 0x9fc148805b0491 0x16e1488490802b 0x7fc07280710a91 0xc240c5841d037e) (w 0x144c27f84df06f6 0xca40f98149060e 0x129c1bd815c80e3 0xcf2097c51309be)))) (q (q (q (w 0x144c27f80f903c2 0x4d6080858c81f3 0x5a0aec10106dd 0x2e009800b001e) (w 0x138424f83bf05a9 0x1c41c6839908ee 0x3740ff400f8b26 0x40423b84e10a02)) (q (w 0x1c4007838d0732 0x6c2c983290292 0xe0018148801f 0x3a009c5570a01) (w 0x4ba007c32902a6 0x11440944071814e 0x49c05d81c70722 0x1f403a84250a66))) (q (q (w 0x138428a818b018a 0x15442c983990a3e 0x103c1df846b00e2 0xca41c6847708e2) (w 0x4c005801b0b26 0x3e032800f03a6 0x6fc01440718272 0x624014c0fd02ba)) (q (w 0x3ac0738491093a 0xdda03ec00b0102 0xc0c07180338066 0x39403e84a7014f) (w 0xc2407c834100f2 0xc06b801b0652 0x11dc1df8149001e 0x15ec238846b0aee))))))))) (q (q (q (q (q (q (q (w 0x1c401380130b26 0x121c014849e818b 0x20407580e70926 0x29c25440298016) (w 0xe6403c80e50052 0x31403a833d05b6 0x35c00d8329008a 0xf540a4800f0006)) (q (w 0x11ac2bb8477077e 0x164c038857b08e2 0x5da014c0270026 0xa441c281a504fa) (w 0x39c248849d014f 0xc241a081f901d6 0x6c0a484a70696 0x164c013801300e2))) (q (q (w 0x51c0f480ef03ce 0xca4007802903c6 0x29c24f40c58016 0xd2c07580e70926) (w 0xb6c1cc80e508aa 0x51c02280c500ea 0xa40f381e301de 0xca40a4801300e2)) (q (w 0x66c00d8593004e 0xd02007c00b001e 0x5240728101012e 0x3c032401b8652) (w 0x86c00a8010801f 0xc0c0a18079057e 0xbd40e984a702b2 0x6fc207842103fe)))) (q (q (q (w 0x164420e847708ea 0xde4013800b0292 0x4c18480030a4e 0x560c5832902d6) (w 0xa8c07082430275 0x124414e82d3059e 0x10e417a810f094e 0xffc202840907a6)) (q (w 0x5740df849d0a66 0x2c194814903fe 0xa61848527004e 0x124424e82910039) (w 0x7624080eb01ce 0xc7c01281f502cd 0x960a1810b0696 0xbf4014801d094e))) (q (q (w 0x5d4177800d009e 0x149c0058149002a 0x5ac00780030026 0x5b426f40158652) (w 0xb6a00ac329002a 0x120402184df006e 0x39408185490922 0x7cc0a48307002a)) (q (w 0xde4013800f0652 0x5600983090a4e 0xb4c09f401d8236 0x17c07b829d037e) (w 0x1f4253830301c6 0x1e4184851b09de 0x3ac02d83688053 0x3bc25381470696))))) (q (q (q (q (w 0x28401481e903c6 0xefc19e801d096a 0xbbc23b847107aa 0xcdc00d857b0682) (w 0xc0098309002a 0x2c00783290292 0x562938379004e 0x5740df80e9093d)) (q (w 0x6e041800b03fe 0x4240dd808f093d 0x33c00d81d303e2 0x15ac1cc83290292) (w 0x43c14884928037 0xd141e98151003b 0x127c2998357080a 0x5240ff815d037e))) (q (q (w 0x541cc80270016 0x12a4012832902d6 0x4cc02782fd0036 0xc009807502ea) (w 0x541cc800b0292 0x15ac194816b001e 0x124c02180d48037 0x6c0808103093e)) (q (w 0xca40a4856b0316 0x5b400a8399004e 0x9608d801b8652 0x124c21180eb0acd) (w 0x86c13f8291082e 0x69c1a5832f06d2 0x1140ae845501de 0x72014c4b50336)))) (q (q (q (w 0xd1409f8369079a 0x127c0e4835705c2 0x52400980750052 0xe64005800f0652) (w 0x9c00d8337002a 0x11ec056401d804a 0x12a415a80eb035a 0x4d417383030632)) (q (w 0xa6057800d051a 0x127c037836d01a9 0x4c03a82ef0052 0xcdc00781490006) (w 0x5f4013801b008a 0xe6424381470302 0x740c280ef002a 0x3e194800b004a))) (q (q (w 0x1b406a836d05b5 0x404081849f0926 0xcdc022800f01ca 0x52400a83990036) (w 0x3e03280270652 0x1c18c82670019 0xdaa00ac2c10572 0xc640068263000a)) (q (w 0xb0415c8015000e 0x3c0a4828f0006 0x120425340038652 0x72415840058a4e) (w 0xe64254849f0106 0x3940098595000a 0x15ac00180fb0202 0x3c11e81490002)))))) (q (q (q (q (q (w 0x56a000c0650652 0x148a001c34b00a2 0x1624d84fd05c2 0x148a003c1c70219) (w 0x302007c5250712 0x2441fd40138422 0x3ac240401b826a 0x7400d84a4803b)) (q (w 0x123c27e816d09ba 0x142ba80ff050a 0x47c272800f05a6 0x5d405f401d8a4a) (w 0x3c08f84e5003a 0xc641708116803b 0xb4c160828f09fa 0xa1c08d40258a46))) (q (q (w 0x7740b940278172 0x1ec2194029839e 0x3c4216812302fe 0x2ec0098249043e) (w 0xf442aa841f000e 0x12940758137079a 0xa1424783fb004e 0x4d42ba80ff04fe)) (q (w 0x114275851705a6 0x13f416f82d700ea 0x7419a8523000a 0x47c272802509ee) (w 0x1641aa4013801e 0x87c08a80cb0102 0x674119819507f2 0x73c1cb81dd0722)))) (q (q (q (w 0x155424280070176 0x145c09b83cd0796 0x1d427b804509d6 0xe041c782df05ae) (w 0x14c0518176806f 0x3ac24783850312 0x12941468349006e 0xc0418180bf0a4a)) (q (w 0x148c288801305d6 0x74002810109fa 0x3c08f84e5004a 0x5c106811c8027) (w 0xafc10d80bd048a 0x4b40ae834b0352 0xf44057841f028e 0x137409b80a1096a))) (q (q (w 0x9c25280df01d6 0x3fc1fd827f091e 0x1d402281350aea 0x13dc27e82ef0a4a) (w 0x21c03440178016 0xfac0a08111037a 0x484075813707a2 0x62419780ef091e)) (q (w 0x5140be8185028e 0xd641b484dd0566 0x10641a480df0632 0xc0c05f84a5051a) (w 0xbbc292801705fa 0x40427e80750026 0x13dc00e8045000a 0x47c16984e5004a))))) (q (q (q (q (w 0x1372002c00b001e 0x7a408d401382da 0xb2c2ce401781ee 0x1024098401d891e) (w 0x961e683cb08d6 0xb0415d82bd0019 0x10e005812c806f 0x51a027c00b0285)) (q (w 0x2c07740518016 0x2e005815c80b3 0x43c247829102a1 0x141c78393068a) (w 0x120c20283d30392 0x148c0c58035077e 0xd6292800f09ca 0x6e18182850035))) (q (q (w 0x254027835b0015 0x6c2ba801106ce 0xd424d830302d6 0x4600784e509ee) (w 0x11ac01d806b020d 0x102c012803f0aaa 0x129417a808303b6 0x13ac00285250022)) (q (w 0x13dc27e80750316 0x19c03083848023 0x44009401b805e 0xe3c179401189ca) (w 0x148c26e818b0a4a 0x40424d834509fa 0xa3c0b5856d002a 0x5b400784e50022)))) (q (q (q (w 0x9608d801189ca 0x5840ee82f900ad 0x2cc025804d019a 0x32400380bb0726) (w 0x155423e83db018e 0x2941e683cb07b2 0xbe1c781c900da 0x10c00681630225)) (q (w 0x3840aa81b9059e 0x7a400b831500ba 0x129414881890606 0x1e407280e7091e) (w 0xf3419e8137021e 0x1406181c9027e 0x9400784e50a46 0x4427b84fd00ea))) (q (q (w 0xfec1778032801b 0x26c01380f501c6 0x44012830303d2 0x1394006849b0202) (w 0xd2c18f4017801e 0x9e08081ff00b2 0x144402a81250051 0x9ac1778253085a)) (q (w 0x1440c080af07f6 0x145c09a802702fa 0x2fa013c29509d6 0x11fc088802707e6) (w 0x2ec14f81bf06ea 0x1554235813f000e 0xf3c1068211041e 0x3ac00e842f079a))))))) (q (q (q (q (q (q (w 0x114291800500c6 0x13dc27e8075004a 0x1394006849b0022 0x7600b84a5001e) (w 0x11fc02c81110005 0xa7c0df837501fa 0x1d42aa846b027e 0x1c1a983f88007)) (q (w 0x10ec1c083bf072e 0x9ac17780b10a22 0xe3c2758517000a 0xd24029801a804f) (w 0x6e0c482910202 0xe5c02c834f036d 0x14440df838101fa 0x3fc04a82ef004e))) (q (q (w 0x34c068801b017e 0x122419e81370102 0xa440c48003079a 0x141c7801d091e) (w 0x9400784e50a46 0x4427b84fd00ea 0x5c252800d0936 0x10401740038a4a)) (q (w 0x40c01b848f00f2 0x141b580150692 0x39c14784eb0a2e 0xc2c252802d031e) (w 0x3c27285230022 0x1624d85250006 0xc00281010255 0xf32001c00f09ca)))) (q (q (q (w 0x1627e8137027e 0x3a2001c11f0005 0xa441b4400d80da 0x14cc0b581e4801f) (w 0x10142a580470b32 0x13640a5809d081a 0x139428b84eb09ba 0xc281809300ea)) (q (w 0xb7417885248023 0xc281809300ea 0xa7c112852c802b 0xf2c235853503a2) (w 0x152c0b6833d079a 0xa4c00880150a16 0x139428184fd00ea 0x4600184f7019e))) (q (q (w 0x14405b80db0061 0x5607981e90312 0x5b200bc13502c9 0xc6c1768105048e) (w 0x10dc29a841f0232 0x139428b80490862 0x22c26e807f0112 0x6e00185030526)) (q (w 0x11741df814f064d 0x1dc09f843b06e6 0x1d40e482e102be 0xc6200ec0930526) (w 0x126c04a80170132 0x8ec0b68335003a 0x88400d850b0a96 0x145c275851109ea))))) (q (q (q (q (w 0x22403c84f7019e 0x4404584dd03d2 0xb0c27e84e50a06 0x62400740178006) (w 0x141a280ed091e 0x1d40e482e10046 0x140c27e80930526 0x5400540058006)) (q (w 0x55c28580050936 0x5c0b68525096a 0x22c26e81e909fa 0xc281801100f2) (w 0x27c27e400589ca 0x3e001850309ba 0xffc189853503bd 0x6fc1368533012a))) (q (q (w 0x5ac04581ff0016 0x13f40c582390936 0x4629180030a06 0x13f400881d302dd) (w 0x1374281851709d6 0x152c08d800309b2 0x1394288800f0a16 0x13a008c005019e)) (q (w 0xd641fd800b003e 0x46c0b58367040e 0x13f411c849b0012 0x148c007850b051e) (w 0x140c26e818b0022 0x3e00284e50006 0x13f428181570a49 0xac24740118006)))) (q (q (q (w 0xd141ea856d0312 0x148c0af80230876 0x5e00185030526 0x2c145826d07f5) (w 0x840ea83cc8037 0x5403c80190152 0x7ec24780b70082 0x2400d818900a2)) (q (w 0x5b414780170936 0x13f4149807503d2 0x2a004c0030a06 0x152c00440158512) (w 0x1400780110a16 0x1492002c4e5019e 0x5b427240098592 0x724006400f89ba))) (q (q (w 0x1400484a4801b 0x13dc00185030442 0x2627285110026 0x84c0a681710169) (w 0xe5c04683d708ca 0x123401f82550536 0x103c1e583dd0776 0xbd410e81d9081a)) (q (w 0x214164800d03b6 0x74400982f7071e 0x140c00483210a4a 0x148c00284a50006) (w 0x46c004c4f709ca 0x13dc03984fc801b 0x1425280850012 0x4628880030a06)))))) (q (q (q (q (w 0x72416382f70a49 0x1294042806d01ce 0x148c0018503000a 0x12d40d3800a8027) (w 0x214297821b065e 0x114272813d0a16 0x4400684f70012 0x149417b80130936)) (q (w 0xc2818005094a 0xda41a580588013 0x123c148800b802a 0x14252800901d6) (w 0x34272813d0a16 0x26009849b0022 0x3ac17b80ab09f9 0x624247852503a2))) (q (q (w 0x140c00284a50012 0x1492004c4e50006 0x1425284fd039a 0x3600780030a06) (w 0xe5c1c881dd06c5 0xf400380bb039e 0xeec1ea83bf0916 0x166c16f82d7088a)) (q (w 0x2141c782f701b2 0x149403a82930072 0x144427a800d09fa 0xc281851709d6) (w 0x1e2918005094a 0x1b407381c9058d 0x624005400d810a 0x2ac26e80eb091e)))) (q (w 0x3424d84fd039a 0x1c29281d105ee 0x142528009051e 0x142c29180030a06) (w 0x408f84e5027a 0xca 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2508504 : (runProg 5 (evenMask 217) (s2508504,get4 s2508504 0) p2508504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h12 h44 h64 h92 h114 h116 h120 h122 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2508504 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u37 (R u1 Z1666 1) 37),Z3564,(R u1 Z3 1)⟩,⟨(R u12 Z517 12),Z2042,Z3876,(R u12 Z517 12)⟩,⟨Z819,Z2413,(R (R Z4123 u106 106) u127 127),Z819⟩,⟨(R u120 Z1217 120),(R u57 Z3010 57),(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨(R u65 Z66 65),Z1773,Z3658,(R u65 Z66 65)⟩,⟨(R u12 Z566 12),(R (R Z2141 u44 44) u58 58),Z3963,(R u12 Z566 12)⟩,⟨Z936,Z2594,(R Z4161 u127 127),Z936⟩,⟨(R Z1364 u28 28),(R u64 Z3271 64),(R Z1364 u28 28),(R Z1364 u28 28)⟩⟩,⟨⟨(R u12 Z158 12),Z1822,Z3721,(R u12 Z158 12)⟩,⟨Z660,Z2254,(R Z4016 u127 127),Z660⟩,⟨(R Z1010 u28 28),(R u37 (R u21 Z2720 21) 37),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1507,Z3340,Z1507,Z1507⟩⟩,⟨⟨(R Z352 u69 69),(R u101 Z1932 101),Z3794,(R Z352 u69 69)⟩,⟨Z773,Z2348,(R Z4064 u127 127),Z773⟩,⟨(R u21 Z1081 21),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1577,Z3489,Z1577,Z1577⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u101 (R u65 Z1692 65) 101),Z3572,(R u65 Z21 65)⟩,⟨(R u12 Z521 12),Z2048,Z3882,(R u12 Z521 12)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2439,Z4135,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u120 Z1228 120),(R u57 Z3014 57),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨(R u1 Z92 1),Z1785,Z3665,(R u1 Z92 1)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z2191 u44 44),(R Z3980 u127 127),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨Z956,Z2639,Z956,Z956⟩,⟨(R u92 Z1373 92),(R u64 Z3283 64),(R u92 Z1373 92),(R u92 Z1373 92)⟩⟩,⟨⟨(R Z188 u76 76),(R Z1843 u44 44),Z3747,(R Z188 u76 76)⟩,⟨Z697,(R u37 Z2284 37),Z4028,Z697⟩,⟨(R u21 Z1044 21),(R u120 (R u114 Z2791 114) 120),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1519,Z3399,Z1519,Z1519⟩⟩,⟨⟨Z405,Z1957,Z3830,Z405⟩,⟨Z779,(R (R Z2380 u106 106) u126 126),(R Z4078 u127 127),Z779⟩,⟨Z1129,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z1129,Z1129⟩,⟨Z1585,Z3505,Z1585,Z1585⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1727,Z3598,(R u65 Z27 65)⟩,⟨Z530,(R u120 Z2057 120),(R Z3916 u126 126),Z530⟩,⟨Z883,Z2483,(R Z4151 u124 124),Z883⟩,⟨(R u57 Z1251 57),(R u64 Z3174 64),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z126 65),Z1799,Z3707,(R u65 Z126 65)⟩,⟨Z621,(R Z2195 u44 44),Z3998,Z621⟩,⟨Z971,Z2655,Z971,Z971⟩,⟨(R (R u92 (R (R Z1444 u76 76) u90 90) 92) u124 124),Z3321,(R (R u92 (R (R Z1444 u76 76) u90 90) 92) u124 124),(R (R u92 (R (R Z1444 u76 76) u90 90) 92) u124 124)⟩⟩,⟨⟨Z287,(R Z1869 u116 116),Z3756,Z287⟩,⟨Z730,(R (R Z2325 u105 105) u125 125),(R Z4044 u90 90),Z730⟩,⟨(R u21 Z1057 21),Z2823,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R Z1551 u90 90) u126 126),Z3436,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩⟩,⟨⟨(R u12 Z473 12),(R u37 Z1972 37),Z3859,(R u12 Z473 12)⟩,⟨Z801,Z2388,(R Z4100 u126 126),Z801⟩,⟨(R u21 Z1145 21),(R u57 Z2925 57),(R u21 Z1145 21),(R u21 Z1145 21)⟩,⟨(R Z1605 u127 127),Z3519,(R Z1605 u127 127),(R Z1605 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1760 u106 106),Z3620,(R u1 Z39 1)⟩,⟨Z555,(R u57 Z2076 57),(R Z3950 u106 106),Z555⟩,⟨(R Z908 u50 50),(R Z2487 u128 128),(R Z4157 u124 124),(R Z908 u50 50)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u64 Z3265 64),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u12 Z149 12),Z1811,Z3713,(R u12 Z149 12)⟩,⟨Z648,(R (R Z2217 u105 105) u123 123),(R Z4012 u124 124),Z648⟩,⟨Z989,(R (R Z2670 u50 50) u56 56),Z989,Z989⟩,⟨(R u85 Z1481 85),Z3327,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z318,(R u101 Z1895 101),Z3774,Z318⟩,⟨Z747,Z2336,Z4055,Z747⟩,⟨(R u85 Z1069 85),(R u120 Z2839 120),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1571,Z3452,Z1571,Z1571⟩⟩,⟨⟨Z512,(R u101 Z1998 101),Z3866,Z512⟩,⟨Z812,Z2402,(R Z4112 u126 126),Z812⟩,⟨(R u85 Z1168 85),(R u57 Z3000 57),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u92 Z1638 92),Z3539,(R u92 Z1638 92),(R u92 Z1638 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u37 (R u1 Z1672 1) 37),Z3566,(R u1 Z7 1)⟩,⟨(R u12 Z518 12),(R u120 Z2043 120),Z3879,(R u12 Z518 12)⟩,⟨Z823,Z2415,(R Z4130 u124 124),Z823⟩,⟨(R u120 Z1221 120),(R u57 Z3011 57),(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩,⟨⟨(R u65 Z67 65),Z1774,Z3660,(R u65 Z67 65)⟩,⟨(R u12 Z567 12),(R (R Z2143 u44 44) u58 58),Z3975,(R u12 Z567 12)⟩,⟨Z943,Z2604,(R (R Z4165 u124 124) u126 126),Z943⟩,⟨(R Z1365 u28 28),(R u64 Z3276 64),(R Z1365 u28 28),(R Z1365 u28 28)⟩⟩,⟨⟨(R u12 Z159 12),Z1834,Z3722,(R u12 Z159 12)⟩,⟨Z671,(R (R (R Z2273 u76 76) u106 106) u124 124),(R Z4017 u90 90),Z671⟩,⟨(R Z1013 u28 28),(R u101 (R u85 Z2742 85) 101),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1512,Z3341,Z1512,Z1512⟩⟩,⟨⟨Z353,(R u101 Z1936 101),Z3810,Z353⟩,⟨Z775,Z2353,Z4073,Z775⟩,⟨(R u85 Z1107 85),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1580,Z3495,Z1580,Z1580⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u101 (R u65 Z1698 65) 101),Z3574,(R u65 Z22 65)⟩,⟨(R u12 Z522 12),(R u120 Z2049 120),Z3885,(R u12 Z522 12)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u64 Z2451 64),(R Z4138 u124 124),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u57 Z1239 57),(R u57 Z3015 57),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z104 1),Z1788,Z3666,(R u1 Z104 1)⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R Z2192 u44 44),Z3982,(R (R (R u12 Z590 12) u28 28) u44 44)⟩,⟨Z959,(R (R (R Z2641 u113 113) u116 116) u123 123),Z959,Z959⟩,⟨(R u92 Z1375 92),Z3317,(R u92 Z1375 92),(R u92 Z1375 92)⟩⟩,⟨⟨Z258,(R Z1844 u44 44),Z3749,Z258⟩,⟨Z720,(R u37 Z2287 37),(R Z4031 u124 124),Z720⟩,⟨(R u21 Z1046 21),(R u120 (R u114 Z2792 114) 120),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1524,Z3432,Z1524,Z1524⟩⟩,⟨⟨(R u12 Z463 12),Z1958,Z3833,(R u12 Z463 12)⟩,⟨(R u12 Z782 12),Z2382,(R Z4097 u124 124),(R u12 Z782 12)⟩,⟨(R u21 Z1130 21),(R u57 Z2921 57),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1587,Z3512,Z1587,Z1587⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1735 u50 50),Z3603,(R u65 Z31 65)⟩,⟨Z531,(R u57 Z2067 57),(R Z3917 u127 127),Z531⟩,⟨Z894,(R Z2484 u128 128),(R Z4152 u126 126),Z894⟩,⟨Z1256,(R Z3183 u58 58),Z1256,Z1256⟩⟩,⟨⟨(R u65 Z127 65),Z1800,Z3708,(R u65 Z127 65)⟩,⟨Z622,Z2201,Z4004,Z622⟩,⟨Z980,Z2656,Z980,Z980⟩,⟨(R (R u92 (R (R Z1446 u76 76) u90 90) 92) u124 124),Z3322,(R (R u92 (R (R Z1446 u76 76) u90 90) 92) u124 124),(R (R u92 (R (R Z1446 u76 76) u90 90) 92) u124 124)⟩⟩,⟨⟨Z288,(R u37 Z1885 37),Z3762,Z288⟩,⟨Z731,Z2329,(R (R Z4047 u90 90) u124 124),Z731⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2824,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1553,Z3437,Z1553,Z1553⟩⟩,⟨⟨(R u12 Z474 12),(R u101 Z1987 101),Z3861,(R u12 Z474 12)⟩,⟨Z806,Z2395,(R Z4101 u127 127),Z806⟩,⟨Z1154,(R u57 Z2927 57),Z1154,Z1154⟩,⟨Z1606,Z3521,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1765,Z3632,(R u1 Z45 1)⟩,⟨Z557,(R u57 Z2080 57),(R Z3958 u124 124),Z557⟩,⟨(R u114 Z922 114),(R Z2511 u50 50),(R Z4158 u126 126),(R u114 Z922 114)⟩,⟨Z1341,(R u64 Z3267 64),Z1341,Z1341⟩⟩,⟨⟨(R u12 Z150 12),Z1814,Z3715,(R u12 Z150 12)⟩,⟨Z650,(R Z2218 u105 105),(R Z4013 u126 126),Z650⟩,⟨Z993,(R u37 (R u21 Z2710 21) 37),Z993,Z993⟩,⟨(R u85 Z1487 85),Z3328,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z319,(R u101 (R Z1904 u69 69) 101),Z3784,Z319⟩,⟨Z749,Z2340,Z4059,Z749⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2842 120),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1572,Z3460,Z1572,Z1572⟩⟩,⟨⟨(R u12 Z513 12),(R u101 Z1999 101),Z3868,(R u12 Z513 12)⟩,⟨Z813,Z2406,(R Z4113 u127 127),Z813⟩,⟨(R u85 Z1171 85),(R u57 Z3001 57),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u92 Z1643 92),Z3559,(R u92 Z1643 92),(R u92 Z1643 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 (R u1 Z1677 1) 37),Z3569,(R (R u1 Z18 1) u5 5)⟩,⟨(R u12 Z519 12),(R u120 Z2045 120),Z3880,(R u12 Z519 12)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2417,(R Z4131 u126 126),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u120 Z1223 120),(R u57 Z3012 57),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨(R u65 Z68 65),Z1782,Z3661,(R u65 Z68 65)⟩,⟨(R (R u12 Z586 12) u28 28),Z2170,(R Z3978 u124 124),(R (R u12 Z586 12) u28 28)⟩,⟨Z946,Z2615,(R (R Z4166 u124 124) u127 127),Z946⟩,⟨(R Z1366 u28 28),(R u64 Z3277 64),(R Z1366 u28 28),(R Z1366 u28 28)⟩⟩,⟨⟨(R u12 Z161 12),(R Z1840 u44 44),Z3724,(R u12 Z161 12)⟩,⟨Z687,Z2276,Z4020,Z687⟩,⟨(R Z1014 u28 28),Z2753,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1517,Z3345,Z1517,Z1517⟩⟩,⟨⟨Z376,(R u101 Z1938 101),Z3821,Z376⟩,⟨Z777,Z2359,(R Z4076 u124 124),Z777⟩,⟨(R u85 Z1108 85),(R (R u120 Z2909 120) u128 128),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1582,Z3498,Z1582,Z1582⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1712,Z3578,(R u65 Z23 65)⟩,⟨Z525,(R u120 Z2051 120),Z3886,Z525⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2457 u44 44),(R Z4139 u126 126),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u57 Z1242 57),(R (R (R Z3076 u28 28) u44 44) u58 58),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z113,Z1796,Z3668,Z113⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R Z2193 u44 44),Z3992,(R (R (R u12 Z591 12) u28 28) u44 44)⟩,⟨Z962,(R (R (R Z2642 u113 113) u116 116) u123 123),Z962,Z962⟩,⟨(R (R Z1393 u89 89) u123 123),Z3318,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z262,(R Z1865 u116 116),Z3752,Z262⟩,⟨Z721,(R u101 Z2304 101),(R Z4032 u126 126),Z721⟩,⟨(R u21 Z1050 21),(R u120 Z2795 120),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1529,Z3433,Z1529,Z1529⟩⟩,⟨⟨(R u12 Z471 12),(R u37 Z1960 37),Z3854,(R u12 Z471 12)⟩,⟨(R u12 Z788 12),Z2383,(R Z4098 u124 124),(R u12 Z788 12)⟩,⟨(R u21 Z1140 21),(R u57 Z2922 57),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1591,Z3515,Z1591,Z1591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u114 Z1750 114),Z3608,(R u65 Z32 65)⟩,⟨Z550,(R u57 Z2070 57),Z3942,Z550⟩,⟨Z897,(R Z2485 u128 128),(R Z4153 u127 127),Z897⟩,⟨(R (R Z1311 u28 28) u58 58),(R u64 Z3221 64),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z130 65),Z1801,Z3710,(R u65 Z130 65)⟩,⟨(R Z643 u5 5),Z2203,Z4008,(R Z643 u5 5)⟩,⟨Z982,Z2657,Z982,Z982⟩,⟨Z1447,Z3323,Z1447,Z1447⟩⟩,⟨⟨Z305,(R u37 (R Z1888 u5 5) 37),Z3763,Z305⟩,⟨Z734,Z2330,(R (R Z4048 u90 90) u126 126),Z734⟩,⟨(R u85 Z1060 85),(R Z2829 u56 56),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1565,Z3439,Z1565,Z1565⟩⟩,⟨⟨(R u12 Z475 12),(R u101 Z1988 101),Z3863,(R u12 Z475 12)⟩,⟨Z807,Z2399,(R Z4102 u127 127),Z807⟩,⟨(R u85 Z1156 85),(R u57 Z2928 57),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u92 Z1633 92),Z3522,(R u92 Z1633 92),(R u92 Z1633 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1770,Z3649,(R u65 Z64 65)⟩,⟨Z558,(R (R Z2138 u44 44) u58 58),(R Z3959 u126 126),Z558⟩,⟨(R u114 Z928 114),(R u122 (R u114 Z2584 114) 122),(R Z4159 u126 126),(R u114 Z928 114)⟩,⟨(R Z1362 u28 28),(R u64 Z3268 64),(R Z1362 u28 28),(R Z1362 u28 28)⟩⟩,⟨⟨(R u12 Z155 12),Z1818,Z3716,(R u12 Z155 12)⟩,⟨Z651,(R (R Z2219 u105 105) u123 123),(R Z4014 u126 126),Z651⟩,⟨Z999,(R u37 (R u21 Z2716 21) 37),Z999,Z999⟩,⟨(R (R Z1496 u89 89) u125 125),Z3331,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z335,(R u37 Z1906 37),Z3786,Z335⟩,⟨Z750,Z2341,(R Z4062 u124 124),Z750⟩,⟨(R u21 Z1077 21),(R Z2858 u127 127),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1573,Z3465,Z1573,Z1573⟩⟩,⟨⟨(R u12 Z515 12),(R u101 Z2000 101),Z3874,(R u12 Z515 12)⟩,⟨Z817,Z2409,(R (R Z4121 u106 106) u124 124),Z817⟩,⟨Z1182,(R u57 Z3002 57),Z1182,Z1182⟩,⟨(R u92 Z1649 92),Z3560,(R u92 Z1649 92),(R u92 Z1649 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u37 (R u1 Z1678 1) 37),Z3570,(R u65 Z19 65)⟩,⟨(R u12 Z520 12),Z2046,Z3881,(R u12 Z520 12)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2435,(R Z4132 u127 127),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u120 Z1226 120),(R u57 Z3013 57),(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨(R u1 Z91 1),Z1783,Z3663,(R u1 Z91 1)⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z2188,(R Z3979 u126 126),(R (R (R u12 Z588 12) u28 28) u44 44)⟩,⟨Z954,Z2618,(R (R Z4167 u126 126) u127 127),Z954⟩,⟨(R u92 Z1372 92),(R u64 Z3280 64),(R u92 Z1372 92),(R u92 Z1372 92)⟩⟩,⟨⟨Z186,(R Z1842 u44 44),Z3746,Z186⟩,⟨Z694,(R u37 Z2278 37),Z4025,Z694⟩,⟨(R Z1015 u28 28),(R (R Z2776 u50 50) u56 56),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1518,Z3372,Z1518,Z1518⟩⟩,⟨⟨Z403,(R u101 Z1939 101),Z3823,Z403⟩,⟨(R u12 Z778 12),Z2370,(R Z4077 u126 126),(R u12 Z778 12)⟩,⟨Z1128,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z1128,Z1128⟩,⟨Z1584,Z3500,Z1584,Z1584⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1723,Z3579,(R u65 Z26 65)⟩,⟨Z528,(R u120 Z2054 120),(R Z3915 u124 124),Z528⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2482 u128 128),(R Z4140 u127 127),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u57 Z1245 57),(R u57 Z3106 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z115 65),Z1797,Z3670,(R u65 Z115 65)⟩,⟨Z619,(R Z2194 u44 44),(R Z3996 u106 106),Z619⟩,⟨Z969,(R (R (R Z2644 u113 113) u116 116) u123 123),Z969,Z969⟩,⟨(R u92 Z1425 92),Z3319,(R u92 Z1425 92),(R u92 Z1425 92)⟩⟩,⟨⟨(R Z272 u5 5),(R Z1867 u116 116),Z3754,(R Z272 u5 5)⟩,⟨Z724,(R u101 Z2311 101),(R Z4033 u127 127),Z724⟩,⟨(R u21 Z1052 21),Z2806,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z1540,Z3434,Z1540,Z1540⟩⟩,⟨⟨(R u12 Z472 12),(R u37 Z1969 37),Z3858,(R u12 Z472 12)⟩,⟨(R u12 Z794 12),Z2387,(R Z4099 u126 126),(R u12 Z794 12)⟩,⟨(R u21 Z1141 21),(R u57 Z2924 57),(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨Z1596,Z3517,Z1596,Z1596⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u114 Z1757 114),Z3610,(R (R u65 Z34 65) u69 69)⟩,⟨Z554,(R u57 Z2074 57),(R Z3944 u90 90),Z554⟩,⟨(R Z906 u50 50),(R Z2486 u128 128),(R Z4156 u124 124),(R Z906 u50 50)⟩,⟨(R (R Z1312 u28 28) u58 58),Z3237,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z141,Z1808,Z3712,Z141⟩,⟨Z647,Z2214,(R Z4011 u124 124),Z647⟩,⟨Z985,Z2667,Z985,Z985⟩,⟨(R u21 Z1449 21),Z3325,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z308,(R u101 Z1889 101),Z3773,Z308⟩,⟨Z743,Z2335,(R (R Z4049 u90 90) u127 127),Z743⟩,⟨(R u85 Z1066 85),(R u120 Z2838 120),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1566,Z3445,Z1566,Z1566⟩⟩,⟨⟨Z478,(R u101 Z1997 101),Z3864,Z478⟩,⟨Z811,Z2401,(R Z4111 u124 124),Z811⟩,⟨(R u85 Z1167 85),(R (R u57 Z2929 57) u58 58),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u92 Z1637 92),Z3524,(R u92 Z1637 92),(R u92 Z1637 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1771,Z3656,(R u65 Z65 65)⟩,⟨(R Z560 u76 76),(R (R Z2140 u44 44) u58 58),(R Z3960 u127 127),(R Z560 u76 76)⟩,⟨(R Z930 u90 90),(R (R u114 (R Z2590 u113 113) 114) u116 116),(R Z4160 u127 127),(R Z930 u90 90)⟩,⟨(R Z1363 u28 28),(R u64 Z3270 64),(R Z1363 u28 28),(R Z1363 u28 28)⟩⟩,⟨⟨(R u12 Z156 12),Z1819,Z3718,(R u12 Z156 12)⟩,⟨Z654,(R (R Z2222 u105 105) u123 123),(R Z4015 u127 127),Z654⟩,⟨Z1005,(R u37 (R u21 Z2719 21) 37),Z1005,Z1005⟩,⟨Z1500,Z3339,Z1500,Z1500⟩⟩,⟨⟨(R Z349 u69 69),(R u37 Z1910 37),Z3793,(R Z349 u69 69)⟩,⟨Z771,Z2346,(R Z4063 u126 126),Z771⟩,⟨(R u21 Z1078 21),(R u120 Z2889 120),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1574,Z3470,Z1574,Z1574⟩⟩,⟨⟨(R u12 Z516 12),Z2011,Z3875,(R u12 Z516 12)⟩,⟨Z818,Z2412,(R (R Z4122 u106 106) u126 126),Z818⟩,⟨Z1188,(R u57 Z3003 57),Z1188,Z1188⟩,⟨(R Z1656 u128 128),Z3563,(R Z1656 u128 128),(R Z1656 u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2508504 ok2508504)

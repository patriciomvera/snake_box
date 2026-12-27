import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2695509 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13423050780) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449600047) (lf 132505178546321) (lf 679987)) (node (node (lf 87420906365063) (lf 123157382692916) (lf 87420906365063) (lf 87420906365063)) (lf 12282388647) (lf 136904298930391) (lf 8255168575)) (node (node (lf 1261056276323024904) (lf 16913072252) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 106115691307167) (lf 15101321377) (lf 3162411)) (node (lf 1351717) (lf 119310502109321) (lf 876643) (lf 3424613))) (node (node (node (lf 9463472261) (lf 13087522846) (lf 9463472261) (lf 9463472261)) (lf 4362477613) (lf 1744981) (lf 8121131061)) (node (node (lf 7674638256168252850312) (lf 126456051843126) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8254890043) (lf 16846151899) (lf 8389533761)) (node (node (lf 6936696433977169445004) (lf 136353804124246) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 680003) (lf 130307497681061) (lf 3408183)) (node (lf 6912532487) (lf 1794243) (lf 132507057823917) (lf 3482023))) (node (node (node (lf 4765048839) (lf 12886237248) (lf 4765048839) (lf 4765048839)) (lf 1080961229026328720) (lf 103367511432038939215151174) (lf 7986798647)) (node (node (lf 117110136283283) (lf 131954281152576) (lf 117110136283283) (lf 117110136283283)) (lf 68723570810925) (lf 16980287693) (lf 3457285)) (node (node (lf 53328528793629) (lf 15772467302) (lf 53328528793629) (lf 53328528793629)) (lf 125907571875973) (lf 135805726941383) (lf 3342663)) (node (lf 1333122667527847944) (lf 1695823) (lf 132507191861423) (lf 3539325))) (node (node (node (lf 79174032212100) (lf 1925155) (lf 79174032212100) (lf 79174032212100)) (lf 1387141674136125476) (lf 9076798002144061472918) (lf 1007707)) (node (node (lf 5838659591) (lf 1597547) (lf 5838659591) (lf 5838659591)) (lf 139100905906333) (lf 6376054815) (lf 3473689)) (node (lf 123705863954577) (lf 118210990497927) (lf 8121098345) (lf 3408215)) (node (lf 7315234829) (lf 8781650092566125265038) (lf 1085498367919587536) (lf 13422952464)))) (node (node (node (node (lf 1597573) (lf 125354795368476) (lf 1597573) (lf 1597573)) (lf 11879702671) (lf 5839167571) (lf 2023635)) (node (node (lf 113811198713999) (lf 15772057652) (lf 113811198713999) (lf 113811198713999)) (lf 12282290327) (lf 136903762026697) (lf 1024113)) (node (node (lf 32437673631771) (lf 126458065109076) (lf 32437673631771) (lf 32437673631771)) (lf 11806208975238779502624) (lf 1013431976446263456) (lf 3326251)) (node (lf 6778429477) (lf 8560262138234951729288) (lf 1925347) (lf 3359079))) (node (node (node (lf 10000375941) (lf 123155906297886) (lf 10000375941) (lf 10000375941)) (lf 7583834161) (lf 12544308436063486623812) (lf 7852564565)) (node (node (lf 3422740499) (lf 136351656640566) (lf 3422740499) (lf 3422740499)) (lf 16845889723) (lf 15101288661) (lf 8120967233)) (node (node (lf 86441664369572614550798358) (lf 15033262176) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1728707) (lf 1044961022799544484) (lf 3522871)) (node (lf 127005875364007) (lf 7315529805) (lf 139104127590605) (lf 3252619))) (node (node (node (lf 10134610055) (lf 1638435) (lf 10134610055) (lf 10134610055)) (lf 3557187603) (lf 103367511432038939215052822) (lf 16712130743)) (node (node (lf 810733704834072708) (lf 1638595) (lf 810733704834072708) (lf 810733704834072708)) (lf 106115557187741) (lf 1008926177527169180) (lf 3244301)) (node (node (lf 53328528793617) (lf 16107044971) (lf 53328528793617) (lf 53328528793617)) (lf 7822338331541218279556) (lf 8781695141208057757862) (lf 3293515)) (node (lf 1433773) (lf 7449731143) (lf 1076488969238724782) (lf 3441023))) (node (node (node (lf 42333143965709) (lf 16107462768) (lf 42333143965709) (lf 42333143965709)) (lf 1387172460931489828) (lf 66526426882133) (lf 16846119099)) (node (node (lf 47832446984199) (lf 16644595832) (lf 47832446984199) (lf 47832446984199)) (lf 4362592311) (lf 123710025162959) (lf 3440925)) (node (lf 123708011454609) (lf 127007486173319) (lf 136905372803303) (lf 3178841)) (node (lf 15906250925) (lf 123709085573321) (lf 1085498367650955440) (lf 125353990062096)))) (node (node (node (node (lf 1335443) (lf 136349911810076) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 6107586579) (lf 2056371)) (node (node (lf 783713206245908614) (lf 105565330604086) (lf 783713206245908614) (lf 783713206245908614)) (lf 16711688375) (lf 1117012018962530504) (lf 991329)) (node (node (lf 120407194820755) (lf 136353669906516) (lf 120407194820755) (lf 120407194820755)) (lf 12953559217) (lf 15504023779) (lf 3277107)) (node (lf 810742502000967812) (lf 745549) (lf 62129722662989) (lf 3506535))) (node (node (node (lf 13221666949) (lf 131951999451166) (lf 13221666949) (lf 13221666949)) (lf 132504104607919) (lf 14564368581) (lf 991351)) (node (node (lf 10403094675) (lf 13423345728) (lf 10403094675) (lf 10403094675)) (lf 1548349) (lf 14698586269) (lf 3195139)) (node (node (lf 8191075032088930599054) (lf 138553498501216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 55531042021381) (lf 108203214782563847118798918) (lf 3547567)) (node (lf 3288653861) (lf 14027432133) (lf 9298226494919463764140) (lf 3473785))) (node (node (node (lf 13356032135) (lf 14362001443) (lf 13356032135) (lf 13356032135)) (lf 12282405043) (lf 119311441649815) (lf 2039929)) (node (node (lf 1237015) (lf 14362894422) (lf 1237015) (lf 1237015)) (lf 106115557138605) (lf 6510338139) (lf 3457297)) (node (node (lf 53328528777233) (lf 16912449643) (lf 53328528777233) (lf 53328528777233)) (lf 56630687948871) (lf 62129454243941) (lf 3342673)) (node (lf 1532079) (lf 14966989007) (lf 7584210993) (lf 86871082516496))) (node (node (node (lf 112711552868493) (lf 16912769148) (lf 112711552868493) (lf 112711552868493)) (lf 1499191) (lf 6510288981) (lf 16980599021)) (node (node (lf 118208171532423) (lf 14362935382) (lf 118208171532423) (lf 118208171532423)) (lf 34638307647519) (lf 122609976598687) (lf 3490079)) (node (lf 303139) (lf 8486466157489704943750) (lf 132506789388489) (lf 3408225)) (node (lf 12684992653) (lf 123709085573265) (lf 958547) (lf 138548129792016)))) (node (node (node (node (lf 4630585349) (lf 98966650126366) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 14698602707) (lf 1126035161941164210)) (node (node (lf 97317584773257) (lf 116560447045686) (lf 97317584773257) (lf 97317584773257)) (lf 16644571318) (lf 1794259) (lf 794689)) (node (node (lf 1279055281669775386) (lf 126458199326806) (lf 1279055281669775386) (lf 1279055281669775386)) (lf 869299194305052832) (lf 107598678076773038304280644) (lf 3473717)) (node (lf 3691372583) (lf 1679555) (lf 110016382146554406048989228) (lf 3309933))) (node (node (node (lf 4764803079) (lf 12080930868) (lf 4764803079) (lf 4764803079)) (lf 132503030833297) (lf 48934106488855) (lf 974951)) (node (node (lf 14161240211) (lf 125357211287616) (lf 14161240211) (lf 14161240211)) (lf 35738221977629) (lf 15101239453) (lf 3293443)) (node (node (lf 8191210140077751713934) (lf 131956697071716) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 125907840344261) (lf 108203214782563297027211302) (lf 3342661)) (node (lf 7046832137) (lf 15906480325) (lf 7449927727) (lf 3219847))) (node (node (node (lf 73733) (lf 15301640227) (lf 73733) (lf 73733)) (lf 12282388627) (lf 9076798002144061571270) (lf 2056315)) (node (node (lf 2080563207) (lf 15302418532) (lf 2080563207) (lf 2080563207)) (lf 139101174472877) (lf 6510338079) (lf 3277079)) (node (node (lf 87046201075363972919820304) (lf 138555109113976) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 118211393167559) (lf 7584161895) (lf 3473749)) (node (lf 3288703013) (lf 13893165199) (lf 132507192107185) (lf 100065222246416))) (node (node (node (lf 25840603766799) (lf 13087703092) (lf 25840603766799) (lf 25840603766799)) (lf 11437512784544503578646) (lf 123709622509781) (lf 139105000063164)) (node (node (lf 5972877321) (lf 1638507) (lf 5972877321) (lf 5972877321)) (lf 106115691405495) (lf 1843297) (lf 3408169)) (node (lf 1351843) (lf 114912455614601) (lf 1080992019110461640) (lf 3539297)) (node (lf 3288719399) (lf 123709085556881) (lf 1007699) (lf 100066027552796))))) (node (node (node (node (node (lf 1106053) (lf 116558702215196) (lf 1106053) (lf 1106053)) (lf 7449468943) (lf 132506252353681) (lf 111830139851395718072385586)) (node (node (lf 113809185431687) (lf 125356405981236) (lf 113809185431687) (lf 113809185431687)) (lf 12282388631) (lf 136903762043081) (lf 7449862207)) (node (node (lf 153937533730824) (lf 117661971955796) (lf 153937533730824) (lf 153937533730824)) (lf 105015911309471) (lf 15101272273) (lf 3195179)) (node (lf 3557138469) (lf 8560262142083443769540) (lf 1007723) (lf 3457381))) (node (node (node (lf 10000343173) (lf 13423067166) (lf 10000343173) (lf 10000343173)) (lf 3288702993) (lf 12544308436063486623812) (lf 8389566565)) (node (node (lf 7674638256168252833928) (lf 12214689846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8254906427) (lf 14967070875) (lf 8389402689)) (node (node (lf 1302559) (lf 138552827412566) (lf 1302559) (lf 1302559)) (lf 811075) (lf 130307766132933) (lf 3424567)) (node (lf 56628540203047) (lf 1053962173398220994) (lf 139104396091597) (lf 3359091))) (node (node (node (lf 10134560903) (lf 1597475) (lf 10134560903) (lf 10134560903)) (lf 1466419) (lf 103366625961301253300994070) (lf 7986667575)) (node (node (lf 99516339626117) (lf 136352327729216) (lf 99516339626117) (lf 99516339626117)) (lf 68723570810909) (lf 14295867549) (lf 3514795)) (node (node (lf 2214846481) (lf 131956831289446) (lf 2214846481) (lf 2214846481)) (lf 125908377247941) (lf 131407143297191) (lf 3162443)) (node (lf 1333122667527831560) (lf 5436465223) (lf 131407143362735) (lf 3359103))) (node (node (node (lf 15944059559941) (lf 1335403) (lf 15944059559941) (lf 15944059559941)) (lf 11363716799950764785700) (lf 9076798001593970114710) (lf 8255135803)) (node (node (lf 5838921751) (lf 16107044931) (lf 5838921751) (lf 5838921751)) (lf 9298010295745849426076) (lf 6375989279) (lf 3490073)) (node (lf 123708011454623) (lf 127007083520135) (lf 132506789404901) (lf 3473751)) (node (lf 90673421238059478307602444) (lf 1712209) (lf 1085498367919587504) (lf 116557896908816)))) (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (lf 16040468655) (lf 6107603027) (lf 2023603)) (node (node (lf 96217938911367) (lf 131953475846196) (lf 96217938911367) (lf 96217938911367)) (lf 9076653868811560468630) (lf 136904298930377) (lf 1024097)) (node (node (lf 50029859676187) (lf 14227955796) (lf 50029859676187) (lf 50029859676187)) (lf 12953575613) (lf 1859683) (lf 3391789)) (node (lf 6778298373) (lf 8560262142083443769480) (lf 2056427) (lf 3408231))) (node (node (node (lf 11074117765) (lf 125354929586206) (lf 11074117765) (lf 11074117765)) (lf 7583703057) (lf 1531287650685304900) (lf 7852564533)) (node (node (lf 5570224147) (lf 138550679928886) (lf 5570224147) (lf 5570224147)) (lf 12550824091) (lf 16980386011) (lf 7584096321)) (node (node (lf 86441664369572614550765582) (lf 15772418144) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1859779) (lf 1062975421309026468) (lf 3350935)) (node (lf 127005875298439) (lf 5436448781) (lf 139104127590573) (lf 3375481))) (node (node (node (lf 11208351879) (lf 1638563) (lf 11208351879) (lf 11208351879)) (lf 3959873587) (lf 103367511432038389123694614) (lf 16577781975)) (node (node (lf 954848892909928580) (lf 14227767363) (lf 954848892909928580) (lf 954848892909928580)) (lf 139101174472891) (lf 1135030266031079580) (lf 3326221)) (node (node (lf 2214830097) (lf 16108052592) (lf 2214830097) (lf 2214830097)) (lf 8412634141899923931268) (lf 9076843046387410583718) (lf 3342667)) (node (lf 1417379) (lf 5302181903) (lf 1974385) (lf 3506559))) (node (node (node (lf 9887797121270329483268) (lf 16643981347) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12685058213) (lf 5973401685) (lf 1135045110511911098)) (node (node (lf 84023517546408279781031942) (lf 16912449603) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4362592303) (lf 123710025162911) (lf 3490077)) (node (lf 864779649745649808) (lf 127008023044231) (lf 132506789404873) (lf 3391835)) (node (lf 12684992677) (lf 132505178595529) (lf 1085497268139327664) (lf 15771762704)))) (node (node (node (node (lf 1597587) (lf 138548935098396) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 14430150867) (lf 1859795)) (node (node (lf 927828394321764486) (lf 12214362166) (lf 927828394321764486) (lf 927828394321764486)) (lf 16711688373) (lf 1794139) (lf 991297)) (node (node (lf 981871590655615122) (lf 138552693194836) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953559201) (lf 8634112179769926238370) (lf 3375413)) (node (lf 1026919682631049378) (lf 745551) (lf 62129722662957) (lf 3539303))) (node (node (node (lf 13221798021) (lf 136350046027806) (lf 13221798021) (lf 13221798021)) (lf 132503030849681) (lf 14295802005) (lf 8121147495)) (node (node (lf 10403111059) (lf 116561118134336) (lf 10403111059) (lf 10403111059)) (lf 33539064504349) (lf 16980336797) (lf 3227907)) (node (node (lf 8191210140627843104918) (lf 126459138850916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11953868503918561476612) (lf 108203214782563847118798886) (lf 3178821)) (node (lf 2617548809) (lf 1712333) (lf 1957999) (lf 3506553))) (node (node (node (lf 1122313) (lf 14362632278) (lf 1122313) (lf 1122313)) (lf 12550840499) (lf 135804250415255) (lf 13872496543863466164312)) (node (node (lf 2080563219) (lf 15033172035) (lf 2080563219) (lf 2080563219)) (lf 106115557138589) (lf 6510338135) (lf 3358995)) (node (node (lf 4362346513) (lf 16913358972) (lf 4362346513) (lf 4362346513)) (lf 56630687883271) (lf 66527500755045) (lf 3375445)) (node (lf 1925295) (lf 16040730831) (lf 7584194609) (lf 9663963152))) (node (node (node (lf 918828891648401540) (lf 100067638165556) (lf 918828891648401540) (lf 918828891648401540)) (lf 34638307680295) (lf 8120901717) (lf 139105067180221)) (node (node (lf 118209782210711) (lf 15034024032) (lf 118209782210711) (lf 118209782210711)) (lf 4228309039) (lf 1008928926708973774) (lf 3211553)) (node (lf 319523) (lf 114912455614661) (lf 136904835899593) (lf 3440993)) (node (lf 15906349229) (lf 132505178595473) (lf 958515) (lf 86871887822876)))) (node (node (node (node (lf 4630618117) (lf 100066161770526) (lf 4630618117) (lf 4630618117)) (lf 4362477615) (lf 14430134419) (lf 8389599349)) (node (node (lf 7674566190327676371080) (lf 117659958689846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16644571316) (lf 2056411) (lf 8389599329)) (node (node (lf 1279055281669775372) (lf 14362173526) (lf 1279055281669775372) (lf 1279055281669775372)) (lf 1597507) (lf 107598678076773038304280612) (lf 3506485)) (node (lf 6912598055) (lf 1794253) (lf 110016824881924623630434348) (lf 3342701))) (node (node (node (lf 4764852231) (lf 12214255651) (lf 4764852231) (lf 4764852231)) (lf 132504104607889) (lf 52232641470535) (lf 974935)) (node (node (lf 7748434236364146507923) (lf 126456722931776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723839311925) (lf 16980385997) (lf 3326211)) (node (node (lf 1318945) (lf 136354743648356) (lf 1318945) (lf 1318945)) (lf 112713432342661) (lf 131407277777063) (lf 3162439)) (node (lf 1333091880531165192) (lf 13758931085) (lf 110620845065368920025317422) (lf 3391869))) (node (node (node (lf 139273) (lf 15302156388) (lf 139273) (lf 139273)) (lf 6863008549520194945170) (lf 8191327264458147414166) (lf 1024123)) (node (node (lf 3691241495) (lf 15435874371) (lf 3691241495) (lf 3691241495)) (lf 139101174472861) (lf 6376087639) (lf 3375385)) (node (lf 88521357631633) (lf 127007486189767) (lf 8121032807) (lf 3490133)) (node (lf 7315267629) (lf 16040845519) (lf 132507192074417) (lf 105562780467216))) (node (node (node (lf 43433863667727) (lf 13423247412) (lf 43433863667727) (lf 43433863667727)) (lf 11437512780695877238806) (lf 119311441764553) (lf 909407)) (node (node (lf 153933775552520) (lf 1925320) (lf 153933775552520) (lf 153933775552520)) (lf 106115691405471) (lf 12986944728738332016672) (lf 3457321)) (node (lf 1368227) (lf 128107668906183) (lf 1117020816129425608) (lf 3342691)) (node (lf 4228259887) (lf 132505178579089) (lf 1007667) (lf 105563585773596))))) (node (node (node (node (node (lf 1204357) (lf 117658213859356) (lf 1204357) (lf 1204357)) (lf 91277957943850287122137102) (lf 8265082710607389065360) (lf 2056439)) (node (node (lf 96217938927759) (lf 126455917625396) (lf 96217938927759) (lf 96217938927759)) (lf 12819292327) (lf 123709622493385) (lf 14093861976347205419070)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 105015642808479) (lf 15101272225) (lf 3244331)) (node (lf 6778363941) (lf 7969930299079227113608) (lf 1941739) (lf 3506533))) (node (node (node (lf 11074084997) (lf 116558836432926) (lf 11074084997) (lf 11074084997)) (lf 7583703085) (lf 1531272257522516036) (lf 8389566549)) (node (node (lf 1204243) (lf 15772074038) (lf 1204243) (lf 1204243)) (lf 12819341499) (lf 14698569883) (lf 8121098337)) (node (node (lf 52231030448159) (lf 125359358771296) (lf 52231030448159) (lf 52231030448159)) (lf 1614019) (lf 1062977070778040516) (lf 3473719)) (node (lf 56628540137479) (lf 1679437) (lf 139104396091565) (lf 3391859))) (node (node (node (lf 11208302727) (lf 1335363) (lf 11208302727) (lf 11208302727)) (lf 3691421747) (lf 103367511432038939215151126) (lf 16712130791)) (node (node (lf 117110136348821) (lf 138551351017536) (lf 117110136348821) (lf 117110136348821)) (lf 68723570745373) (lf 16980287645) (lf 3547567)) (node (node (lf 4362346527) (lf 136354877866086) (lf 4362346527) (lf 4362346527)) (lf 125907840311429) (lf 9076870068535266394310) (lf 3195211)) (node (lf 876603) (lf 7449747535) (lf 1080995317913796782) (lf 3383707))) (node (node (node (lf 24740152582149) (lf 1925283) (lf 24740152582149) (lf 24740152582149)) (lf 1387172460931489842) (lf 1777753) (lf 16980599003)) (node (node (lf 47832446984211) (lf 16107724912) (lf 47832446984211) (lf 47832446984211)) (lf 1564735) (lf 123710025195735) (lf 3522841)) (node (lf 106113677893777) (lf 127008023109831) (lf 136904835916005) (lf 3490135)) (node (lf 11879686309) (lf 53331750395921) (lf 8892402629997261095088) (lf 117657408552976)))) (node (node (node (node (lf 1335431) (lf 10469859356) (lf 1335431) (lf 1335431)) (lf 12819226791) (lf 5704933395) (lf 2056419)) (node (node (lf 113810124955783) (lf 136351522422836) (lf 113810124955783) (lf 113810124955783)) (lf 12953510069) (lf 1008925627905638600) (lf 1024065)) (node (node (lf 87421711769747) (lf 15772319828) (lf 87421711769747) (lf 87421711769747)) (lf 12953575601) (lf 6913040483) (lf 3408175)) (node (lf 125906229502117) (lf 8560262142083443753096) (lf 1941613) (lf 3424615))) (node (node (node (lf 13221601413) (lf 126454441230366) (lf 13221601413) (lf 13221601413)) (lf 91882494649641645491191824) (lf 1531287650886656068) (lf 7852433461)) (node (node (lf 10109185075051814371347) (lf 12885450816) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 16845856923) (lf 15101288605) (lf 3162371)) (node (node (lf 88521357582479) (lf 131956428636256) (lf 88521357582479) (lf 88521357582479)) (lf 1613893) (lf 1062977070777794724) (lf 3506497)) (node (lf 819750800901554310) (lf 7315497029) (lf 8855504637150434525356) (lf 3408249))) (node (node (node (lf 11208417415) (lf 14227767331) (lf 11208417415) (lf 11208417415)) (lf 3691405331) (lf 119311441748167) (lf 16577781943)) (node (node (lf 954862087519248530) (lf 14228676692) (lf 954862087519248530) (lf 954862087519248530)) (lf 139100906021045) (lf 1135026967093543068) (lf 3211535)) (node (node (lf 4362346525) (lf 16643981419) (lf 4362346525) (lf 4362346525)) (lf 8412670172895966150788) (lf 9076870068535266164902) (lf 3178833)) (node (lf 1532077) (lf 7449862223) (lf 7584211053) (lf 3539327))) (node (node (node (lf 86321394720901) (lf 16644333688) (lf 86321394720901) (lf 86321394720901)) (lf 12148056213) (lf 6510288983) (lf 2072701)) (node (node (lf 118208171532435) (lf 16913031292) (lf 118208171532435) (lf 118208171532435)) (lf 4362592287) (lf 123710025097375) (lf 3522845)) (node (lf 1008894837821505680) (lf 7896134315035445444742) (lf 136904835915977) (lf 3318163)) (node (lf 11611185293) (lf 114912858284177) (lf 974965) (lf 131951059927056)))) (node (node (node (node (lf 873787397950718084) (lf 10603487262) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452239) (lf 14698586323) (lf 1859763)) (node (node (lf 927837190414786694) (lf 13087719478) (lf 927837190414786694) (lf 927837190414786694)) (lf 12886393012) (lf 12765696389844703002650) (lf 925793)) (node (node (lf 981886983818403986) (lf 123159664394326) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557105825) (lf 1876069) (lf 3391797)) (node (lf 1026915284114751620) (lf 12175328519692063703106) (lf 68726792429645) (lf 3178861))) (node (node (node (lf 7231862348606289805445) (lf 138549069316126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106114751766673) (lf 972894631594852500) (lf 8121147479)) (node (node (lf 14161207443) (lf 117660629778496) (lf 14161207443) (lf 14161207443)) (lf 68723570860085) (lf 15101239501) (lf 3252619)) (node (node (lf 8191210140627843104910) (lf 15301697636) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 11953940561512599404548) (lf 108203214755541699262988326) (lf 3227973)) (node (lf 7046750245) (lf 15906513101) (lf 7584211047) (lf 3539321))) (node (node (node (lf 73735) (lf 15033172003) (lf 73735) (lf 73735)) (lf 12148170899) (lf 118211661586583) (lf 16712130777)) (node (node (lf 3691175955) (lf 15033983072) (lf 3691175955) (lf 3691175955)) (lf 139101174472885) (lf 53332690001951) (lf 3391763)) (node (node (lf 6509830161) (lf 136355548954736) (lf 6509830161) (lf 6509830161)) (lf 12027664488512300269574) (lf 7047274597) (lf 3391829)) (node (lf 1053944579064430754) (lf 14966972615) (lf 132507192107241) (lf 10939924496))) (node (node (node (lf 918828892453707908) (lf 105565196386356) (lf 918828892453707908) (lf 918828892453707908)) (lf 11437260579116744491030) (lf 8120967257) (lf 16980598973)) (node (node (lf 118209782145159) (lf 15302459492) (lf 118209782145159) (lf 118209782145159)) (lf 4228309023) (lf 1008928926708908190) (lf 3227943)) (node (lf 417827) (lf 119310502125765) (lf 136905372803273) (lf 3490145)) (node (lf 8707709976289488437388) (lf 123709085556937) (lf 974931) (lf 10940022812)))) (node (node (node (node (lf 4630814725) (lf 105563719991326) (lf 4630814725) (lf 4630814725)) (lf 3288719377) (lf 14698569875) (lf 8121131109)) (node (node (lf 7674638247921714299016) (lf 123157516910646) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228358203) (lf 1794203) (lf 8389599297)) (node (node (lf 10805813403) (lf 15772336214) (lf 10805813403) (lf 10805813403)) (lf 565315) (lf 107598678058756990325784612) (lf 3522869)) (node (lf 3691307015) (lf 1695939) (lf 139104396091621) (lf 3211631))) (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (lf 864788446912544912) (lf 65427317907527) (lf 974903)) (node (node (lf 99516339626131) (lf 12885778496) (lf 99516339626131) (lf 99516339626131)) (lf 35738221912093) (lf 15101173917) (lf 3350935)) (node (node (lf 2214846493) (lf 138553766936676) (lf 2214846493) (lf 2214846493)) (lf 125908377215173) (lf 128108608413863) (lf 3211591)) (node (lf 1333122667527847972) (lf 1941709) (lf 132507192058063) (lf 3416479))) (node (node (node (lf 110510650499207) (lf 15435874339) (lf 110510650499207) (lf 110510650499207)) (lf 1482805) (lf 9076798002144061571222) (lf 8389615707)) (node (node (lf 5838725143) (lf 15436636262) (lf 5838725143) (lf 5838725143)) (lf 139100905971885) (lf 6376087583) (lf 3408153)) (node (lf 106113677910173) (lf 113812943986823) (lf 7584161893) (lf 3539285)) (node (lf 4094009381) (lf 14966972559) (lf 132507057856689) (lf 9664225296))) (node (node (node (lf 9961593105863934074886) (lf 116560312827956) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11437512784544503480342) (lf 136903762043093) (lf 909375)) (node (node (lf 153937533730838) (lf 16107765872) (lf 153937533730838) (lf 153937533730838)) (lf 106115691372719) (lf 15101321433) (lf 3506473)) (node (lf 1466531) (lf 128106595147913) (lf 893035) (lf 3375461)) (node (lf 7449485359) (lf 132506252353737) (lf 811091) (lf 10469531676))))) (node (node (node (node (node (lf 1335429) (lf 123155772080156) (lf 1335429) (lf 1335429)) (lf 11879702695) (lf 1728595) (lf 2023651)) (node (node (lf 113810124972175) (lf 12080472116) (lf 113810124972175) (lf 113810124972175)) (lf 12819292311) (lf 136904298930389) (lf 1024121)) (node (node (lf 17044376608787) (lf 125358553464916) (lf 17044376608787) (lf 17044376608787)) (lf 1581121) (lf 15101206689) (lf 3309867)) (node (lf 3557072901) (lf 8560226109437932765320) (lf 1958123) (lf 3539301))) (node (node (node (lf 13221568645) (lf 117658348077086) (lf 13221568645) (lf 13221568645)) (lf 4362477585) (lf 1531287650886656082) (lf 8389566517)) (node (node (lf 1812127763) (lf 131953610063926) (lf 1812127763) (lf 1812127763)) (lf 16845873339) (lf 16846119067) (lf 8121098305)) (node (node (lf 34636696870935) (lf 126458870415456) (lf 34636696870935) (lf 34636696870935)) (lf 1630403) (lf 1062977070778040484) (lf 3506487)) (node (lf 88859811120685952352403462) (lf 5436448837) (lf 132507057627309) (lf 3539315))) (node (node (node (lf 13355786375) (lf 1597603) (lf 13355786375) (lf 13355786375)) (lf 3959857203) (lf 103367511405016791359471638) (lf 16712130775)) (node (node (lf 117110136283269) (lf 1638467) (lf 117110136283269) (lf 117110136283269)) (lf 106115557187765) (lf 16980222109) (lf 3383707)) (node (node (lf 6509830175) (lf 138553901154406) (lf 6509830175) (lf 6509830175)) (lf 125908377182341) (lf 9076870068535266394278) (lf 3244363)) (node (lf 10994736881380318609442) (lf 6375989319) (lf 1080995317913600174) (lf 3408255))) (node (node (node (lf 24740957921293) (lf 16107044899) (lf 24740957921293) (lf 24740957921293)) (lf 1387172460461703204) (lf 53332287348821) (lf 16980598971)) (node (node (lf 47832447049751) (lf 16643981379) (lf 47832447049751) (lf 47832447049751)) (lf 35738356211743) (lf 123710025195679) (lf 3391773)) (node (lf 123708011454621) (lf 118211393151111) (lf 128108608659657) (lf 3539287)) (node (lf 11879686285) (lf 12396716465226540220432) (lf 1085498367919390896) (lf 123154966773776)))) (node (node (node (node (lf 1597575) (lf 131951865233436) (lf 1597575) (lf 1597575)) (lf 11745419407) (lf 5839151123) (lf 2056403)) (node (node (lf 113811198828687) (lf 138550545711156) (lf 113811198828687) (lf 113811198828687)) (lf 16711606453) (lf 1117015867454570708) (lf 991345)) (node (node (lf 102815008792731) (lf 131955623329876) (lf 102815008792731) (lf 102815008792731)) (lf 12953575585) (lf 106993846205060452603936802) (lf 3178801)) (node (lf 125906229436549) (lf 647245) (lf 68727060930661) (lf 3457383))) (node (node (node (lf 11074183301) (lf 10604077086) (lf 11074183301) (lf 11074183301)) (lf 106114751783057) (lf 14564368595) (lf 2023543)) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (lf 9224227824150620029082) (lf 16980336853) (lf 3187075)) (node (node (lf 7010483411371519295630) (lf 136354475212896) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 55531042086981) (lf 1892455) (lf 3522881)) (node (lf 1035923583015338118) (lf 5167947789) (lf 9298240007368015970476) (lf 3449251))) (node (node (node (lf 13355901063) (lf 14228414548) (lf 13355901063) (lf 13355901063)) (lf 92484965266054652776169490) (lf 122610110881991) (lf 16577650871)) (node (node (lf 954862087519248516) (lf 14362001475) (lf 954862087519248516) (lf 954862087519248516)) (lf 139100906021021) (lf 1826911) (lf 3326223)) (node (node (lf 6509830173) (lf 16644923512) (lf 6509830173) (lf 6509830173)) (lf 1630279) (lf 1908841) (lf 3244369)) (node (lf 1925293) (lf 14027448519) (lf 62129856946225) (lf 85771570872336))) (node (node (node (lf 95118293082253) (lf 16912449571) (lf 95118293082253) (lf 95118293082253)) (lf 846776247694688404) (lf 8120901719) (lf 14020088513050675347516)) (node (node (lf 118209782145171) (lf 14228717652) (lf 118209782145171) (lf 118209782145171)) (lf 4228341815) (lf 122610245099679) (lf 3359007)) (node (lf 1335331) (lf 8486430125394151096454) (lf 136905372803301) (lf 3375457)) (node (lf 15906218149) (lf 132506252353743) (lf 958563) (lf 136349106503696)))) (node (node (node (node (lf 1089541) (lf 10940039198) (lf 1089541) (lf 1089541)) (lf 8781505959783715618958) (lf 14295916691) (lf 1728691)) (node (node (lf 82208726765350394861289480) (lf 13423263798) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 16644489396) (lf 1827035) (lf 925761)) (node (node (lf 1286173) (lf 125358687682646) (lf 1286173) (lf 1286173)) (lf 12953460897) (lf 57731139018789) (lf 3424565)) (node (lf 1368103) (lf 1695949) (lf 68726792429613) (lf 3244397))) (node (node (node (lf 1543577607) (lf 12080021539) (lf 1543577607) (lf 1543577607)) (lf 132504104607917) (lf 1761367) (lf 8121147447)) (node (node (lf 12013756563) (lf 123158187999296) (lf 12013756563) (lf 12013756563)) (lf 35738221977645) (lf 16980386005) (lf 3260675)) (node (node (lf 8191210140627843072142) (lf 15772450916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 117111747322053) (lf 108203214782563847118569510) (lf 3293509)) (node (lf 7046750217) (lf 1679557) (lf 7449927759) (lf 3187075))) (node (node (node (lf 1140924421) (lf 15033720928) (lf 1140924421) (lf 1140924421)) (lf 12550856883) (lf 122609976533143) (lf 136905708339416)) (node (node (lf 5838659603) (lf 15301640259) (lf 5838659603) (lf 5838659603)) (lf 106115557073053) (lf 6510338127) (lf 3490067)) (node (node (lf 6510092321) (lf 138554572243056) (lf 6510092321) (lf 6510092321)) (lf 12027736546106338197510) (lf 66528037642343) (lf 3424597)) (node (lf 1417261) (lf 16040714439) (lf 132507192107217) (lf 98965710602256))) (node (node (node (lf 17043571204103) (lf 12080144436) (lf 17043571204103) (lf 17043571204103)) (lf 11437512784544503578662) (lf 12691900407449987498068) (lf 16980484285)) (node (node (lf 819742003734659206) (lf 15436677222) (lf 819742003734659206) (lf 819742003734659206)) (lf 4228243487) (lf 1004422578034032798) (lf 3375401)) (node (lf 811043) (lf 119311039013063) (lf 1117024664621465828) (lf 3514795)) (node (lf 1433647) (lf 132505178579145) (lf 974899) (lf 98966515908636)))) (node (node (node (node (lf 9592613182895642705925) (lf 10603749406) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 7583703087) (lf 8043744303020015894674) (lf 8121131093)) (node (node (lf 7674638256168252850316) (lf 125356540198966) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094124083) (lf 14967070931) (lf 8389533793)) (node (node (lf 10537312397) (lf 131955757547606) (lf 10537312397) (lf 10537312397)) (lf 581699) (lf 107598678076771388835266596) (lf 3359031)) (node (lf 6912663591) (lf 1794255) (lf 132507057823949) (lf 3285391))) (node (node (node (lf 4764917767) (lf 12885426211) (lf 4764917767) (lf 4764917767)) (lf 1080969475564880044) (lf 52232641372183) (lf 7986798679)) (node (node (lf 117108525670547) (lf 15772155968) (lf 117108525670547) (lf 117108525670547)) (lf 33538661785629) (lf 16980385949) (lf 3416479)) (node (node (lf 18144022470673) (lf 15435915366) (lf 18144022470673) (lf 18144022470673)) (lf 117111478853765) (lf 127008828350631) (lf 3227975)) (node (lf 1333122666856742920) (lf 1679501) (lf 132507192058031) (lf 3441021))) (node (node (node (lf 110510650499205) (lf 15436374118) (lf 110510650499205) (lf 110510650499205)) (lf 33538661834789) (lf 9076770979996205891734) (lf 8389615675)) (node (node (lf 3691175943) (lf 1925187) (lf 3691175943) (lf 3691175943)) (lf 139100905971869) (lf 6376054863) (lf 3424537)) (node (lf 106113677910161) (lf 127008023060679) (lf 8121032805) (lf 3359063)) (node (lf 7315365933) (lf 16040714383) (lf 132507057660081) (lf 13087408144))) (node (node (node (lf 9961593105864873598982) (lf 117659824472116) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 93696104730988573316399126) (lf 123709622509769) (lf 778303)) (node (node (lf 153937533648904) (lf 16644636792) (lf 153937533648904) (lf 153937533648904)) (lf 106115691372703) (lf 15101321425) (lf 3522857)) (node (lf 1859747) (lf 119311039013061) (lf 909419) (lf 3391845)) (node (lf 4228243495) (lf 123709085524113) (lf 811059) (lf 13087506460))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfa4adc4090889 0x17d4221495d8f7a 0x1b1c3af84438892 0x992224c1010db6) (w 0x1d7a4afc2450c5a 0x1f1438f49618f8a 0x9e44b2c6db12c7 0x1eea4b3c24501fa)) (q (w 0x66413b47bb8f7a 0x1ad438281c705e6 0x25a631e80010d66 0x25ae071846b01f9) (w 0xe8c03a80830139 0x25b64b086da8107 0x25be27684e70745 0x25c62fb86010889))) (q (q (w 0x39c4b9c24504f1 0x1f0e3e287c292eb 0x25de08680bd0241 0x116e22d860908c1) (w 0x3ea230c4e906b2 0xcfc21a4979829a 0x9924bec0c712f7 0x95c08a497f8572)) (q (w 0x17e4342411584b2 0x223c2ce88829303 0x58c41a49839116 0x7524c2c931118a) (w 0x21f24c3c2fb0602 0x2626446887b0912 0x262e45884891165 0x1ef4373498d9186)))) (q (q (q (w 0x1d7c3e287528dcf 0x20cc0b188c2931f 0x263c2144991925e 0x187c23484411327) (w 0x1e8c30149958812 0x1ebc38b47a38d8e 0x1e3c3d087628e2f 0x26664b18712932f)) (q (w 0x14924cdc7bd0ea9 0x1ddc3ba499d8b3a 0x267e1af845e8eeb 0x116a3abc7af0ead) (w 0x18d44ca49a186c2 0x268e2a98924932b 0x9da4d2c3fd0715 0x91413349a78e3e))) (q (q (w 0x9a42f982609353 0x9a636186ea84c3 0xe54383876d0e91 0x1a2c4ac46c3838e) (w 0x10942f8842c8dd7 0x71c35e8708884b 0x1c543de87ac885b 0xe241d8838a8e13)) (q (w 0x26b63de87149357 0x23a643688e90029 0x1d6c4d7c7770e35 0x10a44d9c2671363) (w 0x1e0c3d08758936b 0x26e628e8429136f 0x26d23adc7770eb5 0x1f143c449b58c5a))))) (q (q (q (q (w 0x17824dec77d1377 0x1a3c49649bf8b3a 0x270e34788c09383 0x25524e2c59d0bc5) (w 0x1c1c0e349c78d2e 0x272634b88fc8e0f 0x17224e5c693116d 0xee42f049cd87ae)) (q (w 0x125c1db83a2939f 0x524e8c50907aa 0x96a410c8171042 0x5ec14981ad03a2) (w 0x18f4174827c93a7 0x1c5e38b87be93ab 0x195a4ebc7af0f7d 0x119429e89d98c8a))) (q (q (w 0x2776174827693b7 0x1d9a251c4a309e5 0x13ce394844b0d8a 0x18624efc33d0a51) (w 0x8640dd49e18cd2 0x2796269844093c7 0x195a4f3c60104c9 0x1ebc39149e98912)) (q (w 0x27ae3d486b28e47 0x16ba4f6c0010e0a 0x27be292852903de 0xb7616682dd03a9) (w 0xe5400089eb0e8d 0x27c6122826293d7 0x14924f9c63b13c9 0x91413b49f58b52)))) (q (q (q (w 0x7524fcc63d13ef 0x1aea167c2cf05c2 0x95405d42e18d7a 0x108c2fe85188d77) (w 0x1af635f87550efe 0x19aa3bfc2570c31 0x11544e98619094e 0x14409a81370166)) (q (w 0x108c196852488ab 0x1d963bb8764894f 0x6240de49d38e4e 0x27e24fec55d13f7) (w 0x17f421449f985d2 0x2806332861893ff 0xc62501c62d084d 0x10242134a058562))) (q (q (w 0x17a40f485e0940f 0x282e23e86569413 0x16c24bac64312e9 0x243a506c5e11412) (w 0x283e24483770bd2 0x9ea508c2070359 0x9142218a1393a6 0x18ec2698a1581c6)) (q (w 0x2866453888b142f 0x40c372c6c50dc9 0x1d5e3ab87be9437 0x1ace35a86b30001) (w 0x279235ac6c7134d 0x102431d8427131e 0x269e30084268f7f 0x81c18c49e584ce)))))) (q (q (q (q (q (w 0xed42d84a1d841a 0x4ca50fc5e30bd2 0x16c0804a21821e 0x134c26c88269447) (w 0x289e20c89e0944b 0x1bfa514c0d101f9 0x1b1439446ff8d8a 0x1b16362871c8e53)) (q (w 0x71a38ec33111e9 0x1c140e349ed93da 0x28ae2ff82768e0b 0x7523a3c7470729) (w 0x199c3bf42c7858e 0x282410381d5035a 0x1b72516c17b0bd2 0x23f238ac7150f7a))) (q (q (w 0x1a644584a2f8d2a 0x27f611489fc9463 0x99a0adc15b0145 0x18f44ee4a338c5a) (w 0x36c17a896693bb 0x1a6443a49678c7a 0x2de05b825a946b 0x208a51bc14712cd)) (q (w 0x28e609d8147026e 0x9f251dc5ab0a4d 0x208a51ec63d01b6 0x21ec05b89670272) (w 0x186434c88b10526 0x178c2d183a30cca 0x83c10682071472 0x5ec0d6889703a2)))) (q (q (q (w 0xecc1d140b791f6 0x2dc14086190cca 0x113c228844d145a 0xc9c47d88fd0cae) (w 0x150c29e80510c8a 0xd941af89db0a7e 0x55c0a787fa816f 0x2de34a80b68273)) (q (w 0x2226c99b0db9 0x2312228c6af0d5a 0x1abe34c86ad8522 0x20d222ac15f08a9) (w 0x167c2028455146e 0x81c2f185e9143e 0x7240e8820f041a 0x113c14981ad111e))) (q (q (w 0x191435788ab0cae 0x14f4028817b09f2 0xd7c4ed853f0a86 0x1a64462895306ca) (w 0x28f2202c69512ae 0x2dc202444f85ea 0x1d5421340b78d16 0xa4c46244058d7e)) (q (w 0x1abe4b0871288ab 0x190c07189a9088e 0x1bea35fc62d0812 0x1d5637086fb8f42) (w 0x38c4b5896d088d 0x27ca50fc4090c86 0x284c22349f38812 0x190c07182451473))))) (q (q (q (q (w 0x290634c88c4947f 0x290e213844d01f9 0x28ca522c44d084d 0x1862523c17102ea) (w 0x16c3f24a49883a 0x1b7e3d786de9497 0x2842526c257055d 0x17dc13a4a1182f6)) (q (w 0xa4444d427584fa 0x280c43a427d916a 0x206a527c891051e 0x280c4394a5181ba) (w 0x1d4c52782930522 0x10244f9875f0d8e 0x1d7e1a789db04fa 0x28544f9c6951115))) (q (q (w 0x285631e819709a6 0x2854527c695123d 0x1a544604a158526 0x28442f48a1514a7) (w 0xddc34c875f04e2 0x108405b8657091a 0x14427c8645069e 0x2de4ed85430a7a)) (q (w 0xf3c34a85e91181 0x22cc23e848906da 0xdb21bbc051064e 0x1a641bb475f8912) (w 0x195c05b8543040e 0x18621bbc53d0c8a 0x1aac4c5442f885e 0x191429e8657016e)))) (q (q (q (w 0x28b4307842e9317 0x2304244836d079e 0x262c34c88b3117e 0x5ec19381ad0502) (w 0x2dc29f854300a2 0xddc29e86450cae 0xf3c1b64377886e 0xc9c2e585e9141e)) (q (w 0x10bc1a78a18885f 0x240a29fc657086e 0x247a4c5c35f0912 0x1a64459442f885e) (w 0x285623e88f0941f 0x2dc1bb898b11de 0xdde29e86450cae 0x10be32b853f085d))) (q (q (w 0x10ba29fc24504f5 0x10be32b847d0d2a 0x21f450b898b11dd 0xa44508842f1132) (w 0xd3c32b83770526 0x14f402881970c8a 0xdde05b89db0a86 0x22aa217c3470a51)) (q (w 0x1a2c489498b8d16 0x1b1c38f827a93b7 0xddc05b89da8d8f 0x1b8c4d78264816f) (w 0x96430c49af8bda 0x1a2c48049db882e 0x1d7a1bbc37706b6 0xddc19386571416))))))) (q (q (q (q (q (q (w 0x14f40288645016e 0xdde31687be816f 0x1c7c29ec7c50ded 0x1d7e3218a388e3f) (w 0x1efe15682ab0c31 0x1fea50bc20f0129 0x274c2234a198586 0xb1e16882c6945b)) (q (w 0xb4643e846b10fd 0x149a51cc99904c9 0x287a52ac5290772 0x1bfc0de4a57829a) (w 0x296e209843494b3 0x146a52bc46b14ad 0x123252ec2670bfe 0x287a52fc36506b6))) (q (q (w 0x1a244454a1f88d6 0x111c2fe853094c3 0x299604280a094c7 0x299e084810b0d85) (w 0x15da534c68912b1 0x15de1c2838907fa 0x15da535c68912a9 0x14442a5457788fe)) (q (w 0x1e02536c6450aca 0x13a422c478193ae 0x1064272845893af 0x3bc20d845e94df) (w 0x3bc4744a718c9e 0x179c29d85ea94e7 0x29d627089908a77 0x263e4ad898f084d)))) (q (q (q (w 0xb1a53bc05b0fc1 0x75253cc2d512a6 0x111a164c2c905ae 0x171a16bc537132e) (w 0x16e43614a7b87ae 0x14442a34a7d8b6e 0x1a142fd827e94ff 0x1ebc3d087c90e4a)) (q (w 0x9fe299878d0f1e 0x146a3abc7570cdd 0x165c0c2866f0f02 0x15d44a547818c46) (w 0x26dc28c478d91f6 0x1f2608581188f5f 0x21e4444896f1031 0x1e3e3d0878e92df))) (q (q (w 0x1e024dbc4eb0a11 0x13a428442c5858a 0x14f43c4478187de 0x23bc2ba890e8a7b) (w 0x1dc03c89ec8f13 0x4a40958109020e 0x17ec3424077827e 0x2a0634488fc80f3)) (q (w 0x2a0e49184e11069 0x10aa542c6891295 0x1e843c14a879362 0x2a2604282168f07) (w 0x2a2e0cb834f0a95 0xaba546c34f0a69 0x156c47b4a8f821e 0x186c30f89129523))))) (q (q (q (q (w 0x2a562ce86789527 0x2a5e48785b51211 0x248a54cc5b50a65 0x1a1c4894a9b8d0e) (w 0x2a7e3438900953b 0x251a550c6871279 0x1a1c4554aa38d0e 0x15c41fe85e8954b)) (q (w 0xb861708000954f 0x46408d806714cd 0x1a1c4a9413f827e 0x20604080a09553) (w 0x2312555c68d1185 0x14342994aad8d0e 0x2ac634b88a6955f 0x2ace11482270fd9))) (q (q (w 0x1cba55ac2a70c31 0x143429a472f8e62 0x2ae604383e0956f 0x2aee47e822b0fc1) (w 0x222a55ec68710e1 0xce42924abf8d1e 0x1a1c4474ac18b3e 0xb6416581d49587)) (q (w 0x2b1e288852a958b 0xb8e0e481d105c5 0x263a564c5110a89 0x8ac460498f8812) (w 0x255a566c7db1597 0x23f2567c69d0d4e 0x18342954ad18ac2 0x285e0258a1695a7)))) (q (q (q (w 0x19aa12dc17d04b5 0x161c2e4466b8b16 0xdc619383708b93 0xdba2e2c5870b89) (w 0xcac289436f864e 0xdb6193836c8a27 0xd3220fc329083d 0xc941a4434d864a)) (q (w 0xd2e192834a8693 0x6b2230c47f08c1 0x5ec0d741ad82f6 0x171e2c385c6835f) (w 0x16ba2d6c5850b59 0x16142d845af8b0a 0x6560bc81948b63 0x64a0c8c1790321))) (q (q (w 0x161c4e6419382f2 0x282e3238a0a939b 0x166a53dc58714f5 0x15f42cc459b8afa) (w 0x69e0b981a68b33 0xcd2127c175049d 0xc7c1aa4335863a 0xd5e18f835686ab)) (q (w 0x16ea199c31d0665 0x160428745bb8afe 0x2b5631089a88a1f 0x109a4d4c62d1351) (w 0xc944e84ad78c4a 0xb5e31f82d693a3 0x9fa53ec57f14f9 0x3c041427f8c82)))))) (q (q (q (q (q (w 0x25a60b889688107 0x235cc6b90001 0x1adc00046b18d62 0x7e360801e8003) (w 0x2b235bc6d30159 0x1b5c05646c18daa 0x1b4e38081c6815b 0x78a0e3c703038d)) (q (w 0x1c3410241e38e16 0x93e388824e840b 0xe5236ac7430729 0x1d241ca46d78e8a) (w 0xe563a583948e03 0x143a24ac76b0929 0x1e94301450f8ef6 0x180e3d386028e07))) (q (q (w 0x1ada377c7c50ddd 0x1ef436046b78f8a 0x78e3de81e28d83 0x1c0a24ac7bd0929) (w 0x1e8436847038f7a 0x7e3d0801e8da3 0x1bc2371c7770dc5 0x1ddc05646f18eee)) (q (w 0x1bb639886ec815b 0x1b4a385c7b70e75 0x1edc36a46d38f6e 0x1ac63dc86b08dab) (w 0x1b5a0e3c7b9038d 0x1ea437a46d78f72 0x1c363d487348deb 0x2388c7a90e7d)))) (q (q (q (w 0x1db439b40018f3e 0x1ae63b686b88e63 0x1b3a380c76d0e01 0x1cac36546cf8e56) (w 0xe761ce80148d97 0x52194c3290029 0x210c00a4325864a 0x1cd647080148e57)) (q (w 0x5218dc31b0029 0xcac00a4327864e 0xe661cc80148657 0x521d0c3a10029) (w 0x232400a473791b2 0x1cfe46680148e77 0x523a1c8af0029 0x239400a474591da))) (q (q (w 0x1d2e46880148e93 0x523b5c8950029 0x235400a476d91ba 0x1dee43c80148eef) (w 0x523cfc7df0029 0x4c1d140158ffe 0x1e8642383a28027 0xe8a004c0090745)) (q (w 0x21943d0400f801e 0x144e0bf85128747 0x1cd2395c16f0e55 0x211418d473590c6) (w 0xcae0bf832a8637 0x1cda287c1770a1d 0x212c39d473790b6 0x1cfe427873e8e77))))) (q (q (q (q (w 0x1d123a1c8410e85 0x21a43a4474590e2 0x1d2e429874a8e93 0x1db23b5c83d0ed5) (w 0x215c3bb476d90be 0x1dee41c877a8eef 0x523cfc7d50f3d 0x119c1bb40158fea)) (q (w 0x20e001808286ef 0x23d23d0c18914b9 0x91c4f647a58abe 0x98413281870492) (w 0x15c419e838c8f4f 0x940ca47a987fa 0x3c00988e88f6f 0x152a3dcc94f0012))) (q (q (w 0x1ca413c47bd8c9a 0x1f5617a89748f8b 0x241a3efc70904c9 0x1b0a3ffc61f0c3a) (w 0x14742be81db075a 0x16d444248438a36 0x11a44ad48479116 0x187449e48658c6a)) (q (w 0x188444148798c36 0x41c35b48958c3a 0x1e0c28d46b78492 0x11c448848af8e32) (w 0x233639983329193 0x2346206840b13d5 0x2356081844d0849 0x66e0cd81a113d9)))) (q (q (q (w 0x236611a822f03a9 0x210a46ec0d50d65 0x14ca470c5ff0496 0x239628685b5033e) (w 0x2aba476c60f08bd 0x92c4f64a5d833e 0x2b660df82770316 0x2b6e0b981710379)) (q (w 0x2b7620d80ed0175 0x2b7e05e810d04aa 0x1fba570c05d11d1 0x2b8e436894f11b2) (w 0x3ae07580010db1 0xb8236cc0d501f9 0x40c572c05900aa 0x35413c46d98db2))) (q (q (w 0x66421682e10496 0x7040c58185033a 0x93413c4ae78386 0x2b945734ae981aa) (w 0xa344544ae595d2 0x28a609d8a2895cf 0x2bae2b0855d1275 0x16b2069c0d301f9)) (q (w 0x9e22d6c679077a 0x258c21386010bea 0x3f436e86db1336 0x180413c4aed81b6) (w 0x2bc61dd807495df 0x1434579c19f0a69 0x239631e88e495eb 0x1ee257bc3b70f71)))))))) (q (q (q (q (q (q (q (w 0x117457cc4f109de 0x11ec260864f01e6 0x12bc3dc4afb8826 0x130457c845906b2) (w 0x4c3a14afd8826 0x238257fc009001e 0x67413d41b18362 0x1b402f80a291c3)) (q (w 0x17602e808080db 0x62c02c8331003d 0x15406c8100803f 0x5dc28d88588103) (w 0x37c46e40d982e2 0x2c0606d827891bb 0x2bf24d0c0f11341 0x163c28c4afd88f6))) (q (q (w 0xc7419188d711d6 0x1b402e88e89607 0x3b407888e8960b 0x29ce07a8a72960f) (w 0x2c26190831d0845 0x15f436a87950b35 0x8b4369870e9617 0xf9c36a874c845b)) (q (w 0x1c3e1af84588dab 0x76c2cd474d8c96 0x104c23d845c961b 0x2a261828a88961f) (w 0x2c460b98171037d 0x2c4e2ca832f0d79 0x2aba01fc03f0a69 0x40a58ac1fd03f2)))) (q (q (q (w 0x1e0c3d84b1780b2 0x18cc28686530a36 0xcbc4684b198c3a 0x2c6e5848427084a) (w 0xfa1e6c3cd0a61 0x17d4329403f807a 0x2c7e37287b4963b 0x1462590c6530202)) (q (w 0xe441f34b238a1a 0xeac03543918726 0x16944c343938236 0x2c34216879a8757) (w 0xd7c2a243e78afa 0x2ade3198ab6964b 0x652593c0330649 0x2ac2134b298b4a))) (q (q (w 0x4c00787368157 0x1640e14b2b8012 0x11ec4cf4b2d8316 0x6cc13d4b2f8826) (w 0x2cce06387449663 0x1b8459ac6fb0381 0x40c3aa81c2966f 0xb544388a788eab)) (q (w 0x2c9e0bc8b2694f3 0x2bfa59cc0f30515 0xea435e4aff917e 0x8ec3ec46bd874e) (w 0x36c13d4b3b914e 0x194c3c787b0967b 0x16f41b283e0967f 0x2d06278808707e6))))) (q (q (q (q (w 0x16625a1c013064d 0x1d1a5a2c7010f32 0xeac2f54b478e22 0x6a42a343ab8632) (w 0x3c3a54b498b7e 0x247648e80130012 0x193c1b080f508bd 0x2d3620584229697)) (q (w 0x116a5a7c6cd00f9 0x230a5a8cb0715f2 0x29725a9c6910d32 0x14f40e04b558c82) (w 0x2d6634888fe96af 0x1c433c86650f71 0x256418c89870b4a 0x57c11d894f10da))) (q (q (w 0x21c163868b00e3 0x57c05180a1010a 0x16c3f7823b0802 0x25544a7886d00a6) (w 0x244419888d496b7 0x35406f8b0f0d66 0x2d76473886b01a2 0x2b9413c81990361)) (q (w 0x25744b186fb04ea 0x1b6436e86db0dc2 0x21ac3a3839516ba 0x6c631488e7129a) (w 0x6c4572c32f11a9 0x135c33f8afd1222 0x20cc573863d09a2 0x1e4a0d8c4cf09b2)))) (q (q (q (w 0x18f433d8a5d1436 0x8ec0af83189437 0x192c50d894496bf 0x2b9c34589590362) (w 0x127457b41b19242 0x23a406080bb086a 0x116c305835906c2 0x104c4be8b07161e)) (q (w 0x2ee23284711222 0x25c381806511a1 0x9cc2a5807f0a16 0x6140dd8197033a) (w 0x1a0417987070446 0x1fe314863d05de 0x92c3838065003d 0x9e40cc819d0d66))) (q (q (w 0x18f403f827515d2 0xeaa00fc6fb0da2 0x19611d840102be 0x1b6c3708963003d) (w 0x2d7436686d90dba 0x1d1c36b83950e02 0x133c473894d10d6 0x1fbc572835f0c96)) (q (w 0xb5457e891100ca 0x2514325868b12b2 0x2ec0d8854f0aaa 0x134426c883316b6) (w 0x21b42678ae709ae 0x2554490893b129e 0x2d645a986950d22 0x29741e48534803f)))))) (q (q (q (q (q (w 0x67c320850d0aaa 0x93417889ec80ff 0x36c59e82750496 0x6f40ed851a812f) (w 0x2cf404b85f3030a 0x1e2c39486ff12ba 0x104c3a640978f26 0x2ca413741b188f6)) (q (w 0x181430584330cf2 0x1ee41ac8459070a 0x256416a84c1095e 0x104c23d897d0d16) (w 0x16c3f7840100a6 0xcc137427392aa 0x7541a682530062 0xe1c2df85a50b46))) (q (q (w 0x15ac1af85e90bd6 0x14d43a0835485e3 0x1b944dd86d900fe 0x67c28687790ede) (w 0x1af43c585348757 0x143431486d506aa 0xf263a883910e82 0x20cc0af80710145)) (q (w 0x21ac1e0807f012e 0xb5411d88e7129a 0x1c60cf850d12b2 0x1b6436e899b1635) (w 0xeac27d80710792 0xb541788945033e 0x2444314868b12b2 0x21ac436827300e3)))) (q (q (q (w 0x24ec473894f129a 0x248400f8ae70c7a 0x8ec02a805900a6 0x16c3f7840116a6) (w 0x2d6434a869112aa 0x4ac367807c84e7 0x1c9c1aa86f10e82 0x113c03f85350b72)) (q (w 0x14340cf809704fe 0x20cc0d882f5128a 0x11c407c80bb1222 0x239c4a6886b04e6) (w 0x7c573863d1276 0x1a444908b5316b2 0x9ce02d805500b2 0x3dc051812d0139))) (q (q (w 0x14001802d08c6 0xee43dc834d0832 0xe1c2f485eb0b7a 0x2514325835f0362) (w 0x1004139854f0aaa 0x14c02d87ef0476 0x2b9c13889551276 0x1a444908b5316b2)) (q (w 0x259422742738d2a 0x34441983ab8202 0x1ee41ac845b16a2 0x1a2c4ac84c1095e) (w 0x25f40d88945033e 0x1ee21e4c41308f6 0x2bb441946bd8b7a 0x94c15782e5130e))))) (q (q (q (q (w 0x16fc3dc81d5093a 0x16942d186710b7a 0x253c43685eb0bd2 0x176433c46cf85aa) (w 0x7540cb86670a9a 0x86411b82310382 0x1b3c1f184fa8da3 0x1b7c37d86d10ee6)) (q (w 0x15ac1af81030dc2 0xb544a7886d0c96 0xeae06d83aa8da3 0x2ba413a80df15b1) (w 0x6fc2dc867d030a 0x258c4dd86fb14ba 0x21ac08186db0dc2 0x67c31e88e7129a))) (q (q (w 0x256436889450dab 0xf2448886290d16 0x3ea1e4c9551242 0x1b5e39386d18dc6) (w 0x25140cf86d9889e 0x244441981b101b6 0x24841e484710176 0xf8402581ac8177)) (q (w 0x168c2ec87b90a9a 0x94c1578679093a 0x8c40ea830d0cce 0x13ec1f186cf046e) (w 0xb5408186df0ee6 0x11c4314868b12b2 0x192c1af81b11222 0x2ec2a78555128a)))) (q (q (q (w 0x21b4573827104e6 0x2554490893b129e 0x2d645a986950d22 0xd7c1c540bb803e) (w 0x169403a42738ad6 0xf6c1ee85e7013a 0x131457c84af09ea 0x25f434589590982)) (q (w 0x248427c841308f6 0x21b403884010476 0x239c4a7894d10d6 0x2ec573863d1276) (w 0x1640298921003e 0x10045a9823b00aa 0x1a444aa805b0fde 0xbc2038cb590d2a))) (q (q (w 0x11ec345895905aa 0x1c42aa894504e6 0x16c3f7823b0802 0x24ec4a7886d00a6) (w 0x1a544aa8b5316b2 0x1a12038c6911242 0x9e42a685fb0b66 0xeac4b187c3032e)) (q (w 0x40441986db05ea 0x25f422f80d1160e 0x192c31e841308f6 0xfdc3dc409d86be) (w 0x65c1d542f187d6 0x176457c854d1066 0x75433386790b46 0xbc436782370462))))))) (q (q (q (q (q (q (w 0x1a2c4ac82d5092e 0xd7c04e89110c52 0x253c436864b0ad6 0x25142aa86d4813b) (w 0x2b9c49d8071013a 0x2d4c5ac801f0176 0x1a44490869512aa 0x57c1df80a280e3)) (q (w 0x41c358409d95f2 0x1314094873d1022 0x14d44ac86f106aa 0x25c345872700fe) (w 0x27441982f5089e 0x25142aa850d033e 0x1fbc11d840104e6 0x16402a805b01f2))) (q (q (w 0x239c4a6886b00a6 0x11c448884650c7a 0x8ec03040979242 0x9cc1ed80430bd2) (w 0x256425782f109ea 0xd7c22f8b070d16 0x25f427c864b0ad6 0x36c36c409d8826)) (q (w 0x25642608af91066 0x2744a2819f0d16 0x11942388911012e 0x7c05d8ae700e2) (w 0x248449d8b5316b2 0x7e34a869112aa 0x2c12038c9bb1519 0x2b7c11d88ff0802)))) (q (q (q (w 0x204446188330fde 0x53c0ab814702aa 0x24844aa801f0276 0xd2a00fc6950d22) (w 0x199c33c4097876e 0x2ee2d28678813b 0x1aca1a5c1d505ba 0x20604080d3162e)) (q (w 0x2c9a1e4c28f1121 0x1a6444846cf801e 0x1b6639487928dab 0x134626b84d10e8d) (w 0x277235ac6b50ded 0x1c0637b86df92c6 0x14d23a8c4b315fd 0x1434320819f16ae))) (q (q (w 0x1a64529476f8aaa 0x8dc11881d48ee7 0x118c309854a92cb 0x286e34a890e93db) (w 0x2a3634a868b12ad 0x2b6600f82931461 0x2b7e1ac83611685 0x1d22572c64115e5)) (q (w 0x2ba64a58013001e 0x25f257bc0c1064d 0x13c422c4afd8826 0x8440d64b0586b2) (w 0xe2a583c54b0a8a 0x16242894b438802 0xe2c01383828a27 0x2d5e34588c496a3))))) (q (q (q (q (w 0x2b2a5acc34d0705 0x30421a4acb844e 0x2d76068827496b7 0x2d8644886ab114d) (w 0x1dca5b1c6d904e9 0x120c32386570aea 0x19aa56cc01f15b2 0x3d422d4b658936)) (q (w 0x106c194436186c2 0x7c1498ad896cf 0x8cc042809e95b3 0x2b6434c88b496d3) (w 0x7e00f829315b3 0x1ee25b5c3d30b8d 0x11d447f4b6d810e 0x2c2658488ca96df))) (q (q (w 0xb9e06d82e704f1 0x10920d2c1a504f5 0x187c4c74b718662 0x284010807496e7) (w 0xfa42844021813e 0x1d25bbc4ed16eb 0x79c01483bf023e 0xdc2014c09b0142)) (q (w 0xcc0ca411f87aa 0x1e143ad842a83cf 0x2dee2cf85ea96f3 0x1441088543035d) (w 0x1144399833496fb 0x1be03780a2866b 0x2dfe2d0818d0a4d 0x2de2a280b70a8d)))) (q (q (q (w 0x11125c0c5110a4d 0x14442924b8392c2 0x104c22f4b858aca 0x2e2631f895a970f) (w 0x14c25c5c1ab14d9 0x14d25c6c443132e 0x18ec4c74997932e 0x25844dd8a62971f)) (q (w 0x2e4610381ae94c7 0x10a25c9c3fd0bd5 0x154428d47af8f5e 0xff428445518a1a) (w 0x111a5cbc47f172b 0x258c3d54b9981c6 0x2e7628886189737 0x195a5cfc2e904f1))) (q (q (w 0x1a644564ba18ae6 0xc7c2358b989747 0x9925d2c6430642 0x1a1c4754ba79362) (w 0x2eae34888d29753 0x15125d6c6931159 0x192c5924baf86b6 0x4c004831a9763)) (q (w 0x237c1d983ef1767 0x2ede25b88ca976b 0x186e30d861f11d6 0x1e8a5bac4e916e9) (w 0x12dc5d44bb98cb6 0x2ef60f781909777 0x2bca4cfc64b133d 0x10d2579c323063e)))))) (q (q (q (q (q (w 0x2d445ac4bbf867a 0x2f0616c867896b3 0x1d9a5e1c68f11c5 0x1a6446947c58f8a) (w 0xf3c1d98008978b 0x236a5e3c38d0712 0x29643c34bc98ada 0x196431e87a294b3)) (q (w 0x14225e5c3230642 0x1b143c34bcd87e2 0x11741ea845e979f 0x2f4e1228b0097a3) (w 0x27625eac72912e9 0x2a1c1324bd78ada 0x2a1e18e83210c5a 0x1ff25ecc4710849))) (q (q (w 0x1a344754a5794ae 0x2f764cd8b0897b7 0x2f7e32285690cad 0x236c5f0c56513b1) (w 0x1e2c3be8af31606 0x91431387030f46 0xc8c190829310ee 0x2f8e31e88eb0cb6)) (q (w 0xc8418f80e30895 0x2f9e17a8bd297cb 0x26f658189bd15e5 0x2c0e22c804f08b9) (w 0x2f8c5f4c6971159 0x2fae323865697c7 0x195a5f6c6f10e4d 0x10640074bef8906)))) (q (q (q (w 0x26ac22f845b07a2 0x13432384830716 0x120432b49ab808a 0x16742934bf18c8e) (w 0x2fd61a4852897e7 0xc74190862d0851 0x2fe6135852697ef 0xa4c25f8a571159)) (q (w 0x26f252bcbb7063e 0x15d446b88e30c46 0x26f6475854f0ae6 0x21dc236819f147d) (w 0x2e8c190831f0526 0xc7c2368b98947f 0x9925d1c6430642 0x2e925dbc2450c4e))) (q (q (w 0x264e18e83211326 0x2fee302860f1605 0x2fb60948bed04f1 0x9925fec4eb1341) (w 0x187c4c94bff848a 0x11fc24288cf1196 0x264e46384651126 0x2ed25eecbdd0f59)) (q (w 0x10845ee4bb5801e 0x2cfc5794bdd8c3e 0x157c3294af38c6e 0x300631b8652967f) (w 0x1eb44cd8bbb1611 0x157c30d86370ca6 0x1ea44634c039126 0x1b94465810100a6))))) (q (q (q (q (w 0x4ec4c987b517ba 0x19e4333896497bb 0x23ac2ce82d50bd6 0x2f74329854f0d0e) (w 0x22b40b1881f01b6 0x141c60188d70d26 0x224c31b88df108a 0x199c5d44bdd8c36)) (q (w 0x300c54a8ba89807 0x237c4b28231058e 0x3c5d94c03908a 0x17a41de83db1767) (w 0x301624b88df0bd6 0x153c2b18af311b5 0x13fc6018c0495e7 0x13fe449861b15e6))) (q (q (w 0x13fc28483fd118d 0x27227fcbdd1326 0x237c5da4af38b3a 0x2eb25dac3b307de) (w 0x18dc59f44ff89fe 0x233c3c08bb2967f 0x2ed428484cf0882 0x258458484a9096a)) (q (w 0x2cfc3d687ab1336 0xc7c5ee84ff11ae 0x224c31b832111be 0x2eca27fc61b1326) (w 0x11cc465461b91be 0x2f0c27f88df9776 0x187c234865289ff 0x2c2625d834c9327)))) (q (q (q (w 0x2f2c54a855f11ad 0x1d4c4cd87ad0ca6 0x18dc18e83210852 0x232c43b8621048a) (w 0x10a25d6c89309fe 0xac418e8321174e 0x18844498245175a 0x2ea446584ff10ee)) (q (w 0x1394274861a89ff 0x2eec27f8bc2974f 0x2ea61ad838289ff 0x2a1a5d6c7030e41) (w 0x12f447587fd0586 0x13cc3ea47fd8976 0x237c27f44f381ce 0x12d43fe88ca89ff))) (q (q (w 0x231a3eac893048a 0x1a8447147fd8aea 0x195c14988ad0ffa 0x25845d288cf0c8e) (w 0x23ac312842b0ea6 0x21dc25a84bb1196 0x224c18e83210faa 0x231a3eac4ff11ce)) (q (w 0x2e7a46fc8db0ada 0x67c29c4a87848a 0x18bc32288db0b6a 0x239a29cc323063e) (w 0x224a5cfc4ff13b2 0x13fc47386570a72 0x2e96071827a8a73 0x14e43c98729033e))))))))) (q (q (q (q (q (q (q (q (w 0x233c4498641048a 0x13fc47386570c8e 0x2fa229ccb9f11b6 0x14e45cfc8770526) (w 0x233a29cc4ff11ce 0x207c0718163136e 0x22b44fb827b05ea 0x1ca41228697033e)) (q (w 0x153c2da85310f26 0x224c320831f0a72 0x13fc4738b9f0646 0x13fc473853911be) (w 0x13ce279881e8a63 0x133c190831f09ce 0x186c27684f28a73 0x133c190831f0a72))) (q (q (w 0x2752279cba7119e 0x38c5f287670e52 0x21dc14988ad033e 0x133c5d388cf09e6) (w 0x295c5ed44f38c82 0x22b43fe8bf1119e 0x36c36b45398526 0x1f7440f805b167a)) (q (w 0xa540cf816902c6 0x21dc122813b0c82 0x13cc28485391126 0x14c44718bdf11b6) (w 0x224c27f88e70faa 0x14c60f985ae89e7 0x1c3a29cc9bd1791 0x190c46d88cf0832)))) (q (q (q (w 0xfa4463470f8c82 0x1c3c29c47d58c36 0x1f543368657118e 0x224c27f88e709e6) (w 0x238c2ac8be28a73 0x191446d88c707fa 0x13cc27f88e71126 0x1f5229cc5390cda)) (q (w 0x14e447584f30956 0x14642e688e28a73 0x195c46b854f0ffa 0x236c3428645173a) (w 0x67c12185f30bf6 0x25743e5827504f2 0x1d9c3b087650e52 0x207c07382f50896))) (q (q (w 0x190c24f84a109ce 0x2e9c1e888cf0c36 0xc8418f8539099e 0x239c4498323063a) (w 0x13cc1d984f309fe 0x127c24588c6893f 0x234a24fc4ff11ce 0x152a250c49f0d2a)) (q (w 0xd7c3238b071356 0x195a279c5110ada 0x128447184ff8aea 0x236a28cc4830c8e) (w 0x224c32b8a3f0c8a 0x233c2ba849f11a6 0x128625088e30a32 0x21da29cc49f1789))))) (q (q (q (q (w 0x122414988cb17ee 0x11b429c88ad0942 0x234c5d187611336 0x224c28c88cf093e) (w 0x127c5d544a1918e 0xe0a24fc4a111ce 0xfac2b884a1867a 0x106422e451986b2)) (q (w 0x186e10585c88a73 0x1c3e2948bbd0a49 0xff41c647d58c26 0x1ff63d686528fbb) (w 0x13d240fc64f0515 0x25743fe4893892e 0x235e02f83848ffb 0x255446186a112b1))) (q (q (w 0x2d441dc834c91b7 0x25c413d48df8706 0x24009873e9357 0x2d9a4dec90d001e) (w 0x192c22d845d06d6 0xf5c023837093ab 0xd3251fc383071a 0x2cba52bc0310866)) (q (w 0x19343bf4b2f8c96 0x2d9e24386568eff 0xcc5cfc3b70691 0x2e9e2928ba38a4e) (w 0x7ac5d5c0330321 0x2ed62938bb38a4a 0x9e21f6c3ed1571 0x3a2f6c5f30bda)))) (q (q (q (w 0x194a55cc3e907ea 0x25c413c4bbb8c42 0x258c0718643177b 0x245744bc392c2) (w 0x4f407e4ae99296 0x3a607488e0978b 0x20ea1e1c3c306ad 0x2f2614788e18c7a)) (q (w 0x8a44ee871f15b5 0x5cc2a7857510ce 0x2d0c3e9471f82ea 0x89c029834f10ce) (w 0x2b6c0df853511ca 0x155439286fb0f1e 0x195c322885d13ba 0x5d40b98bc90e3e))) (q (q (w 0xa4c41f817702e2 0x256a4eec28f1076 0x1c9c3b28b4389a6 0x214432180e304f6) (w 0x12242418855109a 0x20ec4ee84650916 0x27760ba8173051e 0x2f2607e8b1f0ca5)) (q (w 0x14ca5e5c69910a9 0x1a1c4354bdb8a7a 0x2bf623d8afc97bb 0x21aa5f1c69110d5) (w 0x194a5f2c28f0d26 0x1a4442a4be98c62 0x3016343886e9807 0x29fa58fcb1f0205)))))) (q (q (q (q (q (w 0x16c0814a7f8352 0x2f94146883e980f 0x30263c7853297cb 0x15d44334c0b8e4a) (w 0x14cc2da8c0d9092 0x303e2a7817702e6 0x5cc3298b9b04f5 0x4c3954c1182ea)) (q (w 0x2172609c009001e 0x116c1a7835f0a6a 0x214440a847f09d6 0x34407180db1376) (w 0x187c3298c110f56 0x5cc25b884d08e6 0x2f9441d863702ee 0x304625b884c902b))) (q (q (w 0x219a40ac8151091 0x2e4a60ac59d0ac2 0x7542b088670462 0x18343338527031a) (w 0x21840b78c150cf2 0x153c349883f05aa 0x21620b7c8151092 0x5be40a816f0abe)) (q (w 0x20560b7829310d5 0x217460ac55910cd 0x21643028645152a 0x212424589dd0cae) (w 0x305e0b7886b0a9e 0x149c42e859d1829 0x195c42c86070c8a 0x305c135848b13ba)))) (q (q (q (w 0x21240b7886b0a9e 0x5cc38081be93bb 0x20fc4ee817102ea 0x1c065f2883b102a) (w 0x2744428813b143d 0xe344268647069e 0xffc25b86570716 0x16c42487d30916)) (q (w 0x20ec430870100a6 0x1c060b7886b17ca 0x21ac149871f107d 0x2f9441d870102de) (w 0x1b8c07e416f9092 0x38c380c27b0e4e 0x55c0ba817308da 0x21743208293107e))) (q (q (w 0x2f9441d816f10aa 0x1f4e3238bee8e3f 0x1c7e424871f10a2 0x212240ac18d1475) (w 0x195c4eec8510906 0x213251dc71f0c8a 0x1d9442484891686 0x190c071827b0e4e)) (q (w 0x191432b84651476 0x20ec0ba81730e3e 0x1c7e0b7885517ca 0x21242b68c0f10b9) (w 0x38c13d87250f1e 0x190c38f817502e6 0x219a51dcbe51076 0x20fc56c856f0d56))))) (q (q (q (q (w 0x215438f8a3b0526 0x5bc60146ab82de 0x2efa0b7c6ab10d6 0x1112355c41308f6) (w 0x1444592471f8be2 0x23865f288e09477 0x1b7e0ba81730dbd 0x2b6656d82291819)) (q (w 0x195c2a786df0dee 0x191c5f2883b0902 0x215236fc293107e 0xa4c41f86df0d46) (w 0xd2236fc16f10de 0x10243814b258772 0x2d0e0bb81750c4a 0x21644ef826d177d))) (q (q (w 0x21225f7c5551092 0x2c441a78053134a 0x1a5c4338bef0a6a 0x181c304864510ba) (w 0x2d0c426848716ce 0x5bc43781770cb6 0x1bec3908293107e 0x38c13d87250f1e)) (q (w 0x20ec47086df10a2 0x26960ba817317ca 0x269456cc54f15b1 0x38c13d87250df6) (w 0x5d40b98293107e 0x21444708be51076 0x1a6441f46df8dbe 0x1b7c42a829311c3)))) (q (q (q (w 0xdd61ba85288dbf 0x1b7c435816f1809 0x1b7e0a5810282df 0x26962a383d706d9) (w 0x5bc41b862704cd 0x2c464d6817102ea 0x21225a1c29117b9 0x219c5b38be58aea)) (q (w 0x192435186a110aa 0x2d0c41f869d10d6 0x2e9441d4b43909a 0x1c840ba81731686) (w 0xed42924b119622 0x5d40b98ba4876b 0x5c44d489991687 0x291a5d2c16f106e))) (q (q (w 0x2fbe0b788370e26 0x2fba602c48b0cad 0x189c0bb81751772 0x2c440b788370812) (w 0x5bc50188369623 0x2ee643584690812 0x2fbe0b78a47106d 0x2ee65dc875d0d8a)) (q (w 0x3036389896313f1 0x2e9441d829111c1 0x122c42448e19772 0xa4441f8ad90cae) (w 0x215452387190df6 0x2e9441d864911c2 0x23860b788371772 0x291e588886f1822))))))) (q (q (q (q (q (q (w 0x134c22285f104cd 0x5bc41b817102ea 0x1c9c4d6876508da 0x20ec5a180e30e42) (w 0x2b6652388550522 0x2b6441f8a471795 0x2b662188b84948f 0x238442684b71805)) (q (w 0x291c4358b1110de 0x291e3268a7e91c3 0x238253fc9b1084d 0x27764ee88e18c76) (w 0x191c4ee8be50cad 0x195a588c8e110a2 0x2384428864713ba 0x21642b988489687))) (q (q (w 0x5d450582670c56 0x20dc470885102e2 0x173c52e4ba582de 0x217431585510c82) (w 0x15cc2b6883b10b2 0x20dc0b88a0b0522 0x20fc470885102de 0x212458888670452)) (q (w 0x1bec38989bb15b6 0x29765d287190f06 0xd7c279828914d9 0x2164424885d165e) (w 0x218452e855d0ab2 0x2c4443388e110a2 0xe241a0872a94bb 0xd7c2798b8b14e2)))) (q (q (q (w 0x1564029884910ba 0x2b6c0dd88590a9e 0x5cc11489fd13ba 0x5bc41b817110c2) (w 0x2c4443388e110a2 0x14ca0ddc7190df6 0x36442e85cf0c82 0x20ec42485730ada)) (q (w 0x5c40b98291037a 0x18b4588886702ee 0x5bc41b8a5d109a 0x1e0c37d87131376) (w 0x153c0dd883f0e32 0x2fbc42640d99686 0x36606c8a5d02e7 0x2f8a0bbc8611825))) (q (q (w 0x12dc0b941bb81b2 0x17ac1e985c882e7 0x18c443542298bc6 0x5cc42a44f381b2) (w 0xcc1a441738376 0x1cae2938525098e 0x21ac41dc4731821 0x20fe0dd885501b2)) (q (w 0x40c029838d1091 0x238442887810276 0x1884133871b0dc6 0x20dc0ba80d910d6) (w 0xcb41f7817102de 0x216423f884890b3 0x12ac4268177084a 0x1a3c43384bb096e))))) (q (q (q (q (w 0x21440dd8855107e 0x99c38d875b11c2 0x5d406c886b0c42 0x5c60b8816f106e) (w 0x14220bac6311775 0x20ec42a41778806 0x26b43d681bb0ca6 0x21ac31084f302e6)) (q (w 0x153c0b7883701b2 0x2f720b7c86f02e2 0x143a06cc16f01b2 0xedc52b416f8646) (w 0x5ce23f8bfc82e3 0x2ada0ddc4850f51 0x191405b43238aa6 0x13ce31a8992816f))) (q (q (w 0x2e72287c61d167d 0x11ec28c47a98c8a 0x20de2ac88e48a33 0x2e6241dc5531631) (w 0x1894589483f8c86 0x213631a8b729093 0x1e82428c63f14c5 0x190c4d547a18c56)) (q (w 0x33400280ce90ab 0x1524303854c819b 0x15262aa8b54819f 0x15362ad855f1265) (w 0x14340c4862b0a39 0x1b3e00986ce90b3 0x18cc2a987fd10b1 0x18843ef8bba8ffb)))) (q (q (q (w 0x91436282668fbf 0x80435a81bc90bb 0x67c3208555162a 0x26b413346b58a92) (w 0x624122862b0df2 0x1974206860290c3 0x173c58686b90666 0x146c4218019075a)) (q (w 0xe442e87870a3a 0x1e5443081bf037a 0x18ac38386d30e62 0x14d403f8271093e) (w 0x1434320819f0aaa 0x15fc0c482450d6a 0x180a35ac0d90a92 0x180a208c6630822))) (q (q (w 0x1c3432f833311a2 0x3641d687471616 0x114420588cc8cbf 0x197c33184110c06) (w 0xeb42e781db0d6a 0x21743c3851d0a36 0x1fc138849f0c56 0xe40de85490afe)) (q (w 0x67c2aa8535037e 0x102e06c850d0c82 0x6fa208c16f0f45 0xcd22bfc1a100aa) (w 0x8e42f5433581b2 0x26c413042398b4a 0xac4301c4270b9f 0x67c13d465f8cf2)))))) (q (q (q (q (q (w 0x16745c288bb0cc7 0x17cc314832d1172 0x1d9c394898f084a 0x38c4ad87611336) (w 0x1c3626988910c86 0xa3c232848b116e 0x19444c68483116a 0x217625f87fa9087)) (q (w 0x22ec57f85bd016d 0x185413d819f0966 0x1eda433c4c70486 0x297c2de83871412) (w 0xa3c38647b787d6 0x22dc26288b308e2 0x1834293470d897e 0x1c3400f859d152a))) (q (q (w 0x12fc45b82df04da 0x1834241872a8e1b 0x191c2ce8a950cae 0x131416f88b5003e) (w 0x1782435c4bf116e 0x149439585c106fe 0x181430681d50cae 0x16745798a95031a)) (q (w 0x152445d472b85be 0x195c2f087b70b66 0xfac45c86050ce2 0x2336289861890df) (w 0x2f1c20f86550f6e 0x16940ca8005004a 0x22c4196886f0cf2 0x1cac45c86290846)))) (q (q (q (w 0x266c3c7886704de 0x1d9c3b087630e52 0x102432180e312b6 0x1c34435843709a6) (w 0x224416f88bf1082 0x13144598471051e 0x131c57f84bf116e 0x15d445846558966)) (q (w 0xf2232ac6550e1b 0x258442a43c981c6 0x1b6c07e472b92c6 0x191445d819f0e56) (w 0x1084328898d0cae 0x11b426986550272 0x22d407184b7116e 0x1c3414788911416))) (q (q (w 0x1ede2f984268cab 0x1d84394899b04f6 0x38c32184090ece 0x4ec46a485588d6) (w 0xe0c2848053065a 0x134c45b83fd0716 0x20fc5c4834f099e 0x67c458884310aa)) (q (w 0xa3c44880e30812 0x1954459846b0e1a 0x195c42188b08cab 0x195445d86451087) (w 0x191c42146558e1a 0x19563868655116a 0x18ac1338bcf0a39 0x3f44b6895a8e1b))))) (q (q (q (q (w 0xa7414f82769087 0x7ec5158532853b 0x18fc4a241fb83fa 0x152449341fd8c6a) (w 0x38c07f429f913a 0x1a3c343895690ab 0x21ae348892490cf 0x2caa437c4d30889)) (q (w 0xd444f548d5926e 0x3645c4844101ae 0x31e0638af691c3 0x2396072824d04f5) (w 0x38c287872b0f55 0x1a2c4a3496d88de 0x18d431b889a9327 0x22a432189209357))) (q (q (w 0x1a1c49849ab9356 0x1f440a887f29363 0x5040a487ce82a3 0x4c3cf414982a2) (w 0x5463f5800f0012 0x116a3f5c95d0f41 0x29ba4eec043008e 0x9d24f5c64b06be)) (q (w 0x235a4fec2f501ce 0x58409848d7867e 0x28ae3a083568263 0x36426d84df0d85) (w 0x2976123826494af 0x299a03bc0d900ed 0x36409f4a6381b2 0x299e06c8a7c827f)))) (q (q (q (w 0x66a3d3c0d90f4d 0x364228419b81b2 0x606c800088a3 0x2342358c0d90d61) (w 0x36417048d181b2 0x1ace06c86b285c3 0x1c1a35cc0d90d71 0x364216470781b2)) (q (w 0x1c1606c8704885b 0x71a369c0d90da5 0x36458d41c781b2 0x3ae06c80ea94fb) (w 0x8b2361c0d90d85 0x364040422d81b2 0xf9e06c83e68103 0x228206cc0d911b9))) (q (q (w 0x154c45048dd8c8a 0x159c51d4ab7913e 0x2b6e0c489169477 0x17960f781e50bc9) (w 0x2bde32180e31085 0x2c2e34b86991259 0x4c004800f0eed 0xfdc2f04b0d9256)) (q (w 0xb841ca4b118b46 0x2c660b283189627 0x26ec13d85ff0a65 0x1ed43d587291637) (w 0x193c077845c9657 0x16742f54b3f8836 0x19e433284c89687 0x2dce0c4826696ab)))))))) (q (q (q (q (q (q (q (w 0x2e2e0a1814b0fe5 0x116a5ccc46b12b5 0xc624eac9d506de 0x210a0f4c1f303d2) (w 0x25fa5d2c14501ba 0x1a244a9497f8c5a 0x190c07182789773 0x3742224bc7848a)) (q (w 0x27925e5c63b09c2 0x1ed43d686c51336 0x2f760c48be913cb 0x16142c586791551) (w 0x19e25f1c94f1553 0x15122c5c5850b16 0x16242c3854700a2 0x1d1c388835697cb))) (q (q (w 0x1c460cf89f686af 0x2c325f4c6951619 0x67c51e4bef8d22 0x2ee62c58bb8947b) (w 0x149429382931755 0x16242c281cf0ade 0x300e0a1810097fb 0x2ff45f1c31117c5)) (q (w 0x303e37280fe97fb 0x2a1649b8bfd1509 0x2a144a983110b15 0x2ff60cf896c950b) (w 0x2aa2608c19f0381 0x21840de4aa98622 0x2224430c19f0312 0x8641488293114a)))) (q (q (q (w 0x1ad2542ca850aaa 0x1c4413182ef03be 0x258c4d68639048a 0x257428d86f71376) (w 0x155428681890df2 0x296652c851a8d6b 0x2a165548a85129d 0x74c4a98a790b15)) (q (w 0x2aa63718bc494f3 0x2ee2609c2911421 0x25042b4894b0622 0x2f946094bb9950a) (w 0x16242c38bb90a8e 0x2a1654289410c8a 0x110a5dcc0e30e55 0x16c0e04c1381c6))) (q (q (w 0x305e33f8274982b 0x253a515c2e11455 0x2a145f14c198d22 0x149c5d58524950b) (w 0x16242c281cf17c7 0x39607284449837 0x20fa60ec693129d 0x1ed439480e315de)) (q (w 0xdb2577c7ab12c2 0x26a60fc4810916 0x77c28d4c2180ea 0x1a644954c2383ba) (w 0x21862aa8860984b 0x161c2f084031849 0x73c11f823d0b0a 0x309654288bf03a6))))) (q (q (q (q (w 0xd543a0c2e10e81 0x8fc2e5878c984f 0x309454281d3039e 0x8fe34b894a839f) (w 0x2a1445f81cf1839 0x27ec29e8aae839f 0x73c2f1823e8a7b 0xa4445f85850b0e)) (q (w 0x151c5f281ac847f 0x20dc4a08a858c8a 0x62413087131376 0x29e44448c1b126e) (w 0x178c4a5858903a6 0x22942c28587039e 0x254c2c582b1047e 0x2f9634b88be94f3))) (q (q (w 0x73c2f1894b14f2 0x2a1253cc5850b0e 0x74e2c481d30b0e 0x17443be89bb0a91) (w 0x163c286855114b2 0x156460d89370312 0x189c0e98941033e 0x74e45282931112)) (q (w 0x29e40e986a1117d 0x73c2f1894b047e 0x98a0e9c5850b0e 0x74a11fc1890c56) (w 0x15b447d45518f1a 0x15cc47d458983a6 0x16244a08837126e 0x24344af87131376)))) (q (q (q (w 0x254c2c582b1096e 0x229434a86891256 0x74c14982911112 0x2f942a841d38aa2) (w 0x24ac60c81d383a6 0x162606c87048aa3 0x23ea2c5c02f0321 0x161c2f3855107fa)) (q (w 0x73e4a581cf0b0a 0x11022a8c4d31825 0x1b4c3ca458589b6 0x62c198851c8b0f) (w 0x1b4e26f83948ba3 0x1e36382819d0d65 0x74c4a7868f039d 0x74e4b88266839f))) (q (q (w 0x222606b80e105c1 0x229613081830f4d 0x14ca45fc4030bcd 0x3fa0ffc1ff0402) (w 0xf0a100c05501c2 0xd4c22343c38e82 0x108a3a0c88905c2 0x93c3d14423865e)) (q (w 0xf320e2c583038a 0x7143a388e106a2 0x258420480010d66 0xff424740019376) (w 0x109a0e2c389070e 0x10243d6899b0c3e 0x69a127c4f308d2 0x69e0df81c303f2)))))) (q (q (q (q (q (w 0x3fa0fcc05b0385 0x266c50343cd80aa 0x23ee14688aa89e7 0x229a486c5711685) (w 0x9c414c492b8d1e 0x62415c8260926f 0x252e34988749283 0xe0a369c4db0da5)) (q (w 0x1e8a4a7c56b07fa 0x6ac2a542a18542 0x160c2c087a292a7 0x2a163498aac94f3) (w 0x98210ec21d0e09 0x166a15bc183056e 0x6243d0826103be 0x9140c18968955b))) (q (q (w 0x2f962d5852a92d3 0x87e112821f0e09 0x202210ec2230439 0x2002609c925097e) (w 0x14b260cc8f3097e 0x22da60dc59d0ae2 0x12fc3fc485d90ba 0xb6c18c4c1d913a)) (q (w 0x9dc15187a2984b 0x24a425f880c8547 0x30a625f880e901b 0x14ca615c4d51069) (w 0x97c3d14c2d8336 0x30be02981c084bf 0x30c60c182bf04c1 0x9e40cf86810821)))) (q (q (q (w 0x1834292441184f6 0x30ce2b185248d03 0x30ca61ac5ab0321 0x73c0ea4c338a22) (w 0x20e0e7808283ab 0x261a4e8c1cf13a1 0x73c1674987839e 0x27be0e789ee859f)) (q (w 0xb22163c1cf058d 0x73c50642c9839e 0x2b160e78ac4941b 0x2216ec1cf05b9) (w 0x73c46c4009839e 0x3e0e7800e91b3 0x192009c1cf0025 0x73c1a54065839e))) (q (q (w 0x25960e789648697 0x2ae256fc1cf15bd 0x73c3674ab9839e 0xa8e12582a2839f) (w 0x1dea150c24b0541 0x4c3b546cf8012 0x30e655c8c378012 0x2461dc0130e89)) (q (w 0x30f61fa83e91572 0x24009800f0ed9 0x23040ae880e987f 0x310e2d985e89883) (w 0x1b3a0bbc16902ed 0x146a367c013001e 0xe42234c458a1a 0x240078c3a988f))))) (q (q (q (q (w 0x3126286851c9877 0x2ba2625c3ff0a11 0x3745e24c4d810e 0x31460b1881a989f) (w 0x18d406e813d1791 0xc1418181d498a7 0x17ac10582dc98ab 0x168c1fb8b110cf2)) (q (w 0x4c00780149623 0x197424a40158012 0x19760078c36892b 0x227261bc2f903a9) (w 0x199c0ea4c5198a2 0xbf461b4c578cf2 0x31664cd8422986f 0xc62340c59d0d01))) (q (q (w 0xb0c3ab4c5b92ca 0x26942a547579406 0x317653d8546934b 0xe1262fc68d12b1) (w 0x4d2630c3f50676 0x151a106c20f041a 0x12b43dc4c638b7e 0xfc41fc87b898cb)) (q (w 0x10a4226896a87f3 0x265c41f4c678812 0x31a607180fc932f 0x179a635c4ed0f71) (w 0x5345214c6d8b82 0x13cc3904c6f9022 0x31c631489b889e7 0x1eba639c20b019d)))) (q (q (q (w 0x303c3b347af8c52 0x319e0a68c6698eb 0x14a429380311649 0x1060208274964b) (w 0xb5a63bc34913dd 0x1a5c4614c7986a6 0x102425f8c6e98f7 0x18a40718959125e)) (q (w 0x319625e8c6498df 0x240263ec14b1485 0x1a244964a819502 0x4a2640c93118ff) (w 0x1a644404c83820a 0x321e34b888a990b 0x322625584bb0d9d 0x111c26f803906ad))) (q (q (w 0x1b743b080ff1732 0xf3c1b84c8b8812 0x1d4a646c389071a 0x18b421489b904be) (w 0x1c6c3ad8a0684bf 0x32463038528991f 0x984649c71501f9 0x325e0cb827a992b)) (q (w 0xa2a2c3c5870b31 0x1a2c4974305860a 0x32661fb85ea8b33 0x290c3ae812517a9) (w 0x18b42048427131e 0x1a34458412581ba 0x2e562458b9497ab 0x2f1a64dc14501f9))))))) (q (q (q (q (q (q (w 0x1a244604c9d89e6 0x190c4504c9f8d1a 0x1a5c4ab4ca18c7e 0x1a3434588b69947) (w 0x329e2d085ea994b 0x255a654c6991261 0xd445894cab8d2a 0x18b4202435186a6)) (q (w 0x32b604380a09627 0x256a202c4050e41 0x311c07f47c58f8a 0x311e07086dd0ec2) (w 0x32be25584bb0f71 0x4da658c69512a9 0x13845d24cb387be 0x318c0ea4ba58c76))) (q (q (w 0x3154145861504ae 0xb945024cb58c9a 0x32de0a78a42940b 0x326a0b7c2e102dd) (w 0x131c3a84c9b81ba 0x32e6316898e8ea3 0x4ec5bb4cbb8c86 0x12ec2558a4315fe)) (q (w 0x102a65ec4e1103a 0x1c3438983311376 0x62428686b504ce 0x25a265fc2450c5a) (w 0x284c2224969830e 0x33063ad84269427 0x1d4c39482a112d1 0x26cc21342a18eba)))) (q (q (q (w 0x1c6c3ad8a029367 0x61c0b782a09987 0x1d74362826504ce 0xac090416f848a) (w 0x4863a984268057 0xa8644f856f114d 0x227a60ec6491839 0xa8a662c8970ae6)) (q (w 0x195452942a392c6 0x134c0718b8e998f 0x1bd410e4cc98c5a 0x28cc0d381c3048e) (w 0x1b7437089ad0df6 0x16c421810301c2 0x51c52141a782aa 0x2b14032881b01ba))) (q (q (w 0x2cec20085e90b7e 0x20f40c481a70fb2 0x10243168cc9113e 0x15b429784d30c76) (w 0x1bd60aa8a22843b 0x206417280791601 0x16fc56280650632 0x8ec20085e90b66)) (q (w 0x1b943e586f50fae 0x256c3b387650e52 0x18ec41c887301c6 0x210a03cc56d09a6) (w 0x17aa511c0dd028e 0x149c1bf8bab046e 0x15b42ce85110a4a 0x2c0410e80789603))))) (q (q (q (q (w 0x222c66488a680f3 0x16b203cc0791997 0xc6446c82350cce 0x195c34a8078846b) (w 0x1e62b682930522 0x33244538b010439 0x2bdc439421d8d2a 0xa4403c821d0276)) (q (w 0x134c2b682930cae 0x87634a8cca80f3 0x8722d6c0e31975 0x195c14982910ad2) (w 0x10dc2108079091a 0x134c5c7407989f2 0x25745564cbb8c5a 0x1e0c5564ccb935a))) (q (q (w 0x281c3ae87590d8a 0xcbc19888890f36 0x102428681891372 0x333665d86950c5a) (w 0x17aa0aac155180d 0x333e32b848d0802 0x5543ec8b3b0542 0x1674213875d0dca)) (q (w 0x1a5410e8ccd113e 0x19b420484370842 0x127c316825d09f2 0xa4403c8cc91142) (w 0x8ec2008c428543 0x1bd42ba87d70a66 0x284c36d85ff10f6 0x1e3c071819f0e56)))) (q (q (q (w 0x21cc071895b0ec6 0x310e2048293110a 0x1d8a668c2930439 0x284c4ad85ff1812) (w 0x21cc423819f01c6 0x1d8e31d8409110a 0x18ec2698c4319a1 0x1e415082911813)) (q (w 0x122c2d6889c80f3 0x310e2d688968543 0x108c64542a18542 0x26a438d89ad0eb6) (w 0x18b464e44238312 0x18ec20484229917 0x23d4211c0e30c5a 0x327624f889709b6))) (q (q (w 0x26a437281b301fd 0x256c6478a130ece 0x18b420480e3048a 0x31d663a895a99a3) (w 0x2492150c2a10cad 0x3274245889d0846 0x29b2669c4db093e 0x26a40cb818106ea)) (q (w 0x9142798c8f04f6 0x18b4245889d01c6 0x104436d43758a22 0x60c0d9842d01fe) (w 0xbbc179827b1352 0x91464584f3191e 0x18b431d840901c6 0x14541ba88970823)))))) (q (q (q (q (q (w 0x18ec32b82a119a6 0x327462142a18a5e 0x14bc150856d0aca 0xdd62b68c048543) (w 0x3342150c2910541 0x249c65f8c438822 0x1f62645c63b113a 0x16c1a7838507fe)) (q (w 0x2e3663a8b8d00a6 0xe14273800f06e1 0x16c3ec83ff0a12 0x87a64ecb7700a6) (w 0x1b140e18a33048e 0x124c32e421f8dfe 0x327410f876711c2 0x314440d84bb16ee))) (q (q (w 0x38406b80dd0d66 0xcb41978331171a 0x62428685b51372 0x16b44508cc5114e) (w 0x18b431d8409086e 0x15d4645848b093e 0x124e65f8422843f 0x14245bb84ab1871)) (q (w 0x2e36628881b0976 0x136c5c684930821 0x195c10f84cf09c2 0xa84645849f0916) (w 0x225c65f88f6843f 0x30e631d8c428823 0x87c2088c43912e 0x138463a421f8542)))) (q (q (q (w 0x87a150c63b01ba 0xa4c440421f8522 0xd4264ec3750823 0x257462c88e50ba2) (w 0x14343c9878b0e52 0x152416b84db0c52 0x1d8c441819f01c6 0x15cc4428873108e)) (q (w 0x122c32b82930aea 0x18ec2048c9d0822 0x21ea16bc49f043e 0x87c16b87638526) (w 0x2eaa03cc0790522 0x2a54292852705b2 0x227c16bc59d043f 0x1814336821d199a))) (q (q (w 0x228412e849f0c0e 0x1e432486451992 0x327612e821c908f 0x192464e8575108d) (w 0x1924664889700f2 0x17cc509484780f2 0x1024071819f131e 0x19243228c08993b)) (q (w 0x124a423c84700f2 0x124e61c85ad09b6 0x163428d8cc10f09 0x227c0c4850d0cbe) (w 0x127c20484931142 0x2ddc40d44938c5a 0x139c32e478598a2 0x1e1640d8785171a))))) (q (q (q (q (w 0x374270813d1085 0x12ec3c24b8d8c76 0x30745c68c430916 0x322c24985151872) (w 0x1e432486450c0a 0x4ec2844493908e 0x327452183e9099e 0x122c07184091912)) (q (w 0x122c5bb8c888f0b 0x307640c8c0982c6 0x1f123c2c63b0f09 0x17cc3e2c4e105ea) (w 0x221460487851032 0x1d8c071863b0526 0x21ca208c6450822 0x1e432484110526))) (q (q (w 0x1e8203cc493108e 0x1d743ac86c50f06 0x124e26a8a228823 0x1b143c2cc310f4d) (w 0x21ca3d0c0e10eba 0x9ea423c2930522 0x38c316824509e6 0x310e3168b8e9813)) (q (w 0x22243cd86951559 0x17fc12f85d1065e 0x1b143c18a3304c2 0x19b4204875d0eb2) (w 0x310c0c4863b0c5a 0x22b432c8a0709a6 0x1044213425f8c5a 0x97c32f858d0cb3)))) (q (q (q (w 0x1e40c4862d0812 0x7b40f2815a84bf 0xe041db8bab16aa 0x195c292852706fe) (w 0x5543ed88b10ae6 0x19c4213875d0dca 0x18b412e84090842 0x18ec249881d09f2)) (q (w 0x2a54529415b8c1a 0x1e412f88b902b6 0x323c02a88a483db 0x13ea12fc62d18ea) (w 0xb3c09c87fb0726 0x5543d386c903ee 0x1b1437687710d66 0x35c0c181870dca))) (q (q (w 0x197c3ae899b01c2 0x102433b8427131e 0x18ec3168841115a 0xe0633a82b109a6) (w 0x310a0f6c07903da 0x1024458862d197a 0x2abc123819a8727 0x10444dd87a30b26)) (w 0xcc4213850d0ea6 0x18b40c4850d1372 0x5938b6a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,169904271838608491289608304629814378826025795210392197373144121348),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(15,125356473065558),(16,515044718053547161499015979150),(20,7674566192526900969608),(21,56825601668094157741260933),(31,108203214755541699262603271),(32,11437301115362016935943),(46,62871559003799854343397511),(50,5132046386947922168615372374401169),(54,62871559003799854209179781),(55,62870636653085369849487496),(56,124828933210833736237334566),(59,389300641935207681905832873525591345864708),(60,626472922631594080957981450325),(63,1612345298226110519),(64,14647975850803988791327),(65,4422080338314117699579800034803847),(75,125357748953220),(78,139104060145851),(85,12544308436063486140435),(86,15827675737901775372307),(91,9187550532977523703905),(93,1139548160852983981),(99,7859209291242790887558),(102,116560313417877),(103,1071984270166769830),(105,1261056276323098643),(108,1787965339640979460),(114,846786653651262990050518294547),(116,11437512798288398925831),(117,212945636025492529259076435972),(138,981885336094474395),(143,1035950524204638342),(144,1855546824057331794),(146,35666558697448434051751967),(152,68010268423848631332905102),(156,105563586043937),(159,47189743978924118719482548885322440721),(164,711654512695975969),(168,981897982155816976),(170,153938138169361),(173,23112793722779433846572349956993043398777534677045),(183,3802437688902614055455856097742631926755377158),(184,15302434965),(185,1013428127148531847),(186,1693419987324829749),(187,8892344075504450019473),(200,98967590576260),(201,125356406571173),(202,125355869642884),(205,262474420603587145679784525828),(210,93696104915636158038458375),(211,10779756656385345408461826393670228305646882947089),(214,100067236438150),(215,126455515504774),(216,1040453574143418569),(221,8892362091552025682056),(226,5030634338930143517417094728155272),(227,1769972931565568044),(231,981897982156251301),(233,6937346690575388232314000783998998),(234,102266259734690),(241,126034501461787381667758092),(243,125357547421861),(244,1067459227310989472),(246,344407132535093767753769033320262950977589),(252,1333122667527831569),(253,7261870196598804012843447135625254),(254,136354877857879),(255,108203214755541699262930991),(256,153937534181383),(258,125732343802867218601263118),(262,8191142590481790394522),(270,72542264602421845906088021),(271,5132068672590003847341325621403828),(276,8892393620598848618670),(278,277330607695589446404865884176),(282,5132043909858622616824215166517393),(284,9335137996364538290321),(287,1387164214594281522),(295,66527433515093),(301,837769598330101906),(303,160630891364391511377472857312046663188502),(304,169328817643556),(308,3514653),(313,72846304000439192561197192),(314,1396149973036613654),(318,1121513960731312182),(319,2231322579063310946018978504687638),(334,11437512783995016241190),(335,108207347366689597001867360),(336,396364601668919304),(337,1022574140041488761575365337126),(347,169329153187885),(354,37783433336941040000933917),(355,869298644079460514),(356,869298643609600157),(359,1139514621251829917),(360,963886880570155060),(363,626473226634503937973179392180),(366,1139514621721690274),(368,1842008532686258180),(369,1135011022027219100),(371,11437512786193771020319),(376,9150670547930928717944),(386,74355690216367624021074070),(397,80273342496835),(401,13208413748962578186278),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(409,1459212463857246212),(410,30225949706249592599789572),(420,954875284611965060),(421,76473782548131927001776290),(422,1026937276964839556),(424,2150190460839210870385628521054212),(426,1468220762757849094),(427,262474119257666047147430658054),(432,8191327264457543311495),(438,963883583378350214),(439,1035941177416278150),(440,1035945575865442438),(442,1121531562649460937),(443,436896998315573301),(448,42040730057315240564462542639933685813),(456,1513271053555212304),(457,42041399443706914764072884243714711574),(458,15053020595190753755202),(460,923326993851793540),(462,932334193106534532),(464,986377388634980484),(465,119860593524899),(469,3246874675845255127048),(474,8560320698774741164228),(481,30830597092504843537399812),(484,9187343339347453149207),(486,153937533648903),(499,307042983687456031321362907180),(502,71939277553794800009076881),(508,9150598490336890331256),(514,1400683261692911698),(517,7261835529744121302002566739296260),(520,1535786853541388341),(527,981902380739747986),(529,17614340000020799799965647728535855157),(530,186922882998340),(534,1842030525603495980),(535,8560320698775009263749),(545,12617996333166656798742),(548,28413003779752411122548744),(550,2793753),(551,170427993604127),(552,1751936540138848260),(554,1135044007442743360),(557,999917878962077846),(560,1013428127551529110),(585,4353868498943659909151),(586,15385147559110341443610),(591,1491011),(592,70126147119328882568274118),(593,1008928926440472731),(595,6896603643066257807943362297897042),(616,14610298741271156064322),(633,1400683261692928085),(639,1121531563320475849),(647,1693419987123503159),(649,15436906723),(652,8892362086054467592393),(664,1135039063399170237),(668,9076798003793396162710),(669,8892393620047616409767),(670,292187098568775840800597999654),(671,11437512780696078565398),(676,1612349146651205687),(678,126459139006569),(680,12618009843965538910263),(699,5030607103040759261316838264963208),(703,1333122671218819079),(706,103367511418528140333039686),(707,277331515939669825596911108140),(708,262463237744594295481530769412),(709,98967590576277),(713,11145265882440092286902428034091509785468913229842),(716,136354475253880),(717,13429788193594314162220),(726,3468384250459064819765),(727,1135039063399170220),(728,1135037413527748780),(733,13503521126143398363182),(738,131957436235950),(739,131957436039342),(740,131407076245678),(743,187470759501860),(744,107598678058756990325923845),(754,8892402627796626940069),(758,1396180210076278806),(769,35062095778632271277760548),(781,131407076245681),(810,9335174030108285902912),(812,287234733948715498042481590325),(814,981897982156128310),(815,5132068671074418705647828017258532),(817,11437512807084491948054),(821,138555311210682),(832,9335183037310225391812),(853,1031442526463664276),(854,1135044007576961088),(855,2810165),(856,1769950938648330244),(857,1787965337157812228),(858,10957888453971875913781),(859,124824616379946375282081811),(860,1823994134176776196),(861,7748447747163028619411),(862,74962293223237856001622136),(863,26599578147835122230403108),(864,15384953880132746133523),(865,262470492037476332793191841836),(866,3547445),(867,15237542059880044871702),(869,3350797),(871,981897982156111924),(872,235847391821832),(873,15053020597940136804418),(874,105565330874422),(875,170976205783048),(876,2941239),(879,1261056276121657352),(881,3514649),(882,3547417),(883,3416349),(885,138555109081185),(886,3547421),(887,3383583),(888,3514655),(890,1261061227883446289),(893,3481897),(895,3547433),(896,35666558553314003381387286),(897,126035018231867610875183154),(898,1783483730447679532),(899,1819512527466643500),(900,3088693),(901,3187015),(902,31435797993673398306619428),(903,8560320698773868544132),(904,11437512807084961751093),(906,2531609),(907,3121461),(910,1026930671908069381),(911,103367511535625029246705686),(913,3449143),(916,3547447),(917,124825059259460919339827222),(919,3547457),(920,3318085),(922,80273342496875),(923,1026900988382969956),(925,109960961769604),(927,954843394345042004),(928,67963718160773255231715762719082823684),(929,864771401797632064),(930,1134987379439861884),(931,14610298737421724516418),(932,1080944183911415920),(933,963850593599782998),(934,8523395679932775022793),(936,1139523968308584512),(938,3837319110489490587656),(939,2535603292888878097688151082835997),(941,3514709),(943,217903744076384856869003640854),(945,136902621012020),(946,3514711),(949,819735405523927094),(950,1035908187637710950),(951,3800484181233130405896),(953,16107700321),(954,3514721),(955,1008886589873487968),(957,810728206269186100),(959,9224412492627606724791),(960,8892344072205848141984),(961,3481957),(962,6247269392052798159050050571051014),(964,1121524414547886164),(966,2150098843603716468584701136879620),(967,3481959),(975,657604719426961424),(976,56660696342315647576611653136211484695),(978,125357748330601),(979,6247269392052798159050050571173894),(980,9224493560170953719986),(983,267426484283635823773781475396),(987,1531272257522516019),(988,1117012568181407864),(989,3416445),(990,8560329705973257527462),(991,1108009767241474203),(993,3383679),(994,292180448849497571751750787094),(996,10478160494420612603933),(1001,136904768676041),(1002,8560320690527531335812),(1006,72846340934460285912645768),(1007,36574359943366671774162994),(1013,15385971725539604209717),(1022,36574286151893926013337653),(1023,125358553636981),(1030,139095402348572),(1034,9335097462319832539309),(1039,7932955736241568268438),(1040,711649014467035166),(1051,1612350795918647351),(1053,4464598511229095051300),(1055,12617969311018801217591),(1057,35666780062882019718463510),(1059,136902150111284),(1060,126035128849273411341033549),(1062,4464535452587035107350),(1064,1022571721747150195846537592854),(1066,1261056280014282760),(1068,13134550211474074665013),(1070,1139516265283977244),(1072,463926290647785520),(1074,12618117933655130808342),(1075,16913399929),(1077,125359358943332),(1079,103367511445549738097262614),(1084,138553766912117),(1092,1842020080779714564),(1097,123160269275294),(1098,125356406153333),(1111,93393799696301145501483044),(1119,8892402629996791070865),(1124,1117009263874285657),(1126,9224480048822248685746),(1128,262468981064678267941168398340),(1130,1026940575633997924),(1131,65289853509024612403519621),(1132,869296994543485073),(1133,1135043461646909560),(1134,1121532109115932726),(1135,586853704731496090487578239174),(1136,255925562459845447475708819512767627326991686472613892),(1138,11437512798288398827539),(1140,1116972980930379896),(1142,9261373529272213880982),(1149,1135013221117165622),(1158,9335137994715271078064),(1166,981902380337037398),(1173,131953610137654),(1179,16644571191),(1184,1387164214929825821),(1189,105565196853300),(1191,72846304040972138493558980),(1193,74357498236005667501957255),(1197,103367511432038939215175702),(1198,3416421),(1199,1387155418501275701),(1200,3383639),(1201,3383607),(1202,1085473625552068770),(1203,396347007335399455),(1204,6287809440369762425722977250328582),(1205,1261055730124251168),(1206,4464566981082961338406),(1207,8302039248048467902494),(1208,12617996333166656643094),(1209,11437512784544503603222),(1210,11437373172956055117855),(1211,56826191963905616159858828),(1212,1261043631737978888),(1213,7969952822025367224453),(1214,7969952822025367494789),(1215,11363577191111095369757),(1216,14093843957549575594046),(1217,8744567407048492089396),(1218,9297884160865784561694),(1219,869299742987010207),(1220,977380083239649332),(1221,138550679707702),(1222,977386680309416000),(1223,35667591746643410593423382),(1224,9150310206077084893214),(1225,138553900974177),(1226,4464535452037144952900),(1227,19608222563471558921442954922405847078),(1228,2548021),(1229,3416405),(1230,9335137996365948010692),(1231,8523368657784919367830),(1232,8191327264457543114887),(1233,8412724170455587283040),(1234,609136625549358436973267959942),(1235,1531287650886656051),(1236,1387155418165714980),(1237,136353804632183),(1238,3416373),(1239,1265576920259928114),(1240,138553498476640),(1241,35062095778632270807973924),(1242,26599504347346928864215076),(1243,8302007728900270194847),(1244,2353017036080758031746395856732196),(1245,3383655),(1246,981901280825409620),(1247,9335137999664684245200),(1248,131956428709984),(1249,131954281226304),(1250,9335137999664684245168),(1251,136355548954689),(1252,16107765825),(1253,123158188204128),(1254,131407076188334),(1255,8892402627796627202245),(1256,8302007725051375820960),(1257,2810167),(1258,4503229787095005882048728666259588),(1259,74357239914028594649227462),(1260,136904768807128),(1261,9224480046622218576019),(1262,999917878961578119),(1263,8560320698775009566884),(1264,9076816018191502762162),(1265,1333162799031156744),(1266,13909367497517993205796),(1267,1387172462475051061),(1268,1121531562716471497),(1269,8523409192380991725769),(1270,609136625549340423124380074134),(1271,76171182117838041390874820),(1272,11363716799950899028004),(1273,131953475723316),(1274,9335097462319832735940),(1275,11437512784544503603238),(1276,1396151622304178214),(1277,10920940921526195453990),(1278,1396163716931960863),(1279,12544308442111001927748),(1280,9335160511064878760114),(1281,1531272257522516021),(1282,869291495843684413),(1283,1531287650886672469),(1284,1085498367650955437),(1285,136904768676053),(1286,76171219038349435975893196),(1287,116561118240852),(1288,100067437764742),(1289,2393557092557860895833533362520086),(1290,1121515618522693718),(1291,113260906021007),(1292,7084252354570109820981),(1293,131955623206996),(1294,869298093920936096),(1295,391859901523484704),(1296,67102393593621030745907350),(1297,35666890770368609630461983),(1298,117658348167263),(1299,9076816018191838306482),(1300,153942433652824),(1301,30830486412040401280090116),(1302,93998336303003415255498774),(1303,16107765857),(1304,13423345761),(1305,1387155418031472676),(1306,105565196656692),(1307,436897546057981983),(1308,1400683259813601330),(1309,9076870067985376272585),(1310,1396172513494884383),(1311,591805464962424588981524570308),(1312,138551351017569),(1313,4280040988602571948054),(1314,1265575272871796818),(1315,8781695141208258961583),(1316,9224480046622621188243),(1317,117657408552969),(1318,9224227824150620070042),(1319,131955757424726),(1320,819741999438938135),(1321,131954281029696),(1322,1044961022799618212),(1323,262472003526792244406432153644),(1324,287234733948715503537556340772),(1325,972895731307806868),(1326,1387172460931538997),(1327,8523404687681584226503),(1328,131953475952692),(1329,2150128559605231334346751075393563),(1330,62870636662092569238446216),(1331,33551491928950896100589612),(1332,138555109081201),(1333,136355548995704),(1334,1121523316177813670),(1335,9076811514592278274246),(1336,972895730301067411),(1337,9150553435095270719608),(1338,74959341208183481526050880),(1339,13422952457),(1340,15237542093418975084594),(1341,131957435981998),(1342,6896306499370943010819906180530180),(1343,1391676062438170706),(1344,16913400008),(1345,1135024764445753439),(1346,16913006713),(1347,11437512786193771044886),(1348,71937838568131166416920721),(1349,9076843046387409543207),(1350,16913399905),(1351,75564874335441879278280861),(1352,126457259958377),(1353,138552693170293),(1354,1139548160853319868),(1355,1080990368634101844),(1356,108203214796074646000910374),(1357,138552827387990),(1358,138552693170260),(1359,16913072249),(1360,138553766912100),(1361,138553901129830),(1362,138550679904310),(1363,8892402626148500578480),(1364,1932092620734177302),(1365,136352327770232),(1366,7383678602129042632389593714491445),(1367,108203214782563847118823462),(1368,131953609678902),(1369,131951059542065),(1370,9076816013242291151026),(1371,8486529194685113376822),(1372,1013429776953188487),(1373,131954818285617),(1374,16912769145),(1375,131953475919924),(1376,8892375604550803497161),(1377,138550545686580),(1378,1139516821281816738),(1379,1062976521021980836),(1380,9076870068535266418886),(1381,131954280636433),(1382,1080969473349386289),(1383,138554572218433),(1384,131954818097257),(1385,1130533264211607716),(1386,1387175209375014948),(1387,1531292598688981074),(1388,9187541525228378857685),(1389,1026938368556441637),(1390,7932901679850289528979),(1391,65894390187793823386845316),(1392,74960817064829909455634552),(1393,9150454357554480742416),(1394,13208337187768711561271),(1395,1116998822607650870),(1396,1080983771162443888),(1397,136354743591017),(1398,35062095778621275825766431),(1399,113945612326644795832778807),(1400,887303695062114436),(1401,1139543212245352635),(1402,108203214755541699464314935),(1403,3468384250459064819744),(1404,9150589481488032718968),(1405,626472621212277855036726567032),(1406,968391031363379333),(1407,981897982156210240),(1408,5132066196709740795622641098039476),(1409,9076798002144061571207),(1410,74356907868128919269482655),(1411,74357498236005667501949062),(1412,9335079445721360408708),(1413,16107962433),(1414,1008926177124515936),(1415,9076798001594171465878),(1416,626473226634503924777362038946),(1417,1878049428830044213),(1418,108203214755541699464142895),(1419,153937533730821),(1420,7121298999746992775313),(1421,8377402724799867251619418779992086),(1422,13872496542763149099091),(1423,207263847677960),(1424,299617157098853705928763686920),(1425,107598678076773038438522948),(1426,70126147164364328548991125),(1427,108312969494662),(1428,9335137999114659471492),(1429,933442456991607486040481513494),(1430,1333122671084699653),(1431,1040449725718405270),(1432,93696104699460626273189897),(1433,76170185763930494244798588),(1434,1914087019458641928),(1435,1265568673117290504),(1436,74356870862035935812698271),(1437,7121262964898364047376),(1438,11437512780695877238815),(1439,999917878961954963),(1440,8892371093253319286929),(1441,9335137996365947863216),(1442,2271899778577775274351287710793772),(1443,12064648055249806393410),(1444,74357830281905344559374511),(1445,7969961829224622252167),(1446,12544308437712955416644),(1447,14462598659849064669190),(1448,8560262142083443769477),(1449,16644571233),(1451,138551350796352),(1452,574473094970082798742581878982),(1453,7969952822025031950483),(1454,1396198901773951014),(1455,8892199942722308792465),(1456,1080969475899793462),(1457,1616826354777767958),(1458,16913490106),(1459,1121531562716569813),(1460,72845455265533977341075596),(1461,131957436063918),(1462,74961444515344891086233720),(1463,136352864411737),(1464,1531279404549447685),(1465,1387172463682953266),(1466,8302007728900203421856),(1467,8302007724501753921695),(1468,1607848844350603332),(1469,8892375604549595537584),(1470,16040648871),(1471,8892375604550803300525),(1472,1062977070912282788),(1473,124825944730198607066185750),(1474,1121526065091354820),(1475,9076770979996407218326),(1476,103366958029716727928627222),(1477,86871887847441),(1478,396364601668919325),(1479,4280068011849939591190),(1480,126455716831366),(1481,8892393620598513279152),(1482,9187564039927510933664),(1483,8892344075504382976160),(1484,12618104422856248696854),(1485,3088695),(1486,9224480049372071608498),(1487,116561655931012),(1488,1121531562515169481),(1489,71335183677961896250114245),(1490,396364601669197855),(1491,8707908163813708038344),(1492,70126220906302428560302276),(1493,108313976340645),(1494,93998484012079937745469490),(1495,74357719601440902302261449),(1496,8781695141208057897161),(1497,71335183677961894706446501),(1498,8707908163813707849908),(1499,1387177408733831221),(1500,15237433991633413005350),(1501,13872496543862660726837),(1502,6937351642940008283642415571984406),(1503,8449581680390569533588),(1504,1139548160517480621),(1505,15237433991633413062711),(1506,1261056276255973398),(1507,1396163717401862197),(1508,36574359997418665274507286),(1509,1540279456911474719),(1510,8302034751047723122833),(1511,2924853),(1512,9076770979996205965462),(1513,11437512784544503603231),(1514,13423345789),(1515,136904701575369),(1516,186923486978116),(1517,89767096033440752204529702),(1518,36574286156397525640847413),(1519,136905372786904),(1520,136904701681880),(1521,8707908163813707776172),(1522,9335083949869669654692),(1523,1396180759362314271),(1524,1008926177124515953),(1525,136904768684247),(1526,2393557084698662332589892580884502),(1527,1008926177124515961),(1528,136904768757975),(1529,9335137996365948010660),(1530,574473397570472581674774593668),(1531,1531272257522393141),(1532,8707908163813707849909),(1533,1130525566757953671),(1534,4464575992130976800823),(1535,1387172460931506229),(1536,13872496542763149099063),(1537,10330573015088464273416),(1538,1121531562716569801),(1539,153937533730833),(1540,35666558697448434051751974),(1541,93998336402091954316001318),(1542,1391648022676807718),(1543,238050173173768),(1544,10920940922625841299464),(1545,1139536056761974812),(1546,1333122667527847953),(1547,1396168114978471958),(1548,139101643472924),(1549,9335137994714801275044),(1550,626472923812613592574434115614),(1551,9187491977934352736390),(1552,4219246329085289787507094672441476),(1553,107598678058756990325727277),(1554,9334921800490532733085),(1555,25994783133581884581265412),(1556,1139542662220480540),(1557,9297870650066969813079),(1558,3991994022093203360272890240184331783192592388),(1559,1333140813227884582),(1560,169328347815965),(1561,1085497268072390852),(1562,9335119980314882252932),(1563,869299743725289634),(1564,32040223964967016709152821),(1565,1135026966690889852),(1566,9298172442926567202940),(1567,1035947774888738918),(1568,8855162322339282550812),(1569,3468384250459064803350),(1570,107598678076773038438522916),(1571,15348222542466727428103),(1572,107598678058758090038738980),(1573,8302034751047320469649),(1574,72543592876115632736821360),(1575,1261056280014086173),(1576,7121262956101197283358),(1577,36574286156390378747715613),(1578,860288145685758111),(1579,9335115454174863917218),(1580,126034796794362138660061261),(1581,72844901930781155439952032),(1582,609139043437913678974176051366),(1583,138555109081153),(1584,68010047270111171421732997),(1585,74357830281905344559308966),(1586,1117016416471720056),(1587,287228688692356057799986700317),(1588,1261056280014282784),(1589,74961702855362755492569208),(1590,8892393607403165581487),(1591,41208583185259383214758350444204400695),(1592,257522057164262568514707554340),(1593,8560329690578685386918),(1594,35666780062882019718381576),(1595,5111761501465225093730987721425028),(1596,2231322579062941979623300897357831),(1597,136352327729265),(1598,35062095778632269197131793),(1599,131956428742752),(1600,138554573062240),(1601,86443915016481287933517846),(1602,123157382438964),(1603,131953475461172),(1604,1139534414608760884),(1606,574473699433001609407595872390),(1607,1391676062438187093),(1608,1112516666678870180),(1609,169880452333590),(1610,3246897202089997631510),(1611,11437733491712570310678),(1612,8892393620597171101872),(1613,1261056280014364703),(1614,35667112131297494145081399),(1615,16107700349),(1616,126456051982423),(1617,138554572243009),(1618,15033958525),(1619,8892375604549595300013),(1620,138553498501185),(1621,138554572243041),(1622,62871780364728738858016904),(1623,1139547060267761784),(1624,136355548954721),(1625,72241509008692407438663830),(1626,4888635188480499354405059534512278),(1627,35062427833538047675441174),(1628,35666780062882019718635542),(1629,3579064714901322113046),(1631,3837386693624247803957),(1633,1391660669074030645),(1635,9335174003169512136768),(1636,3579064714901322129461),(1637,1032552009588889071140385423413),(1639,41377211438326438974264015577463259281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695509,get4 s2695509 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695509 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198451986af11c1 0xcbc31d85930bf6 0x62428689b90662 0x2224369862d0812) (w 0xcc41c980e101ae 0x15d44dc88c1065e 0x122c45d86570a1a 0x10240c488b106ea)) (q (w 0x7b445b862d115a 0x122c458439380f2 0x1f6c1f885090b27 0x290c57f813b0296) (w 0x22dc25d885d0956 0x1abe2b98c048cc3 0xe4c45c86c99162 0x7b603c81ed116e))) (q (q (w 0x331c5c784cf0cc1 0x1b2445b43938812 0xe4c31488b90d2a 0x7b443a86551182) (w 0x7b443a83c900f2 0x331c51a41ed80f2 0x19244488cc90727 0x2cd21e4c07903da)) (q (w 0x1f6c370805b1596 0x198609d816101fa 0x2ddc25d84ab15fd 0x22c440e848b0cc2) (w 0x195425f87fb171a 0xf2445b8c0910ea 0x22ec448819f01c6 0x7b431786450c92)))) (q (q (q (w 0xa44451407980f2 0x2cc44d441ed81c6 0x1b6c389872101fe 0x228c1228a790e06) (w 0x18b42c085830522 0xa4c443863b0812 0x1e40f6c8bd03da 0xf262de80ce80f3)) (q (w 0x1606022834d070d 0x25a413345838006 0x1f6452281548cc3 0x206c41e840900ca) (w 0x982364c63b0926 0x229c36482b11986 0x16b444f81890aba 0x195c24682910812))) (q (q (w 0x153c27c84370842 0x1b2631684d300f2 0x16b44508b010439 0x195c24682930d92) (w 0xa4427c84370842 0x87603c854f09a6 0x5543ec8b3b199d 0x1674213875d0dca)) (q (w 0x15542ac889f114e 0x1084316821d1992 0xa4427c8409086e 0x284a10ec0790a9e) (w 0x266c63a81b70f6e 0x211c071895b0ec2 0x102431d84d3043a 0x2a3c0ea421d80f2))))) (q (q (q (q (w 0xa1410386710d93 0x17842f48a090502 0x297c1f585bd019e 0x1b4e32b88410ea2) (w 0x1dc458b83c309f5 0xddc3ae899b0dca 0x35c36981391406 0x22b42048cbb01c2)) (q (w 0x195c24688bb09a6 0x207427c84370842 0x97414a863b0926 0x8741c080790a9e) (w 0x10a209cc21d14a6 0x1b144cd89a90a2e 0x38c4ad87670ec2 0x2a521bbc62d0812))) (q (q (w 0x1564460838102b6 0x1e409c85551172 0x4e610e8393043a 0x18ec1bb84db0845) (w 0x2274245889682b7 0xdde24f815b043b 0xe06440848b0ec5 0xe041bb8c390439)) (q (w 0x4e414882930cae 0x21ea1bbc0790a9e 0x30e444083818916 0x195c1bb8555043a) (w 0x153c09c82910526 0x1c5407f437780f2 0x323c0da89a88727 0xf0e31686431812)))) (q (q (q (w 0x195c1bb8593116d 0x4e603c854f0272 0x2284149815b1109 0x192424f864500f2) (w 0x56e03c85550272 0x22841498c391109 0x229a1bbc6490c8a 0x181c302889f05ae)) (q (w 0x87a16bc2930c92 0xf0c441888b1306 0x153c336855905ae 0xa4c1bb86070c0a) (w 0x56e09c807902b6 0x156414a86551181 0x56c32288bb00f2 0x21d203cc1390c92))) (q (q (w 0x7b403c41398caa 0x56e2de85e880f3 0x199c3dc82f112ca 0x24ba0f6c86d0cca) (w 0x16f42f0421f897e 0xdde25f881085af 0x2f02045c08b03a9 0x149c19c8bab03da)) (q (w 0x159c288859d0a4a 0x145e07387c48847 0x14442ce8563174d 0x1b4e53f82648b27) (w 0x33a092c6430249 0x30d42944703840e 0x63c29447518a4a 0x157c60947a38682)))))) (q (q (q (q (q (w 0x73c1f585ea8f6f 0x149433289650672 0x164c3d247c58a4e 0x20242df89c48ff7) (w 0x153c3fa855f158a 0x157c49247f585b6 0x178c1fe859d10bb 0x216a443c54f0bd2)) (q (w 0x5e40bf855f17e6 0x1584407485b8a9e 0x2bcc30687c49113 0x249a3e2c59d152a) (w 0xb2c4b28b930d22 0x15844a1859d0f8a 0x229642f854f0a9a 0x222a456c55f1105))) (q (q (w 0x1f144a148e18ac2 0x217c2a7854d0ac2 0x27165cf85249307 0x24a44b285bf154d) (w 0x158434889351292 0x102a51ac8630abe 0x257437d878f0ba2 0x143431487210e4a)) (q (w 0x24ea53cc2450312 0x15642aa89550f8a 0x30da53fc54f10da 0x1f14415406f80de) (w 0x1a409f4acb9046 0x1834253413f8236 0x2042253c59d152a 0x1bf408786e30dbe)))) (q (q (q (w 0x16c15081c31066 0x199c12b87ef055e 0x86418689650476 0x124c49746fd90da) (w 0xbfc2d288331726 0x20ca580c86d186e 0x59c0ae892f0926 0x134c0d387ee8927)) (q (w 0x2e34419899102be 0x2c0418c84931022 0x1f1449d81890dfa 0x2514436894d0ad6) (w 0x1e412e829704e2 0x1a5410f41a78c76 0x1d5259ac955043f 0x10425aac05b0296))) (q (q (w 0x136c1ab84270b22 0x344621844709be 0x95c4fd81970516 0x2cd44088b5515c6) (w 0x239c4a68219061a 0x251414b864d0c5a 0x1d8437c818912aa 0x97431d8b13188e)) (q (w 0x138462145918812 0x1a544c84ae381ba 0x20cc17f8319166b 0x97414b859115c6) (w 0x1e447f81a712aa 0x15141448cb28b23 0xd6c2768ae38a96 0x24bc25d84ab0f72))))) (q (q (q (q (w 0x20445c686951066 0x19341868317043e 0x14442b3825d052e 0x20445c68b34973f) (w 0x152a59ac63b0926 0xc6417e828518ba 0x14445cf8b351757 0x25542c8893b0ace)) (q (w 0xa5c32688ff034e 0x69e03c894504ba 0x52c2c8ca450205 0x20cc0878811166b) (w 0x1fbc157805b0542 0x259411d866704ae 0xa5c3168409061a 0x552150c86d04ba))) (q (q (w 0x280c3f7875d0dca 0x2e34419899102be 0x18ec20484931022 0xa8458083188927) (w 0xa8631d825d052e 0x2bac2888b9f1755 0x153c24982a112aa 0xa5c32688ff034e)) (q (w 0x69e03c894504ba 0x12fc1ad848f11bd 0xbc40f687b90cf2 0x7b6259856b098e) (w 0x20cc0328c7d0fdd 0x15ac0f68811171a 0x21b420484370842 0x18a414688a901c6)))) (q (q (q (w 0xd5a0f6c0790a2a 0x20fc0e0832f033a 0x266c4b086fb0852 0x136c36e86db0dc2) (w 0x16c63a80ff09be 0xc6411a82190fde 0x21b4473894d0812 0x18a428a80e30c76)) (q (w 0x2bdc2698a74846b 0x2db405042a18276 0x1fbc1ff84ab0976 0x3fa247c05300b6) (w 0x20cc2478a75948a 0x24bc25f8811171a 0xa8411a830d0d2a 0x102431481ed12aa))) (q (q (w 0x22a4071894511fe 0x1e40d3888d051a 0x1d4043809a846b 0xffc25584bb0f72) (w 0x31d40a580530fde 0x2c0640880e315ee 0x2b8250eca1d18e5 0x4dc09a809b0166)) (q (w 0xfa450e8241010e 0x12ec3dc807506b6 0x2c0426783190956 0x12fc4088b8d1066) (w 0x22a431d8695125e 0x21b43e28955051a 0x159c28887a3102a 0x2f0c2f981208137))))))) (q (q (q (q (q (q (w 0x261c41984e10a2e 0x2054150809b05ca 0x102449d85670a22 0x22a431d88ff10da) (w 0x255204dc079051a 0x14540f6823515d6 0x22344a288ff0136 0x180a04dc079034e)) (q (w 0x102449d81a78312 0x123c60741ed8c5a 0x8d620484470ece 0x4dc09784e70229) (w 0x24bc11a80d10516 0x255410a834f0d2a 0x108c2888a470a96 0x2e34419863b0ace))) (q (q (w 0x7b40d4864d1022 0x251447f8311052e 0x261c4468ac50562 0xb6c4088b8d1066) (w 0x124c43682d905aa 0x1e404d82d5111a 0xa2c0d486c88137 0x62449d41158c9a)) (q (w 0x21b44b286fd15e6 0x32c40f6c297111a 0x288c41982ff0632 0x32e44464235852e) (w 0x108e02d86de8543 0x4dc04386038fde 0x20443ae84ed0dca 0x12ec10f84270f72)))) (q (q (q (w 0xc640f689550956 0x34406e883305fe 0x102411a892f0542 0xa5c249862d0c7e) (w 0xfb210fc079111a 0x1fbc1a7822f0b8a 0x1ee43a9814b10a2 0x12ac25d84271486)) (q (w 0x12fc408852f0812 0x8d6446862d14fe 0x1d7404386e50c05 0x12ac25d84270f72) (w 0x34409b84bf1022 0x7b44aa85b5046a 0x24bc41982ff0632 0x87c26784d309c2))) (q (q (w 0x29fc2048493052e 0x7b603c888d0c5a 0x14ca10fc63f1939 0x1ca44dd82750d06) (w 0x1434213875d0ea6 0x38c31f84090c52 0x15c43e24235833e 0x17bc605827a8543)) (q (w 0x13cc60b45c58be6 0xa844aa85b50b8a 0x67c10f82351276 0x29fc31f886d01c6) (w 0x7b403c8ae700f2 0x7b604d807911fe 0x32dc10fc7a11405 0x69a11ac62d0812))))) (q (q (q (q (w 0x2432341c62d0812 0x87c12f46c987fa 0x7dc316863f0812 0xac4446886d158a) (w 0xb6c408894d11ce 0x2594364425f85aa 0x15642aa89551276 0x62432f46fd90da)) (q (w 0x1b2449d86750cee 0xb2c436840912ca 0x197e16a888d0c5a 0x323c3c281a118f1) (w 0x6862da862d0812 0x123c3f786e30dbd 0x1e1418880850e36 0x68406880e1026e))) (q (q (w 0x97c267865f12aa 0x124c5c68833130e 0x24bc37e862d05b2 0x21b456281f7046a) (w 0xb5416d8811111a 0xb2c4a688e70562 0x1e447f809b03da 0x229c150889e8137)) (q (w 0x24920d0c83d112e 0x24b447981ed8542 0x45459a8808846b 0x8dc02d866704ae) (w 0x19418c87e912ca 0xa84565816305fe 0x13b4659854484bf 0x12ec2558ae906b6)))) (q (q (q (w 0x20c4288816305fe 0x260c326825f1272 0x15842af854f0c3e 0x1fec568425f8ab6) (w 0x2652249c55b11ee 0x8d232fc31f063a 0x216c434467584be 0x1a4433a46fd8ac2)) (q (w 0x38c06e81a10926 0x1024210884d01a2 0x93c37e85610abe 0x222c15088ac8ceb) (w 0x1e8637e856110f6 0x22223e2c28d0341 0x12fc3db88010542 0x1bf42b0855f046a))) (q (q (w 0x6861e181a08ff7 0x1943f48c7d0f6d 0x187c20482a11596 0xf0e26984e10a9e) (w 0x1bf433a84210926 0x2b8a3dbc24f0abe 0x12ec2558ae906b6 0x20c4288816305fe)) (q (w 0x97a42dc64d1272 0x68442d87b701a2 0x260c27084d3046a 0x153c20484210926) (w 0x1bf42ad85610abe 0x68633a84cf049e 0x157c37e83c30ce9 0x12ac626425f849e)))))) (q (q (q (q (q (w 0x82610482410976 0x12ec1208b6b1841 0x10c0268a1d019e 0x4dc059874906c6) (w 0x1fec08b8209026a 0x58c3d189870632 0x24e44188511102a 0x156c2a7898304be)) (q (w 0x13840d087a1099e 0x1bf433a84d3046a 0x45e127855f0ac2 0x2bcc0b1898718b5) (w 0x2b444118511102a 0x156c2a788f70f4a 0x38c3e242098dfa 0x134c11a8209022e))) (q (q (w 0x1bf42b0855f09c2 0x93c0d087a10cea 0x202c4b287f4822f 0x68616d82cb101e) (w 0x8264b285bf110d 0x21344528a35043d 0x1084249861f0812 0x93c2ad865f03ee)) (q (w 0x2214104888a843f 0x156c2b08691043e 0x108412784930dfa 0x144433b8be2843f) (w 0x153c45282091272 0xb5456282cb05b2 0x68410f84d3049e 0xb2c16a8ac50926)))) (q (q (q (w 0x156c37e81170562 0x93c210855f0ac2 0x24007873a822f 0x37462841a18026) (w 0x45c04d420981c6 0x45e57989648137 0x178c33285bd15fd 0x7ac0f283b7152a)) (q (w 0x14442938be30a4a 0x22e446088bb0b3a 0x153c2af85610ab6 0x87e1ad83c883d7) (w 0x1e446181eb049d 0xce44fa41eb8136 0x56e1f5815a8483 0x93a12fc5a30bd5))) (q (q (w 0x26c03c88c30abe 0x16fc1f585e08787 0x2bcc33281d515fe 0xf262ce8841152a) (w 0x17842f183730e05 0xce41e482dd0b7e 0x22ec28888150a4a 0x153c420855b1162)) (q (w 0x93c1e188b90b3a 0x7ac03c809b1186 0x1e404d88c31386 0x87a04dc69900f3) (w 0x12cc08a8b0d0512 0x98412182b9100e 0x109c3ae86c51466 0x169462a85a30ce2))))) (q (q (q (q (w 0xfac16b411590ae 0xae440384c7161a 0x109c3ae86c504c2 0x20a408a86790cca) (w 0x26c4408189174a 0x10243228375052a 0xa6c03c8629060e 0x173a08ac079060e)) (q (w 0x7ae60c84270572 0x10dc210848d09f2 0x21ec03c82d78812 0x23fc43d89d90312) (w 0x23fa08ac629022a 0x24921b9c5690ad6 0x24ec32283750136 0x220208ac373022a))) (q (q (w 0xac4204809b034e 0x69e32283750c52 0x22321e1c23314c9 0x69e15881a70d06) (w 0x19141ba86991249 0x1e408a81a71276 0x18b416b89d8822b 0x23d40c4807910f6)) (q (w 0xdcc08a88ff10f6 0x69e2de8bae822b 0x2ab2103c2070bc5 0x1b143c187410f36) (w 0x26cc3ae87590492 0x26e41978331084e 0x102431681890a1a 0x2c4c3b082d78aaa)))) (q (q (q (w 0x1024492892711a6 0x7aa1e4c5cb0cda 0xf2424588f50312 0x18ec20486570136) (w 0xf2632480790c5a 0x23d40c4809b03d5 0x45420483c90aea 0x1c420f5c0790c5a)) (q (w 0xf26174855514f2 0x1e418381eb0529 0x195c2458c8483d7 0xa542ba80790c92) (w 0x1e418381eb10f6 0x124e2aa8c4483d7 0x17042f045cf8f06 0x81e10882068cbf))) (q (q (w 0x2c4c3b0866d05ad 0x239c2e582d78812 0x24ec08a894503fa 0x17aa08ac1eb111a) (w 0x2f8c293837f03ca 0x15bc2888b8503d7 0x14445c289d91746 0x2ed454a41fd8ade)) (q (w 0x15bc2ce86050c0e 0x15bc0f5852486ff 0xc240a6880683d7 0x7dc10d82eb059e) (w 0x183454a82b10f4e 0x234c42b892903d6 0xdfc32b859d0d5e 0x29da10dc2b70ade)))))))) (q (q (q (q (q (q (q (w 0x17241ef80d10262 0x3f4081810503ee 0x53408c87850bc2 0x208c28184fd0572) (w 0x23e446388f31832 0x26c64d82010436 0x1cbc37286c50dda 0x7f420484270eba)) (q (w 0xdfc32b84210b3a 0x45403c862d0ade 0x1abc6428078820b 0x4541bf810510f6) (w 0x2f8c0f28526820b 0x1e4183829a822b 0x65c0674105820a 0x199c5a481d48263))) (q (q (w 0x18345d3421b8c1a 0xade2b7859d152a 0x2e02167c09b125d 0x2c2c03c42eb8ac6) (w 0x155465f43df820a 0x1bb634b80788ceb 0x1c0e32283751391 0x18ec47182d71285)) (q (w 0x1a5c49c42d78dda 0x1e4082870305ae 0x19141ba42d787be 0x16c0a9875486eb) (w 0x1bb636e815487bf 0x30e43578649114d 0x1a5c28a8949125a 0x1e44e4809b00f2)))) (q (q (q (w 0x111216bc10505ae 0x321c03c470393a6 0x30ba16bc2d7020a 0x6a4182472f8dfe) (w 0x1d561a48750860b 0x98a3c2cbc30db5 0x4144e342638306 0xc12082c2d700f2)) (q (w 0x129420f43058c9a 0x95c3bf82af0172 0x12960168af08173 0x28ea3d0c47f13d5) (w 0x15ac10f47a78c96 0x1ede2aa8858843f 0x30023e2c64311c9 0x18f454347f58c42))) (q (q (w 0x21363108bfe8ff7 0x69a42cc64d1691 0xc8446841a78ad6 0xf9e0ed83e68643) (w 0x21523fec61d0ff9 0xc7419a485588de 0xcd62ad8c10863b 0x1c4242dc64b13d9)) (q (w 0xc7c51547118c82 0x174631485d0910f 0x2bda2a8c46d0aa1 0x18b44f2488988d6) (w 0x23463218aee914b 0x1d5a1abc31f06ad 0xc7c1a847578c4e 0xd463218516863f))))) (q (q (q (q (w 0x210a28bc6410b89 0x68c0fd45c588d6 0x14f62aa853c83f7 0x29f2421c6431425) (w 0x62420548e58c52 0x1d0631f87408817 0x1ad20b7c63d02dd 0x155453c46b58c56)) (q (w 0x7ee32081fa9307 0x28424cac46f18a5 0xd3c1c145838b06 0x26e614782d69367) (w 0x1e41ba86991139 0x12ec32e49d3912e 0x25842c2800093cb 0x3843a98331065e))) (q (q (w 0x109c3d7834f01ae 0x19e42c688df1486 0x18a431d84090842 0x197c32e45858a1a) (w 0x161416e84ab0cee 0xff432b86051622 0x20f424f825d0aea 0x1e425f87f9029a)) (q (w 0x227c2aa8ab1113e 0x2fe454a458580f2 0x181c55889eb8b3a 0x16142b986af0c0a) (w 0x26c44e821d00f2 0x26e44b89d31142 0xd6c10f858302b5 0x12cc2638b0d07d6)))) (q (q (q (w 0xd5a2c1c3750ada 0x1b6c26d89630082 0x25ac44483c7065e 0xba40a68a1f18ce) (w 0x2c2a020c62901c6 0x249402088070b06 0xdd4494852f0842 0x73a1abc0790d32)) (q (w 0x2e1417586650672 0x19142ce89eb034e 0xd5c58585110ada 0x73e03c809b06ea) (w 0x67c314840504e9 0xba42048927124a 0x202a1abc0e30d32 0x10649f89330082))) (q (q (w 0x101609d84cf1729 0x1f3a2c1c6971285 0x54c0a684cf1896 0x1d944b58b890276) (w 0x67c13a87270dc6 0xd5c24584bf0082 0x106071807905d2 0x17ac2f0820b03a9)) (q (w 0x100411c82df15e6 0x24b43f388070b3a 0x25ac34b8153029a 0x67c13a87270dc6) (w 0x1a64174892710ae 0xb7e2b9807901c6 0xd3c3e783ff0715 0x20fc0a9814d00a6)))))) (q (q (q (q (q (w 0x1b8c3b2896b01fe 0x160c0cf82750e4e 0x181430384bf13d6 0x15cc16f848b0d5e) (w 0xba420481cf0082 0x10604d80e300f2 0x73e03c86991831 0x1b6c4b185ed1485)) (q (w 0x1040e7814d12d6 0x26c174840901c6 0x10616b89b900f2 0x26e1f585c10bd1) (w 0x1020e7c5cf0e31 0x1bec205404188d6 0x10e429a42d79376 0x18fc390878b04ea))) (q (q (w 0x416235810485bf 0xd5e30286110515 0x24ba21cc4e718d5 0x10416745838d32) (w 0x16162b8899c859f 0x56c50483ed0479 0x13f43dc85bd06b6 0x94418284bb0956)) (q (w 0x176c1f6423d87fa 0x12ac27e87b9091e 0x1fbc0b0837b0976 0x10e4284430580b6) (w 0xb7462b437b8976 0x12943d78b690b1a 0x7140b08239065a 0x14c02d834f0fde)))) (q (q (q (w 0x1b944b081030882 0x1024213875d0ea6 0x12fc31483fd10da 0x10dc2108041020a) (w 0x8f44a2850d0aaa 0x171406888a9060e 0x1e45d288330c76 0x7160208105059e)) (q (w 0x1d7437283050205 0x18a420481c5084e 0xb3c03c8ba51066 0x16c2c841c58082) (w 0x7141bd81610fde 0x1e42048ba51066 0x10431482cf07fa 0xdde0a68376838b))) (q (q (w 0x14d419781b318e1 0x40c28685550002 0x1b944dd8945162e 0x10fc3ae8753047a) (w 0x109c06880d701c2 0xc1c47384091486 0x22a4082825d00f2 0x142418280410c52)) (q (w 0x40c02d87ef02c2 0x1024213875d0dca 0x133c31483fd0c76 0x714270883309b6) (w 0x104167807906ee 0x75430688148003 0x82c16e8af3152a 0x1b242ce85710bc2))))) (q (q (q (q (w 0x21b41fe80011276 0x23fc16781050082 0x10403c89c70082 0x1a643368c6e8003) (w 0x386020800100f2 0x258c16e85ed094d 0x1b7436d820b1336 0xddc2ce896b0bc2)) (q (w 0x10241fe86c90ae2 0x24bc174810510da 0x403c80e30d32 0x271c02080e11276) (w 0x10447f804100f2 0x10636c85348003 0x1b6a070c14d01f9 0x28440ad41058d8e))) (q (q (w 0x112a0e2c56b043e 0x11ac000423d86a6 0xc0e280088003 0x7140228386859f) (w 0xb3c1a68a5f043e 0x17040ea430587d6 0x265c2ff875e86ef 0x20da1bdc0e30c86)) (q (w 0x15221f6c19f16c6 0x1c0c4fe444b8b66 0x123e32184e101ce 0x22c2252c6970e85) (w 0xaf418444a79392 0xc262ad8926857b 0x4234869300f1 0x14445d982ea8003)))) (q (q (q (w 0x16464d1892680f3 0xcaa2e7c0131041 0x176e00780130012 0x200a26fc4df110d) (w 0x324c13345ed897e 0x1faa06bc24901ae 0xdd44824611935a 0x16740f546c79222)) (q (w 0x12320f5c51117be 0x12365ef859d15b2 0x16742468b6703f9 0x1b1a0fec5650c8a) (w 0x1236322856d13d2 0x8ec56285bf0bd1 0xd0c35e470380ca 0x149408a85e3095e))) (q (q (w 0x1af628885630b3a 0x74a3c5c23b1849 0x1b7436d89ad12c2 0x1ebe25b892e83a7) (w 0x243c3f1856b0e05 0x1f8c3c588028e07 0x157c308478b921e 0x13b404381368fd7)) (q (w 0x12ac25d89bc9113 0x14442b389de932f 0x4dc1e880a0933b 0x13043dc49a3810e) (w 0x12dc2f649b9895e 0xacc15f87068bdb 0x274e12b828a9393 0x24ea4f6c62b16e5))))))) (q (q (q (q (q (q (w 0x27d62a785670c22 0x11142f8840f0cc1 0x9c424f84d305de 0x914321827b033a) (w 0x258c4b08bc70cc3 0x38c36e86db135a 0x27a2501c46d129a 0x12344794a138ada)) (q (w 0x284e3228a12943b 0x23fa50fc23b0bd1 0x4c1924a2388de 0xd1c1a183a3001e) (w 0xd1e0a587d68687 0x2942173c24505cd 0x13043674a2b81c6 0x103c0724a35895e))) (q (q (w 0xbcc0cc89f681cb 0xec41e9800e9477 0x29460c4851a8763 0x27b2532c245047d) (w 0x62452c4a79935a 0x2b1404d89b894fb 0x21b415082cb12ca 0xc546364a878ae2)) (q (w 0x296218acac50cee 0x624315853d0b9a 0x1a44658453d8a1a 0x29660cf872a8b9b) (w 0x38c122819f0e01 0x2ab653c87208e03 0x2a1c49d4ab1848a 0x258438f82649597)))) (q (q (q (w 0x3f436e86db135a 0x1c7e12280e3029e 0x23c2f383d1026d 0xf464dc86770b82) (w 0x9c456cc25d052d 0x25c42f8826495c3 0x1b6c4d68961088a 0x3745e28ae38dba)) (q (w 0xc541f588fe95d7 0x2b2a18ac86d1372 0x25844b888ff13da 0x2f1436e86db135a) (w 0x20cc262881101ba 0xa2410b4acb89a6 0x23c2e083d115df 0x2b1417f89b9062a))) (q (q (w 0x23e43682cb12ca 0x1fba18acae301f9 0x2c541f343d18dda 0x18444f68b55048e) (w 0x2a1c53f893b0312 0x1de427d83e511fe 0x1b6c37289ad1376 0x172c33681550dba)) (q (w 0x1fbc2628811029e 0x2b2c17f808f16be 0x11b44a28ae11152 0x23e269863b0b9a) (w 0x134c31d8aeb1065 0x91e16d88110562 0x1fbc1f2c6e302a9 0x6a41308a890e36))))) (q (q (q (q (w 0x1c7c49d88a90312 0xf9e2df825d0d7a 0x1e62ce856300f1 0x20444b283e7048d) (w 0xac416d82cb158a 0x91e269886d0c76 0x313c315818903a5 0x97435e80dd1276)) (q (w 0x1e7461881c683a7 0x17e434282030b76 0x4ac22184450796 0x26b437887650f9a) (w 0x1c8439387290212 0xbd4073897517da 0x74c4084203848a 0x74e2698833098a))) (q (q (w 0xf2e0718a0301f9 0x26e40cb89e302b5 0x23fc1b980d10516 0x1bec4f6824312e2) (w 0x1b6c37089ad12c2 0x1fbc02d81550dba 0x22a432682ff16be 0x53c49d81890796)) (q (w 0x1314408825d0d7a 0x134c047824703a6 0x2962047c5cd08da 0x1a4404741d381ce) (w 0x2aa4393408f96a6 0x1c02121c0e7178e 0x5041014247829e 0x56c4dc420389a6)))) (q (q (q (w 0x4bc25181368797 0x2ef21f3c0851346 0x1ed43d5872912c2 0x157c251c6350ca6) (w 0x2cac32945bb8c3a 0x38c37a46bd8a2e 0x16e42db8b4e8ddb 0x1f3434286b10256)) (q (w 0x16402a805b0de2 0x1c9c39485f9081e 0x67c51e848f0756 0x2b9c1d5c0dd05ea) (w 0xf2a2dbc83311ce 0x1fbc11d88ff06e6 0xbd45e186db0dea 0x251457380dd09aa))) (q (q (w 0x20cc0a084d50b6e 0x17345a984c51022 0x1a44446846d0c76 0x8ec6564141811e) (w 0x4043f7805302be 0x23fc36d82f10dea 0xe7c071819f0e56 0x1b943bc84fa85e3)) (q (w 0xfac1f98a770202 0x17a21e5c0e307c6 0x4c439543f386e6 0x112436d85dd069e) (w 0x199c02d86f50cf2 0xfcc11d89650fde 0xbc44a285bd0796 0x53c14688a901c6)))))) (q (q (q (q (q (w 0x2d4c16a89b909a6 0x131440881410b9a 0x23c348886d111a 0x1c7c400408f88da) (w 0x3740a383148263 0x4c665081311036 0xc5407e85f7135d 0x90e17a82428283)) (q (w 0x1e1c178c6c513d9 0x91431581890926 0xf2e1588140862b 0xfce40489350405) (w 0x91c3f981470755 0x127c3218437144a 0x24fc101444984e2 0x80e321882d1016))) (q (q (w 0x16de5e2871513d9 0x208c07182451002 0x17741f9882a8bbb 0x190c22482031426) (w 0x25c2101c5cb098a 0x37436d85b712c2 0xa443fc43f3989e 0xa4440d43f387e6)) (q (w 0xfce21b8a2507e6 0xfcc224c291113d 0x15d44f442038406 0x80e262820287e7) (w 0x1494158860d1529 0xa440fe84310262 0xdfc26289e90cae 0x2894101859d0ade)))) (q (q (q (w 0x15c3594131886e 0x76c1778705045a 0x6fc3e280e91476 0x1554558831513ee) (w 0x190c0cf86b510c2 0x624138849f048a 0x6fc02c840a80af 0x1ad40c485550f1e)) (q (w 0x91c13d88090e4a 0x38c1228643033e 0x53c64989ec83fb 0x16de499880b0407) (w 0x177650982031001 0x258c4b086611785 0x3f436e86db135a 0x24d440484d3029e))) (q (q (w 0x38c0fe85b70bba 0xf9a0fec4c5048a 0x55402987d90626 0x34438d86e30206) (w 0xf2c130898712ca 0xac416c82cb158a 0x134c41e84f9086e 0x5543ec43cb829e)) (q (w 0x18444c386dd16be 0xf2c33c858d0b4a 0x1814324883d0ff2 0x225a1e5c5550312) (w 0x17761f985b78522 0xf2e0fe84490796 0x1774330c64911b9 0x7f626281fd0796))))) (q (q (q (q (w 0x17ac2f183d30011 0x2a5416c83110322 0x10c4292852d0c1a 0xdfc25784c10cae) (w 0x4c21e5c59d0ade 0x21ea098c3cb03fa 0xeac0fec8851426 0x51c423863b10ee)) (q (w 0xeae269808f08da 0xb6c56282150041 0x100411c80650bd2 0x1f5c260815f0476) (w 0x21ec36d85750dea 0x38c41c819f0e56 0xeac40c884703fa 0x23c236813109a6))) (q (q (w 0x7f613882948263 0xfcc51842158262 0x85436a808f0c92 0x10c429241318262) (w 0xc542e9853c842b 0x17f402043ab833e 0x152a020c75f04f6 0x131440743cb992e)) (q (w 0x284c47e43d3848e 0xf4e31d83d31286 0xf4c218c291114d 0x23c23686951182) (w 0x27cc27c81311616 0x180402041318262 0x1b642a4404186f6 0xf4e149865486f7)))) (q (q (q (w 0x1a541e982931181 0x23e098808f0d32 0x23ca098c6990ca9 0xf4e2e085e707d6) (w 0x215c1888677158a 0x2d7c21187e68a7b 0x20a43da82ff0dca 0xa5c23789950ca6)) (q (w 0x13044038b0d0a7a 0x217431084c5095e 0x18ec0478881125e 0x2f3c1304297896e) (w 0x13041e98b0c8847 0x16741888ac5095e 0x14542e5823510ae 0xf6c2f343d390ae))) (q (q (w 0x2b144b28c6c8a7b 0x12dc1e942cb8596 0x24ba14bc08f052e 0xa5e14b808f1396) (w 0xa5a1e9c05b01f5 0x19ec5fe4297896e 0xa7e44e8927053e 0x20a43f3898716bd)) (q (w 0x174e42b813d0296 0xfac0e2823b0105 0x14c02d88f30fce 0xa7c07185d30202) (w 0x1314403828d113a 0x1ed43728b0d05aa 0x11bc32987ab1376 0x249430e8693116e))))))))) (q (q (q (q (q (q (q (q (w 0x20e31a808f10ba 0xa3414f81a711e5 0x7341a586050c1a 0x1eac4dd80830392) (w 0x1304586846f0ca6 0x217431a8857095e 0x1a4c45b89250c3a 0x20e047892f052e)) (q (w 0x215c2e582d50469 0x24bc04189cb0a2a 0x128a041c297011e 0x39e07384e105ea) (w 0x2c32041c4b70105 0x10211ac4af0982 0x2704497404181c6 0x102041c083011e))) (q (q (w 0x1a4c4e14041833e 0xa7e3478868852f 0x18621a5ca39178d 0x12dc04144a38506) (w 0x174e148889c8107 0x23ca2eecb0b116d 0x18fc02045e3811e 0x67c558827a8cab)) (q (w 0x18fc07182450d67 0x249c14988810db3 0x22740008651091a 0x86461746f58522) (w 0x8d41f585e90716 0x2abc29a85b3069e 0x9d439286fb0f1e 0x1434244857505d2)))) (q (q (q (w 0x22dc0718b0b033e 0x1234493863f0dea 0x178c49280010ca2 0x2c2a380c08f0106) (w 0x1c0444e864907e6 0x178c49286f5116e 0x64237ac08f0106 0x2efc01785ab04da)) (q (w 0x182464887018a4a 0xcf42b989e90c0e 0x20c2f184890dea 0xcf438089de8bc7) (w 0x181c3048555124a 0x287424489e9124e 0x42f1854f11e6 0x20e0418651011e))) (q (q (w 0xca2047c5c90bcd 0x156447b45e38746 0xbd41f646f591fa 0x20e25b808287db) (w 0x21f2380c00111de 0x26542f64705851a 0x17b600080831222 0xbfc18c82b104c1)) (q (w 0x8642f6882502c6 0x1b1437f81890386 0x244431a86530f6a 0x23ba2f6c0010106) (w 0x1a4c459471f8002 0x1de6347890e8ebf 0x19f6468867d10a1 0x9c43cec25d0529))))) (q (q (q (q (w 0x21462de89968fe7 0x241243bc3ef0595 0x404188d18d22 0x24d62ae83aa91bb) (w 0x4183890b00ad 0xc144de40578106 0x80c40184c70966 0x24245ef846501c6)) (q (w 0xa4444c8057048a 0x243c3c4829310fa 0x241c46e89110d2a 0x20c00089050e02) (w 0x195c2328246860b 0x2264401887d06fe 0xa8414882db05aa 0x20c4888573109e))) (q (q (w 0x286c31f87010002 0x286a123c0010106 0x91c484829303d6 0x1c0418288d11222) (w 0x283c0418001120a 0x91e0418001120a 0xc165fe867b0a91 0x7141ad808d07c1)) (q (w 0x13b4182890910a2 0x20943d589bb132e 0x157c23780e70ca6 0x91c38083fd0ffe) (w 0x20c000863b120e 0x15c43e408d84e2 0x244436382931212 0x91c27c8701011a)))) (q (q (q (w 0x20c00089070b96 0x1d0410c8b2c80af 0x9243cd82b10632 0x9840b182ff0c02) (w 0x265441289ed1996 0x20ec1d684bf1006 0x157c465866d0f6e 0x91c148891108de)) (q (w 0x20c000818912ba 0x30dc627878a811b 0x1c0c0b48239104a 0x15ac2f6805b0fc6) (w 0xff42e5808d1212 0x1b1437f86e50f5a 0x194c3d589610f6a 0x18ec3ff884f08de))) (q (q (w 0x226414889110abe 0x241c380824700ae 0x226438280830002 0x15e041800100ae) (w 0xa8436482311589 0x20c4278057011b 0x15e12387010002 0x243c073c68f1221)) (q (w 0x926041800100ae 0x242414983ab10f9 0x190c1248651091a 0x157412384f90e02) (w 0x402b890f120e 0xa4407342498106 0x243c12480e79132 0x926041800100ae)))))) (q (q (q (q (q (w 0x20c00080570ef1 0x4f45bb8824860b 0xe2c02980fb0276 0x14dc1a7899707d2) (w 0x1c94393878f0dc6 0x2a5c401824504f6 0x156425f887d01c6 0x122c4848293033e)) (q (w 0xc1448886c70ae6 0x91c27c87010c86 0x20c0008057121e 0x15c48780e70492) (w 0x1d7c02bc0830002 0x1782073c0010106 0x14d42d9834f11be 0x9d4392878f0a92))) (q (q (w 0x243c3c483fd01c6 0x14340cf869705d2 0x1b1c24589090aaa 0x1c0432180e71222) (w 0x15c459824709f2 0x9260008083120e 0x192432b86970f11 0x226407389110916)) (q (w 0x22cc12387010492 0x39e041800100ae 0x1a5c48789eb06fd 0x15cc35786050c0e) (w 0x22cc07386931222 0x1c04041800100ae 0x8cc0104057848e 0x163424940838392)))) (q (q (q (w 0x56e2b5815a81cf 0x82123c3371619 0x1af20f8c09f03e2 0x20a124c5b5033e) (w 0x10fc1e54083810a 0xf640504305869e 0xe3402383828757 0xfac1fb80088797)) (q (w 0x10fe33e87aa87b3 0x123622384df0889 0x37426fc13d0201 0x7e611581f88a6f) (w 0x1cd22f6c2f91499 0x19f600780090026 0x1af6209847908b1 0x254449484b71215))) (q (q (w 0x1b1e343869108e6 0x2fac380c57511f1 0xa4445e86971292 0x1b1e23286c7129a) (w 0x22f434b87011291 0x193c24082910cae 0x1a6414888bc8e03 0x194a380c7011252)) (q (w 0x4f44174703963e 0x24a409d89b7101a 0x1e04272867c8e0b 0x1d0623f84bb172e) (w 0x3445a8854f1791 0x19f430f846106b2 0x12ac25d87351216 0x14041b08b3f096e))))) (q (q (q (q (w 0xff423f87050e82 0x2544494894911f2 0x18c434386910d1e 0x19f63638701129a) (w 0x246a363c5bd1591 0x109a33ec8a30cfa 0x11c407e470193ce 0x6660cc878c8e0b)) (q (w 0x244c49e81bb1201 0x182c54747419262 0x1c5c337475f8c0a 0x1c5e161862704ca) (w 0x1b4a3c4c63d17cd 0x1a5c48f46d38c4a 0x1e3606d8bc88f17 0x22d23ffc68f123d))) (q (q (w 0x15c481480d8d26 0x5f40bf8618905f 0x18c402d870290a3 0x21f4000887e9147) (w 0x234631089949197 0x21de54a859d10ed 0x213a46ec35908b1 0x4ec58b48df896e)) (q (w 0x1cc44778333172e 0x1cc62e58ccb0f32 0x5a4284847f11dd 0x243c0fc87e307e2) (w 0x17fc28e83ad0e62 0x1b144ae87eb13da 0x1ed43d686e50dfe 0x157c31581890ca6)))) (q (q (q (w 0x1fac36e43ad89d2 0x19e402d858d01f6 0x5a4189860f0fc6 0x142406884590276) (w 0x23bc1f4846106b2 0x265c27483ad08ca 0x21f4488864f0c62 0xa4425b8903120e)) (q (w 0xeb602b828d0cda 0x116430788770ef1 0x11fc4cb84e906b2 0x2442398c8ef0c9e) (w 0x237c48187310522 0xeb625b83ad00ae 0x179a398c47311fd 0xa44490479987ae))) (q (q (w 0x237e000847310ef 0x246448b80790541 0x156c2af88f1123e 0x1ecc31886530ac2) (w 0x21fc31688530dc6 0x8ec5a147b38002 0x15842af891f122e 0x8ec486493f8a9e)) (q (w 0xc4404e88d8921b 0xffc48687fe813b 0x40c02d87e511e2 0x248446f828d0f66) (w 0x24361d680010522 0x5d2457c8af13d9 0x23c41ff893f114a 0x1ecc081805b0fca))))))) (q (q (q (q (q (q (w 0x2b6c148892111be 0x4146887f121a 0x269c3ef43ff875a 0x266c04e83190562) (w 0x18b442986530f5a 0x40a587e50276 0x24fc201891e813b 0x2484318809d0ac2)) (q (w 0x1f9441382ff0522 0x12fc402814b027a 0x4146887f11be 0x245a04ec3ff075a) (w 0x15842af891f0b3a 0x245c2ce87fe87ff 0xa3443f87ad0fd6 0xeb4000809d0b1a))) (q (q (w 0x21fc46f83ff02ea 0x2741d68001051a 0x2761d6800110ee 0x24ec14686111119) (w 0x23721ffc58d0b56 0x23fc3d9c4e908fe 0x1b744cd8427080e 0x32bc408814b0206)) (q (w 0x2234316805b097e 0x1fbc32783ad051a 0x23fa3f5c09d0522 0x32bc274850908fe) (w 0x12ac3f5816907f2 0x7021fcc09d0522 0x2554159822b0336 0x25140fb8c1b027e)))) (q (q (q (w 0x18444fa81d51276 0x19e4157858d07fe 0x30c4373886d11ce 0x7dc09f4611935a) (w 0x30da09fc2b1158a 0x4fc33c861107fe 0x10ac1968385004a 0x1b9c4cd86b70df6)) (q (w 0x3ec36e86db0dc2 0x22343f7862d00b6 0x5a44c8801716a2 0xca414681130276) (w 0x3cc3078617080e 0xd8459f850901a2 0xfa423083590f66 0x32bc40883c109d2))) (q (q (w 0x12ac18384f9097e 0x193c13880010cfa 0x1cc4232886d11ce 0xeb404e829107f2) (w 0x2cfc5a8832883ef 0xfa41ac87b306c2 0xd86274864f08fe 0x7dc2a78caf11fe)) (q (w 0x7de04e829110da 0x23d430f8bdd10f5 0xeb414684730f4a 0x2f143e843f983ee) (w 0x1b945e48b8b0f9e 0x1c0a1ffc6530f6a 0xa3443d461194ee 0x1ec458e84268d6f))))) (q (q (q (q (w 0x187c37c86fb1336 0x50c46c87ce8dc3 0x3ac4288257027a 0x65c01e83570516) (w 0x9c438180ff0382 0x86432987b50dca 0x8ec34788fc807b 0xac418c803d14ee)) (q (w 0x1804203840d0fbe 0x266c0c38bf7084e 0x18c432987ad114a 0xf623986e10c3e) (w 0x2f24400813d1045 0x344079863106af 0xeac23147b18c3e 0xc340d084e907e2))) (q (q (w 0x101c381861100a6 0x194c3d6899b084e 0x193c3d8803d0c62 0x27425584bb0d6e) (w 0x11cc00084bf0c3e 0x20b21d5c3ad03ee 0x30dc01f85ab158e 0xbfc138881701d6)) (q (w 0x3ac09e8c1881d7 0x2ac19685fd0756 0x61c5fb8425084e 0x22944cd89bb0302) (w 0x194c1ab87ad0f56 0x1ec401e82ff0c62 0x187c04e864f09f2 0xfe425f81f708e6)))) (q (q (q (w 0xf635b83ad0002 0x3ae56885931521 0x4ec0b486310c21 0x11cc1fc80eb007a) (w 0xeb40fb861f0842 0x3ae4518150807b 0x1ecc06884071485 0x12ac25d80eb08c2)) (q (w 0xf430f809d0c9e 0x4ec0fb83ad08e6 0x11fc5ba40eb82d2 0xd5e02d8c0282a3) (w 0x208425f8bc50029 0x1ed427580d10dca 0xca4329845908be 0x4c004863115be))) (q (q (w 0x12ec0a883a3001e 0x187c32784ab01d6 0x11cc04e803d08fe 0x253a075c1f7075a) (w 0x2ba461f832515be 0x11fc00780130012 0x15842ad84bb0757 0x12ac2a786fd06c2)) (q (w 0x3ac04e803d03ee 0x24842af8916807b 0x247400089bc813b 0x7de309845881d7) (w 0x9221d6c4e91799 0xfc62ab863d01a2 0x11641fcc4eb01ed 0x1ade23f864b133e)))))) (q (q (q (q (q (w 0x208437ec2f51479 0x1ec601e876b09d6 0xfc40b18b9715d1 0x12ac3d8845b01ee) (w 0x1dac35b876d08fe 0xff457443f1807a 0x194c2a785570706 0x187c1f889630f56)) (q (w 0x26f43b5863d08e6 0x1db423f84ab096e 0x117a1f8c03d0d6e 0x191c22c83f987f2) (w 0xc941ce83f10f72 0x11fc2558adf007a 0x1e2439186e887e3 0x20443f7888d027e))) (q (q (w 0x127c454894d1066 0x188443e413f85aa 0x12dc3bc46b78c3e 0x1c8e2398bc88dd3) (w 0x4fc25b86b70dd2 0x1ba616a84bf007a 0x153c2b887798cf2 0xe141c5834d0a46)) (q (w 0x2774068862f0c8e 0x12dc09d816917f6 0x54427484610f66 0x5cc55c800f0782) (w 0x11fc2558adf07e2 0x11840b180f687e3 0x1ec600683a302a2 0xf409f86310dd1)))) (q (q (q (w 0x15cc2b88679097e 0xe2c1a685230a9e 0x5a44ee80d1070a 0x54427484610276) (w 0x5cc55c800f0782 0xfc430784130652 0x12ac01e87b115be 0x1814476413f88fe)) (q (w 0x1ba6239870287e3 0x194a09fc4bb027d 0x2409f47b188e6 0x28a423047d18026) (w 0x12ac3e847df82a2 0x1fae00180f68fa3 0x118401e8821827e 0x1de2428c15102c6))) (q (q (w 0x1ecc2b885230c0a 0x14008841b069a 0xe142a7863110a2 0xfa41e086510716) (w 0x5a40b1813b096e 0x34423f835902a2 0x1e223bcc7d108c2 0x21f444c88250dae)) (q (w 0x15c37546d7896e 0x3d4077832490a3 0x228e161884c90ef 0x2392464c4751191) (w 0x2dc407e8103006e 0x2860b480a0806f 0x1162131c2c104c5 0x1d0a46ec60b0c2e))))) (q (q (q (q (w 0x1a4c3a148df8d1a 0x226c000889891db 0x24fe2b28528921b 0x152a1a5c2450695) (w 0xd7c4b8c17b02fe 0x21fa4bac8530c96 0x15bc387499580ae 0x1cf415181c68e1f)) (q (w 0x210409f88708547 0x1a44349868710ae 0x6f24cbc0070022 0x1bfc0c2849303b6) (w 0x268e3d6895d0f6a 0x9dc01c80a9184d 0x7ec0ff833504ea 0x1bfc394819f0c6e))) (q (q (w 0x7ee09d8b948153 0x34003801111bd 0x9de2b98bea83ff 0xbaa4d7c05710e1) (w 0x344d242eb8b3a 0x1d0a4d2c17f02f6 0x3400380110d3a 0x5e42ce852a9387)) (q (w 0x1a4442b49e382fe 0x27a62ad865293cf 0x5fc0bc857113bd 0x27d617a871093d7) (w 0x280e0bf817914a9 0x5e40e585270b5e 0x2d1c1aa4a0f82fe 0x283a422c863108a)))) (q (q (q (w 0x1f4c3a548638ae6 0x283e4ef884f0002 0x1c6250dc97510bd 0xb5e122871305ae) (w 0x340038011141d 0x218c2b9817f02f2 0x213c23586be90c7 0x25d45838b67069e)) (q (w 0x1c3b5817f0c8a 0x24d235fc011001a 0x283e3b689358c82 0x624148876b0d7e) (w 0x1a5442b82930ef6 0x1afe008800d000e 0x1dac35f856d141d 0x1c14982910ef6))) (q (q (w 0x1cdc39d8011001a 0x1afe00680070022 0x172c35f88630e75 0x1afe008800d000e) (w 0x12923bdc163136d 0x3400380110d7e 0x23a42e5829e894b 0x340088007094a)) (q (w 0x54e0a98c06853f 0x129625a84a90745 0x1afe323848108b1 0x23a2431c6870e89) (w 0x8442e34a0f8d1e 0x10d2108c54b0a8a 0x1a243a24a1d88fa 0x1a54586803d144b)))))))) (q (q (q (q (q (q (w 0xe841ce869715fe 0xfe2514c29f0732 0xca419386bf0902 0x2fa45148647053e) (w 0xa7c1cc83a1073a 0x1afe0a3870487f3 0x28921fcc3f9141d 0xe741fc891d00ae)) (q (w 0x283e14f83a10732 0x2c0a512c57313dd 0x18944ac4a2989ca 0x15c62f4a398002) (w 0x15c4ac4a4d9186 0xe0c1da89ee94ab 0x1b4e16186d2876b 0x1b1a06bc18901ad))) (q (q (w 0x7bc11446c786ca 0x2dda0f2c1c903ca 0x67c29f4a5982c6 0x29fe19e87d48a7f) (w 0x15bc543c59f0a49 0x29fe53f8bbe9513 0x1d4250ec4131439 0xf6c22d4751805e)) (q (w 0xd944eb4a9787ae 0x143438649d78c96 0x2ae628887bc9553 0x2d6a563c2c304c1) (w 0xad40cc4ac9882e 0x2aa60c48aa89597 0x24fa29cc4e50a71 0xd7c4a7493f8a22)))) (q (q (q (w 0x17ec300875695c7 0x14c616a85308eaf 0x2ac02a83af0639 0x2c5c081811b084a) (w 0x1b8c134875b01fa 0xc762ba8bea8157 0x169c64c43af8906 0xe5c1cf84ca95cf)) (q (w 0x12862b984a095d7 0x2b7e56f83590011 0x25845dc8a8b0885 0x1a3443a4a8b81c6) (w 0x12d419e8a2495e3 0x258c5ae4a258c0e 0x7041a786f708b6 0x103c5d6476f8ede))) (q (q (w 0x221257bc24d0f8a 0x15b406d888307da 0x191c32b88470ae6 0xfb61d7888b0906) (w 0x108446583af13e5 0x30724f9c87b111e 0x21d257fc88f07da 0x27cc4408aff190e)) (q (w 0x223c21088cb075e 0x2b7c22f48cb90f6 0x104c2608b0f09de 0xfcc643445f81e6) (w 0x21f443d82950c92 0x28d24f9c8751196 0x104c1f68819160a 0x21f443d888f0c8e))))) (q (q (q (q (w 0x265432888cb1312 0x97a1f6c88f13e6 0xc064425f87f6 0x232e3c08c8887f7) (w 0xd1a4c4c161136d 0x12fc64487f7075a 0xbd457643478276 0x27ce34483ec8fef)) (q (w 0x21ea1bdc37b1479 0x27ce4f9888b0aea 0x28d624086470cae 0x2bb61c183b716b1) (w 0xff44238041069e 0x220c2aa86390916 0x28242c5404190f6 0x21f42d989df177e))) (q (q (w 0x1d943e68b990d0a 0x138422787270e52 0x2a222c5c0e305ea 0x58c5ca896f0672) (w 0x196c1fe858b1032 0x181c245884707da 0x18e453086af0c12 0x211c43d819f07da)) (q (w 0x28d443f888513e6 0x21fc16880408b17 0x25bc0b18b948083 0x1e4c39489fd1032) (w 0x12d450685b30a92 0x1a2444583fd0082 0x67c43d858b1106 0x28d443f89f3108e)))) (q (q (q (w 0x10644283ed0cda 0xb462f082310b91 0x5a43eb805b0dd1 0x1a2c1f6458b8276) (w 0x18942338b8e8dd3 0xb2418c47d789a6 0x21fe12581988593 0x195a115c22b1829)) (q (w 0xb442f548838ade 0x1ba6374888c85a3 0x1a24445838117bd 0x2204446804107da) (w 0xfdc5bd40418dd2 0x193c17c89d28703 0x8c456281168dd3 0x1b1e32586c6822f))) (q (q (w 0x2afa4b7c59f1865 0x220428185071196 0x141e56189950d22 0xfb4020c04115e1) (w 0x30ca283c507111a 0x1a9c44649d38b42 0xfc0d249f387da 0xfb4456888c807f)) (q (w 0x141c2f541a58cda 0x153c41c8117115b 0x223447081a50b3a 0x22024fec66d07da) (w 0x23840d286c90d52 0x21d433683ed111a 0x144444249fd93fa 0x22162a781150ab6)))))) (q (q (q (q (w 0x19b41f686a91119 0x6942ce88849413 0x19b41f6888d11c2 0x1ecc64441a593fa) (w 0x181c4ca8a091102 0x16742b881150c26 0x22b441c811710ea 0x220208ac59d0ae2)) (q (w 0x1a9444548398d4a 0x19b41f6888d022a 0x57c04281f08d4b 0x36c39141f1845e) (w 0x1adc09d88190c6e 0x5443bd887310fa 0x11fc01e84b71912 0x265428386a51102))) (q (q (w 0x69433683ed111a 0x45444586a710ea 0x45633683ed111a 0x2062283c66d13e5) (w 0x21f43bd84730f1a 0x22540d284c107ea 0x18dc23f8347022a 0x22344ca803d10e6)) (q (w 0x2c82352c66d07da 0x3440b186d708e6 0x1b3c029846102a2 0xd1c31b86a50ef2) (w 0x11fc01e88730956 0x45444a81a5132a 0x21d433683ed111a 0xfb444688390a0e)))) (w 0x3478cda 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(15,125356473065558),(16,515044718053547161499015979150),(20,7674566192526900969608),(21,56825601668094157741260933),(27,841883855432596266546639781920),(30,139103321989303),(31,7261870196598804012867087038300167),(32,98964436090932),(43,2072663),(46,62871559003799854343397511),(50,5132046386947922168615372374401169),(54,62871559003799854209179781),(55,34563842868409727325137024739859112072),(56,124828933210833736237334566),(59,389300641935207681905832873525591345864708),(60,9335137995816191893684),(63,1612345298226110519),(64,14647975850803988791327),(65,596749970605233053198351302801),(69,6862963503626974257287),(70,76473450452716846520475810),(71,72846488530926476014780590),(75,125357748953220),(77,8892375592454497632431),(78,1117018066275606614),(80,68009752068149049088393352),(84,39555880058372044848439827320181394547241879199748),(85,1062187616245370278351904964637),(86,15827675737901775372307),(91,9187550532977523703905),(92,5071174397523272421231499501068471),(93,1139548160852983981),(99,7859209291242790887558),(102,116560313417877),(103,1071984270166769830),(105,1261056276323098643),(107,35062575407491734917349395),(108,1787965339640979460),(112,1261056278537674774),(114,103367511432038939214929939),(115,13135149197371475009572),(116,11437512798288398925831),(117,9335034403677772824780),(130,10367601624420723245078),(138,1139536613296472116),(139,9335137994714264248482),(143,1035950524204638342),(144,1855546824057331794),(146,3247018816873397919775),(152,9335174030108285902945),(156,9335174030108284944436),(159,76472860093842898354847876),(160,28413003779746914973777942),(164,711654512695975969),(168,1013428127551529120),(169,153937534001169),(170,153938138169361),(173,1085494517682479280),(183,464164424436286933425462405915427230334982),(184,15302434965),(185,1013428127148531847),(186,1693419987324829749),(187,8892344075504450019473),(200,98967590576260),(201,125356406571173),(202,125355869642884),(204,262463237744594294381683556356),(205,262474420603587145679784525828),(208,119860593524936),(210,1139521218723782708),(211,9076883578784056991945),(214,100067236438150),(215,126455515504774),(216,1040453574143418569),(221,8892362091552025682056),(226,8892371088854870311046),(227,1769972931565568044),(231,11400610314489818816548),(233,124825391327876395779416095),(234,102266259734690),(241,126034501461787381667758092),(242,1085495068981567653),(243,125357547421861),(244,1067459227310989472),(245,76473745654668521815744692),(246,5132046384530070529386114024505440),(248,515044718680813029445344657553),(251,9076820523440800456902),(252,1333127619088252945),(253,9187564039927510933537),(254,12886376503),(255,12886237309),(256,153937534181383),(257,30528956009965593936764950),(258,125732343802867218601263118),(259,1085497268139057319),(260,7121262956101197553687),(262,8191142590481790394522),(264,74357793388417197140459718),(266,8707908163813708079317),(269,5132071149981424160061995609325730),(270,1121515616441466934),(271,1085494517682479270),(276,8892393620598848618670),(277,1333127619088269329),(278,277330607695589446404865884176),(282,1139533865322922080),(284,9335137996364538290321),(286,846786653983331404975054176263),(287,1387164214594281522),(288,9335097462319832735945),(289,3247018800380589105181),(291,67707889638215354966122592),(292,299617156988173249736601952278),(295,66527433515093),(301,837769598330101906),(303,9335137996364336988305),(304,169328817643556),(305,11363757363133736697901),(308,3514653),(313,72846304000439192561197192),(314,1396149973036613654),(315,1121522215793909961),(318,1121513960731312182),(319,2231322579063310946018978504687638),(331,16107700345),(334,11437512783995016241190),(335,1335409),(336,76473450452703651844030626),(337,562200804741329617437961263791951596322854),(347,76473745654667421163258044),(350,96716463925149484414402589),(354,37783433336941040000933917),(355,869298644079460514),(356,58337681351883070110957725),(357,626470506366834265832541364386),(359,72846304009440344032067717),(360,72846488539945770031890625),(363,11400551763843150684164),(366,1139514621721690274),(367,8437739917780722073242583626604582),(368,1842008532686258180),(369,1135011022027219100),(371,11437512786193771044895),(373,1139543212379906212),(376,238051045842994),(386,421991013448925105511676357043003842814002),(388,1035951067718557792),(394,486445391383289909),(397,80273342496835),(398,1121528812863676617),(399,262474421489161483201370275844),(400,32039670540121858879045636),(401,13208413748962578186278),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(409,1459212463857246212),(410,10921017483819506597896),(417,1031444175731146949),(419,1139521218723848244),(420,954875284611965060),(421,4280036472357084651573),(422,1026937276964839556),(424,3247018816873397895199),(426,1468220762757849094),(427,1261056276255916049),(432,70125999540869394259697826),(438,963883583378350214),(439,1035941177416278150),(440,1035945575865442438),(441,132506789404792),(442,136904701649097),(443,8892407117650882560162),(445,4058747622507218919455),(447,9335174033410109513908),(448,8892375604549394178224),(456,1513271053555212304),(457,169880452251656),(458,15053020595190753755202),(460,923326993851793540),(462,932334193106534532),(464,986377388634980484),(465,119860593524899),(469,4564081967666118052877509807964262),(470,8302007728900203085969),(471,136905372655817),(472,1076480171736342663),(474,5111761501465225093733186543337668),(481,72845455265533977341075592),(484,35667112162821040792592437),(485,8560262142083443753095),(486,153937533648903),(488,15348808041206825885784),(489,153933775552529),(492,1085487370991116421),(495,3837319119836144762897),(498,235851754438673),(499,37222724788103240020365959704943403144),(502,136901278269492),(504,1130522268155822230),(505,1121531563320451273),(508,968354193227153521),(509,810733704834072711),(511,3205006998195015115310456915034134),(514,9187564039926100779041),(517,886454532439467932373360197636),(520,1535786853541388341),(527,981902380739747986),(529,196266852524068),(530,186922882998340),(534,1842030525603495980),(535,8560320698775009263749),(536,1121528261563514934),(540,9150598493085333971064),(543,933438225492912351417312141334),(545,12617996333166656798742),(548,1121521664493649974),(549,1612420065151197239),(550,2793753),(551,170427993604127),(552,1751936540138848260),(554,1135044007442743360),(557,999917878962077846),(559,5132058761513128342872809316565151),(560,1013428127551529110),(582,56826890396704752056099651614643634180),(583,3247018815224130355231),(585,13134604257418516668452),(586,15385147559110341443610),(591,1491011),(592,75264081852691056560775366),(593,9224480046622017249431),(594,123709354000547),(595,16107765952),(616,14610298741271156064322),(623,10330573015088934076424),(633,1400683261692928085),(639,1121531563320475849),(647,1693419987123503159),(649,15436906723),(651,35365138975855109248172054),(652,8892362086054467592393),(664,8855504620655411175605),(667,10330573045875393929224),(668,9076811514592278274198),(669,8892393620047616409767),(670,8892393615649570152624),(671,11437512807084491972630),(676,1612349146651205687),(678,126459139006569),(680,1540284404713701431),(699,5030607103040759261316838264963208),(703,1333122671218819079),(704,38552236792101641221865176457194561668),(705,136354475212865),(706,9335137994716479037636),(707,277331515939669825596911108140),(708,262463237744594295481530769412),(709,37388452332211341569431337550245175348),(712,8486529217774857560160),(713,9335137995816192082120),(716,136354475253880),(717,13429788193594314162220),(726,3468384250459064819765),(727,1135039063399170220),(728,1135037413527748780),(731,136902621012022),(733,299612018352391546369770709014),(738,4353854987594887331862),(739,131957436039342),(740,131407076245678),(742,16644964449),(743,65894058146376852752597022),(744,13134550210374361849861),(745,1121519465470361654),(749,124809201172684),(750,131956429291616),(753,65894242622850078675615876),(754,8892402627796626940069),(758,9224241334949502181530),(769,10331293653157827772445),(776,495219541508301790982334775328),(781,131407076245681),(810,3837386686477556564023),(812,287234733948715498042481590325),(814,981897982156128310),(815,8892393620597372477615),(816,136905774383158),(817,11437512807084491948054),(821,138555311210682),(826,463926292661067829),(830,7181353014),(832,9335183037310225391812),(833,3726638667490998583349),(853,1031442526463664276),(854,1135044007576961088),(855,1121531562515243209),(856,1769950938648330244),(857,35667112162804547312828438),(858,1337625720956313653),(860,1823994134176776196),(861,7748447747163028619411),(862,9076811516241478590662),(863,1261061227682193430),(864,15384953880132746133523),(865,262470492037476332793191841836),(866,3547445),(867,8892375605650516533455),(868,9335137994716411928752),(869,3350797),(872,235847391821832),(873,37782178872765186451062813),(874,105565330874422),(875,5132006757754317370329444829544456),(876,463926292795285557),(879,1261056276121657352),(880,1337635616762560597),(881,3514649),(882,3547417),(883,3416349),(884,7932969249239809179798),(885,138555109081185),(886,10330613578825554386961),(887,3383583),(888,3514655),(890,131956832010345),(893,3481897),(894,170431214968863),(895,3547433),(896,102770058384058825925165109),(897,36574359997418665274507272),(898,1261061227682201622),(899,1819512527466643500),(900,3088693),(901,3187015),(902,31435797993673398306619428),(903,75264524633102766765932676),(904,1396172513494884405),(906,2531609),(907,4612235516959112183837),(910,1026930671908069381),(911,139102449631319),(913,36574359997418665073180694),(916,3547447),(917,124825059259460919339827222),(919,1950133962177642534),(920,136352864346197),(922,80273342496875),(923,1026900988382969956),(925,109960961769604),(927,954843394345042004),(928,76171218578922891765350484),(929,864771401797632064),(930,1134987379439861884),(931,14610298737421724516418),(932,1080944183911415920),(933,963850593599782998),(934,8523395679932775022793),(936,626467786025566774630070657173),(938,5132024103121443089840329350086788),(939,37782916756040582982688797),(941,3514709),(943,9113547359708362563741),(945,136902621012020),(946,3514711),(949,819735405523927094),(950,1035908187637710950),(951,302206635342655135730891931068883051790344),(953,16107700321),(954,3514721),(955,1008886589873487968),(957,8302007728900270465183),(959,9224412492627606724791),(960,8892344072205848141984),(961,3481957),(962,10367493556174091436087),(964,170427993727007),(965,131955757334593),(966,299617157098853705930307272735),(967,3481959),(972,8892393607403165769904),(974,12886392885),(975,657604719426961424),(976,1040455223679312073),(977,8560320698774204096645),(978,125357748330601),(979,1071983720276877513),(980,9224493560170953719986),(983,1139547059461750880),(984,13872496543863466164309),(985,9076811512392852299977),(987,1603338098971279413),(988,1117012568181407864),(989,3416445),(990,8560329705973257527462),(991,1108009767241474203),(993,3383679),(994,1396163716931960851),(996,10478160494420612603933),(1000,76472860093845647872565441),(1001,136904768676041),(1002,8560320690527531335812),(1003,563003285574426646),(1006,72846340934460285912645768),(1007,10331190109404900434008),(1013,819742003734659205),(1017,12885352501),(1018,13872496536165005320245),(1019,4280040988600760008735),(1021,1396151622304178198),(1022,4464575992130573991989),(1023,131955757621334),(1030,117660630065238),(1034,9335097462319832539309),(1039,7932955736241568268438),(1040,5132006767728730303081102806540434),(1047,139102583947348),(1051,1612350795918647351),(1053,4464598511229095051300),(1055,12617969311018801217591),(1057,232759326963785807757710770198),(1058,49267047950581860596768774),(1059,136902150111284),(1060,126035128849273411341033549),(1062,1387175209710575669),(1064,136347495702615),(1066,1261074421956141064),(1068,8892375605650314944687),(1069,70126220933327874010955926),(1070,1026943868463816800),(1072,463926290647785520),(1073,1134987379439861881),(1074,12618117933655130808342),(1075,16913399929),(1077,125359358943332),(1079,103367511445549738097262614),(1083,7932987261437885997188),(1084,138553766912117),(1087,262463237633895815540916764676),(1089,1121531563320582360),(1091,3763487110841554223108),(1092,68009715161141307633746065),(1097,123160269275294),(1098,125356406153333),(1105,11363757365882650009629),(1106,1697905443734986788),(1111,287234733948715503537891983396),(1119,8892402629996791070865),(1124,136353669718105),(1125,626470505961041929405124050996),(1126,9224480048822248685746),(1128,4464580488031270854685),(1130,1026940575633997924),(1131,65289853509024612403519621),(1132,869296994543485073),(1133,1135043461646909560),(1134,999917878962077875),(1135,864771401797632125),(1138,841831266974917040995550937092),(1140,1116972980930379896),(1142,864771401797632121),(1149,1135013221117165622),(1158,1139528367697477686),(1166,981902380337037398),(1173,131953610137654),(1178,508963389520142389),(1179,16644571191),(1183,1121523316177797284),(1184,1387164214929825821),(1189,105565196853300),(1191,72846304040972138493558980),(1193,74357498236005667501957255),(1197,103367511432038939215175702),(1198,3416421),(1199,1387155418501275701),(1200,3383639),(1201,3383607),(1202,1085473625552068770),(1203,396347007335399455),(1204,6287809440369762425722977250328582),(1205,1261055730124251168),(1206,4464566981082961338406),(1207,1085494519158907076),(1208,1108013067185733795),(1209,11437512784544503603222),(1210,1044962120633180246),(1211,56826191963905616159858828),(1212,1261043631737978888),(1213,7969952822025367224453),(1214,7969952822025367494789),(1215,11363577191111095369757),(1216,14093843957549575594046),(1217,11474338740140002172981),(1218,9297884160865784561694),(1219,869299742987010207),(1220,8302007728900270186641),(1221,138550679707702),(1222,977386680309416000),(1223,35667591746643410593423382),(1224,9150310206077084893214),(1225,138553900974177),(1226,139102583685172),(1227,118210990203001),(1228,2548021),(1229,3416405),(1230,1040457422299799716),(1231,8523368657784919367830),(1232,8191327264457543114887),(1233,113945538611734893205757990),(1234,9076843046386605293731),(1235,1531287650886656051),(1236,1387155418165714980),(1237,136353804632183),(1238,3416373),(1239,10939760727),(1240,138553498476640),(1241,8560262142083443753031),(1242,26599504347346928864215076),(1243,8302007728900270194847),(1244,1139547059462455416),(1245,3383655),(1246,981901280825409620),(1247,9335137999664684245200),(1248,131956428709984),(1249,105564056035449),(1250,71335183677961896250114180),(1251,136355548954689),(1252,14905446626656480772125),(1253,123158188204128),(1254,131407076188334),(1255,8892402627796627202245),(1256,8302007725051375820960),(1257,1085494519158833325),(1258,4503229787095005882048728666259588),(1259,8523409190731657134287),(1260,136904768807128),(1261,9224480046622218576019),(1262,999917878961578119),(1263,8560320698775009566884),(1264,9076816018191502762162),(1265,1139543212245418147),(1266,9335065931073784823862),(1267,15033720953),(1268,13872496543863466156120),(1269,1085493418573504675),(1270,169331569106994),(1271,76171182117838041390874820),(1272,11363716799950899028004),(1274,1396172513025105951),(1275,11437512784544503603238),(1276,1396151622304178214),(1277,10920940921526195453990),(1279,12544308442111001927748),(1280,9335160511064878760114),(1281,127558718431395),(1282,869291495843684413),(1283,1531287650886672469),(1285,136904768676053),(1286,76171219038349435975893196),(1287,80273342496881),(1288,100067437764742),(1289,136904701550793),(1290,1121515618522693718),(1291,113260906021007),(1292,7084252354570109820981),(1293,1044945625408127062),(1294,1121514519011033236),(1295,8892402627796627103889),(1296,67102393593621030745907350),(1297,136352864346199),(1298,623997044545875231447554105545),(1299,9076816018191838306482),(1300,74357239927539943622721671),(1301,100066162040855),(1302,93998336303003415255498774),(1303,16107765857),(1304,13423345761),(1305,1387155418031472676),(1307,436897546057981983),(1308,1116958686137999445),(1309,1396180759362314287),(1310,1396172513494884383),(1311,591805464962424588981524570308),(1312,138551351017569),(1313,4280040988602571948054),(1314,1265575272871796818),(1315,8781695141208258961583),(1316,9224480046622621188243),(1317,117657408552969),(1318,136352327729239),(1319,131955757424726),(1320,107598678076773038304280629),(1321,131954281029696),(1322,136347764326487),(1323,262472003526792244406432153644),(1324,8302007724501754192031),(1325,972895731307806868),(1326,1387172460931538997),(1327,8523404687681584226503),(1329,2150128559605231334346751075393563),(1330,1387164214594297909),(1331,33551491928950896100589612),(1332,138555109081201),(1333,136355548995704),(1334,1121523316177813670),(1335,9076811514592278274246),(1336,972895730301067411),(1337,9150553435095270719608),(1338,4280040988602571866120),(1339,13422952457),(1340,229254952820786),(1341,131957435981998),(1342,287234733948715503537891967014),(1343,574473397201542202149601181828),(1344,16913400008),(1345,1135024764445753439),(1346,16913006713),(1347,8892375604550803497156),(1349,8377244302933689243461209834577975),(1350,16913399905),(1351,75564874335441879278280861),(1352,126457259958377),(1353,138552693170293),(1354,1139548160853319868),(1355,1076479072627450006),(1356,108203214796074646000910374),(1357,138552827387990),(1358,138552693170260),(1359,16913072249),(1360,138553766912100),(1361,138553901129830),(1362,138550679904310),(1363,8892402626148500578480),(1364,3837386693623106936882),(1365,136352327770232),(1366,170980836548658),(1367,108203214782563847118823462),(1368,170980836565045),(1369,131951059542065),(1370,9076816013242291151026),(1371,8486529194685113376822),(1372,8560329707622524969126),(1373,131954818285617),(1374,16912769145),(1376,8892375604550803497161),(1378,1139516821281816738),(1379,1387177408263913501),(1380,972894630655205523),(1381,20771337532983820924986806187289886724),(1382,1080969473349386289),(1383,138554572218433),(1384,131954818097257),(1385,1130533264211607716),(1386,1387175209375014948),(1387,1531292598688981074),(1388,16644489269),(1389,1026938368556441637),(1390,7932901679850289528979),(1391,8043748802220925706402),(1392,16643448885),(1393,72846304040972139433107652),(1394,13208337187768711561271),(1395,8892375591354986004653),(1396,1080983771162443888),(1397,138553499181212),(1398,70126110225840185393356998),(1399,71938096854073946101964942),(1401,1139543212245352635),(1402,108203214755541699464314935),(1403,302093037177397444332585533459),(1404,9150589481488032718968),(1405,626472621212277855036726567032),(1406,968391031363379333),(1411,74357498236005667501949062),(1412,9335079445721360408708),(1413,16107962433),(1414,1008926177124515936),(1419,153937533730821),(1420,7121298999746992775313),(1421,8377402724799867251619418779992086),(1424,299617157098853705928763686920),(1425,107598678076773038438522948),(1426,70126147164364328548991125),(1427,108312969494662),(1428,9335137999114659471492),(1430,1333122671084699653),(1431,1040449725718405270),(1432,93696104699460626273189897),(1433,76170185763930494244798588),(1435,1265568673117290504),(1436,74356870862035935812698271),(1437,7121262964898364047376),(1438,11437512780695877238815),(1440,8892371093253319286929),(1442,2271899778577775274351287710793772),(1445,7969961829224622252167),(1446,12544308437712955416644),(1448,8560262142083443769477),(1449,16644571233),(1451,138551350796352),(1452,574473094970082798742581878982),(1455,8892199942722308792465),(1456,1080969475899793462),(1458,16913490106),(1459,1121531562716569813),(1463,136352864411737),(1464,1531279404549447685),(1467,8302007724501753921695),(1468,1607848844350603332),(1470,16040648871),(1471,8892375604550803300525),(1473,124825944730198607066185750),(1474,1121526065091354820),(1475,9076770979996407218326),(1477,86871887847441),(1479,4280068011849939591190),(1480,126455716831366),(1481,8892393620598513279152),(1482,9187564039927510933664),(1483,8892344075504382976160),(1484,12618104422856248696854),(1485,3088695),(1486,9224480049372071608498),(1488,1121531562515169481),(1492,70126220906302428560302276),(1496,8781695141208057897161),(1499,1387177408733831221),(1500,15237433991633413005350),(1501,13872496543862660726837),(1503,8449581680390569533588),(1505,15237433991633413062711),(1508,36574359997418665274507286),(1509,1540279456911474719),(1512,9076770979996205965462),(1513,11437512784544503603231),(1514,13423345789),(1515,136904701575369),(1516,186923486978116),(1517,89767096033440752204529702),(1519,136905372786904),(1520,136904701681880),(1521,8707908163813707776172),(1522,9335083949869669654692),(1525,136904768684247),(1527,1008926177124515961),(1528,136904768757975),(1529,9335137996365948010660),(1530,574473397570472581674774593668),(1533,1130525566757953671),(1534,4464575992130976800823),(1542,1391648022676807718),(1543,238050173173768),(1548,139101643472924),(1549,9335137994714801275044),(1551,9187491977934352736390),(1553,107598678058756990325727277),(1556,1139542662220480540),(1557,9297870650066969813079),(1558,3991994022093203360272890240184331783192592388),(1560,169328347815965),(1563,869299743725289634),(1565,1135026966690889852),(1566,9298172442926567202940),(1567,1035947774888738918),(1568,8855162322339282550812),(1572,107598678058758090038738980),(1575,1261056280014086173),(1580,126034796794362138660061261),(1581,72844901930781155439952032),(1583,138555109081153),(1584,68010047270111171421732997),(1585,74357830281905344559308966),(1586,1117016416471720056),(1587,287228688692356057799986700317),(1588,1261056280014282784),(1590,8892393607403165581487),(1594,35666780062882019718381576),(1595,5111761501465225093730987721425028),(1597,136352327729265),(1598,35062095778632269197131793),(1599,131956428742752),(1600,138554573062240),(1601,86443915016481287933517846),(1606,574473699433001609407595872390),(1608,1112516666678870180),(1610,3246897202089997631510),(1615,16107700349),(1617,138554572243009),(1618,15033958525),(1619,8892375604549595300013),(1620,138553498501185),(1621,138554572243041),(1623,1139547060267761784),(1624,136355548954721),(1626,4888635188480499354405059534512278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695509 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19b41f686911119 0x21f42c5894a8a0f 0x22540d28631096e 0xd1c44588cb022a) (w 0x22344ca888108fe 0x2c6208ac66d07da 0x141c08a41a58476 0xd1e2b186c6822b)) (q (w 0x102283c23b117d 0x10608a888f0d0e 0xfea051c23b0145 0x84c2e341158016) (w 0xb41dd834887f7 0xa2c50b812e805b 0xcca1ddc257021e 0x1d044ab458b8032))) (q (q (w 0xd740638bbe8d4b 0x1a9e35784a10c12 0x254a35bc5fd0e19 0x30ea363c64d06c6) (w 0xef42d7849b034e 0x26744ed8525031a 0x1e8c3a2864d067a 0x256224dc5110d8e)) (q (w 0xa3414788c5159e 0x14440c685270b42 0x10744f046cf8ace 0x69c42c8c3b03aa) (w 0x1d0632688710b5e 0x2e414283fb0a8d 0x106c13587798c9a 0x2066128864d0c32)))) (q (q (q (w 0x9b435dc2890d75 0x183c15685c70a8e 0xab632681d51032 0x84c30c80b50515) (w 0x7440d48a470cd6 0xce42cf8529055a 0x21c43a083970736 0x1d1424d82510c9a)) (q (w 0x159c28886c70f46 0x84c14542ad8d9e 0x84e32681a9148e 0x4c1b68ac10ef1) (w 0x1ef414583d7054a 0x2c12885110c9a 0x2d420d84170c1e 0x69c00942a5883a))) (q (q (w 0xee41a4849b8b5e 0xb3413585290a4e 0x14288864d0172 0x106c20b860f039a) (w 0xa942a340b9883a 0x144432680b9050a 0x4c560836c8173 0xa2c1eb8a7b01de)) (q (w 0x19a400587bd0a8e 0x94405c86190552 0x9ae0e8864d0a22 0x14a429383b90935) (w 0x1aec060826d164a 0x1efc333866904d6 0x19340e680b90c32 0x236a05cc2510a22))))) (q (q (q (q (w 0x1684146828f10ce 0x7540c688150a4e 0x2e400885110352 0x149c2d083fa84d7) (w 0x84c14581d504da 0x2e40088251015e 0x9ac2a387bd07ae 0x9ba142c64d0a22)) (q (w 0x7ce0c6852703e6 0x90612086650025 0x2d92152c86712b1 0x2d41b686190482) (w 0x7cc0ea821301de 0x1ef42a383d7050a 0x2c00880b904d6 0x2d612885110c9a))) (q (q (w 0x2ad205cca8512b1 0xe7c13781d5083e 0x149c1b68b250b42 0x906001818f0f46) (w 0x84c2e3859d1389 0x1ef42a3804f06d2 0x94432686c70356 0x43a5426b8a22)) (q (w 0x9ae05a826b0e7e 0x5e414f82eb10d1 0xbae34388e8850b 0xa1443843698e8a) (w 0x170c1b687bc87f7 0x9bc16e81a9148e 0xc0c787a3164a 0x9ae128851104d6)))) (q (q (q (w 0x9bc2d782cd03a9 0x149c592834503e6 0x63c3d182410a52 0x291c0bd81ab064e) (w 0x144432685470a8a 0xc92120c0b504a2 0x14a40188b250d8e 0x944288818d03e6)) (q (w 0x126420f41f3816a 0x13c14582a90c32 0x144432681ab0f7a 0xbaa20bc0b504a2) (w 0x105c20ec745051e 0x7cc0ea826b016a 0x186424c8008882f 0x9bc2d782a70b7a))) (q (q (w 0x14a42938b25068a 0x75420b818f0f46 0x90412885110c9a 0xdb2135c1f304d6) (w 0x1ef402783270f46 0x9ac0d485c30426 0x90405a82510a22 0xa3c343886c8483)) (q (w 0x906120826b87f6 0xa7c43489eb1349 0xd0c543800e854f 0xa2c1548619082a) (w 0x9442a1836d009e 0x144442c8b7f03aa 0x16f43268241054e 0x6ac0c783688553)))))) (q (q (q (q (q (w 0x14a4217832487f7 0x167414783fa882f 0xaa42a581ab082e 0x9041538511016a) (w 0x105c59385250c9a 0x1444154854b0356 0x193412082a7016a 0xc9c0c784168553)) (q (w 0x14442a385450356 0x193412082a7016a 0x10be507874887f7 0x29ea24dc417031e) (w 0x6ac3de804f0426 0x2d412885110936 0xfec3268241054e 0x84e3458776809f))) (q (q (w 0x175c1568383090a 0xcf419385250b3a 0x13c15486c70f46 0x193412082a707f6) (w 0x1072027c0b50a22 0x126c0c7818d0436 0x104c30c80b5082e 0x19342888251009e)) (q (w 0xdac4a9424184d6 0x16f42d7426b8c9a 0x9bc2938009059a 0xc940188b27068a) (w 0x167420e42a78a22 0x14940c783f90e92 0x75451382a70a52 0x15144b881a903e6)))) (q (q (q (w 0x2d4128864d0a96 0x1444027826b0482 0x318c33985ae854f 0x10640ea86190352) (w 0xd141378009144e 0x63c2948527164a 0x94432681f3064e 0x14441358241016a)) (q (w 0x13c153836506be 0x5e45018bf4816b 0xa9c1af80b5000e 0x1444027826b0482) (w 0x2d614f8868809f 0x15944aa828d052d 0x25520f9c04f0ac6 0x1064500424190ce))) (q (q (w 0xa3414b8c7a84d7 0x7cc02785630aca 0x19ac1cf85c6809f 0xa9e0c68be483e7) (w 0x1492154cab31599 0x102436942ad8686 0x243c4ab880f123e 0xd0e56888fe859b)) (q (w 0xd1648880011241 0x16021b5c33d13a5 0xa84167821f06b6 0xeb20e2c1c50ad6) (w 0x15c429342cf82d2 0x5fc0bc859d075b 0x1ee20bfc29f10d2 0x9d214fc4a9096a))))) (q (q (q (q (w 0x1024071846b145a 0x12c10781ac87f3 0x151406783e10c9a 0x83e08781348097) (w 0x2d21fdc9e30169 0x187c51c40b593d6 0x8d625b8234882f 0x39220ec1611111)) (q (w 0x106451440e58c86 0xe062b883808a87 0x2b8a250c4890941 0x193c59c458188fe) (w 0x3a632180e88b87 0x1ec2339c63313d1 0x189c13146bb8c3e 0x1b3e23686ec84c7))) (q (q (w 0x102a376c47301fd 0x18a462c440b848a 0x1d262358c668e83 0xeaa10dc6050435) (w 0x15544d143ab8746 0x1ec63218af68ef3 0xf7a3dec5551551 0x19041e443df844e)) (q (w 0x1c8e30f87228793 0x92201fc641007d 0x10f418242498ab2 0x10f623584f2860b) (w 0x13ce4a385531279 0x255a2a9c00110cd 0x155c4a345618ac2 0x10f413d455792ae)))) (q (q (q (w 0x105c2134815848a 0x329a40cc99b0812 0x3445418cb5046e 0x20643b084470882) (w 0xd3c542868710e2 0x18d421b86511572 0xff423484090002 0x111e2a9824f0a9e)) (q (w 0x204c06e83bb1069 0xc5c02d86df0dda 0x43f8864d08d2 0x5ec61b86dd0512) (w 0x14b401280608ec3 0x266c214832d070e 0x8dc11d89650ec2 0x2a142f0853b16fa))) (q (q (w 0x11a42048651082e 0x93c2a786c707fa 0x154c288864d034e 0x14ee000844702f6) (w 0x75433484990efd 0x14ec2cf85a11876 0x93c2a788590002 0x154c288864d034e)) (q (w 0x5ee343844702f6 0x2b540b781b50f89 0x1d7439480e90d8a 0x194420b824f048a) (w 0x127c29785150812 0x223c0bd88ab12a2 0x105c21386870002 0x3a623484090ca2))))))) (q (q (q (q (q (q (w 0x5be2d9823b154d 0x1f2c1ab86850fe2 0x17ec5e187650db6 0xd4417a88c510ca) (w 0x431a869309c2 0x6d6071855308d2 0xe0416382d30105 0x12a041c23b16be)) (q (w 0xff42de84ed06b6 0x126619c896e888f 0x6b408881610419 0xe1c022874500c2) (w 0x2520d6c4e7019e 0x4d455380830462 0x2e40888163130e 0x19440d68363064e))) (q (q (w 0x30ec273887107fa 0x6d441a84470932 0x154c2888b7f0f46 0x22ac074824f0a9e) (w 0x2922041c00102f6 0x2561b183270a82 0x105c213844d10a9 0x2e623484090ca2)) (q (w 0x2541c3811180a6 0x16fc0ea82530cd2 0x30ec43883fd0106 0x6d441a84470932) (w 0x154c2888b7f0f46 0x22ac074824f0a9e 0x28a041c00102f6 0x1d243f888c5130a)))) (q (q (q (w 0x2e4409807500b6 0x105c27c8111095a 0x42a983fd0ca2 0x111c61d8083065a) (w 0x445581b5106a 0x14443d18b7f02f6 0x3a424c824f0a9e 0x1b4a03ac6870aa6)) (q (w 0x156c4a340838eae 0x1a1c000824f00ea 0x2562af893c80eb 0x252051c9cf1419) (w 0x1d412780010d0e 0x2e61f783e080eb 0x2a7a074c009085d 0xeaa088c00100ea))) (q (q (w 0x16041a387a10672 0x241a0bdc5cb0a5e 0x11220d6c9170002 0x76428d41b581c6) (w 0x22cc08888b483b3 0xb0c132420d9186 0x2b4c54a424f8c4e 0x6438643638b3a)) (q (w 0x1ad44f881bf05ae 0x6242868245033e 0xb5e2b78bf08033 0x189423584091489) (w 0x23d43ad88e48757 0x23dc4d48a6d0e36 0x67c0d9834f078e 0x9ec41f8445032e))))) (q (q (q (q (w 0x190c204896312c2 0x3fc02c8201048a 0x23e400089010756 0x1024090846b01c6) (w 0x4480862508d6 0x111e02c80fe8243 0x23fc45881210ec5 0xecc4db41218222)) (q (w 0x113607a881e8893 0x2fc2234c4ff12ad 0x13fe65184e78aea 0x142229dc6d10e35) (w 0x12d461d45418766 0x16cc50645538952 0x30ea2f0c5150a92 0x178449e86a70952))) (q (q (w 0x12d413a87250f1e 0xff44a382e9033e 0x1a5c4ab8bdf0aea 0xa54243887101c6) (w 0x178613883071202 0x24042f084ff1245 0x133c0fd810089ff 0x1d941c5895b00a6)) (q (w 0xfe4393834f0dc6 0x67c071846b04ea 0x251c491863d05d2 0x2f7c2ba84e707fa) (w 0x244c245869712ae 0x102a0fdc90109fe 0x6fc39280590f1e 0x15540c486b504f6)))) (q (q (q (w 0x1abc447893d048a 0x231432383f98526 0x24040cf864103f6 0xfb614983ec8817) (w 0x19040fd83f91189 0xfb21fcc901033e 0x7ec462827b048a 0x244a27fc19f0c82)) (q (w 0x15645128517087a 0x24040cf85cb0b6a 0x24f41fc840b1246 0x223c27f8245155a) (w 0x145e0fd88c50526 0x2efc19e80230e1d 0x24f448089130d4a 0x18b421e45e192ae))) (q (q (w 0x91455685170bc2 0x182427f8293111e 0x102c49183f90c0e 0x122c0fd88c509f2) (w 0x30f43bd43f99202 0x248c41a86470a72 0xfe406880e301b6 0x7ec46289010916)) (q (w 0x7ec1ba894683f7 0xdb410841fb9202 0xfe64e887dc86db 0x7ec455864908d1) (w 0x1ab434b89010916 0xa620fdc1fb1156 0x9bc29585710a62 0x63c30b861313be)))))) (q (q (q (q (q (w 0x21c43a280c712fa 0x19520c7c33d1592 0x11bc29781bb0aae 0x7ec4ac81111226) (w 0x223c33f89728817 0x258c4b0818f0886 0x21541b886db072e 0x14bc2058053008e)) (q (w 0x11bc07182710c7e 0x25640888913090a 0x63e1a7892303f6 0x21e4279843f0ca5) (w 0x18fc297834f031e 0x7ec4ac846f01c6 0x7ec152418f9246 0x102e17a8834854b))) (q (q (w 0x2f22152c3fd0549 0x121407185090276 0x14bc27981111226 0x256431f887908de) (w 0x2ff2152c2a503f6 0x256449e82a5099e 0x9244ab42a583f6 0x12a461e83830ae2)) (q (w 0x12140c782a5067a 0x2564088846f1226 0x248c071863f03f6 0x9262698842831f) (w 0x24c40cf85f10be6 0x7ec34a8930854b 0x7ec0888958887f 0x13ce348893088d3)))) (q (q (q (w 0x205227fc95908d2 0x18b431f80e3033e 0x14ae2348ca88a2f 0x134c498445588aa) (w 0x119c44785ad08d2 0x13fc22a84691262 0x119e3168a4288ab 0x13fc22a82911155)) (q (w 0x171222ac52b118a 0x17c45c1446981ba 0x27e1df809e8a57 0x248c298c17b09e5) (w 0x13fe48984ff0aaf 0x158448083fd09e5 0x19a420a8b9c8b5b 0x69c0ea8c3b04ae))) (q (q (w 0x1444438864d10b2 0x30ea12bc49906d6 0x24c425484851752 0xcf424c85ad0d22) (w 0x15842a784551226 0x156c4a38901012a 0x24042ad89470aae 0x13fa04ac561012a)) (q (w 0x6fa12bc65104ae 0x133c029872b0dee 0x16f40258197070e 0x13ca025c21f07d6) (w 0x12c1b5cc3b0952 0x12640c0846f01c6 0x1154489899d067a 0x95c45585311246))))) (q (q (q (q (w 0xdaa025c511012a 0x248c22a89130932 0x219c025835f06b6 0x1f5401289de8097) (w 0xb40fa42578c26 0x8ec200805c805b 0x7040cb86e880bb 0x2ec20fac21912ca)) (q (w 0x10443d41f783ee 0xdae1d18ade8083 0xe1e25d84ab1239 0x126648a84b71535) (w 0x245227fc2cb0cf1 0x11d424c45318d22 0xcd224cc4731206 0xcd610c823b1496))) (q (q (w 0x19ca163c2c70081 0x240a2abca3d1736 0x2344784561896e 0xbc43da45ad90a6) (w 0x9142d689170a1e 0xfa178c03d1136 0x2394213850d0c02 0x3ac1e0815b1232)) (q (w 0x246c25584bb16e2 0x240c478803d1136 0x12ec0e280ea8b5b 0x16b419a89190956) (w 0x1bfc4cd89bb07fa 0x1eb43d588f10e52 0x245c04e850f0f6a 0xb5401e889b10a6)))) (q (q (q (w 0x194425b89030c3e 0x179c1ed8508838b 0x199425d80eb07de 0x45c0468a950922) (w 0xb5425b81c50b3a 0x245449182f10082 0x1a4c3488687116a 0x194442984990ffe)) (q (w 0x187c23987f6838b 0x58c413813b05e3 0x158401e889b038a 0x19c0f143358a62) (w 0x165c61181850446 0xcd454d406792ba 0x102111c80d03c7 0x30ac49842d585aa))) (q (q (w 0xe12248c16902be 0x126624284a9187a 0x21ba298c0c11665 0x12a2b0c0e30c6e) (w 0x10ec2b0404b8ace 0x194c3d589611772 0x18dc0cf8655054a 0xcca152c93101c6)) (q (w 0x221c28e8739071e 0x110c0d985fd05c2 0x25b45fe844501ca 0x16402a80e30c6e) (w 0x14442b18b7e81cb 0x204c25c84f28367 0x2c8429586da85c3 0x1a92199c46f0202)))))))) (q (q (q (q (q (q (q (w 0x1a3c19985bb00a6 0x18dc23784e10d22 0x2402199c2f501b6 0x12a425a8c3b02a2) (w 0x12d44eb8c3a8877 0x110e20984790952 0x7c222c04b1201 0x110e21b84431262)) (q (w 0x108422183331245 0x2541708835027a 0x63c152433391f6 0x63e491846f1202) (w 0x251c0c7843b09e5 0xa9647d80950666 0x1214199cb770aa5 0x2f2221dc2a51202))) (q (q (w 0x53c480804b10f2 0x11bc4a3843b1262 0x254491818f01c6 0x12e17088fb0c6e) (w 0x13ac4338b971201 0x12e152804b09e6 0x24c448084610aa5 0x39221dc437003e)) (q (w 0x25744b087f10922 0x2c843d687ab00b6 0x23ac071846f0a1e 0x21e449e813b0c6e) (w 0x6c437e894681cb 0x1da221c7290a02 0x1bc424981d70316 0x179c393858d0b62)))) (q (q (q (w 0xbd4227867b07fa 0x67c2a485b310ce 0x21e449e88eb12a2 0x275c3d08c3a8923) (w 0x1e1c3c98491128e 0x1fc448084b50886 0x2614068847902d2 0x7c209843b1262)) (q (w 0xc1c21080e51246 0x14044ee849881cb 0xcf425a853115be 0x11e443886ab0952) (w 0xc5c07284f31202 0x23ec04a82e10096 0x63c22289468877 0x12c18b80e50876))) (q (q (w 0x12e47d809505c2 0x12e025829312b1 0x192c1af847f03ed 0x63e34688b881cb) (w 0x21fa0fbc05711e1 0x1a2c22a42e1849a 0x1154489443b8002 0xa4c02044439246)) (q (w 0x243c25b81fa888b 0x1c844d68517049e 0x38c122819f04f6 0x243c23582cc88f3) (w 0x11e44a18a1300ae 0xb364078437048a 0x18ec47e84450862 0x12f42568ae888f3))))) (q (q (q (q (w 0xd444188b770923 0x243a1a8c24508d6 0xa4445383510972 0x23f4245844508f2) (w 0xb3632182cc86a3 0x12a448786750861 0x10c632386af1272 0x42c533819b155d)) (q (w 0x174408c8109020e 0x1c6c4dd878304d2 0x4f416287130e32 0x243c32d82c3158e) (w 0x112425a89571062 0x10c457483a50976 0x252431c850d0aaa 0x6240a8848b11c6))) (q (q (w 0x66e32386af1272 0x250c0cd8491101d 0xd4448f815106ea 0x8b20cdc8fd088a) (w 0x6fc51d822d80b6 0x2184556829d03be 0x67c18a80190d6a 0x18e414888a7048a)) (q (w 0x18ac4a483070aaa 0x2f5c4a141df8312 0x2e8449c81df06a3 0x1d441da41df8c8e) (w 0x243c19e8bbf13be 0x134c2a88b99069e 0x15cc5d086070c12 0x1c9c55687651272)))) (q (q (q (w 0x91412e819f04f6 0x229c1a880e30c86 0x77e0ef891f0522 0x243a1a8c0e30fad) (w 0x120c244891f0876 0x23f40cd892d03be 0x1943f2419b888a 0x1b8c3c48155104e)) (q (w 0x26a4389871b12c6 0x442982a115b6 0x14c1f387e480cb 0x40c0aa80d1104e) (w 0x53c371870512ce 0xb6c13288050e36 0xac4188830b158a 0x4122885300ca))) (q (q (w 0x18b43458443121a 0x77e148857509f2 0x240c34580570885 0x24f20efc1df04cb) (w 0xe22185c68b00ae 0xcf45df870f0046 0x264a1d2c4890aea 0xc2a1dac80b098a)) (q (w 0x15441a783a5155a 0x181c12e87270eca 0xc2e12283f30c12 0x38c12282030769) (w 0x277c017870e874b 0x12242ba833d177e 0xc2e1858662876b 0x227c49981b5048a)))))) (q (q (q (q (q (w 0x18241da862f1426 0xf9e12e83f30c0e 0x18bc12280e30615 0x15c455430b87e6) (w 0xa440ef830b0d16 0x1982185c4450336 0xfcc1f3830b074a 0x66c14881df1426)) (q (w 0x281400c430b888a 0x155455689f70432 0x18ac122819f10c2 0xc2c48b827d1232) (w 0x181c304862f076a 0xc1c0ef8a1307e6 0x77e222819b04ba 0x76c51d829d0459))) (q (q (w 0x2ab400c81bf0afa 0x155418a88610d6a 0x67c12286390312 0x91455687108033) (w 0x66c1d781de845b 0xc042d0822883bf 0x23c2114c30d130e 0x1b7a180c8ef1416)) (q (w 0x2aa185c24f0e2a 0x257c400871b029e 0x145415b82b105b6 0x23c450588ef0c5a) (w 0x36426840ab80ae 0xcbc2fc868504f2 0x2dc4212842705ca 0x16cc2df8ac50632)))) (q (q (q (w 0x135c27d40d98c7a 0xf8c400814f006e 0x2d040d085e90966 0x208c3f0825f01b2) (w 0x1d6c3ba878902aa 0x1c6c4b187c30dc6 0x644f688f70e26 0x23bc31680ab11ea)) (q (w 0x23e446383071416 0x15c478884b048a 0xa4444b868b1202 0x3660ef84450336) (w 0x23d412fc62b0031 0xe962b4856f11ee 0x27b43f083e50e35 0x2ac06c88f50476))) (q (q (w 0x9143458901074a 0xc1c0ef8291112e 0x225a06cc19b088a 0x23c45058291074a) (w 0x66c222830711de 0x195c323891883bf 0xc1c12f43e397ae 0x11b42ba846507c6)) (q (w 0xf96323888287c7 0x245a218c903120e 0x282c3038609076a 0x10c62ba843107e6) (w 0xf8c44c8a0b04f9 0x77c2ba82910862 0x364232847108da 0x66c222825d060e))))) (q (q (q (q (w 0x77e1de82d081b3 0x274408f80470fb9 0xedc4d9443187fa 0x2ddc4b0865d0882) (w 0x263c2138a2b0ea6 0x10ee31d840908d6 0x5441ba81df0cb9 0x2e5424b83fd0aea)) (q (w 0x2264313843a83bf 0x10ee25d84b503f6 0x226436b84a11419 0x2cec029814308d2) (w 0x206c51585e90716 0x19745bb83db07aa 0x77c13e863b0876 0xff45ca84cf092e))) (q (q (w 0x974183889d043a 0x66c06c82910aea 0x6461f41df888a 0x189c05183db11aa) (w 0x10c40fd83830942 0x125c2ba8a13096e 0x10ee5ca848b07fa 0xaba220c46b171d)) (q (w 0x182c37881431906 0x1abc39387e30c0a 0xc3411d831112ca 0x17a450682f50f12) (w 0x26f45bb83db104a 0x7ec3138441109e 0xff424b84cf0aea 0xabe0718b950916)))) (q (q (q (w 0x195c218837f16b1 0xc1c21d82af06ea 0xff4245857504ba 0x14ec12742af972a) (w 0x11043f188030296 0x17ac31380530476 0xedc1de81fb0fba 0xabc25d84b5097a)) (q (w 0x133c122857501c6 0xabe24583fd172a 0xe5c1de8bdf05a1 0xdfe24583fd0aea) (w 0x1b8c0a1c14301f5 0x8ec02987270fca 0x17a41c580db0f12 0x2ddc1ed83d5104e))) (q (q (w 0x15d4157837f123a 0x2e5424583fd092e 0xb441de836a855f 0xb5c1ba8a0b15da) (w 0x2e5424b82af02a2 0xabe2ba848b07fa 0x18241da85171209 0x2ab449288830c0e)) (q (w 0x91412e819f04f6 0x2f7c493436b81c6 0x18f418e891506d6 0x1ddc05286b0863b) (w 0x100402e806d0de6 0x16c3f381590476 0x111c4b5820101fe 0x24c436983ab100e))))))) (q (q (q (q (q (q (w 0x49400084091052 0x122448a890501c6 0xabc18e84650906 0xa4424f81df048a) (w 0x11140cd80d9060e 0x23bc09088f080bb 0x1b618384870902 0x26b412784b91001)) (q (w 0x24040cf827b0e42 0x23bc5ef805711ee 0x18f412280e30242 0x36402e88f300da) (w 0x1b618384450336 0xe940368bf111e1 0x23cc222819b060e 0x1742db80d900ba))) (q (q (w 0x225c18383a480bb 0x26643c4406d8522 0x93c06d853a814b 0x5a4400882314ee) (w 0x91409d816702c6 0x4864b1878881b3 0x29612280a5049d 0x49638286cf0601)) (q (w 0x1f8409281210db5 0x36c052880102ca 0x191c47841218276 0xc2c232846d0cae) (w 0x57c40087e114ee 0x23cc090882302ba 0x225c122806d01b2 0x23d2036c05d0522)))) (q (q (q (w 0x2ac06cc6dd14f2 0xe945f5846502aa 0x58c0af88f30fc2 0x15c4788245060e) (w 0x48602e806d1202 0x23bc05580d90e09 0x2fac50588f308ca 0x15c478824517e2)) (q (w 0x48441180db074a 0x240402e813b060e 0x2452036c5b700da 0xdd4232831300ca) (w 0x245c33a891917be 0x15d42108001121a 0x80a032c291075e 0xf8c48c880b01c6))) (q (q (w 0xebc122831d062a 0x2ac02b827c8157 0x245a055c3af060e 0x1224055892507ce) (w 0x131414883af1426 0x181433c858d096e 0x19441783f30626 0xc4c1504065875e)) (q (w 0x1f62032c06502fe 0x1b94515815502be 0x281c204875d08ce 0x2ae313813b06a2) (w 0x227406cc3ab12d5 0xa4409d868b120a 0x209a090c6af07e6 0x10340cc815d167a))))) (q (q (q (q (w 0xad40c388050bea 0x26a41278263084e 0x26b44cd8963176e 0x246c31386dd0db6) (w 0x57c4134125848a 0x3f40aa80db0fca 0x226c4818915024a 0x119424184430242)) (q (w 0x4ec1f986af0cae 0x486148849f0aea 0x2e4c402858d0e2d 0x196c345891502ce) (w 0x191c2ba889b048a 0x10242358466824b 0xd2a0acc2090276 0x200c41282c305ea))) (q (q (w 0x241444c816702c6 0x1a2c0acc62702b2 0x191c1da8443024a 0xc5c09086070c12) (w 0x992090c29104ba 0x49602e81590156 0x4820ccc68b1229 0x48602e806d00ca)) (q (w 0x1e2441381630331 0x914519871312c6 0x66e44d8adb1206 0x241c0ac83e30249) (w 0x110c0cd813b01b2 0x174090806d00ca 0x2ac104846681b3 0x36444c840908d6)))) (q (q (q (w 0x19409d84430336 0x2ae090805d00da 0x1fe42c681cf158d 0x3660c481671726) (w 0x1b42ba87d30155 0xc7444e40ab8522 0x1fe400c880a824b 0x1a2c09241599012)) (q (w 0xb0c0ac81670337 0x284c24483070c4e 0x97c45541598522 0x4920e7c93d128e) (w 0x1e24416868b02c6 0x6411f871312c6 0x77e1228627060e 0x1c8440489ad049d))) (q (q (w 0x67c092827b02ce 0x245c0da893307ce 0x18bc244824503be 0xa445058a1307e6) (w 0x66a092c1590aea 0x49444f88a101b2 0xa4450983170912 0xa440e786270aea)) (q (w 0x19409080ab1426 0x1114036805d060e 0x1b64b3883080cb 0x255a055c1670599) (w 0x1b744d6824f00ae 0x366020824518d2 0x243c0e98a131285 0x135436784690db6)))))) (q (q (q (q (q (w 0x31040b288310fda 0x24b423680d9101e 0x4ec18386430156 0xa4c0208291114e) (w 0x176032805d11fa 0x1aca055c48304ed 0x2f5a06cc2450c82 0x644a141218906)) (q (w 0x2ac49c862b0242 0xa44453805d123e 0x19447e82930082 0x12dc433405d860e) (w 0x11cc496890f024b 0x12ec574415988ea 0x1b20cdc4ab02a2 0x247c0cd813b02c6))) (q (q (w 0x219c348892d00ae 0x17447e895502b2 0x56602e85cc80db 0x1744aa805710cd) (w 0x247c0cd8866836b 0x1744aa88fd036a 0x6d61ae83828337 0x20c409282f1121d)) (q (w 0x25540cd813b02c6 0x564496412580ba 0x117a092c12502b3 0xf74097419b88f6) (w 0xf4433412f8266 0x74e1468040839f 0xe120e7c1cf114d 0x2552028c051008a)))) (q (q (q (w 0x1740928159039e 0x5661de85b0824b 0x73e2b5835f16a1 0xff41b085c90bd1) (w 0x13a435e84cc83bf 0x27341cb839f0413 0x13a41f0423f8b92 0xef42f3424f86b2)) (q (w 0x118429c85c90012 0x193c14382fd061a 0x97e1fe847f039e 0x2420c84a30a71) (w 0x2d940b48091049e 0x5641de81cd03d2 0x1dec3278003007a 0x11cc489409188fe))) (q (q (w 0x175404841598d0e 0x73c2b8851304be 0x1e02048c3fd08fe 0x179c11f85c902ce) (w 0x1c01e81df0122 0xff423f81cf0c9e 0x1e0425e80088123 0x2c820efc167095a)) (q (w 0xdf422d80d102b2 0x3345c9803500a6 0xef41df854d0326 0x18841c0833b096a) (w 0x11fc0e786310082 0x2545e4403587fa 0x104310803d0d0e 0x12a406881590c62))))) (q (q (q (q (w 0x140401a80090a72 0x11fc0ef803d0c9e 0xb8c18c81c90276 0xf4048847f03be) (w 0x82201ac25f051a 0x2461cb839f06b2 0x1b9434386ed1225 0x14c0ac86530f6a)) (q (w 0x2d4463084b50a9e 0x139406884570012 0x25945c885090dd2 0x1c3188035062e) (w 0x10431081cf0006 0x11fc0ef8091051a 0xd601e864f07fa 0x110a048c23715cd))) (q (q (w 0xf401a80cd8d0e 0x64e01e80cc82b3 0x220acc4b502b1 0xd6c4a741df8952) (w 0x826343883483d3 0x21e423783ff01ba 0x17a4553854f1536 0x14240b18169062e)) (q (w 0xc1fe811f07ae 0x7a401e84b90c62 0x7a6242833f03be 0x14dc0808b8b0f9d) (w 0x1ed4372820901ba 0x18c4029846f0ca6 0x296401e88790446 0x235c1c2854f0ae2)))) (q (q (q (w 0xcfc0ef81e916a2 0x4061fe84850972 0x64a0efc4970a11 0x49401a81590202) (w 0x213c03a8852806b 0x2014088880280eb 0x5662b88b928203 0xf40f4c6871875)) (q (w 0x20d462788128413 0x194c3da86e50d0e 0xe0c2a7857110f2 0x12e424283fd007a) (w 0x10211fc46f0c6a 0xa944a3893d0ffa 0xcf4051856b0d0e 0xf6c1ea823f065a))) (q (q (w 0xff401e850916ee 0x10211fc46f090a 0x204c47d809511a2 0xc1c11f8687130a) (w 0x12e401e84f904e2 0x64c25481930412 0xe0a04ac1250446 0x3d40778877064e)) (q (w 0x4c19283828413 0x82429c8adf001e 0x826327847f06c2 0xe2c1d182cf00c1) (w 0x8fe006847f14de 0x93e2ad86330e45 0x14e409d80d11436 0x8fc1ac83a303be))))))))) (q (q (q (q (q (q (q (q (w 0x10dc1fe8209109e 0xe8a104c64f08fe 0x8fe0b482cf03be 0xd6406885390745) (w 0x1843cf857706ae 0x19cc3da86e5047e 0x213c40b885f08e6 0x1dec3278011001a)) (q (w 0xd3401e887908fe 0x29c429c8ade847f 0x97e327847f01de 0x3d42a18461001d) (w 0x218a131c64f08fe 0x996131803d04be 0xa3620987b30949 0x8242b8856b047d))) (q (q (w 0x2543278265051a 0xd409283fd00ba 0x8262b58974812b 0x14211fc03d1579) (w 0x3d41fe881f076e 0x14623f8b4b0c2e 0xbf44b285a7011d 0x144047c2f9186e)) (q (w 0x23a028c39707fa 0x19ac466408f872e 0x6bc5c881d10702 0x23c40f839b007a) (w 0x96407783fd0836 0x8fc29780510732 0x15ac55140518c9e 0xf455141af807a)))) (q (q (q (w 0xc94022881e84b3 0x16041398a710c2e 0x30dc12c835f133e 0x11fc1fe81af0122) (w 0x3bc1cc4045847e 0x8fc028804501ea 0x14611d80a0808b 0x25402284b50325)) (q (w 0x2a7a01ac125006a 0x23ca01ac035007a 0x17aa022c0350d22 0x2562b1859d022e) (w 0x682050c3c31589 0x1a444d840f58782 0x2b9c2b5808e8327 0xfac29e408f87ee))) (q (q (w 0x2b7c23141af89ea 0x8fc02b81c4847f 0x19940d7830f050e 0xbfc33c86050c1e) (w 0x169417c8965011e 0x22945dd408f986e 0x15c19a41af88e6 0x11401a808e838b)) (q (w 0xbf44f38ac5024a 0x8c1ce408f806a 0x19c44b285e6847f 0x116430c83db0cce) (w 0xfac5e883590506 0x193c209847b046a 0x9960d7890484b3 0x1a44492818904b2))))) (q (q (q (q (w 0xa8431885130a9a 0x49401a804503a6 0xa0e02b891484b3 0x66a12cc2590389) (w 0x2ec40e2419b8c9e 0x1fa2143c56b0bb2 0x8640fa89fb00b6 0x1a4442e41f58dc2)) (q (w 0x157c53e41f583ea 0x65c14481f5120e 0x2bb4067850b08ca 0x8642ef85d9050e) (w 0x13240d2811d0632 0x12742b582a10c42 0x4762d1858d06be 0x13140cd80b30225))) (q (q (w 0x19e2059c49d165e 0x17b40e280b3023a 0x2cc05d81d48167 0x69c0488bee8167) (w 0x2cc30686650436 0xd412c856b0c9a 0x494022808f03a6 0x12420080928123)) (q (w 0x85c2f4828b025a 0x16fc0d4815b0c2a 0x24e2b5864d10b2 0x2494493850d14a1) (w 0x194c3d6895d0d22 0x2ce2a686310c42 0x2242e08aef17a1 0x11cc4828413046a)))) (q (q (q (w 0x193c059846508ea 0x8c40478035038a 0x992059c1d3024a 0x249411a80bb8312) (w 0x16342f385c10d22 0x74c01a84010166 0x8c4049854d0c62 0x2ce092808f008a)) (q (w 0x2ee34880bb1249 0x5b4262854d0c62 0x4740cd80ba823b 0x74c01a80b3038a) (w 0x316c049854d0c62 0x23c048823103a2 0x24609280450542 0x1ed4362818904c1))) (q (q (w 0x188423a86530127 0x2c341f582ca8167 0x1e0c249858d095e 0x98448287190982) (w 0x249c0c480930d76 0x18c42a6886b0166 0x712049c2b10c42 0x16fc0d480cf06be)) (q (w 0x24e56280930ad6 0x24a059c057122d 0x4940488045006a 0x524184409383a6) (w 0x2ee3108c9507fe 0x2ec23a84731209 0x2460d84af0302 0x1134077832b0682)))))) (q (q (q (q (q (w 0xa2c06881c50b86 0x18c430386150802 0x26c5f182070bd6 0x15c42ce80790702) (w 0x97402280350126 0xb64158808f03a6 0x244562823105b6 0x11601a89e7024a)) (q (w 0x2f8423e80571135 0x74412d826a811f 0x2c1c52f8a7b0cba 0x14443aa80050006) (w 0x7245f14091921a 0x2441cb85a90b8e 0x191414985930a22 0x159428880b709f2))) (q (q (w 0x2d82048cbe1011e 0x23e04780910b26 0x24624484831219 0x227424384811219) (w 0x23e5f08091011e 0x2f82048c68d1121 0x23c4c54093843a 0x164c529408f8126)) (q (w 0x15c13e848308fa 0x23c148868b118a 0x2f8a049c69917c2 0x1e415b40b78b5e) (w 0xc1b64079809e 0x27bc0f78191072e 0x14443228b85127e 0x120c47940bb8aca)))) (q (q (q (w 0x24c5f080ef8902 0x19ac1408618823b 0x2dc00281cd083e 0x2ec1cb839f0692) (w 0x13c243848b183e 0x15942a381ab0a8a 0x2f8464085110c8a 0x5260fd8930825b)) (q (w 0x7cc20f82810f51 0x2dc63b81cd000a 0x8440d48397073e 0x159428886450a96) (w 0x5b62458487009e 0x7245f183b9016d 0x122c05d816d14f6 0x320402785650a22))) (q (q (w 0x24c08e8be1025a 0x448a40b7811e 0x4b624588f08177 0x66e02b816d922a) (w 0x24c08e8be1016e 0x7ac10a8078816f 0x1594288859d17be 0x1a3445b4079809e)) (q (w 0x4742458bd4823b 0x1e40a48291023b 0x24c04780b717c2 0x23e509889680f3) (w 0x24e44d8121112d 0x163c314855d0cb1 0x43508454816f 0x11ac05b88471122))))) (q (q (q (q (w 0x24c00084550812 0x1e444f808f1132 0xf42534079914e 0x1a240fd837500f2) (w 0x23c1ba88fc811f 0x24b41488772811f 0x1a54049c08f00f2 0x7e00f8040816f)) (q (w 0x22da090c0571261 0x24c05b82910d2e 0x52203cc079011e 0x24e02b808f8d1a) (w 0x245405bc3af11e5 0x1e414888b70126 0xa3c02041a9913a 0x7162358c7c8357))) (q (q (w 0x7362e580650529 0x7320e8c3fd07f1 0x7ec04881cd8526 0x1e42b48b67121a) (w 0x15a45f881a90c8a 0x2f520f5c1a900f2 0x7dc0fd83750522 0x1e42b48bf106ea)) (q (w 0x7ea0d4c1a903d6 0x1a2c0d441eb8d1a 0x7d634c81a883e7 0x1e40d481cd0da9) (w 0xa440fa88b0839b 0x1a6413e41cd839a 0xfcc241844300ae 0x2f7c0d48645039a)))) (q (q (q (w 0x221a03cc1f300f2 0x20fc1e38305049a 0x25845458201088e 0x10a43ae87530dca) (w 0x1894204852f087a 0x38c235800108aa 0x33c1d8838a8353 0x2ec48240cf8712)) (q (w 0x9e417082748177 0x2b2a0e6c271093e 0x7ce138849f0582 0x178a0fac69f00b9) (w 0x13406741f78012 0x24c48a404d8086 0x4c00780e88127 0xa4c5eb84a6819f))) (q (q (w 0x474074cbdf0082 0x22dc24088b4823b 0x15c077816c8403 0xa4c074811d0292) (w 0x1a645ab40e98082 0x10409880e9088a 0x3a43b9844501d2 0x3c0fb40e9888a)) (q (w 0x110c241890081df 0x4c62448a14823b 0x4c447784831205 0x47424489008263) (w 0x172c0328a30823b 0x28bc240848311e6 0x196240848311e6 0x1a6445a869500b9))))))) (q (q (q (q (q (q (w 0x19602b80650336 0x26d20b6ca790df1 0xe4c4f6419b8d6e 0x9740fe807883ef) (w 0x5b40fc41fd81d2 0x15c5eb88f082db 0x1945eb41f980ca 0x81e0328bdf145e)) (q (w 0x23d43f0818902d9 0x91406782cf00da 0x153c47984bb0956 0x3a45f089d903f2) (w 0x81c0328bdf00f2 0x1960328bd703fa 0x245435181f51169 0x5b634c814880db))) (q (q (w 0xfd406741f9918a 0x1d6c3138a0683fb 0x1b4103c9a90e36 0x120c245846500f2) (w 0x6240328bd7023a 0x16542c5421181d2 0x1ccc0db851d0a36 0x258c3c1845104f6)) (q (w 0x1c4c38c805500b2 0x9c424f89ed03ee 0x103c0c48627048a 0x19408e84650bfa) (w 0x4c4071864301d2 0x85603c8bd70422 0x3a423282450491 0x38c2458489120a)))) (q (q (q (w 0x1e45eb82110262 0x25842464217842a 0x190c0f98a650e26 0x1640fb419d833a) (w 0x55c0fa898c83e7 0x85c0f9819d01ae 0x241448580e3042a 0x14bc32882110262)) (q (w 0x122c2328079048a 0x2f5c08e86270912 0x1b206bc0e900ca 0x2f5c08e84830916) (w 0xcb40d4406d80ca 0x604492893f0a22 0x3a4322820706a2 0x122c232856d00f2))) (q (q (w 0x35c0328bd7023a 0x1a2c08e406d80da 0x1b4245890500ca 0x22c2036cbd70912) (w 0x1b4480407980ba 0x1a2421f40d780ca 0x1745ea406580ca 0x35c032806d01d3)) (q (w 0x7242d88b9280cb 0x2d6450689cd0416 0x12dc0a4406d87fa 0x47627c80d78d1a) (w 0x2312098cc9f03f5 0x191c5374157994a 0x6a61698040833b 0x1eca0e2c4090389))))) (q (q (q (q (w 0x2a3a0e4c6470826 0x7ce169825305f6 0x228a0fac6370f19 0x1e920fbcbd31332) (w 0x102103ca91068e 0x95402040c5818a 0x85613780408423 0x32210bc9770081)) (q (w 0x30c02040c984ba 0x2f605e80408187 0x102060c0c10081 0x944020421b84da) (w 0x8c61298040843b 0xa6a0c6c18d0081 0x9740c8424984ba 0x94616e80408323))) (q (q (w 0x1f52129c97d0081 0x2bf4020425584ba 0x31e063804084b3 0x1c3a12dc7a30081) (w 0x2b24020426584ba 0x9b624d804084d7 0x10208ac25d0229 0x13c020426f854e)) (q (w 0x95e12e8256809f 0x10212ec25d14fd 0x6cc020404b8096 0x1060f980408367) (w 0x24220f9c2231241 0xf32140c91100ca 0x60c130428781be 0x75e0eb81cc8513)))) (q (q (q (w 0xc1c222895f04f9 0x14b42b78a4e8517 0x19dc12289ed122e 0x12dc48a82610302) (w 0xa36158895f1206 0x240c146833d11e1 0x27b448b82b112be 0x1114183827d048a)) (q (w 0x9ec51d8588851b 0x17f4299428f848a 0x266c3c7842b0527 0x16d414787210e4a) (w 0x18b44d482b3030e 0xcf42ac89030516 0x246c19688f100ba 0x24640cf8641119e))) (q (q (w 0x245c4028c3100ca 0xc1c13e824513da 0x15cc4784295888a 0x16d4299850b0a52) (w 0x6041b1891f0ab2 0xc1c13e819f0c82 0x1c943c780651232 0x17bc2ac8a988537)) (q (w 0x190414d826700ba 0x245c0328919033e 0xc1c13e824513da 0xa6e392878f088a) (w 0x15642da8bdb037d 0x15bc0f28190854b 0x17bc152891f06c6 0x5c0c3805904ce)))))) (q (q (q (q (q (w 0x19448c819f0c82 0x9f412289ed122e 0x2a5200bc445060e 0xa3a133c56f0d02) (w 0x233c48d82b30536 0x19448c819f0c82 0x1114183827d1862 0x1a5448a429b802e)) (q (w 0xa6c4af8903096e 0xa3414a8267123e 0x91440289ed122e 0x99e183827d088a) (w 0x109a146c29d051d 0x1c944cd878f0526 0x15642da828d0e42 0x60456d8363123e))) (q (q (w 0x18b44d481dd002e 0x245448184710516 0x233c48d84bf098a 0x9f40cf8641088a) (w 0xb6c0328919060e 0x7762628902802f 0x131448a8bd91205 0x1c844cd832d097e)) (q (w 0xa2c4d682668517 0x164147428b8e42 0x1660de81bf044a 0x11144d481dd04cd) (w 0x10920eec30704fa 0x156448181bf01f2 0x1d6c478805d067a 0x77438c871b0df6)))) (q (q (q (w 0x9ec19687bd122e 0x190422282450516 0x2464183827d033e 0xbbc4b440f980ca) (w 0x9ec06a80df01f2 0x233c48d828b13ee 0x67c3208445048a 0x19448c830704fa)) (q (w 0x776158829a81f3 0x1c844d6801704cd 0x774130422581f2 0x25a407c8017100a) (w 0x246c06a89f705de 0x89413d80df119e 0x67c3208445048a 0xc1c13e80651232))) (q (q (w 0x1742ac8058802f 0x25a400b87190df6 0x9ec17780d501be 0x233c48d822513ee) (w 0x67c3208445048a 0x19448c830704fa 0x5c3448922802f 0xbbc147405980ba)) (q (w 0x3560c3818313ee 0x37e00780090b9d 0x3e614080011231 0x8520c1c3e903f9) (w 0x61e33781810562 0x776235840915ad 0x2efa0fec15118c9 0x11c063826d0c26))))) (q (q (q (q (w 0x11e1358383071a 0x29a20f8c1f1058d 0x7da112c24110ce 0x20ac404893d05ea) (w 0x25620fbcaa501b2 0x22a44088833014a 0xd5457240a583ee 0x153c385805503ef)) (q (w 0x14c23b838b0ed2 0x1e3c27c80fb01fa 0x90639386e30e4a 0x257431181870a3d) (w 0x10dc12041878f76 0x118406883e90782 0x90609e850d08fe 0x298c36184dd0929))) (q (q (w 0x113c300824b0346 0x165c2ca824104f2 0xf0424f8421030e 0x10d419680a511ba) (w 0x104c06887b30c5e 0x253423f8adf09d2 0x24ec28684b91022 0x256432d80af0d56)) (q (w 0x3b441982f5096e 0x4c0e488a908c2 0x4425a825f0952 0x61c3908a3c830f) (w 0x1184076883305ea 0x12a400981c91152 0x61e00884b504be 0x29414c86870095)))) (q (q (q (w 0x34407687b30c5e 0x4412f81c90826 0x2bc35581870972 0x12d4254801308c2) (w 0x1a1c4a240a5896e 0x12dc0528187928e 0x4c23f89d70392 0x29620984b50952)) (q (w 0x10cc1c289dd047d 0x8fe09288c08347 0x12dc06781c90449 0x61a0e4c4b50952) (w 0x275c0e484e7096e 0x2a120c3c41308fe 0x2a8434380d90096 0xbd41bd404b954a))) (q (q (w 0x12c454893b1066 0x72428c84e7096e 0x1ecc327846101a2 0xe72025c1870826) (w 0xd6420981a312f6 0x61c25b8abc830f 0xff4274804b02e6 0x21b40e4847f014a)) (q (w 0x11fc0258173030e 0x72427383fd014a 0x265c436404b89d2 0x16cc05c8049030e) (w 0x139c1fe80a50096 0xd6423f84e908c2 0x7a414f404b8392 0x12d40e484e70096)))))))) (q (q (q (q (q (q (w 0x2b7a025c4b70952 0x1dea052c4ab0976 0x208205cc47f07fa 0x76c0ec41738836) (w 0x23cc0f68930830f 0x11520d1c857116e 0x12ac06741c98002 0x20420ecc1510976)) (q (w 0x2b4c33c41018202 0x26b44cd870083b7 0x41c05641e98c5a 0x7b63c08cae815b) (w 0xce42cf85710a49 0x7be0f78190844b 0x32442928435005e 0xe32120c6070c12))) (q (q (w 0x22d212fc57107b2 0x30344bf426780b2 0x2452136c19f048a 0x78c490427d8d32) (w 0x15c111428b80b2 0xa3e2e6892e851b 0xab2149c6eb125d 0xa5626585db0b3a)) (q (w 0xa6e5df802300c1 0x10041f58295082a 0xe241c183b307fa 0xa5214ec571067a) (w 0x14642b884c1095e 0xa9e25b8282854b 0x7ba156c6911362 0x181c6488525004a)))) (q (q (q (w 0xabe0dd8571067a 0x142412b81690535 0xff42b8833d023e 0x4c193429b8376) (w 0x14444ce81a7004a 0x2642f44025816a 0xa6c54240998a12 0x1a4415382af004a)) (q (w 0xab40dd84a9096a 0x95c5df4025853a 0x26c20d3c33d0046 0x1a44012804b054a) (w 0x15c45058292804b 0x9402582a50096 0xf5c2f281908377 0x32341b88379034e))) (q (q (w 0x6ec14e8571067a 0xd6c14f85988323 0x9414e89590322 0x6ec012892100ae) (w 0x2bac14d8aaa8323 0x267460d837112b2 0x9414e833d0322 0x9041f940258376)) (q (w 0x960128571067a 0x94001811504b9 0xcf412a40038ae2 0xfac0da40258ae2) (w 0x10040304115801e 0x2fc19383890706 0x45405a8025177e 0x15c400184c30962))))) (q (q (q (q (w 0x69c12f4025867a 0xcf400184b1004a 0x96c1ce40038ae2 0x12c430980ef022a) (w 0x2d406284c3177e 0xcf4001826b0ae2 0xe0c1fe8294804b 0x2d41938399073a)) (q (w 0xcf4001826b0ae2 0xfdc1e54025804a 0x184c12940bf822a 0x2fc01240c584b6) (w 0x15c400180c5067a 0x12a40c98292804b 0x181c32b8025095e 0x214449040bf8ae2))) (q (q (w 0x2fc10d89de818b 0xc0128415177e 0x12140c940038ae2 0xc23d828d0006) (w 0x2fe2908214804b 0x24842428851125d 0xc244847b004a 0x9632f82508007)) (q (w 0x1ebc4ac800314d5 0x3bc0018cb081df 0x45626286ea81df 0x7c41178085013d) (w 0x10ba042c15f058e 0xc35582590182 0x21c0118028813f 0x6742a1836e8053)))) (q (q (q (w 0x149a060c6470902 0x1a340e44191964e 0x1941cf80c0833b 0x69e23f82768183) (w 0x1f7c09e81f513c9 0x1ed437284ab007a 0x2342c0854d0ca6 0xcb43478997024a)) (q (w 0x1fda092c6310c3e 0x4f444b81b58c3e 0x76a092c03d024a 0xfec4c385ab031a) (w 0x45c18c81bb85aa 0x52c3f041db85aa 0x3d4472414b8c22 0x1b9414384bb0956))) (q (q (w 0x23d438e850f0f6a 0x225c4258ad903b6 0xcb40b180b911f2 0x37a07ac651007a) (w 0x1ed437287df0976 0x234255882b0a1e 0x3d440d88171046 0x2b5207ac125007a)) (q (w 0x78a0edc7f50e12 0x140422c41f18002 0x86e33c86050c1e 0xd3400580610709) (w 0xfa41ac82cf027e 0x8be025847f0fa2 0xe2a002c0050fd5 0x2c03083850a46)))))) (q (q (w 0x1dec002813f045e 0xd641f48461059e 0x11fc13884bb0fa2 0x544189821a8017) (w 0x2e005847f06b2 0x2e00584bb0fa1 0x2e00580570515 0x2c1a2871f00b1)) (q (w 0x3544d44059896e 0x1be437b89ad12c6 0x23bc47c8abb0382 0xb3c37a8a77033e) (w 0x9c424f848105ae 0x190429784b70016 0x23d402c827115b2 0x598016))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,132506520821961),(2,100066162565253),(4,119860593524869),(5,1139534414273323063),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(11,1139547609285271638),(12,35062981303423048257822773),(15,125350835830836),(16,515044718053547161499015979150),(18,5132046388157991753927013124292660),(20,62871780292670594393186437),(21,56825601668094157741260933),(22,584371778990724007074964283556),(26,1013416031312355440),(27,841883855432596266546639781920),(30,139103321989303),(31,886458763716739102561779728391),(32,9224241334397867106356),(34,1139516820878729328),(35,39881545959617351220865758086777028660),(37,123709488275657),(38,574474001738252496559116836999),(39,127008962437172),(40,72846082603469412171366536),(43,2072663),(44,5132006765310583187140457703858229),(46,16711688304),(50,2040039),(51,8458074324795254058363747674857489),(54,41875570502413029924815108706328477897),(55,34563842868409727325137024739859112072),(56,124828933210833736237334566),(58,8301998720051278274681),(59,389300641935207681905832873525591345864708),(60,136902620348480),(63,1612345298226110519),(64,14647975850803988791327),(65,37782916756040584928862237),(66,515041393987113530639204360244),(69,6862963503626974257287),(70,76473450452716846520475810),(71,138555175993409),(72,105565331103798),(73,1121519466879647809),(74,76473450461726245268234402),(75,125357748953220),(76,4888650044064751985581679466127497),(77,8892375592454497632431),(78,1117018066275606614),(79,8449577176790337634356),(80,42041723942453838520268600758087327880),(81,76171219038349435975893189),(82,9335065929424181977250),(84,39555880058372044848439827320181394547241879199748),(85,136904567349449),(86,129660319644894093098795027),(89,139103523487844),(90,125908377215139),(91,1121528813400547424),(92,8892344071655152689311),(93,1139533865390080096),(94,86321663205428),(95,71637304443373019028684852),(96,1121520016971981000),(97,86321663090740),(98,136353804124257),(99,7859209280796557885492),(100,702643465285042229),(102,138552828133497),(103,131956026753228),(105,1261056276323098643),(107,1121520016568352833),(108,463926290647785494),(111,981897982155931678),(112,1261056278537674774),(114,71939646596775861007605961),(115,13135149197371475009572),(116,136902620455024),(117,9335034403677772824780),(119,1117018615965098104),(122,462826060736460860759284834783187454959645),(124,9335088446873300566118),(128,9150598488138068492316),(130,10367601624420723245078),(136,123703179010133),(138,1117009816113315937),(139,9335137994714264248482),(142,136904298897473),(143,1035950524204638342),(144,123153624596567),(146,42041399441231338134446639816003280925),(150,1121520016837754966),(151,7637807818416556556438),(152,1135044011402993856),(156,9335174030108284944436),(160,28413003779746914973777942),(161,1261024939570503688),(164,138555176222816),(165,495219541508301790982334775325),(168,1013428127551529120),(169,153937534001169),(170,153938138169361),(171,138553499058240),(172,8892393618949245837488),(173,1085494517682479280),(182,138555176222785),(183,72846230253987596780839023),(184,15302434965),(185,5132006767729099273997422941159575),(186,1693419987324829749),(187,8892344075504450019473),(189,8892371100951109099721),(191,139103590490275),(193,1080987620258488521),(195,107598678058756990325628973),(198,125905692565556),(199,125357211492452),(200,71335183677961895243038854),(201,16913268857),(202,125355869642884),(204,123159664631894),(205,257522056795314166893839269924),(206,5839167553),(208,119860593524936),(209,72846045619871336033419328),(210,8892199942722308776081),(211,1121522216397889737),(212,106115556941876),(213,16711606324),(214,1139536064413335652),(215,4464643547774050541604),(216,1040453574143418569),(217,1085494519158644788),(218,4464508429337855524895),(221,76473007582222696930598964),(226,4280036484999387725841),(227,1769972931565568044),(228,8322211925),(230,767558491579603399040955498500),(231,72846304000439192561197189),(232,596757224935098662196595654792),(233,12953509940),(234,102266259734690),(235,767575114752543120193770143748),(236,9335133488917090214048),(237,4464580488581161066532),(238,186925366042709),(239,1013430327178821792),(241,117660697174102),(242,1085495068981567653),(243,125357547421861),(244,1878049428829863989),(245,138555177050177),(246,626472622171562598313636397176),(247,130303201935413),(248,1139528366421909589),(249,16644751446),(250,36574286156390376600240159),(251,7261909806448783860371940616626182),(252,138555176779900),(253,138555177050236),(254,74961702819324609671962744),(255,12886237309),(256,9187455935386055524416),(257,30528956009965593936764950),(258,125732343802867218601263118),(259,8892299031260764774505),(260,1085494517279514710),(262,9150598488138068787264),(263,67102393593621030745907342),(264,12013690932),(265,1008886589873487997),(266,846774597487591476),(267,56825417196149820548546612),(270,12282388532),(271,1085494517682479270),(273,14362288214),(274,1085493419445952713),(276,596757225119624645330263621791),(277,1333127619088269329),(278,463926291117563957),(280,12550823988),(282,139102516789344),(284,9335137996364538290321),(286,846786653983331404975054176263),(287,16107044928),(289,3247018800380589105181),(291,67707889638215354966122592),(292,16644571189),(295,544992185465176086),(296,1139514621251829812),(300,968391031362986036),(301,8560320698774203703348),(304,169328817643556),(305,8302003219252859297927),(306,75264524633102766765539381),(307,136903559659584),(308,3514653),(309,972894630654926900),(310,3800412120890313449501),(311,9335083949869669654580),(313,72846304000439192561197192),(314,1396149973036613654),(318,123159664312385),(319,2231322579063310946018978504687638),(320,116556286443604),(321,139103255052384),(322,139103724937379),(323,153937533919239),(324,169328817643565),(326,16980295801),(327,136355549806712),(331,16107700345),(335,1117016416941883512),(336,76473450452703651844030626),(337,562200804741329617437961263791951596322854),(340,131954281414705),(350,96716463925149484414402589),(354,37783433336941040000933917),(356,58337681351883070110957725),(359,8302007728900203356305),(360,72846488539945770031890625),(362,139101174472756),(363,1121528813736173783),(367,8437739917780722073242583626604582),(371,11437512786193771044895),(373,1116972980930379901),(397,80273342496835),(399,262474421489161483201370275844),(400,32039670540121858879045636),(401,13208413748962578186278),(402,887298196832829572),(404,950348591616016516),(405,124804368744580),(409,623989789847137798515049357436),(417,136355549610089),(418,1139547059529613432),(426,1468220762757849094),(427,1261056276255916049),(432,70125999540869394259697826),(433,9335137994714465665188),(436,1135043455338201220),(440,1035945575865442438),(441,132506789404792),(443,8892407117650882560162),(448,1085493418036633776),(451,1139534415145844822),(456,1513271053555212304),(458,15053020595190753755202),(460,923326993851793540),(462,932334193106534532),(464,986377388634980484),(465,119860593524899),(470,8892393618949312946340),(471,136905372655817),(477,40877939517238254298639882952757133456),(484,3800484189480138760245),(485,8560262142083443753095),(488,15348808041206825885784),(489,153933775552529),(492,1085487370991116421),(495,468422744120524817),(498,1121528813736100055),(502,136902150684724),(504,1130522268155822230),(505,1121531563320451273),(509,139103590449315),(514,9187564039926100779041),(517,1134993975837974583),(520,1535786853541388341),(523,136347294294101),(526,8301967182756440096913),(529,196266852524068),(530,186922882998340),(534,1842030525603495980),(535,131951194325124),(540,9150598493085333971064),(544,522469239660650518),(545,138552828133500),(546,16711688244),(547,153937533648901),(549,1612420065151197239),(551,170427993604127),(552,1751936540138848260),(557,999917878962077846),(560,1013428127551529110),(583,3247018815224130355231),(585,13134604257418516668452),(591,1491011),(594,123709354000547),(595,16107765952),(623,10330573015088934076424),(627,1121528813467656393),(639,626473226634521940825541714082),(643,8892402629996791210129),(647,1693419987123503159),(667,10330573045875393929224),(668,9076811514592278274198),(671,11437512807084491972630),(672,1013431976446238880),(676,1612349146651205687),(683,36574286151886777442820127),(703,1333122671218819079),(704,8892371098751414640836),(705,136354475212865),(706,9335137994716479037636),(707,277331515939669825596911108140),(709,1459212463857246217),(712,8486529217774857560160),(717,13429788193594314162220),(728,1135037413527748780),(740,131407076245678),(742,16644964449),(744,13134550210374361849861),(745,1121519465470361654),(750,131956429291616),(769,10331293653157827772445),(781,131407076245681),(810,3837386686477556564023),(826,463926292661067829),(830,7181353014),(833,3726638667490998583349),(855,1121531562515243209),(856,1769950938648330244),(860,1823994134176776196),(861,1693419988264484949),(863,1261061227682193430),(864,15384953880132746133523),(866,3547445),(868,9335137994716411928752),(869,3350797),(876,463926292795285557),(881,3514649),(882,3547417),(883,3416349),(885,138555109081185),(887,3383583),(888,3514655),(893,3481897),(894,170431214968863),(895,3547433),(897,36574359997418665274507272),(898,1261061227682201622),(899,1819512527466643500),(913,4464643547774050369558),(916,3547447),(919,1950133962177642534),(920,136352864346197),(922,80273342496875),(923,1026900988382969956),(925,109960961769604),(927,954843394345042004),(928,15385039469420347015245),(929,864771401797632064),(930,1134987379439861884),(931,14610298737421724516418),(933,963850593599782998),(934,8523395679932775022793),(941,3514709),(943,9113547359708362563741),(946,3514711),(949,819735405523927094),(950,1035908187637710950),(951,302206635342655135730891931068883051790344),(953,16107700321),(955,1008886589873487968),(956,13909367505765404090406),(957,8302007728900270465183),(960,8892344072205848141984),(961,3481957),(962,10367493556174091436087),(964,170427993727007),(965,131955757334593),(967,3481959),(972,8892393607403165769904),(974,12886392885),(975,657604719426961424),(978,125357748330601),(979,1071983720276877513),(983,1139547059461750880),(984,36876517584271886373928979),(985,9076811512392852299977),(987,1603338098971279413),(988,1117012568181407864),(989,3416445),(991,1108009767241474203),(996,10478160494420612603933),(1006,72846340934460285912645768),(1017,12885352501),(1021,1396151622304178198),(1022,4464575992130573991989),(1051,1612350795918647351),(1053,4464598511229095051300),(1058,49267047950581860596768774),(1060,126035128849273411341033549),(1062,1387175209710575669),(1064,136347495702615),(1066,1261074421956141064),(1069,70126220933327874010955926),(1075,16913399929),(1097,123160269275294),(1111,287234733948715503537891983396),(1124,136353669718105),(1131,65289853509024612403519621),(1132,869296994543485073),(1134,999917878962077875),(1135,864771401797632125),(1138,841831266974917040995550937092),(1140,1116972980930379896),(1142,864771401797632121),(1158,1139528367697477686),(1173,131953610137654),(1178,508963389520142389),(1179,16644571191),(1184,1387164214929825821),(1198,3416421),(1199,1387155418501275701),(1201,3383607),(1202,1085473625552068770),(1203,396347007335399455),(1212,1261043631737978888),(1216,14093843957549575594046),(1217,11474338740140002172981),(1218,9297884160865784561694),(1219,869299742987010207),(1220,8302007728900270186641),(1222,977386680309416000),(1223,35667591746643410593423382),(1224,9150310206077084893214),(1228,2548021),(1229,3416405),(1232,8191327264457543114887),(1235,1531287650886656051),(1236,1387155418165714980),(1237,136353804632183),(1238,3416373),(1239,10939760727),(1244,1139547059462455416),(1245,3383655),(1247,9335137999664684245200),(1248,131956428709984),(1249,105564056035449),(1251,136355548954689),(1252,14905446626656480772125),(1253,123158188204128),(1258,4503229787095005882048728666259588),(1259,8523409190731657134287),(1262,999917878961578119),(1270,169331569106994),(1274,1396172513025105951),(1276,1396151622304178214),(1279,12544308442111001927748),(1285,136904768676053),(1286,76171219038349435975893196),(1287,80273342496881),(1288,100067437764742),(1292,7084252354570109820981),(1294,1121514519011033236),(1295,8892402627796627103889),(1296,67102393593621030745907350),(1297,136352864346199),(1303,16107765857),(1307,436897546057981983),(1310,1396172513494884383),(1311,591805464962424588981524570308),(1312,138551351017569),(1313,4280040988602571948054),(1318,136352327729239),(1322,136347764326487),(1323,262472003526792244406432153644),(1325,972895731307806868),(1326,1387172460931538997),(1331,33551491928950896100589612),(1332,138555109081201),(1336,972895730301067411),(1337,9150553435095270719608),(1338,4280040988602571866120),(1339,13422952457),(1344,16913400008),(1346,16913006713),(1350,16913399905),(1353,138552693170293),(1354,1139548160853319868),(1355,1076479072627450006),(1358,138552693170260),(1359,16913072249),(1362,138550679904310),(1365,136352327770232),(1366,170980836548658),(1368,170980836565045),(1371,8486529194685113376822),(1378,1139516821281816738),(1379,1387177408263913501),(1384,131954818097257),(1388,16644489269),(1390,7932901679850289528979),(1391,8043748802220925706402),(1392,16643448885),(1394,13208337187768711561271),(1398,70126110225840185393356998),(1401,1139543212245352635),(1402,108203214755541699464314935),(1404,9150589481488032718968),(1405,626472621212277855036726567032),(1412,9335079445721360408708),(1413,16107962433),(1414,1008926177124515936),(1419,153937533730821),(1421,8377402724799867251619418779992086),(1425,107598678076773038438522948),(1427,108312969494662),(1428,9335137999114659471492),(1430,1333122671084699653),(1431,1040449725718405270),(1432,93696104699460626273189897),(1435,1265568673117290504),(1442,2271899778577775274351287710793772),(1446,12544308437712955416644),(1449,16644571233),(1451,138551350796352),(1452,574473094970082798742581878982),(1455,8892199942722308792465),(1463,136352864411737),(1464,1531279404549447685),(1467,8302007724501753921695),(1468,1607848844350603332),(1475,9076770979996407218326),(1481,8892393620598513279152),(1483,8892344075504382976160),(1484,12618104422856248696854),(1488,1121531562515169481),(1503,8449581680390569533588),(1505,15237433991633413062711),(1509,1540279456911474719),(1512,9076770979996205965462),(1528,136904768757975),(1529,9335137996365948010660),(1533,1130525566757953671),(1543,238050173173768),(1548,139101643472924),(1556,1139542662220480540),(1558,3991994022093203360272890240184331783192592388),(1565,1135026966690889852),(1572,107598678058758090038738980),(1581,72844901930781155439952032),(1583,138555109081153),(1586,1117016416471720056),(1590,8892393607403165581487),(1594,35666780062882019718381576),(1599,131956428742752),(1600,138554573062240),(1608,1112516666678870180),(1618,15033958525),(1621,138554572243041),(1623,1139547060267761784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695509 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b84005806511ed 0x2c47f405980b2 0x23bc33a88f680c3 0x2c02c806100ca) (w 0x19445704059896e 0x12ac0d0405980b2 0x16625d80590016 0x18625b800b11dd)) (q (w 0x5406f813d0369 0x111439884e9195e 0x12ac005806100b2 0x275200ac4bb097e) (w 0x2400983a301ee 0x5e410a40d5801e 0x37e1ce80cb02fa 0x18142f48a950af5))) (q (q (w 0x19e207bc45d152e 0x116209fca951652 0x4fc30286710f32 0x106c16a8215062e) (w 0xc5c07b41798422 0x275c0bc80af05aa 0xfbc02c84450836 0x12ec00a80d50f02)) (q (w 0x3de138800b0956 0xd9c46e813f0429 0x3dc06580df17f6 0x184210805905aa) (w 0x12ec00a80d5097e 0x3de138800b0956 0x17a42f3859d0af5 0x116c54b8365062e)))) (q (q (q (w 0xfbc3c080f7000a 0x2c138801501aa 0x12ec2558059088a 0x58c3c081a0800b) (w 0x12ec255800b000a 0x194c60787b4800b 0x34447f86370c3e 0x29dc39883cf08b6)) (q (w 0x18dc30f8702802b 0x4ec47f8a770e62 0x2c1a180150a12 0x13a402c844500c2) (w 0x12ac00280cf059e 0x2240ea40058976 0x9ba00ac3970042 0x236400a818d005a))) (q (q (w 0xb5433c860d0cce 0x32c0148112802b 0x23fa010c39f0162 0xa60058059088a) (w 0x44003800d01bd 0x187c0a58800805b 0x2dc414388e48113 0x1b944cd88f911ea)) (q (w 0x1e9432987b50f5a 0x2c02c84450e62 0x184014861f0c6e 0x2fc3df40b18782) (w 0x114c46c82ab0042 0x5420e8319026a 0x208c04481bb010e 0x3d409284070686))))) (q (q (q (q (w 0x1cc42128427065a 0x13f4282861f088a 0x12fc01688010a06 0x2b4200ac2d50842) (w 0x266c3d686bb040e 0x16400580b1002a 0xa431b800500c2 0x2c25d84ab0342)) (q (w 0x7c422283448017 0x16403084210016 0x5614683448017 0x392010c02314b5) (w 0x44444d40298ad6 0x3e2016c89d1132 0x15542af809d00ca 0x18045214059835a))) (q (q (w 0x183433c40618be6 0x21e2ce856f0a4e 0x92044c3070fe5 0x21c2b7838707de) (w 0xe1a043c8530b3a 0x2764298677004a 0x1e4c10c872f0719 0x85429a85e902e2)) (q (w 0x2bb404e834f07ae 0xff432b860b070e 0x143447885750916 0x22404381ad00b2) (w 0x16603289190c82 0xff411c81e70fb9 0x1f942ba848b0d92 0x864113805311e2)))) (q (q (q (w 0x21e0c081bd037e 0x1bda04ec57511e1 0x1640438aed00e2 0x2c45a809d0c82) (w 0x245c2aa850d033e 0xff424580651232 0xdda038c4b711e2 0x940f289bf15e6)) (q (w 0xe1c044805907de 0x214c038859d096e 0x67c00588b5013a 0x195a012c0651232) (w 0x9444d8649025a 0x22d2012c27d013a 0x962e5802500ba 0x166005803d1135))) (q (q (w 0x5c45a80250f15 0xe12012c1f3002f 0x199c4b2407187b2 0x27b2043c5eb0cf2) (w 0x1fc0fb409d8bfe 0x1c8437e40b18a1a 0x13c42778b0c817f 0x11ec04f89a10197)) (q (w 0x187448289250982 0x27e14186210c3e 0x33e26084af15bd 0x19044d580651231) (w 0x4443f140d584e2 0x204206fc7e50fde 0x15c44df40e5829a 0x1a443bb40f587fa)))))) (q (q (q (q (q (w 0x11d40c481da81ef 0x24da07cc55f003e 0x23a407c87770016 0x1cdc21b842f075e) (w 0x15c40c8858481f3 0xcac21780f90b3a 0x10bc16b82ea81f3 0x10b4125803e8227)) (q (w 0x17441ca80a9108a 0x14343bc807f0646 0x2d341d687371092 0x1ca44cd895d1376) (w 0x11cc3da87ad0f56 0xcac39a855b0d76 0x67c593832d0636 0x10bc104876d0c82))) (q (q (w 0x1cfc3128325086e 0x139c436403f8096 0x1cec192842f007e 0x5dc1ed84a4807f) (w 0x16c3cf82990a0e 0x143c3da86e510aa 0xcdc24287370b62 0x19442378075016a)) (q (w 0x9c419281cb085e 0x1d63a5873b0cda 0x1d4436805d03fd 0x16c203ac325141e) (w 0x1d1401f83b90226 0xfe19281cb01f2 0x2c22054c9c30649 0x12c054887102fe)))) (q (q (q (w 0x74c41e40a9864a 0x11cc054803f0ffa 0x10bc104876d065a 0x12c39f8325086e) (w 0xebc436403f8e6e 0xfe2178325007e 0xfc0bf82d706d1 0x1daa01fc325085e)) (q (w 0x1cea054c03d0016 0x1a4c474403f807e 0x1a1c148886c816b 0x1d141928075107a) (w 0xc940ff803f0152 0xc9401f874b135e 0x25a03ac0f7007f 0x1d4436842f075e))) (q (q (w 0x1d1204bc74b064a 0x17447480570d36 0x25c01f8777141e 0x25c34c8840812f) (w 0x25e01f8777064a 0x2fcc3a2803f0425 0x10bc1958b27012e 0xfe04b842f0ade)) (q (w 0xfe01f807511d1 0x7c42583af0491 0x10bc21b84b70eee 0x1d2a03ac03f07f6) (w 0x1d603a809780ae 0x10bc42083af0169 0x1cfc0e4874b0e76 0x21b203ac74500ea))))) (q (q (q (q (w 0x1ddc507869100ba 0x1d63a280750152 0x2a63a280a901ed 0x25a05ac4c50e89) (w 0x2a43dc803f143a 0x1d41cc839d0742 0x32422240978e8a 0x2a43dc80b5012e)) (q (w 0x1d41cc83a1073a 0x2a635488e8812f 0x32205ac0570e89 0x15bc00f8435098a) (w 0xca40548a0b08fa 0x12dc3bb842f00ea 0x1d1401f80970e86 0x3aa054c0b50e96))) (q (q (w 0xe641d080a901f2 0x2d63a28075073a 0x2d43b5804511d9 0x10bc1d788e9141e) (w 0x6843a280a901d6 0x1d41d08399073a 0x2a632180d480eb 0x5a05ac3fd0305)) (q (w 0x1a4442840d580ae 0x3de0ee81c881d7 0xa82065c4eb0195 0x100c02840f982fe) (w 0x2360bf808c80a3 0x76204ac2850129 0x15f42c34113972e 0x4b62be8b44824b)))) (q (q (q (w 0x21209ac62d0881 0xc0c1dd40858352 0x19e3118066827f 0x1d204cc4030131) (w 0x5c6474814b8d0e 0x14a20bbc68b00e9 0x146a0bcc52503de 0x1a3403a417d8bfa)) (q (w 0x17446f417f8e86 0x1aea0c1c075141e 0x1eb40c188e90c66 0x6bc4744183935a) (w 0x17dc15d874300ba 0x6240c189ed04c2 0x60e03a8a0f0aaa 0x60c39b826502e1))) (q (q (w 0x60e195803f085e 0x60c3b6806502e1 0x60c505873e8307 0x60c2ba873a8307) (w 0x1720c1c171085e 0x1cea0c6c171141e 0x23a421a860907e6 0x10bc03a80c90d3a)) (q (w 0x12e40c68743007e 0x32424381708193 0x3240bb87768193 0xe0c08f80988193) (w 0xff4245838d147e 0x1a8c1ef87770f3e 0x1cec02e85750e86 0x99439b81890aaa))))))) (q (q (q (q (q (q (w 0x52c47480650eda 0x1d2c064873f08d6 0x10bc03a8a0f0306 0x5fa01fc32b007e) (w 0xfe01f88e9088a 0xf7461d40758296 0x14425a81df0a12 0x14c02d87f102d2)) (q (w 0xcca04cc3fd090a 0x26429b8835130a 0x204c28787b50dca 0xc24284b9127a) (w 0x11bc18384370886 0x2404498814912b2 0x26649181d31156 0x22f2064c7c91021))) (q (q (w 0x13fa08fc94d00ba 0x2cbc1f8894501ce 0x3bc49d847b10da 0x8c021809681cf) (w 0xcb452d8385015e 0x11ec4ac80e70f6e 0x5f421340238312 0x22ba021c99b12ba)) (q (w 0x104421386010bfa 0x2d4a04bc1890c5a 0x2401f40af860e 0x2e5c0608013001e) (w 0x120432885410f02 0x39e0888a9c8183 0x64c3498045116d 0x2ab43c4414b8b96)))) (q (q (q (w 0x5c644e82451052 0x1d40e780d9124d 0x22740b880ed01e2 0x3c649280d10296) (w 0xcdc48284730335 0x52e0c4855f065a 0x5c600c82e90459 0x2e1c1c1814b16b1)) (q (w 0x1d32078c92501e2 0xfac0658b0d0832 0x1e2441480f107ee 0x15ac3258245155a) (w 0x18742e58171124e 0x11940ed40f1924a 0x249c1af80f08297 0x52c30e85cb02e2))) (q (q (w 0x2704492855f0312 0x964135877681e3 0x5c61f58b0c8297 0x19449386750ba5) (w 0x5dc5d0892482ef 0x245432388f308ca 0x11cc49788b708d6 0x22dc239892f088a)) (q (w 0x5f622288b682ef 0x1dda0bfc44b0bcd 0x3b64d0845b01da 0x71c35881871659) (w 0x42408380b10e7a 0x2b9409581290076 0x16e437d878f0de2 0x9fc392872712ba))))) (q (q (q (q (w 0x36c09e844f017e 0x133c065882905ea 0x143448a892911a6 0xe1201dc19f0c3a) (w 0x2c8c196814b13ba 0x8d42c6895d07d6 0x18144148679017e 0xec067845901da)) (q (w 0x131416a84c1100e 0x24942c8861d0326 0x24b40e98003113a 0x14bc45b846510ae) (w 0x245447982590826 0x24140be892f08de 0x1274123403b82ee 0xd64063821115ba))) (q (q (w 0x268407687770296 0xea05fc25910ae 0xee0be892f0d1e 0x194063c68f125d) (w 0x56c0268a1081db 0x1194449839f043e 0x24b42b581b106be 0x22dc59781d301da)) (q (w 0x5dc482846f122a 0x249c032892f11e6 0x24540d880cb0076 0x23cc0bb890508de) (w 0xec4938065125e 0xcdc026814a82b7 0x24b42b5815b0736 0x23cc597835f01da)))) (q (q (q (w 0x194497846f122a 0x2414232803b124e 0x1140c9403b82ee 0x1362e5805d125e) (w 0xc02680f11139 0x22dc2e5805d125e 0x1360bb89050076 0x241434484af1261)) (q (w 0x3b6026892d02ee 0x227406880d91249 0xa444938bd11742 0x31c45b80650c8e) (w 0x31fc49884c1161a 0x104c026892d01da 0xec0bb890508ca 0x32440178178809b))) (q (q (w 0x249419e8573177e 0x1824324889d0db2 0x241401d84650c0e 0x24bc032892702ee) (w 0xbe026891508de 0x11bc49784651741 0x249436c85d2818f 0x194493802f018e)) (q (w 0x13448a846f125e 0xbe479803b116e 0xebc585403b8126 0xbc349892f005e) (w 0x11bc01d892e805f 0xbe479802f122a 0x2c2a010c0270041 0x22c01f40278b96)))))) (q (q (q (q (q (w 0x4cc09b810d021e 0xfe15a8a5c8077 0x64a026c68d0241 0x157c4938925012a) (w 0x22e34988b70ab6 0x175c2df8ac50cf1 0x64c14186650f4e 0x156c2af8927124a)) (q (w 0x2c3434988b710ae 0x23cc04583eb07ee 0x18740d1408b9382 0x4f40fa40938cda) (w 0x25601784c5100e 0x180404a84271209 0x1eb4394899b04f2 0x36c04986530f6a))) (q (q (w 0x18dc183802f05ea 0x5fc493409385aa 0x21c333856b12ca 0xc1c0d188570cf2) (w 0x3fa04ac2d50cda 0x32c23180d11662 0x18042c685a30086 0x10e4cd8427080e)) (q (w 0x31e33283f702e1 0x15ac0218679010e 0xbc42b864b06be 0xb5433683070346) (w 0x19e406380948087 0x16e4151408785aa 0x1fc2a480b10642 0xcc41438185033e)))) (q (q (q (w 0x143441d8b23065e 0x15c4948043124e 0x19b418381a30506 0x1ed4372872905aa) (w 0x21c2c687ad12ba 0x27c32987ab1376 0xbc31b80931052 0x241423d80be8087)) (q (w 0x21c2d180cb0086 0x27c32987ab1376 0x20a431b8283005e 0xf3c3cc40438126) (w 0x199c22c8b0d12ca 0x19e4302860f0cca 0x10c479408790ae 0x24e4f689248087))) (q (q (w 0xd8c04940958b3a 0xac40c08425065a 0x1b14122895f1352 0x5d43da87ad1336) (w 0x23ca049c043005e 0x1304065808708f6 0x241442682b1012a 0x1b143c488290126)) (q (w 0x5d412287b50e52 0x2704045802f0086 0x172c022402f8506 0x64c4e0802f113a) (w 0x1d2017c6911396 0x26004800f0026 0x2262007c4bb0956 0x4e459800b007a))))) (q (q (q (q (w 0xa5c005803d1255 0x1a4c4584043805e 0x2c01e8896808b 0x4a022c02f008a) (w 0x4ec23080d1049e 0x88c022800f02a2 0x21e017869300ae 0xa627485bd0051)) (q (w 0xa434980871175 0x88c0218045001e 0x1c8a043c02f00ae 0x2c01e808d156e) (w 0x4ec0148631010e 0x3c230815101a2 0x1a4c0098043008a 0x12dc02b8223005e))) (q (q (w 0x10e5428029805e 0x251c45585571069 0x21e0b382c8808b 0x2a72045c0290199) (w 0xa454f408d8052 0x22ac4fa88348127 0xb0c4af4095928e 0x2c60148aa4813f)) (q (w 0x2a4c343840b0089 0x12a42768008808b 0x31e25480b4817f 0x22065c4850a12) (w 0x11fc0a881df077a 0x251c4c1893c819b 0xb442b88687012a 0x77c00483b70b02)))) (q (q (q (w 0x11fc05c8151019a 0x219c1fe808b011a 0xa434780350162 0x3b60218093005e) (w 0x1a1c04a8ab11279 0x241ed8a0d0ad6 0x32c00181df017e 0x2c40768485096a)) (q (w 0x219c34783fd006a 0x24c0218029005e 0x1a1c4b38834812b 0x58c09d808d08e6) (w 0x1a3c01a80b1012a 0x3b6021802f0052 0x1a1c41a82431025 0x3b4025822308de))) (q (q (w 0x58c34780350162 0xa4017809502ce 0x28f204ac0930086 0x2e402240ed8e52) (w 0x23423988670116 0xa434780350162 0xd60218093005e 0x15ac0bd835f15d9)) (q (w 0x22c1fe847f006a 0x24c014802f10ce 0x2fc1ed84f6806b 0x12d428481df141a) (w 0x219c3438098808b 0x24c04a80350096 0xbc27c80290086 0x1c00680748053)))))))) (q (q (q (q (q (q (q (w 0x36c35f40078022 0x4606d84de801b 0x692017c2bb1431 0x43c097403585b6) (w 0x12cc2638c5b0012 0x10e003815d05b6 0x1eda046c4f91615 0x8fa049c1890846)) (q (w 0xb0414440958d2a 0x2c01e88a88133 0x230c078ca690163 0x2be4067845a81ff) (w 0x28dc101883301a2 0x3bc49d847b048a 0x27b2067c0070982 0x18b44d6899b134e))) (q (q (w 0x6c400c8944821b 0x18ac57d8af91152 0x6626080ef1276 0x22a43278bd11371) (w 0x11ec20980d101b6 0x2f4446b8a728267 0x193c25789b915be 0x9cc4a280d91152)) (q (w 0x14c02d87ef0802 0xbfc56c40d981f6 0x3cc021413796be 0x1c2021cad905fe) (w 0x2f44539833f0042 0x193c25789b915be 0x11ec26080cf1152 0x2044147892f0826)))) (q (q (q (w 0x10041e84021800e 0x45c15885eb03d2 0x1c07c85710b3a 0x4dc0af80a080e3) (w 0x17d44c040a1800e 0xdc2138127078a 0x1c6c134875b0232 0x147a067c62d04c2)) (q (w 0xe9c3628783013a 0x1d1c3ae87590752 0x1b740c4862d006e 0x6dc1024037821a) (w 0x1ec2cd80970372 0xbdc01b838f078a 0xe4406782bf1392 0x1e5c35c84d909f6))) (q (q (w 0x20cc04080d30e9e 0x14c02a84010142 0x1c140aa81030fde 0x1b743b887c7162e) (w 0x1c449d8189021a 0x253433680211222 0x23fc0a785cb11ce 0x24bc14788111186)) (q (w 0x24bc057892f0dd6 0x29cc0e789448043 0xd641f58bd10046 0x1e2445489b90c9e) (w 0x1b7436d895d12c6 0x3bc49d862b0826 0x20cc09980d90cda 0xa3c2e584c10032))))) (q (q (q (q (w 0x104c2328811029e 0x2dbc46480ef1276 0x1c461892f0042 0x24bc057892f0dd6) (w 0x59403780348033 0x14c45484010476 0x554081800d0fde 0x24ec0a3810d0dba)) (q (w 0x230c02180711066 0x23fc08a89111192 0x1c497828f0032 0x24bc057892f0dd6) (w 0x664aa80ff001b 0x11fc23085390011 0x8e00389868043 0x259201ac00704a1))) (q (q (w 0x1c56f4037800e 0x15600383608087 0x292037c0070451 0x1c0234071800e) (w 0x1ee0038084808f 0x21a01dc0070075 0x16c0a14007800e 0xbdc27180768103)) (q (w 0x18c0348125025a 0x26401f866f0216 0x1eec37781190236 0x1b7436d86e7135a) (w 0x196c161862701f6 0x19044cc853e807f 0xfa031c0db013e 0x843f780d100b6)))) (q (q (q (w 0xb44066859f02d2 0xff42e588e7129a 0x1543278515027a 0x5ec4a280631152) (w 0x12c48880b91066 0x3446180b112b2 0xfe47f80190ae2 0x18e4533801b1859)) (q (w 0x6e3db85550a1a 0x18e1af837315d9 0x165c2ca801b128a 0x239c4a6865b0cde) (w 0xff423f804b0c4e 0x2c44ac88110586 0x32408481071276 0x9a43e081190236))) (q (q (w 0x1c6c36289bb0f06 0x62456387130e32 0xb0c09e803f1276 0x20cc05889591022) (w 0x23fc00c88c30172 0x59c0fe4019801a 0x230c47f8019007f 0x1a64e38019801a)) (q (w 0x2164ac868d0031 0x22a2043c055195d 0x82c13685c900aa 0x15c40bd89bf128a) (w 0x12c48880190d92 0x23fc03483fd1022 0x13ac42d4097801a 0x65c068835f06e6)))))) (q (q (q (q (q (w 0x27e43fd89451066 0x641e4863d05ce 0x3447f804b1222 0x29c1e9806a8133) (w 0x1e543cd84510d96 0xcbc19881e10b36 0x25143db857f0926 0x18b4473854f0ad6)) (q (w 0x22a404381890b96 0x9a408c811b0132 0x258c37d87830dc6 0x250438987190e36) (w 0x244433680971276 0x39400688ff0096 0x1a400c88110572 0x317c00684bf010a))) (q (q (w 0x41c00d400d8032 0x46c0f0810b0212 0x1e0c13484930232 0x1c6438d832f1376) (w 0x18b413080930e26 0x2de43db40198312 0x28bc479401b865a 0x1772034c00d0902)) (q (w 0x143ce406b896e 0x14540408584e2 0x23cc2538291112e 0x160068a2f00d2) (w 0x21449389351249 0x2e8434a86890292 0x34241864700ca 0x22e2034c005047e)))) (q (q (q (w 0x2282042c89f0522 0x21e03288bb0522 0x843d9877b02e5 0x12ac25d800f016a) (w 0x120c3238891113a 0x6c1c240938292 0x3cc0b5840700be 0x840a887b3085e)) (q (w 0x3c05a8a7104c6 0x12ac03884bf0976 0xa4445b804b0026 0x21431580870126) (w 0x120c32381491742 0x1a2411f401b812a 0x1400680690036 0x6a034c08d0037))) (q (q (w 0x1c422d40858d2e 0x1c624184eb01e6 0x30a400cc2b90031 0x250c0388831028a) (w 0x12c48788e300ca 0x229c0558939011e 0x22433e8085125a 0x10dc00680050036)) (q (w 0x172c02e400580d2 0x22c4002800d0037 0x1a6416b88f280d3 0x21634c806880e3) (w 0x1a400680d711e5 0x5844114087810a 0x3c0a680190f02 0x23e446384bf1002))))) (q (q (q (q (w 0x120447a806511ee 0x26b44a08c188033 0x1f8411381c30df2 0x6242aa801914ee) (w 0x23dc47988f511de 0x21c047807100ca 0x1a40068005010a 0x160068005075e)) (q (w 0x3c4497400d818a 0x664618955001a 0x14034ca551241 0x255434b801880e3) (w 0x43c097813e8033 0x57417f823b006e 0xc2428044810b 0x2ddc14f404587fa))) (q (q (w 0x8ec3014087890a 0x1a0c372893b02b2 0x20c161875d0b1a 0x2c44ac801901ee) (w 0x14490846b0812 0xe0404d87b88107 0xac4341893b0ae2 0x144908319000e)) (q (w 0x2140688a74800f 0xc443f7875f00b6 0x12b4003823b006e 0x189c17f80831022) (w 0x11ac20480b112b2 0x248400c80871222 0x344978991000a 0x230c09188ff15b2)))) (q (q (q (w 0xb0c2708140800f 0x1c41980dd027a 0x2c44ac80051242 0x20e461800d125e) (w 0x244406e84e10269 0x248404188110972 0x24bc0038833000a 0xf7414f4083801a)) (q (w 0x1fbc02881690196 0x1b8c07d808100a6 0x4f40c48ac70e36 0xc25c893b1022) (w 0x20c2358a231222 0x3449780b112b2 0x230c003883301ba 0x1e00c80051242))) (q (q (w 0x1e003868d00e1 0x2882006c0230075 0x230a00cc037061a 0x35201dc9590162) (w 0x3202028c007000a 0x522038c051151a 0x13e4002808381aa 0x21e0038071010b)) (q (w 0x1c43448085000d 0x20e27c808280e3 0x8fa042c0171245 0x1c604380710d1a) (w 0x99a043c68d0109 0x1c0438007000a 0x7441c54087800a 0x236028808e8113))))))) (q (q (q (q (q (q (w 0x172c003805d0f39 0xa44003408f80e2 0x1460288b57011e 0x24e34c808d000d) (w 0x23c32483f31161 0x1c03885cb00ba 0x2540468699012b 0x1a64028408d800e)) (q (w 0x400980ba80a3 0x1a0c25e802e8003 0x122c35788b900da 0x22c445988b70aea) (w 0x1c42e5806500ba 0x110c003808f0c92 0x1404380510002 0x1744594005811a))) (q (q (w 0x172c003800508d6 0x24c046808700e2 0xe0c1e58370800b 0x248c02c88b4800f) (w 0x1601480048027 0xbe492803d1279 0xf647e804b121d 0x14647881c911dd)) (q (w 0x16606584b5017d 0x82038c1e31169 0x186a010c0f30c9e 0x5b44ac405580aa) (w 0x2562043c8c50052 0x21c002802907da 0xa45a987ae810f 0xf943b9408d810e)))) (q (q (q (w 0x11f41f2806b08fa 0x23fa035c087011a 0x1114043c02901de 0x1a2035c00500d6) (w 0x7e4034c06b0052 0x23400d8caa811b 0x35200dc0690292 0x6e00d806900d6)) (q (w 0x1a2c00d40698d1a 0xf601e891e8037 0xbd427087850021 0x1ae00281d28023) (w 0x31c023408d9186 0x14043833d0ae6 0x23e4b18b1a808f 0x21c2e5800300f1))) (q (q (w 0x263402388b68007 0x21c32884211162 0x6c0018087088a 0x3e2001c00500d2) (w 0x41200dc00505aa 0x1baa023c0fd00c2 0x2bc46189550036 0x6e01488ff0052)) (q (w 0x6e00d85cb0b99 0x111434c81391189 0x186345801b000a 0x2302034c0050889) (w 0x1840028699088a 0x21200dc6950036 0x1410a40618392 0x24e0028216810f))))) (q (q (q (q (w 0x8c204ac0050439 0x140d54097800a 0xd600280348133 0x4e200fc005003d) (w 0x1412d409b800a 0x13e002804e813b 0x2f204fc0050365 0x1402040a1800a)) (q (w 0x29600281a88083 0x1ea053c0050185 0xa44aa4005800a 0x2be014892e80f7) (w 0x24b401480b7125d 0x6c02640bb8036 0x2f603488b6809b 0x24bc05d8915009a))) (q (q (w 0xa62026c01b0052 0x1d205dc30705ae 0x2ec02640a7814e 0x9602b80248177) (w 0x22e05d80030115 0xc22180d50689 0x22e05d808b0d1a 0x2ee41a800b1039)) (q (w 0x16201800516bd 0x1fbc02981690111 0x204409e808101f6 0x113c39386e3007e) (w 0x2514419819f01b6 0x15c41fe847f0172 0x230c47f82d702f6 0x13416b80290116)))) (q (q (q (w 0x940738070807f 0x10144c740258006 0x18940cf8079008e 0x22d4235806101c6) (w 0x2a400188b3041a 0x83c0248074808f 0x1cc21c8093001a 0x104306809d044a)) (q (w 0xc645af8037046e 0x1fba006c571014a 0x3408081c5000a 0x20cc4c8806f001b) (w 0x105c204846b091e 0x174490891101c6 0x10600180250ae2 0x104029c06911fd))) (q (q (w 0x6c2978047033e 0x134045803f004a 0x22ec032820c8083 0x1a140b787ee808f) (w 0x1d9436d87cb06ae 0xbd42708bcb1786 0x8c006406f81c6 0x27c03788331322)) (q (w 0x2514071840908d6 0x196c054805d1242 0x11c00584430c4a 0x3601280030502) (w 0x1fbc2d98403143d 0x1b6c3e583570d0a 0x13845e58bc30eca 0x14a037c0e305ea)))))) (q (q (q (q (q (w 0xc0208047001a 0x22c01f80250036 0x2ac4aa400d809a 0x3447e800d0052) (w 0xc0ce890e804b 0x10603488c0807f 0xc487811112aa 0x34012891f007e)) (q (w 0xa4454400d809a 0x227445382d7004b 0x224201fc01b001a 0x22ac454868d00d2) (w 0xc01f890d005a 0x1a5c006c01b001a 0xa4034892e805b 0xfe00d802d116e))) (q (q (w 0x22c2023c14912b1 0x11c00588c3034e 0xfc00d8029005a 0x22ec03489448037) (w 0x34344801a807f 0x110c03083448037 0x354221404d8d12 0x13400189110d12)) (q (w 0x34001801b0052 0x22440348024801b 0x54a006c00d005a 0x160a00dc05b166e) (w 0x15c402a40258052 0x3402780f50d92 0xa44aa895911fe 0x2643468697004a)))) (q (q (q (w 0x542214025801a 0x26434680250006 0xa40464003801a 0x3404c8003001a) (w 0x3605080a68007 0x5619889ff0ba1 0xc014801f125d 0x960cc8084803f)) (q (w 0x1a64460809b02ad 0xb600f8069003e 0xb400f80b71259 0xb2026c695005b) (w 0x7c02680bd004e 0x3ac00fc01f004a 0x7c21b80d4804b 0x9e34580251482))) (q (q (w 0x9601380690049 0x9e00180b31279 0x7a015c02b0329 0x7e65280250242) (w 0x7c0348025015d 0x6e113801a803f 0xa449d84e711e9 0xc00f89171272)) (q (w 0x9421b8026804b 0x24ec034818e804b 0x9600180250052 0x3c33b83ef18d9) (w 0x9e01a8233006a 0x82016c2270edd 0x139c14c40218976 0x13e4023800b04e2))))) (q (q (q (q (w 0x2b2026c01f006b 0x1cf4358824d081a 0x2bd407d803906aa 0x1e3c37185d100fe) (w 0x1c84392872712ba 0x200447b850d147a 0x9c424f873100ca 0x88415e404f81b6)) (q (w 0x1cb400a88f9039a 0x1b8c4cd895d12c6 0x200407086dd0db6 0x12dc4778629009e) (w 0x12fc0a280db009a 0x13e4023863d05d2 0xb43f04015803e 0x23dc0b0819f14ee))) (q (q (w 0x119439880650182 0x67c00d402d89d6 0x3040b088f70fc2 0x23bc01688ff00ca) (w 0xd441184eb096e 0x11c01282e9002a 0x5600f84f90052 0x5400dc09b1185)) (q (w 0x13e401480470016 0x11840074015803e 0xcc0188086805b 0xff425d8043070a) (w 0x17c013847f0956 0x12fc0b5802d14e6 0x11c273847f03da 0x22a4010809509f2)))) (q (q (q (w 0x8627c804709ce 0x8447f8099112d 0x82013c01f060e 0x13e402384e70162) (w 0x6c03480b08043 0xa40238015004e 0x248200ac01f09f2 0xd447f4017802e)) (q (w 0x9e00f854f17e2 0x2fc4013802111fd 0x11c00b80150a9e 0x56014801f09f2) (w 0x1fbc0b480cd0a0d 0x1b8c2a480810b66 0x28f439287270f1e 0x2e441980db07fa))) (q (q (w 0x5c031803e802f 0x230c05c883305ea 0x12c23f83fd0d1a 0x5200bc003003e) (w 0x5c47f40218d1a 0x5e00a8029004a 0x5c27380e90029 0x1ac5554017803e)) (q (w 0xa400b88a9002a 0x1a404c8090804f 0x5600b8015004e 0xa4490802104cd) (w 0x12fc0984015802a 0x7c014895500d2 0x41c3604017802a 0x1cf4358824d081a))))))))) (q (q (q (q (q (q (w 0x2bd44bc803906aa 0x1e3c37185d100fe 0x1c84392872712ba 0x229c06d8a3d007a) (w 0x1a446088e30132 0x203c03289430a1a 0x9441882ed002e 0x18e400f80691182)) (q (w 0xa44aa80651286 0x2cdc4bc4021802a 0x1fb4230805b01a2 0x67c0b0800f0552) (w 0x2642bc88a70226 0x250c24086470cae 0x13ac03488c100ca 0x203c0f58003123e))) (q (q (w 0x1a44608021002e 0x5400f802912aa 0x255403289430aaa 0x3e0128029002a) (w 0x7c27c8057008d 0x3c014868d002b 0xb940eb8022802f 0x162c6244005800a)) (q (w 0x1ce435c818b037e 0xa62010c42d0e0e 0x20403e4023860e 0xd4c08481c70d9a) (w 0x1bc457a81290256 0x1c9c2dc878f0dc6 0x28f4162827f0e4a 0x25141e0850d033e)))) (q (q (q (w 0x77c2a7856b0012 0x10dc0128045096a 0x196c071894d0c76 0x3c27080b112b2) (w 0x204409e88a905ea 0xa401188c30972 0x2600f848507fa 0x2c8c249801d00ed)) (q (w 0x1c9c4ae80670de2 0x14340cf8a3d05be 0x153c2b5858d128a 0x239c4a685e90bce) (w 0x256418b862301c6 0x251407687cc803b 0x742d985bd0d0a 0x196c31d8025053e))) (q (q (w 0x3c27080b112b2 0x12e440888a905ea 0x240b487ef07fa 0x8c461801f1066) (w 0x1fbc02d80110052 0x22a4007800902d2 0x230c25c88111066 0x23fc014801f0046)) (q (w 0xdcc4a240098052 0x11ac037848f033e 0x20cc00489110812 0x196c454800f0c76) (w 0x8c46180b112b2 0x23fa004c029003e 0x230c004816300b2 0x4600f80290046))))) (q (q (q (q (w 0x67c4a2821f18c9 0x1d9c3948275032e 0x7c071863b1732 0x1d045b8831e803b) (w 0x1ec413a87211336 0x14342aa8655033e 0x9e235840901c6 0x25142b585bd1419)) (q (w 0x136c25e8c65004e 0x22a44a6800f003a 0x2c44ac86230cb6 0x244401280231186) (w 0x7c1fe80290022 0xac043401d8006 0x12410740278006 0x3463a84cf0032))) (q (q (w 0x16c04b810f004e 0xc6406f8037046e 0x11ac0b1843716be 0x7447f400d814a) (w 0x38c31d800d05ca 0x8c46180091152 0xa40088911003e 0x111c002400d801e)) (q (w 0x71439486e50fde 0x3440880f70eba 0x24008891108d6 0x230c05889590c46) (w 0x7c45480e30046 0x2534007863b004a 0x1ac52640058052 0x16014800f000a)))) (q (q (q (w 0x20a004c01f023a 0x1400f800f086e 0x28c30d8b92801b 0x1b41cb80070772) (w 0x15d4006866d000f 0x3c21b848b07fa 0x2400f800500ca 0x1a34028400d8006)) (q (w 0x3c21b8009001a 0x295c11e80208013 0x165417982ef0c02 0x2c8c13a827b030a) (w 0x1df439487651892 0xcb43c987910dee 0x16cc51f8549011e 0x283432d86230f62))) (q (q (w 0x14342aa819f01c6 0x22ec44884b503f6 0x15d402e811f0036 0x18ec21b802507fa) (w 0x127c3288065001e 0x1424384210012 0x1403c8003003e 0x15d4003400d8012)) (q (w 0x7c032848b07fa 0x13e400080790006 0x2421b800d003e 0x1404c800f000a) (w 0x102002c07b0003 0x60008005002e 0x2c44f40058d2e 0x13e449e88b9005e)))))) (q (q (w 0x26243ed40078006 0x1bfc227822b0176 0x67c05a87930e52 0x224401f8579106e) (w 0x80432384ab0cae 0x11c01d806900ca 0x4c2e584f90052 0x1400380010aba)) (q (w 0xea001c003003e 0x7c00180290132 0x540008689000a 0x86890052) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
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
  intro h10 h12 h20 h36 h63 h64 h92 h110 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695509 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3949 u36 36),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1144 21),Z2056,(R u57 Z2928 57)⟩,⟨⟨Z331,Z4041,Z331,Z331⟩,(R u92 Z1369 92),Z2255,(R u63 Z3227 63)⟩,⟨⟨(R (R u12 Z590 12) u28 28),(R Z4112 u36 36),(R (R u12 Z590 12) u28 28),(R (R u12 Z590 12) u28 28)⟩,Z1587,(R u110 Z2465 110),Z3517⟩,⟨Z883,Z1859,(R u37 (R u21 Z2719 21) 37),Z3778⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3968,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u20 Z1193 20),Z2117,(R u57 Z2950 57)⟩,⟨⟨Z404,Z4058,Z404,Z404⟩,(R u21 Z1456 21),(R u101 Z2316 101),(R u64 Z3279 64)⟩,⟨⟨Z718,Z4130,Z718,Z718⟩,(R u37 (R u1 Z1677 1) 37),Z2574,Z3574⟩,⟨(R u20 Z946 20),(R u101 Z1898 101),Z2792,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3988,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1231 u84 84),Z2191,(R u57 Z3014 57)⟩,⟨⟨Z495,Z4075,Z495,Z495⟩,Z1518,(R u110 Z2372 110),Z3334⟩,⟨⟨Z781,Z4149,Z781,Z781⟩,Z1754,Z2637,Z3651⟩,⟨(R (R u20 Z1014 20) u28 28),Z1958,Z2842,Z3879⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4006,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R (R Z1309 u10 10) u28 28),Z2221,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u12 Z521 12),Z4093,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1546,(R u63 Z2401 63),Z3436⟩,⟨Z812,Z1800,(R u20 Z2665 20),Z3718⟩,⟨(R u21 Z1086 21),Z2009,(R Z2906 u128 128),(R Z3906 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3953,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1158 85),(R u57 Z2067 57),(R u121 Z2937 121)⟩,⟨⟨Z336,Z4045,Z336,Z336⟩,(R u92 Z1375 92),Z2263,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z621,Z4117,Z621,Z621⟩,(R Z1627 u28 28),(R Z2486 u128 128),Z3525⟩,⟨(R u20 Z898 20),Z1868,(R u101 (R u85 Z2745 85) 101),Z3784⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3972,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u20 Z1200 20),(R Z2141 u10 10),(R u57 Z2954 57)⟩,⟨⟨(R u1 Z420 1),Z4062,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1488 85),(R u110 Z2356 110),(R u64 Z3283 64)⟩,⟨⟨Z747,Z4135,Z747,Z747⟩,(R u101 (R u65 Z1703 65) 101),(R Z2591 u122 122),Z3579⟩,⟨Z980,(R u37 Z1908 37),Z2796,Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3993 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u57 Z1245 57),Z2195,(R u121 Z3029 121)⟩,⟨⟨(R Z506 u76 76),(R Z4080 u36 36),(R Z506 u76 76),(R Z506 u76 76)⟩,Z1529,(R u110 Z2377 110),Z3375⟩,⟨⟨Z786,Z4154,Z786,Z786⟩,Z1760,Z2643,Z3668⟩,⟨(R u85 Z1060 85),(R u37 Z1970 37),(R Z2858 u127 127),Z3883⟩⟩,⟨⟨⟨Z262,Z4010,Z262,Z262⟩,(R (R Z1314 u10 10) u28 28),Z2226,(R u121 Z3150 121)⟩,⟨⟨Z532,Z4098,Z532,Z532⟩,(R u63 Z1560 63),Z2413,Z3454⟩,⟨Z823,Z1810,Z2678,Z3725⟩,⟨(R u85 Z1106 85),Z2042,(R Z2910 u128 128),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3958,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1168 85),(R u57 Z2083 57),(R u121 Z2941 121)⟩,⟨⟨(R Z347 u69 69),Z4050,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u92 Z1427 92),(R Z2273 u76 76),(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨Z657,Z4121,Z657,Z657⟩,(R u92 Z1643 92),(R u121 Z2516 121),Z3559⟩,⟨(R Z930 u84 84),(R u37 Z1875 37),Z2765,Z3791⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3977,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1217,(R u110 Z2154 110),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R u65 Z437 65),(R Z4067 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1500,(R u110 Z2362 110),Z3319⟩,⟨⟨Z772,Z4139,Z772,Z772⟩,Z1732,Z2615,Z3620⟩,⟨(R u20 Z990 20),(R u101 Z1932 101),Z2804,Z3862⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3997,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1265 121),Z2205,Z3052⟩,⟨⟨Z512,Z4084,Z512,Z512⟩,Z1537,(R u63 Z2385 63),Z3395⟩,⟨⟨Z792,Z4158,Z792,Z792⟩,Z1782,Z2648,Z3696⟩,⟨(R u85 Z1066 85),(R u101 Z1986 101),(R u64 Z2868 64),Z3897⟩⟩,⟨⟨⟨Z289,Z4014,Z289,Z289⟩,Z1341,(R u12 Z2236 12),(R u110 Z3192 110)⟩,⟨⟨Z556,(R Z4104 u36 36),Z556,Z556⟩,Z1570,Z2426,Z3465⟩,⟨(R u21 (R u1 Z836 1) 21),Z1817,Z2685,Z3759⟩,⟨(R u85 Z1110 85),Z2046,(R u57 Z2917 57),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3964,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1182,(R u121 Z2102 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z396,Z4054,Z396,Z396⟩,(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u110 (R u101 Z2307 101) 110),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z4126,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,(R Z1656 u128 128),Z2562,Z3568⟩,⟨(R u20 Z941 20),(R u101 Z1890 101),Z2776,Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3984,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1224,Z2179,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u65 Z450 65),Z4071,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1512,(R u110 Z2368 110),Z3325⟩,⟨⟨Z776,Z4144,Z776,Z776⟩,Z1750,Z2620,Z3641⟩,⟨(R u20 Z1008 20),(R u101 Z1937 101),(R u63 Z2824 63),Z3868⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4001,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,(R u121 Z1277 121),Z2217,Z3105⟩,⟨⟨(R u12 Z517 12),Z4088,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1541,(R u63 Z2392 63),Z3427⟩,⟨⟨Z801,Z4165,Z801,Z801⟩,Z1796,(R u20 Z2654 20),Z3712⟩,⟨(R u21 Z1077 21),(R u101 Z1997 101),Z2889,Z3902⟩⟩,⟨⟨⟨Z308,Z4037,Z308,Z308⟩,(R Z1364 u28 28),Z2250,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u12 Z574 12),(R Z4108 u36 36),(R u12 Z574 12),(R u12 Z574 12)⟩,Z1580,Z2435,Z3509⟩,⟨(R u85 (R u65 Z862 65) 85),Z1851,(R Z2696 u84 84),Z3764⟩,⟨(R u21 Z1130 21),Z2052,(R u57 Z2924 57),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3950,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1145 21),Z2057,(R u57 Z2929 57)⟩,⟨⟨Z333,Z4042,Z333,Z333⟩,(R u92 Z1370 92),Z2257,(R u63 Z3231 63)⟩,⟨⟨(R (R u12 (R Z591 u10 10) 12) u28 28),Z4114,(R (R u12 (R Z591 u10 10) 12) u28 28),(R (R u12 (R Z591 u10 10) 12) u28 28)⟩,Z1591,(R u110 Z2472 110),Z3519⟩,⟨(R u20 Z894 20),Z1865,(R u37 (R u21 Z2720 21) 37),Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3969 u36 36),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u20 Z1194 20),(R Z2138 u46 46),(R u57 Z2951 57)⟩,⟨⟨Z405,Z4059,Z405,Z405⟩,(R u21 Z1462 21),(R u101 Z2317 101),(R u64 Z3280 64)⟩,⟨⟨Z724,Z4131,Z724,Z724⟩,(R u37 (R u1 Z1678 1) 37),Z2579,Z3575⟩,⟨Z954,(R u101 (R Z1904 u69 69) 101),Z2793,Z3833⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3990,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1235,Z2192,(R u57 Z3015 57)⟩,⟨⟨Z502,Z4076,Z502,Z502⟩,Z1519,(R u110 Z2373 110),Z3337⟩,⟨⟨(R u12 Z782 12),Z4150,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1755,Z2639,Z3661⟩,⟨(R (R u20 Z1015 20) u28 28),(R u37 Z1959 37),Z2851,Z3880⟩⟩,⟨⟨⟨Z258,Z4007,Z258,Z258⟩,(R Z1310 u28 28),Z2222,(R u57 Z3124 57)⟩,⟨⟨(R u12 Z522 12),Z4095,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1551,(R u63 Z2402 63),Z3437⟩,⟨Z813,Z1801,Z2674,Z3721⟩,⟨Z1102,Z2011,(R Z2907 u128 128),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1159 85),(R u57 Z2070 57),(R u121 Z2938 121)⟩,⟨⟨Z343,Z4046,Z343,Z343⟩,Z1393,Z2266,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z622,Z4118,Z622,Z622⟩,(R u92 Z1633 92),Z2488,Z3528⟩,⟨(R u20 Z899 20),Z1869,(R u101 (R u85 Z2746 85) 101),Z3786⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3973,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z1201 20),(R (R Z2142 u10 10) u46 46),(R u57 Z2955 57)⟩,⟨⟨(R u1 Z421 1),Z4063,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1490 85),(R u110 Z2358 110),(R u64 Z3284 64)⟩,⟨⟨Z749,Z4136,Z749,Z749⟩,(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122),Z3613⟩,⟨Z982,(R u37 Z1909 37),Z2797,Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3994 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1248 57),Z2196,(R u121 Z3039 121)⟩,⟨⟨(R Z507 u76 76),Z4081,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1530,(R u110 Z2379 110),Z3380⟩,⟨⟨(R u12 Z788 12),Z4155,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1761,Z2644,Z3670⟩,⟨(R u85 Z1061 85),(R u37 Z1971 37),Z2859,Z3885⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4011,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1325 92),(R u12 Z2227 12),(R Z3155 u127 127)⟩,⟨⟨Z538,Z4099,Z538,Z538⟩,(R u63 Z1562 63),Z2415,Z3456⟩,⟨(R Z824 u76 76),Z1811,Z2679,Z3735⟩,⟨(R u85 Z1107 85),Z2043,(R Z2911 u128 128),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3959,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1170 85),(R u121 Z2093 121),(R u121 Z2942 121)⟩,⟨⟨(R Z348 u69 69),Z4051,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u92 Z1433 92),Z2276,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R Z666 u69 69),Z4122,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u92 Z1644 92),Z2537,Z3563⟩,⟨(R Z931 u84 84),(R u37 Z1879 37),Z2766,Z3792⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3978,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1218,(R u110 Z2161 110),(R u57 Z3001 57)⟩,⟨⟨(R u65 Z443 65),Z4068,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1506,(R u110 Z2365 110),Z3321⟩,⟨⟨Z773,Z4141,Z773,Z773⟩,(R Z1734 u36 36),Z2616,Z3632⟩,⟨(R u20 Z992 20),(R u110 (R u101 Z1933 101) 110),Z2806,Z3863⟩⟩,⟨⟨⟨Z141,Z3998,Z141,Z141⟩,(R u121 Z1268 121),Z2206,(R Z3076 u28 28)⟩,⟨⟨(R u12 Z513 12),Z4085,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1538,(R u63 Z2388 63),Z3401⟩,⟨⟨(R u12 Z794 12),Z4159,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1785,Z2649,Z3707⟩,⟨(R u85 Z1068 85),(R u101 Z1987 101),(R u64 Z2874 64),Z3898⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4034,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1352,(R u12 Z2239 12),Z3193⟩,⟨⟨Z557,(R Z4105 u36 36),Z557,Z557⟩,(R u63 Z1571 63),(R Z2429 u127 127),Z3470⟩,⟨(R u21 (R u1 Z842 1) 21),Z1845,Z2687,Z3760⟩,⟨(R u85 Z1111 85),Z2047,(R u57 Z2918 57),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3965,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u20 Z1187 20),(R u121 Z2106 121),(R u57 Z2947 57)⟩,⟨⟨Z401,Z4055,Z401,Z401⟩,(R u92 (R (R Z1446 u76 76) u84 84) 92),(R u110 (R u101 Z2310 101) 110),(R u64 Z3276 64)⟩,⟨⟨(R (R Z697 u10 10) u46 46),Z4127,(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,Z1659,Z2563,Z3569⟩,⟨(R u20 Z943 20),(R u101 Z1891 101),Z2777,Z3817⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3985,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1228,Z2181,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z455,Z4072,Z455,Z455⟩,Z1513,(R u110 Z2369 110),Z3327⟩,⟨⟨Z777,Z4145,Z777,Z777⟩,Z1751,Z2627,Z3642⟩,⟨(R (R u20 Z1010 20) u28 28),(R u101 Z1938 101),Z2829,Z3874⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4002,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,Z1282,Z2218,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u12 Z518 12),Z4089,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1542,(R u63 Z2394 63),Z3432⟩,⟨Z805,Z1797,(R u20 Z2656 20),Z3713⟩,⟨(R u21 Z1080 21),(R u101 Z1998 101),Z2892,Z3903⟩⟩,⟨⟨⟨Z320,(R Z4038 u36 36),Z320,Z320⟩,(R Z1365 u28 28),Z2251,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R (R u12 (R Z586 u10 10) 12) u28 28),(R Z4109 u36 36),(R (R u12 (R Z586 u10 10) 12) u28 28),(R (R u12 (R Z586 u10 10) 12) u28 28)⟩,Z1582,(R Z2457 u46 46),Z3512⟩,⟨(R u85 (R u65 Z868 65) 85),Z1852,(R Z2697 u84 84),Z3774⟩,⟨(R u21 Z1131 21),Z2053,(R u57 Z2925 57),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3951,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1154,Z2059,(R u121 Z2935 121)⟩,⟨⟨Z334,Z4043,Z334,Z334⟩,(R u92 Z1372 92),Z2260,(R u63 Z3237 63)⟩,⟨⟨Z618,Z4115,Z618,Z618⟩,Z1596,(R u110 Z2474 110),Z3521⟩,⟨(R u20 Z896 20),Z1866,(R u101 (R u85 Z2736 85) 101),Z3782⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3970,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u20 Z1195 20),(R (R Z2139 u10 10) u46 46),(R u57 Z2952 57)⟩,⟨⟨Z406,Z4060,Z406,Z406⟩,(R u85 Z1475 85),(R u101 Z2320 101),(R u64 Z3281 64)⟩,⟨⟨Z734,Z4133,Z734,Z734⟩,(R u101 (R u65 Z1692 65) 101),(R Z2588 u122 122),Z3577⟩,⟨Z956,Z1905,Z2794,Z3835⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3991,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1239 57),Z2193,(R u121 Z3027 121)⟩,⟨⟨Z504,Z4077,Z504,Z504⟩,Z1520,(R u110 Z2374 110),Z3339⟩,⟨⟨(R u12 Z783 12),Z4151,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1757,Z2641,Z3663⟩,⟨(R u21 Z1057 21),(R u37 Z1961 37),(R Z2854 u127 127),Z3881⟩⟩,⟨⟨⟨Z259,Z4008,Z259,Z259⟩,(R (R Z1311 u10 10) u28 28),Z2223,(R u121 Z3137 121)⟩,⟨⟨Z528,Z4096,Z528,Z528⟩,Z1553,Z2409,Z3439⟩,⟨Z817,Z1808,Z2675,Z3722⟩,⟨(R u85 Z1103 85),Z2026,Z2908,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1166 85),(R u57 Z2074 57),(R u121 Z2939 121)⟩,⟨⟨Z344,Z4047,Z344,Z344⟩,(R u92 Z1421 92),(R Z2271 u76 76),(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z645,Z4119,Z645,Z645⟩,(R u92 Z1637 92),(R u57 Z2490 57),Z3538⟩,⟨Z927,Z1870,Z2753,Z3787⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3974,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1206,(R (R Z2143 u10 10) u46 46),(R u57 Z2956 57)⟩,⟨⟨(R Z429 u10 10),Z4065,(R Z429 u10 10),(R Z429 u10 10)⟩,(R u85 Z1493 85),(R u110 Z2359 110),Z3317⟩,⟨⟨Z755,Z4137,Z755,Z755⟩,Z1712,(R Z2593 u122 122),Z3618⟩,⟨(R Z983 u84 84),(R u37 Z1911 37),Z2802,Z3859⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3995,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1251 57),Z2198,(R u121 Z3040 121)⟩,⟨⟨(R Z508 u76 76),Z4082,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1533,(R u110 Z2380 110),Z3384⟩,⟨⟨(R u12 Z789 12),Z4156,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1763,Z2645,Z3689⟩,⟨(R u85 Z1062 85),(R u37 Z1972 37),(R u64 Z2861 64),Z3886⟩⟩,⟨⟨⟨Z284,Z4012,Z284,Z284⟩,(R u92 Z1328 92),(R u12 Z2230 12),Z3158⟩,⟨⟨Z551,Z4100,Z551,Z551⟩,(R u63 Z1563 63),Z2417,Z3458⟩,⟨(R Z825 u76 76),Z1813,Z2681,Z3756⟩,⟨(R u85 Z1108 85),Z2044,(R u57 Z2914 57),Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3961,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1171 85),(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨⟨(R Z349 u69 69),Z4052,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 (R (R Z1441 u76 76) u84 84) 92),(R Z2299 u46 46),(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R Z669 u69 69),Z4124,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1646,Z2541,Z3564⟩,⟨(R Z932 u84 84),(R u37 (R Z1888 u5 5) 37),Z2770,Z3810⟩⟩,⟨⟨⟨Z87,Z3979,Z87,Z87⟩,Z1222,(R Z2167 u122 122),(R u57 Z3002 57)⟩,⟨⟨(R u65 Z447 65),Z4069,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1507,(R u110 Z2366 110),Z3322⟩,⟨⟨Z774,Z4142,Z774,Z774⟩,(R Z1735 u36 36),Z2618,Z3635⟩,⟨(R u20 Z993 20),(R u101 Z1934 101),(R u63 Z2811 63),Z3864⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z3999,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,(R u121 Z1271 121),Z2211,(R u92 Z3088 92)⟩,⟨⟨(R u12 Z515 12),Z4086,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1539,Z2389,Z3403⟩,⟨⟨(R u12 Z795 12),Z4162,(R u12 Z795 12),(R u12 Z795 12)⟩,(R Z1787 u36 36),(R u20 Z2651 20),Z3708⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),Z2886,Z3899⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4035,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1362 u28 28),(R u12 Z2242 12),(R u110 Z3194 110)⟩,⟨⟨Z558,(R Z4106 u36 36),Z558,Z558⟩,(R u63 Z1572 63),(R Z2432 u127 127),Z3501⟩,⟨(R u21 (R u1 Z847 1) 21),Z1846,Z2690,Z3762⟩,⟨Z1128,Z2048,(R u57 Z2921 57),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3966,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u20 Z1188 20),(R u121 Z2109 121),(R u57 Z2948 57)⟩,⟨⟨Z402,Z4056,Z402,Z402⟩,(R u21 Z1449 21),(R u110 (R u101 Z2311 101) 110),(R u64 Z3277 64)⟩,⟨⟨(R u110 Z701 110),Z4128,(R u110 Z701 110),(R u110 Z701 110)⟩,(R u37 (R u1 Z1666 1) 37),Z2565,Z3570⟩,⟨(R u20 Z944 20),(R u101 Z1894 101),Z2790,Z3820⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1229 u84 84),Z2187,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z491,Z4073,Z491,Z491⟩,Z1514,(R u110 Z2370 110),Z3328⟩,⟨⟨(R u12 Z778 12),Z4146,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1752,Z2630,Z3644⟩,⟨(R (R u20 Z1011 20) u28 28),(R u110 (R u101 Z1939 101) 110),Z2838,Z3875⟩⟩,⟨⟨⟨Z174,Z4003,Z174,Z174⟩,Z1288,Z2219,(R u57 Z3111 57)⟩,⟨⟨(R u12 Z519 12),Z4090,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1544,(R u63 Z2398 63),Z3433⟩,⟨Z806,Z1798,(R u20 Z2660 20),Z3715⟩,⟨(R u21 Z1081 21),(R u101 Z1999 101),Z2898,Z3904⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4039,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1366 u28 28),Z2252,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R (R u12 (R Z588 u10 10) 12) u28 28),(R Z4110 u36 36),(R (R u12 (R Z588 u10 10) 12) u28 28),(R (R u12 (R Z588 u10 10) 12) u28 28)⟩,Z1584,(R u110 Z2462 110),Z3514⟩,⟨(R u85 (R u65 Z873 65) 85),Z1854,(R u37 (R u21 Z2710 21) 37),Z3775⟩,⟨(R u21 Z1133 21),Z2054,(R u57 Z2926 57),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3952,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1156 85),Z2064,(R u121 Z2936 121)⟩,⟨⟨Z335,Z4044,Z335,Z335⟩,(R u92 Z1373 92),Z2261,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z619,Z4116,Z619,Z619⟩,Z1606,(R u110 Z2476 110),Z3524⟩,⟨(R u20 Z897 20),Z1867,(R u101 (R u85 Z2742 85) 101),Z3783⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3971,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u20 Z1199 20),(R (R Z2140 u10 10) u46 46),(R u57 Z2953 57)⟩,⟨⟨(R u1 Z417 1),Z4061,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1482 85),(R u101 Z2322 101),(R u64 Z3282 64)⟩,⟨⟨Z736,Z4134,Z736,Z736⟩,(R u101 (R u65 Z1698 65) 101),(R Z2589 u122 122),Z3578⟩,⟨Z962,(R u37 Z1906 37),Z2795,Z3841⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3992,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1242 57),Z2194,(R u121 Z3028 121)⟩,⟨⟨Z505,(R Z4079 u36 36),Z505,Z505⟩,Z1527,(R u110 Z2375 110),Z3341⟩,⟨⟨(R u12 Z784 12),Z4152,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1758,Z2642,Z3665⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1969 37),(R Z2856 u127 127),Z3882⟩⟩,⟨⟨⟨Z261,Z4009,Z261,Z261⟩,(R (R Z1312 u10 10) u28 28),Z2224,(R u121 Z3138 121)⟩,⟨⟨Z531,Z4097,Z531,Z531⟩,Z1559,Z2412,Z3452⟩,⟨Z819,Z1809,Z2676,Z3724⟩,⟨(R u85 Z1105 85),(R Z2034 u36 36),(R Z2909 u128 128),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3957,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1167 85),(R u57 Z2080 57),(R u121 Z2940 121)⟩,⟨⟨Z346,Z4048,Z346,Z346⟩,(R u92 Z1424 92),(R Z2272 u76 76),(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨Z647,Z4120,Z647,Z647⟩,(R u92 Z1638 92),Z2511,Z3545⟩,⟨Z929,(R u37 Z1873 37),Z2764,Z3789⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3975,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1216,(R u110 Z2144 110),Z2999⟩,⟨⟨(R u65 Z434 65),Z4066,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1496,(R u110 Z2361 110),Z3318⟩,⟨⟨Z771,Z4138,Z771,Z771⟩,Z1729,Z2594,Z3619⟩,⟨(R Z985 u84 84),(R u37 Z1912 37),Z2803,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3996,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1256,Z2201,(R u121 Z3041 121)⟩,⟨⟨(R Z511 u76 76),Z4083,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1536,Z2382,Z3390⟩,⟨⟨(R u12 Z790 12),Z4157,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1765,Z2647,Z3691⟩,⟨(R u85 Z1064 85),(R u101 Z1985 101),Z2863,Z3896⟩⟩,⟨⟨⟨Z287,Z4013,Z287,Z287⟩,(R Z1339 u122 122),(R u12 Z2233 12),(R Z3183 u46 46)⟩,⟨⟨Z554,(R Z4103 u36 36),Z554,Z554⟩,(R u63 Z1566 63),Z2421,Z3460⟩,⟨Z830,Z1814,Z2684,Z3758⟩,⟨(R u85 Z1109 85),Z2045,(R u57 Z2916 57),Z3915⟩⟩⟩,⟨⟨⟨⟨Z35,Z3962,Z35,Z35⟩,Z1180,(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨⟨Z374,(R Z4053 u36 36),Z374,Z374⟩,(R u92 (R (R Z1444 u76 76) u84 84) 92),(R u110 (R u101 Z2304 101) 110),(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨Z671,Z4125,Z671,Z671⟩,(R u92 Z1649 92),Z2557,Z3566⟩,⟨Z936,(R u101 Z1889 101),Z2771,Z3813⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3983,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1223,Z2170,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z449 65),Z4070,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1511,(R u110 Z2367 110),Z3323⟩,⟨⟨Z775,Z4143,Z775,Z775⟩,Z1749,Z2619,Z3639⟩,⟨(R u20 Z999 20),(R u110 (R u101 Z1936 101) 110),(R u63 Z2823 63),Z3866⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4000,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u121 Z1274 121),Z2214,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u12 Z516 12),Z4087,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1540,(R u63 Z2390 63),Z3408⟩,⟨⟨(R u12 Z796 12),Z4163,(R u12 Z796 12),(R u12 Z796 12)⟩,(R Z1788 u36 36),Z2652,Z3710⟩,⟨Z1076,(R u101 Z1996 101),Z2888,Z3901⟩⟩,⟨⟨⟨Z305,Z4036,Z305,Z305⟩,(R Z1363 u28 28),(R Z2244 u36 36),(R u110 Z3204 110)⟩,⟨⟨(R Z559 u76 76),(R Z4107 u36 36),(R Z559 u76 76),(R Z559 u76 76)⟩,(R u63 Z1573 63),(R Z2434 u127 127),Z3508⟩,⟨(R u21 (R u1 Z849 1) 21),Z1849,(R Z2695 u84 84),Z3763⟩,⟨Z1129,Z2049,(R u57 Z2922 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3967,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u20 Z1189 20),Z2112,(R u57 Z2949 57)⟩,⟨⟨Z403,Z4057,Z403,Z403⟩,(R u21 Z1452 21),(R u101 Z2313 101),(R u64 Z3278 64)⟩,⟨⟨(R u110 Z715 110),Z4129,(R u110 Z715 110),(R u110 Z715 110)⟩,(R u37 (R u1 Z1672 1) 37),Z2566,Z3572⟩,⟨(R u20 Z945 20),(R u101 Z1895 101),Z2791,Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3987,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1230 u84 84),Z2188,(R u57 Z3013 57)⟩,⟨⟨Z492,Z4074,Z492,Z492⟩,Z1517,(R u110 Z2371 110),Z3331⟩,⟨⟨Z779,Z4148,Z779,Z779⟩,Z1753,Z2636,Z3645⟩,⟨(R (R u20 Z1013 20) u28 28),(R u110 (R u101 Z1940 101) 110),Z2839,Z3876⟩⟩,⟨⟨⟨Z180,Z4004,Z180,Z180⟩,Z1293,Z2220,(R u57 Z3112 57)⟩,⟨⟨(R u12 Z520 12),Z4092,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1545,(R u63 Z2399 63),Z3434⟩,⟨Z811,Z1799,(R u20 Z2662 20),Z3716⟩,⟨(R u21 Z1085 21),(R u101 Z2000 101),Z2901,Z3905⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4040,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1367,Z2254,(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨(R (R u12 (R Z589 u10 10) 12) u28 28),(R Z4111 u36 36),(R (R u12 (R Z589 u10 10) 12) u28 28),(R (R u12 (R Z589 u10 10) 12) u28 28)⟩,Z1585,(R u110 Z2463 110),Z3515⟩,⟨(R u85 (R u65 Z875 65) 85),Z1855,(R u37 (R u21 Z2716 21) 37),Z3776⟩,⟨(R u21 Z1140 21),Z2055,(R u57 Z2927 57),Z3948⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

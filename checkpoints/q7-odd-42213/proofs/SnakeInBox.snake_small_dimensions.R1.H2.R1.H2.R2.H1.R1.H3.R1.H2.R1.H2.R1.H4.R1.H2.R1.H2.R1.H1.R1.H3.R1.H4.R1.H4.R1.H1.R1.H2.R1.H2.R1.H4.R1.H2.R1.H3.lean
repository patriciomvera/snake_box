import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2743904 : Store4 := (node (node (node (node (node (lf 57349) (lf 35737953542185) (lf 17248821471) (lf 3227943)) (node (lf 1564831) (lf 140200686117039) (lf 893035) (lf 138548935098396)) (node (lf 100616656707719) (lf 1695939) (lf 141303419363565) (lf 100067638165556)) (node (lf 8781505959783715618958) (lf 134154714497220) (lf 958521) (lf 138552693194836))) (node (node (lf 4630618117) (lf 68723570860085) (lf 4280131071041755185188) (lf 3293515)) (node (lf 1843345) (lf 12953575613) (lf 68726792233005) (lf 131951999451166)) (node (lf 97318121824421) (lf 15906480325) (lf 811059) (lf 13087719478)) (node (lf 132503030849705) (lf 9224371956933029675162) (lf 563017031416119388) (lf 139653010145376))) (node (node (lf 918828892453732493) (lf 106115557138605) (lf 4353900032388126785574) (lf 85771570872336)) (node (lf 55528894308389) (lf 55531042086981) (lf 9298226494919463764140) (lf 704547)) (node (lf 1925307) (lf 16040845519) (lf 1859763) (lf 125357211287616)) (node (lf 12550840499) (lf 123709890928797) (lf 572024230805094494) (lf 139654083887216))) (node (node (lf 1499271) (lf 35738356211743) (lf 7047274537) (lf 86871887822876)) (node (lf 8412490009117514285188) (lf 15503777927) (lf 140203907735727) (lf 17046986878)) (node (lf 1433647) (lf 16175079633) (lf 16443547829) (lf 15436636262)) (node (lf 134153036538020) (lf 69825364451359) (lf 141304358904001) (lf 134153036538020)))) (node (node (node (lf 1106053) (lf 4228358203) (lf 1153045214564942032) (lf 3309867)) (node (lf 1302685) (lf 140200551833775) (lf 1941739) (lf 92369580261406)) (node (lf 127005875364007) (lf 1925339) (lf 9445818464107210014928) (lf 116560312827956)) (node (lf 35737416622097) (lf 6376054855) (lf 8389615707) (lf 15435874390))) (node (node (lf 13221798021) (lf 68723839311925) (lf 130307766132901) (lf 3318163)) (node (lf 303139) (lf 17248559281) (lf 139104396091621) (lf 11275624488)) (node (lf 1044931881915957412) (lf 1695823) (lf 2056437) (lf 125356540198966)) (node (lf 132504104607917) (lf 68725718605909) (lf 563013732344234044) (lf 138553766936676))) (node (node (lf 216182128902242312) (lf 139101174472861) (lf 9076870068535266394310) (lf 98965710602256)) (node (lf 88255274378863047984037892) (lf 15369674949) (lf 62129856897071) (lf 15301640227)) (node (lf 4094009381) (lf 62128917192783) (lf 958565) (lf 131954281152576)) (node (lf 12550824083) (lf 121510330736797) (lf 572022031244836926) (lf 12550824083))) (node (node (lf 50029859676187) (lf 69823350956063) (lf 7584161833) (lf 98966515908636)) (node (lf 30239724216359) (lf 15638077637) (lf 131407143362735) (lf 11274838056)) (node (lf 4228243495) (lf 8855446076609906966672) (lf 974935) (lf 16107724912)) (node (lf 531458844648726578) (lf 140202833862875) (lf 141304224555201) (lf 531458844648726578)))) (node (node (node (lf 1204359) (lf 12685107355) (lf 8634112179769926238370) (lf 3342661)) (node (lf 1843359) (lf 9371806279240076607646) (lf 1941613) (lf 10603749406)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 9445818464106941382832) (lf 126455917625396)) (node (lf 35737416605713) (lf 794709) (lf 17114833147) (lf 16912449622))) (node (node (lf 4765048839) (lf 33538661785629) (lf 9003074085041039229092) (lf 3342701)) (node (lf 1351843) (lf 581699) (lf 139104396091565) (lf 12215148598)) (node (lf 368675) (lf 6375989319) (lf 2056439) (lf 131953610063926)) (node (lf 8855301943827497320592) (lf 68725718556701) (lf 139104127525053) (lf 139653412798566))) (node (node (lf 1728659) (lf 139100905906333) (lf 9076870068535266164902) (lf 9664380944)) (node (lf 99517145063557) (lf 125908377182341) (lf 69826438291503) (lf 1925155)) (node (lf 11879686309) (lf 15101206735) (lf 8389566549) (lf 14228676692)) (node (lf 4279914871868140961812) (lf 1826911) (lf 9445881521099733975230) (lf 4279914871868140961812))) (node (node (lf 1286173) (lf 34638307647519) (lf 16175145191) (lf 13087506460)) (node (lf 56627600613383) (lf 15570878660) (lf 9372022478413690945710) (lf 123156577386536)) (node (lf 11879702695) (lf 14698586323) (lf 8523800631) (lf 17047249022)) (node (lf 16577388711) (lf 140202699514015) (lf 3252619) (lf 16577388711)))) (node (node (node (lf 1597587) (lf 35738222026805) (lf 4280131071041755430980) (lf 3342663)) (node (lf 1843357) (lf 35738289143864) (lf 68727060930637) (lf 125354929586206)) (node (lf 3837174995301750325284) (lf 14027432133) (lf 1007735) (lf 138550545711156)) (node (lf 62125695639569) (lf 14832853147) (lf 17114816699) (lf 15033262176))) (node (node (lf 13356032135) (lf 139101174472891) (lf 9003074085041038983332) (lf 3342703)) (node (lf 1351717) (lf 1630403) (lf 139104127393965) (lf 1335363)) (node (lf 1925293) (lf 14966989007) (lf 2056419) (lf 13087801408)) (node (lf 3557187603) (lf 139103053766869) (lf 9445872513899808129212) (lf 16913358972))) (node (node (lf 1302675) (lf 35738356244535) (lf 7047274597) (lf 15771762704)) (node (lf 125906229502117) (lf 12027664488512300269574) (lf 140203907735783) (lf 16107462768)) (node (lf 15906218149) (lf 132505178595473) (lf 16980549861) (lf 15033983072)) (node (lf 1098981675319574692) (lf 53332689936415) (lf 141304359002353) (lf 1098981675319574692))) (node (node (lf 14832607389) (lf 106115691405495) (lf 132506789388457) (lf 125354795368476)) (node (lf 88859811120685952352403462) (lf 1695949) (lf 508967238281003088) (lf 15771959336)) (node (lf 12819226791) (lf 4280059003001081724948) (lf 17114783975) (lf 126458065109076)) (node (lf 3825655861) (lf 53332622934096) (lf 3211529) (lf 3825655861))))) (node (node (node (node (lf 286725) (lf 4362543157) (lf 15101305041) (lf 3162411)) (node (lf 1826975) (lf 140200551866551) (lf 909419) (lf 139648446742556)) (node (lf 127005875314855) (lf 1794255) (lf 132507192107217) (lf 105565196386356)) (node (lf 1450033) (lf 1098999269653364932) (lf 860217) (lf 139652204838996))) (node (node (lf 2483200005) (lf 68723570860061) (lf 128108474425509) (lf 3342667)) (node (lf 1843393) (lf 17248559295) (lf 110016382146554406048989228) (lf 138549069316126)) (node (lf 128104447402149) (lf 15906611405) (lf 679987) (lf 116560447045686)) (node (lf 132504104607919) (lf 1810525) (lf 563017031416119356) (lf 126459138850916))) (node (node (lf 9961593105864873598982) (lf 106115557138589) (lf 131407277777063) (lf 86871082516496)) (node (lf 55528088969221) (lf 11953868503918561476612) (lf 1957999) (lf 1335382)) (node (lf 1053944579064430754) (lf 14966972559) (lf 1728691) (lf 126456722931776)) (node (lf 12148170899) (lf 139103322218701) (lf 572024230805094462) (lf 139654889193596))) (node (node (lf 12282224787) (lf 69823350956087) (lf 7584161893) (lf 10469269532)) (node (lf 8412526037914533249156) (lf 127007486173319) (lf 132507191861423) (lf 98967321215016)) (node (lf 3288719399) (lf 15101206673) (lf 16443416757) (lf 1925187)) (node (lf 1499191) (lf 69825364418639) (lf 141304358772929) (lf 1499191)))) (node (node (node (lf 1204357) (lf 8254906427) (lf 1859683) (lf 3326251)) (node (lf 15100797085) (lf 140200551833759) (lf 1958123) (lf 98966650126366)) (node (lf 127005338427527) (lf 1053962173398220994) (lf 9445818464107210014896) (lf 12080300084)) (node (lf 62126769446959) (lf 531476438915366982) (lf 8389615675) (lf 876630))) (node (node (lf 107763146522757) (lf 35738221912093) (lf 128108474179749) (lf 3178861)) (node (lf 319523) (lf 1153027620231151792) (lf 132507057823949) (lf 12080021539)) (node (lf 127554691580068) (lf 5436465223) (lf 2007267) (lf 126456051843126)) (node (lf 132504104607913) (lf 68725718605853) (lf 139105067180221) (lf 139653278580836))) (node (node (lf 1204243) (lf 103915996946589) (lf 9076870068535266394278) (lf 105562780467216)) (node (lf 88255274414894044026257412) (lf 14295801989) (lf 69826572574799) (lf 15302156388)) (node (lf 7315234853) (lf 62128917192781) (lf 958549) (lf 138551351017536)) (node (lf 1482805) (lf 139103053717661) (lf 4686022498755334094910) (lf 1482805))) (node (node (lf 120407194837147) (lf 34638576148511) (lf 132506789404901) (lf 100066027552796)) (node (lf 56628003282983) (lf 127557309087940) (lf 140203773255855) (lf 13087604776)) (node (lf 3154436111) (lf 1728595) (lf 974903) (lf 16912449603)) (node (lf 531455546046693414) (lf 140202833862863) (lf 1157564758318907584) (lf 531455546046693414)))) (node (node (node (lf 1335431) (lf 16845873339) (lf 1876069) (lf 3211591)) (node (lf 12953313425) (lf 1581121) (lf 68727060930661) (lf 116558836432926)) (node (lf 8486322024707295297670) (lf 6241755205) (lf 9445818463007429755056) (lf 12080472116)) (node (lf 62126769446957) (lf 6376104027) (lf 16980599003) (lf 17046683734))) (node (node (lf 1171591) (lf 68723570810909) (lf 8707908163813707907236) (lf 3211631)) (node (lf 1368227) (lf 680003) (lf 132507057627309) (lf 12885426211)) (node (lf 10994736881380318609442) (lf 7449731143) (lf 2023651) (lf 138550679928886)) (node (lf 1466419) (lf 68725718491165) (lf 9445872513900345131228) (lf 16107044971))) (node (node (lf 29139004465171) (lf 7084401006900703232156) (lf 9076870067985174806694) (lf 123154966773776)) (node (lf 125906229469349) (lf 1630279) (lf 110620845065368920025317422) (lf 1335403)) (node (lf 12685025453) (lf 16174948559) (lf 8389566517) (lf 704579)) (node (lf 4279896855820162596884) (lf 53332690034719) (lf 9445881521099197104318) (lf 4279896855820162596884))) (node (node (lf 33537051025429) (lf 69823216672815) (lf 132506789404841) (lf 116558702215196)) (node (lf 56628540203047) (lf 15570960582) (lf 1974385) (lf 125355600674856)) (node (lf 12819243183) (lf 14295916691) (lf 7986798679) (lf 14227783764)) (node (lf 1107989974220161190) (lf 1008928926708908190) (lf 3293443) (lf 1107989974220161190)))) (node (node (node (lf 873787397950718084) (lf 35738222026781) (lf 4280131071041755430948) (lf 3162443)) (node (lf 15100780689) (lf 35738289143856) (lf 68727060930605) (lf 126454441230366)) (node (lf 3837174991453258285064) (lf 14832771277) (lf 974899) (lf 139650057355316)) (node (lf 62126769446929) (lf 14967070931) (lf 16846119099) (lf 15772418144))) (node (node (lf 1188959098322862084) (lf 103916399665309) (lf 1892455) (lf 3252619)) (node (lf 29140078370853) (lf 1728707) (lf 9298240007368016167084) (lf 1597603)) (node (lf 1433763) (lf 16040730831) (lf 2056403) (lf 116561118134336)) (node (lf 3959873587) (lf 121510733455517) (lf 9335178535360133824700) (lf 17046683755))) (node (node (lf 1499283) (lf 35738356244511) (lf 57731273498665) (lf 131951059927056)) (node (lf 125905692565637) (lf 12027736546106338197510) (lf 132507192058063) (lf 16912449571)) (node (lf 15906349229) (lf 15101206733) (lf 16980549845) (lf 15301640259)) (node (lf 134153036538034) (lf 69825498701855) (lf 141304359002337) (lf 134153036538034))) (node (node (lf 1302559) (lf 140200686117051) (lf 15638241449) (lf 126454307012636)) (node (lf 100617059377319) (lf 1679555) (lf 508967238281003056) (lf 131952670539816)) (node (lf 11745419407) (lf 1098999269653364932) (lf 17114783927) (lf 14227955796)) (node (lf 35737953558569) (lf 141302345490653) (lf 3293455) (lf 35737953558569))))) (node (node (node (node (lf 286727) (lf 3825639465) (lf 17248821469) (lf 3195179)) (node (lf 12819095695) (lf 140200551866527) (lf 876643) (lf 10603487262)) (node (lf 127004935774343) (lf 1925327) (lf 132507192107185) (lf 12080144436)) (node (lf 35737416622121) (lf 134155184283844) (lf 2056315) (lf 15033172054))) (node (node (lf 4630683653) (lf 35738221977645) (lf 130307497681061) (lf 3293521)) (node (lf 1008911880251736208) (lf 12953559217) (lf 110016824881924623630434348) (lf 139648580960286)) (node (lf 96768366002340) (lf 15906480269) (lf 4501537042519412064306) (lf 12214517814)) (node (lf 106114751766697) (lf 68725987057755) (lf 563017031415988284) (lf 15772450916))) (node (node (lf 113810124972175) (lf 139101174472885) (lf 128108608413863) (lf 9663963152)) (node (lf 55528894341157) (lf 14295867589) (lf 69826572574823) (lf 15033172003)) (node (lf 3288703013) (lf 8781650092566125265038) (lf 9224480056518695862450) (lf 12885778496)) (node (lf 12550856883) (lf 139103322218653) (lf 572024230804963390) (lf 12550856883))) (node (node (lf 12282224775) (lf 35738356146207) (lf 62129454227497) (lf 10940022812)) (node (lf 8412526040113556504708) (lf 1035941177349128326) (lf 140203773452495) (lf 100066832859176)) (node (lf 4228259887) (lf 16174948497) (lf 1040503) (lf 1925315)) (node (lf 279253966913945638) (lf 52232641437727) (lf 141304224686305) (lf 279253966913945638)))) (node (node (node (lf 1335429) (lf 12819341499) (lf 6913040483) (lf 3178821)) (node (lf 1302673) (lf 140200551768223) (lf 1925347) (lf 100066161770526)) (node (lf 127005875298439) (lf 5436448837) (lf 8892402629997261095088) (lf 123157382692916)) (node (lf 35737416605737) (lf 712789) (lf 8523833435) (lf 1925206))) (node (node (lf 2617319431) (lf 68723839311917) (lf 130307497435301) (lf 3195245)) (node (lf 417827) (lf 1597507) (lf 132507057823917) (lf 12080930868)) (node (lf 127555161366694) (lf 6376005711) (lf 2007251) (lf 12214689846)) (node (lf 132503030800529) (lf 68725987057749) (lf 141304224653533) (lf 131956831289446))) (node (node (lf 1269907) (lf 139100905971885) (lf 8781695141208057757862) (lf 9664225296)) (node (lf 99517413531813) (lf 15369543813) (lf 69826572574767) (lf 15435874339)) (node (lf 7315365933) (lf 62128917192721) (lf 958517) (lf 139650862661696)) (node (lf 2213861519564692815892) (lf 8265136760400524181660) (lf 9445881521099734106334) (lf 2213861519564692815892))) (node (node (lf 837756402579759250) (lf 69823216705591) (lf 15638257893) (lf 105563585773596)) (node (lf 30239321546759) (lf 13960265924) (lf 8855513644349823500462) (lf 116559507521576)) (node (lf 7449468967) (lf 5839167571) (lf 8523800679) (lf 16913031292)) (node (lf 531458844648726566) (lf 140202833862815) (lf 1157563658807279808) (lf 531458844648726566)))) (node (node (node (lf 1597575) (lf 9224227824150620029082) (lf 59930430971941) (lf 3227975)) (node (lf 1286289) (lf 35738356260913) (lf 62129722662989) (lf 10603905054)) (node (lf 1384489) (lf 7315497029) (lf 1007733) (lf 15772057652)) (node (lf 35737416572945) (lf 4501428942933745877018) (lf 16980598971) (lf 125359358771296))) (node (node (lf 1368199) (lf 68723570745373) (lf 9003056068993060733092) (lf 3244399)) (node (lf 1466531) (lf 811075) (lf 139104127590605) (lf 12886237248)) (node (lf 1433773) (lf 7449862223) (lf 2023635) (lf 139650191573046)) (node (lf 3691421747) (lf 123709890978005) (lf 9445872513900345131196) (lf 16108052592))) (node (node (lf 29139004465157) (lf 9298023808194401632412) (lf 1908841) (lf 125353990062096)) (node (lf 125905424130181) (lf 56630687948871) (lf 110621361578709332567638062) (lf 1925283)) (node (lf 15906250925) (lf 14027448465) (lf 7852564533) (lf 1597526)) (node (lf 4279914871868140847124) (lf 69825498701911) (lf 9445881518900173848766) (lf 4279914871868140847124))) (node (node (lf 51131384569877) (lf 69823216672799) (lf 15638257833) (lf 10469687324)) (node (lf 56628540137479) (lf 15570960580) (lf 62129856946225) (lf 126455112319016)) (node (lf 11879702671) (lf 14698569875) (lf 7986798647) (lf 123159530176596)) (node (lf 35737953558581) (lf 1144036915530023070) (lf 3326211) (lf 35737953558581)))) (node (node (node (lf 2483101701) (lf 68723839311931) (lf 4280113054993776934948) (lf 3195211)) (node (lf 15101075613) (lf 35738289111088) (lf 68726792429645) (lf 10604077086)) (node (lf 3837174995301750325256) (lf 15906513101) (lf 1007715) (lf 105565330604086)) (node (lf 106114751783081) (lf 16846151899) (lf 2072701) (lf 131956428636256))) (node (node (lf 24740957921293) (lf 139100906021045) (lf 4353927054535982596166) (lf 3187075)) (node (lf 55528357437477) (lf 1859779) (lf 8855504637150434525356) (lf 14227767331)) (node (lf 1532079) (lf 14966972615) (lf 2056371) (lf 12885606464)) (node (lf 3691405331) (lf 123709890928845) (lf 9445872510601273245884) (lf 17047576702))) (node (node (lf 1302663) (lf 69823350956091) (lf 7584161895) (lf 138548129792016)) (node (lf 125906229436549) (lf 15503843527) (lf 132507192058031) (lf 16912769148)) (node (lf 15906218125) (lf 16174948557) (lf 16980549813) (lf 15302418532)) (node (lf 134152566751396) (lf 69825364451415) (lf 141304359002305) (lf 134152566751396))) (node (node (lf 423372451913875470) (lf 106115691372719) (lf 16175145129) (lf 15771861020)) (node (lf 96218610196615) (lf 1794253) (lf 508967238012370992) (lf 138549740404776)) (node (lf 16040452263) (lf 120960574963908) (lf 16577781943) (lf 15772319828)) (node (lf 4362543159) (lf 15101321437) (lf 3178789) (lf 4362543159))))) (node (node (node (node (lf 9518817198302440767492) (lf 4362543145) (lf 17248821457) (lf 3244331)) (node (lf 14966841503) (lf 105015642808479) (lf 1007723) (lf 10940039198)) (node (lf 100617059360903) (lf 1794243) (lf 141303419363537) (lf 13087703092)) (node (lf 62125695688745) (lf 5839151175) (lf 8523849851) (lf 15301640278))) (node (node (lf 11074117765) (lf 35738221977629) (lf 130307766132933) (lf 3342673)) (node (lf 1335331) (lf 17248559293) (lf 110016824868412175078228012) (lf 11274616867)) (node (lf 1044931881915957412) (lf 8707854109071898083468) (lf 2023669) (lf 123157516910646)) (node (lf 132503030833321) (lf 53332555816989) (lf 563017030879117372) (lf 131956697071716))) (node (node (lf 927828394321764486) (lf 139101174472877) (lf 131407143297191) (lf 92368640737296)) (node (lf 55528894275589) (lf 15369609413) (lf 62129856897103) (lf 15033720928)) (node (lf 7315267629) (lf 1712209) (lf 1024117) (lf 15772155968)) (node (lf 12282388627) (lf 139103053717709) (lf 572024230268092478) (lf 12282388627))) (node (node (lf 100066162524294) (lf 69823350956079) (lf 7047258153) (lf 92369446043676)) (node (lf 1368103) (lf 15637995717) (lf 140203773452463) (lf 105564391079976)) (node (lf 7449485359) (lf 132506252353681) (lf 974951) (lf 16107044931)) (node (lf 4353710855362368127014) (lf 69825364418591) (lf 141304224686273) (lf 4353710855362368127014)))) (node (node (node (lf 1597573) (lf 12685107379) (lf 15504023779) (lf 3195205)) (node (lf 1581215) (lf 7084410014100092207262) (lf 2056427) (lf 105563719991326)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 9445818464107209818288) (lf 125356405981236)) (node (lf 62125695672361) (lf 794711) (lf 8523833403) (lf 16107044950))) (node (node (lf 4764803079) (lf 68723839311901) (lf 9003074085041039229124) (lf 3309933)) (node (lf 811043) (lf 565315) (lf 139104396091597) (lf 12214255651)) (node (lf 127555161366692) (lf 7449747535) (lf 2007219) (lf 15772074038)) (node (lf 7084346957107568115856) (lf 68725987057693) (lf 141304224522429) (lf 138553901154406))) (node (node (lf 1466515) (lf 139100905971869) (lf 9076843046387410583718) (lf 116557896908816)) (node (lf 95119098552453) (lf 125908377247941) (lf 69826438291535) (lf 15436374118)) (node (lf 3984766962290204639244) (lf 12396644407632502292496) (lf 8389566565) (lf 14227767363)) (node (lf 4279914871868140961828) (lf 9298167940976811278492) (lf 9445881521099734106302) (lf 4279914871868140961828))) (node (node (lf 981871590655615122) (lf 69823216705567) (lf 128108608659625) (lf 10469531676)) (node (lf 56628540153895) (lf 127557309087940) (lf 9372026984762365821102) (lf 11274993704)) (node (lf 7449600047) (lf 6107619411) (lf 8523800663) (lf 17046683715)) (node (lf 12819292327) (lf 140202699612319) (lf 3227907) (lf 12819292327)))) (node (node (node (lf 1335443) (lf 1548349) (lf 59930162274341) (lf 3293511)) (node (lf 1581213) (lf 292768064666533936) (lf 62129722662957) (lf 123155906297886)) (node (lf 26940786663461) (lf 7315628109) (lf 958515) (lf 131953475846196)) (node (lf 62126769446953) (lf 14967087323) (lf 17114816731) (lf 126458870415456))) (node (node (lf 1630343) (lf 106115557187765) (lf 9003074083391570215076) (lf 3309935)) (node (lf 1859747) (lf 1614019) (lf 139104127590573) (lf 1597475)) (node (lf 1532077) (lf 14027448519) (lf 2023603) (lf 12885450816)) (node (lf 3959857203) (lf 139103322218715) (lf 9445872513900345000124) (lf 16912449643))) (node (node (lf 46732801187861) (lf 1564735) (lf 62129454243941) (lf 126453501706256)) (node (lf 99517413499013) (lf 56630687883271) (lf 110621361574202983892762670) (lf 16107044899)) (node (lf 12684992677) (lf 132506252353743) (lf 7852433461) (lf 15033172035)) (node (lf 103366241173668) (lf 53332690001951) (lf 9408965512754617893054) (lf 103366241173668))) (node (node (lf 14832345229) (lf 69823216607263) (lf 16175145189) (lf 123155772080156)) (node (lf 88858040197222780681601030) (lf 12175328519692063703106) (lf 62129856716849) (lf 11275165736)) (node (lf 16040468655) (lf 1744981) (lf 7986667575) (lf 125358553464916)) (node (lf 31339772813353) (lf 1843297) (lf 3350935) (lf 31339772813353)))) (node (node (node (lf 4630585349) (lf 33539064504349) (lf 4280131069392286416932) (lf 3244363)) (node (lf 1581201) (lf 35738154893360) (lf 68726792429613) (lf 15771877406)) (node (lf 3837174995301750308872) (lf 14832738501) (lf 1007667) (lf 12214362166)) (node (lf 97318524493969) (lf 14698569883) (lf 68726792364093) (lf 138553498501216))) (node (node (lf 918820095555379332) (lf 139100906021021) (lf 4353927054535982596134) (lf 3219847)) (node (lf 29139809902597) (lf 1613893) (lf 9298240007368015970476) (lf 14228414548)) (node (lf 1925295) (lf 16040714439) (lf 1859795) (lf 123158187999296)) (node (lf 12282405043) (lf 139103322218709) (lf 2089087) (lf 138554572243056))) (node (node (lf 1499295) (lf 35738356211759) (lf 62129454243881) (lf 139647641436176)) (node (lf 6641602578041397330052) (lf 13893165191) (lf 140203907735759) (lf 17046683683)) (node (lf 8707709976289488437388) (lf 132506252353741) (lf 16443547861) (lf 15435874371)) (node (lf 1098981675319574692) (lf 52232909938719) (lf 141304358904033) (lf 1098981675319574692))) (node (node (lf 1302671) (lf 140200686117047) (lf 1080992019110461608) (lf 131951865233436)) (node (lf 127005338443943) (lf 1925325) (lf 508966138500743216) (lf 139649252048936)) (node (lf 16040583343) (lf 134155184283858) (lf 974953) (lf 131955623329876)) (node (lf 3825655849) (lf 15101321425) (lf 3227941) (lf 3825655849))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b923e2c2610531 0x1cfa3e3c20703fa 0x1c9a3e4c73d071e 0x1dd23e5c725071e) (w 0x1e123e6c773071e 0x1f461c887cf871a 0x14bc0f047cd8f9a 0x161c2e241d783ae)) (q (w 0x1f4e2b8827503c3 0x9ee13d82810285 0x16e62de85290b71 0x1f4a2dec24303b5) (w 0x14ac21c47d587b6 0x150422544338866 0x14ec2e644398a6e 0x147c0f447d78a6a))) (q (q (w 0xc2a3edc5c50fb3 0xdf23eec3eb07d2 0xdfa1bec3850a5a 0x156c2d983858a76) (w 0x1f860da81e88fbf 0x1f8e2ad85910b65 0x6a3f2c5870b49 0xe023f3c05900ba)) (q (w 0x14ec29487e98596 0x1fb6206843c8fd7 0x1fbe2c885dd0b6d 0x1a5a3f8c63f0c39) (w 0x10223f9c0a3011e 0x16442db47f586c2 0x9142ae87ee8fef 0x164412685b68ff3)))) (q (q (q (w 0xa340a147fb8bb6 0x1ffe22e84fc8ffb 0x2006373847b0e81 0x74a401c47b085d) (w 0x161c2e0480583f2 0x2026162837a900f 0xdfa405c5910b69 0x98c2e2480d8ac6)) (q (w 0x20462ed87f6901f 0x170a409c4590f29 0x14dc0ed48158aca 0x20660d28142902f) (w 0x20162a681b51009 0xa7240dc2c506f9 0x145c0e6481d84ae 0xf441fc41cd83aa))) (q (q (w 0x145e25485b883ab 0x207e2ae855b0e11 0x1ffa410c5650b89 0x18a43104823898a) (w 0x209609982f70c12 0xaaa413c1c303b5 0x9142db48298356 0x20b610b85b69057)) (q (w 0x182e09985f70c15 0x914066827b0555 0x20c6290841c905f 0x20ce127855d0b6d) (w 0x20d61e5855b06fd 0xc66178831905e5 0x1c0a41bc2830285 0x20ee38688398146))))) (q (q (q (q (w 0x1dd441ec0a30e75 0x2106051873c907f 0x103420e48438f0a 0x26404b873e908b) (w 0x2640448696908f 0x2c4059812a9093 0x213624885b89097 0x1422427c58d0b89)) (q (w 0x116442248518952 0x1826304813290a7 0x4b242ac4c50b91 0x20ca42bc475020a) (w 0xcfc2784859878a 0x2176190850890b7 0x103442fc4c50879 0x694066812e90c3))) (q (q (w 0x12c40d3851290c7 0xd40ce812c90cb 0x13c0e080670286 0x1a52027c8631096) (w 0x218e36187550fce 0x1d4435f87e70d25 0x18402d801a8fcf 0x11f40d5812c90cf)) (q (w 0x1dc4433873490d3 0xebc11985a490d7 0x21be1e4881a90db 0x1692438c183053d) (w 0x98414b48738746 0x15c413181e690eb 0x21e60cd829e90ef 0x151243dc2c90869)))) (q (q (q (w 0x1fc4319459b8b36 0x21f626987f185ee 0xa7243fc0b90231 0x16442e6488184d2) (w 0x181c31d85ee9107 0x56425f4885800e 0x50a443c42f086a 0x1692444c23d049a)) (q (w 0x35c0ee488b845e 0x22360da81ce81af 0x10ba447c51d0835 0x6d40f34891896a) (w 0x50a44ac1f51127 0x17d211fc23f04a2 0x30408c45f58bee 0x161c2d045f788ca))) (q (q (w 0x226613a85c4912f 0x226e39484930e61 0x142c19b84b30615 0x142244ec2b90a22) (w 0x1f8244fc51102aa 0x65c14e48a18aee 0x142444f84c09147 0x229e2cc8142914b)) (q (w 0x1a454c49b0b45 0xaaa2f7c5f10bde 0x13022f8c17902e2 0x22ae2858511063a) (w 0x762456c3150b41 0x3fc0a148af837e 0x221644281329163 0x1062303c6070265)))))) (q (q (q (q (q (w 0x187c17b48b38a3a 0x22d611b81428c3f 0x8ee125823b0285 0x165c1f7806b0741) (w 0x92e0cb85f680d7 0x10c245bc15703b5 0x147c2e248b9896e 0x22f613f85ce9177)) (q (w 0x175a453c48f114d 0x23062cb88bf87de 0x7b210ac1c50429 0x173a461c57704c2) (w 0x146c0f248c58b22 0x6d40f541e583da 0x231e168843483db 0x1682464c0290035))) (q (q (w 0x23362a788cb8926 0x744467c51f0b49 0x234e168837c91a3 0x71e1b981c70a89) (w 0x203a46ac2850bad 0xa0c2eb480f8ae2 0x2cc09e8599021e 0x23562cc88d491af)) (q (w 0xa7a14dc19b0535 0x8cc33648d9832a 0x237612088b491b7 0x95246fc10903b6) (w 0xafc1be48e182ae 0x1712472c41911c7 0x106a473c3e704d2 0x23ae0e988e98a42)))) (q (q (q (w 0x23b6288831d0a15 0x22d60ed80d71169 0x50a477c4c50b81 0x1ee446e48f189ce) (w 0x103421f48f3848a 0x183e31f860e91eb 0x23de2c383b10b49 0x2e40eb48f98aa2)) (q (w 0x23f619f84ee91f7 0x133e26784d11049 0x10fa47fc02901c1 0xf9c3e94901898a) (w 0x240e24985a28fa7 0xdf2482c4930841 0x83447049078746 0x7ca470c1dd03b6))) (q (q (w 0x151c3f249098212 0x2322486c3a31217 0x23261bf837d00a2 0xb4c220490f921a) (w 0x244e2b281e09223 0x24562bd827f03e5 0x16d248bc38d0f19 0x13143bc49198952)) (q (w 0x159442a491b8efe 0x2476262880690ab 0x247e392838d0e45 0x762490c5390b9d) (w 0x772491c52b0a82 0x173a492c52b0a82 0x17d4003492782ee 0x24a62bc844a8beb))))) (q (q (q (q (w 0x22f629485271179 0x24ae23484670f4d 0x24b63c0838d0f21 0x442497c56f11cd) (w 0x173c0f984e109b2 0xa0c10989318af6 0x20de14488369267 0x77249ac13d04a9)) (q (w 0x232249bc56101ba 0x5f40f94939877e 0x164414485cf1277 0x23e439d493d8af6) (w 0x24fe2ae85630e96 0x1ce447c890f0e75 0x1cea487c2170cda 0x1d2c49c8941871a))) (q (q (w 0x85c49f81dd121e 0x1cf433681bf0e72 0x24e62b18940921f 0x1cf4487893f83b6) (w 0x81c49c490f837e 0xff419387dc9273 0x24cc2e884bb07fe 0x15ec12a82830426)) (q (w 0x8f449e8142864f 0x35c0138029064e 0x1ce408a893903ba 0x1c740df89370e8e) (w 0x6fc49f820703fe 0x9e10381ff0e3a 0x1d3206bc57d1211 0x1cf404c8027121e)))) (q (q (q (w 0x1c7439c806110ce 0x9e10380a303fe 0x772193c38d0e79 0x2403343fd916e) (w 0x101446444bb8016 0xe3439d856303ba 0x1ce40df80610e7a 0x219e26284fa8fbb)) (q (w 0x1cea45bc21711f5 0x81c3ee48c9864e 0x196a013c0270146 0x1c723eec197032a) (w 0x9c47dc20703fe 0x95c0f940278146 0x24ce2068440921f 0x239e2b7858711cd))) (q (q (w 0x2222022c0450689 0x173a49cc1bf127a 0xb24070493f914e 0xbca4a0c1dd0702) (w 0x25161b0894388e2 0x1afa4a3c03503e5 0x2d40ee4949871a 0x23e435f494b8162)) (q (w 0x1b74332894b0ac6 0x1b8410b82450486 0x23e605980b5122a 0x23e445785631291) (w 0x1ac247cc6c30162 0x9c35a88f903fe 0xefc1bf4027840e 0x91c11c814291f3))))))) (q (q (q (q (q (q (w 0x8141038838929b 0x14f42e74027804e 0x192c0cc8748929f 0x8140ff87008c97) (w 0x254e170894492a3 0x2556399822f0cd5 0x17542e884e1114d 0x12a447f81dc92af)) (q (w 0xdf43ef85430962 0x12f247fc3bf06fe 0xc840ee83fd085a 0xdfc1be87df0a86) (w 0x12243ef4959877e 0x23fc1df895912b7 0x23543fe895691ff 0x17523fec57909b2))) (q (q (w 0x19a2e9c5d30a62 0x13c2033c1bf0386 0xae417244f18916 0x13b624584ec85cb) (w 0x43a208c2bd0821 0x2cc089410f8166 0x44605981108227 0x12f2277c48b09dd)) (q (w 0x122425f44bd8912 0x130624484c0897f 0x37a070c0b101c1 0x2c407140df8162) (w 0x39605880e481c7 0x23f22eac48b10b5 0x1204253485b8916 0x129624084a4894f)))) (q (q (q (w 0x3da251c4810945 0x2ac07c40f78156 0xb6615882d881f3 0x135216dc2b105b5) (w 0xabc16144d58906 0x135e24184d68587 0x322269c48309a5 0x2a406540c98152)) (q (w 0x1fee2ae87fa8197 0x21ea435c6e110d5 0x156445c487b8abe 0x231e2af88c69173) (w 0x92a47ec5630701 0x4e444e424b8402 0x25662b885c4913b 0x133a45ac00d1169))) (q (q (w 0x2c441744cf8906 0x1e2f98006905f 0x4ca2f9c6030265 0x186c17b41338c0a) (w 0x181630e82f68c07 0xbda30dc62105ed 0x18f42f942f78c46 0x180e31e86028be7)) (q (w 0x4ca30ec63f0c59 0x18fc30241338c7e 0x17fe31d85fe8c0b 0x1852300c63b0c01) (w 0x18a42fd46158c76 0x185e31486168bf7 0x1a310c6290c49 0x18a430d40078c52))))) (q (q (q (q (w 0x188e3b2801a8c37 0x6a180c3010035 0xadc00d42bb8576 0x189635b801a856f) (w 0x6a156c2ad0035 0xaf400d42b98572 0xbee17d801a857b 0x6a183c3070035)) (q (w 0x1d7400d46298dd6 0x18ee3a8801a8c5b 0x6a31ec7390035 0x1dc400d463f8eda) (w 0x1bae3b4801a8d6f 0x6a39cc7550035 0x1d8400d47218e42 0x1d563ac801a8ea3))) (q (q (w 0x6a383c7070035 0x64185401b8ce2 0x19c635d830a8033 0xc2a007c00f0615) (w 0x1b543384015802a 0x188e36a86228617 0x1892208c0b70821 0x1ae41564625814e)) (q (w 0xaf605b82bc855b 0x18b2314c6a90c51 0x1afc31d462d8d96 0x18f635a863c8c77) (w 0x1ada31fc6dd0c7d 0x1b6437546718dc2 0x1aee36187388d6f 0x1d4236ac6b10e41)))) (q (q (q (w 0x1b1c3aa46eb8d9e 0x1c1e35687068e43 0x13a00dc6650035 0x304475404f837e) (w 0x5400782ba8ccb 0xdcc3eb84df0e73 0x18402d863c8ea3 0x16a424884368eab)) (q (w 0xdf41c083a30a7e 0x98445047598abe 0x1d8606084208ebb 0x1d960608831039d) (w 0x12bc3a883eb0e71 0x1f7c1b983710912 0x1ce62ad83bf06fe 0x1d461b982cb0575))) (q (q (w 0x156c1df837f06fa 0x89c11486808ed3 0x6e40db88848edb 0x1dc60e681d1017e) (w 0x11dc418c2c905e9 0x1d92475c361110b 0xb3417a47658aaa 0xada4aec47706c2)) (q (w 0xa7a4afc06100b6 0x154c4814961844e 0x259613081e892c7 0x113a481c54f1205) (w 0x25a608189678afa 0x25ae255835f0a11 0x25b61f483eb0029 0x12f44b7c15b0b6d)))))) (q (q (q (q (q (w 0x25ce190853b12e3 0x1f7c2ad837f06fa 0x5cc0d84975877e 0x9d40fc88a092ef) (w 0xff412a81da92f3 0x7424bdc53d0b32 0xa624bec1f9036a 0x2606101897f84d2)) (q (w 0xbca4b0c20312c1 0x26024c1c36108fa 0x15243bb4981844e 0x136428549858a96) (w 0xf7c30d498788e6 0x1314388498987ca 0x98439a498b8e2e 0x6d44b2498d84d2))) (q (q (w 0x66c14e498f8e62 0x264e0fe87c49323 0x1844af82b905e1 0x3440ee499580b6) (w 0x15744ccc1bf132f 0x1ca423187309337 0x1ea423187be933b 0x25ee294897a933f)) (q (w 0x26863bb84630efd 0x268e22c84630f59 0x2696114822f0cd1 0x1ea24b8c9710b65) (w 0x10224d3c5470a92 0xada4d4c3eb06ae 0x26ae1be880d06e6 0x26b62a4854d0e1d)))) (q (q (q (w 0x26be1bd832112e1 0x1d724d8c2bf0831 0x16c314475d83ea 0x8bc3e249b380c2) (w 0x18402d8706936b 0x26e611387c4936f 0x26ee26c81030895 0x26f60608555039d)) (q (w 0x26f24dfc2bf0705 0x258e4b189c18a3e 0x161422984c30b85 0x6cc0f449c38a72) (w 0x271e10b829e938b 0x1682306c60d0585 0x27262a7841b0a3a 0x12f24e5c0b90839))) (q (q (w 0x273e19189cd82b2 0x14dc2da85b703b2 0x16442e849d18a62 0x16dc29e81da93a7) (w 0x275e0e081da93ab 0x103426280ef087d 0x276e24a84f893b3 0xa7a4eec0ef11e9)) (q (w 0x120c27d49df832e 0x2a408c49e18902 0x18bc25349e38156 0xc8c25e462f8c36) (w 0x279e2ca85b693cb 0x11024f4c22b053d 0x27b620689eb81de 0x27624f7c2df05d9))))) (q (q (q (q (w 0xc8c2db49d98ae2 0x20261e3880893e3 0x3c00a80190c79 0x27d607681ea93e7) (w 0x1ef400780150ce1 0x27e62ee89d293ef 0x1b22137c26f0b89 0x27ee05480af0836)) (q (w 0x1eda4fec4930831 0x27fe24084870b46 0x1682500c5871205 0x162c2d24a03890e) (w 0x158c3f44a058446 0x5940b385c2940f 0x282e2ee880a9413 0x28362e184c30a1d))) (q (q (w 0x9b60dd826d03cd 0x9416185f50c21 0x6fc0ed4025855e 0xa2e14589d2941f) (w 0x255a508c4850835 0x178413f82ab0482 0x28560b281e69427 0x1682501c4811405)) (q (w 0x285e24e830d1166 0x58e0b3816311e9 0x152450cc40d0835 0x15741228a0e9437) (w 0x287e26c8510943b 0x1082510c40d0831 0x1e02511c313062e 0x159c4994a258ac6)))) (q (q (q (w 0x289e10b82989267 0xa62508c4811421 0x22cc2d14a2984ba 0x28b601482b69457) (w 0x28be10e825b0531 0x18b2518c4b101c1 0x28ce0078019002a 0x17442eb84d90bd9)) (q (w 0x28de2b388f4946b 0x23ca512c55d1449 0x28b2479c2450dba 0x1d1c4f94a2d8162) (w 0x28e605c842093e7 0x170a021c0430091 0xf2c33040498b1e 0xe0418f83ce9477))) (q (q (w 0x28fe26f8882947b 0x934520c4b11015 0x275c0a14a438aba 0x1fde2ec87f6948b) (w 0x18e42694a478aba 0x185630a861e9493 0xe0a525c27b0b9d 0x136422549b19362)) (q (w 0x8745144a4d88e2 0x6140c686089453 0x1374084844a830b 0x29462b589dc949f) (w 0x255a529c5d91485 0x15ec13f8a130352 0x5435d4a138bc2 0x29563c68019001e)))))))) (q (q (q (q (q (q (q (w 0x175a52bc54306fd 0xff44a04a598a72 0x290c41b85d09283 0x291252dc5910bb2) (w 0x14642e34a459112 0x147c40745198b92 0x9ec49f45c783d2 0x17262f081a90346)) (q (w 0x1102407c3530689 0x103422d89dd0666 0x23b249fc0ef0aea 0x13642e4847109b2) (w 0x130c2e549dd8bc2 0x29762ca85b48b97 0x50c44484b10b69 0x298600a8a2c94bf))) (q (q (w 0x298e2e685390891 0x1142445c3af1115 0x27da532c4db05ba 0x170a4fbc7bd0032) (w 0x15d44f54a678ae2 0x6a40d1814294d3 0x2d405881d894d7 0x29be521827a94db)) (q (w 0x174a538c53d03b9 0x90446e827b09ce 0x171e2b885c694e7 0x171a53ac5890b41) (w 0xc641b445c784c6 0x12342084a7785e6 0x1236130829c8823 0x229253cc4c311e9)))) (q (q (q (w 0xf1c3f14a7b89be 0x16142d24a7d895e 0xa1e143890894ff 0x7aa484c54303bd) (w 0xa72540c0ab015a 0xc416c416382c6 0x2a1607a81ea9507 0x2a1e197832b0879)) (q (w 0x1122544c0fb03e5 0x26ea545c4d908e2 0x130c21f49bb88e6 0x2a3e11485a2951b) (w 0x3824a0ca071281 0xe343774a918592 0x2a5613182989527 0xb9248ec56d1239))) (q (q (w 0x2a4c3764a97867a 0x2a661c686ec9527 0x2a4a54dc57b1189 0x1da454c4a9d8ac6) (w 0x2a6637780610d52 0x100446b844705d9 0x101e09e8111080e 0x110c22383ff05e5)) (q (w 0x44420385cf0ba2 0x239c37f857b03e6 0x238412a813d0426 0x1bbc0148a990dfa) (w 0x1840ee83fd03b6 0x26405186e71366 0x2a740df80910d12 0x101e2f285b287ff))))) (q (q (q (q (w 0x1f1c10183ff0dc5 0xdf21ffc0a30dce 0x12a42d947c7877e 0x26ce2498a2a91af) (w 0x124c515c54f1455 0x15e426c85c89533 0x2a7e1c786ee953b 0x26ca1ffc3ff0de2)) (q (w 0x10624d9c5550452 0x118c37d4aa18922 0x14145054aa38de6 0x2314270894d0556) (w 0x5f422381108a0b 0x177446244478072 0x2a9e1a684fe954b 0x382554c0f311e9))) (q (q (w 0x2a42215c0290856 0xc9425f4a918596 0x2ab61fe80e09557 0x76a433c45d10cd) (w 0x3642184aaf8ac6 0x103c2184ab1895a 0x7862b781e09567 0xdf20bfc17f1275)) (q (w 0x29bc282493b9522 0x2ad601a81108a0b 0x2ade12483cb0fdd 0x27f2477c56d11dd) (w 0xb241bd49fd8a9e 0x24ee49d81dc9573 0x16e255dc1710221 0xd842894abd877e)))) (q (q (q (w 0x103422b841a957f 0x20562c388149583 0x2b0e0da856b03d1 0x75c0ed81c31459) (w 0x2b161f3838a945b 0xdf2563c4e10ba5 0x118c20c4ac98596 0x2b2e15a82af0a92)) (q (w 0x2b361cc839f06fd 0x1d3c567c38d0ea5 0x2b4e2498aca95a3 0x1d3a56ac22f1325) (w 0xe3c3a94ad7871a 0x112256dc75715b3 0x15e42728add85ba 0x2b8606981d695bf))) (q (q (w 0x2b8e2bc84d90b99 0x2b1615982b11589 0x2b961c6881b0e9d 0x137c573c3eb0ba5) (w 0x6400782ac95d3 0x2bae11381d0855b 0x7f40da8aed80ae 0x23c0374aef8a96)) (q (w 0x1360268af1812e 0x1d62579c15901bd 0x9242dc4af58592 0x2be6272845295ef) (w 0x27ae15a82b113d5 0xe0257dc2490b6d 0xfb42e94afd8592 0x2c061f885d295ff)))))) (q (q (q (q (q (w 0xf2c2dd4b0389be 0x91c2da4b058ab6 0x2c1e25b85590b22 0xe02584c55b11f1) (w 0xdfa18fc37f063e 0x65414e4a3d947a 0x2c361de837c9617 0x10c2587c3210979)) (q (w 0x7d40e84b118952 0x1d62589c1b50aa6 0x76a3acc1cf0172 0x23f41be85430b5e) (w 0x2bf62af8afc962b 0x1f62404c55b1011 0xd4c17a47d98ad6 0x136566804c962f))) (q (q (w 0x16da46bc55911ad 0x2443484acd8a76 0x2644da866e9633 0x1cdc0fe80910d22) (w 0x142258dc71f0146 0x12a44448abf02ee 0x2c6c3b585e50a2e 0x2afe3b186b906c2)) (q (w 0x2afa58dc2c906f9 0x27ac3744abf88ee 0x15ac238847d0ebe 0x5cc490844a963b) (w 0x227c28881af02e2 0x1dbc2ef857909b2 0x1cdc32681951102 0x24405180a10d22)))) (q (q (q (w 0x1d4440649218dd2 0x254c3a9838d0e9e 0xdc4d547518d72 0xbd41798ad10596) (w 0xd8438f86b9163a 0x1d7c3a882f4963b 0xd8458e845508b2 0xdfa3a8cabf0eb6)) (q (w 0x541564abf86e6 0x29762548a5c855b 0x143a156c7630559 0x11c44904b1d82e6) (w 0x15ac20189eb0ebe 0x1d6c374846703fe 0x260a490c7510e3e 0x229415689eb867e))) (q (q (w 0x1d3c1df83b5077a 0x100c3b1847d159e 0x100e3a88921080a 0x100e20188eb15a1) (w 0xb24156835113dd 0x1d3c58d83b5077a 0x57425f4751959e 0x37401584370ec7)) (q (w 0x23f429f83730576 0x2c6c1de82c9077e 0x100c3a88ad10ac2 0xdcc57e47518d72) (w 0x1dbc5628b189243 0x2b4c3b589750bb6 0x1d6c3b3856b0ea6 0x2b4420187510e3e))))) (q (q (q (q (w 0x1d462f4882a8807 0x2ada415c5591231 0x165c1d049198ab6 0x11f43744ab787d2) (w 0xce419d85d2958b 0x2c6616e82ea95a3 0x1a4458fc2271325 0x28c048866f0e6e)) (q (w 0x1c7c20187050132 0x1c7e13a81e88807 0x22a2590c09107e9 0x98c0f448a9845a) (w 0x2c961b8837e9647 0x65c27e4b27876a 0x2cae11481ce9653 0x142a596c3530a21))) (q (q (w 0xbca597c5130676 0x100c56d4b3185ba 0x2cce29f842e8807 0x14fc21a8af3085d) (w 0xd8417a4af38a5a 0x2cde1a882f4966b 0x2ce63a9838f0eae 0x2c9c15683bd15c9)) (q (w 0xe343a7855f1672 0x1732156c75315b6 0x130c3ab876f080a 0x10f41c783d107ce) (w 0xdf429a853b0716 0xac402f869115fa 0x115420182b50566 0x11b43af87530ad2)))) (q (q (q (w 0xab63a98ad7055a 0x16ca159c5e50a2d 0x15642c884a90bb2 0x118c59a87668d23) (w 0x2b643ab82ad0eb6 0x2b6459a87568ebf 0xab43ad8ad30ece 0x654562876695af)) (q (w 0x1934337896115a6 0x28c05080990e6e 0xab43ad8ad90eae 0x11543af464d95ae) (w 0x1cde113897e8cdf 0x1d7e1df85db0fc5 0x1841c687690e9d 0x1d5c20186b90ea6))) (q (q (w 0x1936326876b15b2 0x272c3b3c56303b9 0x19bc567874f0ed7 0x15243268705037e) (w 0xad415782ad0eb6 0xa44af42ad8806 0x19360ca8960856b 0x1d3c337c2cb12bd)) (q (w 0x100c35c8753071a 0x60c14b42ad855a 0x6fc2b081dc8e9f 0x158406981dc8eb7) (w 0x28fe1f58a3e958b 0x1d6a567c60101f1 0x11d40954ad381a6 0x2b66114829895af))))))) (q (q (q (q (q (q (w 0x177c17c835714f5 0x3c00c863a94f7 0x13ba56dc77d002a 0x7040ec44ef82ee) (w 0x67440c4ae581a6 0x3fc0d0812c9033 0x2ce62be81f2964f 0x37a59dc5790891)) (q (w 0xd540224b3d8052 0xd441ad8014808b 0x2a6e41b8a9a967f 0x16cc0ad820d0285) (w 0x161c4364b418b6e 0x17fc4fa80c89687 0x3263048607000e 0x2caa195c32b05b5))) (q (q (w 0x2cae2a980a9015a 0x6fc2b188df03e5 0x237e2be86d1014e 0x18402d89370c49) (w 0x9f45444b45837e 0x1b2424989fa968f 0x2d162a38b451693 0x25025a5c2b506f9)) (q (w 0xdb435e847d0ac6 0x2d1436b81bf014e 0x161c22a852506d6 0x2b42a38565015e) (w 0x2d2436b436d8d82 0x240648086cc9283 0x7ca5a2c563132d 0x7741fe8123106e)))) (q (q (q (w 0x15ec0df86d1014e 0x158c1b686df169b 0x2d461178298969f 0x29c1fe8837128d) (w 0x158c2bd81bf0da2 0xe8c53f8544928f 0x10ac07083830846 0x76c0ee83fd042e)) (q (w 0x6fc4a3862506e6 0xdb436f857b0a8e 0x108e35e8b4f0ac6 0x5fc23f85e10b9d) (w 0x2d342bd88b511be 0x158c1fe8837126e 0x10ae36880a7037e 0xec161860f0bf1))) (q (q (w 0x65408d841d093a 0x1acc103829f1392 0xdf43f583a30856 0x2a400280030156) (w 0x1a9c2a38455015e 0xb2c1b686df169a 0x1b242b181db042e 0x108c35e81bf126e)) (q (w 0xafc16982ec86db 0x1b3420e85670882 0x11dc23883650d92 0x65c0ca86d70c8a) (w 0x2bc05480ab13c6 0x278a211c20708aa 0x108a215c6d7032e 0x11f44a044238a8e))))) (q (q (q (q (w 0x115421186a708f6 0x28c3e644238a8e 0x1acc1b683770c1f 0xe3c360436d8846) (w 0x1b6c2ae8b4c8847 0x18742fc48b586da 0x107418a803b094a 0x291201dc6c913f6)) (q (w 0x29c2ec893d1486 0x17e62ae81bf0da2 0x108c30ec0a30d89 0x1b34546850e91bf) (w 0x14001803a9283 0xe09880af0152 0xc254846b1281 0xd9c47f86bd0a96))) (q (q (w 0x46c0c181950c8a 0x17e436f856513c6 0x29c05584f30bca 0x157422a80af0152) (w 0x108c362836d0db6 0x10ac08a88df0d66 0xe46f86b308aa 0x115405780ab1201)) (q (w 0x22d436f86d70aca 0x1a12002c0030d4e 0x142be828712fe 0x76c10b888908fa) (w 0xc35388b50dbe 0x15740df86d1014e 0x237c359836d0db6 0x18402d86248007)))) (q (q (q (w 0x9c353899b000b 0x1b6c21186c50006 0xe3435e400386da 0x6fc00286c1168a) (w 0x2ae24989c88077 0x1843128b37001d 0xed41de88fd06e6 0x1d9c1fe893b1522)) (q (w 0xe3436286bd0ac6 0x6fc36886c1071e 0x1892001c03b0006 0x150c0ee403b801e) (w 0x1abc2bb8a808263 0x1aca143c6c10006 0x1abc14381fd0146 0x6431240038006))) (q (q (w 0x2562143c00f002a 0x23121b3c2750fb2 0x16ea1b6c4d90af2 0x1b12215c491042e) (w 0xea001c0030846 0x118421f403b802a 0x17e61c7861c8847 0x8cc35980970cc5)) (q (w 0xc355861d8452 0x140fc86ae8c8b 0xc355837d0596 0x1aac2a981cf10e6) (w 0x191405680a90006 0x154c5a446458d7a 0x1892342c0030d56 0xeec1434873802a)))))) (q (q (q (q (q (w 0x2ae2143c6d10792 0x1a1436b48b58abe 0x107c14388e291bf 0x261c288849106a6) (w 0x1b2422c86cd09b2 0x115405780a915fa 0x1aac2a981ab0bc2 0x2be2c386df0006)) (q (w 0x22d420783c9110d 0x1b34364855f0592 0x1b4436b845d08c6 0x80c595428788aa) (w 0xa1a47fc0030d56 0x73c1198663015e 0x167405480ad0b06 0x1acc00186ab0aa6))) (q (q (w 0x137c59640af91fe 0x12ac06a8872850f 0x1b3422c86c910f6 0x1b44288851309b2) (w 0xa1c1b983710a7e 0xd7401d458388aa 0x6ac2f082870b06 0xdcc1b884550da2)) (q (w 0x160e170844e8077 0x3543128873820a 0x118c36686c910f6 0xdcc01d86d708ba) (w 0x2bc22a85350a7e 0x161c36f88ff0d66 0x1aac1008b2a8077 0x178452540af8006)))) (q (q (q (w 0xb24207842f095a 0x1b5c2bc84d90abe 0x119c23486cd0d92 0x1a9c05786b308c2) (w 0x161436880a70076 0xee22a85870dbe 0x2b4054861d039d 0x29e00186ab0aa6)) (q (w 0x178414382e505e1 0xa406a86850dae 0x184096812f0206 0x2aac01540af800a) (w 0x1a1416880d50866 0x2bc0d581a50dae 0x7e435386af000a 0xc35580a7040a))) (q (q (w 0xec2c386df0b3a 0x1af432288ff0d66 0x11f423d88de800b 0x1aac05382050d4e) (w 0x1af4322803b0006 0x73a002c38d000a 0x85c426403b844e 0x2be270894c814f)) (q (w 0x23e2100c38f0d89 0x12b62ad83bf159a 0x1b140e7861d842e 0x1b6c05480ad071e) (w 0x15341c686bd000a 0x198a312c0030d56 0x17a435980990076 0x1436d80a9015a))))) (q (q (q (q (w 0x189400186ab0a9a 0x9fc55240058402 0x17e4359403b8af6 0xc35580050406) (w 0x1622c89328007 0x144a001c0030d81 0x1d8a054c4af06be 0x177458340ad864a)) (q (w 0xdb62ec836c8403 0x28da2fcc5df1351 0x15e44dd462588b2 0x198e2ac8a5c8c8b) (w 0x2c9a342c55d0ea1 0x158457246a788e6 0x1abe22f89d88d57 0x2592359c45710c1))) (q (q (w 0x15543b046bd8aee 0x1b162c8897a8d83 0x29ea364c4591435 0x154c5a146cd860a) (w 0x1b5e2ee882e8da3 0x274236dc5df0e71 0x120431746df8a4e 0x1ce62bd8a5a8c5f)) (q (w 0x205a3a8c57913b9 0x15744ea47618a4e 0x205e2f08a6e8ec7 0x2b0a417c5631629) (w 0x118c4fe484d83fa 0x19962aa866490c3 0x297a46fc5311385 0x153c50b48f98aba)))) (q (q (q (w 0x24062bc8a3491ff 0x24ea282c5e10a09 0x14cc228493387fa 0x81c1ff444d889a) (w 0x24ee0e18ac488a3 0x1aca4a0c45b14a1 0x15344be46b38ada 0x1d4617f8750928f)) (q (w 0x141247fc30f11fd 0x158c49945058aba 0x118423387a29267 0x3042aa841c92b3) (w 0x64530497b881a 0xf2c1c2883292fb 0x11644bd43858ab6 0x3bc2ba81ec9067))) (q (q (w 0x181c24b84d4930f 0x18d600186350906 0x220a4d4c0c703a5 0x3bc0f549bb8bb6) (w 0xa2e2bd828a9387 0x1c9c3cb89410de1 0x1e963d28a3293a3 0x27562c8857b0a89)) (q (w 0x2766258824d0b71 0x1bfa080c1010255 0x6f40f549dd88ce 0x17f62fe80ca837b) (w 0x90446e827b158d 0x158c556876693c7 0x6fc04784ba93f7 0xf3c1c149fd968a))))))))) (q (q (q (q (q (q (q (q (w 0x285e17d8307056e 0xf5e1ed83d70f25 0xf5c34a83d50d49 0x15942b5873487ab) (w 0x15a42b5872487af 0x28ce2498ac09437 0x240a51ac0fd0249 0x268c482488f911e)) (q (w 0x1e844f18a730f3a 0x28f42a383971216 0x91415382bf0f3e 0x1e541d180b9042e) (w 0x26ac3b381db0702 0x440e183731276 0x25c363879b0ac6 0x28cc3ca401193fa))) (q (q (w 0x2e4069879d0f2e 0x4942a384e109ce 0xa84152879f0302 0x1b1c3cd824511ba) (w 0x1034249841e93c7 0x1b5c3cb879d0f3e 0x206415f885710d2 0x70405c85490702)) (q (w 0x76c0eb87950a86 0x1e6c2b189e315c2 0x1c8401a80330d8e 0x1e5a20fc9fd0022) (w 0x115415f8857108a 0x2e42a483811032 0x1e542a181c1009e 0x158c57081db03ae)))) (q (q (q (w 0x1c8404786c70f36 0x1e7a36bc9fd0022 0x1e8436b82450fa6 0x1e140478697083e) (w 0x4439080610e4e 0xa94096401193fa 0x1b5e1728a76883f 0xc2440c8a350285)) (q (w 0x150c0e18a3d142e 0x91411b8243016a 0x158c0eb81dd0482 0xaec50b49e393fa) (w 0x3fc45586d6942f 0xc24181814302fa 0xa9c50b8373147a 0x27f42b18245046e))) (q (q (w 0x48406680d30162 0xd404f80970246 0x19c0ed412193c6 0x158c04780350242) (w 0xe3c055878e80cf 0x48e1c787908243 0x48436bc38f0f0d 0x13c22a81218246)) (q (w 0x2e40088a3d0612 0x34c434880d0746 0x150c047809700ce 0x13e2b189e303b6) (w 0x1e4c26282750a31 0x1f2c3c786950f12 0xf541548857071e 0x12f40278a0b0b6a))))) (q (q (q (q (w 0xe0415b8869011e 0x14f42a181c3063e 0x27f42b181db141e 0x33406980b10022) (w 0x1e42027c06713c6 0x4841c78675075e 0x90c05c801110d2 0x107c22a80d3048a)) (q (w 0x464f18067009e 0x114c027c48b11e1 0x125c41240678af2 0xc20e841b062a) (w 0xaa616582ec8243 0xc7e2c683dd0b81 0x209220fc7d90b85 0x1f6600183dd07c6))) (q (q (w 0x16ca42bc5db0515 0x133a478c971096e 0xc3b844cf8006 0x17d600185f48ee3) (w 0x1a2f7c0030bdd 0xc30440078006 0x182e001860a8c13 0x17ca303c0030c0d)) (q (w 0xc09945f38006 0x209600188248267 0x920c2c0030309 0xc06440258006) (w 0x3261cb83f28007 0xbc228dc51b1175 0x1c30448bb8596 0x1e1c06086ee93c7)))) (q (q (q (w 0x106c18a84a493fb 0x3042aa840d12f6 0x181c30080f6894b 0x3c00a872081ef) (w 0xbda4bdc79b0032 0x9640c24a178bea 0x10fa519c299053e 0x28d607781eb0a42)) (q (w 0x16d42dc85930799 0x28de06081d2879b 0x2092057c0af1549 0x1ec2521c589093a) (w 0x22c2522c5650ace 0xcb427c48b18166 0x73a196c4cb0b82 0x134a525c54d018a))) (q (q (w 0x15c46844d382ce 0x20dc2eb48d18762 0x296e0ae804094a3 0xe0a2abc55715d9) (w 0xe3452a4a5d8ac6 0x122c1b0850894bf 0x7e45614a618912 0x29ce0fc87e094df)) (q (w 0x23f253bc46b0895 0x15742da4a7b8a86 0x1df253fc489091e 0x3bc0f34a81871a) (w 0x476077811c951b 0x8142b381b51519 0x16c0308622951b 0x2ab624d88249557)))))) (q (q (q (q (q (w 0x295208ec1ff0239 0xbfe17f83050612 0x27ea182cab503e5 0x28c3cd4309940e) (w 0x1df217fc2ff071e 0x124c5534ab5877e 0x2b1605180109587 0x29fa566c5790b9d)) (q (w 0x2b963dc813f11e6 0x2bb62188b3d085d 0xffa552c5791549 0x16415c4b07804e) (w 0xe3c050879a962b 0x1a7a595c78d164f 0x1ee43de809111ce 0x1e6c53085e50bbe))) (q (q (w 0x1e3417f8747071e 0x4fc09c8b2b0362 0x6fc4fd4a6185fe 0x2cae28d81e693f7) (w 0xb92525c2251495 0x53420d4b2d806e 0x34409541498292 0x2cde29781f2829b)) (q (w 0x2cf6077826303c9 0x16825a1c2e505e5 0x1a7a1d4c5890752 0x15ec1f6872f04c2) (w 0x123c12b85cf0ba6 0x85c0ed4b498916 0x4e459381ae969b 0x2c9e3c682ff027e)))) (q (q (q (w 0x1e6c23e80a10361 0x29843c68b27071e 0x4fe17f813f0272 0x13540d8c60b0c71) (w 0x298605c81ce85ff 0x168a593c4c91049 0x16bc4064b4f8b0e 0x20925a9c1d70a86)) (q (w 0x241a5aac497092a 0x6dc0e74907857e 0x2d660dd81e696af 0x125adc5f30c55) (w 0x1225aec0f105ae 0x65c14b4b5f84ba 0x16241c985a096c3 0x256e1df895a96c7))) (q (q (w 0x2d961168193052d 0x12642d0830f09f1 0x16865308124861f 0x2986133825d0c11) (w 0x1df41df8ac91555 0x289c53f4b67871a 0x1e3253fc7b50bca 0x17a45724b6796ce)) (q (w 0xe3455a4ae58f72 0x123c14b82170b76 0x6cc4cb4ab58912 0x16402e81e90c46) (w 0x157455a81970df2 0x188e57287470f72 0x1a7c37cc3e70b8d 0x1cbc13185650c46))))) (q (q (q (q (w 0x2b943a387b916ce 0x2d9c397826314fe 0x1e3457287470f72 0x239c02f869e8c47) (w 0x1e343a38623132f 0x1f4c048869e94ff 0x1e343118a7f0e5e 0x29fe1b0850e8c47)) (q (w 0x29fa311c0a30c45 0x4fc244848b0bca 0x66c440413f8f72 0x28434f86590913) (w 0x6d459146598122 0x19643da4a7f8e5e 0x4fe3cd8747027e 0x1e3409f89970e8d))) (q (q (w 0x1c542b2874714fe 0x1e6c051879b0c46 0x2aac5a2877c827f 0x7f439781bf122e) (w 0x188e0518b070e8e 0x1d1a32cc95b1501 0x188c38a82030146 0x196209fc79b027e)) (q (w 0x26412a46238bb6 0x1df42b181db0cb3 0x188c0a08139071a 0x19640eb477d837e) (w 0x26d433e465981a2 0x19f604880990d3e 0x188c3dc877d0e5e 0x1d1c09f87bd0f36)))) (q (q (q (w 0x2aac4cd86588d3f 0x1a7c58381fd0e5e 0x1e6c0a081390e8e 0x228209cc79b0146) (w 0x10042eb414184ae 0xa6412b8b490cb3 0x15ec31187b90452 0x1d1c101848b091e)) (q (w 0x80c3f0448b8e2a 0x188c33e87b8891f 0x1d1c101848b0e5e 0x1c5409f87bd0f36) (w 0x7e40a041398272 0x1e6c0518138827f 0x10fa09cc38f0f1a 0x73a245c16902de))) (q (q (w 0x188e14b8893022e 0x224a09cc1390f19 0x7e40f6467d81ce 0x1c56130884c8d3f) (w 0x1cbe30d80bd0c11 0x168a3a3c3ed10ad 0x15a418f477d893e 0x1e362c585a2863f)) (q (w 0x1df23cdc0ef1185 0x17c34b477d845a 0x1ee623b85128f6b 0x8743c647bd8952) (w 0x21360cb89e08fc3 0x215e16a80eb1049 0x190a48bc10d089d 0x1c9a4adc0910142))))))) (q (q (q (q (q (q (w 0x9ba4cbca1d0146 0x103c59d426f8b1e 0x20da2c7c46b09b2 0x26d609c827f0d6a) (w 0x181a110c22116ad 0x1f24f0c25b04ca 0x27a203ec16902d6 0x82c292416b831a)) (q (w 0x23cc0eb420b83ce 0x176c2ec879c91e7 0x29fe048866093d3 0x2a062f285e70e7d) (w 0x2aae2bd827f13f1 0x7ca55ac5e90f41 0x1cfa572c0b50166 0x1d3259dc5dd0bb6))) (q (q (w 0x73255acb3b156a 0x2b3259dc0bb0462 0x136453b4b4989b2 0x174253bc579081e) (w 0x1c825abc57b04fe 0x18431f4b6780c2 0x15e427389ba96d3 0x2db6235842e96d7)) (q (w 0x2db25b7c19709fd 0x4e413d4b6d881e 0x50e09c814284f7 0x8fa455c1391155) (w 0x4e411d423f8272 0x221e09c88868477 0x229246ec13911b9 0x4e43fe48a58272)))) (q (q (q (w 0x20de09c88368ffb 0x22224a6c1391299 0x4e449c48898272 0x3e09c800e9273) (w 0x6200ac1390029 0x4e44b640198272 0x1ce609c873892db 0x23e22e4c1390b91)) (q (w 0x4e428248f98272 0x29ae09c8a6a8a0b 0x2a7240bc139102d 0x4e45a04a9d8272) (w 0x2a6e09c8a9a9683 0x2cfa40cc1391031 0x4e44be4b3f8272 0x294609c8a5092fb))) (q (q (w 0x2ba458c1391161 0x6ec10540af8272 0x82e02d8b668273 0x1b8436c8a770d9d) (w 0x18fa53bc0b30d96 0x28c33b4b6780b2 0x3c3834b71812e 0x16f62b085bc96e7)) (q (w 0x1e543938561141d 0x2dde12f860896eb 0x124c4e488b70b51 0x152c1d885a8916f) (w 0x2de604686528a97 0x1baa5bdc0190c7d 0x2df60078019002a 0x2dfe2f185e10f39))))) (q (q (q (q (w 0x2dca5c0c47d1669 0x255a5b9c019002a 0x18a24abc57b136a 0x2b1a4dac00f0032) (w 0x2e164448b83851a 0x73a5c3c2290b51 0x13644524b898a3e 0x3c00a8b7a9717)) (q (w 0x2e36117866696f7 0x19da5c4cb890b49 0x291a53fc84914fe 0x289a5c2c5d9170a) (w 0x3441054b8f84c2 0x6840d381428417 0x2e4e23e81291723 0x2e5605180990cd9))) (q (q (w 0x2e5e2b080d3115d 0xb9419e833f0b99 0x23141a083f29733 0x130c3f64b9b93a6) (w 0x6400a801a973b 0x16241ca4b9f801e 0x2e860c1881c872b 0x2e8e1f783f112f5)) (q (w 0x15740df820b03b9 0xd8423e85108417 0x2da65b48732974b 0x235a5d3c47d050d) (w 0x2ea62c8879d13d2 0x190604c80a10c81 0x11cc26c81a70a15 0x26d600a89b49757)))) (q (q (q (w 0x25825d6c2790285 0x124420d4baf8336 0x1e7a5d9c0b91763 0x2eb25dac727143a) (w 0x25fc3444bad84fa 0x18c0328720976f 0x1960a581ce80c7 0x52e2e184d3052d)) (q (w 0x13ea5dcca09052d 0xd4c2784bbb899a 0x10cc056802a977b 0x4940a98836815b) (w 0x2372219c57b03e6 0x112a5a3c1bf168e 0x6840974bbf89ba 0x3f40964bc188fa))) (q (q (w 0x138c28740fd8342 0x2f162f288d69787 0x1aac49188b90285 0x4ac09781711112) (w 0x232a355c0d308f6 0x8ec0eb48b39166 0x22e65048bba8477 0x75c0e080cd0285)) (q (w 0x3cc21f48cb83b6 0x126455640f38992 0x2f1e24f87d8955b 0x26ea5e4c51d0241) (w 0x2ee25e5c4e50af2 0x1745b34bb984ce 0xbd419b82e496cf 0x5c40894bcd85e2)))))) (q (q (q (q (q (w 0x2f3e07381ea8227 0x128a5e8c4cb1049 0xd742894b5b96b6 0xb5c16a8a1697a7) (w 0x3d607a89e2942f 0x13f242dc85b12d1 0x13c21c49e3869a 0x2c8a027cb39038a)) (q (w 0x2dda591c1b503ea 0xa344624b7784b2 0x21525eac57909ce 0x17431e4bd784d2) (w 0x8fc2db4bd980b2 0x2f7616e844e97b7 0x9ea5efc0c10835 0xd044e942018402))) (q (q (w 0xc121a0c5910b9e 0x1dc25f0c1f30be2 0x29c33247719676 0x136c22640a7839a) (w 0x2f96258827a97c7 0x146e0d9890f0a35 0x2f22487c4db0a21 0x14642e284cd0996)) (q (w 0x2f9428544cb84de 0x2f2654e84d906da 0x2f9e16680dd0869 0x29ac1638b2f12f9) (w 0x25f6218842f0b26 0x2cbe37884670f29 0x2c425f4c20507fd 0x119c3658b118ab2)))) (q (q (q (w 0x115405880b70d52 0x2a8e4958aa297d7 0x2ce25f6c1030259 0x20640964bef838a) (w 0x14e44be48199096 0x12a42ac882b0cc6 0x27764ee87aa92fb 0x29de354846914ed)) (q (w 0x1e52552c4e71549 0x112a5f8c79d08c6 0x11c45e444e789ce 0x2fce16e844c9793) (w 0x2534123827b1549 0x25f623b897c954b 0x1ef25fac51d11dd 0x25f43ca47bd86c2))) (q (q (w 0x2fac36c4bf78f3a 0x1e8a5f5c469022a 0x2f8a5fcc7a708ba 0x83459c4be385ba) (w 0x2eaa5fdcb91041e 0x22c42734bab8962 0x2242273c5790286 0xd4c4874891858e)) (q (w 0xd742578512921f 0x2ffe258814297fb 0x14e42ca8a4f0b72 0xa140a14c018b6e) (w 0x2b7626d8adc9807 0x8fc12884e11535 0x94622d8a18847f 0x17142e0825d099d))))) (q (q (q (q (w 0x28662358ab28b8b 0x2f42276c4ed1189 0x2e8c14544cd899a 0x298630d8a608517) (w 0x2ace2d9853915d9 0x13b25d1c31d12e1 0x2e8c2d944ed8682 0x99456789e09747)) (q (w 0x2b3e2638b2693c3 0x47c112802d13c1 0x65c14f829d0496 0x296a125c4650182) (w 0x6fc5a24325864a 0x24de0df893693c3 0x28fa52dc47117c5 0x17940544a3f8bb6))) (q (q (w 0x6f62bb81bc8153 0x225a593c565100d 0x11a442648978a8e 0x2f462b88b22909b) (w 0x1ef25f1c56117cd 0x15f452747bd8bca 0x2b762388adc949f 0x4724d4c5551351)) (q (w 0x15ec528411d88c2 0x24162a7890494a3 0x2e1a547c553151d 0x15d40794b878aa6) (w 0x232e53688ca81e7 0xa2a11fc5d9047d 0x7dc4c3428b8e8e 0x23462a988d08e8f)))) (q (q (q (w 0x2ab2536c5711655 0x12045aa4aad8902 0x285e1588a169657 0x1692567c483159d) (w 0x116c2524b558a8e 0x28ce0fd8a32894b 0x107a5f3c1fb1679 0xac442b441f8aca)) (q (w 0x215e2a488b68563 0x4822e2c56d0b89 0x15d40f541219422 0xe2bb8002916f) (w 0xf2c52bca5703b5 0x215a127c24f0aba 0x2dac5a0485788c6 0xb4c1754b6b93a6))) (q (q (w 0xa1447c4c05857e 0x16e42ca8bfe980f 0x138c2884bff8b6e 0x95c5464c0986a6) (w 0x2f5e1f38bd6951b 0x16445ea8c0706d9 0x27c44054c0b8bb2 0xfc4272804493e3)) (q (w 0x117e22f8118981b 0x12f20d8c1b109ad 0x8f44eb4c0f834a 0x22244654c118aba) (w 0x1bcc22c86f49197 0x11843cb4c1392b2 0x118437d4c158de2 0x11a43ce4c1788ba)))))))) (q (q (q (q (q (q (q (w 0x11843d84c198de2 0x2fac3544c1b8dfe 0x28640ab8aec97d7 0xb8415c4157881e) (w 0xdb45d58836983b 0x2dc3224bab8bb2 0x11643d846459756 0x204c3cb4bab8f56)) (q (w 0x302e60586969027 0x50a465c55d1195 0x279e2ae888913ce 0x307e36584590d9d) (w 0x2dc37084d91251 0x268c5fc49298166 0x14e429585b69347 0x19e4231867e97f3))) (q (q (w 0x15040e284e69843 0x139e08188371672 0x3e2053c0c1014d 0x164c2d940f9805a) (w 0x309616487c69847 0x20d2613c2c513e5 0x9fc1a04c2986e6 0x2bde1e58af69857)) (q (w 0x156c2c8896f0fc5 0x17942ec87a092df 0xedc1e18ada985b 0x103c236887a985f) (w 0x30ce0b981429863 0x2e7e1dc83c7173d 0x30d620780d5118d 0x2dc09d885b0895)))) (q (q (q (w 0x182209dc1030afa 0x182242dc21b0456 0x101a118c21f0462 0x30de25788090a76) (w 0x15e42ed83ed16d5 0x155451b4b6b8b22 0x156c1e58bda946f 0xdf44b987de97b7)) (q (w 0x25ce1e5855b106a 0x6d406080bb0005 0x25ca001c1e30806 0x2f6a4b9c3cb1636) (w 0xfca5eac59117aa 0x224a61cc2f905fa 0x2582139c27301d2 0x14c0034893832e))) (q (q (w 0x29fc2c2892e9877 0x30f610b82270b6e 0x40c6008bfb17d9 0x17941df855b08e6) (w 0x23a44de4bed8afa 0x1e5424888e98182 0x1d925fdc8d70b66 0x1e52600c55b137e)) (q (w 0x2f7e24884a917be 0x2cbc61fc8e30ec9 0x2922620c6f10f2a 0x1540034a498c16) (w 0x2862118c23100a6 0x6d44de4a198ab2 0x72c4a888a09887 0x16c41528bc292a3))))) (q (q (q (q (w 0x15ec6154bc3929a 0x311611389bc9857 0x23e4503813501c1 0x76c608853d0a86) (w 0x44122897d03ae 0x14dc18448f98ab6 0x2ccc57e43098a6a 0x156c25482c908ee)) (q (w 0x281c07081de9667 0x26a2608c5350a6e 0xee44b849a980aa 0x2aac13f8c391736) (w 0x2aae2c8855b0af6 0x734012c1b90049 0xee41b8837a8373 0x6d44e14c478ab6))) (q (q (w 0xaaa624c1f91387 0x2c925f2ca0b17ca 0x24a2625c55b0772 0x11ac0ab4c4d88e2) (w 0x150c0f941578952 0x4b2627c3810a6a 0x1b02458c4731162 0x4dc14849bf937e)) (q (w 0x9ec0574c51826a 0xdc42a240af848e 0x314e05a80b70616 0x15124eac1c513a9) (w 0x25bc2088253041e 0x2e6c1dc83710d22 0x83e2c8855b06da 0x315625881530a1d)))) (q (q (q (w 0x13842db8bdb041d 0x156c5cd88c50772 0xce462a420f8b22 0x4d409b828e98ab) (w 0x16441468b40826f 0x156c1e58afa851b 0x25c4190837c851f 0x2bee2c8855b0fc6)) (q (w 0x75c29e89cd0b69 0x3166615872698af 0x156c600853b17f5 0x316e15f86c097f7) (w 0x317629d8491137d 0x85c62fc5b70b72 0x8c25fdc55b17f6 0x6d4139880513ea))) (q (q (w 0x2ec42034c618ade 0x30044de853b0a42 0x2ec606083bf0ab6 0x85c55e8c5d0b6d) (w 0x2ec61df855b1762 0xdea600c88d0e4d 0xd4c5e1437b8a76 0x9d44a84bc38d8e)) (q (w 0x15f456e49518e4e 0x143c12b85ca98bb 0x165456e8a6b17c2 0x14c429c853d0b0a) (w 0x31743cb45cb8b6a 0x12445ef82510816 0x15bc1a985cb0182 0x25441f38b2f0d8e)))))) (q (q (q (q (q (w 0x1bc43ca89ad0fe6 0x119c5d845cb8e1a 0x12a423b8ab292a3 0xd4c2874ab3848e) (w 0xee41e3897b09c6 0x2a36546879698bb 0x25345358c5d1565 0x12a4363855b0472)) (q (w 0x104c27986c717ee 0x31762ad83829567 0x15ec1458837041d 0x3004107ca7d0d8e) (w 0xa2e38680c112de 0x15ec54d8c551105 0x1d7434b4c0189be 0xfa43fa4c559606))) (q (q (w 0x31961df86ff18c7 0x31945d88c630f55 0x318e4d68b07077e 0x304c632c3e915c5) (w 0x16ae2d58c6313ba 0x2c1c3d289511369 0x318e1df85f892a3 0x277437f8b071761)) (q (w 0x16ac4a88c630f56 0x2ec22d5c9ad095e 0x1f8c37f87ab13ba 0x16ac4d68b07077e) (w 0x25462aa8bb08b57 0xee44bd87610681 0x1b1c12287f9102e 0x302c3cb49dd94fa)))) (q (q (q (w 0x1064290840d0d7a 0x1b1c2ad8383057e 0x1c9c1038c0b8a92 0x1b1c52984e11536) (w 0x2392631c7e30922 0x5e40338797081a 0x1f5c462897b067a 0x318c29a853f06e2)) (q (w 0x29f42a487e30922 0x294c44484e1047a 0x1e6c34b40678d8e 0x5cc2388b030f2e) (w 0x25ec1a9850f0a12 0x1c9c03383b90b62 0x1b1c44484e11536 0x19e1038a5314fa))) (q (q (w 0xafc05c890911f9 0x239620684190836 0xcf447289430f2d 0x12442a48c111106) (w 0x137c1a9855b1016 0x25ec3ca8b2f14a6 0x19c53e8a470772 0x2cbc37889dd0e7e)) (q (w 0x1b1c47c40678f2a 0x13cc1228bf691cb 0x2e0a47cc4130d8e 0xd64329490987e2) (w 0xd660c181950a1e 0x277635486db0dfd 0x156c36d85f918a5 0x65443a4a47877e))))) (q (q (q (q (w 0x291c3a6865f0d4a 0x14d429d8321042e 0x12b43ef80a10122 0x2c1c1df880d0f8e) (w 0x1d9a4eec9dd10eb 0x1cd44fd8b838052 0x14ec2a18321148e 0x20343e387df0a6a)) (q (w 0x2e0c3e34bf7877e 0x24ca5c1c1bf13f6 0x24ce1df8b090a86 0x2882608c9790e4d) (w 0xafc45887971026 0x15243ef837d0922 0x4f409a81ab0f2a 0x1f7e23e8c08827b))) (q (q (w 0x4f4458c94d17fd 0x1f7a09ec55b0d8e 0xf1c1dc897b0356 0xbcc2ea851097ff) (w 0x2f9423e8353121e 0x1b1c2ad8bff129a 0x6ac1e383b912f6 0x10341b889b097cb)) (q (w 0xdb4581879712f6 0x156c35e8697051a 0x124453e85490d8e 0x26c60da82030fc6) (w 0x83407281791725 0x204c1b68ac91682 0x16442db896f0d8e 0x83c39389b10ab6)))) (q (q (q (w 0x25bc39f87950e1a 0x1a9e353881282f3 0x302c1b887df12f5 0x1c9c0d081fd0d4e) (w 0x12440bc820b13ce 0x1e54363896f0fc6 0x142a0bcca7d0e7e 0x2e440a184b108fa)) (q (w 0x1a5c4848b03050a 0x137c36381b50d7a 0x2902142c2030f42 0x1b1c2ad820f1802) (w 0xb741a982f2841f 0x1f7e22a88130d4f 0x1c3410782850e4d 0x2e9a142c7a10e7e))) (q (q (w 0x25ec14288cb0342 0x29f436381790772 0xf1c4bd41798f42 0xa0457342858772) (w 0x1d343ae86a49363 0x2ada520c0910db6 0x2dcc12983710422 0x26453e881112de)) (q (w 0x2ade1df855b0e36 0x4041724a419482 0x39436d873517da 0x11f44c18ac910ca) (w 0x4061df8a4106c2 0x13844fb83711019 0x68423e8ba50152 0x2a61df89d913ce))))))) (q (q (q (q (q (q (w 0x21960488b2507e9 0xefc3fa833d1305 0x2e6c29a880893ef 0x25bc17e827b011e) (w 0x1644363855b12e2 0xaaa520c73f0f42 0x311a592ca0b181e 0x1f8c25a897b0592)) (q (w 0x2bf25a0c7a1050a 0x8045a083410a6a 0x80639f87a10d8e 0x13ac2e983430301) (w 0x26c21a1c94d054a 0xb8c22949b189d6 0xa2a085c4e90216 0x16dc10b870d0aaa))) (q (q (w 0x1d0a145c55b0b22 0x13c428744e98146 0xc2e18582ba89e3 0x279a2aac3eb1795) (w 0x6e44de49d993b2 0xc542488a0b042e 0x3045ae88330836 0x279e2a6838d081a)) (q (w 0x300a5a0c0670e19 0x1e925c8cb031212 0x19ea5c9c3f107de 0x85c11385b70796) (w 0x1bd62ad86f5137a 0x85c1138a3b0b6d 0x28ee2ad8689137a 0xa345cf8c451369)))) (q (q (q (w 0x28ec5ea83f107de 0x1bd4571836d189a 0x29f42c885bf0ab6 0x1a645c98ae2851b) (w 0x6d435e828d0f46 0x28ca146ca7d0b22 0x2d344bf46f590b6 0x16415b485b837e)) (q (w 0x28ce564837d00ba 0x279a51dcac913f5 0x2d044f3c79717d2 0x1bc4363855b1792) (w 0xa62571cb2f0f2a 0x24246034b9384ae 0x1892484c5911606 0x45e2a48251022e))) (q (q (w 0x243a312c3cb1465 0x1e5c0c1890f88e2 0x2c0e1318be7053a 0x2fec1428bc30b95) (w 0x1bc42ad88e50e1a 0x1e843ca8549165e 0x1c322e5c38f15c6 0x172c5f481ff132e)) (q (w 0x1c9a2e5c38f0de2 0x19dc10782271886 0x2d0414583cb050a 0x1cfc3ca86f100ce) (w 0x2c0c162897a80cf 0x2034393837d06e2 0x2fec564870d13f6 0x1a5a107c7950de2))))) (q (q (q (q (w 0x6544bf8653011a 0x1ed2145c961044e 0xa2c386885b90b6 0xa1433b8b030e4e) (w 0x1bc42ad820f0796 0x152459780670f42 0x172c39f84510f2a 0x23e45594067871e)) (q (w 0x1a5a107c38f00ce 0x1c9c10b89091326 0x3152145c6c71802 0xa2c3868157151a) (w 0x202c1428c010e4e 0x12a4279855b1752 0x1cfc37886c700ce 0x3172145c38f041e))) (q (q (w 0x19c46b853b0592 0x138c1ac829e8b97 0xd6419d87b891af 0x19dc4b087b98306) (w 0x1cfc37884a90e1a 0x239446b888891cb 0x85c2e583cb050a 0x1bc436380670952)) (q (w 0xe3c107873f08a2 0x89c3dc829e8b97 0x1c9a3dcc6770952 0x1a5c14e826300c6) (w 0x50c2718359125e 0x1c340ef80dd01b2 0x16141e582850f72 0x20ac33185170a7a)))) (q (q (q (w 0x114414587a10b96 0x1b1c378820f0e7e 0x156c03384a9071e 0x47c07c811880c7) (w 0x219c262811680cf 0x83e2ad89be81f3 0x13fa145ca7b03b5 0x138e1a683598332)) (q (w 0xdee2ad837b0b6d 0x1c322e5c10b0029 0x1b1c1228aa513ce 0x11444ef47b98de2) (w 0x1e543dc873f11af 0x1e7460c86f10ab6 0x1ee610b8063071e 0x8042288197138d))) (q (q (w 0x1e7437887a10f72 0x1e5a3dcc063071e 0x1f645d688ef01ae 0x6d40db84970e4e) (w 0x23a418a81b30a3e 0x1e643ab8765137a 0x2ae20dbc1610d8e 0x219c24885b30a76)) (q (w 0x37c61848e58ab6 0x24c34b48f99592 0x66404f86528127 0x23e43cb88e51213) (w 0x15345f481b70f2a 0x1b1c4a682450e1a 0x1e7410b87b9048e 0xe3c37880631832)))))) (q (q (q (q (q (w 0x15407885f4937f 0x2ec59d811900a6 0x13f418882f70c5e 0x2ee2628867063e) (w 0x156c207846d15d9 0x1e5c48480ba85ef 0x16c419482f70beb 0x6dc3ca89bf050a)) (q (w 0x19dc386854d17d2 0x9241238245129a 0x1b1c3cc87570b3a 0xe3c3ce8c190de2) (w 0x6de3dc821700c6 0x6dc39f88d70de1 0xe3c031879d042e 0x1c9c0a08340836f))) (q (q (w 0x1cfc3cb8c2b0af2 0x23a4060822704a2 0x1a5a0a0c4910f2a 0x80217bc2571602) (w 0x1bc42a681411126 0x202c031879d1832 0x16dc1e58677050a 0x6dc2ad87a10b22)) (q (w 0x23cc39f4141871e 0x77a317c70d0b3a 0xa7412b83410a6e 0x4d40ac862f032e) (w 0x18c3ce86f1097a 0x16dc142880b0646 0x1c340db855b0b22 0x1f1417b462f871e)))) (q (q (q (w 0x7406542f7852e 0x47430381190bfe 0x2b32065c4c901de 0x86c0658797103a) (w 0x2a6c39382f70456 0x1b1c3cc84fb0986 0x80425b81970b22 0x1bc40a0862f0826)) (q (w 0x1244031879d1832 0xf2c33b82851016 0x156c3d085910b6e 0x1cfa065c38f036e) (w 0x32c10381ff18b2 0x1e842c885b7050a 0x6dc1c786f10ab6 0x83c0ed870c8197))) (q (q (w 0x16dc248853b0a7a 0x6dc378855b0b72 0x18c1c78c190f2a 0x73424a80248283) (w 0xe3447489bd0eca 0x152408f85f7005a 0x2eec11840258182 0xc7c09041cd8cca)) (q (w 0x3ae262840d01d6 0xb740f9825711bd 0x14c429e80eb0f2e 0x1c9c0e684910b6a) (w 0xb40128c61043e 0x156c2fb811f01ce 0x15a42a487990eae 0x1cfc48480c10652))))) (q (q (q (q (w 0x156c62b81da81d7 0xf1c14280eb0e1a 0x306437887950282 0x32c0db80630f3a) (w 0x24c32940eb871e 0x2394477819907ce 0x12dc2c288f90f2e 0x1bc42ad85b90b6e)) (q (w 0x6dc031838f0f3a 0xb7417840938196 0x17d40a0c2c908da 0x72c04982850652) (w 0x1bc43cc87570b3a 0x18c1c7879d1832 0x23f20e6c4130196 0x14f42a185b5085a))) (q (q (w 0x1c342ad81db03ae 0x1cfc0db80eb039a 0x24c3ca40eb871e 0x1244386853b041e) (w 0xf2c57b8385051e 0x1bc439f80eb0cee 0x24e031838f1832 0x89c33b83cb18bd)) (q (w 0x65c0db855b004a 0x3064378879d0126 0x1d8a075c063071e 0x1e54075870d036e) (w 0x98c14e41cd871e 0x1bc43ce8201832e 0x12f40ac88ae841f 0x161449787b48437)))) (q (q (q (w 0x83c393821b0b6a 0x3ac38681cd078e 0x32c0db855b0f2a 0x3ae1c780630126) (w 0x1e5c47c81410509 0x32c24884b710ce 0x1bc43ce8093032e 0x18c1c781cb01d6)) (q (w 0x50405d8796839b 0x7342dc82850652 0x30643cc87570b3a 0x24c0cb80cb036e) (w 0xe3c37880630f3a 0x2dd20a0c0eb0826 0x50438684130402 0x1e7404980cb036e))) (q (q (w 0x3ac1c786f100c6 0x16e40e6870c8127 0x24c33b83cb070a 0x1cfa049c1b7071e) (w 0x81c0ff870d132e 0xe3c378809317d2 0x26f40dc87648127 0xb543f640cb8182)) (q (w 0x21343d940eb898e 0x2b2407e89aa8283 0x1a2c34389d908fa 0x6e636c8a32836f) (w 0x2b240e6c95f06f9 0x86e36c8731041f 0x1ad434786250cd9 0x89c02a89468457)))))))))) (q (q (q (q (q (w 0xb2423d82f480ab 0xe160298946851f 0x224225bc3551661 0x11ec43d44c78a7e) (w 0xb2460e82f08beb 0x30c40588c351242 0x2941708b148bff 0x4b40bb819f089a)) (q (w 0x93c46580ff029a 0x1d0c22c8740829b 0x54263880882ef 0x311c178833705ca) (w 0x67e164855b051e 0x2fba127c00f0575 0x1d02263c81904f2 0x1d02317c74908c6))) (q (q (w 0x28c41d86e71762 0x1d8e4d68b071502 0x1bc439389870e19 0x1d8c03147b38f2e) (w 0x29b2031c38f1502 0x3bc048868f04ea 0x1b9c38e874310ea 0x199c4dc86888f73)) (q (w 0x1af434c48098dc6 0x21d62f28bb1036a 0x21d4388879b0d15 0x2544380479b9012) (w 0x20262f286e50e52 0x202404c80910f35 0x304c1c789ad0f66 0x2f9c616479b88a2)))) (q (q (q (w 0x1e5c04986f10e4e 0xe3c0498a81071e 0x2c1c05187b88f67 0x17941df87f507a2) (w 0x18e60980630f66 0x17945838a9513b9 0x25fc34647b98526 0x12b410b87b917ee)) (q (w 0x1e6c2f28b070122 0x22d2031c7b300c6 0x156c25484070a76 0x18e3d98063077e) (w 0x17cc13384d10b85 0x1294582862b0b0a 0x89c10c82250cee 0x94418a80cb042e))) (q (q (w 0x3044198b5d17be 0x13cc1c6859d081a 0x15a42a6838f0f32 0x86459987948433) (w 0x114461686f10e1a 0x8661c780931502 0x1d9c41783fd1521 0x864203c1bf0ab6)) (q (w 0xe3c3cb8093182a 0x16ac3fb406380c6 0x254432a42198dfe 0x1d8a252c5e50c92) (w 0x24cc031838f1826 0x12b60318361110a 0x17941df855b0431 0x30f45db42198dc6))))) (q (q (q (q (w 0x1b8c10c8b070122 0xefc2f2838f0ab6 0x65430e829e8433 0x8642f280a1094a) (w 0x156c61b4219960e 0x24cc10c44a5877e 0xd844428c13095a 0x2d7c158406380c6)) (q (w 0xefc2ed8afa8433 0x2f5c5198688895b 0x1bec35484ad0dfe 0x1bc405186e7077e) (w 0xbb22d5c063071e 0x187615d8b3f006e 0xb2445a8921188e 0xefc3548ac90b56))) (q (q (w 0x1c9a2d5c38f0de2 0x2fa40ff870d080e 0x12410480ca8f37 0x125450e82b10e1a) (w 0x274447a831f092e 0x2ad426280f90d66 0x1e743cc838d0e7e 0xe3c049879b16ba)) (q (w 0x16ac0318c170ad2 0x310421582508f67 0x1e542a4855b0182 0x742f786348f73) (w 0xafc0de81191442 0x3bc08e80f30272 0x1c9c4e8837d06d6 0x1ee43868407101a)))) (q (w 0x3ac5ae840d0eae 0x15a460b85490f36 0x16fc2d5879d032e 0x1ecc14985eb0b22) (w 0x24c031838f0f2a 0xc6b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,144294180105450492389471091393669242175492),(2,56631627399206),(3,1823994134176776196),(7,119860593524869),(8,1008923427472842921),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,2292169807269397065988198061441065),(19,15099961385),(29,1148557009173881015),(33,5476443726140886604736308961148934),(34,8781650092015765151889),(36,572022031244574779),(38,134154714357915),(39,631419546256333135290557579426),(42,292764215905853445),(49,9335137995265362165847),(50,35062870429279082273718317),(51,5963285945831437142467741565132836),(53,9408830389920510238877),(62,423364206113579034),(73,9445872499604613038167),(83,5192923322689463487415883728756756),(84,42540427911502140677686516416653836414),(85,4612194982366664163364),(86,76171182117838039377281157),(87,77078356160951919358484642),(93,778600532898859799130115666187559181900747283186640560157),(100,1008928926910234782),(101,2109620688057955758159227802427398),(107,1040435979809603759),(111,810742502202318980),(112,1026915284316102788),(113,1026919682362613892),(114,1026919682631049348),(117,35667481111223211886567503),(121,4169432591651031146543),(122,17614360195764928077432756408097587204),(123,262460819745340580137078677510),(124,4685981960860659916841),(126,1085495065290547335),(128,23386847569632150088820496018018386401466036240471),(133,9076838540037728886919),(135,819750800968704134),(136,1035923583082487942),(137,1035927981732978822),(139,4058770141607484596265),(142,463901001410486280),(144,157909795706376601273423300837851877720100),(145,16912449633),(152,134154580041892),(153,1769972931565568044),(155,864796144030818462),(156,292188911736049735178127859750),(157,76775645027646452603887779),(158,42540427911503047777942664998724903008),(159,105009199374389),(160,131948576514089),(161,102266259734690),(164,4280113054993776877613),(165,498194489141433155398324351000794326597688),(166,5132024103725832217168350381678754),(171,626471413245770012427306827944),(177,292185285143143903719556841519),(181,292764765124894749),(187,1035953271506542656),(188,348491185451032967396647962663733271724119),(191,1108016912255041711),(194,14905446628855839596585),(207,9335097462869789941929),(216,311994441502579288907440308268),(219,5192923329040604189483075230924830),(220,1080984871143465072),(222,391843957598109715),(227,75566940623001156706558099),(230,990909028292116612),(234,122602056810576),(235,12617949348),(240,572025878461734974),(242,34088619008038),(246,531455546046717990),(256,4685981937218005426217),(261,9335061408231026139232),(263,120960574742690),(266,9224227824150620070042),(268,11601985140022611025475217706398609060122295869479),(269,1080984871143079990),(272,4612208468423514431524),(277,9335011873575074512924),(280,262463237855265752723526688774),(285,815247201072857245),(287,77078356138405333248000157),(293,18777495628450219571323019452924370975),(295,65894242622850079749456006),(296,4280131070491999150116),(310,4686004451917607395366),(311,572022030170808351),(313,38387748456597691010768937),(317,1148524020670759074),(322,9335061429123894853728),(323,9445881516150992003248),(325,1098995420221636789),(326,23386869886713062287989051611111001000675182567477),(327,125908377272489),(333,508942496182009873),(340,117111948624005),(342,67),(344,17614360255194815450199064448174727207),(345,9335137994716412084412),(346,108314177609890),(347,887298196832829572),(348,896305396087570564),(349,950348591616016516),(350,124804368744580),(353,1459212463857246212),(364,1468220762757849094),(365,1468229558850871302),(370,126457663250566),(379,348491517697174776152095050808954609655856),(381,923326993851793540),(383,311994743918519647700338982956),(384,932334193106534532),(386,74357424264358147099312296),(387,986377388634980484),(388,1112514466581749928),(389,65894242622850078675615876),(391,37783433390990833404936269),(396,15570936006),(399,69826371084375),(402,130302598054029),(403,12885598272),(405,1468229559052197894),(406,38387896309805347112812623),(416,9445881522749001294014),(417,5192928284427059084441700309188770),(428,4169450606598088368145),(435,572008833481105439),(438,1148557009375518910),(445,9445872497405590012092),(446,14765695172),(450,270246217769000979),(458,4612109407376003186714),(468,563013732344225877),(486,5192923329947888899567644306800796),(490,139648580722783),(491,17047142519),(510,134152566751405),(511,11274756136),(513,1491011),(515,9482765981702705029288),(520,15436906723),(527,572017629976789047),(529,4353927053985890770982),(533,9335178535359059173437),(537,631406548532830796058300022946),(540,1071984270166614182),(547,131404995559591),(550,1071984270166769830),(552,11274821689),(559,34155954685620428516671524),(580,4685981937218005229585),(581,4353900032388126728239),(582,292764765796040735),(583,531460494318821429),(593,13429734148748914294828),(594,1139543211977121997),(595,13429788191944442740780),(598,9408979020254294057173),(603,127558852665489),(605,12215107717),(606,1080994217999302828),(607,1135039063399170220),(608,1135037413527748780),(611,8560329687830308921510),(613,11601985148190550966955947994867929396000946683935),(614,2576145827664243249198766473297964),(615,314470321470415540720478142508),(617,13503521126143398363185),(618,13503584177088541343790),(619,13503584176538181550126),(625,4169450606599229218833),(627,77077581330114941900103842),(628,126458937524288),(630,633902378470275652120437309614),(631,1144046262788145329),(632,5192925804921273132636621099106478),(642,77078356160951919358419106),(651,9445872508951536042172),(652,69826371108926),(653,9076622334264896897075),(677,563009332753956893),(682,1148557008704381135),(683,3136239257296285614109),(705,9076843046387410321543),(711,1148550411634647238),(717,74357940935341590908985522),(720,435805977069174057864576540722),(725,76473044552258288213483560),(732,1153060608667254972),(734,1031430429688086685),(738,2576168108166656024956687278940204),(739,572008834085093431),(740,77078097884015240020369570),(741,74357461319995124302078087),(745,1153061708313116862),(746,1144045712428294318),(759,1787965337157812228),(760,1153027620096827559),(761,1751958533056086060),(762,1031448573777354916),(763,34155880898646882927321126),(764,1148550411231920335),(765,3318031),(766,14315123789751604518916),(767,1044962122512638121),(768,3252519),(769,14352044320389790793794),(770,14499618272979467206722),(771,1783483730447679532),(772,1819512527466643500),(773,1842030525603495980),(774,1747442840008957956),(775,1736897),(778,12064648055249806393410),(779,3318087),(781,14942340130748496445506),(782,68010121084106312829255812),(783,14610298737421724516418),(784,3318097),(785,19608465858292478390265315173784240169),(786,1139527814586032285),(788,756685010740740136),(790,1026900988382969956),(791,1080989267780247616),(794,5132019151058980742473020294881367),(797,954843394345042004),(798,864771401797632064),(799,1134987379439861884),(800,15099723792),(802,9408979020804250853545),(805,8855301925678172479529),(806,292763115588919313),(812,77682892875752679092789438),(817,9445872508951535780027),(818,32644834507256671550906388),(823,117111210303650),(824,1143994578694602878),(830,6161743979463638966325),(834,9335178524913699397813),(840,1148557009375502556),(847,64874877460518),(851,132506722296015),(853,1139536611954204834),(855,4685981958111746252841),(857,572019281996062790),(859,1080944183911415920),(861,80273342496854),(862,3210026233591258038303),(864,3984965149812410720297),(866,1148555906575147164),(868,59380540940324),(870,77078319244940828349309135),(872,572025878662783005),(874,819735405523927094),(875,15301640289),(877,9408979020803848446114),(879,77380587620358628872519861),(885,1035908187637710950),(890,122105418783585388506456093),(892,4685864843627693793311),(899,810728206269186100),(906,35737819324447),(911,4686004450268272803871),(912,1008886589873487968),(919,17614319690372888063741565640026431525),(923,4685765759487887794205),(924,77078356138423475190014114),(931,56628540252201),(935,797172872333721656),(936,9408924972109419520162),(938,105565398270016),(940,4645199220934945468666830402265138),(941,125906363785380),(942,391848905400557599),(943,1148557009039925461),(944,16577429685),(945,42041723991981112383765513513156214848),(946,31435797858561011640344617),(947,117110136520868),(948,1139534415078375558),(949,527417167196472924055941169220),(950,1134992872366907445),(952,157908631861047200754963323570142096556038),(958,4612235521360380043309),(966,563013732343971899),(973,636377653015876790701378707497),(978,1026940575633997924),(985,5132019149849648860241111250821184),(986,123157584019486),(990,1139543212245655728),(994,292766964886462495),(995,139103322153156),(996,15033958464),(997,15033876534),(998,1835220),(999,15033172053),(1000,1835093),(1001,572025877991710751),(1002,572025878662799391),(1003,1153061708313116883),(1004,2576128491667288936085707345477676),(1005,4686004471159463542839),(1006,1080943079768596521),(1007,8892357587402239058016),(1008,563013732344012859),(1009,9445881522748330311893),(1010,572025879938170940),(1011,116557091602462),(1012,134154714497157),(1013,16846069893),(1014,4353927054535982620742),(1015,9408979022452780179644),(1016,13540387581146570522690),(1017,12952797214),(1018,1153054010859307228),(1019,9408979022454189686972),(1020,1148557007965921461),(1021,9408979012007419617453),(1022,633902378027486230457500319903),(1023,508967237945262128),(1024,1049444273005002792),(1025,9003074083391570215081),(1026,30240126828564),(1027,572025880072536158),(1029,9445881522748867313852),(1030,120960574963893),(1031,8892402622299001897102),(1032,9408979022453115945148),(1033,1035953273654026336),(1034,69827377872958),(1035,77078356138407532808282274),(1036,1044941228905668774),(1037,14765695181),(1038,105007722987568),(1039,139104663273524),(1040,69827176415294),(1041,572019281995890736),(1042,262470492037476332793191841836),(1043,134153036538003),(1044,9445818439365111021737),(1045,9445872513900143747260),(1046,9445872513900344999997),(1047,1157564206750924981),(1048,127558718496976),(1049,463926291520200745),(1050,139102516822173),(1051,1148522920622260386),(1052,123707138244660),(1053,98962489475124),(1054,123709285892160),(1055,116554675683392),(1056,15100198976),(1057,6443155520),(1058,4280113056093489889316),(1059,10536878144),(1060,10536878110),(1061,15570641059),(1062,62129588150313),(1063,572022030171070526),(1064,77380587593335931865440464),(1065,522474188402360356),(1066,572019281996005438),(1067,815220259614924892),(1068,9445872513899069612189),(1069,604182445769487545720237465656),(1070,77380144857964063808397509),(1071,38387748713329811161628742),(1072,563012082607079492),(1073,8859074590),(1074,76775792570069449325584590),(1075,572019282331623472),(1076,132504104542374),(1077,139646836129846),(1078,4612235521360111509533),(1079,14295867549),(1080,97311141625912),(1081,9076843046387410346119),(1083,4685765759488022167590),(1084,508942496047759377),(1085,1044961022799683748),(1086,2271904730338006202848682145497134),(1087,6087893949474945703974),(1088,571992890562445343),(1089,9445881522749001547998),(1091,623995533130310267332200071364),(1092,1139514621721690274),(1093,4612235521360111607837),(1094,4279914871868275204132),(1095,309520072839564499570345345060),(1096,9335151507164830122189),(1097,508942495577874461),(1098,4353724369459785146406),(1099,69827377856604),(1100,4686022498754260033567),(1101,8855464076159572877366),(1102,633898146676441616215547707565),(1103,9445818464106941382829),(1104,391847256200241205),(1105,508942496181977129),(1106,633901471333153050184327495884),(1107,1148555905367113890),(1108,4612235521361185349677),(1109,633901471333153050184327233708),(1110,4612235521359776161861),(1111,1098981675453816996),(1112,633901773675301922483341738146),(1113,309520072839564499570345607236),(1114,125908847075538),(1115,463901551636135974),(1116,38387896309805347112812591),(1117,127557644632197),(1118,9445881518350417797303),(1119,77078245480485829578571935),(1120,9408947493956786569375),(1121,3210026233591257939999),(1122,9445881522749001547966),(1123,8560320698775009263749),(1124,14228652096),(1125,1139510223205376162),(1126,563017031214735452),(1127,563013731270230067),(1128,4612068857384821760029),(1129,125908847075461),(1130,9408947493956987871391),(1132,292766964886347793),(1133,7084252354570109820981),(1134,869298644079460514),(1136,76171329511625752231428252),(1137,14765695045),(1139,572025877991792671),(1141,132506520920277),(1142,9445818464106941358256),(1143,572024230469492830),(1144,633901773896676373163666931885),(1146,4353927054535982620710),(1147,4686036008453026578461),(1149,105565330546729),(1150,117112082825397),(1151,563007134804615245),(1152,631425591586592153365460287678),(1153,563017031214735420),(1154,4612194982366663966756),(1155,14294949957),(1156,8265010601878811451433),(1157,69827377725500),(1158,121504558719036),(1159,1153054011261837488),(1160,7342335623273948921894),(1161,69827377741886),(1162,1148524020133937318),(1163,74357498236005667501957255),(1164,1148557007496159389),(1165,8855473099851636269140),(1166,572025879736934494),(1167,14228570166),(1168,15369674899),(1169,124807187701924),(1170,15235195044),(1171,77380661420849018577494191),(1172,1085495069048594558),(1173,131956697014313),(1174,16913170556),(1175,572024228724351007),(1176,42540468498609103542788855944636022918),(1178,9298023808193663434908),(1179,125906363785349),(1180,77380661434328480908484770),(1181,125906229469331),(1182,9445881522744773197999),(1183,463926292258414633),(1184,495452590638030889),(1185,132506654998726),(1186,132506655137990),(1187,32989040254996),(1188,14228414551),(1189,16376045731),(1190,1139516821281816738),(1191,9445881518900173586611),(1193,132506655137927),(1194,9297978754048064987190),(1195,633902378027445676620377243712),(1196,126459138875433),(1197,15099740176),(1198,132506520920197),(1199,108314177585284),(1200,35737685065757),(1201,37783101282014371540017193),(1202,4353724366161250238495),(1203,8560329705973257527462),(1204,8560329705973257527465),(1205,77380144857964065217847501),(1206,1148541615004549255),(1207,9445881522747256512685),(1208,633901773896676373164203933900),(1209,1153060608935633053),(1210,9445872508401713160405),(1211,8855301951524280041616),(1212,572004985123282975),(1213,1008926177124515936),(1214,77380587593330981445533858),(1215,571992890830946335),(1216,571992890360979485),(1217,132506252263593),(1218,15302557813),(1219,463901551636160553),(1220,122407650373614628820762655),(1221,8855473082259450224692),(1222,1144014365272825887),(1223,594266229335711037870634868767),(1224,508942496181977105),(1225,35738154885151),(1226,127555631071364),(1228,1098978926540431493),(1229,1139511323186765957),(1230,1080989267109158966),(1231,1135039062794535017),(1232,1080989269122424916),(1233,131956832239721),(1234,810733703222796349),(1235,16913301621),(1236,3726494533608875991045),(1237,8117526758669507674244),(1239,42540427933790804778730348264128422098),(1240,9445881507353221144751),(1241,37783101295547711215902773),(1242,981897982156013608),(1243,100617394618420),(1244,2398328961401501245469),(1245,9408979023553500029150),(1246,3726512549656854413353),(1248,4538353938684021481513),(1249,4353895502947090341929),(1250,806209208646565943),(1251,103908211359792),(1252,4612172464368527310884),(1253,6087948019062310453316),(1254,1080994217999302821),(1255,1080994217999442085),(1257,9445881522749001416894),(1258,77078356151936474907369655),(1259,134153036587189),(1261,4169459613798752714829),(1263,508942496047759401),(1264,959367338091946117),(1265,4169459613798484017169),(1266,1080994217999442092),(1268,1157565308946219104),(1269,1085498916936999081),(1270,35667149065325183895003177),(1271,114363102429319),(1272,77380661434362020106969276),(1273,981897982156210240),(1274,4353683833214512472071),(1275,77380587593328783764611241),(1276,9408979023552426025150),(1277,8412674664949647474820),(1278,1026913079789002789),(1279,138546250604604),(1280,572025879736918076),(1281,68727262240860),(1282,563013731270221853),(1283,117112082702469),(1284,572024230804594735),(1285,9408979022453853921468),(1286,5192893616968061177324143782051902),(1287,134153036554421),(1288,522476387627212836),(1289,77077913330981370322133154),(1290,35665377961693286708404262),(1291,262474421489161483201370275844),(1292,9335137998565105508516),(1293,1491063),(1294,139101174423733),(1295,77380661380308928101482672),(1296,4280131071041889673284),(1297,4280113054993441464356),(1298,134702322122836),(1299,103908211408952),(1300,572025876515348536),(1301,4612172464368527114300),(1302,1098986623591686278),(1303,562985691509096479),(1304,76473450488747290592059524),(1305,120960574570655),(1306,35667370430758766609096745),(1307,3726494533608876089364),(1308,6087948021261535060036),(1309,8412706206639847809192),(1310,76171329655755785862004892),(1311,9408979023553701355727),(1312,42540427909027167699371904444429762624),(1313,20771682440423528494610438377968091180),(1314,17047535735),(1315,631425893818114620363214856396),(1316,277332120402588641210264829996),(1317,3726535067654991265837),(1318,9408947495606859612326),(1319,8892375605650314944687),(1320,77078245444448234050519202),(1321,1148557009375109293),(1322,119860593524822),(1323,1098999269653184693),(1324,9408947493957323702462),(1325,132506654990502),(1326,990909030104334517),(1327,119860593524821),(1328,2576128490155799620174094575067180),(1329,633902378211985201893505482950),(1330,9076883579334148350118),(1331,572024230267830327),(1332,3837386691973973729321),(1333,1085473625552068770),(1335,4161200181),(1336,138005085331620),(1337,64875347238965),(1338,563013732344234075),(1339,6198840164781950550116),(1340,8818075149170713075750),(1342,9445881522748665798861),(1343,6442696732),(1344,1157564208629153856),(1345,1468220762757849127),(1346,4353895502947090317319),(1347,4353900032388126875727),(1348,9076653868811560542377),(1349,9408947495606859612358),(1351,563017030878896181),(1352,959375034069352613),(1353,14228455464),(1355,126458804101254),(1356,4612194982366663966780),(1358,9408924972108614082722),(1359,11275083816),(1360,8744279165676485886020),(1361,131956697530473),(1362,9408979015304142626978),(1363,4169450606599229276177),(1364,35667370430758769628995631),(1365,42540468506036442949183450366516584606),(1366,309519165997544756919495245870),(1367,117110606307506),(1368,73753367372096930460377261),(1370,1157564200911634496),(1371,42540427911502140677686522464705691700),(1373,1035925232349929606),(1374,9445872506202488479932),(1375,134155184283795),(1376,4280153591239049781284),(1377,37783101295547713161920529),(1378,117110941851817),(1379,9445881516150320775343),(1380,14765695109),(1381,62129655554115),(1382,9445881521099197178046),(1383,279808000370424893023302664236),(1384,1153061706366836926),(1385,125906363785385),(1386,562985691240456221),(1387,127004935766180),(1388,562985691710423093),(1389,981901280825409620),(1390,1108018014988288207),(1391,1148545463832297679),(1392,125906699329705),(1394,135252682399907),(1395,9445881514501254799550),(1396,9445881516150522241214),(1397,35061247097784547854753812),(1398,604186074354943536044875022504),(1399,382841706145816605),(1400,119859720708242),(1401,70126147096801536703266948),(1402,8449568142647947591740),(1404,77078097838972647616594086),(1405,77380661434356521475211477),(1406,15369674962),(1407,9445881514501254660255),(1411,15100870713),(1412,139103322153170),(1413,292768064397975569),(1414,123709353992388),(1415,1080994217999245484),(1416,9335137996365948010660),(1417,4611978785392207241236),(1419,132506722099396),(1420,1044962121103302852),(1421,15369732309),(1422,77380144857966262831538351),(1423,292764215905869853),(1424,1144038015377293518),(1425,572022028224618549),(1426,348491518001460447786950100708784078291113),(1427,69827377872990),(1428,4169459613797343305769),(1429,279807395833728110513388732462),(1430,15436726471),(1431,1026943871617933408),(1432,127558852673743),(1434,132506722246852),(1435,1108020211259728038),(1436,1040435979809603750),(1437,2066274051777483743252),(1438,4685936901221731721257),(1439,123709689569415),(1441,1044961571347480710),(1442,959366238378991749),(1443,74356059200793093166407842),(1444,9445881521099398504638),(1445,990909028292141218),(1446,134152566751293),(1447,572025879938302012),(1448,562985691710423069),(1449,9482765981702570795172),(1450,68727664771132),(1451,9445881521098123124919),(1452,4353710857011702718502),(1453,277331515939669825596911108140),(1454,463926292795170823),(1455,572022031244599355),(1456,4169256928723025199145),(1457,563013732344258651),(1458,4612194960923569881133),(1459,138549136490620),(1460,1134987379305578550),(1461,631425893596686128687860695199),(1462,9003096605238333579460),(1463,4169450606598088564777),(1464,12952797212),(1465,981897982156111924),(1466,8264988121264338763830),(1467,14905446628856175190060),(1468,123155973406736),(1469,1135026966690889852),(1470,1035947774888738918),(1471,1157565304919687264),(1472,132506252247209),(1473,76472970819349933284827304),(1474,631425893485965129097560735903),(1475,563009333223759925),(1476,37783211921946417150992420),(1477,5192928284126082183797983338430668),(1478,6198808639032118452264),(1479,851216067459473439),(1480,77380661380295180246335647),(1481,105007723020344),(1482,15100018716),(1483,1031427681043259561),(1484,77380661420849021262028934),(1485,633902378470275643323538981022),(1486,8818075149170713075782),(1488,105015239254072),(1489,633901773896676373164203933905),(1493,1144040764491153513),(1494,869299743725289634),(1495,508942495577776145),(1497,8744499848655498158178),(1498,8265010639264086229046),(1500,38387896309778955612127279),(1501,4685981960860726591535),(1502,9372031488361724780718),(1503,74357830281905344559308966),(1504,132502896582820),(1506,9335178533710396661980),(1507,172884213794315999365151217887529065201710),(1510,127558785466502),(1511,752166012715458610),(1512,69823350890549),(1513,9445818463007429730480),(1515,4685981958110806810655),(1516,105563787657280),(1517,77380587633854580723564701),(1518,9076843046387410657446),(1520,5192905994554511962466671706652840),(1521,1044961022799421573),(1522,5192923329040751799488653531881568),(1523,572013781887410217),(1524,11274756149),(1525,139099496538217),(1528,1080989269927731296),(1529,1071984270166843558),(1530,572019281996046430),(1532,1153060608063275196),(1534,9445872508951737245872),(1538,127557308047429),(1540,9445818460806728515759),(1542,9408879922918536241297),(1544,67706561085271999133425695),(1547,131952670482535),(1548,1080987067146379360),(1549,1144040760464621673),(1551,126459139350633),(1552,1080989265364328476),(1553,9445872510601273245915),(1554,139103590686933),(1555,8043739796120914100288),(1556,139102516387987),(1557,9445881522746383933623),(1558,1157564208629399648),(1559,9335065932723455115348),(1560,127008962683044),(1561,860289795288826018),(1564,123160269267102),(1565,122406174444905658178387972),(1566,42540427918928266582788851458499911733),(1567,544757996422839463842226282537),(1568,4624944053268959855460650962059317),(1569,3726512549656988655657),(1571,139102919499972),(1572,531481384569970729),(1573,16980336853),(1575,9002970482455782809766),(1576,1144019320927789214),(1577,75566940622994009411387555),(1581,7268503610982702424105),(1584,172881056431513951615776305285054211588125),(1586,77380661420846272550281435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743904,get4 s2743904 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743904 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89c12883150195 0x1bd218ac0c11066 0x6f408c801d000e 0x1c9c077811d01e6) (w 0x19dc18a870d080e 0x1ecc0cb86350796 0x1e542a4840d16ba 0x1e643ab8c17071a)) (q (w 0x24c3cd80630f3a 0x2a1a18ac38f0b56 0x2ec27e83e317ea 0x1c3448484c50ad2) (w 0x167439f8ab50516 0xe3c3cc87570ab6 0x18d64b0870c8177 0x3bc2a1887f03bd))) (q (q (w 0x65c31a8b7511fa 0xf2c2d786770176 0xc5420982c91636 0x16ac60b855b0f36) (w 0xe3c031879d0126 0x1ae1b8806a8177 0x1c0a18ac0a30e91 0x2e0c02482090196)) (q (w 0x23d418f871d0562 0x12545ae86b30d5e 0x1d0426280f9092e 0x25d42f48ab50e8a) (w 0xe3c2b4838d062a 0x2ea024cb07182e 0x20ca07cc06312ea 0x1cc45c1871711c6)))) (q (q (q (w 0xefc3d387c117ce 0x2cfc17242098092 0x311c17a82f106a2 0x8622f4c833057e) (w 0x23d418f8497092a 0x1c6c4c588670d66 0x8660a081970ad2 0x18d63708a330d49)) (q (w 0x97447a831f0561 0x263431a84c50d66 0x12542dd8217052e 0xafc5108491092e) (w 0x101c40687c70a76 0x176c58383bf0ab6 0x5042f48219032e 0x18c60b85690a92))) (q (q (w 0x5062d580bb0bb6 0x2f9c1be895f0e51 0x5043d58ac90d96 0x12407c85db0412) (w 0x11fc05d83bf0b56 0x309405d404980c6 0xb7c5be40498092 0xdc41628b3f05e6)) (q (w 0x1b3c58487c70ed2 0x1243cb806308fe 0x2b2430e4063871e 0xdcc1648c470d9e) (w 0x1e5c03183bf116a 0x4f2024c38f0092 0xe3c39f8a8117ca 0x25e40e6872680c7))))) (q (q (q (q (w 0x290405dc08f0d2e 0x1cfc008870d0d8e 0x2ea07cc38f00c6 0x1c3407c8ab50d8e) (w 0x2b241c7873f0022 0x39c1a18b248177 0x6d40f481eb04ae 0x3e63638c2b0e4e)) (q (w 0x5a407b80c50241 0xc7c42a826f05ae 0xf9c4bc86b311ea 0x10342a48569098a) (w 0x4f407c87a0827b 0x1e543cc81150ad2 0x2a2207cc3290f3a 0x150c29a894d0542))) (q (q (w 0xc940ac802a8283 0x14ec0a085b5097a 0x16c39082cb0702 0x27c04b855b00c2) (w 0x3e40fc87270d8e 0x1c342ad808f0d2e 0xe3c14283c70022 0x5063f9873e81f3)) (q (w 0xca407c8ab5027a 0x18c3ce80bb050a 0x1e5439f80110e1a 0x4541c787991026) (w 0x219205dc2ad0092 0x1fd44c1833d0db6 0xefc2ad80a30d6a 0x12407cc38f1502)))) (q (q (q (w 0x2f6434742098176 0x15a4075813d0433 0x1d141df8ac9022a 0x28c3a687410e92) (w 0x150c15f876a827b 0x4f4381880d06fa 0x1d042568549081a 0xefc15680490146)) (q (w 0x2ee10489a30176 0x2f0414280d11355 0x68423e8c0901fa 0x83a07ec6c71196) (w 0x19bc17a413d8d8e 0x4f4104c28506a6 0x11f43868bd10e4e 0x1b1c149817901fa))) (q (q (w 0x272c5e040fd871e 0x1c3441788cb057e 0x10342a486c717a2 0x8220bcc38f185a) (w 0x5e4393813d0d8e 0xe3c3ca80fd08fa 0x1c5bb81e881fb 0x89c02a894700a6)) (q (w 0x6d44b98a4b0cee 0xa620bcc1fd0f32 0x2f6c33b8209844e 0xa265cd82570512) (w 0x107405c8b530ecd 0x5e2158c82f057e 0x7f41c781b5150a 0x66c5bc41798ad2)))))) (q (q (q (q (q (w 0x85c4c982f70d2e 0xa1425e84eb1016 0x1e742ad8afb078e 0x171a17bc13503fa) (w 0xbdc3d086b30712 0x1b1c0bc870d1196 0x1e540fe80fd0f3a 0x2a140034179871e)) (q (w 0x14c0f482f796ee 0x19dc1138055128e 0x292c35e86970c4a 0xe3c3638799036a) (w 0x1c3202ac56903fa 0x15240bc80550562 0x1561c78795081a 0x15ec625805f0511))) (q (q (w 0x1ed20bcc6c70b22 0x80c0bc87a117ae 0xa120bcc38f0f3a 0x734030805b0602) (w 0x2442144c6c713c2 0xd540f982ed01ce 0xa141c080a50a86 0x2b24165805f0796)) (q (w 0xac62ad80610e42 0x82433b83cb041d 0x15ec0e382b104ae 0x80c0bc85eb0b22) (w 0x15439382890e1a 0x204c3ca840d01fa 0xe3c2b4855b0d8e 0x2ec14984110092)))) (q (q (q (w 0x2443524055855a 0x5e6131826101fb 0x1f0405089910cbd 0x17944fb8100838f) (w 0x17944fb80a88513 0x1a1c05481008563 0xa4c131826113ee 0xac414440a98bca)) (q (w 0x260c17280130203 0xa262f2804913ee 0x6da158cc3d0531 0x2a414482b10df2) (w 0xe3c2ad85e50122 0x7f41df82930092 0x7f40bc81c6836f 0x1acc1c4885482f3))) (q (q (w 0x71c0dc86a0838f 0x6e613181fd0df2 0x76c32a82170535 0x1e9c40685430142) (w 0x98c5e881b90e1e 0x156c0db84ad02f2 0x6de02a83bf0176 0x164453e857b18a5)) (q (w 0x27dc08086b10dc2 0x260a0dcc5e50ab6 0x2192144c7f5152e 0x1fd44c1828905be) (w 0xa6e2f283bf0ab6 0x1240dc85bf0092 0x6dc02a80bb0526 0x1cd403087688373))))) (q (q (q (q (w 0x6dc02a84ad0dc2 0x51443342b18372 0xb5c595812101ee 0x1acc07588f5063e) (w 0x15a4398872d098a 0x732090c40d0a92 0x2b24090805f0d0e 0x45412e826704d2)) (q (w 0x71c10d4121877e 0x83a090c121077e 0xefc09087290d96 0x1240db81b90562) (w 0x2ee02a82ad0176 0x1fd414d896d0511 0x2ec4d185e5094a 0x1560248055077e))) (q (q (w 0x2ee1a9835d001d 0x154090c47b033d 0x19443340558092 0x1e5a032c193044a) (w 0x67e02a838f09d2 0x1243d881010959 0x154367838f0f2e 0x19ea0dbc19f0526)) (q (w 0x2f440cf41b98132 0x6e439b869a838f 0x80c0e3872b00be 0xe3c3cb81b7033e) (w 0x85c4bf41b980aa 0x1cac0ed869b03fa 0x20340e685430122 0x6dc56481b90e22)))) (q (q (q (w 0x1e5c1df86cf0ab6 0x4840cf838f00aa 0x2afc39040498092 0x3184393806100ab) (w 0x2fa40608ac91882 0x1e543cc87570ab6 0xe3c04b86770de2 0x1c341228a568243)) (q (w 0x4861c7855b0242 0x28dc039807d0461 0x47c073802d0a36 0x194c0cc85f7004a) (w 0x25e4393857d013e 0x1e643ab804907ce 0x2fa43f980c1071e 0x24c2f3879d0de2))) (q (q (w 0x1c7c3f94025871e 0x76c5da81b303fe 0x4842d780250e1a 0x156c2ce80970cee) (w 0xe3c37887950ad2 0x1cfc0498ab50126 0x4fc3934025871e 0x23c1dc8aab1736)) (q (w 0x1e8455a8a410af2 0x4438680630092 0xb61c780250e7e 0x8e4031c2790429) (w 0x304408188190b2a 0xb423a8141009a 0x1242ad80110e1a 0x96012838f0e7e))))))) (q (q (q (q (q (q (w 0x73c35e822714fd 0x1e542a480c1036a 0x16bc519402d871e 0xafc51c81de809b) (w 0x20341be84910a86 0x175a039c55b0b76 0xa1427283f1103a 0x123434b804d00e6)) (q (w 0x1144363802d0e1a 0x15e42c887950a92 0x1e844f481970092 0xe3c37880250126) (w 0x1e543cc824a805b 0x76a026c7270f6a 0x13438681bf138e 0x10ec2ad802d0e4e))) (q (q (w 0x27a40cb804908a2 0x1bc401280930f42 0x6545bc402d871e 0x98c37c8697053a) (w 0xb41c784510de2 0xd4c58c404d804a 0x31043b28285057e 0x1f623886f10f2a)) (q (w 0xaec1628add0029 0xdf4564853f06e2 0x19dc1e588351852 0x1b1c386807d044e) (w 0xb42df85eb08a2 0x15f401282930126 0x1241c7804d0e4e 0x156c026872710b6)))) (q (q (q (w 0xb40128451071e 0x60c5e78128805b 0x124016847512c2 0x15a40da81cf0172) (w 0x1e542a48025044e 0x1682026c38f0e1a 0x258459c81830366 0x1c9c081820904ae)) (q (w 0xb40128227009a 0x1c3402487950a92 0x189434b404d871e 0x9436381b50d7a) (w 0xe3c02686770e1a 0x1f409e872680fb 0xe3c02686770796 0x12423a814c809b))) (q (q (w 0xa4c026838f0d8e 0x1c32026c02d004a 0x7f410187270416 0xe3c012802d009a) (w 0x141c2818c22804b 0xc64179844d12f6 0x2b2402a82e1020a 0x11542ad87df050a)) (q (w 0xe3c0128bf1165e 0x318411540258092 0x26f44ba8ab512f2 0x1d14156838f036a) (w 0x28c3a087030182 0x2b243aa402d804a 0x28c373802d0e3a 0x2c1c1df838f0ec6))))) (q (q (q (q (w 0xa3455b402d804a 0x176c2df8293160e 0x10ec2ed855512ea 0x6d435e8634809b) (w 0x1a2a02acb070e36 0x1be45e886ad1466 0xefc026805500fb 0xb40128b070092)) (q (w 0x1d9421586c0805b 0x2c243e3853b057e 0x1b92026c3bf0ab6 0x1ca202ac62900c2) (w 0x154026862d00c2 0x2b245838b0906e6 0x136012802d077e 0x2b2402689b70e01))) (q (q (w 0xb601283bf005a 0x2b243a689790431 0x2652026c3bf0e06 0x13438e405588ea) (w 0x1ad42568ac900aa 0x1241df80f90146 0x402026c02d004a 0x1242df84ad1252)) (q (w 0x164c4164055804a 0xcf405483f50532 0x17943fa80911306 0x7f401283bf0ab6) (w 0xa4c024847500aa 0x2a403e81788153 0xefc0fe847500aa 0xa4c01680250092)))) (q (q (q (w 0xcf4432407d809a 0x156c2f287f51306 0x11d443940a9877e 0x1b5207cc53f0a6a) (w 0xdcc07c87690276 0x15405484751612 0xa4c03e84751592 0xefc024802d009a)) (q (w 0x42c4f9402d804a 0x1cc44482c50ed2 0x12435a87410a92 0xdc429f85350f8e) (w 0xefc406853b0d0a 0x2c82026c025005a 0x17943fa8add148e 0x1563e382c5077e))) (q (q (w 0x1ce2dd89cd03bd 0x1f63b485cb1111 0x1f436c89df0d51 0xb1402a8073042e) (w 0x150c29f8371009a 0x20343e385350a76 0xb41df80490ab6 0x2262026c025160e)) (q (w 0x252c3b4405587ce 0x1ce2ad8b0901f2 0x1da40598bdd18a5 0x14ec29f80f9058a) (w 0x156c58487c70a6a 0x1cc026407d88ea 0xb60128049005a 0x2fac55189530ed1)))))) (q (q (q (q (q (w 0x94016804900fa 0x3741688436804b 0x2c6c2d68092805b 0x156c164842f184a) (w 0x12423685ff081e 0x213c2654025804a 0x112444e81428093 0x14e42cb8599149e)) (q (w 0x178426c8a9d159a 0x10cc0eb404d84fe 0x1ce0df810301a2 0x1d1203ec3ad16a9) (w 0x108a049c713151e 0x1462054c4850906 0xf641fc40f984d2 0x1e0447587a88203))) (q (q (w 0x119427d410b8f3e 0x15c4554411f8926 0x112401c810e8243 0x22d45d141298896) (w 0xdc41db859306c2 0x2c1c14f413b8ab6 0x1b4129893b027b 0x2e8c47882170422)) (q (w 0x4fe14985270b6e 0x151412984251249 0x16dc2d98ba311e2 0x1c2a0a0c59305fa) (w 0x5361c6855d12c2 0x94c03681c30281 0xbf42db88f10422 0x4fc0a6839f0b26)))) (q (q (q (w 0xa4c1db859305fa 0xd841c680990cea 0x1e4c101888080db 0x83411e89d30e16) (w 0x1aac09e413f871a 0x85c09f8253027b 0x14b42db8ba311e2 0x66c03683a10a6a)) (q (w 0x26436186950f1e 0x2442c982fd0526 0xedc2048361071a 0xd8c328838d1082) (w 0x1b61c683b70812 0x4fe39d80250e79 0x4f433989610e11 0x85c04c883f0336))) (q (q (w 0xfdc2c985b71746 0x4ec3bf86bf0c9e 0xedc204836106c6 0x2ebc41f413d80da) (w 0x193c1fb80990ce6 0x4f41b0881f0efe 0xedc20483630276 0x1f1439a406d80da)) (q (w 0xe34385413b8d4a 0x2cda0a0c709027b 0xe3431d414d8a4e 0x4c3618179804a) (w 0x1e4a0cfc017001a 0x119c3c341b78aca 0x297c56d41b98dde 0x13140cc87fe838f))))) (q (q (q (q (w 0x169c28a85a88417 0x1ae1dd806a841f 0x846116821d0fb1 0x129a10ac327027d) (w 0x276a10cc60b0c62 0x714535421b8696 0x162c2c48aac8457 0xe3401287748473)) (q (w 0x1c2c01281408497 0x9440a38118850b 0x12a450c40bd817a 0x1ab42b181de8513) (w 0x2c405a82170452 0x4c00b800d0c76 0xa6e3b386ac851b 0xac605880b50406))) (q (q (w 0x47a16bc263083d 0x18b436c8629032e 0x5c236847108ea 0xbd217ec013001a) (w 0x28ac27c82bf068e 0xc5c5e343198926 0x2c9c12e82670b46 0x24a440a85870fca)) (q (w 0x30c431683190d6e 0x1b0c1c6863b051a 0x4c006801705fa 0x151c36986b90162) (w 0xc6642586a885fb 0x30c4316831f88ce 0x4c00680170c76 0xc9617e84550162)))) (q (q (q (w 0x1a1a18fc455063d 0x98c13486d500be 0xc9e009800d002e 0xc7c40a884b14ed) (w 0xbf636782fd08aa 0x18f4361838d0649 0x1b3c009800d002e 0xc961308862863f)) (q (w 0xd0e36e81790d75 0x3400b84c3063e 0x12743f8431f8026 0xa5c2d1890309a6) (w 0xf8c1ee8c310c5a 0xe34489863b051a 0x151c36986b90162 0x161c367832705fa))) (q (q (w 0x5c00981790dba 0x1b0c0fe82fd801a 0x11d422882fc864f 0xc9c36a42fd8d9e) (w 0x5c17e844b0afa 0x2dc0598013001a 0x83a17ec6cf0d86 0x124c193c37d0746)) (q (w 0x18b436c863b051a 0x11b423882e7071a 0x19c42bc844b08a6 0x1b0c0bc86dd05fa) (w 0x2dc05986cf063e 0x4c00680170c7a 0x285c1d286c685fb 0x314c22081bd0bf2)))))))) (q (q (q (q (q (q (q (w 0x1b5429a853b01de 0x1ab42b189fb101a 0x11f431480c30182 0x1034481841d0d6e) (w 0xdf431682bf058a 0x169418b83a31636 0x4c00680170b46 0x1d9a18fc4550da6)) (q (w 0x83a1a5c0b1016a 0x1b6424989b3120e 0x18b44de86a908fa 0x147c1a5870715ea) (w 0xe3431d828d063e 0xbf42b380b108aa 0x18f40bc86dd0a8e 0xc7e009800d002e))) (q (q (w 0x4c17e843b1799 0xa6c060831886c7 0x10341b182bf083a 0x2d443d862d183e) (w 0xbf421d80b70162 0x5c0bc86dd0a8e 0x252418f8013001a 0xa6e1588948816b)) (q (w 0x1b54158c9fb0d59 0x11f43148be71066 0x18b415f89030d6e 0x1f941d18af506fa) (w 0x2c41c6863b051a 0x5e436e85870a8e 0xc6600680170026 0x2d7436a80cb0561)))) (q (q (q (w 0xc5c316862917ce 0x10ec60f85a30fca 0xddc14685870a8e 0x5c00981790dba) (w 0x2c443d884b001a 0x252418c829b016e 0x18f414d80b50dc2 0x3400b801305fa)) (q (w 0xafc20b8326816b 0x3405a86ba816f 0x2092006c013002e 0xc9414b40138662) (w 0x32e10b890c816b 0x1b0a0bcc38d0d75 0x28c363428d871e 0xa6e006828d851a))) (q (q (w 0xac621f8a830879 0x29d217ecbe912c5 0xf041be4319874a 0xc960fe85c6863f) (w 0xdf2193c5871199 0x83a198c29b056e 0xe8c1e0801b0466 0x2e1c04b89f286c7)) (q (w 0x18fc2498363079e 0xc1c2af855b0c5a 0xe8c14d82fb0602 0xadc1c043318662) (w 0xcc614d83310576 0xcc40bcc1790c75 0xe3447e863a8663 0xc1c52a82bb056e))))) (q (q (q (q (w 0x1c1c14d82fb0602 0x12fc21b43318662 0x8d445c882486c7 0xe261d983ab0446) (w 0x83409a828104a9 0x1b62ed806c873f 0x221c217831d05dd 0xe865bb829c85df)) (q (w 0xeb60df80351229 0x225c19683891205 0x1aea1c4c4930b0e 0x1b0c02d806100e6) (w 0x1dcc1d8885680e7 0x260c2ef8b9887b3 0x19d41ec878f0f9a 0x10cc29480fb0476))) (q (q (w 0x266c0eb81dd0f22 0x1b0c00489e101a2 0x2b4c3c3857b037e 0x1c94101870b00e6) (w 0x1aea039c45103fa 0x27841ecc06100b6 0x1c94101870b0f9a 0xf621eec45103fa)) (q (w 0x80c385845101a2 0x1e421f1c1fd0e4a 0x85c1ec899b11ee 0x1dcc04c867503ae) (w 0x11442c083e30ece 0x1c94101870b037e 0xf763c983dd03fa 0x1c941ee807307b1)))) (q (q (q (w 0x122c0b1407383fa 0x233c4de4163881a 0xf8e014837c87bb 0x101e57e82c915e5) (w 0xda220bc19708bd 0x10141f143698636 0xf241dd800e883b 0xef41da800e8793)) (q (w 0x103c4b3441f87c6 0x8d424d820e8847 0x1f0415a8b80884b 0x1cd4370829f0336) (w 0x4ea15ac0a10cbe 0x78c01287c3045e 0xe3c3d082b50122 0x1e4c01287c3045e))) (q (q (w 0x28432f413b8f06 0xad637f829f032a 0xad4215c38f0f41 0x4ec01287c3045e) (w 0x1e8209dc7830f26 0x1a0c3c9838f0132 0x344435413b8276 0x114410181fd0e36)) (q (w 0x28c3a6413b8276 0x4ee3c9842b0276 0x28c15ac42b0f25 0x8bc14f442b8e9a) (w 0x114e11788d88867 0xdfa22fc38f0f25 0x158c55f44858776 0x12f62ef8a1e894f)))))) (q (q (q (q (q (w 0x206a265c4b317a5 0xc0c1e744d3877a 0xb3c58644eb85f2 0x8ae11582aa859f) (w 0x1c32283c4330cd1 0x12ac5b64519871e 0xb5e0fe82d68957 0x146228dc0d50be9)) (q (w 0x1c2c18d8b7306a2 0x16041da85188b03 0x264a28cc1410e16 0xe3c3854581934a) (w 0x168620688608b33 0xfe22d3c2850e31 0x25344be45a9869a 0x14042db45ab8bce))) (q (q (w 0xf6c07c45018b76 0x16b60c1888081f3 0x2d3a2d7c3bd16e5 0x176453e45c78a8e) (w 0x16be1da85ae8b97 0x7ca2f4c2631615 0x17ae2bd85d70a7a 0x17d6030805b0c75)) (q (w 0x54e10681531865 0x83629585271499 0xc620dbc569036d 0x7c16143198a9e) (w 0x42e08587be803f 0x85c1308a0f0e65 0x11442b189df053a 0x943df86fd032e)))) (q (q (q (w 0x15f417089168bef 0xdd61ba859a8bff 0x1442a28213141d 0x15840df840f0afa) (w 0x1cec117867280a3 0x10c40ad81de8a8b 0x4240a181df81b2 0x5c2b081bf081e)) (q (w 0x15840ef443180a2 0x77c0bf814283bf 0x5c02884310896 0x5e0df840f0afa) (w 0x5c0bc840f0bfd 0x77e1c6877480a3 0x1e4c218c38d0f05 0x103c5f180508b37))) (q (q (w 0x4345f182b880a3 0x15f422584490166 0x2ac230ec017081e 0x231c15b46298ac2) (w 0xcc435b4631886a 0x158431880dd0c6b 0xa6c00b840f0bfe 0x140c175463180a2)) (q (w 0x2f8c16482b9085e 0xa6c30e86310bfe 0x5c2b0840f00a2 0x1461c6878e802f) (w 0x18d2281c3c70b75 0x5c2358061126e 0x1f74325401780b6 0x15f41718af88bff))))) (q (q (q (q (w 0xe4c43e410d821a 0x170c0b384f5066a 0x27fc2b282971042 0x161c54783170b3a) (w 0xb8e2a382290fca 0x18761da83bd1369 0xbd2318c38f0de1 0x197e162864b86ba)) (q (w 0x1fc2337c51f10ed 0x242c2d1814b062e 0xe4c2c385650a8e 0xcd42a385870b4a) (w 0x9ea0a5c8151226 0x51c2d1428d851a 0x201a0a3c22d052e 0x30aa1c9c1e102de))) (q (q (w 0xefc61745a38bba 0x178e2f189b08d0b 0x1b2343c563104d 0x1564448406d87d2) (w 0xb62b0802c8d53 0xea2281c55b0a05 0x15640ab43a98aa2 0x15462f388b082af)) (q (w 0x27d2139c1f704e5 0x2c6c51d46ab8aee 0x3ae2b980ea8d5f 0x132145c5630515) (w 0x120410c404d8af6 0x1ac62418a488433 0x2f2054c5670151 0x45417e40bd88b6)))) (q (q (q (w 0x1ace0fb8c4285fb 0x17a235ac5531711 0x153c1ee45e983f6 0x1ade2ba8a8487bb) (w 0xe22171c20305c5 0x7dc001438988c6 0x7de2bb848e8007 0xbda024ca110091)) (q (w 0x116434c42f78ae6 0xd8425e448f8d36 0x24e24080928ae7 0x29fa163c2c70955) (w 0x165c63244ab87ee 0x3441b46b98bbe 0x2174452428d851a 0x229c0b8844a8d97))) (q (q (w 0xd12367c5790a72 0x3c31a46d386ae 0x1b6e09a89348db3 0x1b863ca88330f2d) (w 0x1e1c372c38d0eed 0x1c1e50a81188deb 0x10d623682cd0869 0x1de2388c5e51579)) (q (w 0x1c7e3c4838d004a 0x1bb637e80250dd9 0x22d2396c3c11591 0x281a3b1c371076a) (w 0x16c5b447658a86 0x1dae39989990ed3 0x1af410b81b3155d 0x2d123cdc1fd1326))))))) (q (q (q (q (q (q (w 0x1e6c3c047658eca 0x1d945b386a3071a 0x1e04562874b0ed6 0x1e7a3b2c38d144a) (w 0x11c4172476b871e 0x1da63b487328f37 0x153444682311009 0x178450f47b383f2)) (q (w 0x103c16482ee8f6b 0xed440642ef8abe 0x1d9454847b986e2 0xdf42b1876707fa) (w 0x1f1e3c8880d0a86 0x13023eec173035d 0x1f742878511084e 0x174c3eb81370702))) (q (q (w 0x177c1f584df0142 0x3bc0f2442786ae 0x109c45187be8fbb 0x2dec2b181e304c2) (w 0x2c1c37e87b909a6 0x24c2213c07b0e96 0x23843b385f7083a 0x6fc3c8876900c2)) (q (w 0x158c36e84270e66 0x1f1c1e086c50e96 0x2443cf441d8f3e 0x1e7c051841c884f) (w 0x2c2a20ec4270d46 0x2843a5865d04d2 0x2c1c20e87c30146 0x109c351879f0dfa)))) (q (q (q (w 0x10743b28790883b 0x14a4538441d8246 0x4c62968130884f 0x2c2a20ec41d1259) (w 0xa9c2e8452d84c2 0x1b7616f82f28bef 0x1d962a484591441 0x124c0ee80b91581)) (q (w 0x5e00b87888ed3 0x171a263c103098d 0x23620a4c49f0292 0xb145c086e3160e) (w 0xe3438c89a50e12 0xfac385828516e6 0x192441d809907d2 0x1c223e3c70d0142))) (q (q (w 0x2c1c28347df91d6 0x8e4387818b051e 0x1c142d2820f0926 0x1fd20c5c70d0a8e) (w 0x66c21942398bbe 0x1fc605086488a0f 0x1fd62c3854f1151 0x2c1c402c5990e19)) (q (w 0x5bc14e4809822a 0xc6430d863709ae 0x124c40487050e26 0x169c47f832f032e) (w 0x180c30644d788ca 0x5bc397841a8c07 0x240c14b851d0b12 0x47c197854f0f1a))))) (q (q (q (q (w 0x124c5b788ff032e 0x264386432f88ca 0x65c08f8b6f09ae 0x124c19789a50b7e) (w 0x1c4c382880908ca 0x22c34544d78b4e 0x2d8c386891304d2 0x2eec47f8825074a)) (q (w 0xcb4334832716de 0x1fd42b287e10712 0x1c4c26b871b0b0e 0x124c2a784650e0a) (w 0x2412193c1970b4e 0x166441d43a5857e 0x45c08f4327864e 0x2a9c41d41178926))) (q (q (w 0xa4c04f86490332 0x135e2d3849308ca 0xc64384831f0e19 0x45c47f8acf0752) (w 0x269410e822d16de 0x1c4c3b2832f057e 0x124c40484650e0a 0x169c26b8703064e)) (q (w 0xc660bf8304822f 0x2292193c33f1149 0x1df2197c2f909be 0x33c56b43a98a9e) (w 0x239c02f868a89af 0x20e414287190e36 0x186e2cc870d0e16 0x11d427384d7136d)))) (q (q (q (w 0x135e081861b0d5a 0x1c342ef87c70ba5 0x45c38b84d90b32 0x45e30d84d70dc6) (w 0x1ae42ef896b16e5 0xc8c44344e789b2 0x157c164837d085e 0x20120a0c2850282)) (q (w 0x11b456f814109ce 0x45c387840f0c36 0x81c58587f0822f 0x9fc38186e3100a) (w 0x186c26b811704ae 0xb4c5ce86ca822f 0x10be3ec85c48283 0x11f4371845111b1))) (q (q (w 0x19242d789a50d9a 0x2843ef82390132 0x62a26bc7190e12 0x16bc1e08329134a) (w 0x2b2428c83f70746 0x1c241428719136e 0xbb20c5c717027a 0x139e56482cb0a32)) (q (w 0x2a5c3f284d70e35 0x1cb427383a3134a 0x62c4db80611592 0xa1438c8547022e) (w 0x20e4402813d0e12 0x17ca08bc5990e1a 0x11b4177413d84be 0x1a2c2c085a68317)))))) (q (q (q (q (q (w 0x45c38080910132 0x20ea08bc703100a 0x20141fb81170526 0xa161308990822f) (w 0x29aa177c3910f09 0x135e122855d13ae 0x382177c0a305dd 0x14f42a1882b140e)) (q (w 0x287455781d718a2 0x205c04782ef0ee6 0x179c12284d70556 0xe443b942ef8d86) (w 0x28c3c282ef0022 0x28c00887cc85df 0x1dcc03e878489cf 0x2bf43e645198b0e))) (q (q (w 0x166649b83d88b03 0x5e50d8567002d 0x29522d3c5e510a1 0x200c178831d066e) (w 0xb242af828f08f6 0x171607487068b5f 0xd5c2e981530a1d 0xf0c52a83eb09be)) (q (w 0x2f14254882b076e 0x251a30dc5910d86 0x11ac09446378466 0x19262bc84d9081e) (w 0x2952334c8dd022d 0xa62345c3b70786 0x91408b46ad80e6 0x1b8e18988ac8d97)))) (q (q (q (w 0x1c061f483eb14a9 0x98c077866f14cd 0x1c0e27580c88cdf 0x11ae207846b0c51) (w 0x1e52314c0250dc9 0x84c0a146e5871e 0x1b1636281168427 0x309a382c1bf0ecd)) (q (w 0x1c1e1bf837d06e2 0x1c262898bbd0a15 0x1c2e012838d0efd 0x1e3a1eec3a307b9) (w 0x316c1be470d871e 0x3d22cfc3a30b3e 0x15ac53981eb02d2 0x1e7207ac1b503f2))) (q (q (w 0xbaa0b4c70d0146 0xe3c3ce470f85be 0x1fe44e781d68e27 0x1f6a122c2451416) (w 0x1e7238bc27507b6 0x1c2c3df47198e1a 0x8ae1158be08e37 0x171a397c3230981)) (q (w 0x159c3c447678466 0x6a4265477d8ad2 0x19d41c686728353 0x29ac25984f08f8f) (w 0xbe413c8bad04fa 0x1e241c6877889e3 0x129c1f182ba8fb7 0x26523efc56306fe))))) (q (q (q (q (w 0x11f414d812f01a2 0x2abc3e647e18356 0x2ec28747f1837e 0x281c39783710feb) (w 0x1aec2cc85190d5e 0x1840df81f102fe 0x1b0c0f988dd00b6 0xa8449b85190612)) (q (w 0xa9c1c782a50d76 0x6fc3f882170482 0x10743f0805b00c2 0x7c608b80a302d2) (w 0xdc4397817f0fe9 0xff415382a511ba 0x2abc3578309140e 0x24dc1c687750ac6))) (q (q (w 0x16c3f087850e42 0x7c436381bf00c2 0x7c608b80a302d2 0xaac4148a9d1575) (w 0xc260ef8784854f 0x22f429d839d147a 0x23745a384e11262 0xeb448a82a70486)) (q (w 0x15ec13f8b7f1426 0x14660df86c70f42 0x14ec1ce8a3d0f99 0x17845098931117a) (w 0x9045d68243037e 0x23740be810701f6 0x128409941078166 0xccc26a86330c0a)))) (q (q (q (w 0x14742c4843f0882 0xebc10785a5140a 0x1a0c3d88a450a8e 0x1eec3b78c1b0f86) (w 0x58406b80fb020e 0x39c05988dd175a 0x90c10b8519037e 0x245422f40b38482)) (q (w 0x2ce28c81bf0166 0x5a4051845f0a31 0x245457282a6820f 0x15ec13f85e1075a) (w 0x5a40f880b3020e 0x2ce08b81bf0146 0xd74265847109e1 0x2874059410784fe))) (q (q (w 0xa41c040b3822e 0x27c01f41f181c6 0x41c0f8815f0fd2 0x14ec13c8a6b175a) (w 0xf2c2da827d0b56 0x179c5d684b10b72 0x243c2ea82ec807f 0xa405d800f0a1e)) (q (w 0xf3403b815f01c6 0x16ac2da8593007e 0x9e4535810704fa 0x179c5d684b10b72) (w 0xfc2ad860e807f 0x5a405981cb0146 0x11f42638708807f 0x2eb453584b1007e))))))))) (q (q (q (q (q (q (q (q (w 0x9f413c81690bce 0xfe13e819f129a 0x2bc203bc24b0f09 0x18c2a8839900b6) (w 0x8ac53585270a62 0x179c01f88290556 0x2b243e640e382d2 0x18c03789950732)) (q (w 0x25c1558a6b00b6 0x18e23885e7011e 0x18c2ca8a6b0555 0x179c01f80a301c6) (w 0xd94023406382d2 0x604288807f0066 0x11c426e8109121e 0x18c0d182aa8067))) (q (q (w 0x11e01f81690bce 0xce0d185e70065 0x1bbc3c389fd04a1 0x1b240608a9280c7) (w 0x1c7c03180250c52 0x253401980638a9a 0x1f346238a5480df 0xd4c1ae82e9071e)) (q (w 0x1fe03b850b0a1e 0x1702071c6290f0d 0xe3c3c986ef1382 0xf5403f84c301c6) (w 0x1bc248805f00ee 0x179c0518033148a 0x25340d18217007e 0x2cc5f48169008e)))) (q (q (q (w 0x14cc2a083188067 0x12a40ab8aed0a16 0x72c01984770ab2 0x91c01f85e70166) (w 0x5a4023894d0346 0xcc07d88688067 0x67c0b48047129a 0xfe1ba80188067)) (q (w 0x11e060859f1391 0x1be5648abf0661 0x182a03fc3c50b71 0xf7461f4107845a) (w 0x55e13e80d68213 0x57e249854f111d 0x22ca0c0c15b0981 0x7b20cfc4930a9e))) (q (q (w 0x2b9a0f6c57703ea 0x9434941f189ca 0x7ec31141f5871a 0xefc0e34247836a) (w 0x15c4123424b8786 0x1212128c5530452 0xb74606427986e2 0x28ac05b815e84fb)) (q (w 0x98c12840b78926 0xa9e0fd83fe84a3 0x93a18cc3cb0ce9 0x93e1ad8351167e) (w 0x1bf2185c00f0615 0x19d2198c6e7171a 0x1b621bac73d045e 0xc2a1ccc019002a))))) (q (q (q (q (w 0xf1c1cc430b802a 0x72401f439d8772 0x7261ad8398807f 0xc36360830d09fd) (w 0x1b721d6c26115b1 0x105a1e1c399167e 0x96409e43c581de 0xf361658bcc827b)) (q (w 0x45a1eec3cb1591 0x14d42fb42438486 0x105e1648afd0516 0x117e29d85971479) (w 0x45a242c3c91591 0x14ec1c041db83b6 0x1d8c4da44a18a52 0xd6e551835b06a2))) (q (q (w 0x12c654f80a30de1 0x1154551835b1061 0x131e1c686ec86b7 0x15ca265c0910de1) (w 0x2c742e744f188e2 0x1da408b451989c2 0x70e0e181168a83 0x15463db80250ef5)) (q (w 0x45a2b9c6f90d25 0x76408b40cd819a 0x7760ee811683b3 0x45a11bc237022d) (w 0x75c08b42418482 0x15762ae811683af 0x45a2b1c563022d 0x34408b45618ac2)))) (q (q (q (w 0x6fe0df811681a3 0x45a129c1cb04a5 0x8f408b41c18382 0x34e0698116847b) (w 0x45a06cc0d9022d 0x72c06f40dd81ba 0x3960e580e481bf 0x45a126c24d022d)) (q (w 0x1fec08b4577901a 0x167e45781168b2b 0x45a2d5c8fd022d 0x238408b43fd87fa) (w 0x175644481168b73 0x45a2fbc939022d 0x249408b46059246 0x18a64eb81168c47))) (q (q (w 0x45a357c6df022d 0x289408b46c19356 0x1b6650e81168d93 0x45a36ec739022d) (w 0x283c08b46df94a6 0x1bf650381168ddb 0x45a384c859022d 0x2b8408b45058a0a)) (q (w 0x1ce641781168e5f 0x2bca3b4ca2d022d 0x2b4c08b476f8396 0x1d6e3ad81168fc3) (w 0x45a008c011022d 0x24dc08b47f194ba 0x1fe642b81168feb 0x45a3fdcb85022d)))))) (q (q (q (q (q (w 0x2e5c08b45bd8b7a 0x1d863b08116900b 0x45a11dc23b022d 0x2abc08b480997c6) (w 0xa2e1458116901b 0x45a016c02d022d 0xd2c08b4817969a 0x129e25381168697)) (q (w 0x24a343c687022d 0x1ee408b40938396 0x107620e81168f73 0x45a213c427022d) (w 0x166408b41318262 0x1c1638281168b33 0x45a00bc017022d 0x139c08b42ef85de))) (q (q (w 0x1f7e3ef811689cf 0x101a26bc4d7022d 0x11ac08b41cb8396 0x9161228116880f) (w 0x76208bc417022d 0x19243c444178172 0x10d6207843488d7 0x1a5240cc90b0f25)) (q (w 0xa4c421481b80be 0x1a4c1c68694903b 0x20862838654903f 0x75a0e4c3510391) (w 0x87408348278172 0x5a60b48748820f 0x20b60f3852114d1 0x1f32417c2931079)))) (q (q (q (w 0x20bc3e6483187ee 0x173415185d6905f 0x8cc10286b49073 0xef41da89f29077) (w 0x149c29b81dc9097 0x3bc2ba882c8a6f 0x89c18c8790905b 0xc5c25143198452)) (q (w 0x8a42a985a5151e 0x28c2a18580862f 0x178c52a44a383b6 0x45a167c7b9059e) (w 0x157c22f8b1b0e06 0x1b2c121839f011e 0x128c3618669059e 0x150c57e41178abe))) (q (q (w 0x15da167c55f03b6 0xebc421439f8746 0x19d410b81171032 0xb3c36587910486) (w 0x31243c441178e7a 0x286c37781cb08da 0xdc403085af0e4a 0x248457e86bb0a7e)) (q (w 0x2ec17a41cb822e 0x110c45d424388ee 0x24540bf8447060a 0xf441ea883904fe) (w 0x90c3c7834d07f2 0x23c04f84bb0ca2 0x128446983a30a36 0xdc429f85430a6a))))) (q (q (q (q (w 0x20742af82d10702 0x1e420bfc1cb0e7a 0x89c114867500fe 0x89c33a407f842e) (w 0x90e13086948397 0x15d407782a703d5 0x1bbc0d981bf0e4a 0x6e4235878e83d7)) (q (w 0xa9e377846908c2 0x1c92167c9930d29 0xc1603987c50b32 0x6cc0df89650e49) (w 0x17435d438183b6 0x110e0eb868701ba 0x952223c0dd10c5 0x1fc40ad85b10112))) (q (q (w 0x70443182d1005a 0x111c311813103ba 0x45c14985610886 0x16c425f415b8d2a) (w 0x1cbc5c7872484ab 0x56c08b80730fc2 0x56c18281168887 0x1602235c217060b)) (q (w 0xa4c1ba87911612 0x25429686508943 0x128408b44a380e6 0x6fc39283050946) (w 0x1bbc23581db0a86 0x158408b815b0886 0x5c2b0838082b7 0x75a182c21700e6)))) (q (q (q (w 0xc161828217088e 0x5c0c18bcf0249 0x6cc3ad872500e6 0x5e069856103ba) (w 0x5c1828073053d 0x243e28862802f 0x10d43c4438180e6 0xe040ee86bb03d6)) (q (w 0x158418280170e4a 0x5e2b081dd0386 0x37443182610d59 0x16643928305002e) (w 0x7ae307873c802f 0x13200bc15b002e 0x20ea026c6c308e2 0x11f423b86ef13fa))) (q (q (w 0x32456483d8860b 0x1784143808f0c1e 0x165c0d48a548703 0xa1c1c08b5712ae) (w 0x1e441d780b3060a 0x178436182a5015e 0x1e3c2bd80a3103a 0x2be39e80970cea)) (q (w 0x2bc0d4c8290455 0x178413f857b009a 0x136361873d0f1e 0x192407489fd0f65) (w 0x1e2c12b828103ce 0x1bbc0ff8a1b0ea6 0x21b2057c725036a 0xdb456687910b0a))))))) (q (q (q (q (q (q (w 0x15340da89f5015e 0x1bbc0ff8a1b0bc2 0x4a2057c4d90e4a 0x6040ac81350c0a) (w 0x1d44238850b1156 0x136405782ef002e 0x17843618a9d0af2 0x1cf404b86751086)) (q (w 0x4a6406860e815f 0xaac12b81e70366 0x17242938628826b 0x1784361813514d6) (w 0x290a09ac6ef03fe 0x19a42d2820f02c2 0x24fc2618135042e 0xebc05e8a0511ea))) (q (q (w 0x5c3c88787134e 0x1d4c361878b05de 0x1a7c37780ef03fe 0x286c057878901de) (w 0x1cf404b86751086 0x2952057c7250dde 0xb7456688ed0b2e 0x163c14081a309c2)) (q (w 0x11840dc82a70f12 0x178437780af08aa 0x39c34f40af8e7a 0x139c0d5847d025a) (w 0x1c9450d80af0e7a 0x12ea026c78f009a 0x57401540af8102 0x2ba06dc0db086e)))) (q (q (q (w 0x242a057c5d714a2 0x1b9c37f84c70452 0x148442f41358dde 0x1ad40e7810b0f5e) (w 0xe3c25f84370172 0x157c1bb8413004a 0x19410c410b8a9a 0x148443382670622)) (q (w 0x2d844858b2916be 0x1cf4262843d032e 0x104c08587890f1e 0x1cf2032c77d0a9a) (w 0xf043cf410b8632 0x19b20aec2290eda 0x1cfc3a5831f1076 0x12fc21b80b902ba))) (q (q (w 0x1940858025071e 0xd8a032c3a30abe 0x1943c9813b004a 0x157c1bb8be9026a) (w 0xb4c23b84550746 0x36c0578b1b05f2 0xcf415c855f0a7e 0xbd4236833f05be)) (q (w 0x248414782c905da 0x19614d85350a76 0x28c04b802509d5 0x2c6c032829302fe) (w 0xb412a81d880cb 0x2c6c06d806501ba 0x157c17c82df0572 0x11dc176853f0a86))))) (q (q (q (q (w 0xb24490829b05ea 0x19ac1198732805b 0x11b40168b2c80cb 0xb616482f505da) (w 0x17b2057c31b079d 0xcdc00740dd8546 0x13142e6813a8217 0x1d0c2f685ff0ffe)) (q (w 0x8a404b81691002 0x2e45f483770d6a 0x5763b58790826b 0x36c25f8437026a) (w 0xd1c29d85350826 0xa6c12780af0746 0x221c19c83550676 0x62c2af82c90a7e))) (q (q (w 0xc6c1858353066e 0x36e016892106e2 0x10dc41280b90441 0x126c24c84c907a6) (w 0x13fc27e83f90922 0x1bbc3c486950332 0x2fa450182ad071e 0x8a446c41358a9a)) (q (w 0x2fa409a81690df6 0x4d41c78650826b 0x173406e85d6826b 0x124426284370276) (w 0x194c0cc84ff09fa 0x4d437887970f3a 0x36c15d805d02ba 0xce4443818b08aa)))) (q (q (q (w 0xd4c19d8355066e 0xe8c18d830b0652 0x14d4164855f06ee 0x93c1a3853f0a76) (w 0x24841b8829b005a 0xcdc18540db9636 0x11ec40182f1063a 0xdc429f82c90abe)) (q (w 0x42a06ec02d1242 0x14fc178876f0d52 0x4d61ce837c8217 0x13f42ee84c50275) (w 0x19440cc89610e7a 0x1c7c377878f0cea 0x157c21b8377004a 0x5761be83cb0a7e))) (q (q (w 0x1bbc3c7820b0ca1 0x220c09d80250e3e 0x157c1bb843702ba 0x19420aec53f0a6a) (w 0x94377878f06b2 0xd5419c815d0922 0x11dc23681350676 0xb2406d810b08aa)) (q (w 0x3741b8802d068e 0x1e842ff882281b7 0xe3c37887970f3a 0xd1c01280af0b7a) (w 0x2c2c328410b82b6 0x11442f680250dde 0x16f42f641358526 0x4d408b8025015e)))))) (q (q (q (q (q (w 0x42c2e685d704ae 0xcdc19c82f108da 0xc2c1a9833b06aa 0x37406d8b1b0636) (w 0x150c1b8802d049e 0xb2414d85350a76 0x27bc1cc402d9242 0xb243b183bd167e)) (q (w 0x1fa44908635116a 0x2bf2057c55f005a 0xefc03b402d805a 0x541a9870e81b7) (w 0xdc418540dd8c96 0x14cc52c410b86e6 0x20dc2e7411787e2 0x56e2ef8ae8826b))) (q (q (w 0x242c1d983ab14c1 0x64412b815b0dfe 0x141c21982990df6 0xffc37b86e70662) (w 0x12c433383290dd2 0x191c37784c7004a 0x131a0aec0990142 0x132a0bfc6ef11ce)) (q (w 0x1b9c0bf868907ee 0x134c4da417f8962 0x5fc37f823907d2 0x158a0bfc15d0c3a) (w 0xafc379837f1366 0x134c1be8b1b0216 0x57425886e70c3a 0x131c0bf835b0df6)))) (q (q (q (w 0x9ba0aec6310dde 0x1534575417f87b6 0x5760ae86ee8303 0x2a4a018c03101ed) (w 0x135415840f782ba 0x16ea0aec6130c66 0x62e2c2851d1542 0x68e1bc85230aad)) (q (w 0x29ba0dcc3b70495 0x28c42da420b84ea 0x2f443c942199056 0x155434288108443) (w 0x244121829c8457 0x92e5a587048487 0x16da127c26b1141 0x3da12ac5b513ca))) (q (q (w 0x98c1714267900a 0x193c1c6865084d7 0x16442ed85b284eb 0x168c1ce87cc8503) (w 0xa4c02684f30146 0xa1c4e18724850f 0x1b0c552871f040a 0x10fc261803a850f)) (q (w 0x1dc4290872501e2 0x1d4c3c581d1128e 0x19d44a68161042e 0x2a943be871f0492) (w 0x13423482050d86 0x18a01dc54d0526 0x1dcc3f184911636 0x1df4143803b00ae))))) (q (q (q (q (w 0x1b0c1248aa50cea 0x1eca01dc5dd022a 0xb44fe85c513ea 0x19d408a87530f16) (w 0x286c39281b51232 0x156c3f7839d0b46 0x11a410284f30076 0x28c3e68293009a)) (q (w 0x175c1f88a548077 0x15c0d14063917e 0x586039897e81e3 0x5840d1c0910d29) (w 0x145c3c9821703a3 0x9262f283bf0d22 0xefc2e587010471 0x98c0398a26850f))) (q (q (w 0x1c7a147c0a30e7a 0xafc52a876515ba 0xdec24885310b26 0xa3c3888bf90b6e) (w 0x156c1df8787094a 0x1c9414387930bca 0x926051873d0492 0x582143c8810d29)) (q (w 0x1e4c051873d042e 0x5860d185e50c36 0x1a5413485ad1419 0x1a2c2c283570122) (w 0x6dc0b082b31056 0x179430d84a90f26 0x586051873d00e6 0x2202147c0990ce9)))) (q (q (q (w 0x28c39e818300e6 0x144426d871e8547 0x243a152c45508b2 0x1942153c5e50546) (w 0x3dc58582b38142 0x1cf4039826908fa 0xb0430a42c98146 0x170c3b2858d0562)) (q (w 0x144428984c30922 0xa9c38f840d0592 0x1e2c13482a3054a 0x28c39e85e50ea6) (w 0xd5c19481610f0e 0x17944f585088547 0x2e02152c47d06ae 0x12442a48419057e))) (q (q (w 0xa960b08787054a 0x25a407388770e49 0xb7426d844d0f26 0x102c206871f0aaa) (w 0x1e1c23e82a50a42 0x28c39e807302c2 0x18423e8b42854b 0x3dc2bd83410c8a)) (q (w 0x236412b87930e4a 0x89c104897f0f8a 0x19d41b085e500e6 0x1a5405086510132) (w 0x12bc140855d0122 0xa9e036868b14aa 0x116429682a501ed 0x28438f87250ca2)))))))) (q (q (q (q (q (q (w 0xa9c51f85550af6 0x1e1c03980910d2a 0x7443c9416182c2 0x15742db41d182c2) (w 0x164c0e88217044e 0x1a2c204809107ea 0x26433a83610bca 0x1cdc12541d182c2)) (q (w 0xa8c3b980db0492 0x6dc0e880910d2a 0x26433a81610f26 0x58603986c307ee) (w 0x2b0a0dbc0c916ad 0x91407b87910332 0x118c27985630022 0x19443e680170f0e))) (q (q (w 0x1340518843013e 0x1e220e8c73d0f26 0x19a45d6854101ae 0x1b6437683fd0f22) (w 0x1e1c2a486c3037e 0x74206bc563002e 0x1c9450d81ff0e2e 0x3dc047869501ae)) (q (w 0x1cf41fb860f0022 0x746047869481af 0x1c943c987910faa 0x1e3c059804d05de) (w 0x210c149873d01ae 0x141412240d78526 0x2ec17642458aba 0x4be09780f68547)))) (q (q (q (w 0xa962ae86cb03b5 0x3da153c4270b9d 0x70c0ee40d381a6 0x14a429e81da8387) (w 0xb061c780d68563 0xaaa0efc0d703be 0xb2613d8143124e 0xb0439389410f2d)) (q (w 0x3dc37284c309b2 0x178416480d9019a 0x6fc3b082b10382 0x75c05880a30252) (w 0xba414542ef81ae 0x77c177850b0a1e 0x178453582c902b2 0x2c405182b10ec2))) (q (q (w 0xba609481c103ae 0xbbe1d183a50705 0xbbc05542f98ff2 0x2a8c37287130f9a) (w 0x2ae05c80d9019a 0xe343ba8a910515 0xa2e1c780d7022a 0x14bc2a182e90156)) (q (w 0x75c09480d70146 0x177420e84e701ee 0x2c415887610592 0xb2609481c103ae) (w 0x36412280ab0839 0x28c3b080d70592 0x150c29781d70162 0x20ba055c2e90252))))) (q (q (q (q (w 0x10741c680d7004a 0xbe4372412981ae 0x444068aa30a86 0x75c05c87cd0ac6) (w 0x4a606b81290e32 0x91639387d30d2d 0x1cbc06c828b01ed 0x28c0eb80d70252)) (q (w 0x35c12287a081b3 0x1c9c2c380548253 0x2cc16087a10d2e 0x23c06b856909e6) (w 0x1f3202ac0ab01b2 0x17c443482190dfa 0xaac2a181c10522 0x179c26b86d9054a))) (q (q (w 0x23c02a841d0aba 0x2ac0eb80b10562 0x35a02ac0a301b2 0xb43e640ab871a) (w 0x19a427088ab01b3 0x28c02a86cb0482 0x15411b829b14d6 0xe6c2bb87cc8383)) (q (w 0x32656880c907e6 0x13042148537054d 0x2b1c61c80c90a1e 0x904334827b09c2) (w 0x70405180550d96 0xd2c35f40c9811e 0x8dc53580c88383 0x2ae05581c100aa)))) (q (q (q (w 0xe3c05b802d0f29 0x85c38984690193 0x4407b86cb083a 0x28c02a80ab03be) (w 0xb0409440ab81ae 0x23c05586cb083a 0x4a2055c0550146 0x154365841d0b7e)) (q (w 0x306406441298146 0x178406b82170022 0x2ac09487a116fe 0x154365841d0146) (w 0x35c1c780a30f9a 0x15043ca4011811e 0xb043cb879d005a 0xd2c33481570ac6))) (q (q (w 0x151c00881bf03be 0x15602a86cb083a 0x4402a84f30165 0x26bc2d940118146) (w 0x2ae016872880ab 0x2ce11983af041d 0x42064c12b01ed 0x1e1412b856914e6)) (q (w 0x25ea06bc27f0e4e 0x2a7447687b515a2 0x35c2e785970d8e 0x11c42f084d90af2) (w 0x4a612b889481af 0x4ae11481fd0531 0x55e2e78ba111d9 0x29520e0c3350d61)))))) (q (q (q (q (q (w 0x16d42db83970646 0x16442ae89d30682 0x77e10b83750f22 0x8661cb83c714a9) (w 0x6c4af831f0be9 0xf641c6805b00c2 0x9064738692846f 0x1b8c3b24245871a)) (q (w 0x167a13dc547093a 0x11dc2d3428b82b2 0x16444f8429186c2 0x1c94012891e854b) (w 0xaae14d82b6854f 0x1aea15bc38f0e41 0xc1c0e3863f004a 0xb061a1830105f6))) (q (q (w 0x1542164c47d01ed 0xd840e442e9871a 0x9ce2b882728393 0x24a075c45701d5) (w 0x15ac34f4093890e 0xbe62b7839285df 0x6c2058c0b10fbd 0x7ec1e241b18906)) (q (w 0x606101818083f7 0x2d6a09ac57b0269 0x8a440b43058902 0x4862688120860f) (w 0x21f20a4c5490291 0xabc301430b8906 0xa160fe8284855f 0x16aa188c5650711)))) (q (q (q (w 0x161c5dc43198216 0x62e28a818a863b 0xa02ac55b00a9 0x12541864003817e) (w 0x11e0238108817f 0x14a41fe82130561 0x69407b42138a7a 0x69e0d380f6834b)) (q (w 0x3da067c0cf01ed 0x67407b40cd819a 0x6ae0d580f6833b 0x3da158c47901ed) (w 0x11ec07b430d88de 0xcc623980f68647 0x3da19bc47501ed 0x68407b41ad835a))) (q (q (w 0x34606880f68343 0x3da07dc0fb01ed 0x41407b40ff81fe 0x40e08180f6820b) (w 0x3da06ac0d501ed 0x49407b4127824e 0x3de09680f6824b 0x442087c115021d)) (q (w 0x4540704111822a 0x37e08a80de81c3 0x11fa096c115035d 0x6ac07b4115822a) (w 0xbc616482f0835f 0xce63a0802d0e75 0x6a219dc5791515 0x18f42bd827f0bc2))))) (q (q (q (q (w 0x1d1c10b82290daa 0xbc422c82050212 0x18ec016862d0b56 0x18d419d86eb0722) (w 0xaec16082bd0556 0x253c0f941a98572 0x6a439042bb8af6 0xaac15c82f08353)) (q (w 0x18b2178c6350536 0x42219ec467005a 0x18b4178833d040a 0xc7c00d8233005a) (w 0x1aec15b82c10556 0xade0df880c8037 0x3417d83010631 0x5e4155801b0022))) (q (q (w 0xa6c15c8448801b 0x19c415e863509b2 0x15e400dc6350662 0x6b405241798ce2) (w 0x3dc59a83c900be 0x6b60d782cb1592 0x32459c80cf1759 0x69c0d08142819f)) (q (w 0x4061a481008557 0x2b215cc2291625 0xf32056c0d5059a 0xb2417940d58012) (w 0x98c2b881e8857b 0x11e249804683d3 0x25ea160c2031085 0xb362b1886f04f2)))) (q (q (q (w 0x1c9c0da86bd108d 0x1b1c01b81a900b6 0x1a5c16684850f0a 0xde437897b00d6) (w 0x2a620d4c229108d 0xbc63ca879d17e2 0x93c44680c701e9 0x1e5c2a48765093e)) (q (w 0x1c9c0d482f10676 0x1e643ab804b00b6 0x414227404b8f2a 0x1e74023833705e3) (w 0x60c09742fb8676 0x6a41648847053e 0x1684422879d0172 0x152417d87970dc2))) (q (q (w 0xdc02587210f2a 0x149c295837d057e 0xeec035869704f2 0x1dc3cf82cd12f6) (w 0x1214016886f0f0a 0x119c17888128353 0x12c39081a908aa 0x1e140168795006e)) (w 0xb3424280770f3e 0x14ac293806b0d2e 0xeec1be82bf04f2 0x1bc86f12f6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150150837085366486082543937691666),(2,56631627399206),(3,1823994134176776196),(6,9798992004),(7,119860593524869),(8,1581108),(9,2150170653798176453410861072367660),(10,119860593524871),(11,15368634420),(12,119860593524883),(13,74357460959660969791832104),(15,1459212463857246217),(18,16980287575),(19,15099961385),(22,1876181),(24,262464748901864310168371920935),(25,1144053406526529648),(27,77077286101157612631097400),(29,9408978994406239936553),(31,74357940935334443680751763),(33,5476443726140886604736308961148934),(34,8781650092015765151889),(35,527400239836867544817437417513),(36,172883050861813886856789872507386627129375),(38,140195249438784),(39,631419546256333135290557579426),(40,16107044949),(42,633901773896658352168087757010),(49,631424986976139907661324083286),(50,9297978754047796494389),(51,5963285945831437142467741565132836),(53,1148538315798208669),(54,140204712927451),(55,1098999269652742257),(57,5771894841),(59,16980377696),(62,563017030140862524),(63,77379960331896257610489909),(73,105561505751093),(83,5192923322689463487415883728756756),(84,58830784634918),(85,117110202990646),(86,9298240004618900774952),(87,131956765106389),(88,990909027083927604),(89,563009333559205917),(90,39897725180030405694644272),(91,7858875987483077419068),(93,132505782591621),(94,35062649252997781944344614),(95,34155991781786502891438121),(100,127554490236968),(101,121508719485053),(102,95118829191208),(103,4706091014682760490511605078990888),(104,90718635196456),(105,125905154768936),(106,127558785605765),(107,9408924972110694588512),(108,1876192),(109,139103053717600),(110,1085495068176449671),(111,774709854475821097),(112,1026915284114505769),(113,16980410468),(114,1026915284114505781),(117,508963389520404559),(120,287229897544312133290786463773),(121,4169432591651031146543),(122,2150190453584585946956089062998020),(123,127555161341992),(124,572017632325672991),(125,100617059360808),(126,139653077254174),(127,127005338427432),(128,508960090381475871),(129,127005875298344),(130,127004801294376),(131,15089999660526313381934),(132,527400239504812618151795007529),(133,117112150016204),(134,9408879933364500881543),(135,819750800901324841),(136,1035923583015108649),(137,1035927981732978822),(138,1080992019110461481),(139,9408911459111648346271),(142,463901001410486280),(143,4612194985665198686249),(144,4685941425715099918383),(145,16912449633),(146,96768164659240),(147,1044931881714614312),(148,7047187696650897760294),(149,562985691710414901),(150,7084346957107567919145),(151,127555161325608),(152,14161313844),(153,1769972931565568044),(154,77380661420844620061180066),(155,864796144030818462),(156,292188911736049735178127859750),(157,139649050722388),(158,14352044306644888641580),(159,139101106503744),(160,2854838430085475524699910278713606360611479653),(161,102266259734690),(163,37783433390964441904250925),(164,4686036001857030864941),(165,21104030011616605038728964089338888248),(166,134702926586022),(169,105016045478050),(171,42540468498610616581878997418280230968),(173,1148550411231813822),(174,65134727669258640914445609775531671598),(175,4612194982366663901220),(176,1139543211976081473),(177,35667149065325183559467055),(180,16107044928),(181,292764765124894749),(187,1035953271506542656),(188,8523053361275547402280),(191,572022030372134943),(192,292763116192899092),(194,14905446628855839596585),(197,626471412470813048267707555908),(206,106114751782952),(207,4612194982366664163396),(208,132503030849576),(209,15100198942),(210,106114751766568),(211,132503030833192),(213,132504104607784),(214,596757224492331758533473247272),(215,1085495066498482216),(216,38085258954455229361668140),(219,5192928283520992035138820480884894),(220,139103322218702),(222,391843957598109715),(223,12282388532),(224,33854018585813373099032620),(225,134151425646644),(227,119860996194508),(228,15101280465),(229,702608825232367669),(230,990909028292116612),(232,12952715294),(234,122602056810576),(235,12617809972),(236,1098981675118133300),(237,134153036513332),(238,134152365310004),(239,5192928282310885484264390474047540),(240,572025878461734974),(242,34088619008038),(244,571992890562502706),(245,14227783744),(246,391848905400557606),(248,9445881510652964102334),(250,139098824826910),(251,391848905870336053),(253,4169428067157797052452),(256,4685981937218005426217),(260,292768064398073885),(261,69822679785503),(262,1148552611329007782),(263,68726725247036),(264,21104029996757999467943174895263260718),(265,138000387555380),(266,16980115520),(268,9335056925524267483222),(269,4169459613798752854093),(272,1143961588714627125),(277,77078356151939224693080148),(280,262463237855265752723526688774),(283,1013410532345020444),(284,1148550411231936732),(285,783716505988866100),(286,139100906020916),(287,77078356138405333248000157),(288,64078898182728516469686337),(289,8301422178475138539568),(290,7822131125821352108097),(291,292188910518474554870438731817),(292,9335137992516583211094),(293,990909028292116532),(294,139100905906228),(295,3209999211993493839903),(296,4686035980413466746921),(297,7084401006900166230069),(298,633901773896676373164203671724),(307,1031427681042202664),(309,38388006918186353922859061),(310,4686004451917607395366),(311,572022030170808351),(313,571987392802971689),(314,14228258832),(316,134155117174941),(317,563017030543646797),(318,1148544912465322129),(320,9408979022453854183644),(322,508942495712010257),(323,5829743131728256892976),(324,1139543212379906212),(325,9003078564448323346484),(326,140200551833772),(327,15100198940),(328,1139543212849668321),(333,163),(337,1085487370252877957),(338,9445881522748867059900),(339,16980033590),(340,117111948624005),(341,1085469776657268776),(342,67),(343,32039855012066195602448388),(344,132506789388328),(345,15100198928),(346,17047486590),(347,117110606323764),(348,562985691240636436),(349,9445881514498905792678),(350,132505111412776),(352,52782329962549),(353,1459212463857246212),(355,1099010815733571789),(356,16175145000),(358,8265100725002743578676),(359,711616024487100471),(363,69826370871351),(364,1468220762757849094),(365,1468229558850871302),(369,38388006918186353922916405),(370,126457663250566),(372,8322375767),(375,3691421734),(379,1182079706313987707294388861906935219560267780),(380,572025878461734959),(382,4612194980714644938793),(383,311994743918519647700338982956),(386,33853944789819433645621292),(387,1098976174002413629),(388,15034122336),(389,277332120254960645426268094510),(390,128108608659496),(391,37783433390990833404936269),(392,38388006967747942472499229),(394,131956495745088),(395,901258132033129809411611992108),(398,38388006990243397869436975),(401,15638241320),(402,69825297129527),(403,5192920853160968408155732638793927),(405,1468229559052197894),(406,38387896309805347112812623),(407,633902378433359641576700772559),(408,132506789404712),(411,15638257704),(412,105559827841088),(416,9445881522749001294014),(435,572008833481105439),(436,8855446083207178076304),(438,1148557009375518910),(442,864776898751414333),(446,14765695172),(450,270246217769000979),(458,4612109407376003186714),(462,1139542661952872654),(463,117112081981492),(464,122105418783585938866307116),(468,563017030409134125),(470,4611978783193183985695),(481,8855482114203824259207),(490,139648580722783),(491,17047142519),(492,12282003542),(494,139102516387973),(497,120960574595205),(510,134152365383732),(513,1491011),(515,1085494519158644788),(520,15436906723),(523,1098981675117215781),(526,16912449588),(527,1013427027972497541),(529,8560329707622524969126),(530,563012082002665501),(533,17046683712),(535,1416263395516112242652503687298147957785083948),(536,139652204838999),(538,1099005318040682629),(540,1071984270166614182),(550,1071984270166769830),(553,4611978783192244264977),(559,77078319289983421424246940),(580,4685981937218005229585),(581,4353900032388126728239),(582,292764765796040735),(583,1035953269224841246),(595,120960574447668),(597,15099740188),(598,9408979020254294057173),(603,127558852665489),(606,77077913376038260135559344),(608,1135037413527748780),(614,2576145827664243249198766473297964),(615,314470321470415540720478142508),(617,15101239501),(618,13503584177088541343790),(625,4169450606599229218833),(628,126458937524288),(629,1135030266232430748),(630,633902378470275652120437309614),(631,1144046262788145329),(632,1148550411634614448),(640,76473782561672966346342588),(641,9335178530960543686844),(643,4612194960923167006737),(652,633902378359595188228338614447),(667,16577232948),(674,7822284264151601283133),(677,563009332753956893),(682,1148557008704381135),(683,3136239257296285614109),(686,16980549684),(688,16443547700),(689,16443416628),(697,524934333912740868483287810103),(699,120960574963764),(705,9076843046387410321543),(714,9408979012007419551796),(717,17047388286),(719,1098981675453677620),(721,1148557007093506231),(724,508960090515800081),(725,117112082825268),(726,797206957395476511),(732,76171329511625752029921332),(738,292185283408942786960655982628),(739,69827377856572),(741,1148557009375371469),(745,1153061708313116862),(746,1139514621251829812),(756,571992890495279121),(757,9408911456361728368806),(759,1787965337157812228),(761,1751958533056086060),(762,116560514547796),(763,77380661434328480908329012),(764,1148550411231920335),(765,3318031),(766,14315123789751604518916),(768,3252519),(770,124807187562548),(771,1783483730447679532),(772,1819512527466643500),(773,1842030525603495980),(774,1747442840008957956),(779,3318087),(783,14610298737421724516418),(784,3318097),(785,15235055668),(786,1139527814586032285),(791,1080989267780247616),(795,562980193548083220),(800,15099723792),(806,292763115588919313),(812,77682892875752679092789438),(815,132506722148557),(817,9445872508951535780027),(818,32644834507256671550906388),(823,38387453520367191903887401),(830,6161743979463638966325),(840,1148557009375502556),(851,132506722296015),(853,3209985700644520271879),(854,47283362578492),(855,77380587620358628872519732),(856,33854018585804027250196524),(857,454896551404675113),(859,463901551636135943),(860,1148550411634614491),(861,80273342496854),(862,3210026233591258038303),(864,8117526748222268145716),(866,1148555906574942260),(868,134698496589876),(870,77078319244940828349309135),(871,631425288912419899384035377314),(872,572025878662783005),(873,72846562295392469364818062),(875,15301640289),(877,1135012671898640540),(878,77078356138423475189858356),(879,1148557009375043636),(881,563017031415865413),(882,125359358771287),(890,15302557796),(892,4685864843627693793311),(894,117112082309172),(896,1148541615004549206),(898,117110270623796),(899,9003002017000097054784),(900,9445872513899069415476),(901,139104327958615),(902,16107044961),(906,35737819324447),(909,131949717749847),(911,16980426854),(918,123709353599109),(923,4685765759487887794205),(924,1157564206750924852),(935,797172872333721656),(938,105565398270016),(940,4645199220934945468666830402265138),(941,125906363646004),(942,391848905400557599),(943,1148557009039925461),(946,59380540940356),(947,572025879400980509),(948,1098986623591301172),(950,1134992872366907445),(958,1884279),(966,563013732343971899),(973,1085495617126981766),(978,1026940575633997924),(985,262463237633904823839481896966),(986,77077913376038258994585776),(988,123709756710964),(990,1139543212245655728),(994,292766964886462495),(995,14228357148),(996,15033958464),(997,15033876534),(998,1835220),(999,15033172053),(1000,1835093),(1001,572025877991710751),(1002,572025878662799391),(1003,1153061708313116883),(1004,2576128491667288936085707345477676),(1005,15436775526),(1006,463904850238169129),(1010,572025879938170940),(1011,116557091602462),(1012,134154714497157),(1013,16846069893),(1014,4353927054535982620742),(1015,9408979022452780179644),(1017,12952797214),(1018,125906363392052),(1019,9408979022454189686972),(1021,631425893485965129096285642804),(1022,633902378027486230457500319903),(1027,572025880072536158),(1028,1044961022799028276),(1029,9445881522748867313852),(1030,117110606282804),(1031,8892402622299001897102),(1033,1035953273654026336),(1034,69827377872958),(1037,12281626654),(1038,12952797270),(1039,14228373534),(1040,564544183855834512169514762269),(1042,262470492037476332793191841836),(1043,12616892453),(1046,31435871654545605244936233),(1048,1736801),(1049,463926291520200745),(1050,139102516822173),(1051,1148522920622260386),(1054,123709285892160),(1055,116554675683392),(1056,15100198976),(1057,6443155520),(1058,4280113056093489889316),(1059,10536878144),(1060,10536878110),(1061,8302030245798761463872),(1062,62129588150313),(1065,522474188402360356),(1072,563012082607079492),(1073,8859074590),(1079,14295867549),(1080,97311141625912),(1084,508942496047759377),(1088,571992890562445343),(1093,4612235521360111607837),(1094,4279914871868275204132),(1097,508942495577874461),(1098,4353724369459785146406),(1099,69827377856604),(1101,8855464076159572877366),(1102,633898146676441616215547707565),(1103,9445818464106941382829),(1104,391847256200241205),(1115,463901551636135974),(1116,38387896309805347112812591),(1120,9408947493956786569375),(1121,3210026233591257939999),(1122,9445881522749001547966),(1124,14228652096),(1128,4612068857384821760029),(1130,9408947493956987871391),(1132,292766964886347793),(1133,7084252354570109820981),(1139,572025877991792671),(1142,9445818464106941358256),(1143,572024230469492830),(1147,4686036008453026578461),(1149,105565330546729),(1151,563007134804615245),(1152,631425591586592153365460287678),(1153,563017031214735420),(1154,4612194982366663966756),(1157,69827377725500),(1158,121504558719036),(1161,69827377741886),(1165,8855473099851636269140),(1166,572025879736934494),(1167,14228570166),(1173,131956697014313),(1174,16913170556),(1175,572024228724351007),(1182,9445881522744773197999),(1183,463926292258414633),(1184,495452590638030889),(1185,132506654998726),(1186,132506655137990),(1187,32989040254996),(1193,132506655137927),(1194,9297978754048064987190),(1196,126459138875433),(1197,15099740176),(1198,132506520920197),(1199,108314177585284),(1200,35737685065757),(1201,37783101282014371540017193),(1206,1148541615004549255),(1207,9445881522747256512685),(1208,633901773896676373164203933900),(1211,8855301951524280041616),(1212,572004985123282975),(1213,1008926177124515936),(1215,571992890830946335),(1216,571992890360979485),(1218,15302557813),(1219,463901551636160553),(1220,122407650373614628820762655),(1223,594266229335711037870634868767),(1224,508942496181977105),(1225,35738154885151),(1226,127555631071364),(1230,1080989267109158966),(1231,1135039062794535017),(1232,1080989269122424916),(1233,131956832239721),(1235,16913301621),(1236,3726494533608875991045),(1244,2398328961401501245469),(1245,9408979023553500029150),(1249,4353895502947090341929),(1250,806209208646565943),(1252,4612172464368527310884),(1257,9445881522749001416894),(1258,77078356151936474907369655),(1263,508942496047759401),(1265,4169459613798484017169),(1270,35667149065325183895003177),(1276,9408979023552426025150),(1280,572025879736918076),(1284,572024230804594735),(1285,9408979022453853921468),(1288,522476387627212836),(1293,1491063),(1297,4280113054993441464356),(1300,572025876515348536),(1301,4612172464368527114300),(1303,562985691509096479),(1305,120960574570655),(1306,35667370430758766609096745),(1307,3726494533608876089364),(1311,9408979023553701355727),(1317,3726535067654991265837),(1322,119860593524822),(1325,132506654990502),(1329,633902378211985201893505482950),(1330,9076883579334148350118),(1332,3837386691973973729321),(1335,4161200181),(1340,8818075149170713075750),(1343,6442696732),(1351,563017030878896181),(1355,126458804101254),(1362,9408979015304142626978),(1376,4280153591239049781284),(1380,14765695109),(1381,62129655554115),(1384,1153061706366836926),(1386,562985691240456221),(1388,562985691710423093),(1390,1108018014988288207),(1391,1148545463832297679),(1399,382841706145816605),(1407,9445881514501254660255),(1415,1080994217999245484),(1416,9335137996365948010660),(1419,132506722099396),(1423,292764215905869853),(1425,572022028224618549),(1427,69827377872990),(1428,4169459613797343305769),(1432,127558852673743),(1434,132506722246852),(1436,1040435979809603750),(1437,2066274051777483743252),(1438,4685936901221731721257),(1444,9445881521099398504638),(1448,562985691710423069),(1451,9445881521098123124919),(1452,4353710857011702718502),(1454,463926292795170823),(1456,4169256928723025199145),(1458,4612194960923569881133),(1461,631425893596686128687860695199),(1464,12952797212),(1467,14905446628856175190060),(1471,1157565304919687264),(1475,563009333223759925),(1477,5192928284126082183797983338430668),(1480,77380661380295180246335647),(1481,105007723020344),(1482,15100018716),(1484,77380661420849021262028934),(1489,633901773896676373164203933905),(1493,1144040764491153513),(1495,508942495577776145),(1497,8744499848655498158178),(1503,74357830281905344559308966),(1510,127558785466502),(1512,69823350890549),(1515,4685981958110806810655),(1523,572013781887410217),(1528,1080989269927731296),(1529,1071984270166843558),(1534,9445872508951737245872),(1538,127557308047429),(1552,1080989265364328476),(1560,127008962683044),(1564,123160269267102),(1565,122406174444905658178387972),(1567,544757996422839463842226282537),(1575,9002970482455782809766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743904 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc025c203108d 0x16c0064037859a 0xeb439381a980c2 0x16400642cd9092) (w 0x12c16642f180ba 0x2c5c5f8404b908e 0xb745e642cd88aa 0x2dc3ce82a30592)) (q (w 0x12c00482cb059a 0xb43ca88470452 0x2618180770f3e 0x119c10282290211) (w 0x35c023879c8097 0x12c39f8467040a 0x119c1028046859b 0x240258846808f))) (q (q (w 0x1dc3cf802d0f2a 0x122c17f4009806e 0x2f41c381e50272 0x10340778a691282) (w 0xbee16e89428273 0x1e6423381390f2e 0xb43ca85490b7e 0x13cc19487850ad2)) (q (w 0x1cfc0fe803706a6 0x1b0217fc0090022 0xb7c165876900f2 0x158c16482bd05ea) (w 0x1e4058430186a6 0x1c9c38282b700c2 0xdc363830105fe 0x150c2d540378012)))) (q (q (q (w 0x67c05c82bf03b2 0x85c24985631392 0x105c21040b1816e 0xdf42bb82bf0a86) (w 0x2dc10b80b10746 0xdc3ce8bf10926 0x1dc3cf80090ac6 0x1f3401687950a92)) (q (w 0x1dc166879e8013 0xbaa01bc02d0f2a 0xb141ae80dd05ca 0xe5c61f40b192f6) (w 0x116c058859716ae 0x1e742f082050466 0x1e5c025873f008e 0x2c601687950f3e))) (q (q (w 0x9fc0588ad1065d 0x1cfc2f086b30e4e 0x1e54023804b0f3a 0x1e7c1198037005a) (w 0xde03b80090cee 0xb43ca8205187d 0x376294845e8163 0x2c406e84eb036d)) (q (w 0x2dfc3598727011e 0x1e5402582fd0e7e 0x1dc3cf802d0466 0xdc22a80090cee) (w 0x1b6c08881f2806f 0x6fc15b80610b72 0x2c62b180110af6 0x2c4393893f0271))))) (q (q (q (q (w 0x2dc3ce84710f2e 0xb42a3822f0f2a 0x1e1403b85690f3e 0x81c33b85bf0f32) (w 0xdc008873f0012 0x29a439340dd88aa 0x1dc3cb80b1081a 0x95c480411188ce)) (q (w 0x60c2cb8397052e 0x14344bd810b0aee 0x124408884d9096e 0xafc16282d31456) (w 0x194c1b282f505e6 0x119c05b84530f3a 0x1e7c016822f0f2a 0x1cfc10380dd00ee))) (q (q (w 0x2433b80370022 0x89c46840378f9a 0xb2406a82f081bb 0x1e5411780b70f3a) (w 0x19dc03b802d0f3e 0x1dd421d80370012 0xc22088c6970f9e 0x44421d8813005a)) (q (w 0x240429d87e88223 0x20c02e80810036 0x1762bc85bf00b2 0x20617081050899) (w 0x14fc3f480590035 0x15e42df820d0896 0x17200dc4d90102 0x4a4460405d8526)))) (q (q (q (w 0x158c56e865f12f6 0x6c073805d0a56 0x1dd403b805f0e4e 0x1a5c5f884d90fa2) (w 0x15fc01b84550af2 0x158a041c1110f2e 0x6c02e80e703da 0x17c39380b70f3a)) (q (w 0x20c3cf8337045e 0xb43c280770f2a 0x1a5c08887970f9a 0x17601b80090cee) (w 0x258414681bf03e5 0x32407b818302a2 0x8bc4c987270206 0xcdc2bc80770f3e))) (q (q (w 0x3544ca40838cee 0x1c12094c6c70223 0x2dc3ce413981a2 0x264c39381290592) (w 0x1e7c11780831026 0xb43ca867700ee 0x176004805d006e 0x1f32041c2c917f9)) (q (w 0x2fc405b405d80ba 0x1dc3cf82330f3a 0xb43ca80110cee 0x56453c850a8253) (w 0x3dc09780e501ce 0xb243cb881301aa 0x4a406b85e10356 0x1f342b4802d0f2a)))))) (q (q (q (q (q (w 0xdc00880090f0a 0x1fca004c05d0e7e 0x1e7c00487a10fa6 0xde39f878500ee) (w 0x204c02ec103035d 0x1e5422a846717e2 0x50c0e280ce81af 0x3240d2819d01ca)) (q (w 0x33e19b810301ee 0x24743ce82c90221 0x4436380cf0f2e 0x1a5c1f380770f3e) (w 0x1c9c00487a100be 0x1e143e6802d006e 0x8cc5b840e58e7e 0x35c07282050212))) (q (q (w 0x1e7c3ca80370e4e 0x443e68077005a 0x239c3cf40378e7e 0x17c3c280770d2e) (w 0x35e01b80090f42 0x1f6424e86e30831 0x51c29081bb02da 0x244c40a81e903ca)) (q (w 0x161c2a4826303fa 0x1f94085839e81cb 0x6cc073830714b6 0x158c13181e903ca) (w 0x223420a8a8e8223 0x204c32f81110452 0x161c072845517e2 0x1e143e680770f3e)))) (q (q (q (w 0x7f406c87950a92 0x1e643ab80d70e4e 0xde01b80090f42 0x32206bc0d103ad) (w 0x4ba072c12f0226 0x34c3ad4111834e 0x40c19880f68227 0x51e0d8830e8253)) (q (w 0x6340c28b7716b1 0x40c186842282db 0x201c2458012830b 0x103426785c30fda) (w 0x106a009c5870ada 0x6762a9849f018a 0x16cc2ea831b0a31 0x15742c884af054a))) (q (q (w 0x69605c8124833f 0x20616484d90101 0x3fe19880ff177d 0x3c00a80190019) (w 0x560ba812c801f 0x12f400cc89f0d9d 0x9c3ee417589b2 0x23b41ab800e835f)) (q (w 0x1ae419881ab0f6a 0x12cc28741ab89b2 0xfa400741b786be 0x5540ac812e8377) (w 0x934066859e82ab 0x99c12a41c58aba 0x16442ae85f7038a 0x24c3db41c58536))))) (q (q (q (q (w 0x67e0cf800e83db 0x8ec106c1a1025d 0x24b211dc0d30562 0x66c4f1424d82c2) (w 0x261c8800884cf 0x13b213fc0990f8d 0x8240d98257127a 0x15ec04c87c70aae)) (q (w 0x9d214bc5db0406 0x2bbc14287c70136 0x24434a8297123e 0x9fa04dc38d0f1e) (w 0x26c06ec92d01ba 0x58406e409b8406 0x1f3404d838d0406 0x30ec5bb409b9192))) (q (q (w 0x89c14c81811352 0x66c041877e81bb 0xd040e380a104ea 0x82414f82570306) (w 0x15ec04c87c7044e 0x244349875d0e46 0x80c3b985db00da 0x141c050864e8107)) (q (w 0x10b426041818406 0x144c09781590642 0x177c59a89610306 0x6043bf83610592) (w 0x20c3c080990f8e 0x606048869282b3 0x26c39d81590f99 0x44606681108137)))) (q (q (q (w 0x1abc12a813703bd 0x24434a87c5042e 0x15740e28709123e 0x232403985db0b22) (w 0xdd42a54159802e 0x56449684930f8e 0xe3400b878709e6 0x50417941598132)) (q (w 0xd842ef8161166a 0x1e1c0ac878f0592 0x1e241c688c9002e 0x26c1c680090efa) (w 0x116400b87868283 0x26c0a0838d0fb6 0x71604c87cc8283 0x34c064803501c9))) (q (q (w 0x95201ac09b0646 0x7642ed8591019a 0x6cc10b87810d92 0x98435e899316a2) (w 0x1cec39181fd006a 0x1a4c0e286730ee6 0x50404d87cd0122 0x16241d982ae806b)) (q (w 0x3442fa40cd81d6 0x7bc0a9812481d7 0x130c32c85ce82a7 0x54c0f980e7087e) (w 0x3ac2fa80d70d8a 0x6fc0898777081a 0x26c3e680350af6 0x1dfc22e85670d7e))))))) (q (q (q (q (q (q (w 0xd60e281410ef2 0xe6064803901c9 0x34c4c288530eed 0xaf415f80390172) (w 0x1de43e68361166a 0x26c01a82c90282 0x177c5cc82bc8073 0x68410987cd06c2)) (q (w 0x15ec075812f00c2 0x50435f809b0072 0x2201ac0350592 0x15ac39540398146) (w 0x28c01a409b8ace 0xe142f740358f9a 0x396412861f043e 0x13a059c4930165))) (q (q (w 0x32407b8151051a 0x9fa027c103066e 0x247c0da82030aae 0xa6c01a8009009e) (w 0xaac09440eb9192 0x40c21c8b390506 0x6da089c4d90662 0x173409a8701034e)) (q (w 0x15e4081844b0a72 0x4d62ef833109b2 0x298a01cc03901d5 0xfc0bc40eb8af2) (w 0x10d407f8adf0286 0x101c0698561058e 0xcc42bc85bf081e 0x5643c7403f8102)))) (q (q (q (w 0x206004838d0072 0x3fe2ef8a3f033d 0x55a01fc29b007d 0x177c1c688c900e6) (w 0x1b34007835f02ea 0x1ae42ef80ff007e 0xa6c04084d90662 0x2401c80350af2)) (q (w 0x13a01cc0390022 0x20f201fc0350536 0x13e01c87cd0106 0xfc39181f90759) (w 0x20601c804f0f02 0x2e1c09e83130c19 0x124c5258a2b14de 0x1f9c05687771342))) (q (q (w 0x1dec15c888d0046 0x6d40fc877f0a9a 0x1c8c04087810452 0x13c01a8337007e) (w 0xfdc01c883f0072 0xaac44e404f8f9a 0xfb446a87fd01d6 0x1ae419884d90af2)) (q (w 0x44c39140818bbe 0x6ac39d87730eba 0x13c04086930bbe 0xe414d80350f9a) (w 0x85c3e28692809f 0x15540dc822b16d6 0x13c01a829b0aba 0xfc39181fd0f9a))))) (q (q (q (q (w 0x2d443c040818072 0x1f1c34982610102 0x1f340fe80990122 0xfe01c803f0e46) (w 0xe401f80110e75 0xec39e4039809e 0x2d84248807e807f 0x274c261825709f6)) (q (w 0x13e2ed81971376 0x13ec248814d0501 0x13b4462817d0986 0xfac0dc85db032e) (w 0x1f6c230857b009e 0x1cf43c78039040a 0x2d8425c807e8103 0x1c040408257106e))) (q (q (w 0x81414d85db009e 0x1f6c230873d0f1e 0x9d2027c57b0072 0x81446c807f8142) (w 0x247c027892d0452 0x241c680a30e7a 0x1df43ed89c30072 0xa02027c039040a)) (q (w 0x29a040c559096a 0x2643c387c700ae 0x81403681c70102 0xe340dc85db08d2) (w 0xa7a02bc5550072 0x24b41148197040a 0x2405180570e7a 0x1440278039071a)))) (q (q (q (w 0x39c4138118809f 0x95202bc1bf03e6 0x15742fb880b0516 0x152a040c5db0b22) (w 0x20449683750926 0x5c3c380990cea 0x28c027829b0e4a 0x90a027c38d0012)) (q (w 0xe34051873d032e 0xe40048027009e 0x20e1998b28809f 0x1eca027c04f00a1) (w 0x15ac0ff81b50b8a 0x29e04c867280a3 0x16d4214842d05e9 0x176c04085f70b3e))) (q (q (w 0x20603681c90b22 0x1b24040848d0e45 0x24434980a712c2 0xa6c3c0883d032e) (w 0x1f34013804f0efe 0x2642a240818072 0x20fc013829313be 0x1f341fb877f0072)) (q (w 0xb6a027c04f0102 0xd3a040c32b0106 0x51c4c4408391fe 0x1864040838b07ca) (w 0x3bc07681070c12 0x230c28f852301d2 0x1c72040c21d0d7a 0x4f42fe40ad8022)))))) (q (q (q (q (q (w 0xe34126804e81d7 0x54406f413d8012 0x506013829e81bf 0x2d2427884710031) (w 0x661b085df09b2 0x50410b822900ad 0x95c09e87250af6 0x241c68039004e)) (q (w 0x13c1c684f3009a 0x136451a87da80af 0x98434a8aff0986 0x15ac02785df04ae) (w 0x15c0268039004e 0x13c004838d09e6 0x118400c87da80af 0x15c02780390536))) (q (q (w 0x9c14e82570012 0xe3402680390012 0x1d0202bc04f09e6 0x65403f413d8022) (w 0x13400480570072 0x2602784f3071a 0x1b7202bc16d0741 0x1fe2bd80ff07d2)) (q (w 0x91a07fc261035d 0x193432741418452 0xa6c03f80a1014e 0x13c3e680090072) (w 0x264229867280ff 0x1e043e680a10c9e 0x2401c820700fe 0x24407f869280ff)))) (q (q (q (w 0x1fc39187cd0072 0x284096407f8012 0x11c400c8173113e 0x1de426c836109e2) (w 0xa6c3e685df00fe 0xa4c004804f0072 0x263e68009107a 0x6610181f90e39)) (q (w 0x197a01cc3b9001d 0x8a446d404f8592 0x3fe0b386b080ff 0x1752096c29b0285) (w 0xa6c4ca41438536 0x56614d895e828f 0x2a920b3c29b0ff5 0xa6c11f416d8536))) (q (q (w 0x5e614d862482e7 0x7320bec29b1465 0xa6c360419f8536 0x6ae14d8236834f) (w 0x92a0d7c29b1721 0xa6c11d41b78536 0x44e14d81128373 0x33a0a9c29b02a5)) (q (w 0xa6c0ba40cf8536 0x4d614d813482eb 0x112a0e2c3bd001d 0x71e2078103061a) (w 0x8e20b9c1730fed 0x55412a41cd8782 0x164419b816d1416 0x14d461c89f882ab))))) (q (q (q (q (w 0x1fbc02a89710542 0x125c0a740558b22 0x13f41d384cc829f 0x6641a685a9017e) (w 0xf740cf40bf88ca 0xf2c0b9416d8796 0x20942c5888a82e7 0x13ac3cd82f4833f)) (q (w 0xd9456482cb0552 0xf7c034839483bf 0x7be2728bf280d3 0x3c62a983b101e1) (w 0x74e0e7823103a5 0x1eaa0ffc02d0f51 0x227c1464209805a 0x71a109c15b09be))) (q (q (w 0x1c7c3d741c78afa 0x1a040128674843f 0x10f4018843e8457 0x166c01287c28063) (w 0x7a60da81e88463 0x1cca026c04d0f25 0x4fc3a54237854e 0xe61e38038827f)) (q (w 0xce39e80330e49 0x8ee3bb81850e45 0x45e56f84e5022d 0x1acc05c8c310f51) (w 0x1e2a11fc54d111a 0x242cd424385d2 0xe34012883c848f 0x1c02125c0771086)))) (q (q (q (w 0x176c0e4840909a6 0x9406d879300da 0x1e0a036c24700ee 0x1ac007424d8012) (w 0x22c33f4255822e 0x17e40dd42758d42 0xf0404586a5039a 0xed411c41bb89a6)) (q (w 0x198436683ed001e 0xb2401681bb0d06 0x7120ddc4d304ea 0xb411c86cd076a) (w 0x22c33c41c58592 0x2421841cd8d32 0x254c165800c8473 0x2da13ac2c9166a))) (q (q (w 0x15343ac427f8452 0xf6453281ac8503 0x6b6081857d0f1e 0x2cd2141c78908aa) (w 0xdc3c783d90052 0xa1622a81030192 0x1cf433d82bf01e1 0x1eb404c80a3166a)) (q (w 0xa0c14287970ef2 0x25741ec40f188aa 0xa1410f42838f1e 0xa1416080f0850b) (w 0xa16231878681e3 0x24145c4ef01ed 0x61419f8037015e 0x1e24057c103038e)))))))) (q (q (q (q (q (q (q (w 0x115407884f3050a 0x1ae4135879281e3 0x251439e82dd001e 0xab401b87250146) (w 0x9243c8804f01e2 0x21020c2c0f1006e 0xdc392879304d6 0x3c40c28009055a)) (q (w 0x1e440b08842830b 0x1e3c0c28161806e 0x926156826a830b 0xbca0c2c1850f11) (w 0x166a14bc2dd06a2 0xb4004884117a2 0xa1407880370e4a 0x1cdc34a40f1830a))) (q (q (w 0x17c33a8793030b 0x28c39e8099026a 0x1ae4027800e826b 0x1c9413587930012) (w 0x28c14b873d026a 0x1e3c3c48331055a 0x4d6160878f02c2 0x1cdc40d426b806e)) (q (w 0xb04421828f050b 0x2f44392428f806e 0x1e42147c843051e 0x1e1c279827f095a) (w 0xdc14787930012 0x3c613580f11086 0x2ba135c2291401 0xb040f440af861a)))) (q (q (q (w 0x13cc3c480af0e4a 0x22057c0f1026a 0x21040578793005a 0x1a32057c03701e2) (w 0x564078c09111ce 0xcc413a8b350016 0x9d2005c0af006e 0xdc005873300b6)) (q (w 0x1a82005c0af004a 0x1efc02f813591ce 0x2bc012800b0e62 0x1a4c2d681288017) (w 0x2c3bf891f00be 0x2e057838d0406 0x211c1f1807f1219 0x28c3aa874b0192))) (q (q (w 0xcc401b80250206 0x566051871c8253 0xdc18a80370252 0x2324198805c8253) (w 0x2c094877f123e 0x9d2005c0af071a 0x28c347805980b2 0x2f44051874b0fa6)) (q (w 0x2bc012800b006e 0x1efc124816880bb 0x2c057802500ba 0x2c7c04881f480bb) (w 0xe34124892d014e 0x2322094c0af006e 0x4a441f41e98146 0x2bc1c6800b00ba))))) (q (q (q (q (w 0x9a402f86988017 0x171c17184931136 0x17627982ad0452 0x17c32e84890d45) (w 0x9402e87330142 0x17610180af006e 0x2bc02e826303ed 0x28c02f868e80bb)) (q (w 0xb2c0a68c4e8253 0x3dc0a8875512ee 0x40c05180a10192 0x13cc01b8159066e) (w 0x5460488036829b 0xdc0a880a30d1d 0x1740a6897900ba 0x1a4a02ec00b015e))) (q (q (w 0x40c02f80f70b5a 0x8da0a6c3370406 0xe34135814d17a2 0x1743bb883f015e) (w 0x2e057838d0016 0x40c089813b0191 0x5d40ab405d8662 0x1364366800f06be)) (q (w 0x1cd435c85df0af2 0x44e101833100ba 0x7cc0d981a5039d 0xa7c14c818304ae) (w 0x1cc42bc82290206 0x153408987c10f7e 0xeb435241138406 0xb7400786b90462)))) (q (q (q (w 0xe341268945009e 0x164126414d8406 0x2bc01b838d0016 0x9340128113029a) (w 0x2bc01b838d0016 0x263c0a886a080b3 0x15a408981e300b2 0xe34005824d004a)) (q (w 0x16610180af006e 0x8dc394899d04fd 0x1db4438411389e6 0x80c19b809901ee) (w 0xe3412680250206 0x2441d68698829b 0x80c012899f08c6 0x9340a6811309e6))) (q (q (w 0x9fc3514157871a 0x55c35e81510d32 0x1640a68113036a 0x2c12680250406) (w 0x1660578037071a 0x1d3416e86b9001d 0x9340518945009e 0x28c317414d871a)) (q (w 0x2dc1198b9482af 0xdc01287410e96 0xdc0b480a3015e 0x93402c814d02ae) (w 0x2bc01b838d0016 0x16608285828017 0x17d2082c02d0015 0xcfc145814d92ba)))))) (q (q (q (q (q (w 0x247c11d8103038e 0x55e004830d0826 0x55c0048bd10f05 0xdc1c681050016) (w 0xe34082883f015e 0x25b4172400b815e 0x177c0e282f30426 0x4161b082c9009e)) (q (w 0x1ec408288790f59 0x17c32b869b11ce 0xdc3ed871f0142 0x2c10f82290406) (w 0xbc434d4157815e 0x566395821f0fa6 0x1ec40e2896d152d 0x13c17980d502b2))) (q (q (w 0x1f6c38f83610592 0x56605780370016 0x5643d689a3016d 0x87c11487db02ae) (w 0xbc20acc00b0f46 0x1d74140869b05a2 0x5640ab872b036a 0x1f6c10f82030452)) (q (w 0x2c27480af0016 0x118c13f400b806e 0xcdc3c38725035a 0x60c02f8286815f) (w 0x80c392810301ee 0xe745644157866e 0x1743c981ef07b2 0x1c943c881570206)))) (q (q (q (w 0xb41bb8337015e 0x17621d800b071e 0x10ec057c38f0015 0x5665e8805c82af) (w 0x45c01c8ac910c5 0x80c5c9807b0f26 0x17411382cf044e 0x2b7c0854175866e)) (q (w 0x19d443788350a7e 0x5d63c9833702ea 0x3a0d2c463016d 0x225412b81171182) (w 0x1742b5801b01ce 0x13640278579066e 0x6c4dc86948037 0x6943c787930406))) (q (q (w 0x1e1c0ba87910452 0x203a00dc05d005a 0x2954042808705ba 0x21626c825500d6) (w 0x19d404287c50d29 0x6943c7804f0036 0x1e1c0ba87910452 0xb402e82030f26)) (q (w 0x10ec005838f066e 0x17740aa401b82b2 0x8cc0d2405d8ab6 0x134279805d0f22) (w 0x19d401687870f26 0xe3c00d873d012e 0x4ba02ec43b0016 0x6c39e40858276))))) (q (q (q (q (w 0x82c34a408782ae 0x55c02e8087011e 0xb4067872480bb 0x6c0ab805d0e7a) (w 0x10ec418800a8037 0xe443c1401b8036 0x244347405d8012 0x26a402980f4810f)) (q (w 0x21c1278b950c6e 0x5dc19c840d033a 0x7e41bb82ad0e8a 0x732067c02d036a) (w 0x3d601681bb016e 0xa7c095814505ed 0x7b401180f500a6 0x15344a3875d111a))) (q (q (w 0x8a40da81f9055a 0x6c01280af019e 0x1b341f487a48047 0x11644d181c5009e) (w 0xdc01184551756 0x2bc016801b071e 0xe3c0a84023804a 0x8c3a5875d0d46)) (q (w 0x28c01b4023804a 0x8e1c78023015f 0x39c09381830169 0x2e416488b701aa) (w 0x8a413f888d0f1e 0x1e1c22c81b50e7a 0x15340118789005a 0x37205ac1f90036)))) (q (q (q (w 0x7e40da8a4b055a 0x1ab410b818a819f 0xdac15f82610a4a 0x5e441a837d0d2a) (w 0x156c067822b0796 0x1e2c39e80b50f22 0x1e1c22c840d0d6e 0x1df40fc854d005a)) (q (w 0x6c0118789036a 0x95c33e8124816b 0x130c27f85d30306 0xf4c072821b092a) (w 0xe8c1fc810107a2 0x1e442ad85dd00aa 0x2e4062834d0166 0x27c4d487b30ca2))) (q (q (w 0x3cc34a88430146 0x134047867509e6 0x1adc05a8293012e 0x1e243c38459081a) (w 0xb401187930f16 0x1df415681f9036a 0x31c06640238036 0x21840af8903041e)) (q (w 0x1fc3a48493081a 0xdc4238105172a 0x1d2c0bb8339071e 0x1d0c3a2874d0e3a) (w 0x9401183770036 0x2a5c1794055805a 0xdc0e2836112da 0x1cc4164804f071e))))))) (q (q (q (q (q (q (w 0x8c00d87350226 0x2ce02a802d004a 0x1a0c0cd81050cfd 0x21205ac0990c82) (w 0x2161bb82c9020a 0x39c15d84010bd5 0x18e426a82d50882 0x1034018860b0986)) (q (w 0x1e9c3e08a2f0322 0x2082062c6a10cb6 0x2d404280c504fe 0x95c0b2818303da) (w 0x940118299053e 0x2c1148203005a 0xe3c01b805f0142 0x2cc00d877d00aa))) (q (q (w 0x2eac08289a2810b 0x2cc1c78037010a 0x21601680250036 0x1972059c0d5028d) (w 0x2640508681175e 0xb243df838f006e 0x15404282370166 0x15601280230036)) (q (w 0x28c042c38f006d 0x5ca02ac055016b 0x10444ea40c58ab6 0x42c348896f04a6) (w 0x23141a082190a02 0x89c14c825713a6 0x172c2ec80c50cea 0x156c39e82030af6)))) (q (q (q (w 0x7542eb40c78b22 0x2b2426184f70746 0x1a5412d83d90062 0x64c12b8651011a) (w 0x89c4b082990336 0x1b42c8816d0cea 0x1e3c13f81630f22 0x1e1c22a82c9081a)) (q (w 0x1cf4101802d0166 0x6c3c4878b0efa 0x15439287930af6 0xda417640318046) (w 0x168c275406d85ca 0xb2c564809f00da 0x13435d84f3012e 0xa4c03080a300b6))) (q (q (w 0x1543c987250062 0x2b62011c01b0046 0x64043803184c6 0x8c1c780370fa6) (w 0x154078871c80ab 0x2d4011838f006e 0x8dc5e8874a80ab 0x25e4351808f004a)) (q (w 0x940118055046e 0x1d2416480b280ab 0x2c09483e7123a 0x6c011838f006e) (w 0xeac217406d80aa 0x6240c8825d093a 0xa7c14c85c71216 0x1a641018587055a))))) (q (q (q (q (w 0x239c34e86610c86 0x28402f807f00da 0xe3c00580370132 0x2d402a8023005a) (w 0x1a0439b86a28017 0xe3c01b809900be 0x154011874b0406 0x2e05a80250016)) (q (w 0x15613182290d59 0x1b602f897f0d29 0x15439282290406 0x19d202ac00b0046) (w 0x1cf440e80970da2 0x156005802300aa 0x6c011877d1645 0x1a541ea836680ff))) (q (q (w 0x1fc39e8843011e 0x2c01185bf03f2 0x8c101828480ff 0x8dc3c8816d0cea) (w 0x23e005805500fe 0xf6456483a307f1 0x27c1ea8651069a 0x1cf4421803300be)) (q (w 0x1e4403f8237011e 0x8c2df800b00aa 0x2c01a84308017 0xc446440238036) (w 0x64011800b123e 0x8dc5e888c88033 0x66011800b0032 0xa4c1c6838f107d)))) (q (q (q (w 0x90200cc00b0032 0x2c1c688c900be 0x207a018c0230032 0x26402f87c70e6e) (w 0x2324101838f00ee 0x640058031125a 0x88200cc0b50046 0x64005801b006a)) (q (w 0x26447b87c68047 0x1534114807d0f0a 0xd43c985870ee6 0x7ac00c801b0016) (w 0x1f1a018c0190016 0x1f3404c805f030a 0x1e4c1018023046e 0xc400c801b006a))) (q (q (w 0x2c00c81eb0016 0x661ed83668017 0x2a00dc0a70ee9 0x9435140238c9a) (w 0x261c10f40318d2a 0x1aca01ac00b040a 0x1e443c381790396 0x1db202ac02d0016)) (q (w 0x154012823f0112 0xc40058205006a 0x8dc1bb813f0e2a 0x15601f8792806b) (w 0x2c105838f0f22 0x3b417740778526 0x38c33a80c103a6 0xab42a6802d02f2)))))) (q (q (q (q (q (w 0x1e440da800b040a 0x90c0058273071e 0x15203bc0770062 0x2c03b8123004a) (w 0x2bc01a8293046e 0xb43c34035806a 0x1cf411486b300ab 0x1f2c01a838f0016)) (q (w 0xb44431407787ee 0x12c13087870502 0x153439e81410452 0x1f60da800b040a) (w 0x2234001805314fd 0x8a415c825f04b2 0x8142a681410d7a 0xda03fc1b50016))) (q (q (w 0x14c001408f972a 0x9c4047863700a2 0x1aac15688a1049e 0x1dc03e807f036a) (w 0xd400582050126 0x1f403f80871436 0xdc01a8a1b0126 0x12c055400380ee)) (q (w 0xd400580030e3a 0x154023800a8007 0xa4c0e887d5009a 0x1460168698808f) (w 0x732023c38f008d 0x11c0574053805a 0x1f2c023c0350006 0x274032810880ef)))) (q (q (q (w 0x2c10280770156 0x11c00180350b3a 0x1e3a01ac7cd0007 0x2f44420404782c2) (w 0x2401a859b123e 0x2f4441f40658006 0xe34004859b07ee 0xc48f803500ca)) (q (w 0xd601687728007 0xafc194883301fd 0x5fc07c8881044a 0xc461f837d0216) (w 0x5e41e5883510de 0x19600582050aca 0x2604018c05f0061 0x78c01980650cea))) (q (q (w 0x38c2df87910006 0xdc3b98791006a 0x95c1b680c68067 0x31433a82270532) (w 0xcc3c9804d0076 0xc00582050f1e 0xf62019c7730f22 0x13d4033403587ba)) (q (w 0x181c47785c10c02 0x28dc59d86650a3e 0x8142b2800303c6 0x53a01dc00b0182) (w 0x2fc0cc803d00ea 0xec04f86510b52 0x5fc1ed804904ee 0x3042a6878b055a))))) (q (q (q (q (w 0x2c2b288930e7a 0x38c01a86750062 0xdc3c88003005a 0x434419821e8063) (w 0x14fc08582bf01c6 0x21bc037837d005a 0xf2c2ad800b106a 0xc43c980030456)) (q (w 0xd601987910ee6 0xd201dc02d01c5 0xc43c9803f1126 0x1dcc3c8800b0066) (w 0x19d2019c0990063 0x11c0cb803312c2 0x2c01883f71082 0x91a019c7d10063))) (q (q (w 0x21040cb82051102 0xddc1fb80470016 0xa019c0330062 0xddc019881f00be) (w 0x17c40f40318062 0x81446c40339302 0xd601882290016 0x19d401a80950ca1)) (q (w 0x19d404b873c806b 0x12c3c34035806a 0xf6018800b005a 0xd401886d10099) (w 0x15201fc73d103a 0x81401e803f12c6 0xc401a82330016 0xf44688772807b)))) (q (q (q (w 0x81401880350466 0xd604280318016 0x8ac001872d0355 0x26433c403d806a) (w 0x2c01a804b005a 0xe3c018403d807a 0xf45ca8034807f 0x8c050865c807b)) (q (w 0xf401880250e96 0xc12011c0350146 0xc741d9816b1452 0xc42b487671216) (w 0x126119800b040a 0x17441f484d3001d 0x56c31583170b0a 0x95c132818d0be6))) (q (q (w 0x1445a8896104b6 0x940f685df0122 0xce402482090af6 0xd4084838d0146) (w 0xc401e80230466 0x126001800b040a 0x424024802d0f4d 0x2c10280230466)) (q (w 0x2c01e8893007a 0x12405183388093 0xe3401182330212 0xf400582050062) (w 0xcc00d4023806a 0x8c00487830006 0xd41fb8031071a 0x8c01f883e8007))))))))) (q (q (q (q (q (q (q (w 0xe018838d0006 0x2c00184670075 0xc23380548037 0xc61c780238016) (w 0xce2019c5df1715 0x82412887d30fe6 0x25641b084d30066 0xddc22a802d1256)) (q (w 0xc233801b03fe 0xc401b80230016 0xcc4738208806b 0xd8402f805109a6) (w 0xce4016892b12b2 0xdc01a80ab0146 0x6c0ff80230062 0xc233845506ee))) (q (q (w 0x8e418801b8016 0x257414480df0f79 0x8c01b80470e16 0x1184234892d043e) (w 0xc600d800b0006 0x247c2cd825103d1 0x2c0188023006e 0x119c37a801b0012)) (q (w 0xc600d800b0006 0xdc01884690505 0xce001800b0046 0xcc1c6814d0efd) (w 0xc2348023006e 0x1bd4018801b0016 0x2c00184670036 0xc11e86628007)))) (q (q (q (w 0x5e00180168017 0x9845b2808116c1 0x1a200dc1e30806 0x70a011c36f0756) (w 0xecc44b40318006 0xd61fb80d88067 0xee00180110e79 0x2c44302820d0285)) (q (w 0xf600180d30562 0x1cec1268be70371 0xfe001802d0022 0x10742a2874f025d) (w 0x7f406982b1007a 0x4439d824d04c6 0x2f9c001802d007e 0xb4008873b049a))) (q (q (w 0x1374148403d8006 0x10742f2800b025a 0x1dd2005c003080e 0xfe01a802d0132) (w 0x5c436983fb0a21 0xb7452d810f02f6 0x3c26d835712a6 0xfc2a2814a8093)) (q (w 0xf413187790016 0x4439d824d03fa 0xb43bd877f0eea 0x2e00180350806) (w 0x76a01ac00303b9 0xc0ec403d8006 0x12e00181d6807f 0x6fa028c0030ac5))))) (q (q (q (q (w 0xc2bb40558006 0x19e001859480cb 0x16aa034c0030b3d 0xc1fe406f8006) (w 0x1de001814280eb 0x1b2203ec0030c45 0xc36f407f8006 0x21e00186fc8103)) (q (w 0x1fd2047c0030e71 0xc00840938006 0x25600181668023 0x203204bc0031011) (w 0xc253409d8006 0x29e001841c813f 0x1c12055c0030261 0xc3dc40af8006))) (q (q (w 0x2d600181a68167 0x34a05fc0030a6d 0xc06840c18006 0x31e00181b6818b) (w 0x35a066c003056d 0xc08840cf8006 0x2c600180b081a3 0x4f2069c0030271)) (q (w 0xc05640d78006 0xe00180ea815b 0x5a06ec26103c9 0x2e00580df871a) (w 0x205410e822d0381 0x247a072c14b1226 0xfa005c00b005a 0x246c337403f8366)))) (q (q (q (w 0x61c30440e78ef2 0x4419c40eb831e 0x4439d40ed8826 0x4bc0c1829c81e3) (w 0xc8c06080ed04c6 0x1be43f340c181be 0x39c207846d012e 0x2c06c84f3107a)) (q (w 0x25e01687730182 0x25c1c682011081 0x2e06080d90016 0x5c0fe838d01d9) (w 0x243c9400b8016 0xb40058246812f 0x17d2005c02d123e 0xe34005802d0126))) (q (q (w 0x2b74007400b802e 0x1cf41ea8324802f 0xb63c285bf0e4a 0xd9417a82cb05e1) (w 0x17a4328809388e2 0xaa060cb3d0f12 0xbc402080c50596 0x13c0688089011a)) (q (w 0x1e3c0fe80c10592 0xb439e87250ee6 0xb606280348057 0x85c036404180a2) (w 0xac3b98073019a 0x7f400c402b8e7a 0x6404686948033 0x98c0fe89910ca2)))))) (q (q (q (q (q (w 0x1cf401b802b0e4a 0x1b606983d88033 0x1cc066821713be 0xac00c873d0ee6) (w 0x3200cc0110fa2 0x19404f810b05be 0xae0278ac9057a 0x62027c327001d)) (q (w 0x3142fa4019871e 0x23616480f68113 0xdfc04fc6a70071 0xb1400b40c18a6a) (w 0x1941be853f06e2 0x29a00bc0c1013e 0x943a54065804a 0x30603c8ac8813f))) (q (q (w 0x1ea2068c07501c1 0xda06cc00b01c6 0x2c3c340198032 0x239c048869881bf) (w 0x37c005801901ae 0xfdc02340df81b2 0x9ec41240e18032 0x282419a83e101ca)) (q (w 0x9a444088151226 0x161c2b283a91452 0x1e2c00c81a301be 0x38601d80e1055a) (w 0xea071c2dd001d 0x62070c0e100e6 0x2d4435140e58132 0x98c37c81f50cc2)))) (q (q (q (w 0x239c11b40e781c2 0x32c05340ed8d1a 0x32e01280c7019a 0x17942da8bb300d1) (w 0x1fc2c2851d042e 0x239c497897f125a 0x39c07680cb0d26 0x37c2a48019071a)) (q (w 0x24400c406981c2 0x1a607280690197 0x1f4c05680d30ea9 0x232405380910d1e) (w 0x1a400c8011042a 0x134c07140d381c2 0x123c071c361057a 0x29c473800b0166))) (q (q (w 0x15cc072c019004a 0x22406440e7871a 0x3943ed891f0206 0x24422a838d01ce) (w 0x2cc07140898032 0x4404488c902ee 0x37c00c80d308b2 0x29a044c00b01c2)) (q (w 0x34e1fb80c98496 0x602019c49d0065 0x29c012838d0df2 0x119c03440e38032) (w 0x62034c0df0112 0x39e03480e581a6 0x2112079c0110d1d 0x1c061811b003e))))) (q (q (q (q (w 0x9b430586090c22 0x3bc0a480a9037a 0x10345ae812104f6 0x37c2a48467071a) (w 0x1e2c380e10ade 0x5f2054c0110cd9 0x1d0c26984710092 0x1d12024c0110166)) (q (w 0x1c02440c38022 0x6405687d301e6 0xab407380e10112 0x524009400780d2) (w 0x212c0634013881a 0x4c18583290146 0xbe41378b270046 0x30c156801907ce))) (q (q (w 0x3842b784670066 0x244079401381be 0x1c04c80a90026 0x39c03480890032) (w 0x4e00888c8800f 0xd2003c069000e 0xaf2011c00b01a2 0x2cc2698033809e)) (q (w 0x2c01382c906c2 0xd84202802a806b 0x1942ce80350057 0x7f40764035804e) (w 0x1c00c809101c2 0x1c01a80e08093 0x3ec046404f8032 0x1dc01e40658342)))) (q (q (q (w 0x1a61c6807f014e 0x12402f824501c1 0x9c070806500d2 0x13c02480550032) (w 0xac0194007800e 0xb241b080b309a6 0x13c009402b8016 0x24409a4007800e)) (q (w 0x1c07080190e36 0xaca003c00702d2 0x6413480071322 0x4e03980cb0d2a) (w 0xea019c0c502a5 0x131416b40138026 0x12600c80d3000e 0x29c02f8bd703e9))) (q (q (w 0x4c0248237000e 0x38a024c01901a6 0xfdc064801303fa 0x85c01e404f8032) (w 0x34c59c82570532 0x641c6807f0206 0x87c027823700aa 0x7d201ec0130092)) (q (w 0x65c44080a700be 0x4c003804f046e 0xb4006403d807a 0xf4013806100b6) (w 0x13c11b805501ca 0x4c00c838d00fe 0x40108042805b 0x13fc1a782c3003e))))))) (q (q (q (q (q (q (w 0x189c2fd81e1052a 0x41c30482110c22 0xfdc4828a111446 0x8742a38019071a) (w 0x161c45c88e7045a 0x4c2b7802d0926 0x12a000c00708c6 0x85c000801f8172)) (q (w 0x225c56585c7065a 0x1c06f849308c6 0xb42c380130ade 0x2a404580f28003) (w 0x30c05683110fa6 0xb420180130032 0x6600080df000e 0x280410b80cd01e1))) (q (q (w 0x64016800701be 0x6009838d0002 0x1e5404c8ad50cf1 0x1e0058787071e) (w 0x1c34c80910dc9 0x1ca4005878701b2 0x271404e40078016 0x26c009c72503fa)) (q (w 0x9844c982170876 0x29c01287250d2a 0x31405580868033 0x9403d802190c6) (w 0x412380a70032 0x3c1f780948033 0x176404081af0072 0x40ae402d8b96)))) (q (q (q (w 0xa6410b80128073 0x1c940fe802104c2 0x10ec04d805d0027 0x264c0d140218002) (w 0x26433a822f007b 0x6439280210f0a 0xe609980388043 0x10e1c78099006d)) (q (w 0x2dc33f40498042 0x2d440d9802b060e 0x1442ce82610d7a 0x1984283895a8097) (w 0x167401580910d42 0xe3c01b84590096 0xe3412680190092 0x13e00080070042))) (q (q (w 0x16e02780990f95 0xdc05b802b0e61 0x13c02d8955071e 0xe3412680190b3a) (w 0x4010800708b2 0xd405b8730809f 0x1244aa838f006e 0x642ce804f03fa)) (q (w 0x1c22c838d049a 0x25a003c0010042 0x6a200cc00100da 0x8e4010c0550082) (w 0x1e00080070032 0x3200cc0010f25 0x1f419b808700b2 0x14401880bf0156))))) (q (q (q (q (w 0x1c3d8824d0276 0x3600c838d0002 0x3450d80130011 0xac610804a8027) (w 0x19e41c7803714fe 0x2401280a70086 0x1a6a00cc00b03fa 0x29c3d189a30096)) (q (w 0xc600581fd004a 0x72401883371661 0x134c0598091001e 0x1c404280250056) (w 0x6600480070032 0xae00781c91661 0xe3c01b84d30166 0x1c00c872b066e))) (q (q (w 0x3600680090026 0x2cc19b84d30055 0x1ec401080088027 0xcc06740198002) (w 0x640818b390352 0x1e006800700aa 0x1f22006c0010856 0x6600883f7000e)) (q (w 0xfac1f4865f001d 0x1c39f81c50592 0x9400c81690022 0x934003800d009a) (w 0x85c00f40218002 0x1d0c24980b71582 0x1524279862f0026 0x27c00580070e82)))) (q (q (q (w 0x934003873f0e7a 0x4400080210032 0x4e111878c800f 0x3400383770011) (w 0x2600082b4800f 0x1e3c01680dd0d29 0x9400380ef0e7a 0x5a006c0a70022)) (q (w 0x943c7878908e2 0x1fc00888fb001a 0x8dc0038009014e 0x5e000824c801b) (w 0xe200cc00b0dad 0x2f40f2825f04b2 0x119c3c5840d01de 0xbec3c4401f800e))) (q (q (w 0x3c1948353003e 0x14439e827910de 0x1c50d854f11f6 0x1c3400b8019071e) (w 0x67c49f8788803f 0x194424e85890126 0x65434a820f0b4a 0xa7c4c9816b04be)) (q (w 0x19d41ba83af0532 0x1c2a7878f0f16 0x5c01b8019055a 0x23ec00f838f0e7a) (w 0x1c01b8017001a 0x2e62006c7cb0022 0xbd422281df011e 0x1e405d82a3014a)))))) (q (q (q (q (q (w 0x21c56487eb06e2 0x184146878f03e6 0x2bc01180750052 0x144008805f019a) (w 0x214003857b00aa 0x360068009002e 0x33405880c10045 0x264c229895a8033)) (q (w 0x8c404c8683045e 0x2bc3a687930e6a 0x34013813b0022 0xf200fc0070002) (w 0x1c94023873d06ea 0x86008800d07ee 0xb9c28780150689 0x1f5c09b806f0982))) (q (q (w 0x2440ad84df0d9a 0x72400885df0142 0x2cc269800f07d6 0x35200ac00b000e) (w 0x196c13e82f1022a 0x8bc4c986a108a6 0x543a487310cfe 0x3c0108025014e)) (q (w 0x2cc008802709a6 0x1c00f800d0132 0x10140f840158016 0x36c20f828d0162) (w 0x2bc063802300ea 0x264028801500aa 0x1c006801f07ee 0x212c383400d802e)))) (q (q (q (w 0x4ec057401580a2 0x15a00fc0010f06 0x24fc01782d90c2e 0x3bc05e811d13da) (w 0x1e1c2a4878b040e 0x18a010c00b000e 0x99c24884c30a06 0x8e003859109c6)) (q (w 0x194413e839d02f9 0xa7410b82570046 0x65c27980a7053e 0x1c2bc820708d2) (w 0x194413e800e8047 0xdd4271806b10de 0x1e2401180b70926 0x1e1c24686950042))) (q (q (w 0x11a40cb82930e4a 0x2c0038a1b040e 0x240068037071e 0x8623480068013) (w 0x8e14f82170199 0x1c103800d032e 0x14400c40098012 0x93200cc00700aa)) (q (w 0x3f2004c0010012 0x1e4c2a482310036 0x1eec3d5801f0e6a 0x24013800d0042) (w 0xa600580070002 0x19c5d18b0f05e9 0x176c1df875f0b22 0x2da015c00b00a2))))) (q (q (q (q (w 0x843c3809906ea 0x1094001402d8016 0x1441683a300a6 0xbcc1e182d3016a) (w 0x7ec00d801d01aa 0x65c01080ef023a 0x2134279843b022a 0x72426980270ace)) (q (w 0x2c00080070166 0x1ca44aa80b68007 0x269c01080990006 0x13cc21d81150056) (w 0x29c01680070016 0x10ec08a82930056 0x64005800709e6 0x159c08a80290056))) (q (q (w 0x2400684f30876 0xa2001c00b000e 0x12b2002c01f07ae 0x11432a40198016) (w 0xb7427285070d32 0x1ca43d186790036 0x4003800b0042 0x8bc00d84aa803b)) (q (w 0xfac00e80b712aa 0x2cc2698099001e 0x400380270042 0xa4c50d802d109a) (w 0x13cc00c89a7014e 0x65c011800b000e 0xc0048027001a 0xe00b8007000a)))) (q (q (q (w 0x1600180850075 0x1d944f681151809 0x1c01084f30876 0x20c27c40098016) (w 0x66407581b10c42 0x42498021030e 0x2e401f400f800e 0x3a40b7811903ce)) (q (w 0x24007811f0362 0x72410b82350652 0x4405980b7002a 0x4c1fb80c300a2) (w 0x1401380990152 0x124c2a480210ad2 0x9405380d7001a 0x1c001824d0076))) (q (w 0x2da002c00b0002 0x3401080cd042e 0x2c00180ad01ae 0xec01280a7000a) (w 0xe000824d0006 0xe3404b400586ee 0x180050002 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h44 h60 h64 h75 h76 h80 h100 h107 h188
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u74 := (R u80 (R u76 (R u75 Z592 75) 76) 80)
  have u68 := (R u80 (R u76 (R u75 Z596 75) 76) 80)
  have u92 := (R u80 (R u76 (R u75 Z597 75) 76) 80)
  have u108 := (R u80 (R u76 (R u75 Z598 75) 76) 80)
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743904 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1405,(R u80 Z2471 80),Z3501⟩,⟨(R u80 (R u75 Z756 75) 80),Z1588,(R u37 (R u21 Z2710 21) 37),Z3959⟩,⟨Z970,(R u101 Z1894 101),Z2887,Z4034⟩,⟨Z1180,(R (R Z2167 u74 74) u108 108),(R u60 (R u44 Z3068 44) 60),Z4122⟩⟩,⟨⟨(R u1 Z42 1),Z1507,(R Z2567 u178 178),Z3668⟩,⟨(R u80 (R u76 Z821 76) 80),(R u80 Z1635 80),Z2773,Z3977⟩,⟨Z1016,(R u101 Z1937 101),(R u57 Z2927 57),Z4052⟩,⟨Z1215,Z2325,(R (R Z3179 u64 64) u190 190),Z4140⟩⟩,⟨⟨(R Z297 u69 69),Z1537,(R Z2618 u179 179),Z3896⟩,⟨Z898,Z1729,Z2804,(R Z3997 u107 107)⟩,⟨(R u85 Z1073 85),(R u101 Z1998 101),(R u121 Z2943 121),Z4071⟩,⟨(R u121 Z1268 121),Z2368,(R (R Z3232 u64 64) u191 191),Z4164⟩⟩,⟨⟨(R u76 (R u75 Z546 75) 76),Z1559,(R u60 Z2656 60),Z3940⟩,⟨Z932,(R u100 Z1801 100),Z2841,Z4016⟩,⟨Z1129,(R u100 Z2054 100),(R u121 Z2981 121),Z4090⟩,⟨(R (R Z1340 u74 74) u92 92),Z2398,Z3299,(R (R Z1340 u74 74) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1449 21),(R Z2482 u108 108),Z3524⟩,⟨(R u80 (R u76 Z804 76) 80),Z1597,(R u101 (R u85 Z2736 85) 101),Z3963⟩,⟨Z980,(R u101 Z1901 101),Z2906,Z4039⟩,⟨Z1190,(R u44 Z2175 44),(R u57 Z3111 57),(R Z4126 u107 107)⟩⟩,⟨⟨(R u65 Z71 65),Z1513,Z2580,Z3756⟩,⟨(R u21 (R u1 Z836 1) 21),(R u80 Z1652 80),Z2790,Z3982⟩,⟨(R Z1038 u68 68),Z1958,(R u121 Z2931 121),Z4057⟩,⟨Z1223,Z2335,(R (R Z3184 u64 64) u190 190),Z4146⟩⟩,⟨⟨(R (R Z374 u16 16) u136 136),Z1542,Z2641,Z3901⟩,⟨Z906,(R u100 Z1752 100),Z2813,Z4001⟩,⟨(R u21 Z1081 21),Z2019,(R u60 (R u57 Z2948 57) 60),Z4075⟩,⟨(R u121 Z1280 121),Z2373,(R (R Z3236 u64 64) u191 191),(R u121 Z1280 121)⟩⟩,⟨⟨Z622,Z1563,(R u60 Z2665 60),Z3944⟩,⟨Z941,(R u100 Z1856 100),Z2851,Z4020⟩,⟨(R u21 Z1140 21),Z2061,(R u60 (R u57 Z3002 57) 60),Z4096⟩,⟨(R (R Z1364 u11 11) u155 155),Z2411,Z3306,(R (R Z1364 u11 11) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1481 85),Z2537,Z3641⟩,⟨(R u80 (R u76 Z810 76) 80),Z1605,Z2753,Z3967⟩,⟨Z985,(R u37 Z1908 37),Z2910,Z4043⟩,⟨Z1196,(R u60 (R u44 Z2235 44) 60),(R u121 Z3132 121),(R Z4131 u107 107)⟩⟩,⟨⟨(R u1 Z104 1),Z1517,Z2589,Z3817⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1672 1) 37),Z2794,Z3986⟩,⟨(R u21 Z1045 21),(R u37 Z1969 37),(R u121 Z2935 121),Z4061⟩,⟨Z1232,Z2348,Z3204,Z4153⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z1546,Z2645,(R Z3908 u107 107)⟩,⟨Z923,Z1758,Z2824,Z4006⟩,⟨(R u85 Z1103 85),(R u100 Z2042 100),(R u57 Z2952 57),Z4082⟩,⟨(R Z1311 u154 154),Z2382,Z3260,(R Z1311 u154 154)⟩⟩,⟨⟨Z671,Z1570,(R u100 Z2679 100),Z3948⟩,⟨Z946,(R (R u100 (R Z1868 u68 68) 100) u108 108),Z2858,Z4025⟩,⟨(R u85 Z1156 85),(R u121 Z2096 121),(R u57 Z3012 57),Z4102⟩,⟨(R u75 Z1387 75),Z2428,Z3322,(R u75 Z1387 75)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1501,(R Z2562 u178 178),Z3651⟩,⟨(R u80 (R u76 Z816 76) 80),(R (R (R Z1629 u16 16) u64 64) u160 160),Z2767,Z3973⟩,⟨(R Z1011 u148 148),(R u101 Z1932 101),(R u57 Z2919 57),Z4048⟩,⟨Z1201,(R u101 Z2311 101),(R u121 Z3144 121),Z4135⟩⟩,⟨⟨(R u65 Z130 65),Z1530,Z2593,Z3825⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),Z2799,Z3991⟩,⟨(R u85 Z1064 85),(R u101 Z1986 101),(R u121 Z2939 121),Z4066⟩,⟨(R u57 Z1245 57),Z2361,Z3208,Z4159⟩⟩,⟨⟨(R u76 (R u75 Z539 75) 76),Z1554,(R u60 Z2649 60),Z3913⟩,⟨Z927,(R Z1787 u36 36),Z2837,Z4010⟩,⟨(R u85 Z1109 85),Z2047,(R u121 Z2977 121),Z4086⟩,⟨(R Z1336 u92 92),Z2391,Z3292,(R Z1336 u92 92)⟩⟩,⟨⟨(R u80 Z713 80),Z1580,Z2686,Z3953⟩,⟨Z962,(R u101 Z1889 101),(R (R Z2880 u64 64) u184 184),Z4029⟩,⟨(R u85 Z1166 85),(R Z2142 u170 170),(R u121 Z3036 121),Z4117⟩,⟨(R u60 Z1398 60),(R (R (R Z2459 u16 16) u64 64) u176 176),Z3352,(R u60 Z1398 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u60 Z1407 60),(R u80 Z2476 80),Z3517⟩,⟨(R u80 (R u75 Z757 75) 80),Z1592,(R u37 (R u21 Z2716 21) 37),Z3960⟩,⟨Z971,(R u101 Z1895 101),Z2888,Z4035⟩,⟨Z1182,(R Z2168 u74 74),(R u60 (R u44 Z3072 44) 60),Z4123⟩⟩,⟨⟨(R u1 Z43 1),Z1510,Z2571,Z3670⟩,⟨(R u80 (R u76 Z822 76) 80),(R u80 Z1642 80),Z2776,Z3979⟩,⟨Z1019,(R u101 Z1939 101),(R u57 Z2928 57),Z4054⟩,⟨Z1217,Z2329,(R (R Z3180 u64 64) u190 190),Z4141⟩⟩,⟨⟨(R Z326 u5 5),Z1538,Z2627,Z3897⟩,⟨Z899,(R Z1734 u36 36),Z2806,(R Z3998 u107 107)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1999 101),(R u121 Z2944 121),Z4072⟩,⟨(R u121 Z1271 121),Z2369,(R (R Z3233 u64 64) u191 191),Z4167⟩⟩,⟨⟨(R u75 Z550 75),Z1560,(R u60 Z2658 60),Z3941⟩,⟨Z933,Z1810,Z2842,Z4017⟩,⟨(R u21 Z1130 21),(R u100 Z2055 100),(R u121 Z2982 121),Z4092⟩,⟨Z1341,Z2399,Z3300,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1462 21),Z2488,Z3525⟩,⟨(R u80 Z807 80),Z1598,(R u101 (R u85 Z2742 85) 101),Z3964⟩,⟨Z981,(R u101 (R Z1904 u69 69) 101),Z2907,(R Z4040 u107 107)⟩,⟨Z1191,(R (R Z2196 u11 11) u171 171),(R u57 Z3112 57),(R Z4127 u107 107)⟩⟩,⟨⟨(R (R Z87 u68 68) u74 74),Z1514,Z2583,Z3810⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1654 u92 92),Z2791,Z3983⟩,⟨(R (R Z1039 u68 68) u92 92),(R u37 Z1959 37),(R u121 Z2932 121),Z4058⟩,⟨Z1226,Z2339,Z3193,Z4147⟩⟩,⟨⟨Z406,Z1543,Z2642,Z3903⟩,⟨Z908,(R u100 Z1753 100),Z2814,Z4002⟩,⟨(R u21 Z1083 21),Z2025,(R u60 (R u57 Z2949 57) 60),Z4077⟩,⟨Z1288,Z2374,(R Z3237 u191 191),Z1288⟩⟩,⟨⟨Z648,Z1565,Z2674,Z3945⟩,⟨Z943,(R (R u100 Z1865 100) u108 108),Z2852,Z4021⟩,⟨(R u21 Z1141 21),Z2064,(R u60 (R u57 Z3003 57) 60),Z4099⟩,⟨(R (R Z1365 u11 11) u155 155),Z2416,(R Z3315 u124 124),(R (R Z1365 u11 11) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1482 85),Z2541,Z3644⟩,⟨(R u80 Z811 80),Z1606,Z2764,Z3970⟩,⟨Z988,(R u37 Z1910 37),Z2911,Z4044⟩,⟨Z1197,(R u37 Z2278 37),(R u121 Z3137 121),(R Z4132 u107 107)⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),Z1519,Z2590,Z3820⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1677 1) 37),Z2795,Z3987⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),(R u121 Z2936 121),Z4063⟩,⟨Z1235,Z2349,Z3205,Z4154⟩⟩,⟨⟨Z465,Z1547,Z2646,Z3909⟩,⟨Z924,Z1765,Z2829,Z4007⟩,⟨(R u85 Z1104 85),(R u100 Z2043 100),(R u57 Z2953 57),(R Z4083 u107 107)⟩,⟨(R Z1312 u154 154),Z2386,Z3261,(R Z1312 u154 154)⟩⟩,⟨⟨Z677,Z1571,Z2680,Z3950⟩,⟨Z954,(R (R u100 (R Z1869 u68 68) 100) u108 108),Z2859,Z4026⟩,⟨(R u85 Z1157 85),(R u121 Z2100 121),(R u57 Z3013 57),(R Z4114 u107 107)⟩,⟨(R Z1389 u92 92),(R Z2430 u107 107),Z3325,(R Z1389 u92 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1503,(R Z2563 u178 178),Z3661⟩,⟨(R u80 Z818 80),(R (R (R Z1630 u16 16) u64 64) u160 160),Z2768,Z3974⟩,⟨(R Z1013 u148 148),(R u101 Z1933 101),(R u57 Z2922 57),Z4049⟩,⟨Z1202,(R u101 Z2313 101),(R u121 Z3150 121),Z4136⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1532,Z2594,Z3854⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),Z2801,Z3992⟩,⟨(R u85 Z1065 85),(R u101 Z1987 101),(R u121 Z2940 121),Z4068⟩,⟨(R u57 Z1248 57),Z2362,Z3209,Z4160⟩⟩,⟨⟨(R u76 (R u75 Z541 75) 76),Z1556,Z2651,Z3914⟩,⟨Z928,(R Z1788 u36 36),Z2838,Z4013⟩,⟨(R u85 Z1111 85),(R u100 Z2048 100),(R u121 Z2978 121),Z4087⟩,⟨(R (R Z1337 u74 74) u92 92),Z2392,Z3293,(R (R Z1337 u74 74) u92 92)⟩⟩,⟨⟨Z724,Z1583,(R u100 Z2689 100),Z3954⟩,⟨Z967,(R u101 Z1890 101),(R (R Z2881 u64 64) u184 184),Z4030⟩,⟨(R u85 Z1167 85),(R Z2164 u108 108),(R u121 Z3038 121),Z4118⟩,⟨Z1399,Z2464,Z3388,Z1399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u60 Z1409 60),(R u80 Z2477 80),Z3519⟩,⟨(R u75 Z767 75),Z1595,(R u37 (R u21 Z2719 21) 37),Z3961⟩,⟨Z972,(R u101 Z1896 101),Z2889,Z4036⟩,⟨Z1187,(R (R Z2169 u74 74) u108 108),Z3105,(R Z4124 u107 107)⟩⟩,⟨⟨(R u1 Z44 1),Z1511,Z2574,Z3694⟩,⟨(R u80 Z827 80),(R u80 Z1646 80),Z2777,Z3980⟩,⟨(R (R Z1036 u68 68) u92 92),(R u101 Z1941 101),(R (R u57 Z2929 57) u185 185),(R Z4055 u107 107)⟩,⟨Z1219,Z2332,(R (R Z3181 u64 64) u190 190),Z4143⟩⟩,⟨⟨Z335,Z1539,Z2630,Z3898⟩,⟨Z901,(R u100 Z1749 100),Z2811,Z3999⟩,⟨(R u21 Z1077 21),Z2009,(R u121 Z2945 121),Z4073⟩,⟨(R u121 Z1274 121),Z2371,(R (R Z3234 u64 64) u191 191),(R u121 Z1274 121)⟩⟩,⟨⟨(R u75 Z555 75),Z1561,Z2660,Z3942⟩,⟨Z934,(R Z1817 u107 107),Z2849,Z4018⟩,⟨(R u21 Z1131 21),(R u100 Z2056 100),(R u60 (R u57 Z3000 57) 60),Z4094⟩,⟨(R (R Z1362 u11 11) u155 155),Z2400,Z3304,(R (R Z1362 u11 11) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1475 85),(R u57 Z2490 57),Z3632⟩,⟨(R u80 (R u76 Z808 76) 80),Z1599,(R u101 (R u85 Z2745 85) 101),Z3965⟩,⟨Z982,(R u37 Z1906 37),Z2908,Z4041⟩,⟨Z1193,(R u60 (R u44 Z2226 44) 60),(R u57 Z3117 57),(R Z4128 u107 107)⟩⟩,⟨⟨(R u1 Z91 1),Z1515,Z2586,Z3811⟩,⟨(R u21 (R u1 Z847 1) 21),Z1659,Z2792,Z3984⟩,⟨(R (R Z1040 u68 68) u92 92),(R u37 Z1960 37),(R u121 Z2933 121),Z4059⟩,⟨Z1227,Z2341,Z3198,Z4150⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z1544,Z2643,Z3904⟩,⟨Z920,(R u100 Z1754 100),Z2815,Z4003⟩,⟨(R u21 Z1085 21),Z2031,(R u60 (R u57 Z2950 57) 60),Z4078⟩,⟨(R Z1309 u154 154),Z2377,Z3258,(R Z1309 u154 154)⟩⟩,⟨⟨(R Z665 u69 69),Z1566,(R u100 Z2676 100),Z3946⟩,⟨Z944,(R (R u100 (R Z1866 u68 68) 100) u108 108),Z2855,Z4023⟩,⟨(R u21 Z1142 21),(R u57 Z2067 57),(R u57 Z3010 57),Z4100⟩,⟨(R (R Z1366 u11 11) u155 155),Z2418,(R Z3316 u124 124),(R (R Z1366 u11 11) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1496,Z2554,Z3645⟩,⟨(R u80 (R u76 Z814 76) 80),Z1608,Z2765,(R Z3971 u107 107)⟩,⟨Z989,(R u37 Z1911 37),(R u57 Z2915 57),Z4045⟩,⟨Z1199,(R Z2299 u173 173),(R u121 Z3138 121),Z4133⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),Z1520,Z2591,Z3821⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1678 1) 37),Z2796,Z3988⟩,⟨(R u85 Z1060 85),(R u37 Z1972 37),(R u121 Z2937 121),Z4064⟩,⟨(R u57 Z1239 57),Z2356,Z3206,Z4155⟩⟩,⟨⟨Z476,Z1550,Z2647,Z3910⟩,⟨Z925,Z1782,Z2830,Z4008⟩,⟨(R u85 Z1106 85),(R u100 Z2044 100),(R u57 Z2955 57),(R Z4084 u107 107)⟩,⟨(R Z1314 u154 154),Z2388,Z3262,(R Z1314 u154 154)⟩⟩,⟨⟨Z690,Z1572,(R u100 Z2683 100),(R Z3951 u107 107)⟩,⟨Z956,(R (R u100 (R Z1870 u68 68) 100) u108 108),Z2863,Z4027⟩,⟨(R u85 Z1158 85),(R u121 Z2109 121),(R u57 Z3014 57),Z4115⟩,⟨Z1395,(R Z2434 u107 107),Z3327,Z1395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1504,(R Z2565 u178 178),Z3663⟩,⟨(R u80 Z819 80),(R (R (R Z1631 u16 16) u64 64) u160 160),Z2770,Z3975⟩,⟨(R Z1014 u148 148),(R u101 Z1934 101),(R u57 Z2923 57),Z4050⟩,⟨Z1213,(R u101 Z2316 101),Z3158,Z4137⟩⟩,⟨⟨Z261,Z1533,(R Z2615 u179 179),Z3866⟩,⟨Z896,(R u101 (R u65 Z1704 65) 101),Z2802,Z3995⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),(R u121 Z2941 121),(R Z4069 u107 107)⟩,⟨(R u57 Z1251 57),Z2366,Z3210,Z4161⟩⟩,⟨⟨(R u76 (R u75 Z543 75) 76),Z1557,(R u60 Z2652 60),Z3916⟩,⟨Z929,(R u100 Z1797 100),Z2839,Z4014⟩,⟨(R u85 Z1112 85),(R u100 Z2049 100),(R u121 Z2979 121),Z4088⟩,⟨(R (R Z1338 u74 74) u92 92),Z2394,Z3294,(R (R Z1338 u74 74) u92 92)⟩⟩,⟨⟨(R (R Z748 u16 16) u143 143),Z1584,(R u100 Z2692 100),Z3956⟩,⟨Z968,(R u101 Z1891 101),(R (R Z2884 u64 64) u184 184),Z4032⟩,⟨(R u85 Z1168 85),(R (R Z2165 u74 74) u108 108),(R u121 Z3040 121),Z4119⟩,⟨(R u60 Z1401 60),(R u80 Z2465 80),Z3488,(R u60 Z1401 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u60 Z1412 60),(R u80 Z2481 80),Z3521⟩,⟨(R u75 Z769 75),Z1596,(R u37 (R u21 Z2720 21) 37),Z3962⟩,⟨Z979,(R u101 Z1898 101),Z2893,Z4037⟩,⟨Z1189,(R u44 Z2172 44),(R u57 Z3106 57),(R Z4125 u107 107)⟩⟩,⟨⟨(R u65 Z67 65),Z1512,Z2579,Z3696⟩,⟨Z830,(R u80 Z1648 80),Z2778,Z3981⟩,⟨(R Z1037 u92 92),Z1957,(R u121 Z2930 121),Z4056⟩,⟨Z1221,Z2333,(R (R Z3182 u64 64) u190 190),Z4144⟩⟩,⟨⟨(R Z348 u69 69),Z1541,Z2639,Z3900⟩,⟨Z903,(R u100 Z1750 100),Z2812,Z4000⟩,⟨(R u21 Z1080 21),Z2011,(R u60 (R u57 Z2947 57) 60),Z4074⟩,⟨(R u121 Z1277 121),Z2372,(R (R Z3235 u64 64) u191 191),(R u121 Z1277 121)⟩⟩,⟨⟨(R (R u75 Z564 75) u107 107),Z1562,(R u60 Z2662 60),Z3943⟩,⟨Z936,(R u100 Z1847 100),Z2850,Z4019⟩,⟨(R u21 Z1133 21),Z2057,(R u60 (R u57 Z3001 57) 60),Z4095⟩,⟨(R Z1363 u155 155),Z2401,Z3305,(R Z1363 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1478 85),(R u121 Z2516 121),Z3633⟩,⟨(R u80 (R u76 Z809 76) 80),Z1600,(R u101 (R u85 Z2746 85) 101),Z3966⟩,⟨Z983,(R u37 Z1907 37),Z2909,Z4042⟩,⟨Z1195,(R u60 (R u44 Z2229 44) 60),(R u57 Z3118 57),(R Z4129 u107 107)⟩⟩,⟨⟨(R u1 Z92 1),Z1516,Z2588,Z3816⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1666 1) 37),Z2793,Z3985⟩,⟨(R (R Z1041 u68 68) u92 92),(R u37 Z1961 37),(R u121 Z2934 121),Z4060⟩,⟨Z1229,Z2345,Z3200,Z4152⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z1545,Z2644,Z3907⟩,⟨Z921,Z1755,Z2823,Z4004⟩,⟨(R Z1102 u150 150),(R Z2033 u36 36),(R u57 Z2951 57),Z4081⟩,⟨(R Z1310 u154 154),Z2379,Z3259,(R Z1310 u154 154)⟩⟩,⟨⟨(R Z666 u69 69),Z1569,Z2677,Z3947⟩,⟨Z945,(R u100 (R Z1867 u68 68) 100),Z2856,(R Z4024 u107 107)⟩,⟨(R u21 Z1144 21),(R u57 Z2076 57),(R u57 Z3011 57),Z4101⟩,⟨(R u75 Z1384 75),Z2424,Z3321,(R u75 Z1384 75)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1500,Z2560,Z3649⟩,⟨(R u80 (R u76 Z815 76) 80),(R (R Z1628 u64 64) u160 160),Z2766,Z3972⟩,⟨Z990,(R u37 Z1913 37),(R u57 Z2918 57),Z4046⟩,⟨Z1200,(R u101 Z2304 101),(R u121 Z3143 121),Z4134⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1527,Z2592,Z3824⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1692 65) 101),Z2797,Z3990⟩,⟨(R u85 Z1062 85),(R u101 Z1985 101),(R u121 Z2938 121),Z4065⟩,⟨(R u57 Z1242 57),Z2358,Z3207,Z4158⟩⟩,⟨⟨Z478,Z1553,Z2648,Z3911⟩,⟨Z926,Z1785,Z2832,Z4009⟩,⟨(R u85 Z1107 85),Z2045,(R u57 Z2956 57),Z4085⟩,⟨(R (R Z1335 u74 74) u92 92),Z2389,Z3263,(R (R Z1335 u74 74) u92 92)⟩⟩,⟨⟨(R u80 Z712 80),Z1573,(R u100 Z2685 100),Z3952⟩,⟨Z957,(R u37 (R Z1888 u5 5) 37),Z2869,Z4028⟩,⟨(R u85 Z1159 85),Z2117,(R u57 Z3015 57),Z4116⟩,⟨Z1396,Z2435,Z3328,Z1396⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1506,(R Z2566 u178 178),Z3665⟩,⟨(R u80 (R u76 Z820 76) 80),(R (R (R Z1632 u16 16) u64 64) u160 160),Z2771,Z3976⟩,⟨(R Z1015 u148 148),(R u101 Z1936 101),(R u57 Z2925 57),Z4051⟩,⟨Z1214,(R u101 Z2320 101),Z3178,Z4139⟩⟩,⟨⟨(R Z295 u69 69),Z1536,(R Z2616 u179 179),Z3868⟩,⟨Z897,Z1712,Z2803,Z3996⟩,⟨(R u85 Z1068 85),(R u101 Z1996 101),(R u121 Z2942 121),Z4070⟩,⟨(R u121 Z1265 121),Z2367,Z3211,Z4163⟩⟩,⟨⟨(R u76 (R u75 Z544 75) 76),Z1558,Z2654,Z3917⟩,⟨Z930,(R u100 Z1798 100),Z2840,Z4015⟩,⟨Z1128,Z2051,(R u121 Z2980 121),Z4089⟩,⟨(R Z1339 u74 74),Z2395,Z3298,(R Z1339 u74 74)⟩⟩,⟨⟨(R u80 (R u75 Z755 75) 80),Z1586,(R Z2695 u124 124),Z3957⟩,⟨Z969,(R u101 Z1892 101),(R (R Z2885 u64 64) u184 184),Z4033⟩,⟨(R u85 Z1170 85),(R (R Z2166 u74 74) u108 108),(R u60 (R u44 Z3060 44) 60),Z4120⟩,⟨(R u60 Z1403 60),(R u80 Z2470 80),Z3491,(R u60 Z1403 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

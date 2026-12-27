import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2569932 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 105563317338136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677861009) (lf 141300197744817) (lf 7584194605)) (node (node (lf 110511187435657) (lf 11274715176) (lf 110511187435657) (lf 110511187435657)) (lf 1044931881915957384) (lf 7315496973) (lf 210014640521278)) (node (node (lf 47832447000599) (lf 15772336214) (lf 47832447000599) (lf 47832447000599)) (lf 62126769446929) (lf 103367511432038939215151174) (lf 3227955)) (node (lf 10478020867438799962132) (lf 35737953542169) (lf 123709890896033) (lf 3539301))) (node (node (node (lf 2483134469) (lf 105563585773596) (lf 2483134469) (lf 2483134469)) (lf 2751766533) (lf 1613893) (lf 132507192058063)) (node (node (lf 927837190414786694) (lf 1638452) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288703013) (lf 16040730831) (lf 3350935)) (node (lf 100615582834823) (lf 132503030800529) (lf 1794139) (lf 3211583)) (node (lf 105014032031895) (lf 35738221977629) (lf 7315431461) (lf 3539313))) (node (node (node (lf 4764803079) (lf 10603749406) (lf 4764803079) (lf 4764803079)) (lf 88859811084653856798556166) (lf 127008023109831) (lf 141303419363537)) (node (node (lf 1812127763) (lf 131953610063926) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 123709085573265) (lf 3408153)) (node (lf 31338296188951) (lf 33538661834773) (lf 53332690001951) (lf 3293515)) (node (lf 53328528793625) (lf 4362592315) (lf 108203214782563297027211302) (lf 3539325))) (node (node (node (lf 22541666164741) (lf 12886237248) (lf 22541666164741) (lf 22541666164741)) (lf 31339370061863) (lf 12175328519692063703106) (lf 974951)) (node (node (lf 3557007381) (lf 15435874371) (lf 3557007381) (lf 3557007381)) (lf 16040583343) (lf 679955) (lf 3211559)) (node (lf 87971199107208) (lf 93696104703966975552176150) (lf 1008928926708908190) (lf 3539287)) (node (lf 88521357631641) (lf 106115691372703) (lf 15638257833) (lf 105562780467216)))) (node (node (node (node (lf 1597573) (lf 117657945423896) (lf 1597573) (lf 1597573)) (lf 8265006124671624741008) (lf 869299194305052832) (lf 892973)) (node (node (lf 1155085) (lf 13087604776) (lf 1155085) (lf 1155085)) (lf 10994736881380318609442) (lf 14832738501) (lf 17248952545)) (node (node (lf 47830836371463) (lf 15772418144) (lf 47830836371463) (lf 47830836371463)) (lf 97318524493969) (lf 103367511432038939215052822) (lf 3473717)) (node (lf 6936696433977169445004) (lf 4228358203) (lf 1153045214564941984) (lf 3457383))) (node (node (node (lf 9463472261) (lf 117658213859356) (lf 9463472261) (lf 9463472261)) (lf 94569074278532) (lf 109964384813188) (lf 1974385)) (node (node (lf 44533509398537) (lf 876596) (lf 44533509398537) (lf 44533509398537)) (lf 7315234853) (lf 16040845519) (lf 3547567)) (node (lf 118208171532435) (lf 8855234388183685070992) (lf 14832853147) (lf 3408193)) (node (lf 8191075032088930599054) (lf 33538661785629) (lf 1603340847549022244) (lf 3506547))) (node (node (node (lf 79187223900077411688054791) (lf 123155906297886) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 100616656707719) (lf 8486466157489704943750) (lf 9445818464107210014896)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 114912724066449) (lf 3522841)) (node (lf 48930482233365) (lf 31339638464533) (lf 6376087639) (lf 3293521)) (node (lf 18143888220177) (lf 35738356146207) (lf 130857454854310) (lf 3441023))) (node (node (node (lf 84122371432583) (lf 1638563) (lf 84122371432583) (lf 84122371432583)) (lf 89464347826477860678582308) (lf 1925325) (lf 7986798647)) (node (node (lf 86321931657349) (lf 1925315) (lf 86321931657349) (lf 86321931657349)) (lf 26941189333009) (lf 5570600981) (lf 3408169)) (node (lf 50029859676187) (lf 104465886920854) (lf 53332689952801) (lf 3375457)) (node (lf 88521357598865) (lf 864796144299262110) (lf 132506789159081) (lf 123154966773776)))) (node (node (node (node (lf 1335443) (lf 15771828248) (lf 1335443) (lf 1335443)) (lf 417827) (lf 1153027620096835744) (lf 7584211047)) (node (node (lf 95118293082253) (lf 126455112319016) (lf 95118293082253) (lf 95118293082253)) (lf 1925293) (lf 6376005711) (lf 3162371)) (node (node (lf 84023517438318590189256710) (lf 131956831289446) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030849681) (lf 122060220711062) (lf 3408183)) (node (lf 1302559) (lf 12685107355) (lf 7315726435) (lf 3285391))) (node (node (node (lf 10000375941) (lf 15771861020) (lf 10000375941) (lf 10000375941)) (lf 56628003282983) (lf 56630687883271) (lf 62129856913489)) (node (node (lf 6493974569610265067656) (lf 12214362166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686285) (lf 62128917192781) (lf 3211529)) (node (lf 118209782210711) (lf 3557187603) (lf 123160135155916) (lf 3547567)) (node (lf 8191210140077751713934) (lf 95507501207548606221221916) (lf 61029942616103) (lf 3187075))) (node (node (node (lf 13355786375) (lf 131951999451166) (lf 13355786375) (lf 13355786375)) (lf 127005875298439) (lf 128107132035209) (lf 9445818463007429755056)) (node (node (lf 29139004465171) (lf 15772155968) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 132506252353737) (lf 3440925)) (node (lf 84628054252196339615170568) (lf 11363464594523139899412) (lf 6376054815) (lf 3424597)) (node (lf 53328528777233) (lf 4228341791) (lf 1908841) (lf 83572547584016))) (node (node (node (lf 110511187370119) (lf 15033720928) (lf 110511187370119) (lf 110511187370119)) (lf 89464347826477860678565896) (lf 1794243) (lf 3113068)) (node (node (lf 17044108140563) (lf 15034024032) (lf 17044108140563) (lf 17044108140563)) (lf 35737416605737) (lf 1531272257321074708) (lf 3162411)) (node (lf 10404369013426501148690) (lf 104465886920854) (lf 1585320401457250336) (lf 3490145)) (node (lf 123705863954577) (lf 35738356228129) (lf 893035) (lf 131951059927056)))) (node (node (node (node (lf 872488965) (lf 10940022812) (lf 872488965) (lf 872488965)) (lf 1351717) (lf 680003) (lf 7584210991)) (node (node (lf 43432789811215) (lf 12214255668) (lf 43432789811215) (lf 43432789811215)) (lf 1532067) (lf 7449862223) (lf 3252619)) (node (lf 118207768879251) (lf 132504104607917) (lf 6510288983) (lf 3522871)) (node (lf 86441664369572614550798358) (lf 35738222026805) (lf 6644342821) (lf 3408241))) (node (node (node (lf 13221798021) (lf 92369580261406) (lf 13221798021) (lf 13221798021)) (lf 30239724199943) (lf 127007486189767) (lf 13577312605488510992432)) (node (node (lf 7674638256168252833928) (lf 123157516910646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218149) (lf 12396716465226540220432) (lf 3178773)) (node (lf 1253401) (lf 33538930286643) (lf 6510338139) (lf 3293511)) (node (lf 35736342749213) (lf 103916332482716) (lf 108203214782563847118798918) (lf 3416479))) (node (node (node (lf 13356032135) (lf 1335348) (lf 13356032135) (lf 13356032135)) (lf 1384489) (lf 1044945627757707400) (lf 811091)) (node (node (lf 29138736029701) (lf 14362001475) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 8855446076609906966728) (lf 3522847)) (node (lf 720660063086346376) (lf 34638307680295) (lf 123710025162911) (lf 3359063)) (node (lf 53330676293657) (lf 96111964126363120197550110) (lf 7584161833) (lf 10939924496))) (node (node (node (lf 92919001325701) (lf 1335403) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289417) (lf 5436448837) (lf 25502253116)) (node (node (lf 30238650343447) (lf 16107765872) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446957) (lf 52232775721031) (lf 3309867)) (node (lf 102815008776339) (lf 35737953558569) (lf 123710025212065) (lf 3391845)) (node (lf 123705863938201) (lf 11806208975238779502624) (lf 1958123) (lf 10939990040))))) (node (node (node (node (node (lf 1106053) (lf 10201096216) (lf 1106053) (lf 1106053)) (lf 123705863905425) (lf 141300197744801) (lf 7584194637)) (node (node (lf 110512261177481) (lf 100066832859176) (lf 110512261177481) (lf 110512261177481)) (lf 1044931881915941000) (lf 14027432133) (lf 210014103650366)) (node (node (lf 30238650327059) (lf 131955757547606) (lf 30238650327059) (lf 30238650327059)) (lf 91880723694654925561987088) (lf 103366625961301253300994070) (lf 3375413)) (node (lf 10478020867438799912972) (lf 31339638497305) (lf 141302345375905) (lf 3359079))) (node (node (node (lf 2483200005) (lf 10469531676) (lf 2483200005) (lf 2483200005)) (lf 3557138469) (lf 630853) (lf 132507192058031)) (node (node (lf 927837191354310790) (lf 14362001460) (lf 927837191354310790) (lf 927837191354310790)) (lf 4094042157) (lf 14966972615) (lf 3416479)) (node (lf 118207768879239) (lf 132504104607889) (lf 6376087579) (lf 3309887)) (node (lf 122606218076303) (lf 4362575925) (lf 1603340847951921220) (lf 3359091))) (node (node (node (lf 2617434119) (lf 13087522846) (lf 2617434119) (lf 2617434119)) (lf 88859811120685952352403462) (lf 127008023044231) (lf 141303419363505)) (node (node (lf 5570224147) (lf 12885450816) (lf 5570224147) (lf 5570224147)) (lf 4228259887) (lf 132505178595473) (lf 3424537)) (node (lf 48930482233367) (lf 29140480991253) (lf 6510338127) (lf 3342667)) (node (lf 35736342749201) (lf 35738356211759) (lf 128108608413863) (lf 3359103))) (node (node (node (lf 22541666230281) (lf 1597475) (lf 22541666230281) (lf 22541666230281)) (lf 31339370061861) (lf 1695949) (lf 974935)) (node (node (lf 3556941829) (lf 15436636262) (lf 3556941829) (lf 3556941829)) (lf 16040452239) (lf 6107619411) (lf 3227943)) (node (lf 87971199090824) (lf 93696104730989123407757334) (lf 1004422578034032798) (lf 3391835)) (node (lf 88521357631633) (lf 106115691307167) (lf 128108608430249) (lf 13087408144)))) (node (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (lf 1335331) (lf 1153027620231151792) (lf 132507057627309)) (node (node (lf 24740957921293) (lf 13423149096) (lf 24740957921293) (lf 24740957921293)) (lf 1433773) (lf 15906480325) (lf 17248952513)) (node (node (lf 47832447049751) (lf 131956428636256) (lf 47832447049751) (lf 47832447049751)) (lf 132503030849705) (lf 103367511432038389123694614) (lf 3506485)) (node (lf 8117288054694580748428) (lf 4094124083) (lf 1153045214564843680) (lf 3506535))) (node (node (node (lf 10000343173) (lf 123155772080156) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 112163408068740) (lf 62129856946281)) (node (node (lf 97316511015049) (lf 1925172) (lf 97316511015049) (lf 97316511015049)) (lf 7315365933) (lf 1712209) (lf 3358983)) (node (lf 118209782145171) (lf 8855301943827497320592) (lf 122060556427418) (lf 3440961)) (node (lf 8191210140627843104918) (lf 4094074925) (lf 1603340847951675428) (lf 3539315))) (node (node (node (lf 9597689991) (lf 126454441230366) (lf 9597689991) (lf 9597689991)) (lf 127005875314855) (lf 110514274869385) (lf 8892402629997261095088)) (node (node (lf 84672462880915) (lf 123158187999296) (lf 84672462880915) (lf 84672462880915)) (lf 4228243471) (lf 132506252353741) (lf 3277083)) (node (lf 84626873552489231146975240) (lf 11363464596172608782372) (lf 52232909938719) (lf 3342673)) (node (lf 35736342732825) (lf 4362592303) (lf 1071984270166769830) (lf 3473791))) (node (node (node (lf 92918464454791) (lf 14362001443) (lf 92918464454791) (lf 92918464454791)) (lf 89464347790445215167578120) (lf 1695939) (lf 7986667575)) (node (node (lf 83572884127876) (lf 16107044931) (lf 83572884127876) (lf 83572884127876)) (lf 62125695688745) (lf 5973254165) (lf 3424553)) (node (lf 10404224882845128286226) (lf 12752183462) (lf 1585320401457315920) (lf 3408225)) (node (lf 106113677910169) (lf 1581121) (lf 15638012073) (lf 126453501706256)))) (node (node (node (node (lf 1597587) (lf 131951596797976) (lf 1597587) (lf 1597587)) (lf 811043) (lf 1597507) (lf 62129856897103)) (node (node (lf 112710479126669) (lf 11275165736) (lf 112710479126669) (lf 112710479126669)) (lf 1433763) (lf 7449747535) (lf 3187075)) (node (node (lf 84023517546408279781031942) (lf 16107044971) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106114751766697) (lf 14899929238) (lf 3424567)) (node (lf 34636831121431) (lf 12819325083) (lf 7047241765) (lf 3309935))) (node (node (node (lf 13221601413) (lf 131951865233436) (lf 13221601413) (lf 13221601413)) (lf 30239321546759) (lf 12027664488512300269574) (lf 62129856913457)) (node (node (lf 7674566190327676371080) (lf 13087719478) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906250925) (lf 53331750395921) (lf 3227913)) (node (lf 118209782145159) (lf 3959873587) (lf 121510666272924) (lf 3162439)) (node (lf 1318945) (lf 106115557187741) (lf 57731273252903) (lf 3219847))) (node (node (node (lf 11208351879) (lf 11274616867) (lf 11208351879) (lf 11208351879)) (lf 6715398561535624495238) (lf 1044949476249747652) (lf 974947)) (node (node (lf 3556941843) (lf 131954281152576) (lf 3556941843) (lf 3556941843)) (lf 12819243183) (lf 123709085524113) (lf 3490077)) (node (lf 84628054252200188107210760) (lf 11363464596172608667668) (lf 123710025195735) (lf 3473749)) (node (lf 53330676293661) (lf 4228309039) (lf 7584161895) (lf 85771570872336))) (node (node (node (lf 110512261111943) (lf 15435874339) (lf 110512261111943) (lf 110512261111943)) (lf 97318121824393) (lf 1925339) (lf 25502253116)) (node (node (lf 30238247673875) (lf 15436677222) (lf 30238247673875) (lf 30238247673875)) (lf 26941055115281) (lf 186922480205844) (lf 3195179)) (node (lf 87421711769747) (lf 35737953558581) (lf 12986944728738332016672) (lf 3514795)) (node (lf 123708011454623) (lf 35738221944865) (lf 909419) (lf 85772107743256)))) (node (node (node (node (lf 1409359877) (lf 92369446043676) (lf 1409359877) (lf 1409359877)) (lf 29140078370853) (lf 811075) (lf 7449927759)) (node (node (lf 87420906365063) (lf 12885426228) (lf 87420906365063) (lf 87420906365063)) (lf 1925307) (lf 7449731087) (lf 3260675)) (node (lf 87421443301511) (lf 132503030833297) (lf 5973401625) (lf 3359035)) (node (lf 86441664369572614550765582) (lf 4362575931) (lf 7315726405) (lf 3441009))) (node (node (node (lf 7231862348606289805445) (lf 10603626526) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 127008023060679) (lf 13577312605488510795824)) (node (node (lf 1204243) (lf 126456051843126) (lf 1204243) (lf 1204243)) (lf 12684992653) (lf 123709085573321) (lf 3211543)) (node (lf 18143619768341) (lf 31339638579237) (lf 53332690034719) (lf 3342663)) (node (lf 53328528793629) (lf 1564735) (lf 108203214782563847118798886) (lf 3441021))) (node (node (node (lf 1122313) (lf 12214255651) (lf 1122313) (lf 1122313)) (lf 26940786663461) (lf 1044949476249747592) (lf 811059)) (node (node (lf 1677893637) (lf 14362894422) (lf 1677893637) (lf 1677893637)) (lf 11745419407) (lf 8855446076609906966672) (lf 3211553)) (node (lf 720660063086346376) (lf 93694038668630720082395158) (lf 123710025097375) (lf 3408215)) (node (lf 53330676293649) (lf 106115691405495) (lf 16175145191) (lf 92368640737296))) (node (node (node (lf 110511187370117) (lf 1925283) (lf 110511187370117) (lf 110511187370117)) (lf 792726454291169416) (lf 7315529805) (lf 7449862207)) (node (node (lf 47830836387863) (lf 123159664394326) (lf 47830836387863) (lf 47830836387863)) (lf 35737416572945) (lf 52232775720983) (lf 3326251)) (node (lf 981886983952621714) (lf 35737953558553) (lf 141302345490641) (lf 3424613)) (node (lf 106113677893777) (lf 11806208975238511067168) (lf 1941613) (lf 92369177608216))))) (node (node (node (node (node (lf 1204357) (lf 13087473688) (lf 1204357) (lf 1204357)) (lf 123708011454617) (lf 141300197728433) (lf 7584194605)) (node (node (lf 110512261243017) (lf 105564391079976) (lf 110512261243017) (lf 110512261243017)) (lf 385069) (lf 14832771277) (lf 1720439936224313406)) (node (node (lf 47830836371475) (lf 126458870415456) (lf 47830836371475) (lf 47830836371475)) (lf 91882494649641645491191824) (lf 103367511432038939215151126) (lf 3391797)) (node (lf 103914386186389) (lf 35737953443865) (lf 1153045214564942032) (lf 3408231))) (node (node (node (lf 4630683653) (lf 13087506460) (lf 4630683653) (lf 4630683653)) (lf 3557072901) (lf 565253) (lf 1080995317913600174)) (node (node (lf 26940249612297) (lf 15033172020) (lf 26940249612297) (lf 26940249612297)) (lf 7315267629) (lf 16040714439) (lf 3449251)) (node (lf 118209782161559) (lf 7084346957107568115856) (lf 1558297154224275482) (lf 3350935)) (node (lf 122608365592719) (lf 4362575917) (lf 1603340847951921188) (lf 3391859))) (node (node (node (lf 4764917767) (lf 13423067166) (lf 4764917767) (lf 4764917767)) (lf 100617059377319) (lf 7896134315035445444742) (lf 141303419117745)) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 123709085556937) (lf 3473689)) (node (lf 18143619751945) (lf 33538930286629) (lf 53332689936415) (lf 3178833)) (node (lf 53328528793617) (lf 35738356211743) (lf 131407143297191) (lf 3383707))) (node (node (node (lf 9739988966106397196292) (lf 1335363) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 57728186064937) (lf 1679555) (lf 974903)) (node (node (lf 83417800140907063963435012) (lf 1925187) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1450033) (lf 5839151123) (lf 3309863)) (node (lf 17044376608787) (lf 93696104730988573316399126) (lf 1843297) (lf 3440987)) (node (lf 106113677910173) (lf 105015911309471) (lf 16175145161) (lf 13422952464)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 303139) (lf 1153027620231151776) (lf 130307833036972)) (node (node (lf 9887797121270329483268) (lf 117659019165736) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1417379) (lf 14832738445) (lf 17248821441)) (node (node (lf 47832446984199) (lf 15435915366) (lf 47832446984199) (lf 47832446984199)) (lf 106114751783057) (lf 122609976533143) (lf 3522869)) (node (lf 8117414157133615939732) (lf 11584834534455804051482) (lf 1153045214430625952) (lf 3539303))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 1630279) (lf 62129856946257)) (node (node (lf 114909770817679) (lf 16107044916) (lf 114909770817679) (lf 114909770817679)) (lf 11879686309) (lf 62128917192783) (lf 3383707)) (node (lf 100615985488007) (lf 3691421747) (lf 123709890977949) (lf 3506497)) (node (lf 8191210140627843104910) (lf 4094074909) (lf 1892455) (lf 3252619))) (node (node (node (lf 10134560903) (lf 10604077086) (lf 10134560903) (lf 10134560903)) (lf 127004935774343) (lf 128107132035271) (lf 9445818464107209818288)) (node (node (lf 1220629) (lf 126456722931776) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 123709085556881) (lf 3293467)) (node (lf 84628054144109948558278664) (lf 11363464596172608782356) (lf 6376087583) (lf 3375445)) (node (lf 53328528777241) (lf 4362592287) (lf 127558852591782) (lf 3506559))) (node (node (node (lf 110510650499207) (lf 14362632278) (lf 110510650499207) (lf 110510650499207)) (lf 89464347826474012186542088) (lf 1794255) (lf 2105577)) (node (node (lf 85771907383428) (lf 16107724912) (lf 85771907383428) (lf 85771907383428)) (lf 35737416622097) (lf 186922882973764) (lf 3457321)) (node (lf 10404368998033204142098) (lf 12752183446) (lf 12986944728738332016672) (lf 3440993)) (node (lf 123705863954585) (lf 35738356260913) (lf 1080992019110232232) (lf 9664552976)))) (node (node (node (node (lf 873787397950718084) (lf 86871887822876) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351843) (lf 565315) (lf 62129856897071)) (node (node (lf 95118293049477) (lf 15771959336) (lf 95118293049477) (lf 95118293049477)) (lf 1532079) (lf 6375989319) (lf 3195139)) (node (node (lf 87421443301523) (lf 16108052592) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833321) (lf 14430027926) (lf 3473719)) (node (lf 52231030431771) (lf 104466222637210) (lf 7315677253) (lf 3342703))) (node (node (node (lf 11074183301) (lf 10603487262) (lf 11074183301) (lf 11074183301)) (lf 56628540153895) (lf 12027736546106338197510) (lf 62129722695761)) (node (node (lf 7674638256168252850316) (lf 13423263798) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12684992677) (lf 62128917192721) (lf 3178765)) (node (lf 6715326495144419672198) (lf 3691405331) (lf 1826911) (lf 3211591)) (node (lf 18144022470681) (lf 106115557073053) (lf 61029808365639) (lf 3375485))) (node (node (node (lf 11208417415) (lf 11275624488) (lf 11208417415) (lf 11208417415)) (lf 8486285992611741450374) (lf 936859236700815496) (lf 974931)) (node (node (lf 29139004497941) (lf 1638467) (lf 29139004497941) (lf 29139004497941)) (lf 11879702671) (lf 132505178546321) (lf 3522845)) (node (lf 84628054252200188107194376) (lf 1499191) (lf 123710025195679) (lf 3490133)) (node (lf 35736342700049) (lf 4228309023) (lf 7047274537) (lf 86871082516496))) (node (node (node (lf 84122371432581) (lf 15436374118) (lf 84122371432581) (lf 84122371432581)) (lf 128104984289447) (lf 1053962173398220994) (lf 3113020)) (node (node (lf 47830433718291) (lf 1638507) (lf 47830433718291) (lf 47830433718291)) (lf 62125695672361) (lf 186922882859028) (lf 3244331)) (node (lf 102815008792731) (lf 31339772813353) (lf 1585320401054597152) (lf 3539297)) (node (lf 88521223381137) (lf 11806208975238779568176) (lf 876643) (lf 86871619387416)))) (node (node (node (node (lf 2483101701) (lf 10469408796) (lf 2483101701) (lf 2483101701)) (lf 3020234789) (lf 1614019) (lf 7449927727)) (node (node (lf 96217938927759) (lf 548916) (lf 96217938927759) (lf 96217938927759)) (lf 1053944579064430754) (lf 14027448519) (lf 3293443)) (node (lf 100615985504407) (lf 106114751733905) (lf 53332287348761) (lf 3522875)) (node (lf 105014166282395) (lf 4094124085) (lf 7315726373) (lf 3457393))) (node (node (node (lf 1543577607) (lf 100066161770526) (lf 1543577607) (lf 1543577607)) (lf 56628540137479) (lf 118210990497927) (lf 13577312605488242360368)) (node (node (lf 1543675923) (lf 12214689846) (lf 1543675923) (lf 1543675923)) (lf 15906349229) (lf 132505178595529) (lf 3277079)) (node (lf 31337759301653) (lf 31339638579221) (lf 53332690001999) (lf 3195211)) (node (lf 18144022437905) (lf 35738356244535) (lf 108203214755541699262988326) (lf 3473789))) (node (node (node (lf 13745036271623) (lf 12215148598) (lf 13745036271623) (lf 13745036271623)) (lf 31338833174565) (lf 1044949476249731208) (lf 679987)) (node (node (lf 3556974613) (lf 15033172035) (lf 3556974613) (lf 3556974613)) (lf 16040452263) (lf 712787) (lf 3293473)) (node (lf 87971199107220) (lf 93696104730989123407855654) (lf 122610245099679) (lf 3424599)) (node (lf 87045020344130017658339344) (lf 106115691405471) (lf 132506789404873) (lf 9664102416))) (node (node (node (lf 110512261111941) (lf 16107044899) (lf 110512261111941) (lf 110512261111941)) (lf 1044931881915957412) (lf 7315497029) (lf 210014640652382)) (node (node (lf 30238247673863) (lf 126458199326806) (lf 30238247673863) (lf 30238247673863)) (lf 62126769446953) (lf 48934106488855) (lf 3178801)) (node (lf 1286173) (lf 31339772715033) (lf 141302345490593) (lf 3457381)) (node (lf 123705863938193) (lf 11806208974138999439392) (lf 925805) (lf 10200973336))))) (node (node (node (node (node (lf 1335429) (lf 13423018008) (lf 1335429) (lf 1335429)) (lf 123708011454609) (lf 141300197630113) (lf 893005)) (node (node (lf 7379454313395251101828) (lf 11274838056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 483373) (lf 14027432077) (lf 1720439936224313406)) (node (node (lf 47832446984211) (lf 15033262176) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783081) (lf 103367511405016791359471638) (lf 3424565)) (node (lf 121508719730837) (lf 1531963) (lf 1013431976714698912) (lf 3424615))) (node (node (node (lf 4630814725) (lf 13423050780) (lf 4630814725) (lf 4630814725)) (lf 95119098552453) (lf 112713432342661) (lf 1076488969238724782)) (node (node (lf 44532435656713) (lf 15435874356) (lf 44532435656713) (lf 44532435656713)) (lf 3020201997) (lf 13893165199) (lf 3514795)) (node (lf 100615985488019) (lf 8855301943827497320616) (lf 14967087323) (lf 3375425)) (node (lf 7010483411371519295630) (lf 4362575901) (lf 1603338648525766692) (lf 3424627))) (node (node (node (lf 4765048839) (lf 117658348077086) (lf 4765048839) (lf 4765048839)) (lf 127005338443943) (lf 8486430125394151096454) (lf 9445818464107210014928)) (node (node (lf 10403094675) (lf 13423345728) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 132505178579145) (lf 3490073)) (node (lf 31338296188949) (lf 33538930286613) (lf 6510338079) (lf 3244369)) (node (lf 53330676293663) (lf 4362592311) (lf 130857454854342) (lf 3408255))) (node (node (node (lf 9740061023700435124228) (lf 1638435) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 89462576903014139050622984) (lf 1794253) (lf 7986798679)) (node (node (lf 86321931657363) (lf 1597547) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622121) (lf 5973368901) (lf 3375401)) (node (lf 32437673631771) (lf 105015642742935) (lf 53332690018385) (lf 3318163)) (node (lf 123705863954589) (lf 105015642808479) (lf 16175145129) (lf 117657408552976)))) (node (node (node (node (lf 1597575) (lf 10201423896) (lf 1597575) (lf 1597575)) (lf 319523) (lf 1153027620231053472) (lf 1957999)) (node (node (lf 86321394720901) (lf 123156577386536) (lf 86321394720901) (lf 86321394720901)) (lf 1532077) (lf 5436465223) (lf 141303352131776)) (node (node (lf 84022336846697872777953286) (lf 15772467302) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132504104607919) (lf 14899929286) (lf 3359031)) (node (lf 8117414157133615890572) (lf 12819341499) (lf 843875) (lf 3211631))) (node (node (node (lf 13221568645) (lf 10469859356) (lf 13221568645) (lf 13221568645)) (lf 25841275035655) (lf 56630687948871) (lf 62129856946225)) (node (node (lf 97317584773257) (lf 105565330604086) (lf 97317584773257) (lf 97317584773257)) (lf 12685025453) (lf 53331750412305) (lf 3178761)) (node (lf 118208171532423) (lf 3959857203) (lf 123709890863261) (lf 3522881)) (node (lf 8191210140627843072142) (lf 4094009373) (lf 61029942616135) (lf 3449251))) (node (node (node (lf 11208302727) (lf 15771877406) (lf 11208302727) (lf 11208302727)) (lf 127005875364007) (lf 128106595147913) (lf 9445818464106941382832)) (node (node (lf 1677893651) (lf 12885778496) (lf 1677893651) (lf 1677893651)) (lf 7449468943) (lf 132505178579089) (lf 3326235)) (node (lf 84628054252200188107210772) (lf 11363446580124630417428) (lf 6376054863) (lf 3391829)) (node (lf 35736342732817) (lf 4228341815) (lf 130857387475110) (lf 3539327))) (node (node (node (lf 92919001325703) (lf 15033172003) (lf 92919001325703) (lf 92919001325703)) (lf 89464347826477860678582280) (lf 1925327) (lf 2097384)) (node (node (lf 1237015) (lf 14362935382) (lf 1237015) (lf 1237015)) (lf 62126769446959) (lf 186922882973716) (lf 3522857)) (node (lf 10404369013426366930962) (lf 12282282134) (lf 1585320401457315872) (lf 3473761)) (node (lf 106113677910161) (lf 35738356260897) (lf 1925227) (lf 15771762704)))) (node (node (node (node (lf 1089541) (lf 10469269532) (lf 1089541) (lf 1089541)) (lf 1368227) (lf 581699) (lf 7584211023)) (node (node (lf 25840603766799) (lf 131952670539816) (lf 25840603766799) (lf 25840603766799)) (lf 1925295) (lf 7449731143) (lf 3227907)) (node (lf 100615582834835) (lf 106114751766673) (lf 122060220711062) (lf 3506487)) (node (lf 86441664234464075638292494) (lf 1548349) (lf 7315677221) (lf 3375473))) (node (node (node (lf 13221666949) (lf 10940039198) (lf 13221666949) (lf 13221666949)) (lf 56627600613383) (lf 118211393167559) (lf 13577312605488510992464)) (node (node (lf 7674638256168252850312) (lf 117659958689846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11611185293) (lf 12396644407632502292496) (lf 3326221)) (node (lf 7895918115861830975622) (lf 92484965266054652776169490) (lf 53332690034775) (lf 3227975)) (node (lf 18144022470673) (lf 105565801365676) (lf 56631493189671) (lf 3391869))) (node (node (node (lf 13355901063) (lf 426019) (lf 13355901063) (lf 13355901063)) (lf 8486322024707295297670) (lf 8560226109437932765320) (lf 974899)) (node (node (lf 1946361877) (lf 1638595) (lf 1946361877) (lf 1946361877)) (lf 16040468655) (lf 132506252353681) (lf 3440927)) (node (lf 88520954929289) (lf 34638441930775) (lf 123710025162959) (lf 3539285)) (node (lf 53328528744465) (lf 4228243487) (lf 62129454243881) (lf 9663963152))) (node (node (node (lf 110510650499205) (lf 1925155) (lf 110510650499205) (lf 110510650499205)) (lf 128104447402121) (lf 1679437) (lf 25502253116)) (node (node (lf 17044108140551) (lf 1925320) (lf 17044108140551) (lf 17044108140551)) (lf 35737416605713) (lf 1761367) (lf 3260715)) (node (lf 120407194837147) (lf 31339772813337) (lf 141302345490653) (lf 3375461)) (node (lf 106113677893785) (lf 11806208975238779568160) (lf 1941739) (lf 10200834072)))) (node (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (lf 3557105701) (lf 1630403) (lf 110620845065368920025317422)) (node (node (lf 113810124972175) (lf 1597492) (lf 113810124972175) (lf 113810124972175)) (lf 1417261) (lf 14966989007) (lf 3326211)) (node (lf 118208171548823) (lf 132504104607913) (lf 6510288921) (lf 3178813)) (node (lf 122608365609119) (lf 35738221977645) (lf 7046996005) (lf 3482023))) (node (node (node (lf 2617319431) (lf 105563719991326) (lf 2617319431) (lf 2617319431)) (lf 88858040197222780681601030) (lf 127007083520135) (lf 13577312604388730732592)) (node (node (lf 1812111379) (lf 15772074038) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 132506252353743) (lf 3375385)) (node (lf 48929945346069) (lf 33538661834789) (lf 6510338135) (lf 3244363)) (node (lf 35736342749209) (lf 35738356244511) (lf 108203214782563847118569510) (lf 3506557))) (node (node (node (lf 22541666164743) (lf 12885426211) (lf 22541666164743) (lf 22541666164743)) (lf 22542605918217) (lf 745551) (lf 1666396739890462770)) (node (node (lf 29139004465157) (lf 15033983072) (lf 29139004465157) (lf 29139004465157)) (lf 12819226767) (lf 745555) (lf 3326241)) (node (lf 84122707067016) (lf 93696104730989123407855638) (lf 122609976598687) (lf 3490135)) (node (lf 87046201075363972919820304) (lf 106115691372719) (lf 15638257865) (lf 100065222246416))) (node (node (node (lf 92919001391241) (lf 16107462768) (lf 92919001391241) (lf 92919001391241)) (lf 1044928033423917192) (lf 5167947789) (lf 210014640652350)) (node (node (lf 47830433718279) (lf 14362173526) (lf 47830433718279) (lf 47830433718279)) (lf 62125695639569) (lf 52232641372183) (lf 3211569)) (node (lf 33537319477269) (lf 35737953542185) (lf 141302345474257) (lf 3506533)) (node (lf 123708011454621) (lf 106115691323553) (lf 7584194637) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245e217853d0a01 0x1db636187af0ed9 0x147c06e814f0ade 0x19941ea86809233) (w 0x247626e85049237 0xade15a82b70311 0x115a48fc6550d01 0x1ec00a49218bc6)) (q (w 0x1ee43bc492380e2 0x140a493c799124b 0xd32281c5090caa 0x24a6196850981ba) (w 0x1c3a495c7c50eb1 0x24be35f892d8f8a 0x374196814f06be 0x24ce2a3891a9263))) (q (q (w 0x1dac49ac7b90f6d 0x15bc49cc671126f 0x19fa49ec6071277 0x24ac35f493f8c22) (w 0x1a943e486809283 0x197428249438eba 0xcb41af49458cae 0x47c28949478216)) (q (w 0x252e3e287c29293 0x253e340894d8f6a 0x198c2a889518cea 0x45408d801492a7) (w 0x255e49a879892ab 0x256e31b89598ce2 0xe041d080d50699 0x7b40b0495d8cba)))) (q (q (q (w 0xf741f1829c92bf 0x25860f5816087bb 0x1d324b1c58f0b71 0x259e3ac89658f8a) (w 0x25a638387af0da1 0x1cf24b5c7b90e51 0x7ac424473d8f66 0x25be0b0896d840a)) (q (w 0x1f0c4b8c7c50ed1 0x197a4bac57312e7 0x1c1a4bbc6ad0f46 0x25bc46549798f5e) (w 0x8140f6883e92df 0x1c0a4b7c16112de 0x17ac337497b925a 0x20e24bfc8b512fb))) (q (q (w 0x1d3a4c0c84512fa 0x260e3b5874f8f72 0xd424b8c9710eb1 0x1c0a4c2c18312d2) (w 0x92c2e649878d5a 0x1fec4c5c43b1313 0x1ffc4068809100e 0x263e3b98770931b)) (q (w 0x25ac38249918e5a 0x26564c785709327 0x265e3518705069d 0x201c3fd85e31319) (w 0x10ec28a498d901a 0x266e3d787509333 0x26760c184f30da2 0x1a024cfc5590a25))))) (q (q (q (q (w 0x1f1439349a1878e 0x25840f088209347 0x7dc40a49a582c2 0x26a63e287b4934f) (w 0xd4a087c6bb021d 0x19ba35dc72b12f2 0x78441d49ab8bca 0x26be189829c935b)) (q (w 0xd724d8c1e10351 0x13442c649b38e1e 0x26de3e28796936b 0x1a9c36949b98f06) (w 0x1be43b387409377 0xdba4dec28908c2 0x10f400a49bf8492 0x270e1dd836c9383))) (q (q (w 0x1bee14486a10df5 0x14524e2c10b103d 0x247c28049c7887a 0xf8412483689393) (w 0x15c44b9891a9397 0x273e0f0815a939b 0x116a4e8c1e11071 0x1c124e9c4590906)) (q (w 0x19842e049d58f72 0x275e3b9870a8b83 0x13c41a789d98eaa 0x1df43cf875293b7) (w 0x277e4c1857493bb 0xfec4d1c9a30f85 0xd4432e84f293c3 0x1d563b9875493c7)))) (q (q (q (w 0x279645282051135 0x23224e0c41f1381 0x21224f3c8fb040a 0x9fa4f4c1f903c2) (w 0x14424f5c215042e 0x1f143c149ed8ab2 0x69a4f8c77713df 0x1be414449f3818e)) (q (w 0x26de4db87c28df3 0x93414049f58cfe 0x129431349f78bc6 0x27ee245864693f3) (w 0x27f633089a3127d 0x20de41b88430029 0x210e08f81230232 0x21b446d8955108d))) (q (q (w 0xdbc42e48439086 0x67406549ff842e 0x48408b8014833b 0x280e4bc87ba9403) (w 0xeb4502c675069a 0x1ebc3dd4a0781aa 0x282e50186749413 0xff2506c08102b5)) (q (w 0xa0c0b182e50366 0x86410f888d010a 0x283e1a6834b019a 0xbec32584d50fcd) (w 0x16c0b14a1185ca 0x28441fe82670366 0x16a42ec85fb1206 0xd4c06684eb0b4e)))))) (q (q (q (q (q (w 0x22dc125888d043e 0x8ac507865b065a 0x22dc125888c941f 0x1dec507837306fe) (w 0x1a9437487290e0e 0x19d43db87bb0d46 0x7442b84a0f8746 0xc7431d87e70cf6)) (q (w 0xa0c41484ab05ca 0xdc01a80e908ba 0x3bc4aa816306ca 0x24cc423896103d6) (w 0x92c45b832d0cca 0x25561158217010a 0x9ac255805b08b9 0x2040b0426b8c7e))) (q (q (w 0x10243f383671423 0x7dc13582e505fe 0xeb41ba8829116e 0x13ac1a8834f072e) (w 0x16942d5865b0842 0x2554446821f0bb2 0x1dac3cc87070ef6 0x1a9438787c30dd2)) (q (w 0x1edc3dd86ad0d46 0x240c2fe86710f6a 0x19bc50788c90d16 0x107c21d88091146) (w 0x147c2e285c30456 0x284e4a68672941f 0x19d41ae892d0f69 0xd2a50ac3c70cca)))) (q (q (q (w 0x1f0c38386810cae 0x1ed43dd86ad0d4a 0x144c1dd85350cea 0x285250bc12506da) (w 0x87c50b88b5065a 0x285e1bf83a30456 0x201a50cc3c706b9 0xd3a50bc8a1142e)) (q (w 0x16942d5865b09d6 0x1eec35287070ef6 0x23e42fe85d90ce2 0x286e463821f0d16) (w 0x287607480e70029 0x60a50dca1b1141 0x209c36981bb075a 0x2d407386a70112))) (q (q (w 0x136400a80870f7e 0x119c066802b0ce2 0x15840ae81610bfa 0x100447c80a3108a) (w 0x231c34583e10806 0x93c1b685130aca 0x286c1ba88b5024a 0x201c12c82171142)) (q (w 0x110402c841f142e 0x22628f8a0f11de 0xfdc26cc96b0f6d 0xe8c1b98a148da7) (w 0x27ca50bc32d12d7 0x1a0405080150776 0x58429a807f00f2 0x47c0f5851302ba))))) (q (q (q (q (w 0x1ab43e18933108a 0x23e42fe86710f6a 0x285c46386650d16 0x222c1258247116a) (w 0x107c04488071142 0x110402c822b042e 0x19bc28f8a0f11de 0x1ee437440898b86)) (q (w 0xd2c123c2690e0a 0x1c1610f82fd0bb2 0x248c4f9c0e902c5 0x248a507c1171402) (w 0x283c0b0815d01ce 0x286e077850a941f 0xd2a044c5190111 0xd3250fc3ad1416))) (q (q (w 0x71c3fa4a218cba 0x118439e878e9447 0x1d7c4e4473d8c3e 0x1c5c35286a70f92) (w 0xf1c29f835d0e26 0x1ebc3ae46a78cd6 0x1404512c7c91393 0x1a9c32e89a1144f)) (q (w 0xfea353c6650a7e 0x1c4a514c1c7079a 0xd74389c7c90f5e 0x1eb434b4a2b8d02) (w 0x28be00086f5145b 0x1cfa375c7af0dd5 0x28b62308001145a 0x19d249cc9390ad5)))) (q (q (q (w 0x19d2351c6a30f6e 0x28ce2ba8a31926e 0x140251ac32d0695 0x28e63318a378a7e) (w 0xdcc51dc32d06b9 0x169a51fc665147b 0x25cc3404a41843e 0xf342a385731487)) (q (w 0x1a7e350869e948b 0x1a863e6898f0ad5 0x1404523c92b0f69 0xe8c331853f0cea) (w 0x1a3a524c68b1002 0x291c3384a4b8aca 0x17f4331853f0a02 0x1ff45248813149b))) (q (q (w 0x1dcc3af4a4989ba 0x9a238bc717149f 0x294e2ec8a51843e 0x201c21d8a491011) (w 0x1a02524c42d0112 0x1f242b7867507de 0x1ab435287690f6a 0x198c28087590eba)) (q (w 0x2fc0b543ef89ba 0x5ae1e38a3e817f 0x13ba51fc3c71455 0xf545154a5581c2) (w 0x103252bc6650a8e 0x1ed433a4a5987b6 0x170c524866e94b7 0x15bc4c883f69493))))))) (q (q (q (q (q (q (w 0x297e2e1866e94bb 0x2302530c66b0a01 0x13745304a638bfa 0x1b4e369867494c3) (w 0xd34532c99307ed 0x13bc32a835c94cf 0x1ab438780dd065a 0x1eec35287510f6a)) (q (w 0x29ae21d88a094d3 0x13742774a6d9146 0x29c6518856e94df 0xace32782b30c8d) (w 0x251a327c9710add 0xacc30649478cd6 0x136433942b38c8e 0xe8c53ac3fd14e7))) (q (q (w 0x29e638b836094ef 0x1b2253dc6050ce5 0x157428946c98d52 0x103c1da83dc94fb) (w 0x22d253fc1e50822 0x2a0e45b8a818876 0x2072542c4ef09ba 0x266c3dd4a8781ae)) (q (w 0x23fc21d88f49513 0x1a5c34c86f50512 0xd841e980fd0002 0x8340138a8514d2) (w 0xd341a783ab073a 0x195432e84dd09c2 0x1d4427a84ef082a 0x1ab4352870f0e0e)))) (q (q (q (w 0x9e06e87b50f76 0x1a6634c86970001 0xd4a4d9c6ad1365 0x1d442774a69843e) (w 0x1eec32e8a8b8d4a 0x2a365058675069a 0x19c2547c21f069d 0x1a943dd8a918bfa)) (q (w 0x2a562778a938ea2 0x198c2778967146d 0x7ec2084a9789ba 0xb442054a998646) (w 0x12ac3234a9b85b2 0x2a7e21d888a953b 0x5142cd85a104d9 0x13b42b78671028e))) (q (q (w 0x1b9c3a687690f6a 0x2a5c51b87590d5a 0x228c26e86630a7e 0x10b445088810876) (w 0x19d20a2c0890456 0x17f447c45a1872e 0x2a860318152946f 0x2a32551c5350a25)) (q (w 0x2a9e06e8aa58746 0x192a554c6fb0f29 0x11f43384aab8bf6 0x2a9e55388a0955b) (w 0x2a9a557c4ab0c95 0x222a553c43b0112 0xdec558c8b50496 0x2a9e21d8aa7070a))))) (q (q (q (q (w 0x2a92377c6a90ddd 0x1c62559c0dd0702 0x2a9c5244ab58d52 0x17f434588ac954f) (w 0x17f444b4ab79136 0x19fa55cc8850d16 0x18bc2048abb8776 0x19745474abd85ca)) (q (w 0x1c1c3a88abf89de 0x28dc33887bb0d4a 0x3741c188c70d16 0x2241aa88a11562) (w 0xcb41a74ab18876 0x1c32560c0dd06ee 0x1eec33846a98d52 0x1a2c3a88a630d4a))) (q (q (w 0x19c2352c8af150a 0x23e4013c5fd004e 0x2241bb868b0456 0x28be5178288950b) (w 0x3743528a85118d 0x10ec55888a10112 0x2a165538a5f1492 0x2a9e4428ab31101)) (q (w 0xd7237ac6f50511 0x2a242774ab18cb6 0x2b1632a8ac38ce2 0x2b0a563c7b50ce1) (w 0x1cfc2304ac98cba 0x1e763cf879c9597 0x15d431f876f8ede 0x2b3e0778512959b)))) (q (q (q (w 0x209a568c2fd14a5 0xdec44c4ad381ae 0xddc44d4ad58702 0xd3a56bcad5115e) (w 0xf544984ad981ba 0x2a1a56dc66501f2 0x12d43f24a8781ba 0x2b7e047818e95bb)) (q (w 0x2b860ec81cd1041 0x2571c74f0d81 0x1c0a348c6930d22 0x1e7c37646939256) (w 0x141a573c6c515cb 0x37454b4ae994f2 0xfbe29f83ee95d7 0x2bac0a24aed9136))) (q (q (w 0x5161258089085a 0x2b243e086a915b1 0x1a2c48185fd0ce2 0x374559821f1192) (w 0x92c0a288a3111a 0x9c48141458112 0x228c55988c90d16 0x9e0a280890456)) (q (w 0x1ed433886a7156d 0x40428387590d5a 0x137457588990cd6 0x8ac2168145004e) (w 0x2b8c0a740278112 0x2b8c277414589de 0x8341088ad88d4f 0x2bae21084ec8d5b)))))) (q (q (q (q (q (w 0x297c54280271491 0x2bbe0f78408804f 0x2bc645b83771145 0x92c44683831145) (w 0x2924542802715e2 0x28e40a3864e950b 0x2a1426e853f152e 0x2924044842d004e)) (q (w 0x1b0e3d786c2804f 0x2a160a78a498e56 0x193e29f864f1471 0xd6a578c4dd1471) (w 0x2aa21adc3630cae 0x1a04166861f0782 0x25040a943638cfa 0x2bd632e850695e7))) (q (q (w 0x19ca57bc3c70da5 0x3bc1b64af98bfa 0x1b1c4eb834c95f7 0xc6e18d80b493af) (w 0x15d257ec53f1119 0xdfc46449919322 0x199451f4aff911a 0x1f143734a3f865a)) (q (w 0x2ba2387c70f1603 0x277c52a4ae98cd6 0x6cc0b149df89ba 0x13bc1a386749607) (w 0x2bc2582c7b50e9a 0x137458287c50eb2 0x2c260f0815c960f 0x3845024b0b943a)))) (q (q (q (w 0x6cc0ae4b0d875a 0x2a5c3278b0f819a 0x10b41158ae901de 0x10b458384dd065a) (w 0x1f1c4aa88ee960f 0x1ee4388876b0f32 0x240c2fe86710f6e 0xdd4464888d0d16)) (q (w 0x9c2e1841f06e6 0x210c03d88ee92ab 0x28740f08b0b02c6 0x2c3452b8829108e) (w 0x85c1158b0712aa 0x9c0448059083e 0x1fc1294955865a 0xeec0d382db0142))) (q (q (w 0x31c3dc87c70d02 0x19d400a87b70cca 0x209c0ae83ad0056 0x16458581eb12c2) (w 0x28fa583c217083e 0x8ac58388c706e6 0x28fe08f85130a6a 0x1f4a583c3c51479)) (q (w 0x5840ae807f143a 0x2ae40d981c501de 0x19c42b78365075a 0x1ed43b487190cea) (w 0x1f3c1ba87c50e62 0x24cc1ea8a570f86 0x107c10b822b0a8e 0x2114332832d00b2))))) (q (q (q (q (w 0x10ec2208a3f12d6 0x224115832d12aa 0x71c5384955804e 0x2a0a51fc3a312d7) (w 0x1edc3dc875b15e2 0x22bc3458a630ce2 0x2c462168547147e 0x22dc3dc875b15e1)) (q (w 0x574338811f0f6e 0x1a2c0f580cd14c6 0x1a9621688af0d4a 0x20f435283ef1505) (w 0x22421689551622 0x33427746a5804e 0x14d40cf891f02ba 0x38454649558776))) (q (q (w 0x2554289882915fe 0x1ee43d787c70ea2 0xfbc33a87b70f76 0x23223a8cb0b0746) (w 0x231c070843b152e 0x2c2c21687511042 0x4741b683e1083e 0x2556532834a8ea3)) (q (w 0x12e2541ca0b06a1 0x187c3c987670e92 0x7141eb84930c5a 0x1a0433e85f108f6) (w 0x1f24338856f0ad6 0x1f143d787b50ed2 0x198c28187590eba 0x283c41447498a8e)))) (q (q (q (w 0x1dac2b781b30376 0x19c447787b70f72 0x232434589030bfa 0x107c2168a3f0e92) (w 0x1d2609280ef0a8e 0x1e4e1d681bb14e1 0x32c585c923118d 0x57c0fb83e90726)) (q (w 0x20a21c9ca1d02ba 0x57421d80cd152e 0xe4c4108403104e 0x10b41b68a3f0f26) (w 0x16b43a48547083e 0x28fe3da8a908e93 0x1d6434587c510a2 0xfbc29f8503107e))) (q (q (w 0x140e0778125108e 0x17f45058ac906a1 0x205442883ad01c2 0xe4e41f83930d16) (w 0xdfc5388b0f1519 0xe4e10f83930746 0x14d429f8513108d 0x20e4281836d0726)) (q (w 0x92c12787510e92 0x107c21682170d4a 0x9e013808900b2 0x197c30f82131551) (w 0xe741a08493059a 0x1a042f882ab0c5a 0x19c433a856b0cfa 0x1ed43b487c90f52)))))))) (q (q (q (q (q (q (q (w 0x1d7c3e287af0ee6 0x2bc454b87590eba 0xe4e29f866309ba 0x19ca281c32d14ad) (w 0x231a352c6050756 0xe441db47498102 0x2821c8c18b055e 0x2140b142db85b6)) (q (w 0x2aa617d83fc8ea3 0x784564c751118d 0x2c461d68820961f 0x1ef238bc7170a0d) (w 0x2b4437686730f3e 0x144a376c5fd0746 0x74c5384b13824a 0x9c5354b15874e))) (q (q (w 0x1dcc3df8a90962f 0x10b41f747718ee2 0x9c58b88a30112 0x1a2c52688ac9633) (w 0x228c26e8b191136 0x2c5c0138089085a 0x22610f888c804f 0x293633e89b70c71)) (q (w 0x2bb2013c02714bd 0x146c4514aed8726 0x25ec1a64b178ffa 0x1ebc3dd86789633) (w 0x2c6e1d187078e0e 0x1dda542ca8507f9 0x7843a84b1d8f8a 0x2c861e68680963f)))) (q (q (q (w 0x4741b64b238aa2 0x2c9e1d68a8c964b 0xd3c594c65b0b49 0x1ebc386877b1657) (w 0x2cb63e087bb0e62 0x2262597ca890ce9 0x18e2598c37d0706 0x18444fac5fd13ea)) (q (w 0x19842f288ad1667 0xeec34685d50cde 0x2cc41b5889b114e 0xe0c4504b358706) (w 0x4da59acb35166f 0x2da59cc011001a 0x184433e4b3b813a 0x59c0b489bc967b))) (q (q (w 0x2c7658e87c2967f 0x2d0633e89b70c79 0x1a1a5a1c7af0f91 0xfa25a2c91d144a) (w 0x4da5a3c28b051e 0x2d1209bc0050006 0xe0c2e78b170c1e 0x198c09c84f701de)) (q (w 0xdac44c4b458aa2 0xe0c5a283bb1693 0xf8444c4b4586fa 0x2d1441d8b491136) (w 0x22625a2c37d0706 0xe0c5a28b4b86de 0x28243bd4b4586fa 0x16ac5a6c6731413))))) (q (q (q (q (w 0x2d462ab850e969f 0x228c1ef85db0c4a 0x17342e788ab1136 0x2cd45a288991692) (w 0x22822e7c37d0706 0x7fc1dc4b358bbe 0x2a6c5a9c40f168b 0x954145829505a2)) (q (w 0x19bc02a8367166a 0x226c451868d0a2a 0x173c1c1821704b2 0x2d5e2a9850e96ab) (w 0x13ba5acc12b0a29 0x2d6e48e896792ce 0x259a5aec0630fc9 0x2c5c26e8505150e))) (q (q (w 0xa724b3c4f70272 0x13ba5afc3b3076a 0x13745438b61965e 0xe5c27b8139162e) (w 0xe0c10b88ab16be 0xb4416c8b5296c7 0x1a345b1828b052a 0x63c296817a96a7)) (q (w 0x7fc20882b10312 0x2c5c4a1891c82f7 0x154433184f70272 0xeec1f0883b01f6) (w 0x2a1c353814c8563 0x3ec0318b1709ba 0x7cc103883b0fba 0xac420681b303fe)))) (q (q (q (w 0xe0c09c868d16a6 0x26a43c1414d89ee 0x163c2fe85bb0ce6 0x2d540a6889a9353) (w 0x2d820a6c5cf0706 0x53444c45cf81ae 0xdba0a6c37d0706 0x16125a9c05700b2)) (q (w 0x12943124b558a66 0x186c30e89bc96c7 0x2d9e32c85bc96cb 0x184431c89b90b71) (w 0x1794456858f0bfa 0x2cdc330866f0ba2 0x1a340a6842d114e 0x297c0a649b98706))) (q (q (w 0x29b252fc9b90d1a 0x26e452f8b490562 0x5341be83831662 0x18e43d7879a829b) (w 0x53444d42b18f0e 0xb6412a414d8706 0x22bc1ba889a8f37 0xdbc11585ba9373)) (q (w 0xac42dd4a5f8b1e 0x29b602781608563 0x1e6a598c1250a29 0x14541b7836d16a6) (w 0x7e4076479b824a 0xc027816102be 0xdb416c82550016 0x18444d44b3786de)))))) (q (q (q (q (q (w 0x2da65a685a49353 0x231c2f288d30bfa 0x2dae2c785d1075a 0x20840fc8a0f118d) (w 0xdd410f88af16d6 0x233443088c51136 0xac25b6c14d1002 0xac62c786110bfa)) (q (w 0x1a1a5b7c5511235 0x2dc63c387af0f92 0x16945b9c9270c71 0x87c2c785fd16eb) (w 0x234c30885d71136 0x23345b6866f0d12 0x2dde346866e96db 0x204a5bcc6110b71))) (q (q (w 0x16942fe88070bca 0xeb44f14b7b8ba2 0xf7c5af49e381c2 0x29625bec40f0822) (w 0xc64187829d16be 0x17944034a5996fa 0x17f4308863896ff 0x1ee43cc8b7f1026)) (q (w 0x163c10f8b7b0ef2 0x1de65bb85d10ffa 0x1cc432d871906c9 0x2dbc5b887cf0b76) (w 0x196e1ea810b0aa2 0x19da38cc1690a49 0x2dc62798a899512 0x1dea5bdc4230c0e)))) (q (q (q (w 0x8745b44b7f8f5e 0x179448a4b698c12 0x17944564b8191ee 0x17f412e8b749707) (w 0x976308858f0562 0x1f0a5a1cb430f0d 0xc641ee496592ca 0x1e225bac40d0822)) (q (w 0x15642c547898f3e 0x2e1e1d78b68970b 0x1e6c4ffc12513fd 0x12fc2ab858a9713) (w 0x2e36297858c9717 0x2e3e2a9852d0b11 0x95414e83db06d5 0x1e0a5c8c30f0632))) (q (q (w 0xcbc5b247839602 0x1c64343865f0c0e 0x1d943e487a90cee 0x1f143d787730f6a) (w 0x142c3ac875d0ebe 0x1c662a886670b1e 0x162c32684a90c4d 0xd444c387a28c9b)) (q (w 0x1a5c00083310cbe 0x1484230873f0f5a 0x12fc265869788ea 0x1c64326842f0862) (w 0x38414f82bd16f6 0xf7c1cb8827053a 0x10445be83bb07b6 0x211400b8b91081e))))) (q (q (q (q (w 0x2804090866709ba 0x2cdc47780ef023a 0x163c10f88b50f36 0x235c43388f506ea) (w 0x1794450886911aa 0x1a345c0820504b2 0x12ec2628696857b 0x10b4217843108aa)) (q (w 0xa7414f8b7b0e32 0x21fc1dd83db07be 0x23ac43e891311da 0xeb426e86670b1e) (w 0xb4412a464d81c2 0xdc326840f06d6 0x2144491801702c6 0x45c50081211066))) (q (q (w 0x283c48180ef023a 0x87c460879b166e 0x23b445685ed06ea 0x9645c082bd10fe) (w 0x95215ec68d040a 0xdb410b82d10242 0x1434224464d86d6 0x1194213800308aa)) (q (w 0x61c29980ed08c6 0x5840b18527018a 0x134c040858b0b1a 0x1c6603d89f28d2f) (w 0x254a12ec66104b9 0x97415e473f875a 0x5345bb85d10ef2 0x1cfc416475996da)))) (q (q (q (w 0xf8450788fd1096 0x229c1ba88bb1712 0x21d412c86290bda 0x1a34102866f11c6) (w 0x1794479475d8776 0x1a34337875d1222 0x229c1ba88ba8ebb 0x9643ae840f0c9a)) (q (w 0x20343aec2050d1a 0x1d660a68b6d0eb2 0x1a023afc3751169 0x18fa3b2c5350776) (w 0x1d7c450477992b2 0x1d7e346866f0bbe 0xd423cdc7b515f1 0x1ebc386877b1652))) (q (q (w 0x3843e087bb0e62 0x87c5af88270ce6 0x22841cb88f7146e 0x10341b58217049e) (w 0x177c2ed85d1040a 0x1c36346866f0ebe 0x1dee14e831716f9 0x170e28a85c306dd)) (q (w 0x1f1456347a3824a 0x154434087a98f86 0x17f447788450cc6 0x8ac077836e8f87) (w 0xeec3e188f89247 0x1c342ef85db07c2 0x1a34337875f0f46 0x19bc2ef88c68e1b))))))) (q (q (q (q (q (q (w 0x57408b8b0a8ebf 0x1f0e43088c502c6 0x1f0421086ef04d5 0xeb43398b4f118e) (w 0x8ac3e18a1d1042 0x183c2e385c916a6 0x87c43088c50c72 0x9ae2fe89590bfa)) (q (w 0xeec22e815706d9 0x2d3c4a988c70842 0x160c41f8821075a 0x87c13581ed03f2) (w 0x1c343af866d0bfa 0x1e7c3be41578eb2 0x145421d88c684d7 0x55c3bec8c9024a))) (q (q (w 0x5720abc7590e1a 0x19ba3cfc1610056 0x256634487c38bb6 0x234c2ec81571135) (w 0x26e43ac870d12b2 0x103a0abc7590e1a 0xc5c1ee470d85a2 0x2bea4c3c40d0822)) (q (w 0x177c40349b98776 0xf7c18c829c943b 0xc66206841107b6 0x28763468a1d0cdd) (w 0x2002580c24f06d5 0x1d640ab8b0b943a 0x2d9c2834759829a 0x2d9e1ed829c969f)))) (q (q (q (w 0x24721cac1750729 0x10842d34b6d944a 0x2db45b74b918b1e 0x2db6335810b0aa2) (w 0x25c9c0510b99 0x22c59f469f8d3e 0xebc0db81810306 0x66404c8097167e)) (q (w 0x6dc36886d70336 0x25e1dd840c8117 0x1c341b54099872e 0x184432d419987be) (w 0xebe3318b22836f 0xdaa32dc3cd12a5 0x268c34246d785ba 0x16ea342c61107f2))) (q (q (w 0xf34342470d8b1e 0xeec1b446858aa2 0xbec3f84b3f8456 0xe9c32d4b9585fa) (w 0x1cbe398872e972f 0xfe25ccc7cf07f2 0x28942824b9b879a 0x2e7633185511646)) (q (w 0x2e7e3e882ff1025 0x1faa5d0c6611351 0x173a5d1c91105fe 0xbfc3f245cf89ba) (w 0x19ac0db4ba591f2 0x1e1e3d78786836f 0x524ffc35513fd 0x2e9e0b0879f009e))))) (q (q (q (q (w 0xee614582950771 0xfe25adc4dd16b5 0x22825d4c5fd14e6 0x2e5c40e4bab8bca) (w 0x23325d6c89b1076 0xbfc5b588d312b2 0x55c41087e104c6 0x7e40f68bad06fe)) (q (w 0x98e33782050406 0x55c3f082ff11a5 0x2e645914b6b86fe 0xe9c5ccc663079a) (w 0x226c41d881d172a 0x814131868916d6 0x6cc0f681f90406 0x174412e88a684c7))) (q (q (w 0x2cd445682fd0cde 0x97644d866f1756 0x2dae1bf85e5118d 0xc405c84d3118d) (w 0x5825d6c07502c6 0x1f845d68a010e92 0x2eb6469874985fe 0x55c46282e516d6)) (q (w 0x19bc131825d06fe 0xeec4a9883a84bb 0x10441cb840f07c2 0x9741f5815705ca) (w 0xaf43ae4b6b84c6 0xaf23aec62912b2 0x1a5c5d186671352 0x98433785d10bbe)))) (q (q (q (w 0x55c1728411072e 0x1cfc41342bd87d6 0xeec47b884516fa 0x1d7415e840f07c2) (w 0xfac0ab82e50cde 0x9765b5826304ba 0x1a0236cc7310db1 0x73c1fc4b6b9426)) (q (w 0x20439483bb0fba 0x4744af87b906da 0x196c33a883b0f6e 0x227c507881d074e) (w 0x226c45682fd1142 0x974344868d04c6 0x2e40188a008f6f 0x204269816102c6))) (q (q (w 0x234c17287489403 0x1edc1bf8157118a 0x974344868d04c6 0x19bc3d18b8884bb) (w 0xe9c5d4426386aa 0x2e9c073881d0372 0x20ec0ae83cd06de 0x2c4c17e85590afa)) (q (w 0x4941318689115a 0x96444d889f1146 0x15f45d6474984ba 0x98c58982e50d12) (w 0xdfc57f8157118a 0x1d2612e82590e92 0xbfc3f38a0111dd 0xb9446d875d1206)))))) (q (q (q (q (q (w 0x1a340ab866f04c6 0x9743a483eb040a 0x2eac337425d84b2 0xde444d868d04c7) (w 0x177c34b47499132 0x1a5e346866f0822 0x1f7444d82e51142 0x27943a488ad05fe)) (q (w 0x22641bc81570aca 0x179445a474984ba 0xdd4457868d0cde 0x1a5c45a47a386fe) (w 0x1e8c46082ff0fbe 0x55c45782e5040a 0x9743a4837f06ea 0xbfc13188ac82af))) (q (q (w 0x1a340a682070fba 0x229a12ec3851136 0x17942ef88ad1742 0x97420883971142) (w 0x994130868d0cde 0xe140a6889b05ca 0x201a0a6c1570ffa 0x81c5cf825d9356)) (q (w 0x2e8440642638d1a 0x97440988070bbe 0x19bc1318411072e 0x1a34172826504c2) (w 0xdfc1c188010eb2 0x21a20a6c157029a 0x19bc436875d057a 0x2174102868d13fe)))) (q (q (q (w 0xe0c1ba88610ff2 0x5360a6885906fe 0x27820abc3a71059 0x1a0212ecb23079a) (w 0x14c16d42618aa2 0x98e2fc862680a7 0x111a132c41f0891 0x107c22242bd883e)) (q (w 0x10ae20e842a85b7 0x94a214c41d0851 0x85c12b4253842e 0x95610b825484af) (w 0x1832222c5f90c49 0x85411444478bee 0x11262fc89f88453 0x26aa306c5f916c5))) (q (q (w 0x83c11f46258d12 0x90e1078242847f 0xcda120c20f0481 0x105c21943378422) (w 0x10d620b84348867 0x24a230fc5f30c3d 0x4b44e5462786ee 0x1d2603989f68d2f)) (q (w 0x24fa3acc51915e1 0x199c48b475d8cc2 0x1ede33289a08f47 0x2b4248bc6651431) (w 0x198c130492986fe 0x250e332894284c3 0xfba4d0c519152d 0xddc56d43ef8a32))))) (q (q (q (q (w 0x27860708b269397 0x173a4efc51913bd 0x7bc4c345cf8a36 0xac62e982b0930f) (w 0x24c24d4c5d31351 0xdfc382493186ee 0x27de3328a2a8e0b 0x2bb21c9c5190725)) (q (w 0x199c34249f98a32 0x976331825c8d0b 0x5ea500c5f316c9 0x7ec3bd417b851e) (w 0x1dee1aa8b88851f 0x234ec69d0001 0x1a6c00046958d2a 0x12635580488003))) (q (q (w 0xa2234dc6f10511 0x1bdc14446ab8de6 0xcde38083368513 0xe32378c71b0719) (w 0x1d04230438d8e3a 0x11863a184608de7 0x197a292c7630a49 0x1e9c32f46f78f4a)) (q (w 0x197e3d5865e8e03 0x1bc2024c7c50091 0x1ee429246f18f8a 0x1bde3dc86f68a4b) (w 0x1b1a380c7af0e01 0x1cc436a46c78ee6 0xe36398838c8dab 0x1a6a38dc7b10e65)))) (q (q (q (w 0x1ecc34a469b8f62 0x1aae3d986aa8d2b 0x1b8a359c7ad0d65 0x1eb439b46e38f5a) (w 0xcde3d683368e3b 0xa22000c7910001 0x1d9c36642898f22 0x1b763b386dc8d9b)) (q (w 0x1a72398c7670e71 0x1d9c379469d8ece 0x1b3e39286ce8de7 0x1b7a35bc7250d6d) (w 0x23a400a46df8e4a 0x11ae23580148e4b 0x5220ec41d0029 0x239c00a473390c6))) (q (q (w 0x104e20980148e6f 0x5220fc41f0029 0x11c400a446588ca 0x1ce6444801488e3) (w 0x523a0c8d70029 0x23b400a4743918a 0x1d9e46d80148ec7 0x523b9c8b30029)) (q (w 0x201400a479191c6 0x1e9e46f80148f4b 0x523d5c89f0029 0x209400a47ad8fc6) (w 0x4e0098474802b 0x11d2004c00908e9 0x21ec392400f801e 0x1c96105873288eb))))))))) (q (q (q (q (q (q (q (q (w 0x104a399c8790e6d 0x215439c441390ca 0x1ce643487408e6f 0x1d8a3a0c8610e85) (w 0x21b43b3474390fe 0x1d9e42e87728ec7 0x1e923b9c8750f21 0x21c43d347918ff2)) (q (w 0x1e9e42c87aa8f4b 0x523d5c7d90f59 0xdfc37640159032 0xac633082b08ddb) (w 0x29123d6c6611351 0xed40bd47af838e 0x1ec610f8b2a82f7 0x1ece09081170e81))) (q (q (w 0x28ba3dcc21f0b55 0x10723e2c331065e 0x1ca23ecc121022e 0x20161fe87e38d46) (w 0x2ca41a548198742 0x1f043dd86a916fe 0x87c2ec85fd0ce6 0x217655a835e904b)) (q (w 0xab411448638f9e 0x178c3a4827f10f7 0x11f44de424d849a 0x16942d385f1054a) (w 0x22b430888a68e93 0x1f6420f84589113 0x207244fc1170242 0x251a459c3a3074e)))) (q (q (q (w 0x1cda462c32d1632 0x247246bc121022e 0x45c3d348db9286 0x92c2e448df8242) (w 0x1c2413585a491c7 0xc3418b8b6691cf 0x19c2474c411081a 0x137c51648ed926a)) (q (w 0x35c27a49a989c2 0x286657184f4941f 0x8dc5174a2b82aa 0xc3414e42378462) (w 0x3cc34c4317862e 0x184411a85ba945b 0x14e43404a458b1e 0x12b42588460952f))) (q (q (w 0x2b6e11a870c95a3 0x9a2571c2fd07f9 0x32a576c20f041a 0x435e4af18252) (w 0x2b442ba41138226 0x2a5c4b9856e95ff 0xcd41af4b198a72 0xdb2079c0f31647)) (q (w 0x14e42b74b2787c2 0x33c078814e9653 0x252c48f84ee81e3 0x15bc3b587690e9e) (w 0x197432a835e923f 0x1afc3a7892d09de 0x2cae07c814f0d82 0x20825b1c60f0c79))))) (q (q (q (q (w 0x16f25b2c7e103c6 0x19945224b67846a 0x3c0098740948b 0x23c05c4b898012) (w 0x2e861198360973f 0x2e8e04780770171 0x54a5bcc58f16f1 0x169207bc05f01ee)) (q (w 0x28b25d3c20d0426 0x4c441f40fd81fa 0x2eb64a58680945b 0x105420d85fd0b45) (w 0xec638f83b0975f 0x271a38fc5fd11d9 0x157c28848ed825e 0xb0c162867e9763))) (q (q (w 0x106420a84ec9767 0xc1434d86fc976b 0x1bf62fa85a4860b 0x19c25dbc2c306b9) (w 0xcdc37b4bb98be2 0x2eee1518678866f 0x19c25dec39b0ce9 0x1142de4bbf8c0e)) (q (w 0xb14160870c9783 0x18406d81549787 0x13d421189a8978b 0x1afa5e3cbb509de) (w 0x10c5e040498092 0x2f262c785a29783 0x171a5e5c5f30cf9 0x135422b4bcd8876)))) (q (q (q (w 0x15cc249867c88af 0x17c437e4bcf8a86 0x2f461e083f68dfb 0x9b25e9c0390839) (w 0x30c2774bd58046 0xa945dd40c3819e 0x2b9e57382709777 0x8545e94bd782aa)) (q (w 0x2f66098837097a7 0x12e25c4c8d11711 0x2e8c2154bdb8e8e 0x2f7e3078aba97bb) (w 0x187a5f0c013083d 0xe9451747958f2a 0x2f963b6815297c7 0x1be25e8c39b17a1))) (q (q (w 0x17225f3c2e705e2 0x1d8a127c623049e 0x24040098009001e 0x183c2fd8a9c8c47) (w 0x10f40998514953b 0x1b0c39583f697d3 0x2926524815497d7 0x2fb61fd89a30d05)) (q (w 0x1a0a5f7c6c91789 0x252c3db4bf19686 0x2fd63348ada97e7 0x168a3c1c78304dd) (w 0x11e43388bf79412 0x125c2de44798c0e 0x19a42c785d515b6 0x1e142de4adb846a)))))) (q (q (q (q (q (w 0x2fee216851097f3 0x2ff62ee843b08b5 0x19c25ffc7131265 0x1a62600c4ed0b36) (w 0x3c607b80f1178a 0x1e3207bc54714e1 0xe9c3694bc5956a 0x301653983f69807)) (q (w 0x301e2a185390de5 0x24be0a9892f06b5 0x30262a185391595 0x19fa4d9c9b30dcd) (w 0x157c5c44c0b8cca 0x1e0c2de4c0d8aba 0x17542c78669046a 0x303e25985748f07))) (q (q (w 0x15ca608c4b50ef1 0x10f45f0476d8eda 0x19a45b34be1886e 0x4c007874296cf) (w 0x24b41af4c13922a 0x19945214c158e4e 0x3066213845c982f 0x181453a4c1b8992)) (q (w 0x157c2874c1d874a 0x1b422d4c1f886e 0x274c21584589843 0x171c16e82529847) (w 0x1dc60d42538b9a 0x1b426a845a9837 0x116c0178452984b 0x30a62158452984f)))) (q (q (q (w 0x30ae2b7898309dd 0x1152616c98f0add 0x30be03b84270992 0xd6a4fec9fd07f5) (w 0x18e25e2c5bd178a 0x1e742d2870d04b6 0x30ce4b9867c9863 0x27405a4c358ade)) (q (w 0xf9c58043118622 0x151c1e68bec986f 0x30ee06b84ee9873 0x2efa61ec0470865) (w 0x166c49d4bbf926a 0xf0c11d835c987f 0x8f41b04c418cd2 0x1bd434e80fd1887))) (q (q (w 0x123c2dc4c458df2 0x36c27a44938926 0x19a46224c47884a 0x31261d18672988b) (w 0x1794625c68b0cdd 0x313e2598570989b 0x156c628c4bb0b15 0x3156308895a98a7)) (q (w 0x99422a84ab0bfa 0x17442ef889118a6 0xdcc442868d0cde 0x1ec0b180371102) (w 0x47408f87371106 0x189444b81150236 0x6a416f80a098af 0x316e2aa8c598356))))) (q (q (q (q (w 0x317625d84c50026 0x161a62dc46d18b5 0x317e009855b0a66 0x1c9a630c3731105) (w 0x73c1d083f9175a 0x2eb631288970602 0x163c631c6f70f8d 0x177c19688910d02)) (q (w 0x1a341f0866f1106 0x2eb61dd8bad110a 0xdcc442868d081d 0x2c9405082d51106) (w 0x13743318bad034e 0x316429a8559111a 0x220462d8c5f08c6 0x31c0738c5d1036))) (q (q (w 0x1c404087370fb6 0x315c3cf815d02c2 0x184452640a1912a 0x29362fe82d58cc2) (w 0xb942e88625112e 0x19bc2ef8891081e 0xee25d6c5350d1a 0x11441948163030e)) (q (w 0x2eb42c5858909a6 0x1034337840f055e 0x206a0c3c6250d1a 0x235c44687190e7e) (w 0x2be2228c36d024a 0x315e3e38bad926a 0xdcc44183cd08a1 0x28441c8187110a)))) (q (q (q (w 0x318444041879102 0x2040b088d708a3 0x70c40d87db0e32 0x129c1324c598372) (w 0x117422a80b30bbe 0x49409080370062 0x584228808111ae 0xc6269808102c6)) (q (w 0x225c44083a31751 0x20e462c83bb0c4a 0x1f6c18080a1030e 0xc631288970062) (w 0x206c3bd873f1119 0x215444a8b7d1102 0x19fa228c68d0776 0xeec2fe86111426))) (q (q (w 0x220c3348411072e 0x225c41c82e508a2 0x19bc2ef88910c4a 0x992228c8850d1a) (w 0x198459944a78946 0x17442ef889108a2 0xc4442868d0cde 0x225c05081870776)) (q (w 0x1c439b40318c4a 0x235c0ae816101ce 0x10ec5ac40a18e32 0x1cfc44681878ef6) (w 0x1e7c0b080710e6e 0x1cda050c0a11036 0x2ea2228c1150236 0x225c18083a7079a))))))) (q (q (q (q (q (q (w 0x206c3ed88850c4a 0x7e410182051072 0xc601881b303da 0x584076800b010d) (w 0x1dea043c79f02ba 0x31660928a138b86 0x2dc2018c0311115 0x165c33b4b718cb2)) (q (w 0x317602882bc8b2f 0x317e28985150aae 0x2e4a630c11f133d 0x24dc2b84b93809e) (w 0xdbc027815e926f 0x17f45fb867898cb 0x25c42824bf78746 0x2c4c4464c678ade))) (q (q (w 0x1e4a634c5350a82 0x1a8c3e347938a8e 0x25461d6895098d7 0x58a636c3ad14e1) (w 0x1f6c637c0e900ea 0x20e40dd81c51036 0x31c60d988d7023a 0x198c6334c7386da)) (q (w 0x49444684dd0a32 0x20e41b68c6901de 0xc44478c73164a 0x22342ef877a98e7) (w 0x31d633785191116 0x31de5388347123d 0x31dc14781c50fb5 0x225463a87931036)))) (q (q (q (w 0xf6c1ef83bb10aa 0x223c1f088390a8e 0x1cda147cc730062 0x1f6c0348c7581ce) (w 0x7140b0815d0f3e 0x1e4c63b881b18e2 0xf8441c85470776 0xa3c2018031111e)) (q (w 0x4940504c7198e6 0x31c428c888b111a 0xc4447828f0806 0x31cc1f088390776) (w 0xa3e013836e8143 0x223409285150ef6 0x71c1d18a710a32 0x2844428031111e))) (q (q (w 0x31a6018888f18d2 0x47428a80270ef5 0xdba638c11d06de 0xeec48f4c73823a) (w 0x39c40d8b2503a6 0x57402780cd0e6e 0x47457e879f02c2 0x15ba63bc88d0a32)) (q (w 0x29543a7876b15fa 0x31dc0d981e11036 0x223426e851918e6 0x2214634883918e2) (w 0x286018888f0142 0x252c28283570d01 0x1374582866b1256 0x223c57e83578a32))))) (q (q (q (q (w 0x284441888d0062 0x31a625a863e960b 0x57428a805118e9 0x7dc08f89610f3e) (w 0x31ce2f2888a98e3 0x24d433885fd112e 0x31c441c89330f8e 0x1adc0464c758cde)) (q (w 0x1ed44a589328d6f 0x31cc44b85fd0cf2 0x2ac2074c73875a 0x3b40638087034e) (w 0x7ac4b0879f02ba 0x14d433289510776 0x258428a8513089e 0x206c6398839023e))) (q (q (w 0x2242043c66f18ea 0x14d433e8611153e 0x20e408f85150a26 0x19d43da894b1266) (w 0x19943458897075a 0x2ae433840c7810e 0x20e449987c7126a 0x21c063881b18e2)) (q (w 0x220c1b98885160a 0xc6018888f0142 0x2b32043c54118cd 0xaf2050c301096a) (w 0x31e28a85130946 0x7a454fc11b02c1 0x18443414b0580d2 0x18f43b7857498e3)))) (q (q (q (w 0x31ce25a8c548edf 0x31d60ae804d02c5 0x220263bc11f02b9 0xed420440318062) (w 0x31e6092836c876b 0x1cda63dc5fd0ef1 0x172263ec0e701d2 0x2c9263fc5c7004e)) (q (w 0x198c3404c8187ce 0x321628f856e9907 0x220236bc2e10dad 0xc43fd8c878702) (w 0x322e02a82549913 0xece1d9831714fd 0x3236018851f0ff5 0x30b2521ca430add))) (q (q (w 0x1a0441c87cd0382 0x65a616c3bb07c2 0x5bc4de849b15f6 0x13d427084df08fa) (w 0x1dd436c888709de 0x1b2c2b7876b0e9e 0x29c449d82ab0512 0x1c841ec88531126)) (q (w 0x1a0461682cd0d56 0x22144498853186a 0x15bc3b4894b1912 0xe741d6893b0556) (w 0xddc4418a71068e 0x5be01887fb1102 0xd1c0b7865509dd 0x1dac3a78a711102)))))) (q (q (q (q (q (w 0x198459e416f8ade 0xa2621d8452832f 0x2b142108b5b111a 0x65c44885df09ea) (w 0x1ed43dd894b1336 0x18da1a3c4ab0ce2 0x26de3088197136e 0x2ae444583471271)) (q (w 0x32340b78141028e 0x1a2c44b80310ff6 0x2d6a1a3cc89110a 0xecc4c34ab98cc6) (w 0x73440d83470767 0x70441c81d70fb6 0xc43fd8c8d02de 0x3224442889510aa))) (q (q (w 0xd1e643888482df 0x10224c3c0310ff6 0x20e2562c1ef062e 0xdb257dc3e10a8e) (w 0x151c41c8b3d8262 0xddc4418afb15fa 0x5bc01887fb1102 0x1344328416f930e)) (q (w 0x7fc1728b7c930f 0x2544448881b05aa 0x19bc2fe85d10bbe 0x22544458625112e) (w 0x5bc447868d10aa 0x22041bb88830776 0x19fa57dc0310ff6 0x18445bc8c2d9686)))) (q (q (q (w 0x18942ef88971122 0x222c2e8816f111e 0xeec337850f085a 0x20e42a8888d0d1a) (w 0x22041bb888307c2 0x5bc44780310ff6 0x2d5257dcafb0a6a 0x177c4454b5583fe)) (q (w 0x2bec33088910cde 0x2bee0b7888f0d1a 0x9543d683971535 0x19bc44585df1122) (w 0xdb41b580550456 0x220c0b7888f0d1a 0xc43fd888106ee 0x2d140cc4c8795f6))) (q (q (w 0x95414582951536 0x15464388970bb6 0x1a34337836d06d6 0xddc441816f111e) (w 0x2bec01887fb1102 0xa56495850682df 0xc43fd816f068d 0x163c2e985a48063)) (q (w 0x14dc2718c6682df 0xe945dd83fc868f 0x2bee268858a9537 0x2d16107821106b9) (w 0x20925ddc1010a0d 0x1a342c44c878746 0x286650c814e9913 0x2352644c2051911))))) (q (q (q (q (w 0x1e44f94c8d8e32 0x17ac2f082bc93e7 0x324606e84f0991f 0x106420b851b1775) (w 0x27641a64c938cd6 0xe8c4bb8a5a992b 0x325e20d8419065a 0x57a64cc0e10699)) (q (w 0x309c6144c9b810a 0x217642e87609853 0x327620d84151481 0x1e02260c4c10b15) (w 0x128c28a4c9f8d52 0x8140ae4ca18a26 0x32960f48a0c9947 0x3e4653c37706bd))) (q (q (w 0x1fc0ac4ca9865a 0x1ba41384cab83d2 0x283e28f8a0e995b 0x572657cc1507ed) (w 0x71c2b74cb183ee 0x32d60e0856e9967 0x274a65bc2fb07f5 0x58265cc43b0bbe)) (q (w 0x199464b4cbb8366 0x32f65a185b8992f 0x227465fc3a315f1 0x184465e81969983) (w 0x1bda65ec41b082e 0xf546544cc3865a 0x143c02b85129953 0x331e02a8514998b)))) (q (q (q (w 0x110e2218cc98b9a 0x249e2d189270c6d 0x177c21f8b931845 0x10646484ccb8006) (w 0x14d42c24c91882a 0x333e29f87b6999b 0x334619683730699 0x56a669c3dd0811)) (q (w 0x13142c34cd581da 0x335e0df83f68b0f 0x116a66cc6f70e21 0xe9453d4cdb810a) (w 0x33761e3835e94f7 0x19ba66fc5e711d5 0x338e3448ce18bce 0xd2a672c79d0c75))) (q (q (w 0x27541a54ce78746 0x17645d74ce98432 0x33b64f785bc99d7 0x177c21d8cc904a5) (w 0x19944bb8a3e9993 0x22c420d8419065a 0x325c461441b913a 0x147c5594c978d16)) (q (w 0x179464b866e99df 0x22c444e841b11d6 0x14fc1e389428837 0x133c04980b89163) (w 0x106e20d88d4992f 0xfda678c22b04f9 0x15042b74cf383a6 0x2664042877a99eb)))))))) (q (q (q (q (q (q (q (w 0x92c62f4cf7824a 0x33e620d812506de 0x58267dc24b04fd 0x33fe0908cfd80e2) (w 0x2ed2632c12118c9 0x14644eecbaf13ba 0x262436b860c9a03 0x1764470888718fe)) (q (w 0x18a468085d10ba6 0x1d345da4d018836 0x2ed44958a38976b 0x28e628c8419082e) (w 0x105c337868b13f1 0x13ca4fcc8e10bb6 0x6cc06685711306 0x11740b0815f0956))) (q (q (w 0x1dec29a85eb010a 0x49446a85131332 0x105420c8a3911b2 0x33e44434bb58836) (w 0x23ac0b086ed19ee 0x2ddc344857d1186 0x2ed446e85130cde 0x4941b7822b113a)) (q (w 0x323c5094cf78836 0x14542ab8b5319ee 0x4945da88dd0a26 0x10642794a138836) (w 0x337c4434cf7882a 0x32762e88c9d175e 0x3840ae81f91045 0x323266fccf7019a)))) (q (q (q (w 0x3842794c8d83f2 0x208a20ac4150832 0x45c2098415191a 0x1dfc3aa8cdf0242) (w 0x106c5da88dd193a 0x21446a477f913a 0x2104443811d12be 0x252c5bf83af19d6)) (q (w 0xe8c57c87b50f76 0x2ddc34488c311d6 0x236444e877f0cde 0x2ed446e841b1426) (w 0x284e042845c8eff 0x57a5dac24b06dd 0x2cc2646c02f006e 0x119c2b04c9d80a2))) (q (q (w 0x5840cf842b19bf 0xdb4289844b086e 0x112e0928c8d16b2 0x323422589c70825) (w 0x112e20d877f024a 0x2374225851911b1 0x198465e4ceb91aa 0x189447088eb0ba6)) (q (w 0x145421485350876 0x1dfc0928c8d0a26 0x274a65ec41b19d6 0x17ac042824904ca) (w 0x23546758865166e 0x10ac231836f197a 0x2cde3bf841b191a 0x2ddc44386ed1185))))) (q (q (q (q (w 0x8ac59b85df0496 0x1894475836f113a 0x2cde20d8ceb11aa 0x208c4598a890829) (w 0x17f410281f91186 0xbc01b8163113a 0x18944758b370fb2 0x33ac3bf886511aa)) (q (w 0x323421444158836 0x18944ee88ea8fb3 0x105646a84150896 0x2ebc3bb89ef16f1) (w 0x18944758667082e 0x219620a88d911aa 0x10544eeca3911b1 0x2372432c86511ba))) (q (q (w 0x23644fcc9f90d12 0x23842ef866f082a 0x230a51cc8d510ca 0x9ac5bb87bd1982) (w 0x23ac6808baf11ba 0x219447085df1472 0x105646a841511b2 0x17241b582d30c19)) (q (w 0x21412582811312 0x18a42ec888711aa 0xb4e20d84150ba2 0x19bc16989f911d5) (w 0xb4e47084150ba2 0x236409289990fb1 0x106c3bf88e105a6 0x237422589dc85a7)))) (q (q (q (w 0x174c47588d50d12 0x10542e8866f05a6 0x1056042816085a7 0x28ba225c07d04fd) (w 0x31041b083bd017a 0xb5c222477f86ba 0x219618389ae8fb3 0x26f2470c0370855)) (q (w 0x288a4d7c3cf07a6 0x38c34f49dd83b2 0x4c3c849f981a6 0x288e4088009001e) (w 0x28e625d84c5001d 0x404335894506bd 0xa7259bc92b125a 0x246094baf871e))) (q (q (w 0x1f141a64c13922a 0x273e08d89ce8f8b 0x19d2620c3ad0ce9 0xaa433c4cbd8756) (w 0x24d44ea83ab0696 0x330624784348553 0x339e106821119cd 0x5743cf80e70e49)) (q (w 0x454637872499d7 0x216a637cb0519d6 0x47c092883514ae 0x219a675c211041e) (w 0x216c08b87250e32 0x134108820f14ae 0x2b9417f826699ef 0xd8403c871510a6)))))) (q (q (q (q (q (w 0x4543eb885b0e4a 0x33dc41a8c6f023a 0x134675886b0cc6 0x5740b180ef00b6) (w 0x834108820f03ee 0x205c50f88568e4b 0x21bc43e872518df 0x834108868d0d16)) (q (w 0xe8c5328ce68e4b 0x217c0e383cd10ae 0x5740f08c6e94cb 0x299441a820d0422) (w 0xff41d0885694cb 0x1fc4294c6f8e5e 0x1f5e18082fd0fae 0x2996066872514c9))) (q (q (w 0x31bc675c7c115f1 0x6cc0fc8817074e 0x21f40af815d0fae 0x217c532886f0d12) (w 0x215a3ebc0cd0e4a 0xd8438889d519ce 0x47c42d886b0cd6 0x217c108820f023a)) (q (w 0x339a532c0ef0e4a 0xf141ad871113aa 0x252c1d74c6f841e 0x4944358ce70e06) (w 0x299441a8c6f10b6 0x215c392885f01de 0x187a392c0cd0fae 0x92c1b5461f8f1e)))) (q (q (q (w 0x1f5e5f5814e8f1f 0x2c92532c5fd0b49 0x28243384beb8776 0x26fa637c5fd174e) (w 0x4841b74cf78266 0x6e41fb4cf98492 0x340e03181549a03 0x1032682cc9d02c1)) (q (w 0x2fc42dd4d0783d6 0x3426389867e97e3 0x65a576c6e915d9 0x137437b4d0b8a6a) (w 0x19f2686c2130422 0x17f45d34d0f8a7e 0x334e0f58cd2974f 0xb6e2e484a505b5))) (q (q (w 0x344642b838119cd 0x339a67ac1c119e9 0x20d2689c85706fe 0x34561dd83e104c2) (w 0x343c2b5863118dd 0x14643e3876b0a7e 0x34665bb886f1a2f 0xdcc67386a919d5)) (q (w 0x3462673c8570746 0x339c42f8ceb9a1a 0x1a2c0b5885e99cf 0x21f43378857041e) (w 0x17944334ce799ce 0xb94392840a9a33 0xd3c42f83970776 0x20943548b4514a6))))) (q (q (q (q (w 0x1e0437483750dda 0x17ac5d3871f10a6 0x215c1068211041e 0x346443e88670ba2) (w 0x343438846ed99ce 0x150463646ed8dda 0x7dc4378835102e 0x215c0d9820503d6)) (q (w 0xeb40708a8294a7 0x2d1642b820d0422 0x215c10682111505 0x339e2f588669507) (w 0x33ae6258ceb10f9 0x17ac5bb4d0d99ce 0x84437b8d169a37 0x346443e84dd0426))) (q (q (w 0x1bdc5764d1799d6 0x1a340a68b7d05ca 0x2d1440b8d1710de 0x21dc105821114a6) (w 0x1bb442d84dd0426 0x33ac2e88d0d10a6 0x252c68a840c8417 0x2e9c4128777072e)) (q (w 0x21bc3468205029a 0x1bb442d820b0a32 0x21f42e88d0d10a6 0x82e42b8ceb1a32) (w 0x339c43e870510a5 0x844107866f1a32 0x82c42f88570746 0x21f44bb879a8ddb)))) (q (q (q (w 0x1c1610982110d12 0x57c41a80ef010d 0x1d4404281b303c2 0x1c9440b837f10a6) (w 0x14645418b45019a 0x1374433870510de 0x82c42f88570746 0x1d5427740878dda)) (q (w 0x8444bb420b8e16 0x13bc3a684dd0426 0x146c42b80dd09ba 0x114a043c0870fee) (w 0x1bb6210842d0956 0x1632184c3091675 0x198c0434705893e 0x1c963e08674810f))) (q (q (w 0x214251824b0579 0x57c289851506de 0x1fdc0668cf7024a 0x34441a8885b10a6) (w 0x2ad4354816b1a26 0x83c1d186750f82 0x21ac42b820d0422 0x312c42f420f810e)) (q (w 0xe0c356420f841e 0x3464107421190ae 0x83c548887c841f 0x21f23cdc6a90f82) (w 0x205e2e8820f18de 0x31bc2e9898b10e5 0x21f4043886b10ce 0x8444298817041e))))))) (q (q (q (q (q (q (w 0x1e6c356837710b6 0x108422c421190ae 0x21cc2d480850876 0x174c5bf885310ce) (w 0x19c463787bb0bb2 0x83410887f70bfa 0x21f4043886b0426 0x58a043c817041e)) (q (w 0x4644cc420d80f2 0x84626b8b84841f 0x2382109c2d31005 0x324c10942d38912) (w 0x1e6e64882128d5b 0x2de23fbc5d71489 0x2c06348038ba6 0x205e3358bba818f))) (q (q (w 0x300a126c0030499 0x71c61c483583a6 0xd5e29f835690a7 0x2fd242bc2f91839) (w 0x1984401485b8baa 0x217e3318d0e9007 0x308a126c0730499 0x1452433c459006e)) (q (w 0x19845f8486b818a 0x21ce2c78a4090df 0x22ba43bcb5d100d 0x2f04517487d945a) (w 0xd2c1618389017a 0x28ec1b08269069e 0xcb455a86ef0d52 0xb0e04382350cd2)))) (q (q (q (w 0xb0c13482a30695 0x8d419686ef0d52 0xb344d982688547 0x8d433485d51786) (w 0x2f434e42c390b6 0x169c1b080251782 0x2754492892d069e 0x106c19686e90dce)) (q (w 0x87c334858f06aa 0x238604382350baa 0x1aa4151801b069d 0xa8e1aa841b065a) (w 0x7c34e84e10cbd 0x10415187810b4e 0x106c37c88e104da 0x8d42ea85bd06aa))) (q (q (w 0xcb4161858f0cd2 0x21c42d85f3043e 0x11f44d4865e8587 0x1e042d385a5010e) (w 0x2b6c1aa841b0546 0x9b4020885b0be6 0x19a411a85d50b7a 0x8941a742a38b1e)) (q (w 0xd3c64f85a688fb 0x53c4a0891c91c3 0x26ce32e8b609283 0xe2e1c4838b06b9) (w 0x8fa516cab10b75 0x92413f4a2f807e 0xc0764a4180de 0xcd41b04a458016))))) (q (q (q (q (w 0x2ab42764a53820e 0x2f8a541c9350e9e 0x13bc2768675004a 0x2ac604389350e9e) (w 0x21c34886b901c9 0x151c29f884681cb 0x2b6e25a88f88d73 0x3c00480130f55)) (q (w 0x1c142c44aed8fde 0x15ac4b8891c8e0b 0x43407249718a32 0x1ec259dc101020e) (w 0x25d40cb4b45924a 0x2d761d2867492eb 0x19941968c1507e9 0xaec5d74b79878e))) (q (q (w 0x26c40c5818d05be 0x10c08842bb8356 0x1442088c35f06ba 0x144216fc05500b2) (w 0x14124d8c04d00a2 0x10d22a5c0fb0a96 0x10540184ba78e76 0x153c4de4baf829a)) (q (w 0xfd25ddc0870a92 0x14225e1c7c10e5e 0x21c1b14509865e 0x22e043808a86c7) (w 0x8da500c0871401 0x21c3a44237810e 0x1a4604386908e93 0x1a52000c0870001)))) (q (q (q (w 0x21c4d44695810e 0x1a7e043869e9353 0x1a7234cc0870d31 0x21c37c469d810e) (w 0x1bee04386fa8df3 0x1a6a37ac0870de9 0x21c355469b810e 0x2f1e0438bc68d57)) (q (w 0x26f2089c0870225 0x21c5f349bd810e 0xc16043830497c7 0x3f2078c08701e1) (w 0x21c62240fd810e 0x1dfe043877e97cf 0x1f124d7c087135d 0x21c4fc47c5810e))) (q (q (w 0x27e61e68cd6810f 0x1a025f8c131133d 0x186c4884bf58cae 0x1b941204c038c2e) (w 0xdfc01846e58d3a 0x307634e86f8982b 0x2c8261cc42309d9 0x178463f4b218a8e)) (q (w 0xe0406e8a66988b 0x1e4063877298df 0x247a648c06f010a 0x494648815f019a) (w 0x183c62288fd101a 0x31bc33086630d06 0x71c2a38bf51642 0x311445d4c93879a)))))) (q (q (q (q (q (w 0x1984341860f1926 0xf342a38b210cca 0x324c60a8a5c9927 0x324e1e681c70a8e) (w 0xfe42b882e5155d 0x1efc223872f131e 0x158433a84670f82 0x10dc289868f168e)) (q (w 0x17ac4be886706da 0x49464888f302be 0x22ec47e851f101a 0x324c2b283eb188a) (w 0x2c8433186610cca 0x71c2a386830c1e 0x2242557c191079a 0x87c4454b47843e))) (q (q (w 0x31142ef8c7e988b 0x2abc60a8955168e 0x2fd43078b210cc2 0x71c2a383cd0d06) (w 0x17ac0428282955f 0x2abe6358aae9643 0x192a5a3c2630c95 0x21ba15cc2b9055a)) (q (w 0x21be2c786110ba6 0x19c357c6910d5d 0x1bd4371823e988b 0x14fc28c891e847f) (w 0x324e29b8c2a9923 0x4c004800f0f49 0xd040724cd79212 0x165405e80450dee)))) (q (q (q (w 0x140448e802502fe 0x13bc27686750ce2 0x1f243a789351392 0x84c61a885f0f8e) (w 0x1656331853f09ba 0x123c673c69f08c1 0x9421180bd008a 0x13b4280891d0ad6)) (q (w 0x1d3c4e4898f09de 0x13743e387c90f9a 0x28ea675c6630a7e 0x8ec30e83d31a12) (w 0x3426095851299ef 0xb6140802d04f9 0x43a686c51b1239 0x2f4072410f8d2a))) (q (q (w 0x14f429b8aca81cb 0x34461d08c989a1f 0x198c2a880fb0a09 0x34562ef88f69a27) (w 0x225268bc4010cde 0x10d268cc915063e 0x58a68ecacb0e3a 0x9ba68fc161018a)) (q (w 0xdd411a8a3b0e1e 0xb9402d8279112a 0x23da387c6690ba2 0x25ec1a74d218bd6) (w 0x22541ba821f06be 0x58c07780cd1a42 0xcb4334870f02c2 0x345c48783ff0776))))) (q (w 0x1c3e200866f1156 0x11d608b812108e9 0xdbc027827904a9 0x1c3c45f847502c2) (w 0x10041ff82970cde 0x2799a2e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(19,127006949040225),(22,1044931881915957381),(24,11274756136),(36,84929621543246900267909127),(41,113260906021007),(67,1842008535035191302),(68,963862685005815845),(69,571691990604855458332577273115799808278545),(75,1153027620096704575),(76,1153027618216861757),(80,279807093712985201993234776081),(95,10404224882845128286229),(97,1531272253495500819),(99,1035946125218201747),(114,163423802254450953630540414980),(120,8052809885670516225224695043317785),(121,93696104730989123407650835),(123,436897546393354271),(126,14647012062339038109700),(135,163424406791147737239764647940),(136,421996328048354498179238603032272612556818),(137,212945636025492529259076435972),(155,963857191877664901),(162,26599393549769103206694932),(166,15099961385),(171,1035913683047817277),(181,1396151622304178214),(183,1603343596999467044),(189,633893309312690445698806743186),(195,7933005275836798148755),(203,210014305050718),(204,1153027619761283232),(206,7047381403118297317523),(219,34155991790799199838453791),(261,169880452743188),(262,761196308224704645),(263,1040449724912705683),(264,77380144799407919582142609),(265,548888),(276,11544076420),(283,2150190453584585897409895756611588),(287,262460819745340580137078677510),(288,10847144907794660253702),(289,10847144912193109417990),(291,93393356740225405496377380),(294,127007083274375),(295,1085495069048758447),(297,8560329690579020873862),(298,1035923583082487942),(299,1035927981531652230),(302,3210026233590788128799),(304,210012559884319),(305,131407076245678),(306,1035945575865442438),(309,3481957),(316,8670839014386811740292),(324,8560329699926614810820),(327,1040440927611699297),(330,124825944703176459210506262),(337,59488956659650241290534362150435323908),(340,1878031834496253997),(344,62129319575590),(345,77380144857965164930662604),(347,6383316631413488566420),(348,8892402627796626940069),(349,318541185977412686956187226029941211709588),(350,1035941177416278150),(353,886396200108261897898589257769),(361,14832672917),(362,4169450606599632306224),(365,70126220897290830721892486),(367,122060220457095),(386,277330607695589446404865884176),(388,62870599741582824055120008),(392,72845455265533977341075596),(395,8633945523490613641361),(396,633898146528692006746655572128),(397,72845455256526777146785932),(411,8458747764780866768521340322742290),(419,35666890756857810747916310),(427,436896996436402229),(429,11437260579666835849238),(433,7748172656298043570064813774610476),(453,93696104726487173115076646),(454,15975159623998677336090),(456,544751652698575308123723169932),(457,459420494144782389),(458,855787295844065437),(471,210012559908895),(472,117268165960611931365933084),(473,77379886400846562447302801),(474,7121298993149721706653),(476,12685009052),(494,8633945526239057166495),(503,53332152991809),(521,80273342496835),(522,905316444572688534),(525,1491011),(526,887298196832829572),(527,896305396087570564),(532,13423386756),(533,13691822212),(537,1468220762757849094),(538,1468229558850871302),(545,127558852731015),(546,131957436039342),(547,15906472108),(548,131407076188334),(549,8560194566646207381637),(552,6198822165229935296552),(555,72846340826363998915141768),(560,15053020595190753755202),(562,923326993851793540),(565,932334193106534532),(568,986377388634980484),(572,57181181976653),(574,11363446580124630286341),(585,108203214755541699263078479),(595,1035950524204638342),(608,9445746397715132317841),(620,3121473),(641,3578920582118912606239),(644,11363464597822077575193),(658,1878052727767580698),(677,846786653540582525608260788249),(707,8302034753246612496544),(714,495449291230994456),(715,208913853546533),(720,3113149),(736,13208364209366475784230),(737,1049465721200238742),(743,47832782577689),(774,131957435981998),(783,14462751817976295047214),(785,981902380337037398),(786,16175079625),(787,1387141674270367769),(806,8486358058452787724441),(807,3579064714901120925728),(813,47833118375967),(815,1945619916787433522),(834,279805581928377254618262143007),(840,1751936540138848260),(841,2810165),(842,1769950938648330244),(843,869295344739147911),(844,1787965337157812228),(845,1751958533056086060),(846,1823994134176776196),(847,1842008532686258180),(848,1724931989905801296),(849,3416124),(850,208914793013293),(851,154487289954324),(852,3547445),(853,1769972931565568044),(854,188022327369783),(855,1193490186344906756),(857,3252489),(859,15089778950056423038980),(860,117658348167263),(861,11843079942089057009684),(865,3449113),(867,3514649),(868,3547417),(870,3318043),(871,3350811),(873,292768064666533920),(874,3547421),(875,16040517807),(876,3547423),(878,3318049),(879,3350817),(881,3252519),(882,252559716987521837668862312452),(885,3449129),(886,1044945619904946245),(887,3547433),(888,15237289861050295271450),(889,14942340130748496445506),(890,1783483730447679532),(891,1878065922376876082),(892,1819512527466643500),(893,1842030525603495980),(894,195720251244580),(896,1896080320886358066),(898,1153045214430617760),(899,20737523772),(902,13208400242012188368934),(905,3137847),(907,93998336303003415255498774),(908,905311496569036933),(909,3187015),(910,3252551),(911,3416177),(914,3539004),(919,3547457),(920,3318087),(921,80273342496875),(923,756685010740740136),(924,109960961769604),(926,2271904730338006202848682145497134),(927,391847255998717981),(928,864771401797632064),(929,1080944183911415920),(932,59152755425690987526808712696490737700),(935,3416405),(936,905316444572688532),(938,3514709),(940,188022998622278),(942,210014305050686),(943,140752992075840),(945,963850593599782998),(946,210021687746678),(947,819735405523927094),(950,10367507070271575687200),(951,279807698175895009308828893216),(952,2891889),(953,1035908187637710950),(956,508966138500743216),(957,1035946124077498521),(958,8523260553797850284096),(959,231980319633815929411054522488411987144528029234020356),(961,31132422651478839509983240),(963,3449191),(964,3481959),(967,127006345191593),(968,684627416702812184),(969,436897545923584029),(970,15053047628335000698926),(973,186922882850869),(974,3481969),(975,87971199107205),(977,103366958043227526810714191),(978,1008886589873487968),(979,80273342496820),(980,3137644),(981,657604719426961424),(982,62129319673894),(983,4353868498943189983263),(984,881506399244266207247021187092),(985,7084373967159050666048),(987,210013029670967),(988,13134568226420125245481),(993,17181843687),(994,419245489656327940694835022079388746301444),(1003,1785012996067018162277865350152212),(1004,131957436039345),(1009,2629692),(1019,1612350795918270505),(1025,196820165517382),(1026,292766964886405152),(1035,103366404595866019574505497),(1036,2398328960301654081565),(1042,508939747000229929),(1050,436884902144049181),(1051,711649014467035166),(1057,689133764974657566),(1065,4058720581117842685983),(1067,508942495779233824),(1069,1612349146650828841),(1070,103669742742809814099181590),(1071,210014103674967),(1073,115759000938956105846243350),(1074,8633945523490613698722),(1075,1044945627757322376),(1077,118210788761747),(1079,508963389050437670),(1081,13134550211471859949609),(1083,900803498021822473),(1085,11879620740),(1086,7932964725840985636894),(1092,131956831281204),(1103,574464933503090080909326614660),(1112,1544788004341030967),(1113,10469515325),(1122,215420307399721715249061290004),(1131,6752265019837868179496),(1133,35666780062882018175148054),(1135,824242854582845492),(1136,257521149362949080337843781652),(1137,1071984270166646953),(1139,1391671665465507876),(1140,633896029395852146353091379345),(1142,118210990170247),(1163,11437274090465718059046),(1164,29319919365771333220900886),(1165,210013029589023),(1166,12618104422856315822102),(1167,3579091737047298474004),(1168,69823140833611887920095368),(1169,12281241623),(1170,3416421),(1171,34156213174255431224787012),(1172,10920981434131632431142),(1173,3383639),(1174,3383607),(1175,1785005566613209172068741805162504),(1176,292180447927025258976732454934),(1177,210013230915615),(1178,3416445),(1179,1715924790650994720),(1180,486442092378914896),(1181,486442092378914848),(1182,436900846807654432),(1183,1720439936425713726),(1184,2393557092557860778727296989315092),(1185,188572552904759),(1186,12617996333166656643094),(1187,93694961032856553415680031),(1188,122060220391577),(1189,3383679),(1190,3137917),(1191,209464884707390),(1192,531476437237407773),(1193,47832917049375),(1194,160950945671164982053786910752),(1195,3121521),(1196,16175128801),(1197,508967238281003088),(1198,11363568183911840456729),(1199,1013397337601654920),(1200,869282149525799048),(1201,13208400242012188368966),(1202,3137877),(1203,47152460819958130486222870),(1204,2531613),(1205,3579091737047500029983),(1206,869283249036984350),(1207,5645379301272462032926),(1208,4353868502242194751510),(1209,3137889),(1210,34155954870293305160761376),(1211,1860051523867394098),(1212,3449141),(1214,17181515945),(1215,140749703553078),(1216,140748091883550),(1217,2892117),(1218,148568824826192081376132628492),(1219,77380144848956865694474416),(1220,1044962120432017577),(1221,8560329699926144901289),(1222,5608269612852319682584),(1223,3514721),(1224,1445708812606111776),(1225,2629941),(1226,1932097572764778528),(1227,15384836788193312669716),(1228,127008023060630),(1229,3449173),(1230,24785488329527494355091468),(1231,123709487833238),(1232,53332152991764),(1233,3137857),(1234,5866753748655124512796),(1235,7121168378863580069916),(1236,32039596730626465721270276),(1237,17181843657),(1238,725165861937512478),(1239,262470492037476332793527459884),(1240,122060220211335),(1241,48382538571796),(1242,9445818456959310438560),(1243,4169450606599632306256),(1244,12281438231),(1245,3514653),(1246,262470492037476332793191841836),(1247,100616656568455),(1248,7933005284632488460420),(1249,12282150975),(1250,6715317452202982998039),(1251,118210990096519),(1252,3449175),(1253,3246874684091592335385),(1254,3579091732648782200863),(1255,5866771764703707332743),(1256,6198831174628346757150),(1257,1044947826982305928),(1258,3416373),(1259,10367340416192292995092),(1260,2793781),(1261,217902232402538453024372981780),(1262,711652310518341665),(1263,3579060207451256389661),(1264,48382270152733),(1265,12545173116194677620765),(1266,725163659089150004),(1267,7895931627206777421888),(1268,725165861937872926),(1269,127554691555464),(1270,1013428126947205270),(1271,3383655),(1272,2941285),(1273,761196308493181061),(1274,4353940568633466404912),(1275,3468267139824309649446),(1276,11806208974138999300121),(1277,77380144857964063808397509),(1278,34155954726160522751115296),(1279,118209782243481),(1280,33551491928950896100589612),(1281,3121461),(1282,270246767524986900),(1283,252230719546564633),(1284,3121509),(1285,2531388),(1286,7416311777694326096017),(1287,1531277204183556121),(1288,905311496300576913),(1289,8560226109437798326425),(1290,2398346976349900914726),(1291,35737819324454),(1292,26598877040935039339249684),(1293,103368729025237493637333062),(1294,1040455221933965336),(1295,252230719546621981),(1296,11363568181163262910484),(1297,981897982155882520),(1298,3137879),(1299,115759001083088888255889478),(1300,11806353092075854364703),(1301,26598877040935039339233288),(1302,59489240650539215899052608955766726694),(1303,10846928735012546469897),(1304,2891836),(1305,436897547735760928),(1306,11363464596172743024676),(1307,16107765869),(1308,8634089656273023344775),(1309,93696104730989123407880230),(1310,93696104744503220824875046),(1311,3375217),(1312,8560113501852780404871),(1313,4353868502242261712928),(1314,10470203527),(1315,3121495),(1316,97019543903250137147932680),(1317,141303351869537),(1318,508963939410493488),(1319,3514711),(1320,89464347826480609927438374),(1321,93696104843579114092019731),(1322,1531272257320951837),(1323,3578920582118711279647),(1324,633898146528692003996467200157),(1325,3375164),(1326,240188780625044442153583312928),(1327,108205613039445111506534503),(1328,12617996333166656798775),(1329,131953610039350),(1330,1603343596730990628),(1331,160950945671164982053786877972),(1332,11363464596172608708628),(1333,127008023044148),(1334,752189108969980039),(1335,186922883014676),(1336,436900846807515168),(1337,21542830140),(1338,3984789486886149554208),(1339,3984789484686924972064),(1340,103669742715787666243502102),(1341,208914793111597),(1342,120410952949910),(1343,77379886400854259230040221),(1344,1040449724778725430),(1345,229254080643149),(1346,1785012995462407642489164067422228),(1347,10469187605),(1348,22885007420),(1349,231453103898644),(1350,396349756315967508),(1351,11363446580124630458388),(1352,3113073),(1353,2793585),(1354,62128313221140),(1355,1720439935351873598),(1356,9445818439364976550033),(1357,14020966683637904154656),(1358,9445818460800285515857),(1359,720663361822457991),(1360,693273020434064477219409018897),(1361,14429634655),(1362,396352505095036948),(1363,864783493337776153),(1364,96716463916146682937737233),(1365,8892402627796626964589),(1366,25501999173),(1367,436884902009806879),(1368,69288159433608959280967893300440875014),(1369,48382874132505),(1370,3547447),(1371,141294559559732),(1372,423386749323100180),(1373,210019539665006),(1374,945844527621523348414551400497),(1375,102770058257940442025107476),(1376,1387138925356941337),(1377,59379534151700),(1378,579414276066963901515499298961),(1379,3375212),(1380,7084310920612692525120),(1381,14610298737421724516418),(1382,279807093712985201994241540128),(1383,14899929111),(1384,123314603042287727034376258),(1385,109961631965205),(1386,100059920670745),(1387,105565330546713),(1388,11363446580124630417433),(1389,1080973868241920017),(1390,900799097895395409),(1391,66497856775238581375606917),(1392,864776896871931929),(1393,96718234826097957221507104),(1394,3481897),(1395,84930876002923001273417736),(1396,1785067471473744751977227037753366),(1397,186930197889106),(1398,981897982155816976),(1399,7121298999746992791697),(1400,968361341395042451),(1401,103668635911130597608833032),(1402,103367511405016790554009622),(1403,292766964886462496),(1404,25502294076),(1405,9445818456959444656288),(1406,963862685744357416),(1407,8276094662233603991439555902849056),(1408,127006345191599),(1409,84122572750881),(1410,87421443252359),(1411,93696104744499372399837215),(1412,716158662683574420),(1413,1040455219181781016),(1414,30789882757149),(1415,58034675057157776897900608),(1416,864776894657568821),(1417,122060220588185),(1418,436900846807556125),(1419,117657945448500),(1420,4353868500592994271264),(1421,169881794781237),(1422,3137893),(1423,7416352313389977116820),(1424,905320293467455641),(1425,93696104730989123407626259),(1426,104465886863513),(1427,106115154305174),(1428,1585320401255989280),(1429,217896187330714006963695591444),(1430,115154169283418501283086356),(1431,2793532),(1432,118210789040281),(1433,4353940565334864412720),(1434,15638257716),(1435,1022566885453503855081363529753),(1436,963859941059395735),(1437,215421516141055859897210675204),(1438,118210252169375),(1439,100615380787239),(1440,35667481138245358936784944),(1441,3137895),(1442,1032535084037082600784714342420),(1443,596758434119235748101247860910),(1444,104464745152564),(1445,91269531877428),(1446,23958749244),(1447,59489889687644719326815724927050891286),(1448,123709488226502),(1449,13356163207),(1450,633893310382804291448137588897),(1451,123709756727494),(1452,118210789040275),(1453,4353854988144777281556),(1454,25501900845),(1455,8633945525139679756445),(1456,48384015040532),(1457,13577880060690558484528),(1458,7084274891259944075280),(1459,108202698242201285109932073),(1460,468428241343193129),(1461,531484135966359612),(1462,48384350543903),(1463,210012559826975),(1464,486443190145482772),(1465,13171484235866900856880),(1466,633898146528692006745246269599),(1467,15571099841),(1468,19647258430258388494843926),(1469,45085144612884),(1470,633896029395829624506663829661),(1471,3449189),(1472,15772491888),(1473,128106594435124),(1474,9445746393866908729503),(1475,468428240336527389),(1476,981897982156210240),(1477,9445818456958974943392),(1478,9445746390018416705693),(1479,9445746396066401747101),(1480,1603389776219398180),(1481,127558852092039),(1482,1080943079768596521),(1483,47833118138397),(1484,3210026235789811384351),(1485,11806208974138462437407),(1486,3247018815224801386518),(1487,62870636594536924620849285),(1488,767558489734897463723628347399),(1489,62871559003799854209179781),(1490,1080973871395774505),(1491,1837524728295251974),(1492,4169256928723025133600),(1493,16175145012),(1494,27985322044),(1495,8301940144665598804025),(1496,968387732626989206),(1497,210014640152623),(1498,127005875314838),(1499,767558489734897463724165423142),(1500,3113067),(1501,262472003526792244406432153644),(1502,25501900859),(1503,3416141),(1504,108203214755541699262603271),(1505,14056711752231344865328),(1506,19608222563471558257247563983519793174),(1507,102762605773346755779280900),(1508,1603340847951962180),(1509,210014640627806),(1510,1071984270166909129),(1511,115465402812503065958670368),(1512,1441187618846343200),(1513,108312969494662),(1514,732891937394475107831146151941),(1515,17281748935912820717339926705188536328),(1516,968378385771577503),(1517,14610325754071686414352),(1518,515044718975996963971539378321),(1519,210022761488502),(1520,579421832775745762476176982148),(1521,14905446628855839596585),(1522,106690950460167170545598472),(1523,28317776302989068642133190450579977017154502541316),(1524,118210990366855),(1525,100615985504319),(1526,33248928320056224098156576),(1527,130869466852464702311833605),(1528,123709488029855),(1529,227055459901495),(1530,210013029646387),(1531,4169432588900238893109),(1532,125732639139953822296227878),(1533,122060220317767),(1534,8892371093253386739848),(1535,170980568129567),(1536,1711554782424662098),(1537,131956831281231),(1538,3984789487985929682976),(1539,14942340134597927993410),(1540,14610298741271156064322),(1541,210014103388215),(1542,8228216242957416915008),(1543,12986944725439058542609),(1544,4169450606599229276177),(1545,1080983771162443888),(1546,92363339276341),(1547,194070111043639),(1548,8560226111637156855941),(1549,1044947826981871749),(1550,262463237744553761983627837444),(1551,118211393167519),(1552,8560226109437932347527),(1553,1044945627757215876),(1554,8892375589155761168519),(1555,1044949476249747589),(1556,1044949476451098822),(1557,3579091737048640651284),(1558,197370256932926),(1559,923348437818286213),(1560,578539513939236769778528472925482716512297),(1561,194071722049630),(1562,4353927050687087837216),(1563,127005875363999),(1564,186922882973773),(1565,1531272257320755225),(1566,1468220762757849127),(1567,3874253156325813428256),(1568,25501802525),(1569,767558491468895913001336619015),(1570,19948751844240868136501252),(1571,186922882506757),(1572,208914457567285),(1573,16175136961),(1574,16174883009),(1575,12986944728737593425937),(1576,9445746397715132653728),(1577,9445746389468392456351),(1578,508966138500931664),(1579,25703620668),(1580,1049456922959610009),(1581,557139212270719285252192338054),(1582,1035941177416278153),(1583,8486515702033475092617),(1584,123709487833241),(1585,1724943535046279218),(1586,100615582810247),(1587,292183169190859650092543246358),(1588,111225344855152483302244369),(1589,3137596),(1590,3579091737046694494237),(1591,19647332235247982129446937),(1592,1720437186975481918),(1593,4169450606599632330769),(1594,87971199090823),(1595,968361891486441620),(1596,118210252169369),(1597,62129386946608),(1598,6198813158030546354216),(1599,130857454854241),(1600,100617059295385),(1601,210013029851198),(1602,1585320401456857113),(1603,508942495779299369),(1604,1013431976714576025),(1605,1035923583082487959),(1606,108312164221061),(1607,1049451976231035014),(1608,436896996771758100),(1609,29319808829440774092619796),(1610,12580949705037439189012),(1611,72845344589573134576918664),(1612,11363464596172608782365),(1613,905316444102901908),(1614,968374535467376775),(1615,2924853),(1616,14430101654),(1617,1013416029299327124),(1618,7416307274094698725521),(1619,767558489956258394258014412822),(1620,11437512780696078508057),(1621,6235715653377287422097),(1622,125732122414916735919751176),(1623,2393485284176568275008928950255638),(1624,869281050014171284),(1625,12986944728738331893791),(1626,12986944728738331615257),(1627,96716463925153882192478225),(1628,1040449725181534344),(1629,84122706968609),(1630,25501802541),(1631,208914793111605),(1632,1468229559052197894),(1633,15385116036111368904757),(1634,14899929223),(1635,118210788909191),(1636,1040449724912943272),(1637,15503794311),(1638,1153045214430625887),(1639,1720428389808480311),(1640,11363487116369903132692),(1641,579414275993122874328551252121),(1642,48362788857869380527128708),(1643,1008926177124515936),(1644,1400684361875603506),(1645,8560226109437932544153),(1646,93696104744499922289967126),(1647,1008928925903593630),(1648,17181843625),(1649,16175079593),(1650,15680241429891399680048),(1651,262470492037476332790507159556),(1652,15385327684401389543474),(1653,115758558374743017687539778),(1654,124825944775242850415198246),(1655,53330676457497),(1656,1044931881915940903),(1657,96717644530288698296041501),(1658,12986944725439729623065),(1659,4353895502947090341935),(1660,100616656593031),(1661,8560329682331811217544),(1662,905311496300576903),(1663,905324141154082951),(1664,96716463925156082222358557),(1665,693273020434064477219409002513),(1666,7932924198398115102855),(1667,9445602264933595340953),(1668,122060220588179),(1669,210021687107687),(1670,12618104422856248205334),(1671,119687567288493311217205314),(1672,11363487114170745634845),(1673,12617969311018800898073),(1674,15772492007),(1675,1058472918978650289),(1676,1058452027183333416),(1677,123708548587689),(1678,262474119257666047147430658054),(1679,87971199082632),(1680,15772491945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569932,get4 s2569932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19bc2e88a4d1701 0x1c3e4be88f688eb 0x213c480855108e9 0x100417283e1024a) (w 0x9e43cf8d17121e 0x1004387447587fe 0xb942e88a5092f7 0xd7c38a8ae5046a)) (q (w 0x3bc334832d06ea 0x25ec44a866f0f3e 0xeec13c8475117e 0x345c487840107fe) (w 0x91c1a742799156 0x91e1968375046a 0xd6a1ffc2351475 0x2cca200c23501f2))) (q (q (w 0x345c48783bb05ca 0x1a042a68a0088eb 0xaac211854d8cfe 0x21cc2d2884f065e) (w 0x252c1f08ad906a6 0x1b9c45f89d5124a 0x37413882470dd2 0x18c4558383043e)) (q (w 0xc8c18f8aed112a 0x23941728475122a 0x11cc13c8a230776 0x163c330846908de) (w 0x3462123cd17121e 0x243c12385d30baa 0x6f40a942479a2e 0x9e65fd85be837b)))) (q (q (q (w 0xc8e49a85a10819 0xb0a23ac42d1005 0xffc1a583cf0556 0x24b44ea8661065a) (w 0x24942d286e713de 0x17542c7821f0dd2 0xdac645836c8b43 0x16b4123829710e7)) (q (w 0x25ee2d08268848f 0x91c45f823506ea 0x175417288ab043e 0x1c3e3878247912a) (w 0x14fc2a380371085 0x1d445a0816108ba 0x23dc25a85eb010a 0x2bb43468cd709b6))) (q (q (w 0x1984234847308de 0xb942e989150c22 0x91c18f8915063a 0x1dba526c70f080e) (w 0x1a3466b84b503ae 0x1844239846f08d2 0x335a3b7c9150ba6 0x288c3b7868d0a3e)) (q (w 0xc7c576870f149a 0x11a41728247063a 0x19ba123c47308de 0x91c48784698bbe) (w 0x177c63f89090d1a 0x91c48785f911ee 0x11ce34f8ba6848f 0x1412387c0e902b1))))) (q (q (q (q (w 0x534018476f820e 0x15602a8a6c949b 0x28ec1d18bad0e21 0x191a528c8ab06e6) (w 0x31fc484868909ae 0x2cea536c5f70bf2 0xc92576c4ed004a 0x91c148832714da)) (q (w 0xa4419385db052e 0x31fa536c247052e 0x242453685e10bf2 0x2fee2fc88e2974f) (w 0x19944ac8a511229 0xf1c2f085c90456 0x29b412388d10bf2 0x17845fd4a51974e))) (q (q (w 0x29465368a51117e 0x214536c11d12bd 0x322e02b8264974f 0x91c4688ab31155) (w 0x264e4c983f49a2f 0xfd2599c5d31665 0xe8c1e383730fc6 0xdbc08e83e88fc7)) (q (w 0x346614d829706d6 0x234417287e31155 0x204468c88bf048e 0x2cca68bc2471a2e) (w 0x2944487866105ca 0x34643f188be9a47 0x22ac12388d105ca 0x1a2428f89089a33)))) (q (q (q (w 0x245468c88110cde 0x22fa68bcd171a46 0x34661dd83c706d6 0x345e12388d11a2e) (w 0x175411a821f12f5 0x348e040845a92f7 0xcc61978331046d 0x2d3a357c6af00c9)) (q (w 0x23da5a7c431021a 0xfea323c64709aa 0x18a45c04d2583b2 0xa4412c8d27864e) (w 0x34a668b8247052e 0x345c6948d211129 0x34a61dd836a9a2f 0xa5c1488d211a4d))) (q (q (w 0x49412b4d21848e 0x952693c16100aa 0x331a027c04f04e6 0x18544de427380b2) (w 0xb941d183fc998f 0x34ae12388d106e6 0x152696c5190add 0x95c688883103c2)) (q (w 0x1ca44ea8355052e 0x243c3348b07109e 0xcb4393892d14a2 0x22ac1b98d170456) (w 0x152418c24711a2 0x95c4188d2b0366 0x345c528829706aa 0x219c47b48319156)))))) (q (q (q (q (q (w 0x11bc1328163160f 0x92414b8a51009e 0x345c13a8831117e 0x13c0d98d270366) (w 0x349e68b829714a2 0xdb4289819f07d1 0x91c14d812502c2 0x345c14b8a51009e)) (q (w 0x57a14dc831117e 0x99414b804f160e 0x11bc52882490536 0x20c445f8d1704ea) (w 0x4745cc884e809f 0x234417283a3009e 0x20c445f88ab048e 0x13e14d89011a4e))) (q (q (w 0x9d668b82750cdd 0x242434482b11229 0x13c408827519de 0x91c46882e51156) (w 0x345c1158a51121e 0x17dc2fc8646809f 0xa5c1238327064a 0x9d66908291009e)) (q (w 0x9d43448cef1211 0xa44027832711a2 0x213a13ac297048e 0x1a244848aaf160a) (w 0xc9c1d18255064a 0x345c14b804f0522 0x191c12388d114a2 0x17e469082751022)))) (q (q (q (w 0xa4419383250bee 0x22ac14b804f048e 0x5bc4f882c2809f 0x20941d5839d043e) (w 0x11d469142478bfa 0x1ed447b87ef13de 0x256c33884ab096a 0x184440885fd0ba6)) (q (w 0x1a344848c7f121e 0x19bc34589150bf2 0x311c02389a884eb 0x27bc4cd88030e1a) (w 0x1eec25884ad1586 0x19c44ad80dd0f6a 0x147c2fe85d31156 0x243c330861104ea))) (q (q (w 0x1a2c484891518fe 0x23942f785f90d1a 0x31dc48042758cde 0x15d429f80cd0366) (w 0x15c2148c56b151a 0x144c3f7853503b6 0x240447b811f09aa 0x1efc4c782910a32)) (q (w 0x1a3c32584ab0cea 0x17e4027866f0aca 0xe8c557884f0bee 0xa46455827511a2) (w 0x14d429f85131201 0x252c1b683bb0d02 0x22fc08e86750f6a 0x2abc427829106e6))))) (q (q (q (q (w 0x234433088ab0746 0x17e463f890f04ea 0xa5e49a8cbe8523 0xa6e1e3893f0f8e) (w 0x22fc193c22b02d5 0x11be2fc8bfb0b92 0x1eb449f822b1a31 0x2ad4237890f0cc2)) (q (w 0x2be43da894b0f82 0x9d446888ab0746 0xa444848689122a 0x305441245ef8cde) (w 0x1a2448a85ef112a 0x242445583a30cde 0xa4613a88d10522 0x243c10c8cf10f59))) (q (q (w 0x2ad4354846f06a6 0x209433988950f82 0x242434489150bfa 0xe041d18cef01ba) (w 0x2344337804f1156 0x13e148881104ea 0x1ef44f78b7f1861 0x9d62c787b50f76)) (q (w 0x23dc2f588950ce2 0x11be68a804e8523 0xa422f7cb81009d 0x19842f785fd0c22) (w 0x13c2e8846f121e 0xeec60389f6809f 0xe5c1ce84090df2 0x11be29f856a8523)))) (q (q (q (w 0x2be431c83ed0eb9 0x1e2449a87970f96 0x18442fe878513de 0x18042ff89bc8bdf) (w 0x250c4a288628bef 0x198c1e381010f6e 0x198451381968bf3 0x180603481608bff)) (q (w 0xa6a323c21f0695 0x2f0c57c47978cc2 0x163c10f8a648fdf 0x20c6197834a9023) (w 0x19f2427c33306b9 0x169a431c5430c36 0x1a62110c221084a 0x1a7a2d3c6f50466))) (q (q (w 0x19ca07ac0f501fe 0xbe41fa4895873a 0xbbc4de42f9874a 0x90435586e09157) (w 0xf2c1e086f8917f 0x239626e8a8291a3 0x1c3a47bc069139d 0x43434c490180f2)) (q (w 0x243e11e8b4e9213 0xfd451d825b0695 0x24563978ab50d52 0x44608880010d79) (w 0x1a6235ec1db196d 0x3fc0a8493f81c6 0x11c137494380be 0x18f24a2c4350082))))))) (q (q (q (q (q (q (w 0x31124e7c4990922 0x43434f49f18082 0x140424b867c94a3 0xb041214a658a9e) (w 0x9c2121c26d04e2 0x11c1364b0780c6 0x7940ff8848969f 0x87c1d083529703)) (q (w 0xe7c111835297f7 0x96e12d870c9863 0x1732622c4c51825 0x85c14e425184a2) (w 0xdb41b783db07be 0x6c5ea4c77809e 0x123c24b863697ab 0xba617486f499e3))) (q (q (w 0x1bd268ac3e10819 0x7e44da4d1787a6 0xbd417586f49a33 0xba617982e885eb) (w 0xba416086af04d9 0xba610986990dea 0x9a2418c39d1061 0xba6109823705d2)) (q (w 0x2d3a690c1ed1029 0xf41364b4f8082 0x2d3e5a785070086 0x16fa693c21706d5) (w 0x41c59145bf846a 0xa76027829c9647 0x29fa1eec04f07b9 0x13c5af4a7f809e)))) (q (q (q (w 0xace02782b296bf 0x2dd25bec04f16f9 0x13c18c4b75809e 0x2602780088633) (w 0xc5a474c04f11d1 0x13c0074317809e 0x4e0278012801f 0x2f8252cc04f14b1)) (q (w 0x13c5624be1809e 0xece02783b2958b 0x28e2432c04f10c9 0x13c15d4a39809e) (w 0x13e0278cd28577 0x334e10980bd021d 0x25b440581f30fe9 0x7dc102882a9a57))) (q (q (w 0x34c600487a69a5f 0xec21e1c3c30df1 0x4c3b343b18d36 0x2044af4d338012) (w 0x4c00787729a6b 0x7944194d378012 0x7943e94d3991a6 0x1c325b2cb6503de)) (q (w 0x7cc40a4d3b8456 0x34c269ecb811056 0x1cda698c013001e 0x269a69fc0090026) (w 0xf6c43249a783d6 0x1692432c411081a 0x3743ff4d418b1e 0x1fc3f24d439132))))) (q (q (q (q (w 0x351e1d3881a9a8b 0x352640580dd1149 0x352e40980dd1159 0x2a1c3f980e10ff9) (w 0x27a4690882a950f 0x1fe03f81629a43 0x172c25582e516c5 0x92c2f18921005a)) (q (w 0x27464e8881a9243 0x2d8e19085e90501 0xdba2d5c5fd0b55 0x2c259cc2171672) (w 0x3a43d24d4d813a 0xc5414e4d4f81ce 0x78441f4d518616 0x7fc41f4d53934e))) (q (q (w 0x3a43a04d5583ce 0x7e44104d5781ce 0x10544634d59840a 0xf9c1f2829c9ab7) (w 0x269604289a49abb 0x334a1dac3130769 0x39c0ae4cd381c6 0x4c00780149abf)) (q (w 0x5cc15d4d618012 0xe7c111834a8577 0x35962cc89769ac7 0x359e0fc82030fa5) (w 0x34ca69fc00f1a7d 0xf6c14e4d33801e 0x35a630a863c87b7 0x35ae29f813b0add)))) (q (q (q (w 0xf7215dc1150575 0x341e68384110626 0x1a7a1edc3df07b5 0x19fa6b6c0cf01b6) (w 0x1d4445a4d6f8c32 0xaee00882ba9ae3 0x5626b9c08512bd 0x35d606680e11a42)) (q (w 0x18e26bbcbb307e9 0x1f449046198c32 0x49c2838791085a 0x38c60e492181de) (w 0x33c42394d7981a6 0xb4114827c99e3 0x35f614f8a009af7 0x2df46bfc30716bd))) (q (q (w 0x360e0fb8d8190ca 0x2a2652a83ad1511 0x361608e81ed02b9 0x36264528d879076) (w 0xabc13d807d1141 0x68415b80950312 0x49c3d3836b1aba 0x18944504095825a)) (q (w 0x1eb413dc8ad0343 0x22242f7870c856f 0x22843128d8b915a 0x8ac12588a71b1b) (w 0x79c3318859012a 0x229c1158d8c812b 0x198c04a8bb506de 0xb6c2e64d8d819a)))))) (q (q (q (q (q (w 0x363454342db8bc2 0x14fc2a88d891076 0x362629f88a5019a 0x36360fc89f311bd) (w 0x5726c7c97d1141 0xe6c5584d9183f2 0x29c430e876b017a 0x137461a8d2d18ce)) (q (w 0x2ac61f784310cc6 0x3bc5ce80951075 0x21bc13d4d9389ba 0xdb411588a70776) (w 0x364c1aa8b4b176a 0x1ff26c9cd89019a 0x2ac40d981d90ea2 0x227406688a71142))) (q (q (w 0x2ac42f089889563 0x229a558c3ef085a 0x35ac48e4d958bc2 0x35ae3318a4f131e) (w 0x364c558cab11149 0x2e5c6c34d939b12 0x2ac4543881d019a 0x2192558cd891b26)) (q (w 0x1a341f0840f1afe 0x1544452883b1702 0x1d444504b818a7e 0x1a346c04d7f83ee) (w 0xaac1d84d8183fe 0x19d43388389059a 0x1f341c4c6810cfa 0x36044528d6b0f7e)))) (q (q (q (w 0x5f45c08d7f0ffa 0xec644d8663019a 0x229441d811d1945 0x237a5c0c53f0aa2) (w 0x8366518205041a 0x47463381bb1075 0x263c5944d6b81de 0x20ec3e68ceb0376)) (q (w 0xdb41dd83e11906 0x8344528d6b113a 0xec440e8a871702 0x216426e86631136) (w 0x2d82106cab1019a 0x76464843b1874e 0x2ca62f588a09563 0xedc15a82af04fa))) (q (q (w 0x2d6a157c367071e 0x199c15b88a50a7e 0x2d24115824b114e 0x3bc1f58355055e) (w 0x14fc55c42af872e 0x2e7441d8095114a 0xabe10682ae812b 0x25215bc5eb0895)) (q (w 0x25610680ef09ba 0x3ac11382b71141 0x2e7441d811d1aba 0x3bc42c83551692) (w 0x3ae04a84dd018a 0xac445683951aa1 0xa0c45382e510b2 0x3a401a81371652))))) (q (q (q (q (w 0x92c1b387a70056 0x314075822b0492 0xae27b82af012a 0x362c453409586de) (w 0x1ff40d98414818b 0x229429f8ab1123e 0xeec06288a10c4a 0x834453866706da)) (q (w 0x254125822b0056 0x207426e83b08057 0x1922015c20d0056 0xc7c2f3840b17be) (w 0x17f433a88ad072e 0x252c3df85fb156e 0x13bc3a687551586 0xac26e86631136))) (q (q (w 0x36340b0402b841a 0x226c5cb881d03f2 0x2e9c2f5883b16ee 0x2c5c45288a1010a) (w 0xae27b802b0a32 0x2d8a04ac95715f1 0x5fc1c440eb8106 0x24d43e686750f6e)) (q (w 0x2474633875b149e 0x4de26e853f16b6 0x5fe29f88b11239 0x142a106c3011751) (w 0x7ec2044227885a 0xade08a8766855f 0xc7e037811b12bd 0x1eda1b3c6890cdd)))) (q (q (q (w 0x243c34f4389929a 0xe3e33587a308c2 0x11721dbc6991a1d 0x308c231849d0856) (w 0x192639787a08897 0x9fa342c3010d09 0x2ecc30c469f8456 0x16ec1ac867e8f43)) (q (w 0x1ddc4f7894b12ee 0xd662c7861102de 0xd62458c04708e5 0x198c09b43598bfa) (w 0x2ac60e08c66826f 0x185630a823b0b75 0x1a7a594c1150f4d 0x14bc009469f8432))) (q (q (w 0x3a440e4b638a5a 0x46c06687a70762 0x7b46b987511a3e 0x2ddc44d8b6d1076) (w 0x2e0604285eb09ba 0x26b444d88b314e1 0x20ec0b089610366 0x14fc09b8b6d01de)) (q (w 0x2a4e54984ec935b 0x2145c089ad1149 0x26b6450802b1132 0xc0431f864907f5) (w 0x12ac26987dd03aa 0x2e0626e8a928c93 0x1f7440b81d515e5 0x114c02d8083085a)))))))) (q (q (q (q (q (q (q (w 0x19245c0842108ba 0x4042f584dd0bfa 0x22b444d8ad7078e 0x2284312897d0d1a) (w 0xac44c89ad0ffa 0x2ac62a08ab08c93 0x40432481371149 0xac44c89ad0ffa)) (q (w 0x31434f8358826f 0x1e9a062c8ad114e 0xd660fc87191a3e 0x117417284ab0ef1) (w 0x3b401a80371642 0x20ec0f687511a3e 0x9341ac881d172e 0x19ac26e85fd018a))) (q (q (w 0x226c67188ad010a 0x229445085eb16ee 0x226409b8519162e 0x19c2015c02b09ee) (w 0x108c27687550f7e 0x7240a240c58c0e 0x19261e58d76826f 0x13ee1af84fb0f6d)) (q (w 0xf1c35187110f8e 0x1efc624469f865a 0x2bce52a89ad8eaa 0x11c06980e319e1) (w 0xd841a685070b1e 0x1aa449589770f3a 0x1f043da87bd156a 0xcb42fe84dd15f2)))) (q (q (q (w 0x2ece559802a9753 0x36445efc0ef1739 0x3846c2883310a2 0x1d0a648c4dd019a) (w 0x36140b080e700de 0x33ae0fc89f3023a 0x3bc678c41511f1 0x7e46758851173a)) (q (w 0x137464883b11066 0x31d408a87429923 0x1bc54f4ceb9b22 0x27cc67580e70e86) (w 0x27844288d211066 0x3244460837316da 0x36144224c918aca 0x15946908d710ea2))) (q (q (w 0x2bcc06683af19d7 0x1ed44a584dd0bfa 0x2b0c1b983a315f2 0x35ae01584dd0bfa) (w 0x5740778ba919d5 0x84c2b2802b1a42 0x17f457983af0272 0x2be43da894b09ba)) (q (w 0x33ae6b5802b0746 0x2a3230cc2ef0c31 0x32446b58ceb019a 0x204a648c02b0746) (w 0x33ae01586891566 0x20345da824d1241 0x16ac0b788070842 0x1ed449585fd09ba))))) (q (q (q (q (w 0x1ef43ce87bb16fe 0x3594278492195f2 0x1fd449083490676 0x1eec4a5899b075e) (w 0xdcc3ff8af90f6a 0xcee1d184dd0702 0x25dc4c4858f1019 0x1ffc21689210686)) (q (w 0x24ac26e8ba90a0e 0x1eec4cd879b0f6a 0x37440385eb15f2 0x114401880c8687) (w 0x3743ff8cd3176a 0x434372434981de 0xcb4490c9170536 0x18643fa83430692))) (q (q (w 0x37406980e3075e 0x2ad419d85fd04b2 0x1ed44a589ef0f82 0x266c3cd87bd0f3a) (w 0xac1d18af90f76 0x33ac2fe84dd1586 0xcee33186891922 0x350c19689211751)) (q (w 0x106c12c80d301c6 0x18643e08ab50cc6 0xe8c57c87bd0f3a 0xe8c54685fd0056) (w 0x4745da43438056 0x172421c84448693 0x1e6e1258989186e 0x116422e849d04c9)))) (q (q (q (w 0x18be3178c489243 0x27cc67f8d1f0e85 0x21445cb883303f2 0x204c47c8ba7010a) (w 0x258c27c81969753 0x23ca61bc6630c22 0xa021a4c8450692 0x92c21c85c90fb2)) (q (w 0x2e9c042884b1312 0x1e6a1a4c3490bd6 0x201c3fa880d0bd6 0x252c1d78c370692) (w 0x2ea457c87b513de 0x290449043498a36 0x5bc2d182190842 0xd222d1c58f010a))) (q (q (w 0x13ea3cdc3a30d12 0x1f043da8ab51296 0x2be41b9832d078e 0x198c1d188f9116a) (w 0xe8c1b9869e89f7 0xb9431f469f8cc6 0xd422e8b210956 0x1d4468f8767006e)) (q (w 0x1ffc2f5808503da 0x30dc41e88bb049a 0x27bc4a5879d075e 0x298c57c87b50f7a) (w 0x146c27d869f1182 0xcec344879b0746 0x35741b6433b8056 0x23e414d88f289f7)))))) (q (q (q (q (q (w 0x46c15b429b916a 0x1e6e1d186a2856f 0x1d2c5d4c1db0971 0x14dc043856f0ad6) (w 0x13741c7890f0f46 0xe3e07180d30a32 0x24741b084951161 0x15aa458c4dd0a0e)) (q (w 0x243e6878a611982 0x2472675cb9d1091 0x198c523c675148e 0x137427b8ceb0d72) (w 0x1c4467482829acb 0x1e45bc835f05ca 0x19ac1b9832d078e 0x291a5bcc8b90f4a))) (q (q (w 0x198c1d18a478a7e 0x47408d811516f2 0xac1d185e71aca 0x168c4824b7981de) (w 0x17842f588f299d3 0x35c62a0896a9ad7 0x20cc0668b1f11f1 0xdcc1968b0d151a)) (q (w 0xac1d188511182 0x22d458f881e9aef 0xdcc19688b09aff 0x361c6bf883c9b0f) (w 0x33406986990862 0x141c48e84ef1a1e 0x1eec55a892b1336 0x312421287c10f6a)))) (q (q (q (w 0x35dc2fe8a9315e6 0x35c409c8213018a 0x35fe26e802b0746 0x2de43474d8981de) (w 0x34825bcc33b07d6 0x2140b08d750762 0x35940c884dd11e2 0xec61d18a470746)) (q (w 0x2140af89bf1a9d 0x35d427749bf91e2 0x1eec478899b010a 0xe8c26e86750cb6) (w 0x334c5454d658056 0x2abc33a80450f76 0x2a2e1d184dd07de 0xd5433183b11aca))) (q (q (w 0xd2a1d8c1390056 0x275449a86f70b2e 0xa0404288f08b2f 0xfd448b82e50456) (w 0xf1c2cb87290e22 0x22e43358373065a 0x2a2a2cbc3a309ba 0x14fc52386750712)) (q (w 0x198c09c802b0746 0x1a3c2f383b10b2e 0x2de419d83eb0056 0xec621688668713) (w 0x2822cbc5411965 0x32ac3f240a183b6 0x3340508c9b108a 0x31243dd899b09de))))) (q (q (q (q (w 0xac26e8d770bfa 0x1dac49a8c488143 0x284085859714c6 0x1c32050c02b1afe) (w 0x2acc4054917985a 0x2de61c4802b0676 0x291e1d18a8b148d 0x2a2e0158cef06aa)) (q (w 0x32ae3cd87c7199d 0xac6778a8b0ffe 0xe261c48b790cc6 0x112c24e8c8d08b9) (w 0x27646884a8b84ca 0x24060f0890093b3 0x9fc168c2d104ad 0x190c2224b798506))) (q (q (w 0x172401684a50dae 0x196a016c24b1312 0xac08e88490746 0x190e28c851b1016) (w 0x57c4338a451515 0x13dc3218bb5137e 0x202c47880850bd6 0x27ca321c5190a36)) (q (w 0x34424dfc82b1a42 0x1a7c45c4a8b9636 0xcec1c485190c86 0x27cc410433b8056) (w 0x1d6c3a78a551ab2 0x20fc2a88663123a 0x3bc26e868d0f66 0xeec3c74389823a)))) (q (q (q (w 0x1f340cb8261120a 0x198c2a8891d149e 0x232c424868b1216 0xe26077811d0712) (w 0x326a321cba7118d 0x10b42f5808510ce 0x15442ff88c70d3f 0x2ed44668643107e)) (q (w 0x1374346868911a6 0x17fc34f88f08c87 0x241459388490aa2 0x232c3458bb51216) (w 0xac26e83890c86 0x3341d68b608713 0x27cc0b188210c87 0x46c08a874100f2))) (q (q (w 0x22bc5b6883f03da 0x26fa34fc4dd0d1a 0x1e9447887510c86 0x21244b6811b022a) (w 0x1a7c46588b916da 0xcec1c4802b09ba 0x20fc0f68d5a8c87 0x1a7e34688af16da)) (q (w 0x2124478808512c1 0x1a7c46588b916da 0xe2619d83890c86 0x190e06e84dd1529) (w 0xac400868911a6 0x1a7e1c4868d0676 0x35243458a951215 0xcec26e869f1196))))))) (q (q (q (q (q (q (w 0xed427d43898712 0xc745d143b587c2 0x3340d98ac88d3f 0x14fc26e8b5b18ce) (w 0x3845878820937f 0x2692564c801019a 0x1d543df88c71882 0x200426e8ac909de)) (q (w 0x64c4a949a581de 0x64c2b74ac981ee 0x1d3c4a5876b0d02 0x1a7407184ef0e9a) (w 0xeac2ca861d0df2 0x4140848ac9073a 0x2ed446689a5107e 0x14fc461802b09ba))) (q (q (w 0x354c20a410581de 0x2db458688c71042 0x414457832d06ae 0xac40089bf01de) (w 0x12ac18a864a820b 0x217c2b584fb0c1e 0x252c3b588af107e 0x17ec077810101f6)) (q (w 0x2b0c5ad874d0e9e 0x14fc08280dd09de 0xac26e868f0bce 0xe2419d88610aca) (w 0x1fc418e8b9e820b 0x71425580791066 0x21443a180e10366 0x45c5ad8c6712e2)))) (q (q (q (w 0x1374077811d0242 0x20cc0fb8cf0934b 0x269459388510f26 0x1a2c01588130a7e) (w 0x201c34f87d0934b 0x2a1c0d984ab096a 0x14fc5ad8c6712e2 0x1a5c08e81270f22)) (q (w 0x19c234bc0ef09ba 0x24d43e6885f0c5a 0x24744b8875b149e 0x3bc34b86b90d3f) (w 0x1d446a2469789ee 0x65c40649bf82b2 0x12d43e689bf176a 0x25c40668a4f0366))) (q (q (w 0x14fc5ad891d18ce 0x185c2394ac989ba 0x4243278c3512ea 0x26fc4228adb038a) (w 0xdb2084c4dd0ea2 0x38c08489758806 0x2c3e34580cd01a6 0x137442f862d1585)) (q (w 0x1d3c4a5876b0ad6 0x2c3c5cfc4ef0e9a 0x41401584dd164e 0x18442ca4b0f8712) (w 0x2c3c5da880d1747 0x269434b8ac90a7e 0x1a5e1c48213020a 0x39c4b0811b0e85))))) (q (q (q (q (w 0x20cc042875101d2 0x2c3442889a711f2 0x2304196835716da 0x14fc34f49a59026) (w 0x1b7437c469f81de 0x1d6c25a82a903ba 0x319c4b883d3079e 0x269236ec8db123a)) (q (w 0x41434586970d3e 0x26fa34fc02b0712 0x25c406681b3096a 0x25c626e8b5b18ce) (w 0x2b6c564c5fd1271 0x26fe20a80cd137e 0x26fa587c4dd173d 0x27144d349bf83d6))) (q (q (w 0x38c4df810903ee 0x2c3c06680d301c2 0x1a2c015853f12e2 0x1b72084c389020a) (w 0x2c3429f8b6d09ba 0x330236ec32d06ae 0x7743278c350c22 0x2b2429f84dd096a)) (q (w 0x21c34a873b0db6 0x34c07186dd021a 0x2db429f8b0f161a 0x4243ff832d06ae) (w 0xac34b89a50d3e 0x41434583890676 0xed446041098426 0x34e441980ef0202)))) (q (q (q (w 0x214429f8c4116b6 0x13bc3aa87bf10fe 0x2c3a0eec4dd01ba 0x12d42ba46978a7e) (w 0x1a5c0ee469f83ae 0x13bc3a7876b19ea 0xed20eec0dd09ba 0x77408443b583ca)) (q (w 0xcec01581050d16 0x168a082c6630712 0x17f44668197163a 0xb443d82808213) (w 0x1544084824b19f6 0x17ac27b8ba7107e 0x42667188d3010a 0x117417284ab18f5))) (q (q (w 0x77601a80371642 0x46c08a87510e82 0x234c04285eb03da 0xec43a8438999c6) (w 0x27246ac83b18a16 0x15441ea87c90e7e 0x3bc1c4883f16de 0x198c04285eb09ba)) (q (w 0xf5439f4389915e 0x5844b78d590b47 0x21408488af0712 0x4264658801118e) (w 0x24146748b1d032d 0x227c424802d0aa2 0x21443884f7023a 0x25d40b0402d8bfa)))))) (q (q (q (q (q (w 0x1a34345890b005a 0x1e92016c0850bd6 0x46c08a875103ba 0x17ac485884912da) (w 0x34bc1d841dd810a 0xf543e4873f1392 0x3bc0ee8b6f0aa2 0x198c04285eb09ba)) (q (w 0x168c69741dd9172 0x7740b0896f0713 0x23c4042802d1172 0x424346868b1016) (w 0xcec082851b0a32 0x276452a402d8056 0x333a082c32d06e6 0x243a084c675129a))) (q (q (w 0x43434a86990e6a 0x1dac3c2838f1b0e 0x1e6c06287110eb6 0x2a3407180d309ba) (w 0x15aa062c3a306e6 0x29520eec4ef1306 0xbdc5dd433b8eaa 0x2a144a083c10796)) (q (w 0x25f446342f78fae 0xec62f0866e871f 0x168e08b81210e71 0x1b6e0b0827706dd) (w 0x209c0fc89f30b46 0x13743378a3715e6 0xac4be880712fa 0x35ac33746dd805a)))) (q (q (q (w 0x25f436e88c68e6b 0xd0a36ecce3005a 0xd0e40987ff06e6 0xac1a186631921) (w 0x338c01686dd071e 0xb44be88c71766 0x1b7626e820a8687 0x338239fc663148d)) (q (w 0x1cfc47847d7805a 0xb44be83550056 0x1cfe0168343071e 0x217c5618a9d0ad5) (w 0x234a487c4dd0a7e 0x231c2f5890f1522 0x1d3c3b5874d1296 0x232c27787550f7e))) (q (q (w 0x1cfc06e8bb309ba 0x1cfe1a1802d0056 0x3143148d890141 0x23c445a88070cd6) (w 0xb44be841b0056 0x22e436e86268143 0xe8c05080dd19de 0x28639f83430056)) (q (w 0x286050802d071d 0x3165bb82050db5 0x58c1cb80cd16c1 0x168c003807910ca) (w 0x23c44038205018a 0x2be21a1c4dd12fa 0x26043da8d07072e 0x96426e8b6d12ee))))) (q (q (q (q (w 0xcb42c7866711f2 0x25f433785e7040a 0x21a401580a1005a 0x25f44bf88f1100e) (w 0x28401683430e6a 0x31fc30785948143 0xd0e6b5897d11e6 0x25f46708ba311f1)) (q (w 0x28601680a10686 0xd0e10a821704f9 0x284015864311f1 0x286016897d0fae) (w 0x146447883490535 0x17846b586670746 0x25f433788c70bce 0xa6e050802d0056))) (q (q (w 0x65c1a4c94d1521 0x4744228551071f 0x179c47c8d6b018a 0x30da062c97d0cde) (w 0x23e437b87850f8e 0x25fc196858f0cce 0x201c2f38d6b018a 0x25f4337829b11e2)) (q (w 0x1464016802b09ba 0xfea016c0a10a36 0x2472050c1db0602 0x10c457440c590ba) (w 0xdcc66e429b847a 0xef41e14595865a 0xf0e1e68c70877b 0x1d022d1c0830505)))) (q (q (q (w 0xa8a321c1150236 0x1c0c21286db93de 0x163c2d0834f11c2 0x1b761ba832d043e) (w 0xa6a39aca790a09 0x10b4574429b821a 0x1cfe2e485c70456 0x1e043bb86ef0db5)) (q (w 0xcb42c7821f0b4a 0x1ecc6af87408db7 0x2a823ebccff0e32 0x75c681485d83ae) (w 0x243e1c1803090cb 0x90c13886e305e9 0x9c657381508487 0x3ec2a881b51281))) (q (q (w 0xf5406242f58cc6 0x9ac3d840c58aa2 0x1ec63ab87530d52 0x20c184496f89de) (w 0x25c613d88a48613 0x1cd2062c10b0189 0x34524bfc10d0466 0x1ec387498183d6)) (q (w 0x26960e88c2a8e1f 0x26fe434808513d5 0x1dac2b549c58ff2 0x1e2411082a293b3) (w 0x1c4438a892515ca 0x27ae196821f0b1e 0x4c004800f0e71 0x29e61f08d26948f))))))))) (q (q (q (q (q (q (q (q (w 0xffa2cfc59f06a5 0xffe1e385d513d6 0x2fd24f5c5d51a81 0x72c4154a859346) (w 0x19f41e08a009543 0x35745924ac98d02 0x6be6ae81ae95cf 0x5ba36ec5d50db9)) (q (w 0x2c7437e4af396e6 0x4740b04b0f9796 0x1ba43ad8b4e963b 0x2dce02f8152969f) (w 0x2f2a5cfc32d1a21 0x184c6634ba39296 0x2ece10d834a974f 0xd4a56fc0e915bd))) (q (q (w 0x2a145334c379326 0xf1c4c9834c950b 0x5f46a94993865a 0xade08e82b698f7) (w 0x2c8a529c66b14a5 0x19942ca4b238cd6 0x32463448afa8b2b 0x152a4d4c4191351)) (q (w 0x1984599454b89c6 0x17be2e985ee9667 0x1aba200c37d0801 0x84c08746af8426) (w 0x25ee1ba897a821f 0x11ca072c21301c9 0x19a42df4473882e 0x20462e988108b7f)))) (q (q (q (w 0x1852431c66110c5 0xdd416146158cd2 0x91e1ba82468587 0x33da2d0c3750b41) (w 0x105c68e4cc78cca 0x17de2f885f699a7 0x31217ac51b05e9 0x17cc5d340c58cd6)) (q (w 0x250628d8940974f 0x17e2271c4e31925 0x14640bf45f986f6 0x1b6e2ea86da82ff) (w 0x1cd2649c51f0289 0x147455847358cd6 0x25fe335897e9563 0x264a579c5d315e5))) (q (q (w 0x87c151499386e6 0x9d62eb82748547 0xd8a46dc66311b5 0x198456443639796) (w 0x1dfe334877e9593 0x321a356c6ad1161 0xeb435148b186fe 0xaee07382ba990f)) (q (w 0x138a17ac0d705e9 0x198c0bf44e38a32 0x2ac607d8ab082ff 0x1ab2151c3750545) (w 0x174c01646ad8cd6 0x33a6676870299bb 0x47467f8d4f02b9 0x30da4f4c84913d2))))) (q (q (q (q (w 0x10842794ced8776 0x27bc57282a299e3 0xd8427e85be99eb 0x13f611a87110f0a) (w 0x2c7c20a811b1a9d 0x184423945bf83c2 0x12ec00446178c2e 0xb4c22a4cf7898a)) (q (w 0x2a141fb42d382c6 0x74c0ec87f2950b 0x146c28c880a99f7 0x341e28c88f09a07) (w 0x76c25a89910141 0x56e03a815a9323 0x206a569cad3100d 0x2282688c7fb01ae))) (q (q (w 0x20b268ac82701c2 0x13541844d1d81c2 0x17d4631867e8613 0x167c2784c638be6) (w 0x16be2d785008b3f 0x2ca2690c1f91489 0x21447c4b298236 0x8943e24d419026)) (q (w 0x2d123e2cc3106a6 0xe143fe4b4593aa 0xdba618cc150062 0x354e27d8d45842e) (w 0x2ce26adc41f1311 0xf345424a7994f2 0x3596269845c9673 0x2dca6b5c32d151d)))) (q (q (q (w 0x176447c4b7381fe 0x86e10d82669aeb 0xbe019802f0165 0x28ea3b7c4e50edd) (w 0x1f6a6bbc3d3045a 0x2ed26bfc2fd0602 0x26c0594d87822e 0x2e860868ba08167)) (q (w 0xa8a3cac6fb0f29 0x2b943c48a8f01be 0xcb4388871513aa 0x275c0a74d8986ea) (w 0x362e364885c93af 0x2a3a6c6c3750061 0x1e0437786a917aa 0x175410f86db13d6))) (q (q (w 0xd4a36dc235065a 0x12f422d4bd5993e 0x365e2f18cda9b27 0x222c47c85d711e5) (w 0x32b60318cac9b33 0xf2e1e582e707f5 0xd4a087c193021d 0x10642804193819a)) (q (w 0x1a40ac4417882e 0x366e03080f482b3 0x105e20b876f14a1 0x184e309842f12c5) (w 0x1404282804519a5 0x334e03a873894a3 0x24221ebc3d70d05 0xfc34c4909820e)))))) (q (q (q (q (q (w 0x367e19f816e9b3b 0x1d0a6d0c94b032d 0x34026d1c07300fa 0x13e46384d018742) (w 0x36964f7894b1006 0x369e25e84c70011 0x2bba583c2ff160d 0x36343fe4aef863a)) (q (w 0x1f4a6d4c03106fa 0x201a6d5c1d303b6 0xf1c4414dad8a3a 0x1aac1cc834a9b5f) (w 0x90437286e1044a 0x2c8c1af810d1ac6 0xcb455a86a9147a 0x178c2e646e186e6))) (q (q (w 0xe8c60245e38876 0x9ac3de8c489647 0x1bf62f8821f0dfa 0x233a6d8ccef119d) (w 0x1a0a6d9c8a91892 0xda428983bb0a6a 0x2a44345891286d3 0x24d44548c49119e)) (q (w 0x17cc2f886830f8e 0x4945518c790776 0x9cc2518c8e9547 0x19bc62c85130a2a) (w 0x4941b781251546 0x31244544aa3917a 0x143a63cc7c7126a 0x25f44494db5893a)))) (q (q (q (w 0x16e448985d50d12 0x10ec48686611006 0x23d421685f50be6 0x17c433887b513de) (w 0x23d22fac8ff0a1e 0x36044174db78bbe 0x1f1c10f8c871126 0x24343308bcb161e)) (q (w 0x21e433788a91b6e 0x6fc1e68b2290f3 0x19bc2e888789647 0x17c44548b23119e) (w 0xf3463c868290f3 0x17cc2f8868d119e 0x23d243cc80f10f2 0xe04467868d12fa))) (q (q (w 0x203c43c88a9149a 0x17d429a8559109a 0x17d645e88ff1546 0x213243ccba30f69) (w 0x19fc2a383bb167a 0x2cf65a185f31796 0x13ba5a1c1310769 0x4c45934ba39442)) (q (w 0x76442688cf18f3 0x312c489484d8382 0x2cf44b188030ba2 0x10b46d886610be6) (w 0x24ea59ec43b121a 0x143c29a8c4b8a3e 0x3740a74db18be2 0x2cf46d84db78a3e))))) (q (q (q (q (w 0x241c45488f5109a 0x23fc551880f0bea 0x177c2e345f5917a 0x2a8e2fe893a909b) (w 0x118c26382630571 0x8b42d342b98516 0x1f04317867e8b4f 0x264c38186a91296)) (q (w 0x18be332832d069a 0x144c28a855f0579 0x17f42ec86389327 0xf4c11d8916967b) (w 0x1c1c1a649178cca 0x32a2383c3ad01c2 0x325452a4ca98cca 0x331415e4c9581c2))) (q (q (w 0x36e621b850e9b63 0x2a3a6ddc9251791 0x155c6dc48e791ce 0x31462ab8c509b73) (w 0x9b20dec0630379 0x38436e43318662 0x1d9c3d380150ee6 0x5608c81230e6e)) (q (w 0x36f624e800f0579 0x13d2260c5570981 0x1b2406d8155003e 0x36fe3b5874f0eea) (w 0x3706099812b0839 0x370e0a9801b029d 0x37161d2839b1775 0x1da40a980a90ae5)))) (q (q (q (w 0x14740808b370d7e 0x370c6ce81528ae7 0x2ad436480f306b6 0x14f42308c0f0eea) (w 0xbb437a86fb0ae6 0xfdc1fd83a50736 0x40428e866b068e 0x303c01f8ce685db)) (q (w 0xd6c29e8dc302a6 0x2cdc361898f01e6 0x1c9c395872d125a 0x1474335834705da) (w 0xf45e342ed8202 0xd1e623814f02aa 0x24943c3825b0b49 0x184416a87c70f92))) (q (q (w 0x96e2fe858f032e 0x15ce3ee80811141 0x1ec3ea81150f55 0x45466947d58102) (w 0x31d43ea88450fca 0x2eca3eac16302ba 0x1042de4b378756 0x303e01f8c1c9767)) (q (w 0x842669c41f0a1d 0xf1c3f741f183e2 0x1fbe1d08aae8423 0x1452673c3ad1049) (w 0x1a2c52c428f851e 0x371e1d18aae9b3b 0x1526cec1f71b39 0xb6412a8c651a42))))))) (q (q (q (q (q (q (w 0x3196671836d06de 0x1032690c5d704b5 0x2aa26e4c1ff16be 0x120c5a34dcb83aa) (w 0x1e46ad448388c6 0x361c125827f1482 0x340c26e81449483 0xdc22e4b478272)) (q (w 0x373603e82830c8a 0x10ec6e7c2170b99 0x282c3234dd190da 0x26fc39b832d0746) (w 0x2f401186e49ba7 0xadc1f440bd8086 0x443b38d271a8a 0xa64149800d000e))) (q (q (w 0x1c0088dd28533 0x21a42f28373001a 0x343d387410532 0xfd214cc011000e) (w 0x17ac39c43e98746 0x21542f589be8dcb 0x1e9c3a088691162 0x21fc0088007001a)) (q (w 0x161a14cc7f90532 0x38c08845878a5e 0x24fa4dfc32d01a6 0x113c15e493f81a6) (w 0x37562f589c49ba7 0x4400680070e72 0x376629a850e9baf 0x1d0c34589ab10d1)))) (q (q (q (w 0x1cdc6c686db0bfa 0x3400380111bae 0x348443f4dd78532 0x21a46ea8c4d0e6e) (w 0x31dc15b88370aa2 0x27fc4368661051a 0x3400387670532 0x21646eb87f90022)) (q (w 0x27fe1e7867e8ff3 0x177c2e6860d0b91 0xa4c10b87f910ea 0x21a4314851f1bab) (w 0x16ec61e85b89baf 0xd0c041832a987b 0x85c10a828d04fe 0x33d4384432b8526))) (q (q (w 0x94a67ac32d0e06 0x21d42ef8c7f0c1a 0x1c00887370db6 0x376e1aa8293001a) (w 0x1eac25a81d71599 0x9fc1a1808305ca 0x17f43d38ddb0bd6 0x3400380110c52)) (q (w 0x375c4348217042a 0x151c0e0893a8687 0x29e42fe8131106e 0x441a187671a8a) (w 0x4e46eb800d000e 0x1d0467787a68687 0x4400680070686 0x29e648788588687))))) (q (q (q (q (w 0xb9418e8c110f55 0x29e42f5827d0bfa 0x85400680070022 0x18a46ea8343042e) (w 0x17ac195421590d2 0x8543a0838510aa 0x3400380110686 0x85631488691baa)) (q (w 0x21d463f860d0b99 0x18a410a85d10ba6 0x205a10ac293042e 0xeec3ae432b8d26) (w 0x1ddc69383439296 0x1cdc36d88110ece 0x1dcc2fe8d1b149a 0x21c4346866f0bbe))) (q (q (w 0x340038011042a 0x1c008873910b2 0x7cc5c24215801a 0x446e887388d27) (w 0x29e627b800d000e 0x8543a088b10f4d 0x2b3600680070022 0x1cda6a2c4850b11)) (q (w 0x37562f08acd959a 0x34003801114f2 0x18343368dce94f3 0x2b326e7c2930c52) (w 0x2b3600680070022 0x29e4566897d05b5 0xb6e00682171b9e 0x85c16d8dd50b91)))) (q (q (q (w 0xb6e00680070022 0x174c30880950c71 0x252c55d40958bfa 0x2be43b387b51a4e) (w 0x1dcc30886610f2e 0x8543a083a305b6 0x1e9c00680070022 0x85600680070022)) (q (w 0xb6e18081d507f9 0x334a4f6c11f13d9 0x16543d34a79842a 0x1d9c3db87cf156a) (w 0x288c28a80ef024a 0x14d42ac8837037e 0x11ac20f847114f2 0x145255dc21508ca))) (q (q (w 0x210c566c215083e 0x335c0ec81c71446 0x119423584711576 0x116255dc4f7042a) (w 0xe8c6574d278106 0x2cc43b34dcf865a 0x375e2b08cd29bab 0x85423584710aca)) (q (w 0x183c42687389bb7 0xbf44fe8bed0ee6 0x27f610a841f029a 0x1e9a5f6c5e11ab5) (w 0xf0c3e38935197e 0x27f439b8bed0ee6 0x376c66b850f0a6a 0x107c2388837079a)))))) (q (q (q (q (q (w 0x2aec10a846508d6 0x27f609885148787 0xf0e10a841f0786 0xf1c1fd8bf30e4d) (w 0x14d46694bed86f6 0x85417e8bed1ab7 0x376e1e187671576 0x349a6eec2151ab5)) (q (w 0xc043d58a470bd6 0x376c39b8ddd17da 0x107423883c30ece 0x854232846b083e) (w 0xe8c3d343c39576 0x2fb65f9872707ee 0x1d9c5f683730f4d 0x2aec20f8515024a))) (q (q (w 0x11ac23283c31446 0x29e429a821508e2 0xf34421851494f3 0x11c41e18a2314f2) (w 0x854232846b083e 0xf543b343c389ee 0x2b3427b81251086 0x33c06d869c94f3)) (q (w 0x171c16e84449577 0x177c39c4acd8b9a 0x85420f846b159a 0x1c7461e4bed8c52) (w 0x12b425884df1596 0x2b1c62a8ac313de 0x147c2e9858f0bfa 0x13dc209873301ba)))) (q (q (q (w 0x19843088a790f22 0x31563d38bed0ee6 0x1f241b587871a75 0x14540cb81350ba6) (w 0x107c28785350ab2 0x19843088a790776 0x315466b8bed0ee6 0x854238846508d6)) (q (w 0x11c40988dd694f3 0x2fb62b2821508d6 0x158204ec09d16bd 0x15945f68517164e) (w 0x11ac1e18b89083e 0x145e10a846508e2 0x291c63885df0ee5 0x11ac2388a3f1296))) (q (q (w 0x14d4337821508ca 0x145c66b850f0d1a 0x11ac1e18b89083e 0x29e410a846508e2) (w 0xd7c3728a4c8a2f 0x1a0419687cf156a 0x14540778b770f4e 0x2e2420f850f0a6a)) (q (w 0x1194238846b0786 0x1d9c3328a79042a 0xcb465346e58a2e 0x1f3c55a87a717db) (w 0x3bc42187910d02 0x29e427b841f0a2a 0x85428b87670cca 0x11ac37285610322))))) (q (q (q (q (w 0x854669821508e2 0x20da28bc2151ab6 0x10344c083bb04c2 0x1d9c3bb83971296) (w 0x1dcc1238811104a 0x8145bb868d0bbe 0x119423585170c46 0x9860a6821508e2)) (q (w 0x98613088b10e81 0x137428d80dd12dd 0x9843c885fd0bb2 0x119423585170c46) (w 0x9860a6821508e2 0x1eac25a82ff0c7d 0x35840fb81630102 0x33406e80e11446))) (q (q (w 0x1c7c5c487991586 0x14642fe85d91162 0x335c28b862309ba 0x11c4232846b04c2) (w 0x11ac2388a47042a 0x136a130c21508ca 0x18fe22984590106 0xe8c16d81d51491)) (q (w 0x1d0428d80dd0702 0x20c68d87910f56 0x116431f805b010a 0x18a413087370bd6) (w 0x145c311841f083a 0x11942358471148e 0x3312130c7a7042a 0x70c12e446b8aa6)))) (q (q (q (w 0x2a444ab863a8a2f 0x4843b146238bfa 0x24130463f822e 0x28e400986e59826) (w 0x1b405947ab898a 0x1374195862680db 0x1364571432b8a36 0x10e461448378cf2)) (q (w 0x26cc1a848438bbe 0x76c554496f9416 0x165e28c85969303 0x2d7a4d9c3ad1929) (w 0xe8c4aa430d861a 0x288e17e83e892ab 0x9ac51cc7bd15f1 0x143a524c5fd02de))) (q (q (w 0x2d42254c5c70952 0x163c47045c78882 0x3541d6835294f3 0x141c4e789449553) (w 0x124425c49458a0a 0xaea4e7c5750ade 0x73c1fe42bb83c2 0x87c53c4ae3874e)) (q (w 0x9fc1398b7894f3 0x2a2632e8a8884e7 0x2d461d3837315ed 0x251e1e28373128d) (w 0x20da0e1c1c3196d 0x301c37c48379166 0x46428a4b898796 0x31c629f8a7098ab)))))))) (q (q (q (q (q (q (q (w 0x15d264ac0830fb9 0x10dc0044ca78a3e 0x12844214be197c2 0x32de4268acd08c6) (w 0x149c24f84851a61 0xeec592883a893f 0x1edc34083af1132 0x2645994d278cc6)) (q (w 0x25343ae4099812a 0x103c1cb83bb0ce6 0x17f404c82e50822 0x22cc63587b68133) (w 0x177c12d88a6929b 0x14d43318d619142 0x68445681ed0b16 0x19bc2e8802b1102))) (q (q (w 0x375e63088a31152 0x1f7444482ff0c45 0x22b425584d30bbe 0xac44081a11142) (w 0x228c454866f0ba2 0x58a311cdd718c2 0x3a40fc818f0052 0x12ac42188a08053)) (q (w 0x14bc29687791a62 0x17f41cb88b30052 0x20ea014c5d905fa 0x4744a588a3075e) (w 0x19cc44c87b5024a 0x53417e80290422 0x73c3ee40298bfa 0xf1c22e83f909a6)))) (q (q (q (w 0x1d4444c881d006e 0x22840f6811d0e32 0x63e03c83af1076 0x6cc0dc89f31039) (w 0x20ec44c83c507f2 0x63c4518c61024a 0xd41018162831f 0xb9418082830fba)) (q (w 0x252c0c743f980f2 0x19cc3e087b50e5e 0x27ca0c7c3f90bfa 0x22040c788b303f2) (w 0xa65bb889b0052 0xa601489591159 0x22cc45183011731 0x7e428987dd1076))) (q (q (w 0x6cc2be820303da 0x2ddc44d866f0f3e 0xa64ac88ad0052 0x63e3308c2d10b5) (w 0xbf444c8d2913e9 0x17bc386822b046a 0x22b42e98b771136 0x216e330866f0d12)) (q (w 0xfe413f821915e5 0x8ac42d888100f2 0x17f42e985ef0e1a 0x19bc34488ad1112) (w 0x229c5bb889b0cc2 0x29cc57140298052 0x216e1e686d287f3 0x279248dc3491235))))) (q (q (q (q (w 0x25241bc1b3106e 0x103a4f9c2fd1166 0x1a3404c464d8c9a 0xd6441b89f31136) (w 0x220403d80030aca 0x177c45385eb149a 0x22842f288ad0bfa 0x9d454840298052)) (q (w 0x2eac6b088ac84eb 0x198c454802b1102 0x96c4b843598ba2 0xd6241bc6630aca) (w 0x27ce2bb866f0a6a 0x544facc5f02c1 0x5667185db0bca 0xd5400a891b1159))) (q (q (w 0x156441d85790052 0x34c429785350cde 0x228c2bb85270aae 0x10544fa401593e6) (w 0x22640928c590b86 0x27cc451866f002a 0x374a00ac5770af2 0x32743d38b590b86)) (q (w 0x323c62c457791be 0x15dc0af8a450a2a 0x15de2ab802911be 0x21bc5268bb5114d) (w 0x6e4456822b0da6 0x1a245a583cd1166 0x15dc5bb866f1136 0x14d440e85591076)))) (q (q (q (w 0x15de014889911be 0x226c4598c6b1a4d 0x15dc451853516ee 0x14d42bb88a306b2) (w 0x154c41b88a286b3 0x176c4408d31114e 0x246c4568ce30996 0x1744311858d1076)) (q (w 0x27945bb868d0e0a 0x15941ac894d1136 0x22821acc0150a6a 0x7e400a8689136a) (w 0x1edc346889a802b 0x14d448d883b0c46 0x22b454887b51296 0x228200ac359002a))) (q (q (w 0x364407387a719fe 0x5444c88df0997 0x56014835903f2 0x226446f81f90995) (w 0x22cc62b43598052 0x2646ca44cb8f6e 0x145a2bbcb770d1a 0x363c526457985f6)) (q (w 0x2074459830107f2 0x279410181f90fba 0x1de2311c5fd0aca 0x174445685fd0602) (w 0xbfc44047058956 0x1c1444d87790aee 0x19bc2e885fd0fba 0x22b4311858b0956)))))) (q (q (q (q (q (w 0x134c4504577802a 0x22b4311858b0aee 0x4643d34577802a 0x1c162898cc50c47) (w 0x188a2bbc1a10aed 0x17bc40146238246 0x1f744598684906f 0x6cc10181f91076)) (q (w 0x22ca342c16112be 0x35fc3fb809506b2 0x228404080851102 0x1a3444d88a70bde) (w 0xd662bb8689115a 0x220417285eb0501 0x22641e382351666 0x8ac1ac868511be))) (q (q (w 0x174c2f7870d1142 0x228c33188a71112 0x22b4346889b0e0a 0x15dc01480150d12) (w 0x20ec2a8891a86b3 0x228c46f8b291132 0x15dc34488ad0e0a 0x3642342c029002a)) (q (w 0x35fc57147f781ce 0x35cc3978baf0fba 0x20ec3e081ed1a6a 0x20744598b9715f2) (w 0x32dc21f87a70fee 0x228c34288a10bbe 0x22b4346889b0e0a 0xa400a85770d12)))) (q (q (q (w 0x151c48d401586b2 0x294c2728cd88053 0x30240cb4335866a 0x1e1c51643598e3a) (w 0x18a465b44e5956a 0x15de450843b0bbe 0x144a342c43b196d 0x17f413a47058262)) (q (w 0x9d631488890cc2 0x2282437c881114e 0x684456886f1a36 0x237e68d8a4c90df) (w 0x15cc25a82ff0ef1 0x257e2ec85fd12c2 0x2664453866104b5 0x17644af883b0a8e))) (q (q (w 0x257e4508c4d115a 0x49441d80291131 0x31cc3ee49b5823e 0x22042e984150402) (w 0x26d44cc895f114e 0x228462688ad0bfa 0x12d43b8857092bf 0x26d60d982010fba)) (q (w 0x207428c84dd1349 0x1c4066826101ce 0x5843cf815d0ae6 0x1c6459449a59142) (w 0x7140e8883b103a 0x2ae24f2c4b50ae2 0x3344f9c53f0a32 0x1dc44f2857302c6))))) (q (q (q (q (w 0x14fc4da89a501de 0x3134456895f1146 0x174c5e447719142 0x319a4d2c5fd12bf) (w 0x198c26e89f3028e 0x22943b887fd0a3a 0x30aa4dac8a111be 0x50409e89e589ba)) (q (w 0x1dc43fe851d136a 0x4f645088df114a 0x229c21085df0511 0x252c4cd819709ea) (w 0x24e456387bb0956 0x2a8c2fe8a91028e 0x313445641418a3e 0x1ff409e88a30282))) (q (q (w 0x228446f88a50ee2 0x10ec40188a6827b 0x27bc2878141885a 0x2a440a3c8ad0f6a) (w 0x14fc4518c4d115a 0x237c452813d0a6a 0x28c42b5413d9142 0x217425a876c8513)) (q (w 0x18244d7476d83ae 0x24d45df835b0ce2 0x16f43c68785156a 0x10b407785d50b1e) (w 0x22a444e850f0a26 0x1f2242ec2350cca 0x199433f87cf09ca 0x51e0a388a089cb)))) (q (q (q (w 0x14e42a185f70ce2 0xf4c1e7889d0a6a 0x199412d88ad09ca 0x96a49cc8ad046a) (w 0x22b449c88a30a7e 0x228249cc665027a 0x24e649c89b5989a 0x16b449c89b51111)) (q (w 0x183c59a8c7e9273 0x22b24fac939114e 0x1ea42fe8ab70f86 0x1a2c3e14a2d87d6) (w 0x22b40a38a909463 0x19f445185351462 0x229c4fa8a2d10be 0x20ea0a3c6651272))) (q (q (w 0x1c1629a85470e0a 0x24e60e0851f1545 0x49409887fd1076 0x1dc449c87fc93eb) (w 0x24e60a388990e0a 0x27d449c8b271075 0x1c160a388990e0a 0x24e60a38b271131)) (q (w 0x19b44538027196d 0x259c1d9825b1142 0x14743b687dd1692 0x24e4077811d0ffa) (w 0x4f442c883b07c2 0x14fc31481471132 0x4f638288a30cc6 0x13743b88ab10ff9))))))) (q (q (w 0x1c14451813d0cc6 0x4f44da88ac827b 0x1a2c2ec88ac827b 0x4f609e85d10cde) (w 0x1f640a3c28b1af5 0x32dc01384390c1a 0x174c45088a718fe 0x18a409e88810ba2)) (w 0x4b7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,15100747828),(19,127006949040225),(20,62128916979743),(21,761166618121920564),(22,92915846938711),(23,7674732831760427630725),(24,11274756136),(36,84929621543246900267909127),(39,58337607564905675761115289),(41,113260906021007),(42,91819959591047),(54,62871558931741709610090631),(63,761196308224704657),(67,1842008535035191302),(68,963862685005815845),(69,571691990604855458332577273115799808278545),(74,62129319673904),(75,1153027620096704575),(76,1153027618217271399),(78,58337644395336281235792015),(80,96718234970215894479208465),(89,62870046294216368882516103),(94,252559716987521837670137520149),(95,10404224882845128286229),(97,1531272253495500819),(98,3247018800930479292447),(99,1035946125218201747),(114,15717068780757343856017412),(117,1085478022457639057),(120,8052809885670516225224695043317785),(121,93696104730989123407650835),(122,15089828501747556081668),(123,436897546393354271),(126,14647012062339038109700),(130,3246996287880144789533),(132,436896996973314103),(135,155996766666115920032627212292),(136,28317910084321058956377862563986749229162681122820),(137,212945636025492529259076435972),(155,217902231959694982670362771473),(158,106109382066217),(160,13208837141210197794868),(162,26599393549769103206694932),(163,1044931882318635174),(166,15099961385),(171,1035913683047817277),(172,5903647236803349586055),(173,5903647236803349586053),(181,1396151622304178214),(183,1603343596999467044),(189,633893309312690445698806743186),(191,436896996973273110),(195,7933005275836798148755),(199,495452588020785193),(201,11363865418738669363236),(203,210014305050718),(204,1153027619761283232),(206,7047381403118297317523),(208,16175079476),(215,549700692145365843807275499662),(219,34155991790799199838453791),(222,693273020434064476669653205009),(225,96716463925153882192470033),(238,3579091737048641044500),(248,9445818456958974550161),(261,169880452743188),(262,4169256928723025002513),(263,1040449724912705683),(264,4169256927623245127728),(265,548888),(266,1335409),(269,732877430173990796885817081864),(272,1603338648525545477),(275,103370499912668569754288150),(276,11544076420),(283,2150190453584585897409895756611588),(287,262460819745340580137078677510),(288,10847144907794660253702),(289,3300664114626761056438986344254592105171714054),(291,508963386433118249),(294,127007083274375),(295,1085495069048758447),(296,1044962120432017543),(297,8560329690579020873862),(298,1035923583082487942),(299,1035927981531652230),(301,869256857536700468),(302,3210026233590788128799),(304,80273342496881),(305,131407076245678),(306,1035945575865442438),(309,3481957),(312,17281748935912820717339922856696512520),(313,70126184008296385312227464),(314,1035890043614822441),(316,7261652348470038079608838326902822),(317,15100411956),(324,436900846807679036),(327,1040449723704721505),(328,1183218271000207805823147750545194117056267793280828538918),(330,124825944703176459210506262),(331,229255758225461),(332,12886237208),(333,255042247670922653255986462727),(334,102266259734690),(337,886454532439260765690788126724),(340,1878031834496253997),(343,7121298999746992775313),(344,62129319575590),(345,9445818464106941382860),(347,716156463525953590),(348,72846340956972236735357093),(349,8191345248066774179987),(350,1035941177416278150),(353,108202661146027513818218537),(360,1035927981732978822),(361,66800826284575312567279752),(362,4169450606599632306224),(365,96718234826097957221376017),(367,122060220457095),(372,27038962371691805735869221986840817531787568791556),(374,144295842228659863863643006526055090692113),(378,391843955987423257),(379,88307766350682367566067587019143422057720157342695441),(380,11806425149670295011373),(386,277330607695589446404865884176),(388,72845197011121893276901521),(390,7121294490099111927953),(392,72845455265533977341075596),(395,869296994543485073),(396,77380144655277889642840224),(397,72845455256526777146785932),(399,1013402835562471559),(401,1878141795055419552),(403,1396207698068299829),(405,3210048753788418170905),(408,27038962371691805898128501536506245975899488976900),(410,35666927632313965324058643),(411,8458747764780866768521340322742290),(413,1932092624156925981),(417,227061969854567),(419,6896712543703348955152214365773844),(420,3137649),(427,436896996436402229),(428,945885023869225624808182087746),(429,11437260579666835849238),(433,945821857458239252938797621292),(435,16175136993),(436,14094280846850437333102),(452,477893520073532354887141466143),(453,93696104726487173115076646),(454,15975159623998677336090),(455,7584145502),(456,544751652698575308123723169932),(457,459420494144782389),(458,855787295844065437),(471,210012559908895),(472,17181761705),(473,9445602249538486378641),(474,58337423065934243514523798),(475,2150175607069896720337864199553028),(476,12685009052),(478,14905446628856175190060),(481,7932757550916841644097),(485,11806208971939372146720),(491,1720435537103675423),(493,869299743725289634),(494,869299742987010207),(500,11806208975238511108144),(503,53332152991809),(508,32643395476571337148047377),(511,35667112000675510617546793),(512,93695551328666361425813529),(521,80273342496835),(522,905316444572688534),(523,8296352314547184466384474482073604),(525,1491011),(526,887298196832829572),(527,896305396087570564),(532,13423386756),(533,13691822212),(537,1468220762757849094),(538,1468229558850871302),(545,127558852731015),(546,131957436039342),(547,15906472108),(548,131407076188334),(549,1044948926493425796),(552,6198822165229935296552),(555,72846340826363998915141768),(560,15053020595190753755202),(562,923326993851793540),(564,17181761737),(565,123709756727431),(567,1585320401054654544),(568,986377388634980484),(569,3763487110841554223108),(570,196825936961639),(572,57181181976653),(574,11363446580124630286341),(577,596758434119235746451376439470),(585,108203214755541699263078479),(591,122610379268148),(595,1035950524204638342),(596,1044962121573064902),(608,9445746393866841620625),(613,702623670585532471),(620,3121473),(625,436899197472735252),(626,33249297426074484129325094),(637,824253300681728150),(638,566249466900702009775159551017757245325353),(641,3578920582118912606239),(644,11363464597822077575193),(651,3210026233590788120593),(658,1878052727767580698),(677,103367511418528140332621849),(678,7748172653576853509140295444693023),(697,84121833865232),(699,127008022339636),(700,3210026233590318358545),(707,8302034745000006516893),(714,1396151622304178198),(715,1585320400987365407),(719,6896781868043317499560550566633492),(720,1337625717869289513),(721,8560194570494699405457),(723,2150098843603716459575852614696964),(725,1603343596730744868),(727,6936876271849708409218719309029458),(735,67707262250732623760662624),(736,13208364209366475784230),(737,1049465721200238742),(739,127008694264015),(743,47832782577689),(753,1040449724912836774),(759,197369921331265),(762,7181353014),(763,34156176199688194714189870),(764,3468384250457722642457),(767,34155954856779207676674118),(768,720660063086321799),(774,131957435981998),(777,108203214796074646000820303),(778,108203030288100962167349295),(779,4169464099250867585028),(780,13577312604388730609711),(783,14462751817976295047214),(785,968358042658701364),(786,16175079625),(787,1387141674270367769),(791,279794096210731191758934679572),(799,7896030706402270937174),(801,7084265880767993774144),(803,11363464596172608782377),(804,115464222220864754482085935),(806,633894820470041538923574067353),(807,3579064714901120925728),(813,47833118375967),(815,1945619916787433522),(834,1080991469421650121),(840,1751936540138848260),(841,9445746393866908999839),(842,1769950938648330244),(843,508960090113105940),(844,1787965337157812228),(845,1751958533056086060),(846,1823994134176776196),(847,12987016787981636935697),(848,1724931989905801296),(849,3416124),(850,208914793013293),(851,154487289954324),(852,3547445),(853,1769972931565568044),(854,465557787601704166823558955341155445915652),(855,885524789128048197636),(857,3252489),(859,15089778950056423038980),(860,117658348167263),(861,11843079942089057009684),(862,96717644530288698027483153),(865,3449113),(867,3514649),(868,3547417),(870,3318043),(871,3350811),(873,292768064666533920),(874,3547421),(875,16040517807),(876,3547423),(877,3984960621472899309609),(878,463901001746030612),(879,3350817),(880,4828271966373406558448462015237556442082164776),(881,3252519),(882,8855419053362740609158),(885,3449129),(886,1044945619904946245),(887,3547433),(888,15237289861050295271450),(889,14942340130748496445506),(890,1783483730447679532),(891,1878065922376876082),(892,1819512527466643500),(893,1842030525603495980),(894,481942339095797801),(896,1896080320886358066),(899,486419549638770717),(902,13208400242012188368934),(903,7416311779893550694533),(905,3137847),(907,93998336303003415255498774),(908,905311496569036933),(909,3187015),(910,3252551),(911,3416177),(914,3539004),(919,3547457),(920,3318087),(921,80273342496875),(922,1906764406487333341657515841339414),(923,756685010740740136),(924,109960961769604),(926,2271904730338006202848682145497134),(927,39549238965584192134406619435800870934),(928,864771401797632064),(929,1080944183911415920),(932,59152755425690987526808712696490737700),(935,3416405),(936,905316444572688532),(938,3514709),(940,188022998622278),(942,210014305050686),(943,140752992075840),(945,963850593599782998),(946,210021687746678),(947,819735405523927094),(951,103367511432038939214929939),(953,1035908187637710950),(956,508966138500743216),(957,1035946124077498521),(958,8523260553797850284096),(959,28317776302989068784110057676141660974287203385348),(961,31132422651478839509983240),(963,3449191),(964,3481959),(967,127006345191593),(968,684627416702812184),(969,436897545923584029),(970,277332120402588641210264829996),(971,508963387104223285),(973,27984928821),(974,3481969),(975,87971199107205),(976,115465993108322222099726383),(977,103366958043227526810714191),(978,1008886589873487968),(979,80273342496820),(980,3137644),(981,8855450585157538005193),(982,62129319673894),(983,4353868498943189983263),(984,103064911087272209536065556),(985,7084373967159050666048),(987,210013029670967),(988,13134568226420125245481),(993,17181843687),(994,51177427936564980627961963804627206150),(1002,720660062951161872),(1003,60755606809606123773173824),(1004,131957436039345),(1009,35737819324464),(1015,436884901539864605),(1019,1013396238090027155),(1020,10939588632),(1025,196820165517382),(1026,292766964886405152),(1032,1603343596663513129),(1035,103366404595866019574505497),(1036,2398328960301654081565),(1042,508939747000229929),(1048,1387141124581662756),(1050,436884902144049181),(1051,62129319755841),(1057,1040445877025079497),(1062,130857387499718),(1063,93696104730990772742447142),(1065,4058720581117842685983),(1067,508942495779233824),(1069,292766964886274079),(1070,4503227277360724167956026328776745),(1071,210014103674967),(1073,210013633912911),(1074,693275741697817789794676277265),(1075,1044945627757322376),(1077,118210788761747),(1079,126458938269748),(1081,1035932380182200488),(1083,900803498021822473),(1084,209464884813918),(1085,11879620740),(1086,7932964725840985636894),(1092,131956831281204),(1098,208914457518133),(1103,574464933503090080909326614660),(1109,18777495598732707710884520403124232236),(1112,62126769479721),(1113,10469515325),(1119,262474118076930293647676858374),(1122,215420307399721715249061290004),(1128,1819512527936544812),(1131,6752265019837868179496),(1133,3468384250457521315862),(1135,123708548587577),(1136,257521149362949080337843781652),(1137,1071984270166646953),(1138,229254080684109),(1139,2190757758343300619496423199899668),(1140,77378373745326065200660625),(1142,118210990170247),(1147,5866771764703707406471),(1152,6235715655576512020613),(1156,14647106643980540108804),(1159,92362802372633),(1162,71946858757142748189193566066825379881),(1163,495453140528062511),(1164,29319919365771333220900886),(1165,62128715653151),(1166,12618104422856315822102),(1167,3579091737047298474004),(1168,70126184003803232857030790),(1169,12281241623),(1170,3416421),(1171,34156213174255431224787012),(1172,10920981434131632431142),(1173,3383639),(1174,3383607),(1175,1785005566613209172068741805162504),(1176,292180447927025258976732454934),(1177,210013230915615),(1178,3416445),(1179,1715924790650994720),(1181,486442092378914848),(1182,436900846807654432),(1183,1787965339506745350),(1184,292182262238096376660257587220),(1185,693273021577830168731614085127),(1186,2256089380718688121466660094365810661990933268999686135830),(1187,11437373174605322559519),(1188,122060220391577),(1189,3383679),(1190,85768215732279),(1191,209464884707390),(1192,531476437237407773),(1193,47832917049375),(1194,19647332217233583619997728),(1195,3121521),(1196,16175128801),(1197,508967238281003088),(1198,11363568183911840456729),(1199,1603343596999467076),(1200,869282149525799048),(1201,13208400242012188368966),(1202,3137877),(1204,2531613),(1205,3579091737047500029983),(1206,869283249036984350),(1207,396349756114501652),(1208,7516979252),(1209,3137889),(1210,1157531219388539030),(1211,1860051523867394098),(1212,3449141),(1213,463901001746087977),(1214,17181515945),(1215,1906764406487333341657515841363975),(1216,96717644530287598515855377),(1217,2892117),(1218,148568824826192081376132628492),(1219,77380144848956865694474416),(1220,1044962120432017577),(1221,8560329699926144901289),(1222,5608269612852319682584),(1223,3514721),(1224,34155733468816079336177681),(1225,8486470657788112715910),(1226,1932097572764778528),(1227,15384836788193312669716),(1228,127008023060630),(1229,3449173),(1230,24785488329527494355091468),(1231,123709487833238),(1232,53332152991764),(1233,3137857),(1234,195720653889604),(1235,869283249036443676),(1236,3911083585281550499844),(1237,17181843657),(1238,187473980825653),(1239,262470492037476332793527459884),(1240,122060220211335),(1241,3246996282932208222237),(1243,4169450606599632306256),(1244,12281438231),(1245,3514653),(1246,262470492037476332793191841836),(1247,3456776133339973017135969551281424523145158662),(1248,7933005284632488460420),(1249,12282150975),(1250,127554691555352),(1251,118210990096519),(1252,3449175),(1253,3246874684091592335385),(1254,3579091732648782200863),(1255,871611341558262912438065430544),(1256,6198831172421740118044),(1257,1044947826982305928),(1258,3416373),(1259,1785000614852978297614542898905108),(1260,1873550777609027664),(1261,217902232402538453024372981780),(1262,711652310518341665),(1263,3579060207451256389661),(1264,48382270152733),(1265,12545173116194677620765),(1266,3579091737048976195604),(1267,7895931627206777421888),(1268,67707262313781918763319326),(1269,1603340847884345380),(1270,1013428126947205273),(1271,3383655),(1272,21460868448531279285133316),(1273,53332152598548),(1275,3468267139824309649446),(1276,11806208974138999300121),(1277,77380144857964063808397509),(1278,118210789040287),(1279,1720439936224026679),(1280,33551491928950896100589612),(1281,3121461),(1282,270246767524986900),(1283,252230719546564633),(1284,3121509),(1285,2531388),(1286,7416311777694326096017),(1287,1531277204183556121),(1288,905311496300576913),(1289,8560226109437798326425),(1290,2398346976349900914726),(1291,35737819324454),(1292,26598877040935039339249684),(1293,103368729025237493637333062),(1294,1040455221933965336),(1295,252230719546621981),(1296,11363568181163262910484),(1297,96718234826099056733233193),(1298,3137879),(1299,115759001083088888255889478),(1300,11806353092075854364703),(1301,26598877040935039339233288),(1303,10846928735012546469897),(1304,16175128769),(1305,436897547735760928),(1306,11363464596172743024676),(1307,16107765869),(1308,28455084092),(1309,93696104730989123407880230),(1310,93696104744503220824875046),(1311,3375217),(1312,70126220757662197494333593),(1313,4353868502242261712928),(1314,10470203527),(1315,119860593524936),(1316,62129319673892),(1317,141303351869537),(1318,15100870713),(1319,3514711),(1320,465525886210969631695190647876940898877516),(1321,11437373169657520111635),(1322,1531272257320951837),(1323,3578920582118711279647),(1324,77380144655275139454468253),(1325,3375164),(1326,240188780625044442153583312928),(1327,108205613039445111506534503),(1328,12617996333166656798775),(1329,131953610039350),(1330,115465033877616643898228815),(1331,160950945671164982053786877972),(1332,11363464596172608708628),(1333,127008023044148),(1334,1013410532143865992),(1335,186922883014676),(1336,436900846807515168),(1338,3984789486886149554208),(1339,3984789484686924972064),(1340,257522660520223598624312205332),(1341,208914793111597),(1342,120410952949910),(1343,9445602257235269116061),(1344,1040449724778725430),(1345,229254080643149),(1346,232752374717886741312633569300),(1347,10470227989),(1348,486437141824823325),(1349,3984789484686924988445),(1350,396349756315967508),(1351,11363446580124630458388),(1352,3113073),(1353,62128313221188),(1354,62128313221140),(1355,1720439935351873598),(1356,9445818439364976550033),(1357,14020966683637904154656),(1358,9445818460800285515857),(1359,720663361822457991),(1360,8264843959344669401113),(1362,396352505095036948),(1363,864783493337776153),(1364,11363446580123690835993),(1365,8892402627796626964589),(1366,25501999173),(1367,436884902009806879),(1369,48382874132505),(1370,3547447),(1372,423386749323100180),(1373,1823994134646661126),(1374,945844527621523348414551400497),(1375,102770058257940442025107476),(1376,1387138925356941337),(1377,59379534151700),(1378,58337681405932862709162129),(1379,3375212),(1380,945817323322278858333910212652),(1381,14610298737421724516418),(1382,1080991469421576390),(1383,14899929111),(1384,123314603042287727034376258),(1385,109961633005589),(1386,100059920670745),(1387,105565330546713),(1388,11363446580124630417433),(1389,1080973868241920017),(1390,900799097895395409),(1391,66497856775238581711151237),(1392,864776896871931929),(1393,11806208971939439157265),(1394,3481897),(1395,824253300681728153),(1396,1785067471473744751977227037753366),(1397,186930197889106),(1398,56493974888330398195585319448904654869),(1399,7121298999746523029649),(1400,968361341395042451),(1401,4169459615997909925924),(1402,103367511405016790554009622),(1403,292766964886462496),(1404,25502294076),(1405,9445818456959444656288),(1406,963862685744357416),(1407,8276094662233603991439555902849056),(1408,127006345191599),(1409,84122572750881),(1410,87421443252359),(1411,732894659248524227467590967313),(1412,716158662683574420),(1413,1040455219181781016),(1414,30789882757149),(1415,531483586881896484),(1416,864776894657568821),(1417,122060220588185),(1418,436900846807556125),(1419,117657945448500),(1420,4353868500592994271264),(1421,169881794781237),(1422,824246703410585736),(1423,7416352313389977116820),(1424,905320293467455641),(1425,3984789484686924832793),(1426,104465886863513),(1427,106115154305174),(1429,217896187330714006963695591444),(1430,115154169283418501283086356),(1431,2793532),(1432,118210789040281),(1435,11363446580124630491177),(1436,232752374644081748968609144852),(1437,215421516141055859897210675204),(1438,1657386792661680169),(1439,100615380787239),(1440,35667481138245358936784944),(1441,64986884071750421441667229),(1442,126034501659950163855482900),(1443,67703055884107232242221076),(1446,23958749244),(1447,69122249362666984037601406715074740231),(1448,292764215905878045),(1449,13356163207),(1450,633893310382804291448137588897),(1451,123709756727494),(1452,118210789040275),(1453,4353854988144777281556),(1454,25501900845),(1455,869298643609600157),(1456,48384015040532),(1457,1013431426018943123),(1458,725166955476254736),(1459,108202698242201285109932073),(1460,468428241343193129),(1461,531484135966359612),(1462,48384350543903),(1463,210012559826975),(1464,486443190145482772),(1465,693273021577830168732083888135),(1466,77380144655277888233537695),(1467,15571099841),(1468,70126183859670450447646854),(1469,45085144612884),(1470,77378373722804218773110941),(1471,3449189),(1472,62128313262148),(1473,128106594435124),(1474,9445746393866908729503),(1475,468428240336527389),(1476,3568263527607290646545510907845636821407309856),(1477,9445818456958974943392),(1478,9445746390018416705693),(1479,9445746396066401747101),(1480,1603389776219398180),(1481,127558852092039),(1482,1080943079768596521),(1483,47833118138397),(1484,3210026235789811384351),(1485,11806208974138462437407),(1486,3247018815224801386518),(1487,11363487114170879877149),(1488,767558490878600102642631122951),(1489,102770058257942641249787924),(1490,1080973871395774505),(1491,279808000370424893023302664236),(1492,831929559901757939104627564577),(1494,27985322044),(1496,968387732626989206),(1497,886400735277397600360252645383),(1498,127005875314838),(1499,767558489734897463724165423142),(1500,3113067),(1501,262472003526792244406432153644),(1502,25501900859),(1503,3416141),(1504,108203214755541699262603271),(1505,14056711752231344865328),(1506,19608222563471558257247563983519793174),(1507,102762605773346755779280900),(1508,1603340847951962180),(1509,210014640627806),(1510,1071984270166909129),(1511,115465402812503065958670368),(1512,1441187618846343200),(1513,108312969494662),(1514,13171245515396144726036),(1515,17281748935912820717339926705188536328),(1516,968378385771577503),(1517,14610325754071686414352),(1518,515044718975996963971539378321),(1519,5571313074861752459295),(1520,8043748802220925706402),(1521,14905446628855839596585),(1522,106690950460167170545598472),(1523,28317776302989068642133190450579977017154502541316),(1524,118210990366855),(1525,100615985504319),(1526,93696104730988573517619222),(1527,130869466852464702311833605),(1528,123709488029855),(1529,227055459901495),(1530,210013029646387),(1531,4169432588900238893109),(1532,125732639139953822296227878),(1533,93089686439286747636670484),(1534,8892371093253386739848),(1535,170980568129567),(1536,1711554782424662098),(1537,131956831281231),(1538,3984789487985929682976),(1539,14942340134597927993410),(1540,14610298741271156064322),(1541,210014103388215),(1542,8228216242957416915008),(1543,2150098843603384418181424921780228),(1544,4169450606599229276177),(1545,1080983771162443888),(1546,92363339276341),(1547,194070111043639),(1548,8560226111637156855941),(1549,1044947826981871749),(1550,262463237744553761983627837444),(1551,118211393167519),(1552,8560226109437932347527),(1553,1044945627757215876),(1554,8892375589155761168519),(1555,1044949476249747589),(1556,1044949476451098822),(1557,3579091737048640651284),(1559,923348437818286213),(1560,92369177813049),(1561,194071722049630),(1562,4353927050687087837216),(1563,160950945671164982053652693012),(1564,186922882973773),(1565,1531272257320755225),(1566,7261909810680282510471119617310798),(1567,3874253156325813428256),(1568,25501802525),(1569,767558491468895913001336619015),(1570,72543851193610551338541168),(1571,186922882506757),(1572,208914457567285),(1573,486442092378456089),(1574,16174883009),(1575,12986944728737593425937),(1576,9445746393866841956512),(1577,9445746389468392456351),(1578,118210788794515),(1579,25703620668),(1580,1049456922959610009),(1581,557139212270719285252192338054),(1582,1035941177416278153),(1584,123709487833241),(1585,531483585405239346),(1586,8892366595149639393430),(1587,292183169190859650092543246358),(1588,111225344855152483302244369),(1589,3137596),(1590,3579091737046694494237),(1591,19647332235247982129446937),(1592,436897548205522976),(1594,87971199090823),(1595,106115154411670),(1596,118210453495967),(1597,725165861937610782),(1598,6198813158030546354216),(1599,130857454854241),(1600,100617059295385),(1601,210013029851198),(1602,1585320401456857113),(1603,27984830493),(1604,1013431976714576025),(1605,1035945575865442455),(1606,108312164221061),(1607,1049451976231035014),(1608,1085491220154228896),(1609,29319476643902018849783828),(1610,905316443028357136),(1611,72845344589573134576918664),(1612,11363464596172608782365),(1613,905316444102901908),(1614,968374535467376775),(1615,2924853),(1616,14430101654),(1617,1013416029299327124),(1618,7416307274094698725521),(1619,1585320400517333017),(1620,1396146124611641369),(1621,436896996973273141),(1622,1029997546822997900654601773073),(1623,2393485284176568275008928950255638),(1624,869281050014171284),(1625,12986944728738331893791),(1626,12986944728738331615257),(1627,1080991469421535430),(1628,1040449725181534344),(1629,84122706968609),(1630,25501802541),(1631,208914793111605),(1632,1468229559052197894),(1633,15385116036111368904757),(1634,14899929223),(1635,463901551636160559),(1636,1040449724912943272),(1637,15503794311),(1638,1153045214430625887),(1639,1720428389808480311),(1640,11363487116369903132692),(1641,8191322731717166416004),(1642,48362788857869380527128708),(1643,1008926177124515936),(1645,8560226109437932544153),(1646,761170466546966615),(1647,1008928925903593630),(1648,17181843625),(1649,16175079593),(1650,15680241429891399680048),(1651,508937547775549469),(1652,93393873465262491872837670),(1653,554644893711896367760910327830),(1654,472912742265445522300113027092),(1655,53330676457497),(1656,186930197839892),(1657,96717644530288698296041501),(1658,11400551738554248929284),(1659,1013429776953188485),(1660,100616656593031),(1661,702645111263600673),(1662,905311496300576903),(1663,905324141154082951),(1664,96716463925153882997776413),(1665,123155503587415),(1666,7932924198398115102855),(1667,123158724812887),(1668,122060220588179),(1669,210021687107687),(1670,12618104422856248205334),(1671,119687567288493311217205314),(1672,756690509506084885),(1673,12617969311018800898073),(1674,13423050773),(1675,14610298722576975192108),(1676,77380144799410671112659097),(1677,123708548587689),(1678,1035913683047718933),(1679,87971199082632),(1680,531486885349670953),(1681,8560226109437932413073),(1682,96717644530288698027540505),(1683,14094001574739970629684),(1685,869283245211238424),(1686,1585320401457307680),(1687,869283249036984348),(1688,119860593524788),(1689,981897982156128310),(1690,8301940144115842990225),(1691,1035947774888738918),(1692,8855162322339282550812),(1693,13208620922792378695783),(1694,869283245211238428),(1695,981897982156013608),(1696,1080956828496298008),(1697,100065759117333),(1698,9445746397715266904224),(1699,756690503667785768),(1700,123155503644693),(1701,131951596797973),(1702,53199193144132843315757192),(1703,8264848494286016135264),(1704,1085469776657326242),(1705,100616857968790),(1706,1013398437381013534),(1707,7084256873568604831808),(1708,1013398437112578076),(1709,7932829615108083712095),(1710,860288145685758111),(1711,720662262310944915),(1713,11363487114170745634861),(1714,8560302670631463428232),(1715,1013398437112283152),(1716,111225344837137533896097839),(1717,11363446581224343412756),(1718,1842008533156143110),(1719,1720439936425377839),(1720,3579064714899979993119),(1721,8301940149613803806870),(1722,131954817966121),(1723,93696104703966975753576489),(1724,262463237744585288282276012038),(1726,52290137339437320069726266),(1727,756683909819277361),(1728,8301904128514037399709),(1729,77378373722800370482389145),(1730,1013410532143866004),(1731,1040432130579177619),(1732,11474338714849087135773),(1733,1072085393719144153913808306193),(1734,92362802389045),(1736,1013396238090027156),(1737,8892375592454497812616),(1739,8523332621290513440921),(1740,1080990367829262441),(1741,123615875086324775648419849),(1742,8892199938872273248409),(1743,107598567396308043606433843),(1744,227056735281246),(1745,8855342471824217809008),(1746,15237519568272804732990),(1747,1085487370991116421),(1748,92369177747511),(1749,702640713217089569),(1750,900803494868099159),(1751,819747495520755752),(1752,8486502191234996043975),(1753,208920095064171),(1754,122060220801231),(1755,84628386293605060221018134),(1756,123709488226505),(1757,1878060425221562436),(1758,8486484173537817460935),(1759,13023797663594625310725),(1760,7932987261437885997188),(1761,84628054252200188107210757),(1762,262472003526792244406902038574),(1763,53330676457503),(1764,77379554359468629844836509),(1765,96716463916146682937679889),(1766,636374026533511809351998939269),(1767,292173496603566979559526236182),(1768,1044962120633180246),(1770,64987068404070523453079606),(1772,14430027871)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569932 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27bc4508141196d 0xac54888a30f6a 0x19b631488a90bc2 0x27bc4a583591879) (w 0x1ed425884ad06b3 0x22740158a9112b6 0x163c33085fd1152 0x220433688a71112)) (q (w 0x96e12d8629027a 0x22b4336c68b19c1 0x4f609e888104b6 0x96e5ba830f16bd) (w 0x21bc187c68d08d1 0x4f6450813d114a 0xc365be830d11d1 0x276204809d0359))) (q (q (w 0x2474012804501c9 0x13bc276850101cb 0x1dac3b4874f1256 0x6b626e853f0ad6) (w 0x2282280c5471399 0x121469887058976 0x2a1c26e8b608edb 0x543b6852d1166)) (q (w 0x19ba3b6c13d1136 0x1b240a78a4d191e 0x3bc0e586750f82 0x143c40e88b3150e) (w 0x11b42968cc50a26 0x34c23b8c0150ffa 0x1db445187711b6a 0x4f444d8485093e)))) (q (q (q (w 0x504456457f8afe 0x22843da8c9113de 0x14b428788b30cea 0x121424f87051a62) (w 0x2c5c09e889b0b02 0x50645280150afe 0xbb2226c44d0cdd 0xf1c60542ed83b2)) (q (w 0x1aac2fb861e8aff 0xb3c5de867116ba 0x1a0434186610936 0x1b6449a894b0336) (w 0x15c43ba876b0ed2 0x303a0cdc547079a 0xd6c0a9867f058a 0x1b244a583fb01e6))) (q (q (w 0x1dd43b4872f156a 0xe941cd851f194e 0xf1c3328af7002e 0x4a444c8ad508e2) (w 0x3bc0cd883b0262 0x22a444e8cc50a26 0x148424f84ab10b2 0x4f444d814103b2)) (q (w 0x14fc3318d0c802f 0x2b4029837081e7 0x3cc07781ab0362 0x24ac4a586810776) (w 0x1ebc3b488991076 0x14fc28e85710bf2 0x76400b88a30cc6 0x226c0a0849f0956))))) (q (q (q (q (w 0x5e294846d027a 0x252c3fe853f1a4d 0x66c41d40538ed2 0x227428980ef023e) (w 0x15c2056c5211152 0x2b4451853f00a6 0x252445140538ffa 0x198c0d640ad8a32)) (q (w 0x20ec05689491146 0x1ff402981d3038e 0x50424f84ab002e 0x1214298813d1136) (w 0x14c200bc1410aca 0x252441d405388da 0x2b60ec81c70ffa 0xd7c500865d1505))) (q (q (w 0x3ce33483c70afe 0x16e45e48423174d 0x1c9c39489ef124a 0x284a0a0c58f0ba6) (w 0x2f0462141ad8bd2 0xb162ae883a8363 0xb3e2ae855f1a61 0x32921b8c1290f4d)) (q (w 0x2f842884471823e 0x143c21685b88937 0x118c66f449f8cb2 0x1a603480b28a23) (w 0x1e62298c12b06dd 0x174c4b145819b76 0xdc230fc6610bde 0x22cc44d412f825e)))) (q (q (q (w 0x151c41d81ef03c6 0x32d21b8c1b30ade 0xf1c35e46d98a8e 0x1c165108a548d7b) (w 0x1d3c3ba86a901c2 0xb84222476d8ed6 0x174c2c086388ee3 0x3240c545818c22)) (q (w 0x1d120c5c86b0a2a 0xc0425b84330e36 0x26dc16a8047091e 0x174c2f785bb0c3e) (w 0x17f42c786610c22 0x12de4d183f68867 0x317230fc11f12c1 0x113e6508515089e))) (q (q (w 0x20a2036c4c900d9 0x1a6a38dc80901aa 0x23821dfc3c9077e 0xf26278865d0cb2) (w 0x1722128c43f04a1 0x9843a144f18ee2 0x85610a887e8e87 0x20cc48184dd1365)) (q (w 0xfd46b78dc48f5f 0x293c39788e50f9a 0xaa435c7610eb6 0x252c2ca857f0c66) (w 0x2be43e087b5156a 0x137c29246338422 0x21be17d8ae28a4b 0x10743a185dd08b1)))))) (q (q (q (q (q (w 0x81c260487f883e 0x56608d81589113 0x23a664182cd0cf9 0x40428d871706b5) (w 0x49431f471789ba 0x24e62ae89488c7f 0x1b6a4a4c1f515bd 0x19ac3b746db86ea)) (q (w 0x258633289fe8edf 0x2e824b3c3751aed 0xdfc5fd49a38cd6 0x184e3338612936b) (w 0x12a24dbc3851b95 0x48468244a98882 0x17ce2f98794939b 0x105a151c32d0545))) (q (q (w 0x122c24144178cd6 0x1e5623188428907 0xcd2421c51913c9 0x175453c43358cd6) (w 0x1af61bc86bc93cb 0x37321ffc66907fd 0xe9c1fc49f58bd2 0x6c633481b087f3)) (q (w 0x13f224fc655093d 0x35c5a344fd8cce 0x66e0e3819a93ff 0x1b824dfc213137d) (w 0xf6c3c746e18cd6 0x28862f88db29427 0x19f2516ca891365 0x118c29945af8b5e)))) (q (q (q (w 0x27ee4fd82b28a67 0x2972539c41f1ba9 0xdcc19682a9077a 0x9459d869d0746) (w 0x434083874f09da 0x34b46158c670ed6 0xd32083c51909ba 0x9a2154c32d06ee)) (q (w 0x2db46954a5d976e 0x48c3d24a798272 0x24c0364a838232 0x7c00d88e080db) (w 0x168451a826d19ea 0x87c2c7832d046a 0x137428d81448037 0x2a26403817d15a6))) (q (q (w 0x37428d84dd0d4d 0x1c2c3aa8bc68d4f 0x141412f84951582 0x24b44958361102e) (w 0x250c196866b09ba 0x23d4353815100c2 0x18628d80dd0202 0x3740308703151d)) (q (w 0x1861be88a1065a 0x6d4544437d9116 0x2e1224ac13901f6 0x168a353c5591a8a) (w 0x8d449445a3863a 0x12142c548178b42 0x170c12a49298b12 0x170e2868b5306de))))) (q (q (q (q (w 0x2754572833115b1 0xcc60a586c10d8a 0x13c2544cdb10a1d 0x25f4125878f0d12) (w 0x2a8e225826489e3 0x2ac63c487cb0afd 0x2c9a03fc20300fd 0x128c6454ab7823a)) (q (w 0x16340b082d30a1a 0x80c26980810b16 0x14cc2b142d388d2 0x149e2c5858d0a4e) (w 0x275454780d90545 0x1c543c48ae50e22 0xbe04f802e81b3 0x145463b828b0b85))) (q (q (w 0x5dc296852a8547 0x3d45f787568a67 0x24ac20b891c8b87 0x2a3c4ed8703084a) (w 0x13744bf866b010e 0x2b02043c21f065a 0x1b24354815104be 0x37448e87350ec2)) (q (w 0xcb433584dd0202 0x105e2128cf484bf 0x9b413482ff0d5d 0x1c561c181448d5f) (w 0x348a078c38501e1 0x7a40ac47358876 0x276e0918cfc82b3 0x3d402f804916e5)))) (q (q (q (w 0x324a024c0db1ada 0xb2c02484ef0b86 0x26f45f18d25058e 0xe140ec84610de6) (w 0x14dc29e84dd0a3a 0x3d629f8c848093 0x30e40ec874f0ed6 0xb2e45184dd0a3a)) (q (w 0x2dcc55d83cb0df1 0x22a439786c91536 0x13bc1c281d9113a 0x228c5de84dd0a3a) (w 0x170c3ba80f48b87 0x321207ac8a303b2 0x1b244c78b73076e 0x36c07a87c10f7e))) (q (q (w 0x227445484ef019e 0x137428e838503b2 0x53a07ac2cb1146 0x14dc27f84611ada) (w 0x32145de80490a7a 0x1dac3df8a9b16e6 0x1d3c3aa872f0d92 0x22a416580f50eae)) (q (w 0x14741c281d9113a 0x366c0aa40499146 0x1cbc5e840f5829e 0x4f444d8bbd0f82) (w 0xe943048a748597 0x7641e543b785e2 0x13fe09e889b070a 0x99c137859d0ce1))))))) (q (q (q (q (q (q (w 0xd1c6b6805f045e 0x263c6428ca70922 0x1d3c49a86eb0d86 0x13fc394872b0e5a) (w 0x227445486fb05ce 0xe1416583b70a3e 0x17e09e889b03b2 0x8be2b7853715fd)) (q (w 0x15d2133c53f11d1 0x2b8a173c4b5038a 0x2f0c33944918602 0x9a21e0c39b0782) (w 0x31fc11588a5029a 0x183c45085df0b92 0x1bbc3ce88a7167a 0xe943e087bd012a))) (q (q (w 0x2562ec8a7b043a 0x2a4210ec4691141 0x1a3c10e426992ae 0x4f412c8a4d0c52) (w 0x9a43088b3c843b 0x226c10e88a705fa 0x804508421d827a 0x13fe21f8c2084d3)) (q (w 0x2aea29bc577162d 0x1cec277894501fe 0x1be426e86631336 0x186445187bb0df6) (w 0x15dc04a83c11522 0x8742ec889d1152 0x1e6445382fd0bfa 0x14dc38f86e90eb6)))) (q (q (q (w 0x2e0204ac8a70ffa 0x117445184210a32 0x12d43ee85730e6a 0x12ac04a8015114a) (w 0x25645388a10bbe 0x17f42ec82fd0ef1 0x8760ec8ca681ff 0x226a04ac09501fd)) (q (w 0x1d0a04ac095027a 0x58438c8d1f00ae 0x2542d6827480af 0x25c207fc8ad012b) (w 0x226c27b8049012a 0x27c438b4275827a 0xf063358101125e 0x1a64117803f17c9))) (q (q (w 0x8be28e86f50df6 0xcce1cd8333195d 0x349423982950e4d 0x8bc177823b0472) (w 0x14f406780db0782 0x27fc083814510ae 0xbb428e856509ba 0x40433581d90666)) (q (w 0x226c44c8ad504ea 0x41e454889d027a 0x54c01f80410e2d 0x2bd2020c66b0202) (w 0x24ac1ad835f008e 0x19ac02086bf125a 0x16cc01540418202 0x141c37a86e30482))))) (q (q (q (q (w 0xbe41fd865d05de 0x24ac396835b06be 0x22a435f86c7125a 0x226c33583331102) (w 0x1acc033422f827a 0x19e18082ef0dea 0x19c1fd871f0e51 0x370c0a9866b0666)) (q (w 0x9d44548041045e 0xe9456a88990202 0x2b54369813d1136 0x13dc58b813d1136) (w 0x21ac28340418272 0x40426e851b0bf2 0x134c22d842d0cd6 0x227445485eb0106))) (q (q (w 0x9d44408ad51132 0x7543ee8107114a 0x228409e889b0082 0x10409e889b07e6) (w 0x22a40808ad50c66 0x4f444d82751102 0x129427840419132 0x92c45089890b92)) (q (w 0x174c45340678ba2 0x254440802b00ce 0x543fe88a90082 0x229c2e9802a802b) (w 0xf1c44c40419152 0x226c454802b00ce 0x560208015027a 0x9ec00a80951101)))) (q (q (q (w 0x1060f38b8c802b 0x238a033c4a50565 0x11dc21940958bc2 0x2d5c2878d310a6a) (w 0x226c6dc8837085a 0x15dc4538565027a 0x5445181a1115a 0x71c62540159142)) (q (w 0x8f438f8bf8820f 0x10b4334858f0ba6 0x1a6465c845b114e 0x36c0678acb0106) (w 0x2cac2a2853b0fba 0xdec28f81071322 0x17f42f5889d1152 0x5445281c708ee))) (q (q (w 0x41e09e889b078a 0xab414582570501 0x9cc21e84270452 0x21465c845b08ba) (w 0x1f460c41a18bd6 0x8e62168836845f 0x10ec453813d1136 0x9d609785150483)) (q (w 0x1ff4083883b045e 0x41e2f583550342 0x10ec45385d31821 0xc0400a88a50bfa) (w 0x20720d0c13d1136 0xf0c1bd818b07f2 0x21403987fd0412 0x5413a81a113a6)))))) (q (q (q (q (q (w 0x121c00b85fd0bd6 0x41c26487dd0602 0x2de2039c13d1136 0x1e64492816f0432) (w 0x32e445385d318d2 0xc04039800300fa 0x229408384c90fba 0xd5409e889b002a)) (q (w 0x2de2039c5fd0bd6 0x16b45bc41078072 0x62c65b88a68317 0x1f412084590072) (w 0x18a42f583550006 0x18a42f586848317 0x82629a891a8343 0x50422e80a11929))) (q (q (w 0x5c42b83330856 0x3bc3fe852b06f6 0x148428981190192 0x10b421e8be10786) (w 0x229c33482090a1e 0x20ec0e383c50342 0x17f4039818b04ea 0x54452889d10b2)) (q (w 0x5e2f5813d1136 0x147c36c8547182d 0x188c09787fd1076 0x229409e889b078e) (w 0x39c64d4073802a 0x71c521851f0ffa 0x29f429a883b129a 0x2f841e380730a26)))) (q (q (q (w 0x226c00a88a510b2 0x19a421e87a7027a 0x1052050c43b114e 0x76464240c983c2) (w 0x1f344c780c90ffa 0x14d42888681129a 0x22941e380730a26 0x19a409e889b002a)) (q (w 0x286050843b114e 0x1ce05080730a29 0x143c28082cf1075 0x12ac26a87dd03b6) (w 0x4f444d8c2713a6 0x326a050c015114a 0x290c28f87fd01d2 0x199429a850d129a))) (q (q (w 0x229409e889b078e 0x12ac0d640c9802a 0x9cc41d80390a02 0x544528355023e) (w 0x28406485130876 0x17ac00b88ad00fa 0x252c079412f80e6 0x1dd43b58769156a)) (q (w 0x50611d85c081e7 0x12cc50089bd1562 0x5dc0c483710fba 0x2f8401980370b1e) (w 0x874255822f08ba 0xe5c1d2854301e6 0xb2c5218b19103a 0xdec28f88350da6))))) (q (q (q (q (w 0x3bc09787fd026a 0x227445488590a26 0x1994001800506aa 0x229409e889b078e) (w 0x10ec453842d002a 0x22b403e80a10192 0xce03985eb002e 0x3260048da7045d)) (q (w 0xcc05681c70589 0x226c05084370192 0x17ac00a88a5027a 0x1cc03e8017115a) (w 0x290a019c8a1002f 0x2402039c1c70a8e 0x1ff441d881d023e 0x226c0ec81c703a6))) (q (q (w 0x28600a88a5027a 0x290a039c3cd00e5 0x229c1dd85350cc2 0x22944cc836d0a26) (w 0x1cc41d40ad802a 0x229405686610262 0x229c09e889b002a 0x226405085eb1316)) (q (w 0x1a3a019c8a10066 0x49464d803513ea 0x22644be851f0ffa 0x4f401988a1002e) (w 0xcda019c015114a 0x187450086f509be 0x19c45ae85c10c0e 0x1f2449a8787177a)))) (q (q (q (w 0xeec33086810f8e 0x10b41b6822b0a6a 0x2d6409585311a12 0x229c3d3858f0176) (w 0x5c44c898b17d2 0x226c44e88a90bd6 0x5e4508033027a 0x30bc26480b30f4d)) (q (w 0x116a019c5110126 0x28a425582fd1706 0xb3c41d81c70a02 0x31540fa80810066) (w 0xde4450851f0ffa 0x1cbc35e87dd129a 0x229429a87b70f9e 0x220409e889b002a))) (q (q (w 0x47c28a4033802e 0x15bc41d81d90ffa 0x1f344c780331966 0x226c00a88a50f6e) (w 0x20ea019c535027a 0xf2c37a80f113fa 0xe6c3ba872f0d92 0x24ec538856f0556)) (q (w 0x2cc43fe8c3103b2 0x54452889d1152 0x5c440813d1136 0x1ce01988990a6a) (w 0x1ff2050c5e501fd 0x2294039851f1662 0xce0198899002a 0x16f41a380cf046d)))))))) (q (q (q (q (q (q (q (w 0x19842c785d510c6 0x252c1cd8a6b114e 0xaac364874f13de 0x1dac3b48dbf14e2) (w 0x321428f893b0eea 0x22a43fe8c3103b2 0x226c00a88a5113a 0x14d400b8881027a)) (q (w 0x30aa039c033085a 0x1b3426f8525017e 0xe6c1d288d11402 0x2c545218c350ed6) (w 0x2b6330856f14e2 0x39c0c6848d0311 0x78438787a702e6 0x4f444d83971166))) (q (q (w 0x1a0459f88988167 0x27bc4a58b670b7a 0x10f405986750f6a 0x19842c785d51142) (w 0x10b429a80171102 0x144403980330a1a 0x181c5004073802a 0x2ef45ae867112c6)) (q (w 0x1f1c3e489350f0e 0x148441d83cd0d02 0x17540398be1059e 0x228421d88a70cc2) (w 0x4f444d889d10b2 0x10b429a80171102 0x8d45e240338066 0x229c2c785d50cd2)))) (q (q (q (w 0xf14287842d0876 0x47c44c883b06f2 0x226c28980ef024a 0xcc00b8881027a) (w 0x2c6430d885c80e7 0x220433483c7031e 0x30c428f81d90066 0x229400b813d1136)) (q (w 0x2ce03987fd002a 0x1e2c5df898f139d 0x19842de40bb8f0a 0x1b240de40bf8b1e) (w 0x2ee28f878d0176 0x33c05d8237017d 0x22744548a1901b6 0x226c0ec83b70a3e))) (q (q (w 0x17c3a585d5027a 0x3bc00a88a50c52 0x226428981311076 0xcc44082cb0166) (w 0x1ff40ec80171862 0x226c00a88a500e6 0x229c2168421027a 0x5c44080ff0876)) (q (w 0x220202fc0330a1e 0x362a059c01701fe 0x1f74289877501de 0x117425584d5043a) (w 0x147c02f80331102 0x4f444d8c310166 0x1ff400a88a5002e 0x2e24642405f80e6))))) (q (q (q (q (w 0x1b245df872d0eea 0x22a40a986c10d8e 0x7641db851f113a 0x54452813d1136) (w 0xb2c02f805b159e 0x5c61880331102 0x229403987fd03b2 0x28409e889b002a)) (q (w 0x14a00bc0171102 0x5c450403388c6 0x4f4024889a802f 0x12600a88a5002e) (w 0x226c0ec853f187d 0x54452851d027a 0x220400b88a30056 0x25f2015c8a90092))) (q (q (w 0x260c69640498d1e 0x76426e853f09da 0x229428e813d1136 0xac00b88a3002a) (w 0x14e01a82288057 0x9c140827f055a 0x13ba02fc5eb10ce 0x1d3c4e484ed01ca)) (q (w 0x1f2428c84dd07de 0x4f444d8d270f8e 0x14fc331802b0ffa 0x5c4518015114a) (w 0x5c63888a28057 0x4f444d83a703a6 0x146400a88a50056 0x5445280171146)))) (q (q (q (w 0x5e048831a802b 0x56a015cb5d06c5 0x10ec6cb407381d2 0x6240ba8ac48123) (w 0x2ad43778a5c8143 0x33bc00a40b3845a 0x2fe55689bc8177 0x2762067c3e316bd)) (q (w 0x13bc561874f0c5a 0x3965328a5081b7 0x3c64288c4d1089 0x1e4a079c25b14fd) (w 0x22c3f240ff8a32 0x3bc4bc83bb09ae 0x31941a9864d0a4e 0x3fc478814d040a))) (q (q (w 0x3c426e855116f6 0xeb455b88ef043e 0x209c68a877b1142 0x21a409c82131b3a) (w 0x179c4458a3111ea 0x4be47c868b0cde 0x7dc51d8d89104d 0xe5c20584110776)) (q (w 0x25ec6c682e50036 0x5444582350cd2 0x179c2e88a3111e6 0x4bc45a868b0cde) (w 0x362451d412f91f2 0x102c0fb83bb1066 0x25ec1cb82e50822 0x363448882350036)))))) (q (q (q (q (q (w 0x25f42e885df112e 0x4f63328c4d0cde 0xb9415286070521 0x8d436d801b198e) (w 0xdd4196897b0baa 0x240c216839282a7 0x24442ef8cc9196e 0x287c41981f702a6)) (q (w 0x84c12c821f06ea 0x242c19689130272 0x3134460813d0d1a 0x101c013828082a7) (w 0x313402f8163196e 0xf544a8405f8bd6 0x7dc07888330a8e 0x1a34485866503d6))) (q (q (w 0x56e0978c4d027a 0x864428811b16f1 0x1aa44a583511266 0xeb462087c10f6a) (w 0x308a0bac8c1065a 0x5d4419871900ae 0x17c3a88415019a 0x54c44b85eb1a82)) (q (w 0x4f4346890b0272 0x4bc62688c102b6 0x54e0388a9e827b 0x56e0a981150e85) (w 0x240a09ec13d0029 0x20cc485812501fe 0x240c4cc891082eb 0x270c4a889530cc2)))) (q (q (q (w 0x151c00a83ad02ea 0x7dc48580f11066 0x313409e820503d6 0x254c4814175825e) (w 0xf7c1d682551332 0xdbc41980f10776 0x1d0c0738ab706da 0x31340ae84150f3e)) (q (w 0x4f4097817519fe 0x21cc1dd808a8317 0x87c1a9819912f2 0xb4c44b84690fe2) (w 0x2dec46f8d1b0d1a 0x33407f84dd1216 0x1ec4198163075a 0x240c3a185510e32))) (q (q (w 0x474092811701e2 0x4e4109818b01de 0x5d467f8c4d1226 0x22e00a813d025e) (w 0x3bc07d8b2710a1 0xcb428d87ae81e3 0x214207fc4f71026 0x66417a887307c2)) (q (w 0x20cc07f88c108d2 0x237c0458813002a 0x3fe47c8d1b0d1a 0x87c06e851b04e1) (w 0x174417280f100c6 0xc343378b7d0fe2 0x22c4098215002a 0x346c44b868d11be))))) (q (q (q (q (w 0x14b4609412f91f2 0x314c2c48587027b 0x31412f88510a6a 0x4bc460832d0a36) (w 0x22c409801501fe 0x346c44b868d11be 0x11342c540ff91f2 0x4be3468b570aa6)) (q (w 0x5a450082370e19 0x8840c0816702ca 0x1c2c4f7826b1376 0x6d45c387030e12) (w 0x1a9c42883ad1552 0x17540978c1308ee 0x23ac48986610b1e 0x225c10f8c5111be))) (q (q (w 0x4be06a868d1a36 0x16242c685531889 0x14bc09e416598a2 0x24440b2812f1066) (w 0x3fc4818c51061e 0x204c47c80150d1a 0x105c4f240ff8116 0xc12097c32d151e)) (q (w 0x311c5e3413d80c6 0x3324097891082cb 0x1b644288c791182 0x1c2c4c7890f112e) (w 0x5d4537890282eb 0x3fc48588f90eaa 0x1c2c00a808b1026 0x3fc48580dd0a3e)))) (q (q (q (w 0x5d600a808b1026 0x21443a7876b0db1 0x2a3c32e8c7909de 0x3c455c418b81ba) (w 0x3740c589030a7e 0x3c46b588c081e3 0x243c0ba851f01ba 0x3fc4858813112e)) (q (w 0x2502078c0150116 0xe5c57787f103ae 0x37408083770552 0x40442888db0776) (w 0x5d6332853f16da 0x246448f80fd1a2d 0x9ca0c5c0dd06ee 0x144c21d81291b46))) (q (q (w 0x21440c585350a1e 0x168c3f881d71396 0x11f410c8223073a 0x240c06e8ac10c4e) (w 0x23041bb832d02ea 0x5d62f588eb1226 0x151c4818b4310a1 0x24420c6c2150a7e)) (q (w 0xc4c5568a131402 0x24d42048c3509ea 0xeec32a84df0e9e 0xaac3b58397073a) (w 0x3214538891f1856 0x37447582151276 0x4c455c8902831f 0x70442883b501de))))))) (q (q (q (q (q (q (w 0x85406e818d031e 0x19c42cd81b0831b 0x37427a858f02ca 0x244c63f89111806) (w 0x596307832d06ee 0x27bc49686650cfa 0x32f405f418f9296 0x258406e84f507a6)) (q (w 0x14e42a181650cfe 0x252c3aa87c1031e 0x1c2c354892d13de 0x23040ba86650e06) (w 0x17ac4758913031a 0xaa463c88c0817f 0x1f0442889030d52 0xeb4620879318e2))) (q (q (w 0x2fc41980d5039a 0x3fc48580f10a3e 0x5404588f91026 0x3c606e8a8c817f) (w 0x3fe06e810113e5 0xa944b3838b0279 0x36400d826d0be2 0x175436d897b0b42)) (q (w 0x8d41968661043e 0x4f6596867081b3 0x2f9a0b2c0dd025d 0x138449686a908fa) (w 0x19c45618ac70f82 0x2fa0bac0dd065a 0x150c4d7418d989a 0x19f426f8423197a)))) (q (q (q (w 0x13bc27a86650cfe 0x252c3aa87c10c1e 0x1c2c35485db18fe 0x4bc56088f30e06) (w 0x87c06e88f511aa 0x29644f08826831f 0x222c487818f116a 0x634434868b0cda)) (q (w 0x63e28f80bf002a 0x68659b8a031979 0xcd407183cf05d1 0x175409785a113ee) (w 0xcb410f82350b1e 0x6f662688068363 0x330424b8c3308dd 0x1cec0d88393086a))) (q (q (w 0x363404381a112fe 0x198c26e8213065a 0x63c0de40878a7e 0x2ae20c7c0bf0116) (w 0xdf20d8c0dd0a36 0x6f40c688f119c6 0x82605f808b031e 0x2e3c0a581c9104d)) (q (w 0x291c07787e510ee 0x1a4c353899f09ae 0x24b43638ca9108a 0x2e2c54787030e16) (w 0x222c10488ef01ba 0x1a2c1bb832d19c6 0x22c00a80bf037a 0x7260c7818d11e2))))) (q (q (q (q (w 0x2a2450085350d0d 0x2e2c240816702d2 0x23bc0c189eb0302 0x6d44a5826b1376) (w 0x1c0c384870b092a 0x1984554829f108a 0x87c1dd83db07c2 0x222c487887311e6)) (q (w 0xe5c46a8ce31462 0x209c06a83190772 0x59e345886914b2 0x222c487821f1551) (w 0x7240b388b482d3 0x63c0de818d11e2 0x2fe0458015017e 0x59e2a880fb0361))) (q (q (w 0x2afa0c6c2d904ad 0x8da0c7c9d50e9e 0xcc4418826d0186 0xbcc4ea874f15ca) (w 0x2f5c21286c10d8a 0x37428f8a2b10ca 0x209c54c87e510ee 0x147c07889e1072e)) (q (w 0x30e10f88f511aa 0x1b1c13689230295 0x6c6384870b15ca 0x81c413887702d2) (w 0x87c48781b303fe 0x30c47841699116 0x37409788b502d2 0x28c433788f30ba2)))) (q (q (q (w 0x243c445868b0366 0x30e04580bf0cda 0x220a097cbff1951 0x5a6447888d01fe) (w 0x6d626e851b0e29 0x265a061cc4d0185 0x36dc64986c10cba 0x14fc42141c981ba)) (q (w 0xb340228c1c8413 0x38c52183ab073a 0x31c461a8c6701a6 0x14fc10486630c9e) (w 0x30c0de421d89ba 0x822061c0150116 0x204c05f81b301ba 0x6f600a808b0186))) (q (q (w 0x214406a80fb0369 0x7fc0f988971066 0x6cc0de890b1a36 0x30c40988f9017e) (w 0x6c207dc0150116 0x174406a8aa900c6 0x81c33788330fe2 0x18e0d9868d03fe)) (q (w 0x25d433782a30a25 0x6d607781c88363 0x87c031890b0362 0x18e0d98897121e) (w 0x24f461584df1401 0x151c1d5839d186a 0x244442880f70cc2 0x100c3c78c7901ba)))))) (q (q (q (q (q (w 0x346c4be890b0a3e 0x6cc07d890300c6 0x204c47588f9017e 0x18e00a808b0186) (w 0x2c3469c89cb10a1 0xcb41bb81b307d6 0x3de68d890b0a3e 0x240c66480d91221)) (q (w 0xddc07b889701f6 0x204c00a80631182 0x22c05f80c311f2 0x1554299406387d6) (w 0x2f9c27086f6817f 0x1e7c0c3874281ef 0x3ee09289db082a 0x2845af84051a99))) (q (q (w 0x2861d98077011e 0x61e2ee843b184d 0x114a0d8c0dd0029 0x4cc0958dc1083e) (w 0x6f62ee8dd08267 0x726355872107b1 0x3122103c68b0889 0x204a104c3e909b2)) (q (w 0x374537422199de 0x252c42f422d8a3a 0x17242528770845f 0x92c2f0836b1312) (w 0x24ec09d8ac2846f 0x12a45408acc8277 0x1ed44a5885f116e 0x22e463f860f1522)))) (q (q (q (w 0x23042f083b10d1a 0x22d4024823b846e 0x146c5594241846e 0x1aa44cd859e84b7) (w 0xb426e87c10f76 0xe8c45b8c490a36 0x5456a8d430876 0x22f42f08139196e)) (q (w 0x8ec45788c10bfa 0x73c1064271846e 0x134c31d87df0cf6 0x2c8422e82e50956) (w 0x142c01a8037103e 0x3bc15b875100ae 0xebc41e8d7303da 0x1ef4495894b0f3a))) (q (q (w 0x2be433184dd0f6a 0x10b421d83a3116e 0x1ffc0428cb7002a 0x23042f085fd04e2) (w 0x90411b823b115e 0x16320e7c237116a 0x22c400a420d899a 0x1c7c3e3885e846f)) (q (w 0x22d42ef8c7f0c1e 0x22bc18788b48477 0x8ec45c80151162 0x8ee46081cf1106) (w 0x8ec45b8cc91169 0x6e440d423b839e 0x29cc1dd87f7180a 0x20e4221879f06da))))) (q (q (q (q (w 0x854630812518b2 0x90611d81cf149a 0x20e4445811d1a69 0x2be43da894b075e) (w 0x73c1018241111a 0x20e2138c23b0bfa 0x293428b820917d6 0x19ba104c8b10bfa)) (q (w 0x316458982410afa 0x1f6c6bf8209111a 0x22c42fe81cf04e2 0x222a104c23b0746) (w 0x8243fd42418e32 0x82600a81cf1162 0xe5c3e380971905 0x21144128b450aa2))) (q (q (w 0x1a342e88ab71116 0x29344638b77040a 0x5ec19440978bfa 0x2c02138c21516fa) (w 0x1a340bd827107b6 0x1d441388c7042a 0x31d40ae811704c2 0x3846c28d5902c6)) (q (w 0x73c00a8097019a 0x1fda04bc23b0412 0x5ee38c87410f66 0x9441d68d591042) (w 0xc3c4428015104a 0x293411d80970bbe 0x8245858209039e 0x25c3be8800812f)))) (q (q (q (w 0x23ba104c23b0412 0xc3c337880718b2 0x8ec04b82090d1a 0x2c6c1a64097839e) (w 0x2232104c3a30cba 0x222c2ef825b0d0a 0x2d6413042719162 0x134c21d84ff184e)) (q (w 0x7fc18642758bbe 0x9ee46387e50d1a 0x117402d89430485 0x176406e83c90842) (w 0x9d4464851b043e 0xc3c46787e109a6 0x1ba4583827b0bbe 0x87c3d88b450d82))) (q (q (w 0x8ec10a85ad0bb2 0x90e06e81cf149a 0x9ee442830f1115 0x17f4138839d0486) (w 0x9ea121c097039e 0x9c45268243104a 0x90e00a8097039e 0x19da138c8b11041)) (q (w 0x17f42ec821f165a 0x222a13dc3ad110a 0xa46526830f19ce 0x222c6bf82751119) (w 0x29344f088190a36 0xa4413d88b10396 0xc3c4134275949a 0x6c413a881b04e2))))))))) (q (q (q (q (q (q (q (q (w 0x73c04b8243002a 0x20402b40978476 0x15e441987f11ace 0x2e5461b41b1972e) (w 0x2c9404080cd0776 0x6c44288a6d1b0a 0xe8c2ef821f196e 0x6c600a830f11a6)) (q (w 0x146c105c20b06a5 0x13740d888131a96 0xc3c46983a3043e 0x1a1448141b1802a) (w 0x293447c85df0362 0x8ec0e78097112e 0x6c603188d2812f 0x25c00a890b19de))) (q (q (w 0x14fc6358c828487 0xe8c4858b250776 0x14644b5427591a6 0xa462a0827b8746) (w 0x234c13a829590a2 0x242c121881300c6 0x90e11d8097002a 0x23e421d8b310441)) (q (w 0x8ec04b80151216 0x18c46982431206 0x9d62ef86848487 0x176406e85fd0279) (w 0x222a152c21f0547 0x8ea155c1cf04ea 0x9d440342ad851e 0xb1611d82ad024a)))) (q (q (q (w 0x73c487821f0369 0xab400a82ab058a 0x6d40e08844836b 0x8ec156813104ea) (w 0x2cb454841b5858a 0xab62fe821f0557 0x217c48e80450c2d 0x146429f86630eb2)) (q (w 0x1f1c06980e3058b 0x17f438f8ac30eb6 0x23bc165c4dd0a32 0xb3e45888c8859b) (w 0x7140b180750fc1 0x1d413042d38366 0x5740b18c75022e 0x90c0da82cc85d3))) (q (q (w 0x1d3406d822e859b 0x137428c822d01ba 0xb2c12140db8a7e 0x2840b98260845f) (w 0x7bc0668829013a 0x159c3f38ac314aa 0xbfc29a86b90776 0x19f433f863705ca)) (q (w 0x94463f860f167a 0x2dfc2d286530cb2 0x1e643e387bb1336 0xb3c2fe871f1522) (w 0x17642ef8215045e 0x90c0da82cd043e 0x183465b409d8476 0x31fc36b80a18bbe))))) (q (q (q (q (w 0x73c04e888b0bbe 0x32c204ec0150476 0x1c646a78261022e 0x286a0b9c82b1a5e) (w 0xeec5d6836d0eb6 0x15440b98951075a 0x10b442484dd0cc6 0x9d465b8ab711f6)) (q (w 0x232c47885df04a2 0x5ce00a888f1162 0xaaa0dac3ad0ced 0x5cc4058d49121e) (w 0x5410f85d90bfa 0x274121823b111e 0x1e9204bc1cf012e 0x1fa461284d5184e))) (q (q (w 0xd4c4ea8729136e 0x23c421d8b590746 0x305410f85db01ba 0x2664478409d84b2) (w 0x25c04e880b024a 0x1aec4db409d9172 0x5ce12c8c1501ba 0x20ac1b680e119d9)) (q (w 0x15e442489e9023a 0x5cc40582fb182a 0x1fa40e7c2590746 0x9720f7c8f109aa) (w 0x4740b188490366 0x2122117cc8d006e 0x347c0d981e91732 0x204438822f10fe)))) (q (q (q (w 0x2040f48b1c845f 0x2dc0fa882a8477 0x8ec42480a3172e 0x20422e822f05ca) (w 0x73c128824f0fd2 0x30542ed880b0f2a 0x22e410f81ef11e2 0x23ec12c80970746)) (q (w 0x27447d825b013a 0x27406188ca813b 0x23c204ec0970c52 0xbda051c24b0bc6) (w 0x35241c081d516f6 0x241c46e880b1a06 0x73e26e86630746 0x2f4c04a86410359))) (q (q (w 0x73c5208d8712fa 0x23c4075824d0fd2 0x3bc47d824b0bb6 0x22e404b80a3176a) (w 0x25604e888f10e2 0x25c04a8a311195 0x256404b4095802a 0x14bc2968008813b)) (q (w 0x4de28d81368147 0xd4a04ac09d0129 0xe8c505409d9416 0x7be0df8b38839f) (w 0x34ca117c3a30029 0x66a121c4bd098e 0x266441e84ab01de 0x1484233855d1852)))))) (q (q (q (q (q (w 0x66e21d88bd0836 0x145402681290ecd 0x2ff40c387950ac2 0x15942ed819b0486) (w 0x18a403188af012a 0x25c45a88b70876 0x22d445b843b0a1e 0x92e21683ee8337)) (q (w 0x252c3df8a650055 0x13b43a687551256 0x198c29f84dd0a32 0x16b422984210057) (w 0x18c457819b0486 0x176c04a88b50c52 0x18c457824b012e 0x25c04a819b0c52))) (q (q (w 0x24ac4a580e48487 0x30a4255846f0ed2 0x1464015842d0846 0x22d445e84dd07de) (w 0x148423386630a7e 0x22bc2ed85ad0486 0x25404b862900c6 0x1f0c04b402b8336)) (q (w 0x3744f988c881cb 0x259442f419b99de 0x33bc06e88c914de 0x18a406142438a3e) (w 0x77454e813a8497 0x37426e819b0486 0x172a09dc53f09ee 0x31fa0cdc6210882)))) (q (q (q (w 0x2fa43a08c270c82 0x2542ed843b16b2 0x25c072868b0056 0x1d3c5758452849f) (w 0x217c1c987c7085a 0x190400a851909ba 0x93c63f88c90c1e 0x1a2c04a85db0b5a)) (q (w 0xa3a127c09701ca 0x93c463425d824a 0x93e04b80e50d16 0x23bc015825d0129) (w 0xa3e55387fa84bb 0x25412e80bb100d 0x1f1c1b1425d849e 0xa2414f86a3091e))) (q (q (w 0x4746a9851907de 0xac31485ad100e 0x25c12e86630a7e 0x93c6e388450746) (w 0x93c04a8cef012a 0x674592425d802a 0x1d8c423863f02ba 0x4cc4cc419d9012)) (q (w 0x305404483528597 0x1d8c0ce8d87019a 0x1aa44a5885f1012 0xe8c33a87c10f6a) (w 0x54128824f1b8e 0x1a2c14c82cb0c1e 0x39404a8c7f0c82 0x25c2ed802b04ba))))) (q (q (q (q (w 0x202408e8846833b 0x9c6e3839306de 0x6740c38c27085a 0x974127802b0b5a) (w 0x25463f8641002a 0x9e07280970bb6 0x26640c381bd0265 0x1904013824309ee)) (q (w 0x97463f80150c1e 0x1a2c01580950bb6 0x2c22013c09701ca 0x1a341d8402b823a) (w 0x1d4402b8866812b 0x137428c84ee812f 0x2a3c64f85aa81cb 0x17f40da4133843e))) (q (q (w 0x9c07f8014830f 0x13b401282c4833b 0x24ac4a5899b0ede 0x19c4012c7b50f76) (w 0x9c28c84dd0d2e 0x15fa127c5fd0a7e 0x8ac4a585c90c1e 0x94633a8a150f6a)) (q (w 0xef408680230d39 0x294c1a5834d1ac6 0x2ad43548a3d06c2 0xdcc19683550836) (w 0x21402f40238cd6 0x93c031405f8cde 0x1374012424f9012 0x9629f85190d2e)))) (q (q (q (w 0x18ac237897310bd 0x2ee4338802d0c6a 0x960138519004a 0x942f0805f11dd) (w 0x23ea012c063049e 0x346c403405f96ee 0x16645b8424f9016 0x1ed4354897706a2)) (q (w 0x3841d686750f82 0x20ac697805684bb 0x5465b832d04ba 0x13742fe88f1010a) (w 0x18c31480270cca 0x17c2f0824f16ee 0x1b82012c5e1004a 0x197c39487c70c92))) (q (q (w 0xcb41aa841b1986 0xe8c1b984dd0cd6 0x2c6c51a405f878e 0xdcc02f85930b22) (w 0xe8c128405f8746 0x234c162c373049f 0x9c00a832d12b2 0xb2165c0250bc2)) (q (w 0x9642d6805f80be 0x232c00a8027120e 0xb2e01282cb11f6 0x42c1e281b3195d) (w 0x16fc6a788490ea2 0xe8c516810b9056 0x54126832d06e6 0x19ac40585fd11e2))))))) (q (q (q (q (q (q (w 0x23ec46584dd004e 0x42a166c2cb004a 0xdcc1d185fd1516 0x341c00a824d065a) (w 0x23ec465866b059a 0xb2c01280271016 0xf1c631805e8217 0x9642d6866b09ba)) (q (w 0x17e00a8027065a 0xc04066807f0fcd 0x20241e382110c5e 0x17c1d1802706e6) (w 0x17e00a82cb0216 0x32da03fc3c70c5d 0x231c2f0808500ae 0x17f412e88211ab2))) (q (q (w 0x19ac26e8015065a 0x42c02f88c91002 0x9401382cb0c52 0x178416288c880bf) (w 0x42e0138015065a 0x942f08a4b0cdd 0xc9c463421180be 0x1f3c6cb85cd156a)) (q (w 0x19041c9885f085a 0x54307810b0422 0x9c2d68c7f0cde 0x42e02f80250bc2) (w 0x9a108c93f1a1d 0x26fa162c0151956 0x2bb453740438086 0x1f1c1d1874f02fe)))) (q (q (q (w 0xd5420d8ccf0212 0x24ac356417f89ba 0xb2e3e087b5156a 0x202401282c51001) (w 0x1652012c05f0216 0x14d407786830e26 0x17e1e3850f0a2a 0x1f0455a80430b29)) (q (w 0xf1c50b8aaf0cea 0x10e1d183730cca 0x18343ec85c5028d 0xcb42f082508217) (w 0x541d1802706e6 0x201c5188274828f 0xb1601281471002 0x28c43208091118d))) (q (q (w 0x941628c7f0cde 0x2b32048c1470bc2 0x31fc04882c58216 0x24601285e10952) (w 0x231a166c1190a25 0x51c465895904ea 0x23c20a3c0250122 0x51c04a8a3104ea)) (q (w 0x2a42012c0250122 0x332447840919412 0x169a0a3c02706aa 0x2cdc418810301c6) (w 0x1aa451d835f151e 0xcb41aa841b156a 0x48c3a14103843e 0xf5408187c084eb))))) (q (q (q (q (w 0x18c47a88451522 0x9c332801518c2 0x28c5b1873685db 0x14d440d8c89198a) (w 0x225c2fe891b0e0e 0xcb42e382ed1072 0x51c6308a4d002a 0x9401383551992)) (q (w 0x287440540a39462 0x56c65840a38146 0x97441587191a9e 0x23c40a98015065a) (w 0x19ac53c8b6d1092 0x28c47d84dd004e 0x202c518890b0bfa 0x32c408a8848828f))) (q (q (w 0x1c646a78b6f0f4a 0x10fc697882b1296 0x32dc196825d147e 0x51c68385df002a) (w 0x23ec26e80270cd6 0x28c448585fd0146 0x20c46bc41479016 0x2cc4d18b3704bb)) (q (w 0x4cc3c08ab50d52 0x17f41aa841b0f72 0x2ce335821f065a 0x328c07782cb1521) (w 0x16b406680d309d6 0x23bc47a80b3084a 0x19bc2e88015065a 0xc3c0138a4d0d1a)))) (q (q (q (w 0x17f4526821f0556 0x1a3400a866f0ba2 0xc3c403830f1116 0x18c01281470146) (w 0x4ce4ac880a8147 0x200409982371025 0x4ce05180250ff6 0x32da0a3c95911a5)) (q (w 0x1bd44848bbb044e 0xeac49584250846 0x17644128a3f0166 0x137433283550836) (w 0x233c00a80270bbe 0x234c4648885029a 0x1d7c34488c7044f 0xf54465883f18c2))) (q (q (w 0x9c1e383cf07a6 0x4ce01280a30266 0x1c9419683791229 0x223c09980150557) (w 0x232c0138665004a 0x28c465822f0146 0x8ce1198d788597 0xaae1d186650555)) (q (w 0x17cc39e85230de1 0x4cc15542ed8932 0x176c12842f3804e 0xcb41d182f3112e) (w 0x941658a4d004e 0x9d613a851284a3 0x52128c2510029 0x35bc05e42f3997e)))))) (q (q (q (q (q (w 0x252c2ca816b0696 0x1f043da8ab50d52 0xe8c31782ab05e6 0x16b43328015065a) (w 0x293401383550836 0x9409982cb04a2 0x5ae3328026817b 0x231c2ef8bcd044d)) (q (w 0x2214412839d0c52 0x19fc6b7860f149a 0x2f40b581330692 0x4ce05182cb004a) (w 0x2a3c59b88310465 0x2ad435489671476 0x87c19683550836 0x2f4099814682d7))) (q (q (w 0x28e00a80a30596 0x109406985a70d5d 0xeac1ce86e9169e 0x209438f80b31586) (w 0x106c2ec85fd043e 0x137428c866b06aa 0x9c1aa8cc8817b 0x89e16682748267)) (q (w 0x33244648519010d 0x233c0138355118e 0x540518025110a 0x87c587816a810f) (w 0x1f3c44586651aea 0x5ae499854707aa 0x69c1dc818502b9 0xa2c0f5804f023e)))) (q (q (q (w 0x1f64171816b108a 0x5425482070ee2 0x3324051866f18fe 0x854012802706aa) (w 0x269c204404f9462 0x5ae4128397075a 0x6164288839002a 0x33400a832d1409)) (q (w 0x47c204815d072e 0x94013818503d6 0x2a3c44541859462 0x1a043e786a9065a) (w 0x33429a80150cca 0x47c3cf815d044e 0x33241dd884503d6 0x9c518802506aa))) (q (q (w 0x9840bc81a68467 0x2b7458283170156 0x1e7c17285fd0ef2 0x47c30f806303d6) (w 0x33241198185108a 0x28c410a802506aa 0x13c2e880a3004e 0x2ae08f8bb0809f)) (q (w 0x2ee444b81030029 0x1f3c3e389351236 0x13c499854707aa 0x9c3328a31004a) (w 0x363400a404f8146 0x13e0128027009e 0x9c4508d8d0179 0x222c47a80630146))))) (q (q (q (q (w 0x40e02788ef004a 0xe4c446802902d5 0x363416b82e1085a 0x31fc00a80a1196e) (w 0x16b403181030bbe 0x13c0518025004e 0x2022027c0871462 0x546d48133017a)) (q (w 0x943fd880f004e 0x13c4008063100e 0xaac00a404f8146 0x7a40344087878e) (w 0x2f61e382aa80d3 0x2552081c5190f5d 0x5ae00a832d043e 0x9c01282ab1119))) (q (q (w 0xf1c0134179809e 0x5e400a4185809e 0xde40184179830a 0x28c0848026834f) (w 0x5402783a302f2 0x214411b883882f3 0x2daa119c04f004a 0x8de33283c70bfa)) (q (w 0xe8c01382270a6a 0x206a113c179009e 0xfac012807304e2 0x28c02781d30366) (w 0x94445887da84a3 0x5e4012811f044e 0x89e02780a303b6 0x5411388b10ff5)))) (q (q (q (w 0x225a113c04f004a 0x9c1198227010e 0x9a113c04f004a 0x9444b804f010e) (w 0xf1c2fe8c04810f 0x69c00a80870746 0x89c0278027004a 0xfdc14b8728810f)) (q (w 0x540e383c50746 0x21c0138025034e 0x225a113c0a3009e 0xf140e3822702d6) (w 0x9c01281a7010e 0x2bc2043c04f0146 0x2d423281a301ce 0x133c049851300d2))) (q (q (w 0x24e408f8d3f00e6 0x20e43ed881b0336 0x285c155822b0ff6 0x176c0bc83eb0532) (w 0x76c0e381b319e6 0x28c1fa82e507ee 0x21c0c280150746 0x9c012804f034e)) (q (w 0x11dc16482ec816b 0x34fc340867f1ac6 0x66c49c894b13aa 0x1fec41c87270e52) (w 0xaac05a822b1126 0xe8c3328aaf142e 0x106c2d68015065a 0x9c01281a706aa)))))))) (q (q (q (q (q (w 0x18a40bc804f0146 0x9604381850bb6 0x173a027ccf7184d 0x2e4c22c4087874e) (w 0x1042b140a3887e 0x351c44240b58b0a 0x5e600786e482d7 0x6162978b630a5a)) (q (w 0x8320bcc01302f1 0x13040bc419b83fa 0x5e60fe819b171e 0x1fc20cdc4231525) (w 0x7044e541a395b6 0x96c46541a7907e 0x90c01241fd91f6 0x33bc464420d802a))) (q (q (w 0x7f400a8025033a 0x30a20cec015004a 0x89e2ef884d0c82 0x81c1d88ccb04a5) (w 0x173416e802706aa 0x28a103c84d0bbe 0x136a051c0030856 0x1284041866f044e)) (q (w 0x28c129884d1852 0x89e2ef802706aa 0x2664287855d0269 0x308c0028009033a) (w 0x30a42508207044e 0x4e40138355109a 0x162ef80a3004a 0x40426e851b0e7d)))) (q (q (q (w 0xddc1968c7f11f6 0x28e0128027002a 0x2a3c163803f117d 0x1b243548bed02a2) (w 0xeac1ce8761156a 0x146c195850715d2 0x19ac08080dd09ba 0xddc19688fb120e)) (q (w 0x10b421d80ff007f 0x16b40138025002a 0x5462ec813c826b 0x17f408581690112) (w 0x33bc46480630c52 0x28c01f813501ba 0x1421684390876 0x541bb83550b5a))) (q (q (w 0x162ef8025004e 0x18c31482c518fd 0xfe00284630bbe 0x1f42b0812908c9) (w 0x10ec65c850f042e 0x9340ce85e31332 0xfc002846708c6 0xfc0fe8014807f)) (q (w 0x4d410340a3804a 0x118c47d80a30217 0x232a051c03f000a 0x2f34103860f00be) (w 0x5401380a30876 0xfc00284630bbe 0xd5466481fc807f 0xfc00a8025004e))))) (q (w 0x14231810a80bf 0x17c66488fb000b 0x17e01f802706aa 0x1404482a31119) (w 0x54012802706ee 0xfc0998063007e 0xb 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979735667294212),(2,127008627040449),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,52),(11,72845455256526777952116878),(13,31435871609506310369222697),(17,1072088113765385341526052610086),(18,1892376),(19,1892406),(20,62128916979743),(21,824246153520554132),(22,92915846938711),(23,62871780459304331032797317),(24,11274756136),(25,15034196175),(31,127008627040425),(32,9445746390018416697501),(33,29319624258399651435315221),(36,1080987069361684649),(39,8560302679977648242821),(41,11544076437),(42,91819959591047),(43,72542965664299679036416136),(47,127008627040352),(48,900767757921230873),(49,1581168),(51,77380144830929271837524167),(52,7674561691126296838279),(54,61964864567030738534408327),(57,5903665252851260727429),(63,34154552751089624086388756),(67,47833118122009),(68,963862685005815845),(69,12953264240),(72,2924657),(74,127008694083753),(75,594281343970872494383445516424),(76,1153027618217271399),(78,270246767524872212),(80,1080995317712232622),(85,968387732626989209),(86,17614360272528092063123094064440016926),(89,2292174759936248608249066692190249),(90,5192853998051469872759626201145501),(93,6510092313),(94,35737819324457),(95,123709756268701),(97,16174817392),(98,3247018800930479292447),(99,1035946125218201747),(100,72846340902929590962692229),(103,7121303503895436451997),(108,277329701001215731532734734361),(109,508960090045718553),(114,186923486994452),(117,1085478022457639057),(120,396349756315967513),(121,77380144655263594448150685),(122,67962460577096589955951829604918042644),(123,2556434542483936431676450828079705459979577927511195197444),(125,8855405539813670256793),(126,14647012062339038109700),(127,436896996302168089),(129,4868308190365454517045042256191538),(130,3246996287880144789533),(131,574473698731881201822344462469),(132,436896996973314103),(135,155996766666115920032627212292),(136,28317910084321058956377862563986749229162681122820),(137,212945636025492529259076435972),(151,436879403981725721),(155,215426351881124222120564523025),(157,5192893615758544706093342513340441),(158,3984965125072392323092),(160,108202919603130169624551471),(162,26599393549769103206694932),(163,1040455221866528832),(166,15099961385),(168,34156139153063914391240724),(169,905311496703254663),(171,1035913683047817277),(172,716156463324733575),(173,72542965488658743544701060),(178,3800281511003427250201),(179,47832312832025),(181,864783497901350952),(183,1603343596999467044),(185,19647258416739891890298897),(186,1204384537559823588752967144528057635105505305),(188,77380107905922524633079953),(189,4564039870752610138754081379893312),(191,3579064714899979952156),(194,1080987620459790493),(195,208914793013277),(197,1182071540700702316568716350850258491712675844),(198,1035932929870848134),(199,15384980905030857334804),(201,11363865418738669363236),(203,210014305050718),(204,1153027619761283232),(205,62128313221197),(208,252230719546695721),(209,8855337954478413062225),(211,475416731234525505668589723673),(214,8892267502764570255513),(215,549700692145365843807275499662),(216,16107044928),(218,208914457468957),(219,34155991790799199838453791),(222,1085494517279514710),(225,96716463925153882192470033),(228,262462633466165444101101944862),(231,20737171509),(238,3579091737048641044500),(247,232752374644081748968541986836),(248,9445818456958974550161),(260,3984870554428221333524),(261,26599393567796697734873108),(262,1040449174552559713),(263,1040449724912705683),(264,2150175607069896720337866548486150),(265,548888),(266,1966243),(269,732877430173990796885817081864),(270,32040113284502573176758304),(272,8855121764103106338869),(276,11544076420),(278,1531277205458821145),(279,532541),(283,508958439301939255),(284,109408991109185),(285,905324141086974097),(287,262460819745340580137078677510),(288,6198826671028720148520),(289,7896071215155792748569),(291,508963386433118249),(293,1974465),(295,70126220226175311741886514),(298,1035923583082487942),(299,1035927981531652230),(301,47833118318617),(302,51177427936562260286568372912303284230),(303,232759326963668714167600488473),(304,80273342496881),(305,131407076245678),(306,1035945575865442438),(307,1720439935351840815),(308,905329638242435217),(309,3481957),(312,7084252347972301692956),(313,70126184008296385312227464),(316,7261652348470038079608838326902822),(317,3579091736497744158751),(324,436900846807679036),(327,864783497633136680),(328,436896996973256735),(330,72541378852461533119127605),(333,255042247670922653255986462727),(334,102266259734690),(338,508937547775549465),(340,11363464595622852763668),(342,4169432565809487880212),(343,7121298999746992775313),(344,62129319575590),(345,9445818464106941382860),(347,716156463525953590),(348,72846340956972236735357093),(349,8191345248066774179987),(350,1035941177416278150),(353,108202661146027513818218537),(354,8855513643250378981545),(359,7896071216804321992745),(360,1035927981732978822),(361,475415221959021563026272952351),(362,4169450606599632306224),(365,96718234826097957221376017),(367,122060220457095),(371,12987016787981636984849),(372,6752228991040647995505),(386,277330607695589446404865884176),(388,72845197011121893276901521),(390,77378373722796522057474193),(391,127008694149313),(392,72845455265533977341075596),(399,1013402835562471559),(401,1878141795055419552),(405,3210048753788418170905),(413,1932092624156925981),(417,227061969854567),(420,3137649),(427,436896996436402229),(428,37726326911396553766297134079269169451619762929730),(435,16175136993),(436,14094280846850437333102),(452,477893520073532354887141466143),(454,15975159623998677336090),(455,7584145502),(456,544751652698575308123723169932),(457,459420494144782389),(458,855787295844065437),(471,210012559908895),(475,292764765124894752),(478,14905446628856175190060),(479,14352044306644888551455),(491,1720435537103675423),(493,869299743725289634),(494,869299742987010207),(503,53332152991809),(511,3800322043949963714601),(512,93695551328666361425813529),(521,80273342496835),(522,905316444572688534),(525,1491011),(526,887298196832829572),(527,896305396087570564),(532,13423386756),(533,13691822212),(547,15906472108),(548,131407076188334),(549,1044948926493425796),(551,1049465171444154505),(552,6198822165229935296552),(555,72846340826363998915141768),(560,15053020595190753755202),(565,123709756727431),(567,1585320401054654544),(568,7933005262641651941521),(569,3763487110841554223108),(570,196825936961639),(572,57181181976653),(574,11363446580124630286341),(577,72846340956972236466946222),(584,11806425149669892136977),(585,108203214755541699263078479),(589,67103426737414140121596054),(591,108207052178212438181470291),(595,1035950524204638342),(596,127558852731087),(603,14130498728526183071776),(613,702623670585532471),(620,3121473),(625,436899197472735252),(626,33249297426074484129325094),(637,824253300681728150),(638,69122087103394688369871064290384298025),(640,436893148011298847),(641,3578920582118912606239),(644,11363464597822077575193),(648,123160269267102),(664,118209782268051),(677,103367511418528140332621849),(678,7748172653576853509140295444693023),(704,508966138433536048),(707,8302034745000006516893),(714,1396151622304178198),(715,1585320400987365407),(720,1337625717869289513),(721,8560194579840548241553),(727,7748727255248995260865365223858258),(743,47832782577689),(759,197369921331265),(762,7181353014),(763,34156176199688194714189870),(767,34155954856779207676674118),(768,720660063086321799),(777,13208377720715449393231),(778,108203030288100962167349295),(783,968380033428299912),(786,16175079625),(787,1387141674270367769),(791,279794096210731191758934679572),(801,7084265880767993774144),(803,11363464596172608782377),(804,115464222220864754482085935),(813,47833118375967),(822,16174817449),(840,1751936540138848260),(842,1769950938648330244),(843,508960090113105940),(844,1787965337157812228),(845,1751958533056086060),(846,1823994134176776196),(847,12987016787981636935697),(848,1724931989905801296),(849,3416124),(850,208914793013293),(851,9445746393866707402911),(852,3547445),(853,1769972931565568044),(859,15089778950056423038980),(861,11843079942089057009684),(868,3547417),(871,3350811),(873,292768064666533920),(874,3547421),(876,1585320401054195737),(878,463901001746030612),(879,3350817),(881,3252519),(886,1044945619904946245),(887,3547433),(890,1783483730447679532),(891,1878065922376876082),(892,1819512527466643500),(893,1842030525603495980),(894,481942339095797801),(896,1896080320886358066),(898,841892317249066117118262747156),(902,13208400242012188368934),(905,3137847),(908,905311496569036933),(909,7895909108658213396501),(910,3252551),(911,3416177),(914,3539004),(919,3547457),(920,3318087),(921,80273342496875),(923,756685010740740136),(924,109960961769604),(927,39549238965584192134406619435800870934),(928,864771401797632064),(929,131951194325124),(932,59152755425690987526808712696490737700),(935,3416405),(936,905316444572688532),(938,3514709),(942,210014305050686),(945,963850593599782998),(946,210021687746678),(950,13023797665795259408413),(953,1035908187637710950),(957,1035946124077498521),(959,28317776302989068784110057676141660974287203385348),(961,31132422651478839509983240),(963,3449191),(964,3481959),(968,684627416702812184),(971,508963387104223285),(973,27984928821),(974,3481969),(975,87971199107205),(976,115465993108322222099726383),(977,103366958043227526810714191),(978,1008886589873487968),(980,3137644),(981,8855450585157538005193),(982,62129319673894),(984,103064911087272209536065556),(987,210013029670967),(994,51177427936564980627961963804627206150),(1002,720660062951161872),(1003,60755606809606123773173824),(1009,35737819324464),(1015,436884901539864605),(1019,1013396238090027155),(1020,10939588632),(1025,196820165517382),(1026,292766964886405152),(1032,1603343596663513129),(1035,4169428067157797150761),(1042,508939747000229929),(1048,1387141124581662756),(1051,62129319755841),(1063,93696104730990772742447142),(1065,4058720581117842685983),(1069,292766964886274079),(1071,210014103674967),(1073,210013633912911),(1074,693275741697817789794676277265),(1075,1044945627757322376),(1079,11806208971938969395217),(1084,209464884813918),(1085,11879620740),(1086,7932964725840985636894),(1092,9445746393866841890961),(1098,208914457518133),(1103,574464933503090080909326614660),(1109,18777495598732707710884520403124232236),(1112,62126769479721),(1113,10469515325),(1122,215420307399721715249061290004),(1128,1819512527936544812),(1131,6752265019837868179496),(1135,123708548587577),(1136,257521149362949080337843781652),(1138,229254080684109),(1139,2190757758343300619496423199899668),(1140,1720439935150514223),(1142,118210990170247),(1147,5866771764703707406471),(1163,495453140528062511),(1164,29319919365771333220900886),(1166,12618104422856315822102),(1167,3579091737047298474004),(1168,70126184003803232857030790),(1170,3416421),(1171,34156213174255431224787012),(1172,1153045214564819104),(1173,3383639),(1176,292180447927025258976732454934),(1177,210013230915615),(1178,3416445),(1179,1715924790650994720),(1180,120410952949913),(1181,486442092378914848),(1182,436900846807654432),(1183,1787965339506745350),(1187,11437373174605322559519),(1188,8117414155484079988869),(1189,3383679),(1191,209464884707390),(1192,531476437237407773),(1197,508967238281003088),(1198,11363568183911840456729),(1199,1603343596999467076),(1201,13208400242012188368966),(1203,11437512780696078639145),(1204,2531613),(1206,869283249036984350),(1207,396349756114501652),(1210,1157531219388539030),(1211,1860051523867394098),(1212,3449141),(1213,463901001746087977),(1214,17181515945),(1215,1906764406487333341657515841363975),(1216,96717644530287598515855377),(1218,148568824826192081376132628492),(1219,77380144848956865694474416),(1222,5608269612852319682584),(1223,3514721),(1225,8486470657788112715910),(1226,1932097572764778528),(1229,3449173),(1230,24785488329527494355091468),(1232,53332152991764),(1234,195720653889604),(1236,3911083585281550499844),(1237,17181843657),(1238,187473980825653),(1239,262470492037476332793527459884),(1240,122060220211335),(1241,3246996282932208222237),(1242,11363487112520672714772),(1243,11806208974137992618001),(1244,12281438231),(1246,262470492037476332793191841836),(1248,7933005284632488460420),(1249,12282150975),(1250,127554691555352),(1251,118210990096519),(1252,3449175),(1254,968374535937269895),(1256,6198831172421740118044),(1258,3416373),(1259,1785000614852978297614542898905108),(1261,968384431541919879),(1262,711652310518341665),(1263,3579060207451256389661),(1264,48382270152733),(1265,12545173116194677620765),(1267,7895931627206777421888),(1268,67707262313781918763319326),(1270,1013428126947205273),(1271,3383655),(1273,53332152598548),(1275,3468267139824309649446),(1276,11806208974138999300121),(1277,9445818464106941382853),(1280,33551491928950896100589612),(1281,3121461),(1282,270246767524986900),(1283,252230719546564633),(1285,2531388),(1286,7416311777694326096017),(1287,1531277204183556121),(1290,2398346976349900914726),(1291,35737819324454),(1292,26598877040935039339249684),(1296,25502941291),(1297,96718234826099056733233193),(1298,3137879),(1299,115759001083088888255889478),(1303,10846928735012546469897),(1304,16175128769),(1305,436897547735760928),(1307,16107765869),(1308,28455084092),(1313,4353868502242261712928),(1314,10470203527),(1316,62129319673892),(1318,15100870713),(1319,3514711),(1322,1531272257320951837),(1323,3578920582118711279647),(1325,3375164),(1327,108205613039445111506534503),(1328,12617996333166656798775),(1329,131953610039350),(1331,160950945671164982053786877972),(1332,11363464596172608708628),(1334,1013410532143865992),(1336,436900846807515168),(1337,64985740238497216365363254),(1339,3984789484686924972064),(1340,58336611337101117607305271),(1342,120410952949910),(1343,9445602257235269116061),(1345,8265109703064537825376),(1346,232752374717886741312633569300),(1347,10470227989),(1348,1035949974515990728),(1350,396349756315967508),(1352,3113073),(1354,62128313221140),(1355,1720439935351873598),(1360,8264843959344669401113),(1361,574473699359156085214063673476),(1362,396352505095036948),(1363,864783493337776153),(1364,11363446580123690835993),(1365,8892402627796626964589),(1367,436884902009806879),(1369,48382874132505),(1370,3547447),(1372,423386749323100180),(1374,945844527621523348414551400497),(1376,1387138925356941337),(1377,59379534151700),(1378,58337681405932862709162129),(1379,3375212),(1380,945817323322278858333910212652),(1382,1080991469421576390),(1384,123314603042287727034376258),(1387,105565330546713),(1390,900799097895395409),(1392,864776896871931929),(1395,824253300681728153),(1401,4169459615997909925924),(1404,25502294076),(1405,9445818456959444656288),(1406,963862685744357416),(1409,84122572750881),(1410,87421443252359),(1411,732894659248524227467590967313),(1416,864776894657568821),(1417,122060220588185),(1423,7416352313389977116820),(1424,905320293467455641),(1425,3984789484686924832793),(1426,104465886863513),(1430,115154169283418501283086356),(1431,2793532),(1432,118210789040281),(1440,35667481138245358936784944),(1442,126034501659950163855482900),(1446,23958749244),(1447,69122249362666984037601406715074740231),(1448,292764215905878045),(1449,13356163207),(1450,633893310382804291448137588897),(1451,123709756727494),(1453,4353854988144777281556),(1456,48384015040532),(1458,725166955476254736),(1460,468428241343193129),(1462,48384350543903),(1463,210012559826975),(1467,15571099841),(1468,70126183859670450447646854),(1469,45085144612884),(1470,77378373722804218773110941),(1471,3449189),(1474,9445746393866908729503),(1477,9445818456958974943392),(1480,1603389776219398180),(1482,1080943079768596521),(1483,47833118138397),(1485,11806208974138462437407),(1486,3247018815224801386518),(1487,11363487114170879877149),(1489,102770058257942641249787924),(1490,1080973871395774505),(1492,831929559901757939104627564577),(1494,27985322044),(1497,886400735277397600360252645383),(1501,262472003526792244406432153644),(1504,108203214755541699262603271),(1507,102762605773346755779280900),(1508,1603340847951962180),(1509,210014640627806),(1511,115465402812503065958670368),(1513,108312969494662),(1514,13171245515396144726036),(1516,968378385771577503),(1517,14610325754071686414352),(1518,515044718975996963971539378321),(1519,5571313074861752459295),(1520,8043748802220925706402),(1521,14905446628855839596585),(1526,93696104730988573517619222),(1528,123709488029855),(1529,227055459901495),(1530,210013029646387),(1531,4169432588900238893109),(1536,1711554782424662098),(1539,14942340134597927993410),(1540,14610298741271156064322),(1542,8228216242957416915008),(1545,1080983771162443888),(1546,92363339276341),(1549,1044947826981871749),(1551,118211393167519),(1553,1044945627757215876),(1556,1044949476451098822),(1557,3579091737048640651284),(1559,923348437818286213),(1562,4353927050687087837216),(1565,1531272257320755225),(1566,7261909810680282510471119617310798),(1568,25501802525),(1572,208914457567285),(1574,16174883009),(1575,12986944728737593425937),(1576,9445746393866841956512),(1577,9445746389468392456351),(1579,25703620668),(1581,557139212270719285252192338054),(1584,123709487833241),(1587,292183169190859650092543246358),(1590,3579091737046694494237),(1591,19647332235247982129446937),(1594,87971199090823),(1596,118210453495967),(1597,725165861937610782),(1598,6198813158030546354216),(1599,130857454854241),(1600,100617059295385),(1601,210013029851198),(1602,1585320401456857113),(1603,27984830493),(1606,108312164221061),(1608,1085491220154228896),(1611,72845344589573134576918664),(1612,11363464596172608782365),(1613,905316444102901908),(1614,968374535467376775),(1615,2924853),(1616,14430101654),(1622,1029997546822997900654601773073),(1623,2393485284176568275008928950255638),(1627,1080991469421535430),(1629,84122706968609),(1630,25501802541),(1633,15385116036111368904757),(1634,14899929223),(1635,463901551636160559),(1636,1040449724912943272),(1638,1153045214430625887),(1640,11363487116369903132692),(1641,8191322731717166416004),(1642,48362788857869380527128708),(1643,1008926177124515936),(1645,8560226109437932544153),(1646,761170466546966615),(1649,16175079593),(1650,15680241429891399680048),(1651,508937547775549469),(1652,93393873465262491872837670),(1653,554644893711896367760910327830),(1655,53330676457497),(1656,186930197839892),(1657,96717644530288698296041501),(1660,100616656593031),(1661,702645111263600673),(1663,905324141154082951),(1664,96716463925153882997776413),(1665,123155503587415),(1667,123158724812887),(1668,122060220588179),(1669,210021687107687),(1671,119687567288493311217205314),(1672,756690509506084885),(1673,12617969311018800898073),(1676,77380144799410671112659097),(1677,123708548587689),(1678,1035913683047718933),(1679,87971199082632),(1680,531486885349670953),(1687,869283249036984348),(1691,1035947774888738918),(1693,13208620922792378695783),(1694,869283245211238428),(1695,981897982156013608),(1696,1080956828496298008),(1700,123155503644693),(1701,131951596797973),(1703,8264848494286016135264),(1704,1085469776657326242),(1706,1013398437381013534),(1707,7084256873568604831808),(1708,1013398437112578076),(1709,7932829615108083712095),(1710,860288145685758111),(1711,720662262310944915),(1714,8560302670631463428232),(1716,111225344837137533896097839),(1718,1842008533156143110),(1720,3579064714899979993119),(1722,131954817966121),(1726,52290137339437320069726266),(1727,756683909819277361),(1728,8301904128514037399709),(1729,77378373722800370482389145),(1730,1013410532143866004),(1734,92362802389045),(1736,1013396238090027156),(1737,8892375592454497812616),(1740,1080990367829262441),(1742,8892199938872273248409),(1743,107598567396308043606433843),(1744,227056735281246),(1746,15237519568272804732990),(1749,702640713217089569),(1750,900803494868099159),(1751,819747495520755752),(1755,84628386293605060221018134),(1758,8486484173537817460935),(1759,13023797663594625310725),(1762,262472003526792244406902038574),(1763,53330676457503),(1764,77379554359468629844836509),(1767,292173496603566979559526236182),(1772,14430027871)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569932 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x332463f860f0419 0xd5401f805f000a 0x19f2002c5df004e 0xe745278bbb0f9a) (w 0xafc19585070756 0x32dc050860f085a 0xcb41aa841b0e7e 0x13742ef801506ee)) (q (w 0x146c01381010cd6 0x18a4467819b004a 0x51c012851b09ba 0x189a01fc0051192) (w 0xe8c0128027039e 0x96c481405f802a 0xfe02f803e8143 0x33242548ce31599))) (q (q (w 0x9c1aa803f0876 0x6d201fc0050bbe 0x1eac2c640a3965a 0xfa080c185017e) (w 0x281a002c005061e 0x540138377065a 0x12a4162403f804a 0x79434580f28217)) (q (w 0x9467788c681e7 0x542099c005002a 0x17f444580dd043e 0x9c00a837700c6) (w 0x31fa09ac005004a 0x4d42f08a310216 0x6140bc410b8266 0x1ba458387e51112)))) (q (q (q (w 0x35d451b821f168a 0x1a3404a86291116 0xddc478882700c6 0x140128027002a) (w 0x4ce012801501ba 0xddc463832d049d 0x5401280270bb6 0x18bc47c4135800a)) (q (w 0xf1c1d1837701ba 0x940138135118e 0x4ce0998015000a 0x4ca03fc3a300fd) (w 0x14477803f0216 0x19cc50182a8807f 0x5407f803e8217 0x9400288f1004e))) (q (q (w 0x3541d6810a8267 0x940308026826b 0x231a012c03f000a 0x94445805f012a) (w 0x1d0a002c133000a 0x2a4447c40258fee 0x23e40cb87c7126a 0x9e29a800511e6)) (q (w 0x20343f5838105b5 0x263201fc0850106 0x99426e895d01f6 0x10845a984a309e6) (w 0x38401f845d08b6 0x25f42bd857d002a 0x65c46688bb02ae 0x1cbc354894b1336))))) (q (q (q (q (w 0x2a443e087b50f76 0x9c68d85eb04b2 0x13a02fc0050a6a 0x4c42aa8743094e) (w 0xdb44288127025a 0x544a883bb079a 0x244446088d30cc2 0x17ac29a800500be)) (q (w 0x65a027c0271a36 0x20b4459805f98ae 0x1402788331042 0x13e0138d1b0a6a) (w 0x20840cb83ad18ad 0x1400a84cb119a 0x13c01385351a36 0x24d41d3867480c3))) (q (q (w 0x234c41987b70f8e 0x9c68d804f00c2 0x15ec66d40278a6a 0x35044be81f900ae) (w 0x13e47c85eb1026 0x7bc42885590141 0x541d1838101ba 0x14d403188d3009e)) (q (w 0x18662b804f804e 0x1fac22d806d04c9 0x155416d803f1a6e 0x212c39785590ab6) (w 0x17f457c8b230f82 0x141c08061032e 0x17ac02780270a6a 0x544be857d0af6)))) (q (q (q (w 0x11c160823e80c3 0x1402f88f2812b 0x15c66d40a18a6a 0x17c4064127810a) (w 0x25f42bd857d024e 0x1405085eb00c2 0x8bc02780270a6a 0x22d46c088c680c3)) (q (w 0x1c3404a82d48143 0x174c35288951006 0x24d43c380150bfa 0x18440cb87c70f92) (w 0x346c46688cf0cc2 0x96400280610142 0x13c01382150a6a 0x13c29a838e812b))) (q (q (w 0x28668d8005119a 0x28400a83a3046d 0x25604a804f0a6a 0x262050c7970029) (w 0x4b6346812783fe 0x23cc0138061118e 0x9e0278095000a 0xb5c1458447130d)) (q (w 0x134461482b30892 0x9e6718026809f 0x1447988f519b9 0x2342030cce311f2) (w 0x5bc31c87310542 0x2dfc3ce8c3d0eba 0x1eec3de84931296 0x1984548895b0f6a)))))) (q (q (q (q (q (w 0x17f430885ef0b1e 0x231c47c80958ba6 0x23cc47a868d0d12 0x23d404a4133800a) (w 0x51e00288f311f2 0x118c236849d16a9 0x231c2878a890132 0x23cc01388f9028e)) (q (w 0x18409988ef000a 0x118c25f8066828f 0x51c2f3850f1512 0x1403088ef0266) (w 0x81404c4061804e 0x108449340678d1a 0x21466d84590956 0x14050880c8267))) (q (q (w 0x1ed41a1836a8143 0xe8c3d68af90456 0x203405087ff002a 0x10b409940a1800a) (w 0x163c2fe85d3106e 0x4ce03085eb0c22 0x17ac04bc1f9012d 0x3ec4904147810a)) (q (w 0x3b42ca80371176 0x105468f8a4501de 0x2142f580050ea2 0x212c1808b9a81db) (w 0x6cc10181ed0fd6 0x1f043978ab501da 0x541d181470cea 0x18400280a10266)))) (q (q (q (w 0x65441f40a18c52 0x3b60d981ed0302 0x3b43a8847510cd 0x27bc4a581970eba) (w 0x19d43e087b50daa 0x233441080e1075a 0x17ac68d8085000a 0x17ac0428629012e)) (q (w 0x200404bc01500c2 0x2860308d1b0142 0x9ca076cce311a5 0x544f182191626) (w 0x1f043dd86a91336 0x2e5c21086751206 0x20cc428845d074e 0x140fc81ed0b06))) (q (q (w 0x338c4be80850bd6 0x2de401a8cd28267 0x17ac00280fb13b6 0x51e0428d1f0ea2) (w 0x2ad444f89471181 0x20cc3e780150e32 0x2142f58b97075e 0x4cc0a38903082a)) (q (w 0x51e671802700c2 0xc7c0ad803516f1 0x10540a38851023a 0x338c04281330ea2) (w 0x1842f58027000a 0x4cc67188128267 0x271468d80a101da 0x2fda050c0610bd6))))) (q (q (q (q (w 0x1172076c58f0ba6 0x1fac269813399e2 0x1bb431b403f807e 0x184441b85d312be) (w 0x26b43dd8b7f007e 0x17f457c82db0412 0xe8c394879901ba 0x134c0418132807f)) (q (w 0xfdc4dc814a8267 0x4cc3f881d500ba 0x23043e086a90f8a 0x42c10489ad0ce6) (w 0x23ac1d180dd0bd6 0x146c481405d9226 0xdb40778131029e 0xfdc1dd83c714c6))) (q (q (w 0x112a099c9f910a2 0x20c609845d005e 0x1fc42c380bf09a6 0x6cc0e581d51066) (w 0x1984324805d0266 0x1b0406e891110a2 0xe8c39489f90f8e 0x1a8c00285eb007e)) (q (w 0x1840138ce30746 0x1c7c3c2402f8142 0x143c2168963007f 0x18442e9802d1192) (w 0x233433088cf11a6 0xbc6718d1b000a 0xbe00a8061004e 0x299a02ec3c71b9d)))) (q (q (q (w 0x5205fc32d078e 0xd1457c41338702 0x1e14492893502de 0x54287842d1006) (w 0x17f42e9802d1192 0x234c4678005119a 0xbc0998ce31a36 0x9e01380610142)) (q (w 0x126a017c38912d9 0x16ba099c861181a 0x51e330892b1296 0x51c3da874d1801) (w 0x14fc28c802d09ba 0x233c00288cd1192 0x32146df818a828f 0x53e078839d0756))) (q (q (w 0x1f84075830904ad 0x53c47681b303ae 0x233c1aa8377034e 0x69405b40eb9186) (w 0x1354190836d0a26 0x1f8441f887d0106 0x22bc0d981d70382 0x53e26f89bc816f)) (q (w 0x186c30e8609073a 0x24ec49e8a711856 0x37407580b7186a 0x233433088c3119e) (w 0xeec0d98a42816f 0x3ae092836d082a 0xf3c4de84df1985 0x186c30e86090ed6))))))) (q (q (q (q (q (q (w 0x24ec2b78a43127a 0x5462c78661186a 0x1d4468f80350e81 0x9cc0a881b313b6) (w 0x200404280eb115e 0x230c46785eb016e 0x5400288cd0cc2 0x9c4658049028e)) (q (w 0x1ed425883588093 0x17f42e98a9112b6 0x2de2c786610c22 0x2004289813510f9) (w 0xe3459084e102da 0xcbc1ce8d5112ee 0x30f433d8a01070e 0x3024230871d0d9e))) (q (q (w 0x169421182190446 0x1eec4f78b7f1792 0x218433887c10f6a 0x14d400a858f0cc2) (w 0x2dc46985470a72 0x230c0a384f70a86 0x232c00288cd119e 0x7440b640eb804e)) (q (w 0x25dc51987e109c2 0x1ed425584d5071a 0x354433a864b0f82 0x28041c3832f073a) (w 0x1984430860f0cf6 0x14e423086cf0a8e 0x4d646785431186 0x26bc457887d06d9)))) (q (q (q (w 0x1f2c33f81518776 0x1c7409a8c3d0f12 0x17ec30486071812 0x163c33085eb01d6) (w 0x234c2a38539002a 0x51c27b8543016e 0x1446688cf1186 0x542075c0271196)) (q (w 0x20020a8c8c3119e 0x208406680dd163e 0x1aa43a789e309ea 0x54433f87cf0f8e) (w 0x181c2cd859d026a 0x19842f585fb0c12 0x5400288cd0b1e 0x20fc29c8543028e))) (q (q (w 0xd9443e41358a8e 0x13ea0abc51301de 0x22bc43e86fb053e 0x16c40ab832d065e) (w 0x233c430867f0c3a 0x20fc00288cd0cc2 0xcb4274870082af 0x88c1ec85a912de)) (q (w 0x54414382850756 0x301c230872302ae 0x163c33088c3119e 0x51c00a8005119a) (w 0x151c29c85430a6a 0x1ed44a587c1156a 0x54633887bb16fe 0x374289811f1001))))) (q (q (q (q (w 0x266c0a8842309ea 0x3ac09a86710f76 0x151c41f80b711a6 0x233402485350a86) (w 0x5446188cf000a 0x9c465814709ee 0x144c08f883e8093 0x8a2075c5350a8e)) (q (w 0x67c5928b790572 0x3242898133082a 0x24e408f8c1f11da 0x3262f58085000a) (w 0xd4255842b0359 0x2144578b790a02 0x25446ab88208267 0x6cc099836d0776))) (q (q (w 0x19844e38c9b082a 0x17ac0758005119a 0x308c083845881d7 0x3ac091850d024a) (w 0x542f580050a22 0x51c064883f010a 0x12ac28040eb9196 0x2f4c01a81ad05a6)) (q (w 0x4644578b790e82 0x3ac2898cc51626 0x21434780c9107e 0x12428f880112fa) (w 0x232c2f58005028e 0x168c3f64035804e 0xe7425a821902ea 0x3c44ad813d0756)))) (q (q (q (w 0x3742f5851f0bfa 0x18441aa841b06ee 0x1262c785d30c2a 0xb41c78dd911f5) (w 0x200c2168049120e 0xd403185d3004e 0x12601a8063007e 0x1a7c10c85a30fd5)) (q (w 0x1efc354898f069e 0x241428f8a910f82 0x1419683770092 0xd403185eb004e) (w 0x31e4425404981ba 0x32600288bb11fa 0x324075c863016d 0x10644a5898f0db2))) (q (q (w 0x2b0c56385f50f7e 0x18c2fe80db1522 0x200a064c51f01ba 0xfe287842d007e) (w 0x23ec3d481970a6a 0x241c2e985fd005a 0x1402480c9120a 0x5401a8063004e)) (q (w 0x3ec09289748093 0x212c01488ba8193 0x324139821902de 0x313400280850c3e) (w 0x17f433887bb16fe 0x3aa014c5eb12fa 0x326109880d101e 0xa447f80eb11f9)))))) (q (q (q (q (q (w 0x252c10980050192 0x18c2fe86710f6a 0x2f2c318802c8053 0x14fc28c885f08de) (w 0x252c4c780290cc6 0x17f433887b50f7e 0xa6024803500c6 0x9fc172822b0561)) (q (w 0xb604285eb1642 0xb944f78d3b0501 0x8640b78af30eee 0x174c2fe8085005a) (w 0x241440586610c22 0x12401485eb000a 0xa6013803500c6 0xb626e851909d9))) (q (q (w 0xd600285ed0cdd 0x162426285531a7d 0x52024cc510b1a 0x1e1440140c9990e) (w 0x2d5c00a842d190e 0x92c44b80051122 0x1d3c28d8c3a820f 0x1d7466a87c70ff6)) (q (w 0x6ac0d483bb0096 0x92c44b80051122 0xc00584dd1036 0x1fec68881368017) (w 0xc400580ef0236 0x4da005c4dd1036 0x1fea025c4dd01ae 0x316c077804b00ce)))) (q (q (q (w 0x14a4083888d0016 0x134c69f881b0fb6 0x16242c58485030a 0x225c00288910062) (w 0x222c0f98c530496 0x32440d400b8d1a 0x13140cb80410f8e 0x2c29a85551a7e)) (q (w 0x92c44b80051122 0x1a3444581f318a6 0x61402480348017 0x1f1c643881b03fe) (w 0x1a340028891032e 0x12600a824b112e 0x225c002803f1121 0x155c024403f8496))) (q (q (w 0x206a01fc03f0a6a 0x1a3400a8c87024e 0x22342a881970f8e 0x225c0058839007e) (w 0x2e00288910496 0x339201fc6a1032d 0x19c426f87bd15a2 0x137c27740499586)) (q (w 0xfc3e38ad10e9e 0x1243018c07032e 0x1be435586ff0606 0x221c3088cc70df6) (w 0x1444883eb1126 0x3c41ce83ab01ba 0x223c018824b112e 0xe5456240498016))))) (q (q (q (q (w 0xe5c024888307c2 0x1f6c42a803101e2 0x75c40d8839002a 0x2c44781cd0382) (w 0x12e0d982408093 0x39c13081531115 0x12c0d9845102ba 0x225c00a89e11036)) (q (w 0x1243fd80310496 0x19a45ad888c8193 0x984066888313b6 0x347c0b180ef11ae) (w 0x15a4445808104d2 0x92c44b80051122 0x41e0d9800b111e 0x1f6c0838547007d))) (q (q (w 0x12c0648839038a 0x1fec00a89e11036 0x1444880310092 0x2c447824b112e) (w 0x224c44380b68093 0x14fc2a180051122 0x22443308611186a 0x223c1258897000a)) (q (w 0x3aa024c0490016 0x2de27b804b8692 0x2c4478893110e 0x92c44b80051122) (w 0x32428c888c8193 0x2e024800b111e 0x126212822511c1 0x326256853d0ad5)))) (q (q (q (w 0x2aaa055c4370155 0x1444840eb8c1e 0xe8c0e7834c820f 0x334018800b110a) (w 0x41a08dc015065a 0x31a091c8970c22 0x1a463e8737141a 0x1f6c03984cf0126)) (q (w 0x6cc0e981db1036 0x47c0058885000a 0xeec5928dae80d3 0x33bc3fd80690da6) (w 0xc46e383a31072 0x1a600a800b110a 0x224444988870095 0x1a444b84f7000a))) (q (q (w 0x1ce617888a80d3 0x994039845102b9 0x6cc231800511ee 0x74c40d81c71072) (w 0x2c44281db0fb6 0xa6c49f407380d2 0x319c4418d0f065a 0xc444380ef023a)) (q (w 0x146426e86671126 0x4ce14d8210824f 0x20e44e8812702b9 0xe8c4f08a8d1ae2) (w 0x2c4428031002a 0x1464002889108ee 0xa3c0398069111a 0x1a444685190016)))))))) (q (q (q (q (q (q (q (w 0x49e552801480e7 0x223428c8073019a 0x2c442803100d2 0x2214018812680d3) (w 0x1ce28c80cd0016 0x49e49c80ab1a7d 0x1408d877b1105 0x1fea039c073111a)) (q (w 0x2c44280730176 0x1fec28f8aa680e7 0x5208dc00b024e 0x20e400588851b8e) (w 0x46e034888b0236 0x78410e81db0fa9 0x1fec44988870322 0x206c005888519de))) (q (q (w 0x20e4018851913c2 0x14d4005888504f6 0x46c4468073002a 0x150413d8014824f) (w 0x4d600588851072 0x7643fd81590e6d 0x2c44281db0fb6 0xe440584137826a)) (q (w 0x4dc03a808f1292 0x159404f80330576 0x46c4468127026a 0x74c40d81b300e6) (w 0x7643fd81db0fb6 0x220a019c00b110a 0x221442a8ae702fe 0xb2058c5190016)))) (q (q (q (w 0xad401d8421165e 0x23c0c483970162 0x206c0bb87db00ea 0x1cda01dc88d026a) (w 0x11440d4809b0196 0x76c3ed81b30076 0x34fc0bb81d90ff6 0x2c44281d31036)) (q (w 0x1a4019888d026a 0xce093811b00e6 0x2b42b788e50ed5 0x224c443851915fa) (w 0x2c44280051122 0xcc44681350322 0x1b540c140338236 0x133c05c403b8e4a))) (q (q (w 0x1ce1968c9880d3 0xdbc02a827704a9 0x264031407582c2 0x279c002868d11fa) (w 0x258a047c8fb07d6 0x17e02f861109f2 0x1eaa04dcc9f1551 0x137461d40ad8976)) (q (w 0x28bc5d940b18a36 0x1bd45e086e30296 0xd3428487c50cae 0x42c62487c10d52) (w 0x3742fe83fd05de 0x1ca452482230b1e 0x174c5d687850d82 0x88c52440b98746))))) (q (q (q (q (w 0x24dc62040cb8756 0x27543a78ba28237 0x2fe1b980be824f 0x1d2209ac235142d) (w 0x2dfc1fa8a971062 0x192443183bb0d52 0x1f1c59287c10f76 0x1a8c40486750e52)) (q (w 0x224677858f0baa 0x211c1d18c1511b2 0x4d445b86611b8e 0x1447e4089911a) (w 0x159404740898112 0x4e4050408f9192 0xfac1678014826f 0x52e31288ee828f))) (q (q (w 0x223404781471206 0x17bc52f408f826e 0x1d7209bc6610c22 0x10c502414798ae) (w 0x10e1b9832d0746 0x23c47d8139002a 0x120c21541519192 0x13ec646831502af)) (q (w 0x371c423811d1902 0x248421080ed1206 0x17ac042801519f2 0x1447e886d11de) (w 0x22dc464808f11f6 0x30c481415182a2 0x56602589028187 0x23f446c88ff0cda)))) (q (q (q (w 0x54404788fb000a 0x23ec044801482a3 0x1392044c151011e 0x23fc0254151846a) (w 0x5a600288fd11b2 0x2324061808f11f6 0x30c46440898112 0x30e1758d68811f)) (q (w 0x5b629f86111869 0x223a0b7c6610a3a 0xf3425b41758066 0x11c11f4177875e) (w 0x2d5c23582bc808f 0x127a0bcc00508da 0x1cda0bfc6111a16 0x5740fc81190e32))) (q (q (w 0x7e44ed81f918fa 0x14bc666418582ea 0x3741d1804f03de 0x1400a85e50d12) (w 0x22140c287fb0062 0xcc44784d10016 0x15640f38c90830b 0xcc44781851072)) (q (w 0x225c2e981068067 0x224c04a8106830b 0x2214019889709ee 0x13a019c88b0016) (w 0x41e00286890bca 0x9ac6d283ed1471 0x17f44d285810eee 0xb540408d7e8313)))))) (q (q (q (q (q (w 0x10b427c842108aa 0x17f441b8189030a 0x34fc25d8107112e 0x2c44280051122) (w 0x223428d87fb1116 0xd2433e41078066 0x1a2409188970317 0x13142c3858d0a6a)) (q (w 0x1444886670a5e 0x146c3fd81f91116 0xb52091c033111a 0x108c1d2839b1156) (w 0x62402f861309f2 0x6142fe85ef106e 0x22144438893112e 0x1444886670016))) (q (q (w 0x41c2908033111a 0x1a2468c405f8246 0x48c083852d00be 0x223428d888b0ff6) (w 0x35b4561405f8066 0x153c0cd843108c2 0x221c44988370a92 0x2214002889109ba)) (q (w 0x225c2fe805f0016 0xcc446888b0c4a 0x199c308818a820f 0x1444881070247) (w 0x189444b8033111a 0x47409b41079116 0x18546e281468313 0x20e40c488831b5e)))) (q (q (q (w 0x17bc091819b0aa2 0x225c0c281070ff6 0x163c02f888b0c4a 0x140058891110a) (w 0x223426e88871126 0x222a019c1750066 0x115202fc1750c4a 0x222c04084d30472)) (q (w 0x26943ed87fb0842 0x266c5bf84910162 0x19e43e087bb0e5e 0x2244442817502d6) (w 0x225c2fe80050016 0xcc40d803100be 0xc444980948063 0x2c44280051122))) (q (q (w 0x23ca005c05f112e 0xddc030888b02ca 0x252c3ae4031800a 0x3744eb40338dce) (w 0x186141800a80bf 0x68a058c7f910e9 0x12c479410795ba 0x1802091c8f5000a)) (q (w 0xb9c3ef41478402 0x6da0b2c8b9107a 0x54a0b5c5d7046a 0x1bc005415383d6) (w 0x36746c1803480df 0x140588827116a 0x26441641758272 0x1d0c08b87f6830b))))) (q (q (q (q (w 0x22ea0c4c71919fe 0x22c0c281890132 0x5d60028175189a 0x20ac6ce80991215) (w 0x34bc0ba89051172 0x5d609c80050162 0x14fc1868107007d 0x22c47988b50c52)) (q (w 0x146409c80050162 0x62641381f702ea 0x45c495876902c9 0xadc0408743123a) (w 0x5740b18c7501de 0x198c29f8697019a 0x159400281850e32 0x6240458c4d0a32))) (q (q (w 0x199c0b6416582ea 0x6cc0fb882d02db 0x5d428c808b02ca 0x14640b64165800a) (w 0x7dc697882d1066 0xba43e9416d8366 0x1a5c01f80cd096a 0x207c41985190a7e)) (q (w 0x5b4346882d1056 0xfe00281650d16 0x1faa0bac53f071d 0x62600284b505d2) (w 0x14143408045021d 0x11bc3b4892b1296 0x22ec1c9821d0312 0x34c0718175121a)))) (q (q (q (w 0x198c29f8697019a 0x137400281390426 0x1a2c0b680150a32 0x116045800502ca) (w 0xa42a88d210015 0x242c33388f113d2 0xfc02289051172 0xfac0b2868d0d16)) (q (w 0x13e4401403f800a 0x13741d68b61032e 0x1ed44a589ef01c2 0x11601f80151882) (w 0x237c087c8250015 0x11448288f3012e 0xfc1d6800507d6 0x87c5ea4045802a))) (q (q (w 0x11404540979022 0x1efc57c808a808b 0x11428c8a550eaa 0x137400a803f075a) (w 0x57438c815a807f 0x23cc42580cd1a3a 0x8745b686970366 0x84c3148175121a)) (q (w 0xfc00280150272 0x23c2022c08b0a32 0x1141f580270052 0x353c0ad815c82cb) (w 0x3cc47881530e32 0x20ac09c80050162 0x11453c884901e7 0x5946c689b3018a))))))) (q (q (q (q (q (q (w 0x5401f832d09ba 0x626045806702db 0x1c640a9815b0049 0x624425882d11e6) (w 0x26cc0b6808b0c52 0x29e40b28d8d018a 0xfc19684dd000a 0x4f2012c045002a)) (q (w 0x17f410f80b309d6 0x28446f85d10016 0x243448288f316ee 0xfc00a80050272) (w 0x2ce012808b008a 0x54427e83bb0645 0x1a3405085d10016 0xbc196813916ee))) (q (q (w 0x940458611008a 0x316059803f002a 0x13f44248c8701e5 0xa400585d702d6) (w 0xcb41f580c51a0e 0x54022803f005e 0x9404580b30c22 0x9c0148d06805f)) (q (w 0xfc012802f1b1a 0x23c2012c01507d6 0xbe01380290246 0x5410983eb1b1a) (w 0xfe04580250272 0x4e410983eb005d 0x20b2017c08b004a 0x2d02022c24719ce)))) (q (q (q (w 0x26c40838ba50a6a 0x31c3cf8739028e 0x21140f5811f0c3e 0x366430882350a06) (w 0x1400a88f111e6 0x1994005808b0c52 0x1d0c08c8d5e8167 0x1140fb871913b6)) (q (w 0x54017800b0166 0x18a40128089000a 0x347a017c03f0116 0x3102022c119089e) (w 0xeb403989790f76 0x1141308719030a 0x1a34050803513b6 0xfc017820516ee))) (q (q (w 0x22400a80050272 0xbe0458629004a 0x19c01ac04b1171 0x4e410980fb1176) (w 0x18a401785f5000a 0xfe01280890116 0x2734063879f04c1 0x1401f88b5024a)) (q (w 0xbc04580250112 0x41c2a3811a807f 0x544788827108a 0x1dea022c08b0c52) (w 0x11400283eb0052 0x8140fb81eb0402 0x94044803f0366 0xa401a88ba8053))))) (q (q (q (q (w 0xbc2fa803f040a 0x1409c82130116 0x4640634025804a 0x29340874029800a) (w 0x9fc005402f8142 0x21240df880a806b 0x494098803f93ba 0x74c0e38814808b)) (q (w 0x33ec550880a80cf 0x1f440ec87e880e7 0x7540ed880a8117 0x179413189fa8143) (w 0xa4c21584630d12 0x134420e84f7037a 0x116a059c4290e86 0x9942c68325015e))) (q (q (w 0x122c03180270ca2 0x13442f284630912 0x1434484290856 0xa3413087430166) (w 0x1e92013c41d0526 0x1405880270176 0x1074130806310c2 0x2be2f4800a804f)) (q (w 0x22a056c4d10159 0x19944b3408b8142 0x1b60f1806c8143 0xc32059c373173d) (w 0x198c47440bb83f6 0x31e3318266818b 0x30a079c37f1445 0x187448b40c38bae)))) (q (q (q (w 0x43e1ba825e820f 0x172078c51f01e1 0x38c024405d86e6 0x4661d1862e8093) (w 0x36200dc5d50035 0x174c09b40d986ea 0x48e1c182a48237 0xcea09bc51f0275)) (q (w 0x31043df84dd0a32 0x4f62f3800a8277 0x2a0a3c3130015 0xc1c0054151862a) (w 0x59618e800a82a7 0x2a0b5c5eb0015 0xc2c005416d8642 0x20e041800a830b))) (q (q (w 0x2a042c0850015 0x1ac005407980f2 0x626122800a80d7 0x2a03ec07d0015) (w 0x9f4005418b8492 0x2e140800a8323 0x17b20cac25904a9 0x19842a6419b84b2)) (q (w 0x68e3e08670833b 0x69e057808308ad 0x6a604280af08b1 0x1ce20d5c13d06cd) (w 0x2c4013841f0352 0x9e3a18139000a 0x14645a7825d01c9 0x1aa44cd864909ba)))))) (q (q (q (q (q (w 0x1ca43e3876316d2 0x17542c787c10f76 0x19d43518a73043e 0x104c1d1837f026a) (w 0x9c01287410e66 0x1405887730cc2 0x19bc34487a50272 0x1ce2013c0150e86)) (q (w 0x9e3a180270bca 0x1d0467786250f49 0x1d0c130873900c6 0x54013c0270f22) (w 0x1a60b680688163 0x1b2c0b8845f178d 0x6060803d0002 0xa1c2b684af0119))) (q (q (w 0x11fc4d480011812 0x1c2c3aa8a0f14aa 0x1a4434c86270d6a 0x1b040aa803d0226) (w 0x30406e876d024e 0x60c4b486268003 0x55401e80010226 0x30406e81270d82)) (q (w 0x261432e899c8003 0x6600e801f0032 0x1b444cd89790e09 0x55400c80010302) (w 0x606e81270d82 0x200cc063119d 0x3e41bb81cd075a 0x252c3ba8bce8003)))) (q (q (q (w 0x1afc36483a9135e 0x36dc02f89310846 0xcb433280011432 0x760e680d706ee) (w 0x13bc32e865911cd 0x233200fc21f0f62 0xf6002880d004a 0x17e0a881850539)) (q (w 0x116a046c3a319a1 0x2c2057c085015e 0x26009800f0012 0x24a45c58afb02f2) (w 0x484058400f8d12 0x2c2009cd1f02c2 0x5840ae8c9d01ce 0x192a060c79f024a))) (q (q (w 0x2d4c15e405f80be 0x328400281250a2a 0xb7c0ca40d7824a 0x57c4e38d4e81f3) (w 0x49e68188fa8227 0xab205cc8b10171 0xe0c00289050bae 0x54606e88cb00c6)) (q (w 0x1e343c28ab501ed 0xe74287842d1006 0x42c06580490a6a 0xddc196838f020e) (w 0x163c2fe80dd0cc2 0x139c4d240498ba6 0x3de2c789250dee 0x1d743d083d1008d))))) (q (q (q (q (w 0x1e643e385b90b76 0x11e33086110f0a 0x24945d68d9f01ed 0x17f433080cb008e) (w 0x31e442485d30b1e 0x23740a880491172 0x4e468188fb120e 0x1448288cb00c6)) (q (w 0x5fc4bb4049802a 0x32e33089ef1296 0xda429a822b04f1 0x18444f7894b032e) (w 0x124012880a81ef 0x2f846c940499196 0x19d2083c87119ae 0x24d402480150746))) (q (q (w 0xdc581410b8e22 0x23ec424892102ee 0x49408e8121113e 0x541d1800510e2) (w 0xeec36940378092 0xdc0b0836d0366 0x19bc0b588f082a3 0x1241f586290d1e)) (q (w 0x5c6592884882ab 0xd7411582e50015 0xf1c19687e30216 0x242c09e80490cc2) (w 0x14482801502aa 0x42c0a888b88217 0x4f447880150746 0x42e02481551216)))) (q (q (q (w 0xb6443380590329 0xdc1b6815f06de 0xde478810b000a 0x22c448585e511e1) (w 0x540858049006e 0x22e41ff8014806f 0x2414024810b006e 0x2dec6be4037800a)) (q (w 0x2124197833d15ce 0x13742a8854912ee 0x1a0429a8b1311f6 0x21c446e894b0cfe) (w 0x14482858f0cc2 0x1241b988b90746 0x1241d1803714b6 0xeec1e681708217))) (q (q (w 0x1241b988b90216 0x202a01bc015006e 0x1241e3803718de 0x1241d18015065a) (w 0x2754046410b802a 0x50c0a48bed0e22 0x199401b880b0216 0x42e00a8049078e)) (q (w 0x241c46e80b91215 0xdc40580490702 0x50e0028905002a 0x13541358b9108b9) (w 0x5cc1a987e90e12 0x1241c0821f0baa 0xdc405801501ba 0x62401c81568293))))))))) (q (q (q (q (q (q (q (q (w 0x20120a8c00b00c2 0x33a20aac3a305ca 0x86422c8353085a 0x2c03081510456) (w 0x163c33083a302aa 0x18410c809c82ab 0x202c06e83810c8a 0x1241d18149006e)) (q (w 0x167435d4157802a 0x5441728a7707fa 0x19bc0aa815708ba 0x1241d183810292) (w 0x5406e8005120a 0x50c2f280371016 0x1220a1c10b1172 0x242c00289050236))) (q (q (w 0x22e40248143008a 0x5240b6411b8216 0x179408383a3192e 0x29f400289050236) (w 0xfc0458073008a 0x42c45c81430366 0x49c00a80370092 0x32ba01fc8f1006e)) (q (w 0xcb41e380bf027e 0x1440268514808b 0x1f8c00a404d807e 0x2043f482fb00a3) (w 0x124478803f010a 0xdb416c819480e7 0x22e4083c531017f 0x1e94541820f00e6)))) (q (q (q (w 0xfc478808500f6 0x4ac0834073809a 0x35740d28016820f 0x13408387a48217) (w 0x87c0b94107800a 0x1dc3f480150746 0x1cc40588f1020e 0x9ba083c049007e)) (q (w 0xce17e85d70066 0x12408380511171 0x19c4075867e80a3 0x1c4455a89350f9e) (w 0x179433088490802 0xf1c11a80331216 0x16c0028905070a 0x202c4788049007e))) (q (q (w 0xcb429a89f681d7 0x3ac09480150a26 0x1fa403b84d50f4a 0x242c02882e505f6) (w 0x22e41e382350066 0x16c0248385020e 0x2414478804d007e 0xce039880b000a)) (q (w 0x14d41b683bb1509 0x11445c812b1a12 0x1e9400289050cc2 0x20c045804d00fa) (w 0x3740248381007e 0x202c4788033002a 0x12400a83a300e6 0xcc28d88fa8067))))) (q (q (q (q (w 0x13605f836e808b 0x1c403d87a5022e 0xfc6838051800a 0x114405803311f6) (w 0x13e45f986e680e3 0x17541bc878304de 0x2046834073846a 0x241403982fb0fd2)) (q (w 0x202c03888b9000a 0xfc02d8049008a 0x49a022c03311f6 0x21468340498066) (w 0x11401988fb007e 0xb4401a40338092 0x474675403f80c2 0xe426e80ef007e))) (q (q (w 0xcc0018921191a 0x1401288cb09ee 0xe478816b010a 0x140c58aa31845) (w 0x308a01cc16b010a 0xfc02c816b010a 0x21400280350072 0x21ec005403582d6)) (q (w 0x308c225826500b2 0xd40b58085000a 0xe27b88f10006 0x2e740bb80ef1975) (w 0x20ac09a88b913d2 0xdfc26e83a313c2 0x144828033002a 0xd600180251196)))) (q (q (q (w 0x1fa417d897b0029 0xd402880811172 0x944658005120a 0x2c201ac8f10006) (w 0x213a01cc121022e 0x1161788be3077a 0x12626e821f0415 0x2d3430482230b49)) (q (w 0x9a028c3ab0c12 0x23ea013c06f00f2 0x340584059806a 0x4a003c011000e) (w 0x7e4006c0850e32 0x4e0b282ae8023 0x7fc20781531b91 0x16602c880a80b7))) (q (q (w 0x1be0b18115004d 0x1a2038c39d0ce9 0x20843f08b650126 0x1ce1d18b1080d3) (w 0x19c41081bb107d 0x5c2af81ae80cf 0x78c09884c3013e 0xf5c4de4017800e)) (q (w 0x47c0b040779402 0x11f407e407983c2 0xcb436486a91b6e 0x112402f407b81ba) (w 0xf946ae84c70c16 0x29f41b6800907ce 0x1409885151942 0x2f6202fc007027a)))))) (q (q (q (q (q (w 0x6540588d090216 0x24c60d806d0622 0x135400b81e30012 0x140988a7d000e) (w 0x21408940178bca 0x1c62036c12501ae 0x3bc541805d0366 0x19a447880850226)) (q (w 0x14482806d1172 0x1b6458891080bb 0x1c644ed8d1f0161 0x73c534407d810a) (w 0x632040c3a306fe 0x4c0c8806100d6 0x189c56083970432 0x5ac337401382ca))) (q (q (w 0x214404c884a80c3 0x2df40a383da80d7 0x66c3374093800e 0x137c0a24099800a) (w 0x3540e6801d0002 0xaa2000c51f06ee 0x36fc07e401d9416 0x301c1bb89190ade)) (q (w 0x1bd204fc6f50df2 0x7a05fc39d0756 0x63c3b5401f8bfa 0xf72075c0dd0db2) (w 0x1c53f40fd800e 0x42e0038b7c820f 0x356a05dc0070175 0x1c0674113800e)))) (q (q (q (w 0x45600389c0819f 0x372202dc00700b5 0x270c5fa4007800e 0x34406f8110822f) (w 0x2ad4354808d065a 0x28540dc87c1047a 0xe841e38b510cea 0x2363348373065a)) (q (w 0x3461d089c30da5 0x9a06fc0fd0819 0x3f60b0815d01ce 0x44625e8437015d) (w 0x263c54b8c4f00ed 0x1c9c396861b1296 0x198417d81c310a6 0x1de1e68547038e))) (q (q (w 0xf3433a84d901e5 0x51c06f40f38746 0x30d206fc10703ca 0x27a083c5470382) (w 0x74663839d0756 0x235405b409f86ee 0x23e400288f311ea 0x7fc049805a816f)) (q (w 0x46e5f888448127 0x14449a88b5008e 0x174c2c78a910062 0x23cc47a8807146e) (w 0x2dc47888f9000a 0x26634680988243 0x205c45a80f30235 0x23cc47c8099118e))))) (q (q (q (q (w 0x1409080b711e2 0x23d427b80948133 0x23cc47c8025118e 0x36f204cc099000a) (w 0x7b44f68b850d4e 0x4c34f87ea816f 0x1f043df86a9131e 0x281c4168a910a3e)) (q (w 0x1401e88cd06ee 0x4e196835502d6 0x163c54880cb0f69 0x3ce19680cb8ba6) (w 0x32c48240138026 0x4e002832d0026 0x212c3df898f0db1 0x22ec28f8c791522))) (q (q (w 0x12a08dc005007a 0x11a090c5f50836 0x1444208127926a 0x163c0258a910bfa) (w 0x17d40908c790ba6 0x46e009811b09ee 0x2122090c68f00c1 0x2a442fe8051024e)) (q (w 0x22e463c85d30b1e 0x17d4090811b120a 0x4e00284f70026 0x233208dc68d00c1) (w 0x3ce08d800501e6 0x24d4023887d01ed 0x2a442fe80510f6a 0x3cc45785d30b1e)))) (q (q (q (w 0x46c46688cf0cc2 0x482009c0050026 0x11e04c801307d6 0x1e5c08c80dd1019) (w 0x3592028c373078e 0x2543f540f38106 0x1974279842101e6 0xe0416d80dd069a)) (q (w 0x1aa439785f5000a 0x19d43dd899b0f82 0xbc079c16b0746 0x4c02383a300a2) (w 0x4e04c800509ee 0x26400980630241 0x27e45f88850808f 0x1a8c00e87291182))) (q (q (w 0xe0402383a31a96 0x4e00988130362 0x6c2023c5d1003d 0x24440840518246) (w 0x140d88051101a 0x22c400940518026 0xe8c04e409180a2 0xdfc0488d4b043e)) (q (w 0x2cb2009c01300a2 0x17f419c8341067e 0x174c0658a91005e 0xba028c1b1007a) (w 0xdcc1af40918746 0x144c46080ef065a 0x252c34085351626 0xf343e087b5156a))))))) (q (q (q (q (q (q (w 0x244442886610cea 0x318402883a30122 0x9409c80050d1e 0x12c465406180c2) (w 0x6c410984f700a2 0x944678139007a 0x12c002806c8097 0x22c4025405180c2)) (q (w 0x1b604c801300c2 0xdbc640819f01f1 0x3ec092800506da 0x7d403b87f08123) (w 0x2abc419839f0732 0x3ec04888510fde 0x4e410981351182 0x244c030804b06fe))) (q (q (w 0x7e4068883280ef 0x230409280fb0366 0x1b403b890b026a 0x184025837f00a2) (w 0x231a009c0990026 0x23ca025c0130496 0xd9c0194051800a 0x186677813d1566)) (q (w 0x33bc025406d900e 0x211434481f080ef 0x26dc4fc88f10fca 0xe8c33a87c10e5e) (w 0x4c036837f00ee 0x26d43f9404b8096 0x12c403406d950e 0x1ec30381a28097)))) (q (q (q (w 0x7405f851f013e 0x117200eccc701ba 0x5b426a806917ba 0x6cc0eb87e10106) (w 0x4bc410883f003a 0x230c4578ad70002 0x18241e8814e8003 0x247c615861b0c3a)) (q (w 0x704083893b127a 0x402f883f0a8e 0x642f280dd0a3e 0x1446686611186) (w 0x13dc009862900c6 0x5c43287e08003 0x3640c788af0d82 0x27840758821107e))) (q (q (w 0x41c180dd0a3e 0x18a40318005119a 0x232a000c04b0026 0x18c000801d8c4a) (w 0x600986290096 0x403080dd0101 0x5c03640018026 0x17c1bf89810fa2)) (q (w 0x371c3fa80430ffe 0x1f04354872f09ee 0x18c40083a30cea 0x189440540178c52) (w 0x4c0258001002e 0x264c522815e8003 0x295a00bc11f00f2 0x23341968375046a))))) (q (q (q (q (w 0x94463404b800a 0x371c021883c80c3 0x9c06b801700d3 0xa409c800509ee) (w 0x2f445a401780c2 0x44a013c061002e 0x7a458281170f3e 0x252c4c087e50c8e)) (q (w 0x1f043da872f0d52 0xdfc01483a30cea 0x18400b8027023e 0x9e05e88ba802f) (w 0x5c0308dc71089 0x1434480b6802f 0xa600b88f11272 0x35c415808d1171))) (q (q (w 0x6ac48288cb00ba 0x84c012800509ee 0x20b203bc0170272 0x216c68081b30182) (w 0x22ec4258125079a 0x19d43e0872f000a 0x3c41540798746 0x1a040d985350182)) (q (w 0x21141e6885b1a02 0x1e433088b5024a 0x1ed405e872f1296 0xdfc1d186750f82) (w 0x1dc00b802900c2 0x20fc476803e801f 0x252c1a889330432 0x31043e087b50d52)))) (q (q (q (w 0xd54410807301c2 0x28040a04017865a 0x1c465e84df137a 0x24d46618787085a) (w 0x12cc3e387c9015e 0x24cc3f084ab095e 0x6cc63d81f50a02 0x4e4109801700fa)) (q (w 0x233433088cf010a 0x39c0748114802f 0xeec29a89511042 0x2cc41b68b1302be) (w 0x163c00b88af024a 0x9400288cd0cc2 0x5e00785e5010a 0x5c09c84f70085))) (q (q (w 0x371c02f884a8053 0x14a021c0051176 0x57c004803f0572 0x1a408f893911da) (w 0x21409c800509ee 0x2c4a01fc5e50222 0xfc092836d0eca 0x198433a87b51296)) (q (w 0x3c01483a30086 0x301c4ca4017802e 0x1be405280a90f16 0xe74182826d0586) (w 0x175400d897b0b42 0x24e40048477043e 0x331c0d0883f0156 0xcb41ba804b046a)))))) (q (q (q (q (q (w 0x233400b81390426 0x18a401288cf000a 0x271c0264009801e 0x22ba014c005024a) (w 0x5c01480250012 0x5c05e8009801e 0x11c410f8192807f 0x1cbc35489810fbe)) (q (w 0xe8c33a883d0f82 0x241bf803f1b8e 0x2600780170052 0x2b2200bc0250039) (w 0x108c58982230a6a 0x13d445c896f09be 0x266c04680e114aa 0x1ed43dd882b1296))) (q (q (w 0xdc482867500ba 0x1427b80850356 0x5c1d181390426 0x5a00ec00f0012) (w 0x740078009017a 0x2da41e6819c806f 0x163c3e3883d1062 0x11dc630821f0baa)) (q (w 0x1a2402781cf0d46 0xdfc01b88b91176 0x5c1d1801d0052 0x4e410980050012) (w 0x4c000800f0bca 0x37c067805a8003 0x10bc2a785fe8013 0x344c5128196801f)))) (q (q (q (w 0x4e28d84dd0aa2 0x152c64180c50391 0x5e2a4892b1296 0x3d413780a703bd) (w 0x1d543df8186803b 0x146c06e84ef0053 0x289c33e403789ba 0x31c38980a0807f)) (q (w 0x12e1d18a708087 0x8c23985b70e01 0x3243e087bb021a 0x1dac624891d14c2) (w 0xcb43cd85fd0eb6 0x38c06983a309ba 0x8e1b98519154a 0x209a026c37300fd))) (q (q (w 0x4477853f18da 0x14c6d688ee80a7 0xeb42e7405b8002 0x16447d882b00bb) (w 0x14e683805280bf 0x209c02d81cd100d 0x14a02dc00100be 0xd441388c703a6)) (q (w 0x402d80250112 0x23fc46c815880a7 0x16e000800511fa 0x1864078025119d) (w 0x1a63ff8025115d 0x1ada01bc0370361 0x12c45688021054e 0x138c01d896f096a))))) (q (q (q (q (w 0xeb428c80e113be 0xdc01dc0610043 0x22f201bc41b0362 0x137428c8021020a) (w 0xdcc08140718836 0x403888c1065a 0x39201bc05b006e 0x74c0d880e10052)) (q (w 0xde02d80370053 0x8b43aa87bf1881 0x84c01d81b080e3 0x1efc510403b80e2) (w 0x38407280210eaa 0x12e2010c3eb0426 0x15c43a2849308f2 0x8ec4288541077e))) (q (q (w 0x33cc1fe8981172a 0x1a8c394876b0f0a 0x4841bf85d5076e 0x244c40986670b1e) (w 0xec1f580211222 0x16c029800500e2 0x16c0148037075a 0x140b7882c8043)) (q (w 0x108c09940299066 0x137428c8aa50046 0x199c417882301da 0x944108373065a) (w 0x482011c005105a 0xa43f9802504e2 0x20cc000882900a6 0x36c3f940298042)))) (q (q (q (w 0x8c40f4037804a 0x19c3f98dab0476 0xa401b8ae11042 0x401088291066) (w 0x86000805f00a6 0x174011c00111dd 0xde04488088053 0xee46980251025)) (q (w 0x14e4638025100d 0x72c05c40298052 0x23cc47a88d50702 0x16e01488f9000a) (w 0xa401083a1005d 0x2042014c8f900b6 0xf202dc21f0136 0xba02ec069048e))) (q (q (w 0x46c464805f8b9e 0x28a033c3ad0002 0x23f42eb85fd043e 0x1400080890e36) (w 0x19ba034c067029a 0x2334346851b008e 0x16c06a814d000a 0x38404b4047829a)) (q (w 0x5340348047007a 0x8401481b100ce 0x13445b4047875a 0x11c00080890e36) (w 0x1361d6802100be 0x1344608a0b0165 0x23f2026c047075a 0xba02dc8ff012a)))))))) (q (q (q (q (q (w 0x14000805b010e 0x214536405b875a 0x2e5c12d88511026 0x4026805b1206) (w 0x16e02380210052 0x17e02d88b1008d 0x2144437823b0fe1 0x96c5cb87291026)) (q (w 0x13402f8903190e 0xa4023805b029a 0x209a014c0210002 0x175c00f40478236) (w 0x2a1c28d8047029a 0x441480250fe6 0xba00fc005105a 0xe8c000882904b6))) (q (q (w 0x20cc010801f1042 0x1bc07e401f8052 0x943fa402183c2 0x33bc47d4025907e) (w 0x23ec00081688053 0x13606d80478002 0x4e46a480331529 0x1b7c00e403389ba)) (q (w 0x18f41188461003b 0x1e7455e8bbb002e 0x1b24377894b1b42 0x18143018397073a) (w 0x2a343ab874d0ea6 0x34f400784ef1586 0x137433386110026 0x16e12385d70706)))) (q (q (q (w 0xce023804d0065 0x401b81750079 0x11e000803300b2 0x165c06680211095) (w 0x1efc4cd898f01ca 0x142fe8c490f76 0x5d4002880d1162 0x402c8037003e)) (q (w 0x6c4019c0470066 0x48401988f8808f 0x86a026c04707d6 0x26043bf804500ca) (w 0x1ca438886e90d62 0x8d43cd869d0d2a 0x1374333832d0536 0xdfc67783a30a32))) (q (q (w 0xa52022c0e301a6 0x33402288c10056 0x884026837f154a 0x240c4858519008e) (w 0xcc48888eb1226 0xce00f80050002 0x22022c68d0125 0x3a432140098d1a)) (q (w 0x2440080fd0042 0x22d2004cd55004a 0x14c46380450062 0x2b0a010c033003e) (w 0x17f428d80dd09ba 0xcc08d80011192 0x16cc5a040258042 0x272417283650a16))))) (q (q (w 0x1f3c3e4800b156a 0x2dbc1ea84ab00aa 0x116c05886110aa2 0x3bc02b8d1f065a) (w 0x3f438c8085115e 0x20040048d590022 0x233426e8667004a 0x840b5811b1192)) (w 0x7c0be80050002 0x98066 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761333),(1,1008890435613679656),(2,231),(3,9445746381771072979101),(4,1080926037271289896),(6,7416415364334516117544),(7,4169428079804328591439),(9,508963388580421657),(10,52),(11,562166078416488918824425240032793416007705),(12,7517069376),(13,3800299525951826862121),(14,1378449054756663706004403442087172034466841018945346981503232720969748),(15,16107405365),(17,13422477365),(19,8486321985118030700585),(20,8265105162625498914841),(21,824246153520554132),(22,186923486994500),(23,1013372042592296984),(25,16107962421),(26,123155570753623),(27,14362001432),(28,100615582834820),(29,131948912050200),(30,6845628440),(31,35667370385714526078779462),(32,9445746390018416697501),(33,3579060193707361165353),(36,26599578035237434830430228),(37,3579091737047499972640),(39,77380144830941367673389257),(40,1638502),(41,13422297112),(44,123159664394264),(45,144430068831883860076890603987791555352528050758819860),(46,6715123784776098848792),(48,7181172760),(49,1581168),(53,77380107928425675671978014),(54,93093044179060324877803544),(57,105563585749045),(58,70428415319080455879467158),(66,110511187370024),(68,14362550358),(69,1008889889078911009),(71,117655261069376),(86,123709689569481),(88,9798992004),(90,5192853998051469872759626201145501),(93,1153027619761135761),(94,35737819324457),(95,1783483730649063470),(97,13577312601638340780073),(120,436882152962301977),(121,4564039846872746105116259365748761),(126,5903665252851259973672),(127,436896996302168089),(128,633897843965254263703027835037),(132,436896996973314103),(133,9445602261084499345565),(135,28413003779744166194782233),(139,1720475673036570675),(150,1013416029567459431),(155,633898146454900476817967587353),(157,53332152852509),(158,16175145000),(165,132506252394582),(166,15099961385),(173,72542965488658743544701060),(179,47832312832025),(189,4564039870752610138754081379893312),(204,1153027619761283232),(211,8892235975917911023656),(213,16175079464),(216,16107044928),(231,20737171509),(238,3579091737048641044500),(265,548888),(270,32040113284502573176758304),(285,905324141086974097),(289,7896071215155792748569),(291,508963386433118249),(293,1974465),(301,47833118318617),(324,436900846807679036),(328,436896996973256735),(427,436896996436402229),(435,16175136993),(457,459420494144782389),(503,53332152991809),(560,15053020595190753755202),(763,34156176199688194714189870),(786,16175079625),(813,47833118375967),(845,1751958533056086060),(868,3547417),(878,463901001746030612),(887,3547433),(894,481942339095797801),(908,905311496569036933),(971,508963387104223285),(973,27984928821),(974,3481969),(977,103366958043227526810714191),(1003,60755606809606123773173824),(1019,1013396238090027155),(1075,1044945627757322376),(1084,209464884813918),(1112,62126769479721),(1122,215420307399721715249061290004),(1183,1787965339506745350),(1189,3383679),(1191,209464884707390),(1211,1860051523867394098),(1215,1906764406487333341657515841363975),(1216,96717644530287598515855377),(1229,3449173),(1232,53332152991764),(1237,17181843657),(1238,187473980825653),(1264,48382270152733),(1273,53332152598548),(1350,396349756315967508),(1362,396352505095036948),(1367,436884902009806879),(1369,48382874132505),(1372,423386749323100180),(1377,59379534151700),(1442,126034501659950163855482900),(1447,69122249362666984037601406715074740231),(1492,831929559901757939104627564577),(1517,14610325754071686414352),(1519,5571313074861752459295),(1577,9445746389468392456351),(1600,100617059295385),(1622,1029997546822997900654601773073),(1663,905324141154082951),(1665,123155503587415),(1671,119687567288493311217205314),(1708,1013398437112578076),(1730,1013410532143866004),(1736,1013396238090027156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569932 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x23d446a805b118d 0x374011851b00a2 0xcc2b2801f02fa 0x2322005c0530012) (w 0x1400088fd025a 0x2b2008c033003e 0x14d42c4858b0a5a 0x22ec0ff868d021e)) (q (w 0x8628d8005119a 0x4c41e8c530201 0x91c45781ff0d1a 0x2d1465640218042) (w 0x1fac2e885fd043e 0x42c05d866f05ca 0x1446681ff0d1a 0x4c0354025829a))) (q (q (w 0x1a340cc800707c2 0x30a003c00503fe 0x1e7411882eb003a 0x17dc23086c90dde) (w 0x1d5c3a68753002e 0x13bc1ce83ab0c06 0x4c0078a8d1586 0x199c28d80dd09ba)) (q (w 0x1c46188cf0bae 0x3740108355004a 0x5342b2801f02fa 0x44019800b0012) (w 0x3e096803c800f 0x20046ac8cff02f5 0x2c003805d001e 0xcc00f817d0012)))) (q (q (q (w 0x8c3cb80f2800f 0x404488fd1012 0x260038033000a 0xbc004825b000d) (w 0x22c400383a30066 0x96c0d84007800e 0x2600380011206 0xf1c06688c510a1)) (q (w 0x23040b1815b06e6 0x23e400680850e32 0x7e440980fd0076 0xe43fb400b9026) (w 0x7e467f87190162 0x3405e88c0801b 0xe8c005881311f2 0x448180090076))) (q (q (w 0x1e019801f000e 0x1c0008629011d 0x240a580288013 0x1a004c001000e) (w 0x4dc465400b8496 0x2c0048007027a 0x3431288c6801b 0x25da005c0070016)) (q (w 0x22bc2da894b022e 0x14fc121874d01de 0x13bc4f989a101fe 0x1a2c46588cd0cc6) (w 0x37428d800b0d12 0x1c002800109ba 0x2e004825b0012 0xe741d5869b0e89))))) (q (q (q (q (w 0x186c078847b0972 0x2b0c0ee81d70c3a 0x137406e821d0486 0x400c88cd1186) (w 0x14740058383000a 0x18a403180090a7e 0x764025400d800e 0x2428e853f001a)) (q (w 0x1240208072801b 0x374344883f009e 0x232c2f284d102ce 0x18a40028063118e) (w 0x340058383000e 0x2e004851b0012 0x153c30d842f007d 0x2acc005400d8cc6))) (q (q (w 0x201a004c0090a36 0x2e00380090c4a 0x69c4cd84210059 0x19d4216808b0f76) (w 0x84c02c83ef043a 0x20041d18807101e 0xdc003862900c6 0x201c31280010012)) (q (w 0x15aa007c0070012 0x1d1c687856f1752 0x181c4d6802c8023 0x24fc00840138846) (w 0x1d6c3b58b4f0f46 0x199c26e80130f36 0x203c02485d5043e 0x20041d1800f06fe)))) (q (q (q (w 0xdc003862900c6 0x84c002880d0002 0x2c02c400f8012 0x2e0008009001e) (w 0x87433a83f1129d 0xdc1d182130a7e 0x2ae2007c0010012 0x3f40b180ef019a)) (q (w 0x4ec10e88210366 0x18c10980850a7e 0x401b80070c52 0x2c004805300c2) (w 0x6c49f80be802f 0xcb4021897f0dba 0xf403084dd0426 0x2c01a853f002e))) (q (q (w 0xd5c0008009006e 0x20840d987d7115e 0x18c109813b043a 0xdc00380350c52) (w 0x184029800b0002 0x219c01540178012 0x10b4425882d1176 0xe4c557813b0212)) (q (w 0xd400288f3010a 0xdc00b83a30016 0x1c09e80010012 0x76c49f8bda8033) (w 0x8742188289154a 0xfbc29f800d001e 0xe8c26e82130c52 0x1c01a80170026)))))) (q (q (q (q (w 0x2401b86670016 0x14fc33a88790002 0x5c1d180190cce 0x2401b800b006a) (w 0x8ec013400d8002 0x14479884b0fd6 0x1bf4008400f8016 0x17543d18b4f127e)) (q (w 0x1dac4c0800f0cce 0x1e6c55287290eb6 0x341bf821f0522 0xe8c26e82130c52) (w 0x1c01a80170026 0x400480370016 0x244d58052801b 0x3e00680070d12))) (q (q (w 0x3400380bd0355 0x2f7c4224011801e 0x1240668d851b22 0x27844138011116a) (w 0x2c0d5814d09ba 0x3c1d1800d000e 0x26ac0008009006e 0x2e003800d0d12)) (q (w 0xe0d585190005 0x40048519006d 0x1894029400d8016 0x24003800d00b2) (w 0x340c005400d8002 0xd9c0008009006e 0x1c0018007027a 0x2c0008009006e)))) (q (q (w 0x119c29780b48007 0x73c027806d08c6 0x1a2440385e509a2 0xdc00380051a06) (w 0xc00580010012 0x2f4001400f801a 0x320403a4003801a 0x1600281ed023a)) (q (w 0x19bc002865b1089 0x3c3128689116a 0x146402c800d0746 0x400480370016) (w 0xa8003000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h36 h42 h46 h50 h62 h63 h64 h92 h108 h122 h124
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569932 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3925,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z820,Z1641,(R u50 Z2766 50)⟩,⟨⟨Z185,(R Z4017 u90 90),Z185,Z185⟩,(R Z1040 u92 92),(R u37 Z1915 37),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z522,Z4128,Z522,Z522⟩,Z1202,Z2191,Z3557⟩,⟨(R Z694 u46 46),Z1406,Z2476,Z3783⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3946,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u50 Z899 50),Z1712,Z2838⟩,⟨⟨(R Z349 u69 69),(R (R Z4038 u36 36) u90 90),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1077 21),(R u101 Z1987 101),Z3328⟩,⟨Z546,Z1227,Z2276,Z3608⟩,⟨Z762,Z1512,(R u50 Z2560 50),Z3832⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3967,(R u1 Z92 1),(R u1 Z92 1)⟩,Z959,Z1808,Z2893⟩,⟨⟨(R u1 Z417 1),Z4061,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1130 21),Z2046,Z3433⟩,⟨Z571,Z1294,Z2389,Z3668⟩,⟨Z784,(R u63 Z1557 63),Z2620,Z3879⟩⟩,⟨⟨⟨Z155,Z3988,Z155,Z155⟩,Z994,(R u37 (R Z1888 u5 5) 37),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u42 Z478 42),Z4089,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u85 Z1170 85),(R u57 (R u42 Z2074 42) 57),Z3500⟩,⟨(R (R Z616 u92 92) u108 108),Z1365,(R Z2432 u127 127),Z3724⟩,⟨Z804,Z1585,(R u124 Z2682 124),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3930,(R u65 Z23 65),(R u65 Z23 65)⟩,Z828,(R Z1653 u92 92),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨Z247,Z4021,Z247,Z247⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),(R u124 Z3307 124)⟩,⟨⟨Z530,Z4136,Z530,Z530⟩,Z1214,Z2195,Z3568⟩,⟨Z718,(R u21 Z1449 21),(R Z2484 u108 108),Z3789⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3951,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z934 u90 90) u114 114),(R (R Z1762 u106 106) u114 114),Z2859⟩,⟨⟨Z372,(R Z4044 u90 90),Z372,Z372⟩,(R u21 Z1083 21),(R u101 Z1998 101),Z3339⟩,⟨Z551,Z1231,(R u101 Z2311 101),Z3615⟩,⟨Z772,Z1517,(R (R u50 Z2566 50) u58 58),Z3840⟩⟩,⟨⟨⟨Z113,Z3972,Z113,Z113⟩,Z970,Z1817,Z2907⟩,⟨⟨(R u65 Z443 65),Z4069,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1142 21),Z2050,Z3439⟩,⟨Z578,Z1302,(R u63 Z2394 63),Z3694⟩,⟨Z788,Z1561,(R (R Z2642 u113 113) u123 123),Z3883⟩⟩,⟨⟨⟨Z172,(R Z3994 u36 36),Z172,Z172⟩,Z1011,(R u101 Z1892 101),(R u57 Z3014 57)⟩,⟨⟨Z496,Z4094,Z496,Z496⟩,Z1188,(R u42 Z2126 42),Z3509⟩,⟨Z622,(R (R Z1388 u89 89) u92 92),Z2444,Z3758⟩,⟨Z808,(R Z1603 u127 127),Z2692,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R u1 Z847 1) 21),(R Z1658 u92 92),(R u63 Z2811 63)⟩,⟨⟨Z287,Z4027,Z287,Z287⟩,(R u85 Z1064 85),(R u37 Z1960 37),Z3317⟩,⟨⟨Z534,Z4150,Z534,Z534⟩,Z1218,(R (R Z2218 u105 105) u108 108),Z3574⟩,⟨Z724,(R u85 Z1481 85),(R u50 Z2542 50),Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3956,(R u65 Z66 65),(R u65 Z66 65)⟩,Z943,Z1785,Z2865⟩,⟨⟨Z400,Z4051,Z400,Z400⟩,(R u85 Z1105 85),Z2025,Z3352⟩,⟨Z557,(R u57 Z1245 57),(R (R Z2376 u106 106) u126 126),Z3620⟩,⟨Z776,Z1521,Z2601,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3977,(R u65 Z118 65),(R u65 Z118 65)⟩,Z982,Z1863,Z2911⟩,⟨⟨Z465,Z4074,Z465,Z465⟩,(R u85 Z1156 85),Z2054,Z3454⟩,⟨Z589,(R Z1313 u58 58),(R u63 Z2401 63),Z3710⟩,⟨Z792,(R u63 Z1569 63),Z2647,Z3895⟩⟩,⟨⟨⟨Z176,Z4000,Z176,Z176⟩,Z1015,(R u101 Z1898 101),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z513,(R Z4105 u36 36),Z513,Z513⟩,Z1193,(R (R u42 Z2141 42) u58 58),Z3517⟩,⟨(R Z644 u5 5),(R (R Z1393 u89 89) u123 123),(R (R Z2459 u46 46) u64 64),Z3762⟩,⟨Z812,Z1612,(R u37 (R u21 Z2710 21) 37),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3942,(R u1 Z36 1),(R u1 Z36 1)⟩,Z883,(R u37 (R u1 Z1677 1) 37),(R u63 Z2815 63)⟩,⟨⟨Z309,(R Z4034 u90 90),Z309,Z309⟩,(R u85 Z1069 85),(R u37 Z1972 37),Z3322⟩,⟨Z542,Z1223,(R u42 Z2224 42),Z3579⟩,⟨Z747,Z1501,(R u50 Z2551 50),Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3963,(R u65 Z71 65),(R u65 Z71 65)⟩,Z953,Z1797,(R Z2881 u64 64)⟩,⟨⟨Z405,Z4056,Z405,Z405⟩,(R u85 Z1109 85),(R Z2034 u36 36),Z3412⟩,⟨Z565,Z1289,(R u63 Z2385 63),Z3649⟩,⟨Z780,(R (R Z1551 u90 90) u126 126),Z2615,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3984 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,Z989,(R Z1868 u108 108),(R u57 Z2926 57)⟩,⟨⟨Z473,Z4083,Z473,Z473⟩,(R u85 Z1166 85),Z2058,Z3467⟩,⟨(R Z612 u92 92),Z1352,Z2415,Z3716⟩,⟨Z796,Z1574,(R u50 Z2660 50),Z3899⟩⟩,⟨⟨⟨Z181,Z4007,Z181,Z181⟩,Z1034,(R u37 Z1906 37),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z518,(R Z4110 u36 36),Z518,Z518⟩,Z1197,Z2175,Z3524⟩,⟨Z656,Z1399,Z2465,Z3776⟩,⟨Z816,(R Z1630 u64 64),(R u101 (R u85 Z2742 85) 101),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3926,(R u65 Z19 65),(R u65 Z19 65)⟩,Z821,Z1642,(R u62 Z2767 62)⟩,⟨⟨Z186,Z4018,Z186,Z186⟩,(R Z1041 u92 92),(R u101 Z1932 101),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z524,Z4129,Z524,Z524⟩,Z1203,Z2192,Z3563⟩,⟨(R Z697 u46 46),Z1408,Z2481,Z3784⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3947,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u50 Z901 50),(R u50 (R u42 Z1729 42) 50),Z2839⟩,⟨⟨(R Z352 u69 69),(R Z4040 u90 90),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1078 21),(R u101 Z1995 101),Z3331⟩,⟨Z547,Z1228,(R u37 Z2291 37),Z3611⟩,⟨Z765,(R u62 Z1513 62),(R (R u50 Z2562 50) u58 58),Z3833⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3968,(R u1 Z102 1),(R u1 Z102 1)⟩,Z962,Z1811,Z2894⟩,⟨⟨(R u1 Z421 1),Z4065,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1131 21),Z2047,Z3434⟩,⟨Z572,Z1296,(R u63 Z2390 63),Z3670⟩,⟨Z785,Z1558,Z2630,Z3880⟩⟩,⟨⟨⟨Z158,Z3990,Z158,Z158⟩,Z1000,(R u101 Z1889 101),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R u42 Z479 42),Z4090,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u85 Z1171 85),(R u57 Z2076 57),Z3501⟩,⟨(R (R Z617 u92 92) u108 108),Z1366,(R Z2434 u127 127),Z3735⟩,⟨Z805,Z1587,Z2683,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,Z830,(R Z1654 u92 92),Z2795⟩,⟨⟨Z261,(R Z4022 u36 36),Z261,Z261⟩,(R u85 Z1060 85),(R u101 Z1937 101),(R u124 Z3308 124)⟩,⟨⟨Z531,Z4137,Z531,Z531⟩,Z1215,Z2196,Z3569⟩,⟨Z719,(R u21 Z1452 21),(R Z2486 u108 108),Z3791⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3952,(R u65 Z63 65),(R u65 Z63 65)⟩,Z936,(R (R Z1763 u106 106) u114 114),Z2860⟩,⟨⟨Z385,(R Z4045 u90 90),Z385,Z385⟩,(R u21 Z1085 21),Z2011,Z3340⟩,⟨Z554,Z1232,(R (R Z2325 u105 105) u125 125),Z3616⟩,⟨Z773,(R u62 Z1518 62),(R (R u50 Z2567 50) u58 58),Z3841⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3974,(R u65 Z115 65),(R u65 Z115 65)⟩,Z971,Z1848,Z2908⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4070,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u21 Z1143 21),Z2051,Z3446⟩,⟨Z586,(R Z1310 u58 58),Z2395,Z3696⟩,⟨Z789,(R u63 Z1562 63),(R Z2643 u113 113),Z3884⟩⟩,⟨⟨⟨Z173,Z3997,Z173,Z173⟩,Z1012,(R u101 Z1894 101),(R u57 Z3015 57)⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4095,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,Z1189,(R u42 Z2132 42),Z3510⟩,⟨(R Z639 u5 5),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2456 u46 46) u64 64),Z3759⟩,⟨Z809,Z1606,(R u124 Z2693 124),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R u1 Z849 1) 21),Z1659,Z2812⟩,⟨⟨Z288,Z4028,Z288,Z288⟩,(R u85 Z1065 85),(R u37 Z1961 37),Z3318⟩,⟨⟨Z538,Z4154,Z538,Z538⟩,Z1219,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3575⟩,⟨Z730,(R u85 Z1487 85),(R u50 Z2545 50),Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3957,(R u65 Z68 65),(R u65 Z68 65)⟩,Z944,(R Z1787 u36 36),Z2866⟩,⟨⟨Z401,Z4052,Z401,Z401⟩,(R u85 Z1106 85),Z2026,Z3353⟩,⟨Z558,(R u57 Z1248 57),(R (R Z2380 u106 106) u126 126),Z3642⟩,⟨Z777,Z1529,Z2604,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3981,(R u65 Z126 65),(R u65 Z126 65)⟩,Z983,(R Z1865 u108 108),(R u57 Z2920 57)⟩,⟨⟨(R u42 Z469 42),Z4075,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u85 Z1157 85),Z2055,Z3456⟩,⟨Z590,(R Z1314 u58 58),Z2409,Z3712⟩,⟨Z793,(R u63 Z1571 63),(R u50 Z2648 50),Z3896⟩⟩,⟨⟨⟨Z177,Z4003,Z177,Z177⟩,Z1021,(R u101 Z1901 101),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z515,(R Z4107 u36 36),Z515,Z515⟩,Z1194,(R (R (R u42 Z2142 42) u46 46) u58 58),Z3519⟩,⟨Z645,Z1395,(R Z2460 u64 64),Z3763⟩,⟨Z813,Z1620,(R u37 (R u21 Z2716 21) 37),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3943,(R u1 Z37 1),(R u1 Z37 1)⟩,Z894,(R u37 (R u1 Z1678 1) 37),(R u63 Z2823 63)⟩,⟨⟨Z331,(R Z4035 u90 90),Z331,Z331⟩,(R u85 Z1073 85),(R u37 Z1974 37),Z3323⟩,⟨Z543,Z1224,(R u42 Z2227 42),Z3589⟩,⟨Z749,(R u62 Z1504 62),(R u50 Z2553 50),Z3828⟩⟩,⟨⟨⟨Z87,(R Z3964 u90 90),Z87,Z87⟩,Z954,Z1799,(R Z2883 u64 64)⟩,⟨⟨Z406,Z4058,Z406,Z406⟩,(R u85 Z1110 85),Z2042,Z3424⟩,⟨Z566,Z1290,Z2386,Z3651⟩,⟨Z781,Z1553,Z2616,Z3876⟩⟩,⟨⟨⟨Z141,Z3985,Z141,Z141⟩,Z990,(R Z1869 u108 108),(R u57 Z2927 57)⟩,⟨⟨(R u42 Z474 42),Z4084,(R u42 Z474 42),(R u42 Z474 42)⟩,(R u85 Z1167 85),Z2061,Z3470⟩,⟨(R Z613 u108 108),Z1362,Z2417,Z3718⟩,⟨Z797,Z1580,(R u124 Z2678 124),Z3900⟩⟩,⟨⟨⟨Z182,Z4008,Z182,Z182⟩,(R Z1036 u92 92),(R u37 Z1908 37),(R u63 Z3231 63)⟩,⟨⟨Z519,Z4124,Z519,Z519⟩,Z1199,Z2177,Z3525⟩,⟨(R Z670 u69 69),Z1400,Z2469,Z3778⟩,⟨Z817,(R Z1631 u64 64),Z2753,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3927,(R u65 Z21 65),(R u65 Z21 65)⟩,Z822,Z1647,(R u62 Z2768 62)⟩,⟨⟨Z187,Z4019,Z187,Z187⟩,(R u21 Z1044 21),(R u101 Z1933 101),(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z525,Z4134,Z525,Z525⟩,Z1206,Z2193,Z3564⟩,⟨Z703,Z1411,(R Z2482 u108 108),Z3786⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3948,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u50 Z903 50),(R u50 (R u42 Z1732 42) 50),(R Z2856 u127 127)⟩,⟨⟨Z370,(R Z4041 u90 90),Z370,Z370⟩,(R u21 Z1080 21),(R u101 Z1996 101),Z3333⟩,⟨Z548,Z1229,(R (R Z2299 u46 46) u61 61),Z3613⟩,⟨Z770,(R u62 Z1515 62),(R (R u50 Z2563 50) u58 58),Z3835⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3969 u36 36),(R u1 Z103 1),(R u1 Z103 1)⟩,Z967,Z1813,Z2905⟩,⟨⟨(R u65 Z434 65),Z4066,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1133 21),Z2048,Z3436⟩,⟨Z576,Z1299,Z2391,Z3689⟩,⟨Z786,Z1559,Z2639,Z3881⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3991,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1007,(R u101 Z1890 101),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z480,Z4092,Z480,Z480⟩,Z1182,(R u57 Z2080 57),Z3505⟩,⟨Z619,Z1367,Z2435,Z3737⟩,⟨Z806,Z1591,(R u124 Z2690 124),(R Z3906 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R u1 Z836 1) 21),(R Z1655 u92 92),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R Z270 u5 5),Z4024,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1061 85),(R u101 Z1940 101),(R u124 Z3309 124)⟩,⟨⟨Z532,Z4148,Z532,Z532⟩,Z1216,Z2214,Z3570⟩,⟨Z720,(R Z1470 u61 61),(R Z2487 u108 108),Z3792⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3954,(R u65 Z64 65),(R u65 Z64 65)⟩,Z941,Z1765,Z2862⟩,⟨⟨Z388,(R Z4046 u90 90),Z388,Z388⟩,(R u85 Z1103 85),Z2019,Z3341⟩,⟨Z555,(R u57 Z1239 57),Z2359,Z3618⟩,⟨Z774,(R u62 Z1519 62),Z2594,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3975,(R u65 Z116 65),(R u65 Z116 65)⟩,Z972,Z1850,Z2909⟩,⟨⟨Z459,Z4072,Z459,Z459⟩,(R u21 Z1144 21),Z2052,Z3447⟩,⟨Z587,(R Z1311 u58 58),(R u63 Z2398 63),Z3707⟩,⟨Z790,(R u63 Z1563 63),(R (R Z2644 u113 113) u123 123),Z3885⟩⟩,⟨⟨⟨Z174,Z3998,Z174,Z174⟩,Z1013,(R u101 Z1895 101),(R u124 (R u122 Z3089 122) 124)⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4096,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,Z1190,(R (R (R u42 Z2138 42) u46 46) u58 58),Z3512⟩,⟨(R Z640 u5 5),(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2457 u46 46),Z3760⟩,⟨Z810,Z1608,(R Z2696 u114 114),Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3940,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1666 1) 37),Z2813⟩,⟨⟨Z290,Z4029,Z290,Z290⟩,(R u85 Z1066 85),(R u37 Z1969 37),Z3319⟩,⟨⟨Z539,Z4155,Z539,Z539⟩,Z1221,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3577⟩,⟨Z740,(R (R Z1496 u89 89) u125 125),(R u50 Z2547 50),Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3961,(R u65 Z69 65),(R u65 Z69 65)⟩,Z945,(R Z1788 u36 36),Z2871⟩,⟨⟨Z403,(R Z4053 u36 36),Z403,Z403⟩,(R u85 Z1107 85),Z2031,Z3372⟩,⟨Z559,(R u57 Z1251 57),Z2382,Z3644⟩,⟨Z778,Z1540,Z2606,Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3982,(R u65 Z128 65),(R u65 Z128 65)⟩,Z985,(R Z1866 u108 108),(R u57 Z2921 57)⟩,⟨⟨Z471,(R Z4079 u36 36),Z471,Z471⟩,(R u85 Z1158 85),Z2056,Z3458⟩,⟨Z591,Z1341,Z2412,Z3713⟩,⟨Z794,(R u63 Z1572 63),(R u50 Z2651 50),Z3897⟩⟩,⟨⟨⟨Z178,Z4004,Z178,Z178⟩,Z1022,(R u101 (R Z1904 u69 69) 101),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z516,(R Z4108 u36 36),Z516,Z516⟩,Z1195,(R (R (R u42 Z2143 42) u46 46) u58 58),Z3521⟩,⟨Z647,Z1396,(R (R Z2461 u46 46) u64 64),Z3764⟩,⟨Z814,(R Z1628 u64 64),(R u37 (R u21 Z2719 21) 37),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3944 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u50 Z896 50),(R u101 (R u65 Z1692 65) 101),(R u63 Z2824 63)⟩,⟨⟨Z334,(R Z4036 u90 90),Z334,Z334⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),Z3325⟩,⟨Z544,Z1225,Z2230,Z3596⟩,⟨Z753,(R u62 Z1507 62),(R u50 Z2554 50),Z3829⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3965,(R u1 Z90 1),(R u1 Z90 1)⟩,Z956,Z1800,(R Z2884 u64 64)⟩,⟨⟨(R u1 Z408 1),Z4059,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1111 85),Z2043,Z3427⟩,⟨Z568,Z1291,Z2387,Z3663⟩,⟨Z782,Z1554,Z2618,Z3877⟩⟩,⟨⟨⟨Z146,Z3986,Z146,Z146⟩,Z991,(R Z1870 u108 108),(R u57 Z2928 57)⟩,⟨⟨(R u42 Z475 42),Z4085,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u85 Z1168 85),(R u57 (R u42 Z2067 42) 57),Z3473⟩,⟨(R (R Z614 u92 92) u108 108),Z1363,Z2421,Z3719⟩,⟨Z798,Z1582,Z2679,(R Z3901 u90 90)⟩⟩,⟨⟨⟨Z183,Z4009,Z183,Z183⟩,(R Z1037 u92 92),(R u37 Z1911 37),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z520,Z4126,Z520,Z520⟩,Z1200,Z2179,Z3545⟩,⟨Z671,Z1402,Z2471,Z3780⟩,⟨Z818,(R Z1632 u64 64),(R u62 (R u50 Z2764 50) 62),(R Z3923 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3928 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,Z823,Z1652,(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨Z190,Z4020,Z190,Z190⟩,(R u21 Z1046 21),(R u101 Z1935 101),(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z528,Z4135,Z528,Z528⟩,Z1213,Z2194,Z3566⟩,⟨Z716,Z1447,(R Z2483 u108 108),Z3787⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3949 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,Z1751,(R Z2858 u127 127)⟩,⟨⟨Z371,(R Z4043 u90 90),Z371,Z371⟩,(R u21 Z1082 21),(R u101 Z1997 101),Z3337⟩,⟨Z550,Z1230,(R u101 Z2304 101),Z3614⟩,⟨Z771,(R u62 Z1516 62),(R (R u50 Z2565 50) u58 58),Z3837⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3971,(R u1 Z104 1),(R u1 Z104 1)⟩,Z969,Z1814,Z2906⟩,⟨⟨(R u65 Z437 65),(R Z4067 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1140 21),Z2049,Z3437⟩,⟨Z577,Z1300,(R u63 Z2392 63),Z3691⟩,⟨Z787,(R u63 Z1560 63),(R (R Z2641 u113 113) u123 123),Z3882⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3993 u36 36),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1010,(R u101 Z1891 101),(R u57 Z3013 57)⟩,⟨⟨Z486,Z4093,Z486,Z486⟩,Z1187,(R u42 Z2119 42),Z3508⟩,⟨Z621,Z1384,Z2440,Z3756⟩,⟨Z807,Z1596,(R u124 Z2691 124),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3934,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z842 1) 21),(R Z1657 u92 92),Z2806⟩,⟨⟨Z284,Z4025,Z284,Z284⟩,(R u85 Z1062 85),(R u37 Z1959 37),(R (R Z3314 u126 126) u127 127)⟩,⟨⟨Z533,Z4149,Z533,Z533⟩,Z1217,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3572⟩,⟨Z723,(R u85 Z1475 85),(R u57 (R u50 Z2490 50) 57),Z3820⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3955,(R u65 Z65 65),(R u65 Z65 65)⟩,Z942,Z1782,Z2863⟩,⟨⟨Z396,Z4050,Z396,Z396⟩,(R u85 Z1104 85),Z2020,Z3351⟩,⟨Z556,(R u57 Z1242 57),Z2370,Z3619⟩,⟨Z775,(R u62 Z1520 62),Z2600,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3976,(R u65 Z117 65),(R u65 Z117 65)⟩,Z980,Z1854,Z2910⟩,⟨⟨(R u42 Z463 42),Z4073,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u21 Z1145 21),Z2053,Z3449⟩,⟨Z588,(R Z1312 u58 58),(R u63 Z2399 63),Z3708⟩,⟨Z791,(R u63 Z1566 63),(R (R Z2646 u113 113) u123 123),Z3886⟩⟩,⟨⟨⟨Z175,Z3999,Z175,Z175⟩,Z1014,(R u101 Z1896 101),(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124)⟩,⟨⟨Z512,(R Z4104 u36 36),Z512,Z512⟩,Z1191,(R (R (R u42 Z2140 42) u46 46) u58 58),Z3515⟩,⟨(R Z643 u5 5),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2458 u46 46) u64 64),Z3761⟩,⟨Z811,Z1609,Z2700,Z3913⟩⟩⟩,⟨⟨⟨⟨Z35,Z3941,Z35,Z35⟩,(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1672 1) 37),(R u63 Z2814 63)⟩,⟨⟨Z308,Z4030,Z308,Z308⟩,(R u85 Z1068 85),(R u37 Z1970 37),Z3321⟩,⟨Z541,Z1222,(R (R Z2222 u105 105) u123 123),Z3578⟩,⟨Z746,Z1500,(R u50 Z2548 50),Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3962,(R u65 Z70 65),(R u65 Z70 65)⟩,Z946,Z1796,(R Z2880 u64 64)⟩,⟨⟨Z404,Z4055,Z404,Z404⟩,(R u85 Z1108 85),(R Z2033 u36 36),Z3380⟩,⟨Z560,Z1256,Z2383,Z3645⟩,⟨Z779,(R (R Z1548 u90 90) u126 126),Z2610,Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3983 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,Z988,Z1867,(R u57 Z2922 57)⟩,⟨⟨(R u42 Z472 42),(R Z4080 u36 36),(R u42 Z472 42),(R u42 Z472 42)⟩,(R u85 Z1159 85),Z2057,Z3463⟩,⟨Z596,Z1347,Z2413,Z3715⟩,⟨Z795,(R u63 Z1573 63),Z2654,Z3898⟩⟩,⟨⟨⟨Z180,Z4006,Z180,Z180⟩,Z1025,Z1905,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩,⟨⟨Z517,(R Z4109 u36 36),Z517,Z517⟩,Z1196,Z2170,Z3522⟩,⟨Z648,Z1397,Z2464,Z3775⟩,⟨Z815,(R Z1629 u64 64),(R u101 (R u85 Z2736 85) 101),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3945,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u50 Z898 50),(R u101 (R u65 Z1698 65) 101),Z2829⟩,⟨⟨Z335,(R Z4037 u90 90),Z335,Z335⟩,Z1076,(R u101 Z1986 101),Z3327⟩,⟨Z545,Z1226,(R u42 Z2236 42),Z3598⟩,⟨Z760,Z1511,(R u50 Z2557 50),Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3966,(R u1 Z91 1),(R u1 Z91 1)⟩,Z957,Z1801,(R Z2885 u64 64)⟩,⟨⟨(R u1 Z411 1),Z4060,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1129,Z2045,Z3432⟩,⟨Z569,Z1293,(R u63 Z2388 63),Z3665⟩,⟨Z783,Z1556,Z2619,Z3878⟩⟩,⟨⟨⟨Z149,Z3987,Z149,Z149⟩,Z992,(R u37 Z1879 37),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z476,Z4086,Z476,Z476⟩,(R u85 Z1169 85),(R u57 (R u42 Z2070 42) 57),Z3475⟩,⟨(R (R Z615 u92 92) u108 108),Z1364,Z2426,Z3722⟩,⟨Z801,Z1584,(R u124 Z2681 124),Z3902⟩⟩,⟨⟨⟨Z184,Z4010,Z184,Z184⟩,(R Z1039 u92 92),(R u37 Z1912 37),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z521,Z4127,Z521,Z521⟩,Z1201,Z2188,Z3546⟩,⟨Z683,Z1405,Z2475,Z3782⟩,⟨Z819,Z1640,(R u50 Z2765 50),Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
